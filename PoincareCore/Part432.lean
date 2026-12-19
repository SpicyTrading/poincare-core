/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Int.Init
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Homeomorph.Lemmas
import PoincareCore.Part430
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => EuclideanSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => MeasurableSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => TangentSpace
local notation:max "Qh" => BorelSpace
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => OpenPartialHomeomorph
local notation:max "Qk" => IsCompact
local notation:max "Ql" => Continuous
local notation:max "Qm" => ContMDiff
local notation:max "Qn" => Diffeomorph
local notation:max "Qo" => PartialDiffeomorph
local notation:max "Qp" => HasCompactSupport
local notation:max "Qq" => ConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qa M] [T2Space M] [CompactSpace M]
  [Qd (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
theorem uuN (F : bY n M (Icc a b))
    (c : Bool → ℝ → ℝ → M) (hc : ∀ u, akG F (c u) (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (sigma : Bool → aZI)
    (oO : ∀ u, ContDiff ℝ 1 (sigma u).map)
    (A : agw (F.metric t)
      ((fun x => c false x t) ∘ (sigma false).map)
      ((fun x => c true x t) ∘ (sigma true).map))
    {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt (F.metric t)
      (fun x => c false x t) (fun x => c true x t))
    (hAc : ContMDiffOn (𝓡 2) (𝓡 n) 1 A.map S)
    (hAi : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ (F.metric t) A.map p 0 0 =
        r⁻¹ * xZ (F.metric t) A.map p 1 1 ∧
      xZ (F.metric t) A.map p 0 1 = 0)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ p ∈ ay3, (F.connection t).oH (A.map p)
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (0 : Fin 2) 1))
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (1 : Fin 2) 1)) ≤ K) :
    let C := fun (u : Bool) theta =>
      let p := g8 theta (if u then 1 else 0)
      (F.metric t).inner (A.map p) (adK F (c u) t ((sigma u).map theta))
        (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p
          (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    (∀ u, IntegrableOn (C u) (Icc (0 : ℝ) c9) volume) ∧
      r⁻¹ * (∫ theta in Icc (0 : ℝ) c9,
        C true theta - C false theta) ≤ K * A.area := by
  classical
  choose d L hd _hperiod hv hL htrace kq using
    fun u => uuO F (hc u) ht
      (sigma u) (oO u)
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hmin : A.area = aMt (F.metric t)
      ((fun x => c false x t) ∘ (sigma false).map)
      ((fun x => c true x t) ∘ (sigma true).map) := by
    rw [juN
      (((hc false).wA_regular t ht').of_le (by norm_num)) ((hc false).periodic t ht')
      (((hc true).wA_regular t ht').of_le (by norm_num)) ((hc true).periodic t ht')]
    exact ai4
  have fq (u : Bool) (x : ℝ) :
      A.map (g8 x (if u then 1 else 0)) = d u ((L u).map x) := by
    cases u
    · exact (A.bFl x).trans (htrace false x).symm
    · exact (A.bLx x).trans (htrace true x).symm
  have hbound := uuP (F.connection t) A hr hmin hAc hAi
    aD2 hinj hK hsec d (fun u => (L u).map) hd hv hL
      (fun u => (L u).monotone) fq
  let B := fun (u : Bool) theta =>
    let p := g8 theta (if u then 1 else 0)
    (F.metric t).inner (A.map p) (adK F (c u) t ((sigma u).map theta))
      (mfderivWithin (𝓡 2) (𝓡 n) A.map S p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  have hB : (∀ u, IntervalIntegrable (B u) volume 0 c9) ∧
      r⁻¹ * ((∫ theta in (0 : ℝ)..c9, B true theta) -
        ∫ theta in (0 : ℝ)..c9, B false theta) ≤ K * A.area := by
    simpa only [kq] using hbound
  let C := fun (u : Bool) theta =>
    let p := g8 theta (if u then 1 else 0)
    (F.metric t).inner (A.map p) (adK F (c u) t ((sigma u).map theta))
      (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p
        (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  have hP : (0 : ℝ) ≤ c9 := by unfold c9; positivity
  have heq (u : Bool) : EqOn (B u) (C u) (Icc (0 : ℝ) c9) := by
    intro theta hx
    have hp : g8 theta (if u then 1 else 0) ∈ pJ := by
      refine ⟨hx.1, hx.2, ?_⟩
      cases u <;> norm_num [g8]
    dsimp only [B, C]
    rw [oAM hAc hp]
  have hCI (u : Bool) : IntegrableOn (C u) (Icc (0 : ℝ) c9) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hP).mp (hB.1 u)).congr_fun (heq u)
      measurableSet_Icc
  have hBI (u : Bool) : (∫ theta in (0 : ℝ)..c9, B u theta) =
      ∫ theta in Icc (0 : ℝ) c9, C u theta := by
    rw [intervalIntegral.integral_of_le hP, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc (heq u)
  refine ⟨hCI, ?_⟩
  rw [integral_sub (hCI true) (hCI false)]
  simpa only [hBI] using hB.2
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem fKC
    {a f : aW → ℝ} (ha : AEStronglyMeasurable a mu) (hf : Integrable f mu)
    {C : ℝ} (hb : ∀ p, |a p| ≤ C) : Integrable (fun p => a p * f p) mu :=
  hf.bdd_mul ha (Eventually.of_forall hb)
theorem jvP
    {a : ℝ → aW → ℝ} {a0 f : aW → ℝ}
    (ha : ∀ t, AEStronglyMeasurable (a t) mu) (hf : Integrable f mu)
    {C : ℝ} (hb : ∀ᶠ t : ℝ in 𝓝 0, ∀ p, |a t p| ≤ C)
    (hl : ∀ p, Tendsto (fun t => a t p) (𝓝 0) (𝓝 (a0 p))) :
    Tendsto (fun t => ∫ p in S, a t p * f p) (𝓝 0) (𝓝 (∫ p in S, a0 p * f p)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun p => C * |f p|)
    (Eventually.of_forall fun t => (ha t).mul hf.aestronglyMeasurable)
  · filter_upwards [hb] with t ht
    exact Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_mul_of_nonneg_right (ht p) (abs_nonneg _)
  · exact hf.norm.const_mul C
  · exact Eventually.of_forall fun p => (hl p).mul_const (f p)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "nu" => volume.restrict (Icc (0 : ℝ) 1)
theorem oAK
    {f : aW → ℝ} (hf : Integrable f mu)
    (hc : ∀ j : ℤ, bSF (fun x => Real.cos (j * x)) f =ᵐ[nu] (fun _ => 0))
    (hs : ∀ j : ℤ, bSF (fun x => Real.sin (j * x)) f =ᵐ[nu] (fun _ => 0)) :
    f =ᵐ[mu] (fun _ => 0) := by
  have hi := bO0.integrable_comp_of_integrable hf
  have hnorm : (∫ p in S, ‖f p‖) = 0 := by
    rw [fKa _ hf.norm]
    apply integral_eq_zero_of_ae
    filter_upwards [hi.prod_left_ae, ae_all_iff.mpr hc, ae_all_iff.mpr hs]
      with s hfs hcs hss
    have hzero := uuI hfs hcs hss
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with x hx
    exact norm_eq_zero.mpr hx
  have hzero := (integral_eq_zero_iff_of_nonneg (fun p => norm_nonneg (f p)) hf.norm).mp hnorm
  filter_upwards [hzero] with p hp
  exact norm_eq_zero.mp hp
theorem uqx
    {U V : aW → ℝ} (hU : Integrable U mu) (hV : Integrable V mu)
    {c : ℝ} (hc : 0 ≤ c)
    (fO : ∀ eta rho : ℝ → ℝ, ContDiff ℝ ∞ eta →
      Function.Periodic eta c9 → ContDiff ℝ ∞ rho → Qp rho →
      (∫ p in S, deriv eta (p 0) * rho (p 1) * U p +
        eta (p 0) * deriv rho (p 1) * V p) = 0)
    (kJ : ∀ eta rho : ℝ → ℝ, ContDiff ℝ ∞ eta →
      Function.Periodic eta c9 → ContDiff ℝ ∞ rho → Qp rho →
      tsupport rho ⊆ Ioo (0 : ℝ) 1 →
      (∫ p in S, deriv eta (p 0) * rho (p 1) * (-c * V p) +
        eta (p 0) * deriv rho (p 1) * U p) = 0)
    (bqz : (∫ p in S, U p) = 0) :
    U =ᵐ[mu] (fun _ => 0) ∧ V =ᵐ[mu] (fun _ => 0) := by
  have hm := uts hU hV hc fO kJ
  have h0 := utt hU hV
    (fun rho hr hs ht => kJ (fun _ => 1) rho contDiff_const (fun _ => rfl) hr hs ht)
    bqz
  constructor
  · apply oAK hU
    · intro j
      by_cases hj : j = 0
      · subst j
        simpa only [Int.cast_zero, zero_mul, Real.cos_zero] using h0
      · exact ((hm j).2.2 hj).1
    · intro j
      by_cases hj : j = 0
      · subst j
        filter_upwards [] with s
        simp only [Int.cast_zero, zero_mul, Real.sin_zero, bSF, integral_zero]
      · exact ((hm j).2.2 hj).2
  · exact oAK hV
      (fun j => (hm j).1) (fun j => (hm j).2.1)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.ah9
open Proofs.lT
local notation "S" => interior pJ
theorem uho {n m N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin m)}
    {axK : EuclideanSpace ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
    {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
    (A : ah9 (n := n) e axK c0 c1 H0 H1 k D)
    (he : ContMDiff (𝓡 n) (𝓡 m) 1 e) (hei : IsClosedEmbedding e)
    (hA : ContMDiffOn (𝓡 2) (𝓡 n) 1 A.annulus.map S)
    (Q : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (hQ : Continuous Q) {bound : ℝ} (hb : ∀ q, ‖Q q‖ ≤ bound)
    (hpos : ∀ q v, 0 ≤ Q q v v) {modulus : ℝ} (hmod : 0 < modulus)
    (ai4 : ∀ C : ah9 (n := n) e axK c0 c1 H0 H1 k D,
      A.annulus.anI Q modulus ≤ C.annulus.anI Q modulus)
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
    let C := (max modulus modulus⁻¹) ^ 2 * bound * K ^ 4 / 4 * (1 + 4 * Real.pi ^ 2) +
      1 + Real.pi * A.annulus.energy Q / (delta / 2) ^ 2
    0 < C ∧ ∀ᵐ r ∂volume.restrict (Icc epsilon R),
      let angular := fun theta =>
        (-r * Real.sin theta) • A.annulus.column 0 (r • lO theta + g8 x 0) +
        (r * Real.cos theta) • A.annulus.column 1 (r • lO theta + g8 x 0)
      (∫ z in closedBall (g8 x 0) r ∩ S,
        (Q (A.annulus.map z) (A.annulus.column 0 z) (A.annulus.column 0 z) +
          Q (A.annulus.map z) (A.annulus.column 1 z) (A.annulus.column 1 z)) / 2) ≤
        C * ∫ theta in Icc (0 : ℝ) Real.pi, ‖angular theta‖ ^ 2 := by
  let C0 := (max modulus modulus⁻¹) ^ 2 * bound * K ^ 4 / 4 * (1 + 4 * Real.pi ^ 2)
  let C1 := Real.pi * A.annulus.energy Q / (delta / 2) ^ 2
  have hb0 : 0 ≤ bound := (norm_nonneg (Q (A.annulus.map 0))).trans (hb _)
  have hE0 := A.annulus.energy_nonneg Q hpos
  have hden : 0 < (delta / 2) ^ 2 := sq_pos_of_pos (by positivity)
  have hC0 : 0 ≤ C0 := by dsimp only [C0]; positivity
  have hC1 : 0 ≤ C1 := div_nonneg (mul_nonneg Real.pi_pos.le hE0) hden.le
  refine ⟨?_, ?_⟩
  · change 0 < C0 + 1 + C1
    linarith
  have z4 := A.upC he hei hA hc0 hc1 hH0 hH1 H P beta
    jD hdelta hK hk hH zO hHD hP aam d6r hPD hcap mJ fKg ko
    oT hx p8 ju hepsilon hR
  filter_upwards [z4, ae_restrict_mem measurableSet_Icc] with r z4 hrI
  let angular := fun theta =>
    (-r * Real.sin theta) • A.annulus.column 0 (r • lO theta + g8 x 0) +
    (r * Real.cos theta) • A.annulus.column 1 (r • lO theta + g8 x 0)
  let E := ∫ theta in Icc (0 : ℝ) Real.pi, ‖angular theta‖ ^ 2
  change _ ≤ (C0 + 1 + C1) * E
  have hE : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  have hr : 0 < r := hepsilon.trans_le hrI.1
  have hrW : r ≤ width := hrI.2.trans hR
  by_cases cQ : Real.pi * E < (delta / 2) ^ 2
  · obtain ⟨sigma, f, V, u, W, hsc, hsm, hsp, hsn, hout,
      hf, hV, hu, hW, ht, ho, hg, hp, hcone⟩ := z4 cQ
    have hcomp := A.upD Q hQ hei.isEmbedding hb hpos hmod
      ai4 hc0 hc1 hH0 hH1 hr.le (hrW.trans_lt hx) (by linarith) (hrW.trans_lt ju)
      sigma hsc hsm hsp hsn hout f V u W hf hV hu hW ht ho hg hp
    have d7 := upE e hei.isEmbedding Q hQ hb f V hf hV
    have hlocal := hcomp.trans (mul_le_mul_of_nonneg_left
      (d7.trans (mul_le_mul_of_nonneg_left hcone (by positivity))) (sq_nonneg _))
    have bbJ : (∫ z in closedBall (g8 x 0) r ∩ S,
        (Q (A.annulus.map z) (A.annulus.column 0 z) (A.annulus.column 0 z) +
          Q (A.annulus.map z) (A.annulus.column 1 z) (A.annulus.column 1 z)) / 2) ≤ C0 * E := by
      apply hlocal.trans_eq
      dsimp only [C0, E, angular]
      ring
    exact bbJ.trans (mul_le_mul_of_nonneg_right (by linarith) hE)
  · have ajC : (∫ z in closedBall (g8 x 0) r ∩ S,
        (Q (A.annulus.map z) (A.annulus.column 0 z) (A.annulus.column 0 z) +
          Q (A.annulus.map z) (A.annulus.column 1 z) (A.annulus.column 1 z)) / 2) ≤
        A.annulus.energy Q :=
      setIntegral_mono_set (A.annulus.boa Q hQ hei.isEmbedding hb)
        (ae_of_all _ fun z => div_nonneg (add_nonneg (hpos _ _) (hpos _ _)) (by norm_num))
        (ae_of_all _ fun _ hz => hz.2)
    have abo : A.annulus.energy Q ≤ C1 * E := by
      dsimp only [C1]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hden).mpr
      have hmul := mul_le_mul_of_nonneg_left (le_of_not_gt cQ) hE0
      nlinarith
    exact (ajC.trans abo).trans (mul_le_mul_of_nonneg_right (by linarith) hE)
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n m : ℕ} {M : Type*} [Qa M]
  [Qd (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem uql
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → EuclideanSpace ℝ (Fin m))
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e) (hei : IsEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    (R : EuclideanSpace ℝ (Fin m) →L[ℝ] aW)
    (hR : ∀ q, R (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) degree)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point)
    (B : Q.charts.Point → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (hB : Continuous B)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hdiag : ∀ (q : Q.charts.Point) (v : TangentSpace (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {r : ℝ} (hr : 0 < r)
    (ai4 : ∀ C : ah9 (n := (n + 1) + 1)
        e R c0 c1 H0 H1 (c9 / circumference) degree,
      A.annulus.anI B r ≤ C.annulus.anI B r)
    (hA : ContinuousOn A.annulus.map S)
    {eta rho : ℝ → ℝ} (jh : ContDiff ℝ ∞ eta) (jD : ContDiff ℝ ∞ rho)
    (aqQ : eta 0 = 0) (dAm : eta c9 = 0)
    (fKe : tsupport rho ⊆ Ioo (0 : ℝ) 1) :
    let U := fun p =>
      r * B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) -
        r⁻¹ * B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)
    let V := fun p => r⁻¹ *
      (B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 1 p) +
        B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 0 p))
    (∫ p in S, deriv eta (p 0) * rho (p 1) * (-(r ^ 2) * V p) +
      eta (p 0) * deriv rho (p 1) * U p) = 0 := by
  let G := xZ g A.annulus.map
  let U := fun p => r * G p 0 0 - r⁻¹ * G p 1 1
  let V := fun p => 2 * r⁻¹ * G p 0 1
  have hsm := fKf
    P Q e he hei yA R hR A g B hB hb hdiag hr ai4 hA
  have hG (i j : Fin 2) : ContDiffOn ℝ ∞ (fun p => G p i j) S := by
    intro p hp
    exact (eqY
      (hsm.contMDiffAt (isOpen_interior.mem_nhds hp)) i j).contDiffWithinAt
  have hi (i j : Fin 2) : Integrable (fun p => G p i j) mu :=
    A.annulus.unc g he B hB hei hb hdiag
      (hsm.of_le (by simp)) i j
  have hUi : Integrable U mu := ((hi 0 0).const_mul r).sub ((hi 1 1).const_mul r⁻¹)
  have hVi : Integrable V mu := (hi 0 1).const_mul (2 * r⁻¹)
  have hUV : ∀ p ∈ S, fderiv ℝ U p e1 = r ^ 2 * fderiv ℝ V p e0 := by
    intro p hp
    have hd := ((hG 0 1).contDiffAt (isOpen_interior.mem_nhds hp)).differentiableAt (by simp)
    have hw : fderiv ℝ (fun q => -2 * G q 0 1) p e0 =
        -2 * fderiv ℝ (fun q => G q 0 1) p e0 := by
      rw [fderiv_const_mul hd]
      rfl
    have hv : fderiv ℝ V p e0 = 2 * r⁻¹ * fderiv ℝ (fun q => G q 0 1) p e0 := by
      change fderiv ℝ (fun q => (2 * r⁻¹) * G q 0 1) p e0 = _
      rw [fderiv_const_mul hd]
      rfl
    have h := (uqq
      P Q e he hei yA R hR A g B hB hb hdiag hr ai4 hA hp).2
    simp only [EuclideanSpace.basisFun_apply] at h
    change fderiv ℝ U p e1 = -r * fderiv ℝ (fun q => -2 * G q 0 1) p e0 at h
    rw [h, hw, hv]
    field_simp [hr.ne']
  have j8 := ufS
    ((contDiffOn_const.mul (hG 0 0)).sub (contDiffOn_const.mul (hG 1 1)) |>.of_le (by simp))
    ((contDiffOn_const.mul (hG 0 1)).of_le (by simp))
    hUi hVi hUV jh jD aqQ dAm fKe
  have hleft : Integrable (fun p : aW => eta (p 0) * deriv rho (p 1) * U p) mu :=
    dPP hUi
      ((jh.continuous.comp (EuclideanSpace.proj 0).continuous).mul
        ((jD.continuous_deriv (by simp)).comp (EuclideanSpace.proj 1).continuous))
  have hright : Integrable (fun p : aW => deriv eta (p 0) * rho (p 1) * V p) mu :=
    dPP hVi
      (((jh.continuous_deriv (by simp)).comp (EuclideanSpace.proj 0).continuous).mul
        (jD.continuous.comp (EuclideanSpace.proj 1).continuous))
  calc
    _ = ∫ p in S, (-(r ^ 2)) * (deriv eta (p 0) * rho (p 1) * V p) +
        eta (p 0) * deriv rho (p 1) * U p := by
      apply integral_congr_ae
      filter_upwards [A.annulus.oxX
        g he B hdiag (hsm.of_le (by simp)) r] with p hp
      rw [hp.1, hp.2]
      dsimp only [U, V, G]
      ring
    _ = 0 := by
      rw [integral_add (hright.const_mul _) hleft, integral_const_mul, j8]
      ring
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold
namespace PoincareMT.ah9
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qa M]
  [Qd (Qb ℝ (Fin n)) M]
  {e : M → Qb ℝ (Fin m)}
  {R : Qb ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "T" => a6B
theorem oy3
    (A B : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (hmap : B.annulus.map = A.annulus.map ∘ T)
    (hcol : ∀ i, ∀ᵐ p ∂mu, B.annulus.column i p = A.annulus.column i (T p))
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Ql Q)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖Q q‖ ≤ K) (r : ℝ) :
    B.annulus.anI Q r = A.annulus.anI Q r := by
  unfold amP.anI
  rw [← k9d
    (A.annulus.h6O Q hQ hei hb r).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hcol 0, hcol 1] with p h0 h1
  rw [hmap, h0, h1]
  rfl
theorem oy4
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (hc0 : Ql (e ∘ c0)) (hc1 : Ql (e ∘ c1))
    (bO1 : Function.Periodic c0 c9)
    (bLF : Function.Periodic c1 c9)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + D)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + D)
    (hD : lO (k * D) = lO 0)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Ql Q)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖Q q‖ ≤ K) (r : ℝ)
    (hmin : ∀ C : ah9 (n := n) e R c0 c1 H0 H1 k D,
      A.annulus.anI Q r ≤ C.annulus.anI Q r) :
    ∃ B : ah9 (n := n) e R c0 c1 H0 H1 k D,
      B.annulus.map = A.annulus.map ∘ T ∧
      (∀ i, ∀ᵐ p ∂mu, B.annulus.column i p = A.annulus.column i (T p)) ∧
      (∀ s : ℝ, B.annulus.anI Q s = A.annulus.anI Q s) ∧
      ∀ C : ah9 (n := n) e R c0 c1 H0 H1 k D,
        B.annulus.anI Q r ≤ C.annulus.anI Q r := by
  obtain ⟨B, hmap, hcol, -, -⟩ :=
    A.jvy hc0 hc1 bO1 bLF hH0 hH1 hD
  have heq := A.oy3 B hmap hcol Q hQ hei hb
  exact ⟨B, hmap, hcol, heq, fun C => (heq r).trans_le (hmin C)⟩
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
def bqA : Set Plane :=
  {p | p 1 ∈ Ioo (0 : ℝ) 1 ∧ p 0 ∈ Ico (0 : ℝ) c9}
def czW (e : Qj Cover Cover) : Plane → Plane :=
  a2S e ∘ bAf
private theorem period_pos : 0 < c9 := by
  unfold c9
  positivity
theorem csO : MeasurableSet bqA :=
  (measurableSet_Ioo.preimage (EuclideanSpace.proj 1).continuous.measurable).inter
    (measurableSet_Ico.preimage (EuclideanSpace.proj 0).continuous.measurable)
theorem h7s {p : Plane}
    (hp : p ∈ bqA) :
    bAf p ∈ bSA ∩ {y | y.2 ∈ Ico (0 : ℝ) 1} := by
  refine ⟨hp.1, ?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr period_pos.le) hp.2.1
  · change c9⁻¹ * p 0 < 1
    rw [← inv_mul_cancel₀ period_pos.ne']
    exact mul_lt_mul_of_pos_left hp.2.2 (inv_pos.mpr period_pos)
theorem k8o (e : Qj Cover Cover)
    (htarget : e.target = bSA)
    (hei : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (czW e) {p | p 1 ∈ Ioo (0 : ℝ) 1} := by
  intro p hp
  have hp' : bAf p ∈ e.target := htarget ▸ hp
  exact (((k8g e hei).contDiffAt
    (e.open_target.mem_nhds hp')).comp p
    bAf.contDiff.contDiffAt).contDiffWithinAt
theorem k8p
    (e : Qj Cover Cover)
    (hsource : e.source = ajY)
    (htarget : e.target = bSA)
    (av3 : ∀ z ∈ e.source, e (z + (0, 1)) = e z + (0, 1)) :
    InjOn (czW e) bqA := by
  intro p hp q hq hpq
  apply k8m
  apply uiT e hsource av3 0
    (x₁ := bAf p) (x₂ := bAf q)
  · simpa only [htarget, zero_add] using h7s hp
  · simpa only [htarget, zero_add] using h7s hq
  · exact hpq
theorem k8q
    (e : Qj Cover Cover)
    (hsource : e.source = ajY)
    (htarget : e.target = bSA)
    (av3 : ∀ z ∈ e.source, e (z + (0, 1)) = e z + (0, 1)) :
    czW e '' bqA = aaP := by
  rw [czW, image_comp]
  have jU : bAf '' bqA =
      bSA ∩ {y | y.2 ∈ Ico (0 : ℝ) 1} := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact h7s hp
    · intro y hy
      refine ⟨g8 (c9 * y.2) y.1, ?_,
        owV y⟩
      refine ⟨hy.1, ?_, ?_⟩
      · exact mul_nonneg period_pos.le hy.2.1
      · change c9 * y.2 < c9
        simpa only [mul_one] using mul_lt_mul_of_pos_left hy.2.2 period_pos
  rw [jU, ← htarget]
  simpa only [zero_add] using uiU
    e hsource htarget av3 0
section Area
variable {n : ℕ} {M : Type*} [Qa M]
  [Qd (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem ukz (g : RiemannianMetric n M)
    {f : Plane → M} (hf : Qi (𝓡 2) (𝓡 n) 1 f aaP)
    (e : Qj Cover Cover)
    (hsource : e.source = ajY)
    (htarget : e.target = bSA)
    (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (av3 : ∀ z ∈ e.source, e (z + (0, 1)) = e z + (0, 1)) :
    (∫ p in bqA, abV g (f ∘ czW e) p) =
      ∫ x in aaP, abV g f x := by
  let F := czW e
  have himage : F '' bqA = aaP :=
    k8q e hsource htarget av3
  have hFd {p : Plane} (hp : p ∈ bqA) :
      DifferentiableAt ℝ F p := by
    apply ((k8o e htarget hei).contDiffAt ?_).differentiableAt
      (by simp)
    exact (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous).mem_nhds hp.1
  have apo := integral_image_eq_integral_abs_det_fderiv_smul volume
    csO
    (fun p hp => (hFd hp).hasFDerivAt.hasFDerivWithinAt)
    (k8p e hsource htarget av3)
    (abV g f)
  rw [himage] at apo
  rw [apo]
  apply setIntegral_congr_fun csO
  intro p hp
  have hFp : F p ∈ aaP := himage ▸ mem_image_of_mem F hp
  exact q6.gmN g
    ((hf.contMDiffAt (a5t.mem_nhds hFp)).mdifferentiableAt (by simp))
    (hFd hp)
theorem uky (g : RiemannianMetric n M)
    {f : Plane → M} (hf : Qi (𝓡 2) (𝓡 n) 1 f aaP)
    (hfA : IntegrableOn (abV g f) aaP)
    (e : Qj Cover Cover)
    (hsource : e.source = ajY)
    (htarget : e.target = bSA)
    (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (av3 : ∀ z ∈ e.source, e (z + (0, 1)) = e z + (0, 1)) :
    IntegrableOn (abV g (f ∘ czW e))
      bqA := by
  let F := czW e
  have himage : F '' bqA = aaP :=
    k8q e hsource htarget av3
  have hFd {p : Plane} (hp : p ∈ bqA) :
      DifferentiableAt ℝ F p := by
    apply ((k8o e htarget hei).contDiffAt ?_).differentiableAt
      (by simp)
    exact (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous).mem_nhds hp.1
  have apo := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    csO
    (fun p hp => (hFd hp).hasFDerivAt.hasFDerivWithinAt)
    (k8p e hsource htarget av3)
    (abV g f)
  rw [himage] at apo
  apply (apo.mp hfA).congr_fun ?_ csO
  intro p hp
  have hFp : F p ∈ aaP := himage ▸ mem_image_of_mem F hp
  exact (q6.gmN g
    ((hf.contMDiffAt (a5t.mem_nhds hFp)).mdifferentiableAt (by simp))
    (hFd hp)).symm
end Area
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem uiM
    {H : Plane → ℝ} (hHc : Ql H)
    (hHs : Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hnon : ∀ x ∈ aaP, fderiv ℝ H x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ aaP,
      c ≤ g.inner x (D.gradient H x) (D.gradient H x) := by
  obtain ⟨J, hJc, bi1, hJn⟩ :=
    k7Z D hHc hHs ab7 hinner o9
  have hclosed : closure aaP ⊆ {x : Plane | 0 ≤ a2T x} :=
    closure_minimal (fun x hx => ((csL x).mpr hx).le)
      (isClosed_le continuous_const eq8.continuous)
  have hK : Qk (closure aaP) :=
    dAq.of_isClosed_subset isClosed_closure hclosed
  have hKne : (closure aaP).Nonempty :=
    h7j.nonempty.mono subset_closure
  have hinv (x : Plane) : (g.jd x).IsInvertible := by
    convert! g.akx x
  have hIc : Ql (fun x : Plane => (g.jd x).inverse) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((hinv x).contDiffAt_map_inverse.comp x
      (g.afL x)).continuousAt
  let Z : Plane → Plane := fun x => (g.jd x).inverse (J x)
  have hZc : ContinuousOn Z (closure aaP) := hIc.continuousOn.clm_apply hJc
  let E : Plane → ℝ := fun x => g.jd x (Z x) (Z x)
  have hBc : Ql g.jd := continuous_iff_continuousAt.mpr
    (fun x => (g.afL x).continuousAt)
  have hEc : ContinuousOn E (closure aaP) :=
    (hBc.continuousOn.clm_apply hZc).clm_apply hZc
  have hEp (x : Plane) (hx : x ∈ closure aaP) : 0 < E x := by
    have bWx : J x ≠ 0 := by
      by_cases hxA : x ∈ aaP
      · rw [bi1 hxA]
        exact hnon x hxA
      · exact hJn x hx hxA
    have hZne : Z x ≠ 0 := by
      intro hz
      have h := (hinv x).self_apply_inverse (J x)
      change g.jd x (Z x) = J x at h
      rw [hz, map_zero] at h
      exact bWx h.symm
    exact g.pos x (Z x) hZne
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hKne hEc
  refine ⟨E a, hEp a ha, ?_⟩
  intro x hx
  have oR : D.gradient H x = Z x := by
    change (g.jd x).inverse (mvfderiv (𝓡 2) H x) =
      (g.jd x).inverse (J x)
    rw [bi1 hx]
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    rfl
  rw [oR]
  exact hmin (subset_closure hx)
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
theorem gur {p : Plane} (hp : p ≠ 0) :
    ∃ z : Cover, 0 < z.1 ∧ afM z = p := by
  have hp0 : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hunit : ‖‖p‖⁻¹ • p‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp0.le), inv_mul_cancel₀ hp0.ne']
  obtain ⟨t, -, ht⟩ := Proofs.lT.cOw ⟨‖p‖⁻¹ • p, hunit⟩
  refine ⟨(‖p‖, t / (2 * Real.pi)), hp0, ?_⟩
  rw [k8f, ht, smul_inv_smul₀ hp0.ne']
theorem ow7 {z w : Cover} (hz : 0 < z.1) (hw : 0 < w.1)
    (heq : afM z = afM w) :
    ∃ k : ℤ, z = w + (0, (k : ℝ)) := by
  have hr : z.1 = w.1 := by
    have h := congrArg norm heq
    simpa only [afM, csN, abs_of_pos hz, abs_of_pos hw] using h
  have hcos : Real.cos (2 * Real.pi * z.2) = Real.cos (2 * Real.pi * w.2) := by
    apply mul_left_cancel₀ hw.ne'
    have h := congrArg (fun p : Plane => p 0) heq
    simpa [afM, bvw, EuclideanSpace.basisFun_apply, hr] using h
  have hsin : Real.sin (2 * Real.pi * z.2) = Real.sin (2 * Real.pi * w.2) := by
    apply mul_left_cancel₀ hw.ne'
    have h := congrArg (fun p : Plane => p 1) heq
    simpa [afM, bvw, EuclideanSpace.basisFun_apply, hr] using h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
    (Real.Angle.cos_sin_inj hcos hsin)
  refine ⟨k, Prod.ext (by simpa using hr) ?_⟩
  change z.2 = w.2 + (k : ℝ)
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
  linear_combination hk
theorem ukZ {z : Cover} (hz : z.1 ≠ 0) :
    ∃ q : Plane → Cover, ContDiffAt ℝ ∞ q (afM z) ∧
      q (afM z) = z ∧ ∀ᶠ p in 𝓝 (afM z), afM (q p) = p := by
  obtain ⟨A, hA⟩ := h7p hz
  have hD : HasFDerivAt afM (A : Cover →L[ℝ] Plane) z := by
    rw [hA]
    exact (bfx.differentiable (by simp) z).hasFDerivAt
  have hC := bfx.contDiffAt (x := z)
  let q := hC.localInverse hD (by simp)
  refine ⟨q, hC.to_localInverse hD (by simp), hC.localInverse_apply_image hD (by simp), ?_⟩
  exact (hC.hasStrictFDerivAt' hD (by simp)).eventually_right_inverse
theorem ow8 {Y : Type*} (f : Cover → Y)
    (p8 : ∀ r t : ℝ, f (r, t + 1) = f (r, t)) :
    ∃ F : Plane → Y, ∀ z : Cover, 0 < z.1 → F (afM z) = f z := by
  classical
  have hsurj (p : Plane) (hp : p ≠ 0) : ∃ z : Cover, 0 < z.1 ∧ afM z = p :=
    gur hp
  choose lift hpos aAt using hsurj
  let F : Plane → Y := fun p => if hp : p ≠ 0 then f (lift p hp) else f (1, 0)
  refine ⟨F, ?_⟩
  intro z hz
  have hp : afM z ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simpa only [afM, csN, abs_of_pos hz] using hz.ne'
  dsimp only [F]
  rw [dif_pos hp]
  obtain ⟨k, hk⟩ := ow7 hz (hpos _ hp) (aAt _ hp).symm
  have h : Function.Periodic (fun t : ℝ => f ((lift (afM z) hp).1, t)) 1 :=
    fun t => p8 _ t
  have hh := (h.int_mul k) (lift (afM z) hp).2
  calc
    f (lift (afM z) hp) = f (lift (afM z) hp + (0, (k : ℝ))) := by
      change f (lift (afM z) hp) =
        f ((lift (afM z) hp).1 + 0, (lift (afM z) hp).2 + (k : ℝ))
      simpa only [add_zero, mul_one, Prod.eta] using hh.symm
    _ = f z := congrArg f hk.symm
theorem h7q {Y : Type*} {f : Cover → Y} {F : Plane → Y}
    (hdesc : ∀ z : Cover, 0 < z.1 → F (afM z) = f z)
    {z : Cover} (hz : 0 < z.1) :
    ∃ q : Plane → Cover, ContDiffAt ℝ ∞ q (afM z) ∧
      q (afM z) = z ∧ F =ᶠ[𝓝 (afM z)] f ∘ q := by
  obtain ⟨q, hq, hqz, hright⟩ := ukZ hz.ne'
  have mo : ∀ᶠ p in 𝓝 (afM z), 0 < (q p).1 :=
    ((continuous_fst.continuousAt.comp hq.continuousAt).preimage_mem_nhds
      (Ioi_mem_nhds (by simpa only [Function.comp_apply, hqz] using hz)))
  refine ⟨q, hq, hqz, ?_⟩
  filter_upwards [hright, mo] with p hp hpos
  exact (congrArg F hp.symm).trans (hdesc _ hpos)
theorem uk0 {Y : Type*} [Qa Y]
    {f : Cover → Y} {F : Plane → Y} (hf : Ql f)
    (hdesc : ∀ z : Cover, 0 < z.1 → F (afM z) = f z) :
    ContinuousOn F {p | p ≠ 0} := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := gur hp
  obtain ⟨q, hq, -, heq⟩ := h7q hdesc hz
  exact ((hf.continuousAt.comp hq.continuousAt).congr_of_eventuallyEq heq).continuousWithinAt
theorem uk1 {Y : Type*} [PseudoEMetricSpace Y]
    {f : Cover → Y} {F : Plane → Y} (hf : LocallyLipschitz f)
    (hdesc : ∀ z : Cover, 0 < z.1 → F (afM z) = f z) :
    ∀ p : Plane, p ≠ 0 → ∃ L : ℝ≥0, ∃ V ∈ 𝓝 p, LipschitzOnWith L F V := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := gur hp
  obtain ⟨q, hq, hqz, heq⟩ := h7q hdesc hz
  obtain ⟨L, U, hU, hL⟩ := hf z
  obtain ⟨B, V, hV, hB⟩ := (hq.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  have hpre : q ⁻¹' U ∈ 𝓝 (afM z) :=
    hq.continuousAt.preimage_mem_nhds (hqz.symm ▸ hU)
  let W := V ∩ q ⁻¹' U ∩ {p | F p = (f ∘ q) p}
  refine ⟨L * B, W, inter_mem (inter_mem hV hpre) heq, ?_⟩
  have hcomp : LipschitzOnWith (L * B) (f ∘ q) W :=
    hL.comp (hB.mono (fun _ hx => hx.1.1)) (fun _ hx => hx.1.2)
  intro x hx y hy
  have d6t : F x = (f ∘ q) x := hx.2
  have erd : F y = (f ∘ q) y := hy.2
  rw [d6t, erd]
  exact hcomp hx hy
theorem uk2
    {n : ℕ} {M : Type*} [Qa M]
    [Qd (Qb ℝ (Fin n)) M]
    {f : Cover → M} {F : Plane → M}
    (hdesc : ∀ z : Cover, 0 < z.1 → F (afM z) = f z)
    {z : Cover} (hz : 0 < z.1) (hf : ContMDiffAt 𝓘(ℝ, Cover) (𝓡 n) 1 f z) :
    ContMDiffAt (𝓡 2) (𝓡 n) 1 F (afM z) := by
  obtain ⟨q, hq, hqz, heq⟩ := h7q hdesc hz
  have hqm : ContMDiffAt (𝓡 2) 𝓘(ℝ, Cover) 1 q (afM z) :=
    contMDiffAt_iff_contDiffAt.mpr (hq.of_le (by simp))
  have hfm : ContMDiffAt 𝓘(ℝ, Cover) (𝓡 n) 1 f (q (afM z)) := hqz.symm ▸ hf
  exact (hfm.comp _ hqm).congr_of_eventuallyEq heq
end PoincareMT.agK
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
theorem jw0
    (F : Qj (ℝ × ℝ) d6)
    (hsource : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ F.source)
    {O : Set d6} (hO : IsOpen O)
    (mJ : ∀ t ∈ Icc (0 : ℝ) 1, F (t, (0 : ℝ)) ∈ O) :
    ∃ delta > 0, Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta ⊆ F.source ∧
      F '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta) ⊆ O := by
  let H := F.restrOpen (F.source ∩ F ⁻¹' O) (F.isOpen_inter_preimage hO)
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ H.source :=
    fun t ht => ⟨hsource t ht, hsource t ht, mJ t ht⟩
  obtain ⟨delta, hdelta, aa9⟩ := fe0 H hs
  refine ⟨delta, hdelta, fun q hq => (aa9 hq).1, ?_⟩
  rintro z ⟨q, hq, rfl⟩
  exact (aa9 hq).2.2
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
section Band
variable {F : Qj d6 d6}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
theorem eNH {x z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) (B.height x)) :
    m8.symm (x, z) ∈ B.coordinates.source := by
  apply B.a2C
  rw [B.a7A]
  simpa only [mem_ofPred_eq, m8.apply_symm_apply] using ⟨hx, hz⟩
theorem ldR :
    (fun t => B.coordinates (m8.symm (t, 0))) '' Icc (0 : ℝ) 1 =
      B.akz := by
  have hab : a ≤ b := by
    simpa only [B.cuts.A_zero, B.cuts.cGR] using (B.cuts.separated 0
      ⟨by linarith [B.cuts.radius_pos], B.cuts.radius_pos⟩).le
  have hi : (fun t : ℝ => a + t * (b - a)) '' Icc (0 : ℝ) 1 = Icc a b := by
    simpa using
      ((continuous_const : Ql (fun _ : ℝ => a)).add
        (continuous_id.mul_const (b - a))).continuousOn.image_Icc_of_monotoneOn
        (zero_le_one : (0 : ℝ) ≤ 1) (fun x _ y _ hxy =>
          add_le_add_right (mul_le_mul_of_nonneg_right hxy (sub_nonneg.mpr hab)) a)
  rw [ajc.akz, ← hi, image_image]
  exact image_congr (fun t _ => B.fbM t)
theorem gvS : Disjoint B.bqG B.akz := by
  apply disjoint_left.mpr
  intro p hp oIJ
  rw [← B.dNJ] at hp
  rw [← ldR B] at oIJ
  obtain ⟨x, hx, hxp⟩ := hp
  obtain ⟨y, hy, hyp⟩ := oIJ
  have hxy := B.coordinates.injOn
    (eNH B hx ⟨(B.height_pos hx).le, le_rfl⟩)
    (eNH B hy ⟨le_rfl, (B.height_pos hy).le⟩)
    (hxp.trans hyp.symm)
  have hz := congrArg (fun q => (m8 q).2) hxy
  simp only [m8.apply_symm_apply] at hz
  exact (B.height_pos hx).ne' hz
theorem oFx {U : Set d6}
    (wD : B.carrier \ B.akz ⊆ U) : B.bqG ⊆ U := by
  intro p hp
  apply wD
  refine ⟨B.aoL.frontier_subset
    (B.b9t (Or.inl (Or.inl (Or.inr hp)))), ?_⟩
  exact fun hl => disjoint_left.mp (gvS B) hp hl
end Band
section ia8
variable (L : (ℝ × ℝ) ≃L[ℝ] d6)
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc
    (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
    lo a b ua wa ub wb ra rb)
theorem dmT :
    B.akV = segment ℝ (L (a, lo a)) (L (a, lo a) + ra • L (ua, wa)) := by
  change (fun q : ℝ × ℝ => L (m8 (m8.symm q))) ''
    segment ℝ (a, lo a) (a + ra * ua, lo a + ra * wa) = _
  simp only [m8.apply_symm_apply]
  change L.toLinearMap.toAffineMap '' segment ℝ (a, lo a)
    (a + ra * ua, lo a + ra * wa) = _
  rw [image_segment ℝ L.toLinearMap.toAffineMap]
  congr 1
  rw [← map_smul, ← map_add]
  rfl
theorem dau :
    B.ajW = segment ℝ (L (b, lo b)) (L (b, lo b) + rb • L (ub, wb)) := by
  change (fun q : ℝ × ℝ => L (m8 (m8.symm q))) ''
    segment ℝ (b, lo b) (b + rb * ub, lo b + rb * wb) = _
  simp only [m8.apply_symm_apply]
  change L.toLinearMap.toAffineMap '' segment ℝ (b, lo b)
    (b + rb * ub, lo b + rb * wb) = _
  rw [image_segment ℝ L.toLinearMap.toAffineMap]
  congr 1
  rw [← map_smul, ← map_add]
  rfl
end ia8
theorem d66 (p d : d6) {r : ℝ} (hr : 0 ≤ r) :
    (fun u : ℝ => p + u • d) '' Icc (0 : ℝ) r = segment ℝ p (p + r • d) := by
  have himage : (fun t : ℝ => t * r) '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) r := by
    simpa using (continuous_id.mul_const r).continuousOn.image_Icc_of_monotoneOn
      (zero_le_one : (0 : ℝ) ≤ 1)
      (fun x _ y _ hxy => mul_le_mul_of_nonneg_right hxy hr)
  rw [← himage, image_image, segment_eq_image]
  apply image_congr
  intro t _
  module
theorem dQl {p q d : d6}
    (heq : segment ℝ p (p + d) = segment ℝ q (q + d)) : p = q := by
  have hp : p ∈ segment ℝ q (q + d) := heq ▸ left_mem_segment ℝ p (p + d)
  have hq : q ∈ segment ℝ p (p + d) := heq.symm ▸ left_mem_segment ℝ q (q + d)
  rw [segment_eq_image] at hp hq
  obtain ⟨s, hs, hsp⟩ := hp
  obtain ⟨t, ht, htq⟩ := hq
  have hp' : q + s • d = p := by rw [← hsp]; module
  have hq' : p + t • d = q := by rw [← htq]; module
  have hsum : (t + s) • d = 0 := by
    apply add_left_cancel (a := p)
    calc
      p + (t + s) • d = (p + t • d) + s • d := by module
      _ = p := by rw [hq', hp']
      _ = p + 0 := (add_zero p).symm
  rcases smul_eq_zero.mp hsum with hscalar | hd
  · have ht0 : t = 0 := by linarith [hs.1, ht.1]
    simpa only [ht0, zero_smul, add_zero] using hq'
  · simpa only [hd, smul_zero, add_zero] using hq'
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
section Faces
variable {I : Type*} (face : I → auq d6)
  (F : I → Qj d6 d6)
  (b : I → AffineBasis (Fin 3) ℝ d6)
  (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
  (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
  (fq : ∀ i k, ((face i).boundary k).map = F i ∘
    adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
  (cW : ∀ i j, i ≠ j → (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
include hsource o7 fq cW
theorem uKy
    (p q r : I × Fin 3)
    (hpq : au9 face p.1 p.2 = au9 face q.1 q.2)
    (hpr : au9 face p.1 p.2 = au9 face r.1 r.2) :
    p = q ∨ p = r ∨ q = r := by
  by_cases oGr : p = q
  · exact Or.inl oGr
  by_cases hpre : p = r
  · exact Or.inr (Or.inl hpre)
  by_cases oGs : q = r
  · exact Or.inr (Or.inr oGs)
  exfalso
  have q7 {u v : I × Fin 3} (huv : u ≠ v)
      (he : au9 face u.1 u.2 = au9 face v.1 v.2) : u.1 ≠ v.1 := by
    intro h
    apply huv
    apply Prod.ext h
    apply Euler.gpo face F b hsource fq v.1
    simpa only [h] using he
  have hpqf := q7 oGr hpq
  have uKz := q7 (Ne.symm hpre) hpr.symm
  have uKA := q7 (Ne.symm oGs) (hpr.symm.trans hpq)
  let x := ((face p.1).boundary p.2).map (1 / 2 : ℝ)
  have aga : x ∈ interior ((face p.1).carrier ∪ (face q.1).carrier) :=
    oF6 (face p.1) (face q.1) (F p.1) (F q.1)
      (b p.1) (b q.1) (hsource p.1) (hsource q.1) (o7 p.1) (o7 q.1)
      (fq p.1) (fq q.1) (cW _ _ hpqf) p.2 q.2
      ((dkW face _ _ _ _).mp hpq) (by norm_num)
  have hxr : x ∈ (face r.1).carrier := by
    apply (face r.1).aoL.frontier_subset
    apply (face r.1).aPE r.2
    rw [← (dkW face _ _ _ _).mp hpr]
    exact mem_image_of_mem _ (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
  have hdisjoint : Disjoint (interior (face r.1).carrier)
      (interior ((face p.1).carrier ∪ (face q.1).carrier)) := by
    apply disjoint_left.mpr
    intro z hz uKB
    rcases interior_subset uKB with hzp | hzq
    · exact (cW _ _ uKz ⟨interior_subset hz, hzp⟩).2 hz
    · exact (cW _ _ uKA ⟨interior_subset hz, hzq⟩).2 hz
  have hreg : closure (interior (face r.1).carrier) = (face r.1).carrier := by
    rw [o7]
    exact ckN (F r.1) (b r.1) (hsource r.1)
  have hclosed := hdisjoint.closure_left isOpen_interior
  rw [hreg] at hclosed
  exact disjoint_left.mp hclosed hxr aga
theorem uKC [Finite I]
    (e : aSA face) :
    Nat.card {p : I × Fin 3 // au9 face p.1 p.2 = e} = 1 ∨
      Nat.card {p : I × Fin 3 // au9 face p.1 p.2 = e} = 2 := by
  classical
  let A := {p : I × Fin 3 // au9 face p.1 p.2 = e}
  let _ := Fintype.ofFinite A
  let a : A := ⟨e.out, Quotient.out_eq e⟩
  by_cases hex : ∃ b : A, b ≠ a
  · obtain ⟨d, hda⟩ := hex
    have had : a ≠ d := Ne.symm hda
    have huniv : (Finset.univ : Finset A) = {a, d} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases uKy face F b hsource o7 fq
        cW a.1 d.1 c.1 (a.2.trans d.2.symm) (a.2.trans c.2.symm) with h | h | h
      · exact False.elim (had (Subtype.ext h))
      · exact Or.inl (Subtype.ext h.symm)
      · exact Or.inr (Subtype.ext h.symm)
    right
    change Nat.card A = 2
    rw [Nat.card_eq_fintype_card, Fintype.card, huniv, Finset.card_pair had]
  · have huniv : (Finset.univ : Finset A) = {a} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      by_contra hca
      exact hex ⟨c, hca⟩
    left
    change Nat.card A = 1
    rw [Nat.card_eq_fintype_card, Fintype.card, huniv, Finset.card_singleton]
theorem uJs [Finite I] :
    3 * Nat.card I + Nat.card {e : aSA face //
      Nat.card {p : I × Fin 3 // au9 face p.1 p.2 = e} = 1} =
      2 * Nat.card (aSA face) := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite (aSA face)
  let slot (p : I × Fin 3) := au9 face p.1 p.2
  have uKD : (∑ e : aSA face, Nat.card {p : I × Fin 3 // slot p = e}) =
      3 * Nat.card I := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv slot)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_prod,
      Fintype.card_fin, Nat.mul_comm] using h
  have uKE : (∑ e : aSA face,
      if Nat.card {p : I × Fin 3 // slot p = e} = 1 then (1 : ℕ) else 0) =
      Nat.card {e : aSA face // Nat.card {p : I × Fin 3 // slot p = e} = 1} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [Finset.sum_boole, Nat.cast_id]
  have hsum : (∑ e : aSA face,
      (Nat.card {p : I × Fin 3 // slot p = e} +
        if Nat.card {p : I × Fin 3 // slot p = e} = 1 then 1 else 0)) =
      ∑ _e : aSA face, 2 := by
    apply Finset.sum_congr rfl
    intro e _
    rcases uKC face F b hsource o7
      fq cW e with h | h <;> simp only [slot, h] <;> norm_num
  rw [Finset.sum_add_distrib, uKD, uKE] at hsum
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Nat.mul_comm, Nat.cast_id, slot] using hsum
end Faces
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
namespace PoincareMT
theorem uNs
    {base alpha beta : ℝ → d6} {D A B : ℝ}
    {U : Set d6} (C : dQC base alpha beta D A B U)
    (aM6 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base s = alpha t → s = 0 ∧ t = 0)
    (aO8 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base s = beta t → s = D ∧ t = 0)
    (ao6 : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, alpha s = beta t → s = A ∧ t = B)
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B)) :
    Disjoint (C.carrier 0) (beta '' Icc 0 B) ∧
      Disjoint (C.carrier 1) (alpha '' Icc 0 A) ∧
      Disjoint (C.carrier 2) (base '' Icc 0 D) := by
  have h0D : C.radius 0 < D := C.fMa 0
  have h0A : C.radius 0 < A := C.fMb 0
  have h1D : C.radius 1 < D := C.fMa 1
  have h1B : C.radius 1 < B := C.fMb 1
  have h2A : C.radius 2 < A := C.fMa 2
  have h2B : C.radius 2 < B := C.fMb 2
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · rintro _ hp ⟨t, ht, rfl⟩
    have hpf : beta t ∈ frontier U := cW ▸ Or.inr (Or.inr ⟨t, ht, rfl⟩)
    rcases (C.b5F 0).subset ⟨hp, hpf⟩ with h | h
    · obtain ⟨s, hs, heq⟩ := h
      have he := (aO8 s ⟨hs.1, hs.2.trans h0D.le⟩ t ht heq).1
      linarith only [he, hs.2, h0D]
    · obtain ⟨s, hs, heq⟩ := h
      have he := (ao6 s ⟨hs.1, hs.2.trans h0A.le⟩ t ht heq).1
      linarith only [he, hs.2, h0A]
  · rintro _ hp ⟨t, ht, rfl⟩
    have hpf : alpha t ∈ frontier U := cW ▸ Or.inr (Or.inl ⟨t, ht, rfl⟩)
    rcases (C.b5F 1).subset ⟨hp, hpf⟩ with h | h
    · obtain ⟨s, hs, heq⟩ := h
      have hDs : D - s ∈ Icc 0 D :=
        ⟨by linarith only [hs.2, h1D], by linarith only [hs.1]⟩
      have he := (aM6 (D - s) hDs t ht heq).1
      linarith only [he, hs.2, h1D]
    · obtain ⟨s, hs, heq⟩ := h
      have he := (ao6 t ht s ⟨hs.1, hs.2.trans h1B.le⟩ heq.symm).2
      linarith only [he, hs.2, h1B]
  · rintro _ hp ⟨t, ht, rfl⟩
    have hpf : base t ∈ frontier U := cW ▸ Or.inl ⟨t, ht, rfl⟩
    rcases (C.b5F 2).subset ⟨hp, hpf⟩ with h | h
    · obtain ⟨s, hs, heq⟩ := h
      have hAs : A - s ∈ Icc 0 A :=
        ⟨by linarith only [hs.2, h2A], by linarith only [hs.1]⟩
      have he := (aM6 t ht (A - s) hAs heq.symm).2
      linarith only [he, hs.2, h2A]
    · obtain ⟨s, hs, heq⟩ := h
      have hBs : B - s ∈ Icc 0 B :=
        ⟨by linarith only [hs.2, h2B], by linarith only [hs.1]⟩
      have he := (aO8 t ht (B - s) hBs heq.symm).2
      linarith only [he, hs.2, h2B]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric Complex
open scoped Topology ContDiff Manifold
namespace PoincareMT.avb
open amO atB
theorem t2A
    {M : Type*} [TopologicalSpace M] [ChartedSpace lQ M]
    [IsManifold (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
    (D : aO g) {f q : aW → M} {R : ℝ} (hR : 0 < R)
    (hf : ContMDiffOn (𝓡 2) (𝓡 3) ∞ f (ball (0 : aW) 1))
    (ai3 : ∀ z ∈ ball (0 : aW) 1, b91 D f z = 0)
    (hq : ContinuousOn q (closedBall (0 : aW) R))
    {p : ℂ} (hp : ‖p‖ = 1)
    (heq : EqOn q (f ∘ aoX p)
      (ball (0 : aW) R ∩ {z | 0 < z 1})) :
    let c := chartAt lQ (q 0)
    let H := c ∘ q
    let K := H ∘ orthonormalBasisOneI.repr
    ∃ (gE : RiemannianMetric 3 lQ) (DE : aO gE) (r : ℝ),
      0 < r ∧ r ≤ R ∧ MapsTo q (closedBall (0 : aW) r) c.source ∧
      ContinuousOn H (closedBall (0 : aW) r) ∧
      ContDiffOn ℝ ∞ H (ball (0 : aW) r ∩ {z | 0 < z 1}) ∧
      (∀ z ∈ closedBall (0 : aW) r, ∀ᶠ y in 𝓝 (H z), ∀ a b : lQ,
        gE.inner y a b = g.inner (c.symm y)
          (mfderiv (𝓡 3) (𝓡 3) c.symm y a)
          (mfderiv (𝓡 3) (𝓡 3) c.symm y b)) ∧
      ∀ z ∈ ball (0 : ℂ) r ∩ {z | 0 < z.im},
        ahO (amD K) z = bfp DE K z (amD K z) := by
  let c := chartAt lQ (q 0)
  let H := c ∘ q
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let K := H ∘ e
  obtain ⟨gE, DE, hE⟩ := fIT g (q 0)
  have d7 : ∀ᶠ y in 𝓝 (H 0), ∀ a b : lQ,
      gE.inner y a b = g.inner (c.symm y)
        (mfderiv (𝓡 3) (𝓡 3) c.symm y a)
        (mfderiv (𝓡 3) (𝓡 3) c.symm y b) := by
    simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, c, H,
      Function.comp_apply, id_eq] using hE
  obtain ⟨V, asj, hVopen, h0V⟩ := _root_.mem_nhds_iff.mp d7
  have h0R : (0 : aW) ∈ closedBall 0 R := mem_closedBall_self hR.le
  have oqF : q 0 ∈ c.source := mem_chart_source lQ (q 0)
  have hc0 : ContinuousAt c (q 0) :=
    c.continuousOn.continuousAt (c.open_source.mem_nhds oqF)
  have hsource : ∀ᶠ z in 𝓝[closedBall (0 : aW) R] 0, q z ∈ c.source :=
    hq 0 h0R (c.open_source.mem_nhds oqF)
  have htarget : ∀ᶠ z in 𝓝[closedBall (0 : aW) R] 0, H z ∈ V :=
    (hc0.comp_continuousWithinAt (hq 0 h0R)) (hVopen.mem_nhds h0V)
  obtain ⟨O, hO, b0w⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hsource.and htarget)
  obtain ⟨eta, jh, fI1⟩ := Metric.mem_nhds_iff.mp hO
  let r := min R (eta / 2)
  have hr : 0 < r := lt_min hR (half_pos jh)
  have hrR : r ≤ R := min_le_left _ _
  have fd1 : r < eta := (min_le_right _ _).trans_lt (by linarith)
  have hcap (z : aW) (hz : z ∈ closedBall 0 r) : q z ∈ c.source ∧ H z ∈ V :=
    b0w ⟨fI1 (closedBall_subset_ball fd1 hz), closedBall_subset_closedBall hrR hz⟩
  let U := ball (0 : aW) r ∩ {z | 0 < z 1}
  have hUR : U ⊆ ball (0 : aW) R ∩ {z | 0 < z 1} :=
    inter_subset_inter_left _ (ball_subset_ball hrR)
  have hP : MapsTo (aoX p) U (ball (0 : aW) 1) := by
    intro z hz
    rw [mem_ball_zero_iff, d6d hp, Real.exp_lt_one_iff]
    exact neg_neg_of_pos hz.2
  have hqs : ContMDiffOn (𝓡 2) (𝓡 3) ∞ q U :=
    (hf.comp (bWn p).contMDiff.contMDiffOn hP).congr
      (heq.mono hUR)
  have hHc : ContinuousOn H (closedBall 0 r) := c.continuousOn.comp
    (hq.mono (closedBall_subset_closedBall hrR)) (fun z hz => (hcap z hz).1)
  have hHs : ContDiffOn ℝ ∞ H U :=
    (contMDiffOn_chart.comp hqs (fun z hz => (hcap z (ball_subset_closedBall hz.1)).1)).contDiffOn
  have cr9 (z : aW) (hz : z ∈ closedBall 0 r) :
      ∀ᶠ y in 𝓝 (H z), ∀ a b : lQ,
        gE.inner y a b = g.inner (c.symm y)
          (mfderiv (𝓡 3) (𝓡 3) c.symm y a)
          (mfderiv (𝓡 3) (𝓡 3) c.symm y b) :=
    mem_of_superset (hVopen.mem_nhds (hcap z hz).2) asj
  refine ⟨gE, DE, r, hr, hrR, (fun z hz => (hcap z hz).1), hHc, hHs, cr9, ?_⟩
  let G := c ∘ f
  let W0 := ball (0 : aW) 1 ∩ f ⁻¹' c.source
  have hW0 : IsOpen W0 := hf.continuousOn.isOpen_inter_preimage isOpen_ball c.open_source
  have hG0 : ContDiffOn ℝ ∞ G W0 :=
    (contMDiffOn_chart.comp (hf.mono inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  let W := W0 ∩ G ⁻¹' V
  have hW : IsOpen W := hG0.continuousOn.isOpen_inter_preimage hW0 hVopen
  have hG : ContDiffOn ℝ ∞ G W := hG0.mono inter_subset_left
  have aQ4 (z : aW) (hz : z ∈ W) :
      (∑ i : Fin 2, fderiv ℝ (fderiv ℝ G) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) +
        ∑ i : Fin 2, ak2.ajw DE (G z)
          (fderiv ℝ G z (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (fderiv ℝ G z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0 := by
    exact ak2.k2k D DE (q 0) isOpen_ball hf hz.1.1 hz.1.2
      (mem_of_superset (hVopen.mem_nhds hz.2) asj) (ai3 z hz.1.1)
  let T := ball (0 : ℂ) r ∩ {z | 0 < z.im}
  have hT : IsOpen T := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have heU (z : ℂ) (hz : z ∈ T) : e z ∈ U := by
    constructor
    · simpa only [mem_ball_zero_iff, e, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        orthonormalBasisOneI.repr.norm_map] using hz.1
    · change 0 < (orthonormalBasisOneI.repr z) 1
      simpa only [orthonormalBasisOneI_repr_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, mem_ofPred_eq] using hz.2
  have hPe (z : ℂ) : aoX p (e z) = e (awh p z) := by
    simp only [aoX, e, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.symm_apply_apply]
  have hmap : MapsTo (awh p) T (e ⁻¹' W) := by
    intro z hz
    have hzU := heU z hz
    have hqeq : q (e z) = f (e (awh p z)) := by
      simpa only [Function.comp_apply, hPe] using heq (hUR hzU)
    have cQ := hcap (e z) (ball_subset_closedBall hzU.1)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hPe]
      exact hP hzU
    · change f (e (awh p z)) ∈ c.source
      rw [← hqeq]
      exact cQ.1
    · change c (f (e (awh p z))) ∈ V
      simpa only [H, Function.comp_apply, hqeq] using cQ.2
  have hWe : IsOpen (e ⁻¹' W) := hW.preimage e.continuous
  have t5d : ContDiffOn ℝ ∞ (G ∘ e) (e ⁻¹' W) :=
    hG.comp e.contDiff.contDiffOn (fun _ hz => hz)
  have t5e (z : ℂ) (hz : z ∈ e ⁻¹' W) :
      ahO (amD (G ∘ e)) z =
        bfp DE (G ∘ e) z (amD (G ∘ e) z) :=
    jrQ DE (hG.contDiffAt (hW.mem_nhds hz)) (aQ4 _ hz)
  let J := (G ∘ e) ∘ awh p
  have hKJ : EqOn K J T := by
    intro z hz
    change c (q (e z)) = c (f (e (awh p z)))
    congr 1
    simpa only [Function.comp_apply, hPe] using heq (hUR (heU z hz))
  intro z hz
  change ahO (amD K) z = bfp DE K z (amD K z)
  have hj := ols DE hWe hT t5d
    (gsI p).contDiffOn hmap t5e hz
  have iJ : K =ᶠ[𝓝 z] J := by
    filter_upwards [hT.mem_nhds hz] with w hw
    exact hKJ hw
  have oR : amD K =ᶠ[𝓝 z] amD J := by
    filter_upwards [iJ.fderiv (𝕜 := ℝ)] with w hw
    simp only [amD, hw]
  have hbar : ahO (amD K) z = ahO (amD J) z :=
    congrArg bfo oR.fderiv_eq
  have a7E : bfp DE K z = bfp DE J z := by
    simp only [bfp, iJ.self_of_nhds, iJ.fderiv_eq]
  rw [hbar, a7E, oR.self_of_nhds]
  exact hj
end PoincareMT.avb
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff SchwartzMap
namespace PoincareMT.avb
private theorem t2t :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ t, |deriv Real.smoothTransition t| ≤ B) ∧
      ∀ t, t ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition t = 0 := by
  have hc : Ql (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  have hzero (t : ℝ) (ht : t ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition t = 0 := by
    have ht' : t < 0 ∨ 1 < t := by
      by_cases h : t < 0
      · exact Or.inl h
      · exact Or.inr (lt_of_not_ge (fun hh => ht ⟨le_of_not_gt h, hh⟩))
    rcases ht' with h | h
    · have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds h] with x hx
        exact Real.smoothTransition.zero_of_nonpos hx.le
      rw [heq.deriv_eq, deriv_const]
    · have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds h] with x hx
        exact Real.smoothTransition.one_of_one_le hx.le
      rw [heq.deriv_eq, deriv_const]
  refine ⟨max B 0, le_max_right _ _, ?_, hzero⟩
  intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have hb : |deriv Real.smoothTransition t| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB t ht
    exact hb.trans (le_max_left _ _)
  · rw [hzero t ht, abs_zero]
    exact le_max_right _ _
private theorem t2u
    (test : 𝓢(aW, ℝ)) (hc : Qp test) {R : ℝ}
    (hs : tsupport test ⊆ ball (0 : aW) R)
    (hzero : ∀ z : aW, z 1 = 0 → test z = 0) :
    ∃ (tests : ℕ → 𝓢(aW, ℝ)) (B V : ℝ), 0 ≤ B ∧ 0 ≤ V ∧
      (∀ n, Qp (tests n) ∧
        tsupport (tests n) ⊆ ball (0 : aW) R ∩ {z | 0 < z 1}) ∧
      (∀ n z, ‖tests n z‖ ≤ V) ∧
      (∀ n z i, ‖fderiv ℝ (tests n) z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤ B) ∧
      ∀ z : aW, 0 < z 1 → ∀ᶠ n in atTop, (tests n : aW → ℝ) =ᶠ[𝓝 z] test := by
  obtain ⟨B, hB, hBD, t2v⟩ := t2t
  let L : NNReal := ⟨SchwartzMap.seminorm ℝ 0 1 test, apply_nonneg _ _⟩
  have hDL (z : aW) : ‖fderiv ℝ test z‖ ≤ (L : ℝ) := by
    change ‖fderiv ℝ test z‖ ≤ SchwartzMap.seminorm ℝ 0 1 test
    simpa only [norm_iteratedFDeriv_one] using test.norm_iteratedFDeriv_le_seminorm ℝ 1 z
  have zO : LipschitzWith L test :=
    lipschitzWith_of_nnnorm_fderiv_le test.differentiable
      (fun z => NNReal.coe_le_coe.mp (hDL z))
  have hvalue (z : aW) : |test z| ≤ (L : ℝ) * |z 1| := by
    let y := z - z 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1
    have hy : y 1 = 0 := by simp [y, EuclideanSpace.basisFun_apply]
    have hd : dist z y = |z 1| := by
      rw [dist_eq_norm, show z - y = z 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 by
        dsimp only [y]; abel, norm_smul, Real.norm_eq_abs,
        (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one]
    simpa only [hzero y hy, dist_zero_right, Real.norm_eq_abs, hd] using zO.dist_le_mul z y
  let k := fun n : ℕ => (n : ℝ) + 1
  let oF := fun n (z : aW) => Real.smoothTransition (k n * z 1 - 1)
  have hk (n : ℕ) : 0 < k n := by dsimp only [k]; positivity
  have alb (n : ℕ) : ContDiff ℝ ∞ (oF n) := by
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub
        contDiff_const)
  have hcompact (n : ℕ) : Qp (fun z : aW => oF n z * test z) :=
    hc.mul_left
  let tests (n : ℕ) : 𝓢(aW, ℝ) :=
    (hcompact n).toSchwartzMap ((alb n).mul (test.smooth (⊤ : ℕ∞)))
  have clt (n : ℕ) (z : aW) : tests n z = oF n z * test z := rfl
  have dzR (n : ℕ) (z : aW) (i : Fin 2) :
      fderiv ℝ (tests n) z (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        oF n z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) +
          deriv Real.smoothTransition (k n * z 1 - 1) * k n *
            (EuclideanSpace.basisFun (Fin 2) ℝ i) 1 * test z := by
    have hlin := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      (x := z)).const_mul (k n) |>.sub_const 1
    have hh := (Real.smoothTransition.contDiffAt (x := k n * z 1 - 1) (n := 1)).differentiableAt
      one_ne_zero |>.hasDerivAt
    have hD := hh.comp_hasFDerivAt z hlin
    have hp := hD.mul test.differentiableAt.hasFDerivAt
    change fderiv ℝ
      ((Real.smoothTransition ∘ fun w : aW => k n * w 1 - 1) *
        (test : aW → ℝ)) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i) = _
    have heq := hp.fderiv
    simp only [EuclideanSpace.proj, PiLp.proj_apply] at heq
    rw [heq]
    simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, Function.comp_apply, oF]
    ring
  have k4E (n : ℕ) (z : aW) (i : Fin 2) :
      ‖fderiv ℝ (tests n) z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤
        (L : ℝ) + 2 * B * L := by
    have t2w : |oF n z| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have htB : |fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)| ≤ (L : ℝ) := by
      simpa only [Real.norm_eq_abs, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one,
        mul_one] using (ContinuousLinearMap.le_opNorm (fderiv ℝ test z)
          (EuclideanSpace.basisFun (Fin 2) ℝ i)).trans
          (mul_le_mul_of_nonneg_right (hDL z)
            (norm_nonneg (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    have fO : |oF n z * fderiv ℝ test z
        (EuclideanSpace.basisFun (Fin 2) ℝ i)| ≤ (L : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul t2w htB (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have kJ : |deriv Real.smoothTransition (k n * z 1 - 1) * k n *
        (EuclideanSpace.basisFun (Fin 2) ℝ i) 1 * test z| ≤ 2 * B * L := by
      by_cases hz : k n * z 1 - 1 ∈ Icc (0 : ℝ) 1
      · have hzpos : 0 ≤ z 1 := by nlinarith [hz.1, hk n]
        have jg : k n * |z 1| ≤ 2 := by rw [abs_of_nonneg hzpos]; linarith [hz.2]
        have hbasis : |(EuclideanSpace.basisFun (Fin 2) ℝ i) 1| ≤ 1 := by
          fin_cases i <;> norm_num [EuclideanSpace.basisFun_apply]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hk n)]
        calc
          _ ≤ (B * k n * 1) * ((L : ℝ) * |z 1|) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hBD _) (hk n).le)
              hbasis (abs_nonneg _) (mul_nonneg hB (hk n).le))
              (hvalue z) (abs_nonneg _) (by positivity)
          _ = (B * L) * (k n * |z 1|) := by ring
          _ ≤ (B * L) * 2 := mul_le_mul_of_nonneg_left jg (by positivity)
          _ = _ := by ring
      · rw [t2v _ hz, zero_mul, zero_mul, zero_mul, abs_zero]
        positivity
    rw [dzR, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add fO kJ)
  refine ⟨tests, (L : ℝ) + 2 * B * L, SchwartzMap.seminorm ℝ 0 0 test,
    by positivity, apply_nonneg _ _, ?_, ?_, k4E, ?_⟩
  · intro n
    have hsup : tsupport (tests n) ⊆ tsupport test := by
      exact tsupport_mul_subset_right
    have ju : tsupport (tests n) ⊆ {z : aW | 1 ≤ k n * z 1} := by
      apply closure_minimal
      · intro z hz
        by_contra h
        change ¬1 ≤ k n * z 1 at h
        have hh : k n * z 1 - 1 ≤ 0 := by linarith [not_le.mp h]
        apply hz
        rw [clt, show oF n z = 0 from Real.smoothTransition.zero_of_nonpos hh, zero_mul]
      · exact isClosed_le continuous_const
          (continuous_const.mul (EuclideanSpace.proj 1).continuous)
    refine ⟨hcompact n, ?_⟩
    intro z hz
    have hh : 1 ≤ k n * z 1 := ju hz
    exact ⟨hs (hsup hz), by have := hk n; change 0 < z 1; nlinarith⟩
  · intro n z
    rw [clt, norm_mul]
    have hh : ‖oF n z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans
      (by simpa only [one_mul] using test.norm_le_seminorm ℝ z)
  · intro z hz
    obtain ⟨n0, hn0⟩ := exists_nat_gt (2 / z 1)
    filter_upwards [eventually_ge_atTop n0] with n hn
    have ju : 2 < k n * z 1 := by
      have hh := (div_lt_iff₀ hz).mp hn0
      have hnn : (n0 : ℝ) ≤ n := Nat.cast_le.mpr hn
      dsimp only [k]
      nlinarith
    have iJ : ∀ᶠ w in 𝓝 z, 2 < k n * w 1 :=
      (continuous_const.mul (EuclideanSpace.proj 1).continuous).continuousAt.eventually
        (Ioi_mem_nhds ju)
    filter_upwards [iJ] with w hw
    rw [clt, show oF n w = 1 from
      Real.smoothTransition.one_of_one_le (by linarith), one_mul]
theorem t2x {R : ℝ}
    (D : Fin 2 → aW → ℝ) (f : aW → ℝ)
    (hD : ∀ i, IntegrableOn (D i) (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (hf : IntegrableOn f (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (heq : ∀ test : 𝓢(aW, ℝ), Qp test →
      tsupport test ⊆ ball (0 : aW) R ∩ {z | 0 < z 1} →
      (∫ z in ball (0 : aW) R ∩ {z | 0 < z 1},
        ∑ i : Fin 2, D i z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
          -(∫ z in ball (0 : aW) R ∩ {z | 0 < z 1}, f z * test z))
    (test : 𝓢(aW, ℝ)) (hc : Qp test)
    (hs : tsupport test ⊆ ball (0 : aW) R)
    (hzero : ∀ z : aW, z 1 = 0 → test z = 0) :
    (∫ z in ball (0 : aW) R ∩ {z | 0 < z 1},
      ∑ i : Fin 2, D i z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        -(∫ z in ball (0 : aW) R ∩ {z | 0 < z 1}, f z * test z) := by
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  have hU : MeasurableSet U := measurableSet_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  obtain ⟨tests, B, V, hB, hV, clt, hvalue, hder, htend⟩ :=
    t2u test hc hs hzero
  have hleft : Tendsto (fun n => ∫ z in U, ∑ i : Fin 2,
      D i z * fderiv ℝ (tests n) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) atTop
      (𝓝 (∫ z in U, ∑ i : Fin 2,
        D i z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i))) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ∑ i : Fin 2, ‖D i z‖ * B)
    · intro n
      apply Finset.aestronglyMeasurable_fun_sum
      intro i _
      exact (hD i).1.mul
        ((((tests n).smooth 1).continuous_fderiv one_ne_zero).clm_apply
          (continuous_const (y := EuclideanSpace.basisFun (Fin 2) ℝ i))).aestronglyMeasurable
    · exact integrable_finsetSum _ fun i _ => (hD i).norm.mul_const B
    · intro n
      exact ae_of_all _ fun z => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hder n z i) (norm_nonneg _))
    · filter_upwards [ae_restrict_mem hU] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [htend z hz.2] with n hn
      exact Finset.sum_congr rfl fun i _ => by rw [hn.fderiv_eq]
  have hright : Tendsto (fun n => ∫ z in U, f z * tests n z) atTop
      (𝓝 (∫ z in U, f z * test z)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖ * V)
    · intro n
      exact hf.1.mul (tests n).continuous.aestronglyMeasurable
    · exact hf.norm.mul_const V
    · intro n
      exact ae_of_all _ fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hvalue n z) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem hU] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [htend z hz.2] with n hn
      rw [hn.self_of_nhds]
  exact tendsto_nhds_unique hleft
    (hright.neg.congr (fun n => (heq (tests n) (clt n).1 (clt n).2).symm))
end PoincareMT.avb
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
  d5.measurableSpace d5.borelSpace d5.abd
theorem yO2
    (hC : kD.{u}) :
    ∃ adu : ℝ, 0 < adu ∧ adu ≤ 1 / 200 ∧
      ∀ {S : aew.{u}} {T : ℝ}, 0 < T →
      ∀ (G : ab9 S (Ioc (-T) 0))
        (aTM : bY 3 G.limit.carrier.carrier (Icc (-T) 0)),
        G.limit.carrier.aio (aTM.metric (-T)) →
        (∀ x, (aTM.connection (-T)).aaO x) →
        (∀ A : ℝ, 0 < A →
          ∀ U : TopologicalSpace.Opens G.limit.carrier.carrier,
            (U : Set G.limit.carrier.carrier) =
              (G.limit.flow.metric 0).ball G.limit.base A →
            ∃ delta : ℝ, 0 < delta ∧
              ∃ F : bY 3 U (Icc (-(T + delta)) 0),
                (∀ (x : U) (v w : Qg (𝓡 3) x),
                  (F.metric (-T)).inner x v w =
                    (aTM.metric (-T)).inner x.val
                      (mfderiv (𝓡 3) (𝓡 3)
                        (Subtype.val : U → G.limit.carrier.carrier) x v)
                      (mfderiv (𝓡 3) (𝓡 3)
                        (Subtype.val : U → G.limit.carrier.carrier) x w)) ∧
                ∀ t ∈ Icc (-(T + delta)) 0, ∀ x : U,
                  (F.connection t).aaO x) →
      ∀ (eta C : ℝ), 0 < eta → eta ≤ adu →
        (∀ x, 4 < (aTM.connection (-T)).aF x →
          (∃ N : d9 (aTM.metric (-T)), N.epsilon = eta ∧
            (aTM.connection (-T)).aF x ≤
              max 1 C * (aTM.connection (-T)).aF N.center) ∨
            Qk (univ : Set G.limit.carrier.carrier)) →
        ∃ B : ℝ, 4 ≤ B ∧ ∀ x, (aTM.connection (-T)).aF x ≤ B := by
  classical
  obtain ⟨adu, aqQ, cQ, hbound⟩ :=
    p8Z.{u, u, 0}
  refine ⟨adu, aqQ, cQ, ?_⟩
  intro S T hT G aTM hcomplete yZ hlocal eta C jh fXY ae8
  let M := G.limit.carrier.carrier
  let : Qq M := G.limit.connectedSpace
  let g0 := G.limit.flow.metric 0
  let D := aTM.connection (-T)
  by_cases nW : ∀ x : M, D.aF x ≤ 4
  · exact ⟨4, le_rfl, nW⟩
  push Not at nW
  obtain ⟨p, hp⟩ := nW
  have aBm : D.iQ p ≠ 0 := by
    intro hz
    have hs := D.bkD p
    rw [hz, mul_zero] at hs
    linarith [le_abs_self (D.aF p)]
  have mf5 (r : ℝ) : IsOpen (g0.ball G.limit.base r) := by
    let : Bundle.RiemannianBundle (Qg (𝓡 3) : M → Type _) :=
      ⟨g0.toRiemannianMetric⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
    change IsOpen {x : M | edist G.limit.base x < ENNReal.ofReal r}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  let U (j : ℕ) : TopologicalSpace.Opens M :=
    ⟨g0.ball G.limit.base (j + 1), mf5 (j + 1)⟩
  have hbase (j : ℕ) : G.limit.base ∈ (U j : Set M) := by
    change g0.edist G.limit.base G.limit.base < ENNReal.ofReal (j + 1)
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < j + 1)
  let : ∀ j, Qq (U j) := fun j => Subtype.connectedSpace
    ⟨⟨G.limit.base, hbase j⟩, g0.isPreconnected_ball G.limit.base (j + 1)⟩
  let e (j : ℕ) : U j → M := Subtype.val
  have he (j : ℕ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e j) :=
    Poincare.auM (𝓡 3) (U j)
  choose delta hdelta F d7 hsign using fun j : ℕ =>
    hlocal (j + 1) (by positivity : (0 : ℝ) < j + 1) (U j) rfl
  have hshift (j : ℕ) :
      (fun s : ℝ => s + -T) '' Icc (-(delta j)) 0 ⊆ Icc (-(T + delta j)) 0 := by
    rintro _ ⟨s, hs, rfl⟩
    constructor <;> linarith [hs.1, hs.2]
  have hne (j : ℕ) : (Icc (-(delta j)) (0 : ℝ)).Nontrivial :=
    ⟨-(delta j), ⟨le_rfl, by linarith [hdelta j]⟩,
      0, ⟨by linarith [hdelta j], le_rfl⟩, by linarith [hdelta j]⟩
  let gLJ (j : ℕ) := (F j).translate (-T) (hshift j) ordConnected_Icc (hne j)
  have yO3 (j : ℕ) (t : ℝ) (ht : t ∈ Icc (-(delta j)) 0) (x : U j) :
      ((gLJ j).connection t).aaO x :=
    hsign j (t + -T) (hshift j (mem_image_of_mem _ ht)) x
  have yO4 (j : ℕ) (x : U j) (v w : Qg (𝓡 3) x) :
      ((gLJ j).metric 0).inner x v w = (aTM.metric (-T)).inner (e j x)
        (mfderiv (𝓡 3) (𝓡 3) (e j) x v)
        (mfderiv (𝓡 3) (𝓡 3) (e j) x w) := by
    simpa only [gLJ, bY.translate, zero_add] using d7 j x v w
  have hcover (x : M) : ∃ j, x ∈ (U j : Set M) := by
    obtain ⟨j, hj⟩ := exists_nat_gt ((g0.edist G.limit.base x).toReal)
    refine ⟨j, ?_⟩
    change g0.edist G.limit.base x < ENNReal.ofReal (j + 1)
    apply (ENNReal.lt_ofReal_iff_toReal_lt (g0.edist_ne_top G.limit.base x)).mpr
    linarith
  have hmono {i j : ℕ} (hij : i ≤ j) : (U i : Set M) ⊆ U j := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.add_le_add_right hij 1))
  have w7 (x y : M) : ∃ j,
      x ∈ range (e j) ∧ p ∈ range (e j) ∧ y ∈ range (e j) := by
    obtain ⟨i, hi⟩ := hcover x
    obtain ⟨j, hj⟩ := hcover p
    obtain ⟨k, hk⟩ := hcover y
    let n := max i (max j k)
    refine ⟨n, ⟨⟨x, hmono (le_max_left _ _) hi⟩, rfl⟩,
      ⟨⟨p, hmono ((le_max_left _ _).trans (le_max_right _ _)) hj⟩, rfl⟩,
      ⟨⟨y, hmono ((le_max_right _ _).trans (le_max_right _ _)) hk⟩, rfl⟩⟩
  have hsec : D.ahW := fun x v w =>
    D.aLF x (yZ x) v w
  obtain ⟨B, hB, hscalar, _hcurv⟩ := hbound
    (ι := ℕ) (N := fun j => U j) (M := M)
    hC
    (fun j => -(delta j)) (fun j => neg_neg_of_pos (hdelta j)) gLJ yO3
    D D.dPh hcomplete hsec e he yO4 p aBm w7
    eta C jh fXY ae8
  exact ⟨B, hB, hscalar⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem yRX :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 400 ∧
      ∀ (_hC : kD.{u})
        {S : aew.{u}}
        {epsilon aQJ kappa r0 mu : ℝ}
        (_H : bf6 S epsilon aQJ kappa r0 mu),
        epsilon ≤ oB → bDu S →
      ∀ (G : bep
          (ba7 S) (bDz S) 1),
        G.f9.aio G.adP →
      ∀ D : aO G.adP,
        ∃ B : ℝ, 4 ≤ B ∧
          (∀ x : G.f9.carrier, D.aF x ≤ B) ∧
          ∀ x : G.f9.carrier, |D.iQ x| ≤ 13 * B := by
  classical
  obtain ⟨qaa, ySo, ySp, b1Y⟩ :=
    ySq.{u}
  obtain ⟨mg2, ySr, _hBoundSmall, gHa⟩ :=
    p8Z.{0, 0, 0}
  refine ⟨min qaa (mg2 / 2), lt_min ySo (half_pos ySr),
    (min_le_left _ _).trans ySp, ?_⟩
  intro hC S epsilon aQJ kappa r0 mu H hepsilon hbound G hcomplete D
  let : Qq G.f9.carrier :=
    connectedSpace_iff_univ.mpr G.f9.connected
  let Y (j : ℕ) : TopologicalSpace.Opens G.f9.carrier :=
    ⟨G.exhaustion j, G.ae9 j⟩
  let : ∀ j, Qq (Y j) :=
    fun j => Subtype.connectedSpace (G.bhm j)
  let e (j : ℕ) : Y j → G.f9.carrier := Subtype.val
  have he (j : ℕ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e j) :=
    Poincare.auM (𝓡 3) (Y j)
  have agz (j : ℕ) :
      ∃ tau : ℝ, 0 < tau ∧ ∃ F : bY 3 (Y j) (Icc (-tau) 0),
        F.metric 0 = G.adP.atF (e j) (he j) ∧
          ∀ t ∈ Icc (-tau) 0, ∀ z : Y j,
            (F.connection t).aaO z :=
    ySs hC H hbound G hcomplete j
  choose tau kB F yP yZ using agz
  have d7 (j : ℕ) (z : Y j) (v w : Qg (𝓡 3) z) :
      ((F j).metric 0).inner z v w = G.adP.inner (e j z)
        (mfderiv (𝓡 3) (𝓡 3) (e j) z v)
        (mfderiv (𝓡 3) (𝓡 3) (e j) z w) := by
    rw [yP j, RiemannianMetric.eod]
  have hsign (x : G.f9.carrier) : D.aaO x := by
    obtain ⟨j, hj⟩ := G.aoZ
      (show IsCompact ({x} : Set G.f9.carrier) from isCompact_singleton)
    let z : Y j := ⟨x, hj (mem_singleton x)⟩
    exact ((F j).connection 0).bOd
      D isOpen_univ (he j).contMDiff.contMDiffOn
      (fun y _ v w => d7 j y v w) (mem_univ z) |>.mp
        (yZ j 0 ⟨by linarith [kB j], le_rfl⟩ z)
  have hsec : D.ahW :=
    fun x v w => D.aLF x
      (hsign x) v w
  have aBm : D.iQ G.base ≠ 0 := by
    intro hzero
    have hnorm := D.glG G.base
    rw [qab S G D, hzero] at hnorm
    norm_num at hnorm
  have w7 (x y : G.f9.carrier) : ∃ j,
      x ∈ range (e j) ∧ G.base ∈ range (e j) ∧ y ∈ range (e j) := by
    have hcompact : Qk ({x, G.base, y} : Set G.f9.carrier) :=
      (isCompact_singleton.insert G.base).insert x
    obtain ⟨j, hj⟩ := G.aoZ hcompact
    refine ⟨j, ⟨⟨x, hj (by simp)⟩, rfl⟩,
      ⟨⟨G.base, hj (by simp)⟩, rfl⟩, ⟨⟨y, hj (by simp)⟩, rfl⟩⟩
  have ae8 (x : G.f9.carrier) (hx : 4 < D.aF x) :
      (∃ N : d9 G.adP, N.epsilon = 2 * epsilon ∧
        D.aF x ≤
          max 1 (2 * aQJ) * D.aF N.center) ∨
        Qk (univ : Set G.f9.carrier) := by
    rcases b1Y hC H (hepsilon.trans (min_le_left _ _)) hbound G hcomplete D x hx
      with ⟨N, hN, _hD, hratio⟩ | hcompact
    · exact Or.inl ⟨N, hN, hratio⟩
    · exact Or.inr hcompact
  have aEM : 2 * epsilon ≤ mg2 := by
    have hle := hepsilon.trans (min_le_right qaa (mg2 / 2))
    linarith
  exact gHa (ι := ℕ) (N := fun j => Y j)
    (M := G.f9.carrier) PoincareMT.aXQ.{0}
    (fun j => -tau j) (fun j => neg_neg_of_pos (kB j)) F yZ
    D D.dPh hcomplete hsec e he d7 G.base aBm w7
    (2 * epsilon) (2 * aQJ) (mul_pos (by norm_num) H.epsilon_pos)
    aEM ae8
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
theorem wbY (P : aXn.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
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
              ∀ᶠ k in atTop,
                ∃ B : nJ ((S.term (G.subsequence k)).flow.flow.metric 0),
                  B.epsilon = A.epsilon ∧ B.aan = C ∧
                  B.carrier = (fun x => ((e k).toFun (0, x)).2) '' A.carrier ∧
                  B.core = (fun x => ((e k).toFun (0, x)).2) '' A.core ∧
                  B.vQ = (fun x => ((e k).toFun (0, x)).2) '' A.vQ ∧
                  B.aa4 = (fun x => ((e k).toFun (0, x)).2) '' A.aa4 ∧
                  B.aqJ = A.aqJ ∧
                  B.connection = (S.term (G.subsequence k)).flow.flow.connection 0 := by
  obtain ⟨l8, aIk, _, aeF⟩ :=
    wbV P
  refine ⟨min l8 (1 / 400), lt_min aIk (by norm_num), min_le_right _ _, ?_⟩
  intro kappa aaS C₀ hC₀
  obtain ⟨C, hC, hcap⟩ := aeF kappa aaS C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro S G e hconv nT A hepsilon cSv
  have kL : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2 := by
    intro k s t x hs ht hx
    exact (nT k s hs x hx).trans (nT k t ht x hx).symm
  have cQ : A.epsilon < 1 / 200 :=
    (hepsilon.trans (min_le_right _ _)).trans_lt (by norm_num)
  have hcompact := A.djY (G.limit.flow.complete 0 le_rfl)
  have j6 : Qk (closure A.j9.carrier) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono A.aoh)
  have fq : Qk (closure A.tZ.carrier) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono A.aEz)
  apply hcap hconv nT A (hepsilon.trans (min_le_left _ _)) cSv
  · simpa only [A.afa] using
      hconv.inP kL A.j9 j6
        (by simpa only [A.afa] using cQ)
  · simpa only [A.aA0] using
      hconv.inP kL A.tZ fq
        (by simpa only [A.aA0] using cQ)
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
theorem peA (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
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
              ∀ᶠ k in atTop,
                ∃ B : nJ ((S.term (G.subsequence k)).flow.flow.metric 0),
                  B.epsilon = A.epsilon ∧ B.aan = C ∧
                  B.carrier = (fun x => ((e k).toFun (0, x)).2) '' A.carrier ∧
                  B.core = (fun x => ((e k).toFun (0, x)).2) '' A.core ∧
                  B.vQ = (fun x => ((e k).toFun (0, x)).2) '' A.vQ ∧
                  B.aa4 = (fun x => ((e k).toFun (0, x)).2) '' A.aa4 ∧
                  B.aqJ = A.aqJ ∧
                  B.connection = (S.term (G.subsequence k)).flow.flow.connection 0 := by
  obtain ⟨l8, aIk, _, aeF⟩ :=
    we1 P
  refine ⟨min l8 (1 / 400), lt_min aIk (by norm_num), min_le_right _ _, ?_⟩
  intro kappa aaS C₀ hC₀
  obtain ⟨C, hC, hcap⟩ := aeF kappa aaS C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro S G e hconv nT A hepsilon cSv
  have kL : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2 := by
    intro k s t x hs ht hx
    exact (nT k s hs x hx).trans (nT k t ht x hx).symm
  have cQ : A.epsilon < 1 / 200 :=
    (hepsilon.trans (min_le_right _ _)).trans_lt (by norm_num)
  have hcompact := A.djY (G.limit.flow.complete 0 le_rfl)
  have j6 : Qk (closure A.j9.carrier) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono A.aoh)
  have fq : Qk (closure A.tZ.carrier) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono A.aEz)
  apply hcap hconv nT A (hepsilon.trans (min_le_left _ _)) cSv
  · simpa only [A.afa] using
      hconv.inP kL A.j9 j6
        (by simpa only [A.afa] using cQ)
  · simpa only [A.aA0] using
      hconv.inP kL A.tZ fq
        (by simpa only [A.aA0] using cQ)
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
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
private theorem lsi (N : d9 g)
    {a b : ℝ} (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹)
    {T : Set M} (hT : IsPreconnected T)
    (nZ : (T ∩ N.region a b).Nonempty)
    (q7 : ∀ q : aZ,
      N.cO (q, a) ∉ T ∧ N.cO (q, b) ∉ T) :
    T ⊆ N.region a b := by
  let K := N.cO '' (univ ×ˢ Icc a b)
  have hK : Qk K := N.aOz ha hb
  have hreg : N.region a b ⊆ K := by
    intro x hx
    exact ⟨N.dD x, ⟨mem_univ _, hx.2.1.le, hx.2.2.le⟩,
      N.aif hx.1⟩
  apply hT.subset_of_closure_inter_subset (N.a5F a b) nZ
  rintro x ⟨hx, hxT⟩
  obtain ⟨z, hz, rfl⟩ := closure_minimal hreg hK.isClosed hx
  have aVF : z ∈ N.acG :=
    ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
  have hza : a < z.2 := lt_of_le_of_ne hz.2.1 (by
    intro heq
    have bgZ : z = (z.1, a) := Prod.ext rfl heq.symm
    exact (q7 z.1).1 (bgZ ▸ hxT))
  have hzb : z.2 < b := lt_of_le_of_ne hz.2.2 (by
    intro heq
    have bgZ : z = (z.1, b) := Prod.ext rfl heq
    exact (q7 z.1).2 (bgZ ▸ hxT))
  refine ⟨N.acj aVF, ?_⟩
  simpa only [N.aib aVF] using And.intro hza hzb
theorem pfo (N P : d9 g)
    (heq : P.epsilon = N.epsilon) (cQ : N.epsilon ≤ 1 / 10000)
    (aiw : closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ⊆ P.carrier)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ju : ∀ (q : aZ) (a : ℝ), a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ →
      -(1.1 : ℝ) * (N.epsilon⁻¹ - a) - 5 * Real.pi ≤
          σ * (P.dD (N.cO (q, a))).2 ∧
        σ * (P.dD (N.cO (q, a))).2 ≤
          -(0.9 : ℝ) * (N.epsilon⁻¹ - a) + 5 * Real.pi) :
    {y : M | y ∈ P.carrier ∧ -(0.08 : ℝ) * N.epsilon⁻¹ < σ * (P.dD y).2 ∧
      σ * (P.dD y).2 < -(0.02 : ℝ) * N.epsilon⁻¹} ⊆
        N.region ((0.9 : ℝ) * N.epsilon⁻¹) ((0.99 : ℝ) * N.epsilon⁻¹) := by
  let r := N.epsilon⁻¹
  have hr : 0 < r := inv_pos.mpr N.epsilon_pos
  have etV : (10000 : ℝ) ≤ r := by
    change 10000 ≤ N.epsilon⁻¹
    rw [inv_eq_one_div]
    apply (le_div_iff₀ N.epsilon_pos).mpr
    linarith
  let T : Set M := {y | y ∈ P.carrier ∧ -(0.08 : ℝ) * r < σ * (P.dD y).2 ∧
    σ * (P.dD y).2 < -(0.02 : ℝ) * r}
  have hT : IsPreconnected T := by
    rcases hσ with rfl | rfl
    · have hTeq : T = P.region (-(0.08 : ℝ) * r) (-(0.02 : ℝ) * r) := by
        ext y
        simp only [T, region, mem_ofPred_eq, one_mul]
      rw [hTeq]
      apply (P.aXh ?_ ?_ ?_).2
      · rw [heq]; change -r ≤ -(0.08 : ℝ) * r; linarith
      · rw [heq]; change -(0.02 : ℝ) * r ≤ r; linarith
      · linarith
    · have hTeq : T = P.region ((0.02 : ℝ) * r) ((0.08 : ℝ) * r) := by
        ext y
        simp only [T, region, mem_ofPred_eq, neg_one_mul]
        constructor <;> rintro ⟨hy, h₁, h₂⟩ <;> refine ⟨hy, ?_, ?_⟩ <;> linarith
      rw [hTeq]
      apply (P.aXh ?_ ?_ ?_).2
      · rw [heq]; change -r ≤ (0.02 : ℝ) * r; linarith
      · rw [heq]; change (0.08 : ℝ) * r ≤ r; linarith
      · linarith
  apply N.lsi
    (by change -r < (0.9 : ℝ) * r; linarith)
    (by change (0.99 : ℝ) * r < r; linarith) hT
  · let q := (N.dD N.center).1
    let a := (0.95 : ℝ) * r
    have ha : a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
      change r / 2 < (0.95 : ℝ) * r ∧ (0.95 : ℝ) * r < r
      constructor <;> linarith
    have hqa : (q, a) ∈ N.acG := by
      refine ⟨mem_univ _, ?_⟩
      change -r < (0.95 : ℝ) * r ∧ (0.95 : ℝ) * r < r
      constructor <;> linarith
    have lsj : N.cO (q, a) ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
      refine ⟨N.acj hqa, ?_⟩
      simpa only [N.aib hqa, mem_Ioo] using ha
    have hh := ju q a ha
    change -(1.1 : ℝ) * (r - (0.95 : ℝ) * r) - 5 * Real.pi ≤ _ ∧
      _ ≤ -(0.9 : ℝ) * (r - (0.95 : ℝ) * r) + 5 * Real.pi at hh
    refine ⟨N.cO (q, a), ?_, N.acj hqa, ?_⟩
    · exact ⟨aiw (subset_closure lsj), by nlinarith [Real.pi_le_four],
        by nlinarith [Real.pi_le_four]⟩
    · rw [N.aib hqa]
      change (0.9 : ℝ) * r < (0.95 : ℝ) * r ∧ (0.95 : ℝ) * r < (0.99 : ℝ) * r
      constructor <;> linarith
  · intro q
    constructor
    · intro hy
      have hh := (ju q ((0.9 : ℝ) * r) (by
        change r / 2 < (0.9 : ℝ) * r ∧ (0.9 : ℝ) * r < r
        constructor <;> linarith)).2
      change _ ≤ -(0.9 : ℝ) * (r - (0.9 : ℝ) * r) + 5 * Real.pi at hh
      have cN2 := hy.2.1
      nlinarith [Real.pi_le_four]
    · intro hy
      have hh := (ju q ((0.99 : ℝ) * r) (by
        change r / 2 < (0.99 : ℝ) * r ∧ (0.99 : ℝ) * r < r
        constructor <;> linarith)).1
      change -(1.1 : ℝ) * (r - (0.99 : ℝ) * r) - 5 * Real.pi ≤ _ at hh
      have cN3 := hy.2.2
      nlinarith [Real.pi_le_four]
theorem whs :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 10000 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon = N.epsilon →
        ∀ x : M, x ∈ frontier N.carrier →
        x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) →
        x ∈ P.lK →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          {y : M | y ∈ P.carrier ∧ -(0.08 : ℝ) * N.epsilon⁻¹ < σ * (P.dD y).2 ∧
            σ * (P.dD y).2 < -(0.02 : ℝ) * N.epsilon⁻¹} ⊆
              N.region ((0.9 : ℝ) * N.epsilon⁻¹) ((0.99 : ℝ) * N.epsilon⁻¹) := by
  obtain ⟨ε₁, hε₁, _, ju⟩ := lFC.{u}
  obtain ⟨ε₂, hε₂, _, aor⟩ :=
    gDq.{u}
  refine ⟨min ε₁ (min ε₂ (1 / 10000)), lt_min hε₁ (lt_min hε₂ (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro M _ _ _ _ _ _ _ g N P hε heq x ag8 hx hxP
  obtain ⟨σ, hσ, hh⟩ := ju N P (hε.trans (min_le_left _ _)) heq x ag8 hx hxP
  have aiw := aor N P
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) heq ⟨x, hx, hxP⟩
  exact ⟨σ, hσ, pfo N P heq
    (hε.trans ((min_le_right _ _).trans (min_le_right _ _))) aiw hσ hh⟩
theorem pfp :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 10000 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon = N.epsilon →
        ∀ x : M, x ∈ frontier N.carrier →
        x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) →
        x ∈ P.lK →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          range (fun q : aZ => P.cO (q, σ * (0.05 : ℝ) * N.epsilon⁻¹)) ⊆
            N.region ((0.9 : ℝ) * N.epsilon⁻¹) N.epsilon⁻¹ := by
  obtain ⟨ε₀, hε₀, cQ, aa9⟩ := whs.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hε heq x ag8 hx hxP
  obtain ⟨σ, hσ, hsub⟩ := aa9 N P hε heq x ag8 hx hxP
  have hr : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  refine ⟨-σ, ?_, ?_⟩
  · rcases hσ with rfl | rfl <;> norm_num
  · rintro y ⟨q, rfl⟩
    have hdom : (q, -σ * (0.05 : ℝ) * N.epsilon⁻¹) ∈ P.acG := by
      refine ⟨mem_univ _, ?_⟩
      rw [heq]
      rcases hσ with rfl | rfl <;> constructor <;> nlinarith
    have ju : σ * (-σ * (0.05 : ℝ) * N.epsilon⁻¹) = -(0.05 : ℝ) * N.epsilon⁻¹ := by
      rcases hσ with rfl | rfl <;> ring
    have hy := hsub (show P.cO (q, -σ * (0.05 : ℝ) * N.epsilon⁻¹) ∈
        {y : M | y ∈ P.carrier ∧ -(0.08 : ℝ) * N.epsilon⁻¹ < σ * (P.dD y).2 ∧
          σ * (P.dD y).2 < -(0.02 : ℝ) * N.epsilon⁻¹} from by
      refine ⟨P.acj hdom, ?_⟩
      rw [P.aib hdom, ju]
      constructor <;> linarith)
    exact ⟨hy.1, hy.2.1, hy.2.2.trans (by linarith)⟩
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.aaz
theorem vcu :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qd (Qb ℝ (Fin 3)) M]
      [Qf (𝓡 3) ∞ M] [Qe M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a b : ℤ},
      C.shape = ae6.finite a b →
      epsilon ≤ oB →
      (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
      ∀ (N' : d9 g),
      N' ∈ C.axq →
      N'.epsilon = epsilon →
      N'.center ∈ closure ((C.b9 b).region 0 epsilon⁻¹) →
      N'.center ∉ (⋃ i ∈ C.shape.active, (C.b9 i).carrier) →
      ∃ (R : d9 g) (D : aaz g epsilon),
        (R = N' ∨ R = N'.reverse) ∧
        R.btt N' ∧
        D.shape = ae6.finite a (b + 1) ∧
        D.axq = C.axq ∧
        D.b9 = Function.update C.b9 (b + 1) R := by
  classical
  obtain ⟨bFO, hF, bxR, avZ⟩ :=
    vcp.{u}
  obtain ⟨bSK, hP, _, hpair⟩ := d9.oQE.{u}
  refine ⟨min bFO bSK, lt_min hF hP, (min_le_left _ _).trans bxR, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a b hshape he hsep N' hsource hepsilon hy aoF
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  obtain ⟨i0, hi0⟩ := C.aBj
  have hab : a ≤ b := ((aaD i0).mp hi0).1.trans ((aaD i0).mp hi0).2
  have hb : b ∈ C.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
  have hlast : (C.b9 b).epsilon = epsilon := C.aaX b hb
  have aqp : 0 < epsilon := by rw [← hlast]; exact (C.b9 b).epsilon_pos
  have hL : 0 < epsilon⁻¹ := inv_pos.mpr aqp
  have vcv : N'.center ∉ (C.b9 b).carrier := by
    intro hx
    exact aoF (mem_iUnion₂.mpr ⟨b, hb, hx⟩)
  obtain ⟨R, atG, aeG, _, hinter, aiw, adq, _, bqz⟩ :=
    hpair (C.b9 b) N' (by rw [hlast]; exact he.trans (min_le_right _ _))
      (hepsilon.trans hlast.symm) (hsep b hb) (by simpa only [hlast] using hy) vcv
  have hRc : R.center = N'.center := aeG.2.2.1
  have hRu : R.carrier = N'.carrier := aeG.2.2.2.1
  have hRe : R.epsilon = epsilon := aeG.1.trans hepsilon
  have fOl := avZ C hshape (he.trans (min_le_left _ _)) hsep N'
    hepsilon hy aoF
  have akf {i : ℤ} (hi : i ∈ C.shape.active) : (C.b9 i).center ≠ R.center := by
    intro h
    apply aoF
    apply mem_iUnion₂.mpr
    refine ⟨i, hi, ?_⟩
    rw [← hRc, ← h]
    exact (C.b9 i).abQ (C.b9 i).aay
  let V := Function.update C.b9 (b + 1) R
  have bhp : V (b + 1) = R := Function.update_self _ _ _
  have aC6 {i : ℤ} (hi : i ∈ C.shape.active) : V i = C.b9 i := by
    have hiI := (aaD i).mp hi
    have gx6 : i ≤ b := hiI.2
    have hine : i ≠ b + 1 := by omega
    exact Function.update_of_ne hine R C.b9
  have hold {i : ℤ} (hi : i ∈ Icc a (b + 1)) (hne : i ≠ b + 1) :
      i ∈ C.shape.active := by
    apply (aaD i).mpr
    rcases hi with ⟨hia, hib⟩
    exact ⟨hia, by omega⟩
  have ctN {i : ℤ} (hi : i ∈ Icc a (b + 1)) (hi1 : i + 1 ∈ Icc a (b + 1))
      (hne : i ≠ b) : i ∈ C.shape.active ∧ i + 1 ∈ C.shape.active := by
    rcases hi with ⟨hia, hib⟩
    rcases hi1 with ⟨gx7, jCc⟩
    exact ⟨(aaD i).mpr ⟨hia, by omega⟩,
      (aaD (i + 1)).mpr ⟨gx7, by omega⟩⟩
  let D : aaz g epsilon := {
    shape := .finite a (b + 1)
    b9 := V
    axq := C.axq
    selected := by
      intro i hi
      change i ∈ Icc a (b + 1) at hi
      by_cases hin : i = b + 1
      · subst i
        exact ⟨N', hsource, bhp ▸ aeG⟩
      · have hio := hold hi hin
        simpa only [aC6 hio] using C.selected i hio
    aBj := ⟨a, le_rfl, by omega⟩
    aaX := by
      intro i hi
      change i ∈ Icc a (b + 1) at hi
      by_cases hin : i = b + 1
      · subst i
        rw [bhp]
        exact hRe
      · rw [aC6 (hold hi hin)]
        exact C.aaX i (hold hi hin)
    boJ := by
      intro i hi j hj hij
      change i ∈ Icc a (b + 1) at hi
      change j ∈ Icc a (b + 1) at hj
      by_cases hin : i = b + 1
      · subst i
        have hjo := hold hj (Ne.symm hij)
        rw [bhp, aC6 hjo]
        exact (akf hjo).symm
      · have hio := hold hi hin
        by_cases hjn : j = b + 1
        · subst j
          rw [aC6 hio, bhp]
          exact akf hio
        · have hjo := hold hj hjn
          rw [aC6 hio, aC6 hjo]
          exact C.boJ hio hjo hij
    aX5 := by
      intro i hi hi1
      change i ∈ Icc a (b + 1) at hi
      change i + 1 ∈ Icc a (b + 1) at hi1
      by_cases hib : i = b
      · subst i
        rw [aC6 hb, bhp]
        exact hinter
      · obtain ⟨hio, aOy⟩ := ctN hi hi1 hib
        rw [aC6 hio, aC6 aOy]
        exact C.aX5 i hio aOy
    aBY := by
      intro i hi hi1
      change i ∈ Icc a (b + 1) at hi
      change i + 1 ∈ Icc a (b + 1) at hi1
      by_cases hib : i = b
      · subst i
        rw [aC6 hb, bhp]
        simpa only [hlast] using aiw
      · obtain ⟨hio, aOy⟩ := ctN hi hi1 hib
        rw [aC6 hio, aC6 aOy]
        exact C.aBY i hio aOy
    aGi := by
      intro i hi hi1
      change i ∈ Icc a (b + 1) at hi
      change i + 1 ∈ Icc a (b + 1) at hi1
      by_cases hib : i = b
      · subst i
        rw [aC6 hb, bhp]
        simpa only [hlast] using adq
      · obtain ⟨hio, aOy⟩ := ctN hi hi1 hib
        rw [aC6 hio, aC6 aOy]
        exact C.aGi i hio aOy
    bcp := by
      intro i hi j hj hij
      change i ∈ Icc a (b + 1) at hi
      change j ∈ Icc a (b + 1) at hj
      have hio : i ∈ C.shape.active := by
        apply (aaD i).mpr
        rcases hi with ⟨hia, hib⟩
        rcases hj with ⟨hja, hjb⟩
        exact ⟨hia, by omega⟩
      by_cases hjn : j = b + 1
      · subst j
        refine ⟨-epsilon⁻¹ / 2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [bhp, aC6 hio, hRu]
        exact fOl i hio
      · have hjo := hold hj hjn
        simpa only [aC6 hio, aC6 hjo] using
          C.bcp i hio j hjo hij
    bkI := by
      intro i hi hi1
      change i ∈ Icc a (b + 1) at hi
      change i + 1 ∈ Icc a (b + 1) at hi1
      by_cases hib : i = b
      · subst i
        rw [aC6 hb, bhp]
        simpa only [hlast] using bqz
      · obtain ⟨hio, aOy⟩ := ctN hi hi1 hib
        rw [aC6 hio, aC6 aOy]
        exact C.bkI i hio aOy }
  exact ⟨R, D, atG, aeG, rfl, rfl, rfl⟩
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
open Classical in
theorem va3 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
      ∀ k ∈ C.shape.active,
      let L := epsilon⁻¹
      let a := 23 * L / 32
      let b := 25 * L / 32
      let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
      let q0 : ℤ → aZ := fun i =>
        ((C.b9 i).dD (C.b9 i).center).1
      let S : ℤ → ℝ → Set M := fun i t =>
        range (fun q : aZ => (C.b9 i).cO (q, t))
      let bkH : ℤ → ℝ → Set M := fun i t =>
        connectedComponentIn (S i t)ᶜ
          ((C.b9 i).cO (q0 i, (t - L) / 2))
      let bmJ : ℤ → ℝ → Set M := fun i t =>
        connectedComponentIn (S i t)ᶜ
          ((C.b9 i).cO (q0 i, (t + L) / 2))
      let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
        ((C.b9 i).carrier ∩
          (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ)) ∩
          (if i + 1 ∈ C.shape.active then bkH i b else univ) else ∅
      ∃ (e : ℤ → OpenPartialHomeomorph e8 M)
        (F : ℤ → Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
          ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞)
        (B : ℤ → Diffeomorph (𝓡 2) (𝓡 2)
          aZ aZ ∞),
      let alpha : ℤ → aZ → ℝ := fun i r =>
        (F i ((B i).symm r, a)).2
      let beta : ℤ → aZ → ℝ := fun i r =>
        (F i ((B i).symm r, b)).2
      let ell : aZ → ℝ := fun r => match C.shape with
        | .finite first _ => (F first ((B first).symm r, -L)).2
        | .forward first => (F first ((B first).symm r, -L)).2
        | .backward _ => -L
        | .aD7 => -L
      let upper : aZ → ℝ := fun r => match C.shape with
        | .finite _ last => (F last ((B last).symm r, L)).2
        | .forward _ => L
        | .backward last => (F last ((B last).symm r, L)).2
        | .aD7 => L
      let lo : ℤ → aZ → ℝ := fun i r =>
        if i - 1 ∈ C.shape.active then alpha (i - 1) r else ell r
      let hi : ℤ → aZ → ℝ := fun i r =>
        if i + 1 ∈ C.shape.active then beta i r else upper r
      let aHT : ℤ → Set e8 := fun i =>
        if i ∈ C.shape.active then {z | lo i z.1 < z.2 ∧ z.2 < hi i z.1} else ∅
      let V : Set e8 := match C.shape with
        | .finite _ _ => {z | ell z.1 < z.2 ∧ z.2 < upper z.1}
        | .forward _ => {z | ell z.1 < z.2}
        | .backward _ => {z | z.2 < upper z.1}
        | .aD7 => univ
      let P : ℤ → OpenPartialHomeomorph M e8 := fun i =>
        ((e i).symm.restr (W i)).trans (F i).toHomeomorph.toOpenPartialHomeomorph
      F k = Diffeomorph.refl ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 ∞ ∧
      B k = Diffeomorph.refl (𝓡 2) aZ ∞ ∧
      (∀ i ∈ C.shape.active,
        (e i).source = univ ×ˢ Ioo (-L) L ∧ (e i).target = (C.b9 i).carrier ∧
        ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (e i) (e i).source ∧
        ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (e i).symm (e i).target ∧
        (∀ z ∈ (e i).source,
          ((C.b9 i).dD (e i z)).2 = z.2) ∧
        (∀ q : aZ, e i (q, 0) = (C.b9 i).cO (q, 0)) ∧
        (∀ q : aZ, e i (q, 3 * L / 4) ∈ W i)) ∧
      (∀ i : ℤ, ∀ z : e8,
        (F i z).1 = B i z.1 ∧ ((F i).symm z).1 = (B i).symm z.1) ∧
      (∀ i : ℤ, ∀ q : aZ, StrictMono (fun s : ℝ => (F i (q, s)).2)) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ell ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ upper ∧
      (∀ r : aZ, ell r ≤ -L ∧ L ≤ upper r) ∧
      (∀ i : ℤ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (alpha i) ∧
        ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (beta i)) ∧
      (∀ i : ℤ, (P i).source = W i ∧ (P i).target = aHT i ∧
        ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (P i) (P i).source ∧
        ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (P i).symm (P i).target) ∧
      (⋃ i : ℤ, W i) = U ∧ (⋃ i : ℤ, aHT i) = V ∧
      (∀ i ∈ C.shape.active, ∀ r : aZ, alpha i r < beta i r) ∧
      (∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, i < j →
        ∀ r : aZ, beta i r < alpha j r) ∧
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
        W i ∩ W (i + 1) = (C.b9 i).region a b ∧
        aHT i ∩ aHT (i + 1) = {z | alpha i z.1 < z.2 ∧ z.2 < beta i z.1}) ∧
      (∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, i + 1 < j →
        Disjoint (W i) (W j) ∧ Disjoint (aHT i) (aHT j)) ∧
      (∀ i ∈ C.shape.active, k ≤ i → ∀ r : aZ,
        a + ((i - k : ℤ) : ℝ) * (9 * L / 32) ≤ alpha i r) ∧
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active → i + 1 ≤ k →
        ∀ r : aZ,
          beta i r < L / 2 - ((k - i - 1 : ℤ) : ℝ) * (3 * L / 16)) ∧
      (∀ i j : ℤ,
        EqOn (P i) (P j) (W i ∩ W j) ∧
        EqOn (P i).symm (P j).symm (aHT i ∩ aHT j)) := by
  classical
  obtain ⟨cQE, he1, hc1, abp⟩ := va4.{u}
  obtain ⟨lmm, he2, _, hcover⟩ := oQo.{u}
  refine ⟨min cQE lmm, lt_min he1 he2, (min_le_left _ _).trans hc1, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C hepsilon hsep k hk
  let L := epsilon⁻¹
  let a := 23 * L / 32
  let b := 25 * L / 32
  have hL : 0 < L := inv_pos.mpr (C.aaX k hk ▸ (C.b9 k).epsilon_pos)
  have ha : L / 2 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb : b < L := by dsimp [b]; linarith
  let q0 : ℤ → aZ := fun i =>
    ((C.b9 i).dD (C.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun q : aZ => (C.b9 i).cO (q, t))
  let bkH : ℤ → ℝ → Set M := fun i t => connectedComponentIn (S i t)ᶜ
    ((C.b9 i).cO (q0 i, (t - L) / 2))
  let bmJ : ℤ → ℝ → Set M := fun i t => connectedComponentIn (S i t)ᶜ
    ((C.b9 i).cO (q0 i, (t + L) / 2))
  let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
    ((C.b9 i).carrier ∩
      (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ)) ∩
      (if i + 1 ∈ C.shape.active then bkH i b else univ) else ∅
  obtain ⟨e, A, D, m, p, he, ca0, lmn, hshift, lmo, lmp, sW⟩ :=
    abp C (hepsilon.trans (min_le_left _ _)) hsep
  obtain ⟨F, B, c, hFk, hBk, hrec, fO, hmono, _, j4, jG⟩ :=
    PoincareMT.oQl hL A D m p ca0 lmn
      hshift lmo lmp k
  obtain ⟨W', lmq, cIi, amu, _, hWU, d70, fN2, _⟩ :=
    hcover C (hepsilon.trans (min_le_right _ _)) hsep a b ha hab hb
  have hWW : W' = W := by
    funext i
    by_cases hi : i ∈ C.shape.active
    · simpa only [W, if_pos hi] using cIi i hi
    · simpa only [W, if_neg hi] using lmq i hi
  rw [hWW] at amu hWU d70 fN2
  have hWsub (i : ℤ) : W i ⊆ (e i).target := by
    by_cases hi : i ∈ C.shape.active
    · rw [(he i hi).2.1]
      intro x hx
      simp only [W, if_pos hi] at hx
      exact hx.1.1
    · simp [W, hi]
  have aAb {i j n : ℤ} (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hin : i ≤ n) (hnj : n ≤ j) : n ∈ C.shape.active := by
    cases hs : C.shape <;>
      simp only [hs, ae6.active, mem_Icc, mem_Ici, mem_Iic, mem_univ] at * <;> omega
  let graph : ℤ → aZ → ℝ := fun i q =>
    (D (i - 1) ((A (i - 1)).symm q, a)).2
  let vlo : ℤ → aZ → ℝ := fun i q =>
    if i - 1 ∈ C.shape.active then graph i q else -L
  let vhi : ℤ → ℝ := fun i => if i + 1 ∈ C.shape.active then b else L
  let Q : ℤ → Set e8 := fun i => {z | vlo i z.1 < z.2 ∧ z.2 < vhi i}
  have hC7 := C.va5 hsep e A D
    (fun i hi => ⟨(he i hi).1, (he i hi).2.1, (he i hi).2.2.2.2.1⟩)
    ca0 (fun i hi hn q => sW i hi hn (q, a) ⟨le_rfl, hab.le⟩)
  change (∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (graph i)) ∧
    (∀ i ∈ C.shape.active, i - 1 ∈ C.shape.active →
      (∀ q, graph i q ∈ Ioo (-L) (L / 2)) ∧
      S (i - 1) a = range (fun q => e i (q, graph i q))) ∧
    (∀ i ∈ C.shape.active, (e i).symm '' W i = Q i ∧
      (e i).source ∩ (e i) ⁻¹' W i = Q i ∧ Q i ⊆ (e i).source ∧
      (∀ q, vlo i q < 3 * L / 4 ∧ 3 * L / 4 < vhi i) ∧
      (∀ q, e i (q, 3 * L / 4) ∈ W i)) at hC7
  obtain ⟨_, r7, hQ⟩ := hC7
  let q : ℤ → aZ → aZ := fun i r => (B i).symm r
  let T : ℤ → aZ → ℝ → ℝ := fun i r t => (F i (q i r, t)).2
  let alpha := fun i r => T i r a
  let beta := fun i r => T i r b
  let ell := fun r => match C.shape with
    | .finite first _ => T first r (-L)
    | .forward first => T first r (-L)
    | .backward _ => -L
    | .aD7 => -L
  let upper := fun r => match C.shape with
    | .finite _ last => T last r L
    | .forward _ => L
    | .backward last => T last r L
    | .aD7 => L
  let lo := fun i r => if i - 1 ∈ C.shape.active then alpha (i - 1) r else ell r
  let hi := fun i r => if i + 1 ∈ C.shape.active then beta i r else upper r
  let aHT : ℤ → Set e8 := fun i =>
    if i ∈ C.shape.active then {z | lo i z.1 < z.2 ∧ z.2 < hi i z.1} else ∅
  let V : Set e8 := match C.shape with
    | .finite _ _ => {z | ell z.1 < z.2 ∧ z.2 < upper z.1}
    | .forward _ => {z | ell z.1 < z.2}
    | .backward _ => {z | z.2 < upper z.1}
    | .aD7 => univ
  let P := fun i => ((e i).symm.restr (W i)).trans
    (F i).toHomeomorph.toOpenPartialHomeomorph
  have fN3 (i : ℤ) (z : e8) : F i z = F (i + 1) (D i z) := by
    rw [(hrec i).1]; rfl
  have hbase (i : ℤ) (r : aZ) : A i (q i r) = q (i + 1) r := by
    apply (B (i + 1)).injective
    change ((A i).trans (B (i + 1))) ((B i).symm r) = B (i + 1) ((B (i + 1)).symm r)
    rw [← (hrec i).2, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]
  have fN4 (i : ℤ) (r : aZ) (t : ℝ) :
      T i r t = T (i + 1) r (D i (q i r, t)).2 := by
    have hpair : D i (q i r, t) = (q (i + 1) r, (D i (q i r, t)).2) :=
      Prod.ext ((ca0 i (q i r, t)).trans (hbase i r)) rfl
    change (F i (q i r, t)).2 = _
    rw [fN3, hpair]
  have hTi (i : ℤ) (z : e8) : T i z.1 ((F i).symm z).2 = z.2 := by
    have hp : (F i).symm z = (q i z.1, ((F i).symm z).2) :=
      Prod.ext (fO i z).2 rfl
    change (F i (q i z.1, ((F i).symm z).2)).2 = z.2
    rw [← hp, Diffeomorph.apply_symm_apply]
  have czE (i : ℤ) (t : ℝ) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (T i · t) :=
    contMDiff_snd.comp ((F i).contMDiff.comp
      ((B i).symm.contMDiff.prodMk contMDiff_const))
  have lmr (i : ℤ) (hi : i ∈ C.shape.active) (hp : i - 1 ∉ C.shape.active) :
      ∀ r, ell r = T i r (-L) := by
    cases hs : C.shape with
    | finite first last =>
      have hi' : i = first := by simp only [hs, ae6.active, mem_Icc] at hi hp; omega
      subst i; intro r; simp [ell, hs]
    | forward first =>
      have hi' : i = first := by simp only [hs, ae6.active, mem_Ici] at hi hp; omega
      subst i; intro r; simp [ell, hs]
    | backward last => simp only [hs, ae6.active, mem_Iic] at hi hp; omega
    | aD7 => exact (hp (by simp [hs, ae6.active])).elim
  have lmt (i : ℤ) (hi : i ∈ C.shape.active) (hn : i + 1 ∉ C.shape.active) :
      ∀ r, upper r = T i r L := by
    cases hs : C.shape with
    | finite first last =>
      have hi' : i = last := by simp only [hs, ae6.active, mem_Icc] at hi hn; omega
      subst i; intro r; simp [upper, hs]
    | forward first => simp only [hs, ae6.active, mem_Ici] at hi hn; omega
    | backward last =>
      have hi' : i = last := by simp only [hs, ae6.active, mem_Iic] at hi hn; omega
      subst i; intro r; simp [upper, hs]
    | aD7 => exact (hn (by simp [hs, ae6.active])).elim
  have ePf (i : ℤ) (hi : i ∈ C.shape.active) (r : aZ) :
      T i r (vlo i (q i r)) = lo i r := by
    by_cases hp : i - 1 ∈ C.shape.active
    · have hq : (A (i - 1)).symm (q i r) = q (i - 1) r := by
        apply (A (i - 1)).injective
        change A (i - 1) ((A (i - 1)).symm (q i r)) = A (i - 1) (q (i - 1) r)
        rw [Diffeomorph.apply_symm_apply]
        simpa only [sub_add_cancel] using (hbase (i - 1) r).symm
      simpa only [vlo, lo, if_pos hp, graph, hq, sub_add_cancel, alpha] using
        (fN4 (i - 1) r a).symm
    · simpa only [vlo, lo, if_neg hp] using (lmr i hi hp r).symm
  have iea (i : ℤ) (hai : i ∈ C.shape.active) (r : aZ) :
      T i r (vhi i) = hi i r := by
    by_cases hn : i + 1 ∈ C.shape.active
    · simp only [vhi, hi, if_pos hn, beta]
    · simpa only [vhi, hi, if_neg hn] using (lmt i hai hn r).symm
  have cRv (i : ℤ) (r : aZ) : alpha i r < beta i r := hmono i (q i r) hab
  have lmu (i : ℤ) (hai : i ∈ C.shape.active) (r : aZ) :
      lo i r < alpha i r := by
    rw [← ePf i hai r]
    apply hmono i (q i r)
    by_cases hp : i - 1 ∈ C.shape.active
    · have hg := (r7 i hai hp).1 (q i r)
      simp only [vlo, if_pos hp]; linarith [hg.2]
    · simp only [vlo, if_neg hp]; linarith
  have ieb (i : ℤ) (hai : i ∈ C.shape.active) (r : aZ) :
      beta i r ≤ hi i r := by
    rw [← iea i hai r]
    apply (hmono i (q i r)).monotone
    dsimp only [vhi]
    split_ifs <;> linarith
  have hnext (i : ℤ) (hai : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active)
      (r : aZ) : beta i r < alpha (i + 1) r := by
    have hd := (sW i hai hn (q i r, b) ⟨hab.le, le_rfl⟩).1.2.2
    rw [show beta i r = T (i + 1) r (D i (q i r, b)).2 from fN4 i r b]
    exact hmono (i + 1) (q (i + 1) r) (by linarith)
  have horder (i : ℤ) (hai : i ∈ C.shape.active) (j : ℤ)
      (haj : j ∈ C.shape.active) (hij : i < j) (r : aZ) :
      beta i r < alpha j r := by
    have hh : ∀ n, i + 1 ≤ n → n ∈ C.shape.active → beta i r < alpha n r :=
      Int.leInduction (motive := fun n _ => n ∈ C.shape.active → beta i r < alpha n r)
        (fun hn => hnext i hai hn r) (fun n hin ih hn => by
          have hn' : n ∈ C.shape.active := aAb hai hn (by omega) (by omega)
          exact (ih hn').trans ((cRv n r).trans (hnext n hn' hn r)))
    exact hh j (by omega) haj
  have hVmem (i : ℤ) (z : e8) : z ∈ aHT i ↔
      i ∈ C.shape.active ∧ lo i z.1 < z.2 ∧ z.2 < hi i z.1 := by
    by_cases hai : i ∈ C.shape.active <;> simp [aHT, hai]
  have esY (i : ℤ) (hai : i ∈ C.shape.active) (z : e8) :
      (F i).symm z ∈ Q i ↔ z ∈ aHT i := by
    have hl : lo i z.1 < z.2 ↔ vlo i (q i z.1) < ((F i).symm z).2 := by
      calc
        _ ↔ T i z.1 (vlo i (q i z.1)) < T i z.1 ((F i).symm z).2 := by
          rw [ePf i hai z.1, hTi i z]
        _ ↔ _ := (hmono i (q i z.1)).lt_iff_lt
    have hu : z.2 < hi i z.1 ↔ ((F i).symm z).2 < vhi i := by
      calc
        _ ↔ T i z.1 ((F i).symm z).2 < T i z.1 (vhi i) := by
          rw [iea i hai z.1, hTi i z]
        _ ↔ _ := (hmono i (q i z.1)).lt_iff_lt
    simpa only [Q, mem_ofPred_eq, (fO i z).2, hVmem, true_and, hai] using
      (and_congr hl hu).symm
  have esZ (i : ℤ) : F i '' ((e i).symm '' W i) = aHT i := by
    by_cases hai : i ∈ C.shape.active
    · rw [(hQ i hai).1]
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (esY i hai _).mp (by simpa only [Diffeomorph.symm_apply_apply] using hw)
      · intro hz
        exact ⟨(F i).symm z, (esY i hai z).mpr hz, (F i).apply_symm_apply z⟩
    · simp [W, aHT, hai]
  have bam (i : ℤ) : (P i).source = W i := by
    change (((e i).symm.restr (W i)).trans
      (F i).toHomeomorph.toOpenPartialHomeomorph).source = _
    rw [OpenPartialHomeomorph.trans_source,
      (e i).symm.restr_source' (W i) (amu i)]
    change ((e i).target ∩ W i) ∩ (e i).symm ⁻¹' univ = W i
    rw [preimage_univ, inter_univ, inter_eq_right.mpr (hWsub i)]
  have bFN (i : ℤ) : (P i).target = aHT i := by
    rw [← (P i).image_source_eq_target, bam]
    change (fun x => F i ((e i).symm x)) '' W i = _
    rw [← image_image]
    exact esZ i
  have dzi (i : ℤ) :
      ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (P i) (P i).source ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (P i).symm (P i).target := by
    by_cases hai : i ∈ C.shape.active
    · constructor
      · rw [bam]
        exact (F i).contMDiff.comp_contMDiffOn
          ((he i hai).2.2.2.1.mono (by simpa only [← (he i hai).2.1] using hWsub i))
      · rw [bFN]
        apply (he i hai).2.2.1.comp (F i).symm.contMDiff.contMDiffOn
        intro z hz
        have hq := (esY i hai z).mpr hz
        change (F i).symm z ∈ univ ×ˢ Ioo (-L) L
        simpa only [(he i hai).1] using (hQ i hai).2.2.1 hq
    · have hw : W i = ∅ := by simp [W, hai]
      have hv : aHT i = ∅ := by simp [aHT, hai]
      rw [bam, bFN, hw, hv]
      exact ⟨contMDiffOn_empty, contMDiffOn_empty⟩
  have mo (i : ℤ) (hki : k ≤ i) (r : aZ) :
      a + ((i - k : ℤ) : ℝ) * (9 * L / 32) ≤ alpha i r := by
    have ht := (j4 i hki).1 (q i r) a (by dsimp [a]; linarith)
    have hc := (j4 i hki).2 (q i r)
    change _ ≤ (F i (q i r, a)).2
    rw [ht]
    simpa only [add_comm] using add_le_add_left hc a
  have abH (i : ℤ) (hai : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active)
      (hik : i + 1 ≤ k) (r : aZ) :
      beta i r < L / 2 - ((k - i - 1 : ℤ) : ℝ) * (3 * L / 16) := by
    have hd := (sW i hai hn (q i r, b) ⟨hab.le, le_rfl⟩).1.2.2
    have ht := (jG (i + 1) hik).1 (q (i + 1) r) (D i (q i r, b)).2 (by linarith)
    have hc := (jG (i + 1) hik).2 (q (i + 1) r)
    rw [show beta i r = T (i + 1) r (D i (q i r, b)).2 from fN4 i r b]
    change (F (i + 1) (q (i + 1) r, (D i (q i r, b)).2)).2 < _
    rw [ht]
    have heq : k - (i + 1) = k - i - 1 := by omega
    rw [heq] at hc
    linarith
  have iec (i : ℤ) (hik : i ≤ k) (r : aZ) : T i r (-L) ≤ -L := by
    have hc := (jG i hik).2 (q i r)
    have hn : 0 ≤ ((k - i : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hik
    have ht := (jG i hik).1 (q i r) (-L) (by linarith)
    change (F i (q i r, -L)).2 ≤ _
    rw [ht]; nlinarith
  have ied (i : ℤ) (hki : k ≤ i) (r : aZ) : L ≤ T i r L := by
    have hc := (j4 i hki).2 (q i r)
    have hn : 0 ≤ ((i - k : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hki
    have ht := (j4 i hki).1 (q i r) L (by linarith)
    change _ ≤ (F i (q i r, L)).2
    rw [ht]; nlinarith
  have rP : (∀ r, ell r ≤ -L ∧ L ≤ upper r) := by
    intro r
    cases hs : C.shape with
    | finite first last =>
      have hh : first ≤ k ∧ k ≤ last := by simpa only [hs, ae6.active, mem_Icc] using hk
      exact ⟨by simpa [ell, hs] using iec first hh.1 r,
        by simpa [upper, hs] using ied last hh.2 r⟩
    | forward first =>
      have hh : first ≤ k := by simpa only [hs, ae6.active, mem_Ici] using hk
      exact ⟨by simpa [ell, hs] using iec first hh r, by simp [upper, hs]⟩
    | backward last =>
      have hh : k ≤ last := by simpa only [hs, ae6.active, mem_Iic] using hk
      exact ⟨by simp [ell, hs], by simpa [upper, hs] using ied last hh r⟩
    | aD7 => simp [ell, upper, hs]
  have lmv : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ell := by
    cases hs : C.shape <;> simp only [ell, hs] <;>
      first | exact czE _ _ | exact contMDiff_const
  have lmw : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ upper := by
    cases hs : C.shape <;> simp only [upper, hs] <;>
      first | exact czE _ _ | exact contMDiff_const
  have iee (i : ℤ) (hai : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active) :
      aHT i ∩ aHT (i + 1) = {z | alpha i z.1 < z.2 ∧ z.2 < beta i z.1} := by
    ext z
    have hleft := lmu i hai z.1
    have hright := (hnext i hai hn z.1).trans_le
      ((cRv (i + 1) z.1).le.trans (ieb (i + 1) hn z.1))
    simp only [mem_inter_iff, hVmem, hai, hn, true_and, hi, if_pos hn,
      lo, add_sub_cancel_right, mem_ofPred_eq] at *
    constructor
    · intro hz; exact ⟨hz.2.1, hz.1.2⟩
    · intro hz; exact ⟨⟨hleft.trans hz.1, hz.2⟩, hz.1, hz.2.trans hright⟩
  have fN5 (i : ℤ) (hai : i ∈ C.shape.active) (j : ℤ)
      (haj : j ∈ C.shape.active) (hij : i + 1 < j) : Disjoint (aHT i) (aHT j) := by
    have hn := aAb hai haj (by omega : i ≤ i + 1) (by omega)
    have hp := aAb hai haj (by omega : i ≤ j - 1) (by omega)
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have hl := (hVmem i z).mp hzi
    have hr := (hVmem j z).mp hzj
    have ho := horder i hai (j - 1) hp (by omega) z.1
    simp only [hi, if_pos hn] at hl
    simp only [lo, if_pos hp] at hr
    exact (lt_irrefl z.2) (hl.2.2.trans (ho.trans hr.2.1))
  have aPN (m : ℤ) (hm : m ∈ C.shape.active) :
      ∀ n, m ≤ n → n ∈ C.shape.active → ∀ r t,
        lo m r < t → t < hi n r → ∃ i ∈ C.shape.active, lo i r < t ∧ t < hi i r := by
    apply Int.leInduction (motive := fun n _ => n ∈ C.shape.active → ∀ r t,
      lo m r < t → t < hi n r → ∃ i ∈ C.shape.active, lo i r < t ∧ t < hi i r)
    · intro _ r t hl hu; exact ⟨m, hm, hl, hu⟩
    · intro n hmn ih hn r t hl hu
      have hn' := aAb hm hn hmn (by omega)
      by_cases ht : t < beta n r
      · exact ih hn' r t hl (by simpa only [hi, if_pos hn] using ht)
      · refine ⟨n + 1, hn, ?_, hu⟩
        simpa only [lo, add_sub_cancel_right, if_pos hn'] using
          (cRv n r).trans_le (le_of_not_gt ht)
  have glc (first : ℤ) (hf : first ∈ C.shape.active)
      (hmin : ∀ i ∈ C.shape.active, first ≤ i)
      (heq : ∀ r, ell r = T first r (-L)) :
      ∀ i ∈ C.shape.active, ∀ r, ell r ≤ lo i r := by
    intro i hai r
    by_cases hp : i - 1 ∈ C.shape.active
    · simp only [lo, if_pos hp]
      have hb0 : ell r < alpha first r := by rw [heq r]; exact hmono first (q first r) (by linarith)
      have hle := hmin (i - 1) hp
      rcases hle.eq_or_lt with heq' | hlt
      · simpa only [← heq'] using hb0.le
      · exact (hb0.trans ((cRv first r).trans (horder first hf (i - 1) hp hlt r))).le
    · simp only [lo, if_neg hp, le_refl]
  have ief (last : ℤ) (hl : last ∈ C.shape.active)
      (hmax : ∀ i ∈ C.shape.active, i ≤ last)
      (heq : ∀ r, upper r = T last r L) :
      ∀ i ∈ C.shape.active, ∀ r, hi i r ≤ upper r := by
    intro i hai r
    by_cases hn : i + 1 ∈ C.shape.active
    · simp only [hi, if_pos hn]
      have hb0 : beta last r < upper r := by rw [heq r]; exact hmono last (q last r) hb
      rcases (hmax i hai).eq_or_lt with heq' | hlt
      · simpa only [heq'] using hb0.le
      · exact ((horder i hai last hl hlt r).trans ((cRv last r).trans hb0)).le
    · simp only [hi, if_neg hn, le_refl]
  have ieg (hact : ∀ n : ℤ, k ≤ n → n ∈ C.shape.active) (r : aZ) (t : ℝ) :
      ∃ n, k ≤ n ∧ n ∈ C.shape.active ∧ t < hi n r := by
    have hd : 0 < 9 * L / 32 := by positivity
    obtain ⟨n, hn⟩ := exists_int_gt (max (k : ℝ) ((t - a) / (9 * L / 32) + k))
    have hkn : k ≤ n := by exact_mod_cast (le_max_left _ _).trans hn.le
    have hfrac : (t - a) / (9 * L / 32) < (n : ℝ) - k := by
      linarith [lt_of_le_of_lt (le_max_right _ _) hn]
    have hmul := (div_lt_iff₀ hd).mp hfrac
    have he := mo n hkn r
    push_cast at he
    refine ⟨n, hkn, hact n hkn, ?_⟩
    exact (show t < alpha n r by nlinarith).trans_le
      ((cRv n r).le.trans (ieb n (hact n hkn) r))
  have ieh (hact : ∀ n : ℤ, n ≤ k → n ∈ C.shape.active) (r : aZ) (t : ℝ) :
      ∃ m, m ≤ k ∧ m ∈ C.shape.active ∧ lo m r < t := by
    have hd : 0 < 3 * L / 16 := by positivity
    obtain ⟨m, hm⟩ := exists_int_lt (min (k : ℝ) ((t - L / 2) / (3 * L / 16) + k))
    have hmk : m ≤ k := by exact_mod_cast hm.le.trans (min_le_left _ _)
    have hfrac : (m : ℝ) - k < (t - L / 2) / (3 * L / 16) := by
      linarith [lt_of_lt_of_le hm (min_le_right _ _)]
    have hmul := (lt_div_iff₀ hd).mp hfrac
    have hma := hact m hmk
    have hpa := hact (m - 1) (by omega)
    have he := abH (m - 1) hpa (by simpa only [sub_add_cancel] using hma)
      (by omega) r
    push_cast at he
    refine ⟨m, hmk, hma, ?_⟩
    simp only [lo, if_pos hpa]
    exact (cRv (m - 1) r).trans (by nlinarith)
  have iei : (⋃ i : ℤ, aHT i) = V := by
    ext z
    simp only [mem_iUnion, hVmem]
    cases hs : C.shape with
    | finite first last =>
      have hh : first ≤ k ∧ k ≤ last := by simpa only [hs, ae6.active, mem_Icc] using hk
      have hf : first ∈ C.shape.active := by simp only [hs, ae6.active, mem_Icc]; omega
      have hl : last ∈ C.shape.active := by simp only [hs, ae6.active, mem_Icc]; omega
      have hp : first - 1 ∉ C.shape.active := by simp only [hs, ae6.active, mem_Icc]; omega
      have hn : last + 1 ∉ C.shape.active := by simp only [hs, ae6.active, mem_Icc]; omega
      have hfb := glc first hf (by
        intro i hi; simp only [hs, ae6.active, mem_Icc] at hi; exact hi.1)
        (by intro r; simp [ell, hs])
      have hlb := ief last hl (by
        intro i hi; simp only [hs, ae6.active, mem_Icc] at hi; exact hi.2)
        (by intro r; simp [upper, hs])
      simp only [V, hs, mem_ofPred_eq]
      rw [← hs]
      constructor
      · rintro ⟨i, hi, hzi, hiz⟩
        exact ⟨(hfb i hi z.1).trans_lt hzi, hiz.trans_le (hlb i hi z.1)⟩
      · intro hz
        exact aPN first hf last (by omega) hl z.1 z.2
          (by simpa only [lo, if_neg hp] using hz.1)
          (by simpa only [hi, if_neg hn] using hz.2)
    | forward first =>
      have hh : first ≤ k := by simpa only [hs, ae6.active, mem_Ici] using hk
      have hf : first ∈ C.shape.active := by simp [hs, ae6.active]
      have hp : first - 1 ∉ C.shape.active := by simp [hs, ae6.active]
      have hfb := glc first hf (by
        intro i hi; simpa only [hs, ae6.active, mem_Ici] using hi)
        (by intro r; simp [ell, hs])
      have hact : ∀ n : ℤ, k ≤ n → n ∈ C.shape.active := by
        intro n hn; simpa only [hs, ae6.active, mem_Ici] using hh.trans hn
      simp only [V, hs, mem_ofPred_eq]
      rw [← hs]
      constructor
      · rintro ⟨i, hi, hzi, _⟩; exact (hfb i hi z.1).trans_lt hzi
      · intro hz
        obtain ⟨n, hkn, hn, hzn⟩ := ieg hact z.1 z.2
        exact aPN first hf n (hh.trans hkn) hn z.1 z.2
          (by simpa only [lo, if_neg hp] using hz) hzn
    | backward last =>
      have hh : k ≤ last := by simpa only [hs, ae6.active, mem_Iic] using hk
      have hl : last ∈ C.shape.active := by simp [hs, ae6.active]
      have hn : last + 1 ∉ C.shape.active := by simp [hs, ae6.active]
      have hlb := ief last hl (by
        intro i hi; simpa only [hs, ae6.active, mem_Iic] using hi)
        (by intro r; simp [upper, hs])
      have hact : ∀ n : ℤ, n ≤ k → n ∈ C.shape.active := by
        intro n hn; simpa only [hs, ae6.active, mem_Iic] using hn.trans hh
      simp only [V, hs, mem_ofPred_eq]
      rw [← hs]
      constructor
      · rintro ⟨i, hi, _, hiz⟩; exact hiz.trans_le (hlb i hi z.1)
      · intro hz
        obtain ⟨m, hmk, hm, hmz⟩ := ieh hact z.1 z.2
        exact aPN m hm last (hmk.trans hh) hl z.1 z.2 hmz
          (by simpa only [hi, if_neg hn] using hz)
    | aD7 =>
      have hact : ∀ n : ℤ, n ∈ C.shape.active := by intro n; simp [hs, ae6.active]
      simp only [V, hs, mem_univ, iff_true]
      rw [← hs]
      obtain ⟨m, hmk, hm, hmz⟩ := ieh (fun n _ => hact n) z.1 z.2
      obtain ⟨n, hkn, hn, hzn⟩ := ieg (fun n _ => hact n) z.1 z.2
      exact aPN m hm n (hmk.trans hkn) hn z.1 z.2 hmz hzn
  have lmx (i : ℤ) (hai : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active) :
      EqOn (P i) (P (i + 1)) (W i ∩ W (i + 1)) ∧
      EqOn (P i).symm (P (i + 1)).symm (aHT i ∩ aHT (i + 1)) := by
    constructor
    · intro x hx
      have bpT : x ∈ (C.b9 i).region a b := d70 i hai hn ▸ hx
      have hxc : x ∈ (e i).target := hWsub i hx.1
      have hz : ((e i).symm x).2 ∈ Icc a b := by
        rw [(he i hai).2.2.2.2.2.1 x bpT.1]
        exact ⟨bpT.2.1.le, bpT.2.2.le⟩
      have hd := (sW i hai hn ((e i).symm x) hz).2.1
      rw [(e i).right_inv hxc] at hd
      change F i ((e i).symm x) = F (i + 1) ((e (i + 1)).symm x)
      rw [fN3, hd]
    · intro z hz
      have hz' : alpha i z.1 < z.2 ∧ z.2 < beta i z.1 := by
        change z ∈ {z | alpha i z.1 < z.2 ∧ z.2 < beta i z.1}
        rw [← iee i hai hn]
        exact hz
      have ha' : a < ((F i).symm z).2 := by
        apply (hmono i (q i z.1)).lt_iff_lt.mp
        simpa only [← hTi i z] using hz'.1
      have hb' : ((F i).symm z).2 < b := by
        apply (hmono i (q i z.1)).lt_iff_lt.mp
        simpa only [← hTi i z] using hz'.2
      have hd := (sW i hai hn ((F i).symm z) ⟨ha'.le, hb'.le⟩).2.2
      have hf : (F (i + 1)).symm z = D i ((F i).symm z) := by
        apply (F (i + 1)).injective
        change F (i + 1) ((F (i + 1)).symm z) = F (i + 1) (D i ((F i).symm z))
        rw [Diffeomorph.apply_symm_apply, ← fN3, Diffeomorph.apply_symm_apply]
      change e i ((F i).symm z) = e (i + 1) ((F (i + 1)).symm z)
      rw [hf]
      exact hd.symm
  have iej (i j : ℤ) (hij : i ≤ j) :
      EqOn (P i) (P j) (W i ∩ W j) ∧
      EqOn (P i).symm (P j).symm (aHT i ∩ aHT j) := by
    by_cases hai : i ∈ C.shape.active
    · by_cases haj : j ∈ C.shape.active
      · by_cases heq : i = j
        · subst j; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        · by_cases hnext : j = i + 1
          · subst j; exact lmx i hai haj
          · have acH : i + 1 < j := by omega
            exact ⟨fun x hx => ((Set.disjoint_left.mp (fN2 i hai j haj acH)) hx.1 hx.2).elim,
              fun z hz => ((Set.disjoint_left.mp (fN5 i hai j haj acH)) hz.1 hz.2).elim⟩
      · have hw : W j = ∅ := by simp [W, haj]
        have hv : aHT j = ∅ := by simp [aHT, haj]
        exact ⟨fun _ hx => (hw ▸ hx.2).elim, fun _ hz => (hv ▸ hz.2).elim⟩
    · have hw : W i = ∅ := by simp [W, hai]
      have hv : aHT i = ∅ := by simp [aHT, hai]
      exact ⟨fun _ hx => (hw ▸ hx.1).elim, fun _ hz => (hv ▸ hz.1).elim⟩
  refine ⟨e, F, B, hFk, hBk, ?_, fO, hmono, lmv, lmw, rP,
    fun i => ⟨czE i a, czE i b⟩,
    fun i => ⟨bam i, bFN i, dzi i⟩, hWU, iei,
    fun i _ r => cRv i r, horder, ?_, ?_, fun i _ => mo i,
    abH, ?_⟩
  · intro i hai
    obtain ⟨hes, het, d71, d72, heh, _, hlo, _⟩ := he i hai
    refine ⟨hes, het, by simpa only [hes] using d71,
      by simpa only [het] using d72, ?_, ?_, (hQ i hai).2.2.2.2⟩
    · intro z hz; exact heh z (hes ▸ hz)
    · intro v; exact hlo (v, 0) ⟨mem_univ _, by linarith, hL⟩ (by linarith)
  · intro i hai hn; exact ⟨d70 i hai hn, iee i hai hn⟩
  · intro i hai j haj hij; exact ⟨fN2 i hai j haj hij, fN5 i hai j haj hij⟩
  · intro i j
    rcases le_total i j with hij | hji
    · exact iej i j hij
    · have hh := iej j i hji
      exact ⟨fun x hx => (hh.1 ⟨hx.2, hx.1⟩).symm,
        fun z hz => (hh.2 ⟨hz.2, hz.1⟩).symm⟩
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
universe u
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private theorem igH
    (A B : d9 g)
    (s : ℝ) (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (f : aZ → ℝ)
    (hf : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hfd : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    (G : Qn CylModel CylModel e8 e8 ∞)
    (R : ℝ) (hR : 0 < R)
    (bCT : ∀ p : e8, (G p).2 ≤ 0 ↔ p.2 ≤ 0)
    (aoQ : ∀ p : e8, (G p).2 = 0 ↔ p.2 = 0)
    (a6r : ∀ (q : aZ) (t : ℝ), |t| < R →
      A.cO ((G (q, t)).1, f (G (q, t)).1 + (G (q, t)).2) =
        B.cO (q, s + t)) :
    ∃ (r : ℝ)
      (DA : Qn CylModel (𝓡 3) e8 A.aeb ∞)
      (T : Qn CylModel (𝓡 3) e8 B.aeb ∞),
      0 < r ∧
      (∀ p, (A.dD (DA p)).1 = p.1) ∧
      (∀ q, A.dD (DA (q, 0)) = (q, f q)) ∧
      (∀ p, (A.dD (DA p)).2 ≤ f p.1 ↔ p.2 ≤ 0) ∧
      (∀ p, s < (B.dD (T p)).2 ↔ 0 < p.2) ∧
      (∀ p, |p.2| < r → (DA p : M) = T p) := by
  obtain ⟨rA, DA, hrA, ct2, fhL, bXc⟩ :=
    A.dRT f hf hfd
  obtain ⟨rB, DB, hrB, oWc, igI, igJ⟩ :=
    B.dRT (fun _ => s)
      contMDiff_const (fun _ => hs)
  let T := G.symm.trans DB
  have aX6 (p : e8) :
      s < (B.dD (T p)).2 ↔ 0 < p.2 := by
    have h1 := igJ (G.symm p)
    have h2 := bCT (G.symm p)
    rw [G.apply_symm_apply] at h2
    change (B.dD (DB (G.symm p))).2 ≤ s ↔ (G.symm p).2 ≤ 0 at h1
    have h3 : (B.dD (T p)).2 ≤ s ↔ p.2 ≤ 0 := h1.trans h2.symm
    simpa only [not_le] using not_congr h3
  let U : Set e8 :=
    {p | |p.2| < rA ∧ |(G.symm p).2| < min R rB}
  have hU : IsOpen U :=
    (isOpen_lt continuous_snd.abs continuous_const).inter
      (isOpen_lt (continuous_snd.comp G.symm.continuous).abs continuous_const)
  have b5p (q : aZ) : (q, (0 : ℝ)) ∈ U := by
    have hz := aoQ (G.symm (q, 0))
    rw [G.apply_symm_apply] at hz
    have hz' : (G.symm (q, 0)).2 = 0 := hz.mp rfl
    exact ⟨by simpa using hrA, by simpa [hz'] using lt_min hR hrB⟩
  obtain ⟨r, hr, igK⟩ := aOB.dn3 ⟨U, hU⟩ b5p
  have hagree (p : e8) (hp : |p.2| < r) :
      (DA p : M) = T p := by
    obtain ⟨hpA, hpB⟩ := igK p hp
    let z := G.symm p
    have hmap := a6r z.1 z.2 (hpB.trans_le (min_le_left _ _))
    have hz : G z = p := G.apply_symm_apply p
    rw [hz] at hmap
    have hDB : (DB z : M) = B.cO (z.1, s + z.2) := by
      have fhM := igI z (hpB.trans_le (min_le_right _ _))
      change B.dD (DB z) = (z.1, s + z.2) at fhM
      have jU := B.aif (DB z).property
      rw [fhM] at jU
      exact jU.symm
    have hDA : (DA p : M) = A.cO (p.1, f p.1 + p.2) := by
      have fhN := fhL p hpA
      change A.dD (DA p) = (p.1, f p.1 + p.2) at fhN
      have jU := A.aif (DA p).property
      rw [fhN] at jU
      exact jU.symm
    exact hDA.trans (hmap.trans hDB.symm)
  refine ⟨r, DA, T, hr, ct2, ?_, ?_, aX6, hagree⟩
  · intro q
    simpa using fhL (q, 0) (by simpa using hrA)
  · exact bXc
theorem oWd :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        ∀ s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹,
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∀ f : aZ → ℝ,
        Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
        (∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹) →
        range (fun q => A.cO (q, f q)) =
          range (fun q => B.cO (q, s)) →
        (∀ x ∈ A.carrier ∩ B.carrier,
          s < (B.dD x).2 ↔
            f (A.dD x).1 < (A.dD x).2) →
        ∃ (r : ℝ)
          (DA : Qn CylModel (𝓡 3) e8 A.aeb ∞)
          (T : Qn CylModel (𝓡 3) e8 B.aeb ∞),
          0 < r ∧
          (∀ p, (A.dD (DA p)).1 = p.1) ∧
          (∀ q, A.dD (DA (q, 0)) = (q, f q)) ∧
          (∀ p, (A.dD (DA p)).2 ≤ f p.1 ↔ p.2 ≤ 0) ∧
          (∀ p, s < (B.dD (T p)).2 ↔ 0 < p.2) ∧
          (∀ p, |p.2| < r → (DA p : M) = T p) := by
  obtain ⟨ε₀, hε₀, bvP, bLA⟩ := vrJ.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc f hf hfd hrange kH
  obtain ⟨r, G, hr, bCT, aoQ, hagree⟩ :=
    bLA A B hA hB s hs hc f hf hfd hrange kH
  apply igH A B s hs f hf hfd G r hr bCT aoQ
  intro q t ht
  obtain ⟨_, hct, heq⟩ := hagree t ht
  rw [heq q]
  dsimp only
  have hcancel : f (A.dD (B.cO (q, s + t))).1 +
      ((A.dD (B.cO (q, s + t))).2 -
        f (A.dD (B.cO (q, s + t))).1) =
      (A.dD (B.cO (q, s + t))).2 := by ring
  rw [hcancel]
  exact A.aif (hct q)
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Matrix.Norms.Elementwise
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem vK0 {q r : G.Point} (h : q = r) {τ : ℝ}
    (hq : G.e9.rW q = T - τ) (hr : G.e9.rW r = T - τ)
    (f : G.Point → ℝ) {U : G.Horizontal q} {V : G.Horizontal r} (hV : HEq U V) :
    arB G.wC q U U + baM G ⟨q, hq⟩ f U U =
      arB G.wC r V V + baM G ⟨r, hr⟩ f V V := by
  cases h
  cases hV
  rfl
theorem vK1
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (v : Fin n → G.Horizontal x)
    {Z : G.Horizontal x} {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
    (hz : (Z, s) ∈ aFx G E) (i : Fin n) :
    HasDerivWithinAt (fun r => dSk E v Z r i i)
      (4 * s * (arB G.wC (E.gamma Z s)
          (E.differential Z s hs (v i)) (E.differential Z s hs (v i)) +
        baM G ⟨E.gamma Z s, E.clock Z s hs⟩
          (azw G T 0 x)
          (E.differential Z s hs (v i)) (E.differential Z s hs (v i))))
      (nU 0 (s ^ 2)) s := by
  let R := E.adZ Z s hs hpos
  let Q : cbg G R.curve (nU 0 (s ^ 2)) :=
    bTq jo j5
      (cIP E Z s hs hpos) (v i)
  have hsC : s ∈ nU 0 (s ^ 2) := by
    simpa only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le] using
      (show s ∈ Icc 0 s from ⟨hpos.le, le_rfl⟩)
  have hpoint := cmx E Z hs hpos hsC
  have hq := R.ay6 s hsC
  have hd := jFB R Q.extension Q.extension hsC
  change HasDerivWithinAt
    (fun r => G.e9.q8.inner (R.curve r) (Q.field r) (Q.field r))
    (G.e9.q8.inner (R.curve s) (bjg Q s) (Q.field s) +
      G.e9.q8.inner (R.curve s) (Q.field s) (bjg Q s) +
      4 * s * arB G.wC (R.curve s) (Q.field s) (Q.field s)) _ s at hd
  rw [G.e9.q8.symm (R.curve s) (Q.field s)] at hd
  have hh := vKW v8 jo j5 E
    hs hpos hz hpoint hq (v i)
  change G.e9.q8.inner (R.curve s)
    (bjg Q s) (Q.field s) = _ at hh
  rw [hh] at hd
  have hd' : HasDerivWithinAt
      (fun r => G.e9.q8.inner (R.curve r) (Q.field r) (Q.field r))
      (4 * s * (arB G.wC (R.curve s) (Q.field s) (Q.field s) +
        baM G ⟨R.curve s, hq⟩ (azw G T 0 x)
          (Q.field s) (Q.field s))) (nU 0 (s ^ 2)) s := by
    convert hd using 1
    ring
  rw [vK0 hpoint hq (E.clock Z s hs) (azw G T 0 x)
    (iju jo j5 E Z (v i) hs hpos hsC hs)] at hd'
  exact hd'.congr_of_mem
    (fun r hr => lxY jo j5 E v hs hpos hr i i) hsC
theorem vK2
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (v : Fin n → G.Horizontal x)
    {Z : G.Horizontal x} {s b : ℝ} (hb : (Z, b) ∈ E.domain)
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) (hlt : s < b)
    (hz : (Z, s) ∈ aFx G E) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      HasDerivAt (dSk E v Z) B s ∧ ∀ i, B i i =
        4 * s * (arB G.wC (E.gamma Z s)
            (E.differential Z s hs (v i)) (E.differential Z s hs (v i)) +
          baM G ⟨E.gamma Z s, E.clock Z s hs⟩
            (azw G T 0 x)
            (E.differential Z s hs (v i)) (E.differential Z s hs (v i))) := by
  have hsm := (o2x jo j5 E v hb (hpos.trans hlt)).contDiffAt
    (Icc_mem_nhds hpos hlt)
  have hd := (hsm.differentiableAt (by simp)).hasDerivAt
  refine ⟨deriv (dSk E v Z) s, hd, ?_⟩
  intro i
  have hdi := hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) i
  have ars := vK1 v8 jo j5 E
    v hs hpos hz i
  have hC : UniqueDiffWithinAt ℝ (nU 0 (s ^ 2)) s := by
    simpa only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le] using
      (uniqueDiffOn_Icc hpos s ⟨hpos.le, le_rfl⟩)
  exact (hdi.hasDerivWithinAt.derivWithin hC).symm.trans (ars.derivWithin hC)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vKJ
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (b₀ : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (horth : ∀ i j, G.e9.q8.inner x (b₀ i) (b₀ j) =
      if i = j then 1 else 0)
    {Z : G.Horizontal x} {b : ℝ} (hb : (Z, b) ∈ E.domain) (hpos : 0 < b) :
    Tendsto (fun s : ℝ => dbV E b₀ Z s / s ^ n) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 : ℝ) ^ n)) := by
  have h := M10.lw6
    (vKY jo j5 E b₀ horth hb hpos)
  convert h using 1
  funext s
  rw [o2y]
  ring
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem o2o
    (j5 : aaM.{u} n) (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) :
    HasDerivWithinAt (E.bmG Z)
      (-bIY G (E.path Z s hs hpos)
        (fun t => aQB G (afA G.wC)
          ((E.path Z s hs hpos).curve t)) / s ^ 2) {r | (Z, r) ∈ E.domain} s := by
  let D := {r | (Z, r) ∈ E.domain}
  have hden : HasDerivWithinAt (fun r : ℝ => 2 * r) 2 D s := by
    simpa only [id_eq, mul_one] using (hasDerivWithinAt_id s D).const_mul 2
  have hquot := (E.d8X Z s hs hpos).div hden
    (mul_pos zero_lt_two hpos).ne'
  have heq : E.bmG Z =ᶠ[𝓝[D] s] (fun r => E.action Z r / (2 * r)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpos)]
      with r hr hr0
    exact E.c0M Z r hr hr0
  apply (hquot.congr_of_eventuallyEq_of_mem heq hs).congr_deriv
  rw [luo j5 E hs hpos]
  field_simp [hpos.ne']
  ring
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
  {T τ σ : ℝ} {x : G.Point} {E : acB G T x}
theorem vLa
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (H : alT G T τ x E) (Hσ : alT G T σ x E)
    (D : cmE G T τ x E H)
    (Dσ : cmE G T σ x E Hσ)
    (hμ : D.btp = Dσ.btp)
    {W : Set (G.Horizontal x)} (hW : W ⊆ H.carrier) (hWσ : W ⊆ Hσ.carrier)
    (hm : MeasurableSet W)
    (hi : IntegrableOn (fun Z => bXh H (H.ahe Z) *
      D.jacobian Z) W D.btp)
    (hiσ : IntegrableOn (fun Z => bXh Hσ (Hσ.ahe Z) *
      Dσ.jacobian Z) W Dσ.btp)
    (hle : ∀ Z ∈ W,
      bXh H (H.ahe Z) * D.jacobian Z ≤
        bXh Hσ (Hσ.ahe Z) * Dσ.jacobian Z) :
    (∫ q in H.ahe '' W, bXh H q
      ∂m7 (G.slices (T - τ)).abN) ≤
    (∫ q in Hσ.ahe '' W, bXh Hσ q
      ∂m7 (G.slices (T - σ)).abN) := by
  rw [← (o2A D hW hm _
    (jGz jo j5 H)).2,
    ← (o2A Dσ hWσ hm _
      (jGz jo j5 Hσ)).2]
  rw [hμ] at hi ⊢
  exact setIntegral_mono_on hi hiσ hm hle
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
theorem vyB
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) (hz : (Z, s) ∈ aFx G E)
    (hpoint : (E.adZ Z s hs hpos).curve s = E.gamma Z s) :
    aQB G (azw G T 0 x) (E.gamma Z s) =
      afA G.wC (E.gamma Z s) -
        aQx G T 0 (s ^ 2) x (E.gamma Z s) / s ^ 2 +
        bIY G (E.path Z s hs hpos)
          (fun t => aQB G (afA G.wC)
            ((E.path Z s hs hpos).curve t)) / (2 * s ^ 2 * Real.sqrt (s ^ 2)) := by
  have hK := luo j5 E hs hpos
  have hS := congrArg (afA G.wC) hpoint
  rw [hS] at hK
  obtain ⟨_, _, _, _, _, hl⟩ := ihY E hz
  rw [E.c0M Z s hs hpos] at hl
  rw [vyF v8 jo j5 E hs hpos hz hpoint,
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
theorem vxn
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) (hz : (Z, s) ∈ aFx G E)
    (hpoint : (E.adZ Z s hs hpos).curve s = E.gamma Z s)
    (hq : G.e9.rW ((E.adZ Z s hs hpos).curve s) = T - s ^ 2)
    (fPP : ct6 (τ₁ := 0) G x
        ⟨(E.adZ Z s hs hpos).curve s, hq⟩ =
      (n : ℝ) / (2 * s ^ 2) -
        afA G.wC ((E.adZ Z s hs hpos).curve s) -
        bIY G (E.path Z s hs hpos)
          (fun t => aQB G (afA G.wC)
            ((E.path Z s hs hpos).curve t)) / (2 * s ^ 2 * Real.sqrt (s ^ 2)))
    (P : Fin n → ∀ r, G.Horizontal ((E.adZ Z s hs hpos).curve r))
    (hP : ∀ i, bFV (E.adZ Z s hs hpos)
      (Real.sqrt 0) (Real.sqrt (s ^ 2)) (P i))
    (EP : ∀ i, ahK G (E.adZ Z s hs hpos).curve
      (nU 0 (s ^ 2)) (P i))
    (horth : ∀ r ∈ nU 0 (s ^ 2), ∀ i j,
      G.e9.q8.inner ((E.adZ Z s hs hpos).curve r)
        (P i r) (P j r) = if i = j then 1 else 0) (i : Fin n) :
    (∫ r in 0..s, aIn (E.adZ Z s hs hpos)
      (bmN (EP i)) (bmN (EP i)) r) =
      (2 * s) * baM G
        ⟨(E.adZ Z s hs hpos).curve s, hq⟩ (azw G T 0 x)
          (P i s) (P i s) := by
  classical
  let R := E.adZ Z s hs hpos
  let q : (G.slices (T - s ^ 2)).Point := ⟨R.curve s, hq⟩
  let H := ct5 G (E.path Z s hs hpos)
    (fun r => aQB G (afA G.wC)
      ((E.path Z s hs hpos).curve r))
  let J := fun k => aIn R (bmN (EP k))
    (bmN (EP k))
  let L := fun k => baM G q (azw G T 0 x)
    (P k s) (P k s)
  have hsC : s ∈ nU 0 (s ^ 2) := by
    simpa only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le] using
      (show s ∈ Icc 0 s from ⟨hpos.le, le_rfl⟩)
  obtain ⟨b, hb⟩ := ltU (R.curve s) (fun k => P k s)
    (horth s hsC)
  have bg8 : q.val ∈ range (fun z : aFx G E => E.gamma z.1.1 z.1.2) := by
    change R.curve s ∈ _
    rw [show R.curve s = E.gamma Z s from hpoint]
    exact ⟨⟨(Z, s), hz⟩, rfl⟩
  have htrace := jEK x q
    (ih0 jo j5 E q bg8) b (by
      intro k j
      simpa only [hb k, hb j] using horth s hsC k j)
  have e9m : (∑ k, L k) = ct6 (τ₁ := 0) G x q := by
    simpa only [L, hb] using htrace.symm
  have hbound (k : Fin n) : L k ≤ (∫ r in 0..s, J k r) / (2 * s) := by
    have hY0 : cA1 (Real.sqrt 0) (Real.sqrt (s ^ 2)) (P k) 0 = 0 := by
      simp only [cA1, Real.sqrt_zero, sub_self, zero_div, zero_smul]
    have h := ltQ v8 jo j5
      E hs hpos hz hpoint hq (bmN (EP k)) hY0
    have hYs : cA1 (Real.sqrt 0) (Real.sqrt (s ^ 2)) (P k) s = P k s := by
      simp only [cA1, Real.sqrt_zero, Real.sqrt_sq hpos.le, sub_zero,
        div_self hpos.ne', one_smul]
    simpa only [hYs] using h
  have cIJ : (∫ t in 0..s ^ 2, Real.sqrt t * (Real.sqrt t - Real.sqrt 0) ^ 2 * H t) =
      bIY G (E.path Z s hs hpos)
        (fun t => aQB G (afA G.wC)
          ((E.path Z s hs hpos).curve t)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (sq_nonneg s)
    intro t ht
    simp only [Real.sqrt_zero, sub_zero, Real.sq_sqrt ht.1.le]
    exact mul_right_comm _ _ _ |>.trans (by dsimp only [H]; ring)
  have hsum := jEL R jo j5 P hP EP horth
    (ltV j5 E hs hpos)
  change (∑ k, ∫ r in Real.sqrt 0..Real.sqrt (s ^ 2), J k r) =
    (n : ℝ) / (Real.sqrt (s ^ 2) - Real.sqrt 0) -
      2 * Real.sqrt (s ^ 2) * afA G.wC
        (R.curve (Real.sqrt (s ^ 2))) -
      (∫ t in 0..s ^ 2, Real.sqrt t * (Real.sqrt t - Real.sqrt 0) ^ 2 * H t) /
        (Real.sqrt (s ^ 2) - Real.sqrt 0) ^ 2 at hsum
  rw [cIJ, Real.sqrt_zero, Real.sqrt_sq hpos.le, sub_zero] at hsum
  have ajC : (∑ k, ∫ r in 0..s, J k r) / (2 * s) =
      ct6 (τ₁ := 0) G x q := by
    rw [hsum, fPP, Real.sqrt_sq hpos.le]
    field_simp [hpos.ne']
    ring
  let D := fun k => (∫ r in 0..s, J k r) / (2 * s) - L k
  have hnonneg (k : Fin n) : 0 ≤ D k := sub_nonneg.mpr (hbound k)
  have dPq : (∑ k, D k) = 0 := by
    simp only [D, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [ajC, e9m, sub_self]
  have hzD := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnonneg k)).mp dPq i
    (Finset.mem_univ i)
  have hfrac : (∫ r in 0..s, J i r) / (2 * s) = L i := sub_eq_zero.mp hzD
  exact ((div_eq_iff (mul_pos zero_lt_two hpos).ne').mp hfrac).trans (mul_comm _ _)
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
theorem vyw
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (ha : 0 < a) (hp : ajV p)
    (R : agU G p)
    (U : Set G.Point) (hU : IsOpen U) (hy : y ∈ U)
    (hf : ContMDiffOn (gI n) (𝓘(ℝ, ℝ)) ∞
      (azw G T a x) U)
    (hstart : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n)
      p.curve (Icc a b) a)
    (hderiv : mfderivWithin (𝓘(ℝ, ℝ)) (gI n) p.curve (Icc a b) a 1 =
      -G.e9.ajt (p.curve a) + (p.zP a).val)
    (B : Module.Basis (Fin n) ℝ (G.Horizontal y))
    (hB : ∀ i j, G.e9.q8.inner y (B i) (B j) =
      if i = j then 1 else 0) :
    let K := bIY G p
      (fun t => aQB G (afA G.wC) (p.curve t))
    let C := Real.rpow (a / b) (3 / 2 : ℝ) *
      (afA G.wC (p.curve a) +
        G.e9.q8.inner (p.curve a)
          (p.zP a) (p.zP a))
    aQB G (azw G T a x) y =
        afA G.wC y - aQx G T a b x y / b +
          K / (2 * b * Real.sqrt b) - C / 2 ∧
      dCk (T := T) (τ₁ := a) G x y B =
        aQx G T a b x y / b - K / (b * Real.sqrt b) -
          afA G.wC y + C := by
  have hb := ha.trans p.ad4
  have hpoint : R.curve (Real.sqrt b) = y := by
    rw [R.agrees _ ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩,
      Real.sq_sqrt hb.le, p.aQy]
  have hS := congrArg (afA G.wC) hpoint
  have ht := vx4 v8 j5 hp R U hU hy hf
  rw [congrArg (aQB G (azw G T a x)) hpoint, hS] at ht
  have hK := vyo v8 j5 hp R hstart hderiv
  rw [hS] at hK
  have hg := vya v8 j5 hp R U hU hy hf B hB
  have h := vx8 ha hb (ag5 G p)
    (G.e9.q8.inner (R.curve (Real.sqrt b))
      (R.zP (Real.sqrt b)) (R.zP (Real.sqrt b)))
    (afA G.wC y)
    (afA G.wC (p.curve a) +
      G.e9.q8.inner (p.curve a)
        (p.zP a) (p.zP a))
    _ _ _ hK ht hg
  rw [← gzH p hp] at h
  exact h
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
theorem vJy
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (E : acB G T x)
    {B : Set (G.Horizontal x)} (hB : Qk B)
    {δ : ℝ} (hδ : 0 < δ) (ko : Icc (T - δ) T ⊆ I.domain)
    {C : ℝ} (hC : 0 ≤ C)
    (kq : ∀ q : G.Point, G.e9.rW q ∈ Icc (T - δ) T →
      bfH G.wC q ≤ C) :
    ∃ N : Set (G.Horizontal x), IsOpen N ∧ B ⊆ N ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
        ∀ W ∈ N, ∀ τ ∈ Ioc 0 ε, caV G T τ x E W := by
  obtain ⟨b, U, lift, hU, hxU, hlift, hright, htime⟩ := cbj G x
  have vJz : ContinuousOn (fun q => (lift q).2.val) U :=
    continuous_subtype_val.comp_continuousOn hlift.continuousOn.snd
  obtain ⟨O, hO, xQ, hOU, S, hS, hconvex, hSU, jU⟩ :=
    vEu hU hxU (fun q => (lift q).2.val) vJz
      (G.jN.wA b).isOpen (lift x).2.property
  obtain ⟨N, η, M, A, hN, hBN, hη, hηδ, _hM, hA, w7, oM, afT⟩ :=
    vJh j5 E (hB.insert 0) b lift hO xQ
      (hlift.mono hOU) hδ ko
  obtain ⟨ε, hε, hεη, hunique⟩ :=
    vJA v8 j5 E b lift
      hU hlift hright htime hO xQ hOU hS hconvex hSU jU
      (hBN (mem_insert 0 B)) hη hηδ hA hC kq w7 oM afT
  exact ⟨N, hN, (subset_insert 0 B).trans hBN, ε, hε, hεη.trans hηδ, hunique⟩
theorem vxd (v8 : ao8.{0} n)
    (j5 : aaM.{u} n)
    (G : wN n X time I) : jEC G := by
  intro T x E B K δ hδ ko hB _hK hKN _hR kq
  obtain ⟨C, hC, kq⟩ := kq
  obtain ⟨N, hN, hBN, η, hη, hηδ, hunique⟩ :=
    vJy v8 j5 E hB hδ ko hC kq
  exact vJt E hB hKN hδ ko
    hN hBN hη hηδ hunique
end PoincareMT.k6
end
section
noncomputable section
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
open Set Filter MeasureTheory TopologicalSpace PoincareMT
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X} {hc : ap7 p}
def bPR (x y : at4 p hc) : ℝ :=
  Real.arccos (1 - dist x y ^ 2 / 2)
theorem jMh (x y : at4 p hc) : dist x y ≤ 2 :=
  pjF hc x y
theorem jMi (x y : at4 p hc) : 0 ≤ bPR x y :=
  Real.arccos_nonneg _
theorem wst (x y : at4 p hc) : bPR x y ≤ Real.pi :=
  Real.arccos_le_pi _
theorem pjG (x y : at4 p hc) :
    Real.cos (bPR x y) = 1 - dist x y ^ 2 / 2 := by
  apply Real.cos_arccos
  · nlinarith [jMh x y, dist_nonneg (x := x) (y := y)]
  · nlinarith [sq_nonneg (dist x y)]
theorem lIk (x y : at4 p hc) :
    bPR x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hh := pjG x y
    rw [h, Real.cos_zero] at hh
    exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])
  · rintro rfl
    simp [bPR]
private theorem pjH (x z : at4 p hc) (r : ℝ≥0) :
    dist x.1 (aGL hc r z.1) ^ 2 =
      (r : ℝ) ^ 2 + 1 - 2 * r * Real.cos (bPR x z) := by
  rw [pjI, x.property, z.property, pjG]
  change (r : ℝ) ^ 2 * (1 : ℝ) ^ 2 + 1 ^ 2 - r * (1 ^ 2 + 1 ^ 2 - dist x z ^ 2) = _
  ring
theorem wsu (x z y : at4 p hc) :
    bPR x y ≤ bPR x z + bPR z y := by
  by_cases hx : x = z
  · subst z
    simp [bPR]
  by_cases hy : y = z
  · subst z
    simp [bPR]
  let A := bPR x z
  let B := bPR y z
  have hA : 0 < A := lt_of_le_of_ne (jMi x z)
    (Ne.symm (mt (lIk x z).mp hx))
  have hB : 0 < B := lt_of_le_of_ne (jMi y z)
    (Ne.symm (mt (lIk y z).mp hy))
  have hcomm : bPR z y = B := by simp only [B, bPR, dist_comm z y]
  rw [hcomm]
  change bPR x y ≤ A + B
  by_cases abo : Real.pi ≤ A + B
  · exact (wst x y).trans abo
  have hsum : A + B < Real.pi := lt_of_not_ge abo
  have hu : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hv : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  let S := Real.sin A + Real.sin B
  have hS : 0 < S := add_pos hu hv
  let r := (Real.cos A * Real.sin B + Real.cos B * Real.sin A) / S
  have hr : 0 < r := by
    apply div_pos _ hS
    have hh := Real.sin_pos_of_pos_of_lt_pi (add_pos hA hB) hsum
    rw [Real.sin_add] at hh
    nlinarith only [hh]
  let R : ℝ≥0 := ⟨r, hr.le⟩
  let w := aGL hc R z.1
  let L := Real.sqrt ((Real.cos A - Real.cos B) ^ 2 + S ^ 2)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L ^ 2 = (Real.cos A - Real.cos B) ^ 2 + S ^ 2 := Real.sq_sqrt (by positivity)
  have hRA : r - Real.cos A = Real.sin A * (Real.cos B - Real.cos A) / S := by
    dsimp only [r, S]
    field_simp
    ring
  have hRB : r - Real.cos B = Real.sin B * (Real.cos A - Real.cos B) / S := by
    dsimp only [r, S]
    field_simp
    ring
  have eMg : dist x.1 w = Real.sin A / S * L := by
    have hh := pjH x z R
    change dist x.1 w ^ 2 = r ^ 2 + 1 - 2 * r * Real.cos A at hh
    have aek : dist x.1 w ^ 2 = (Real.sin A / S * L) ^ 2 := by
      calc
        _ = (r - Real.cos A) ^ 2 + Real.sin A ^ 2 := by nlinarith only [hh, Real.sin_sq_add_cos_sq A]
        _ = _ := by rw [hRA, mul_pow, hL2]; field_simp; ring
    nlinarith only [aek, dist_nonneg (x := x.1) (y := w), mul_nonneg (div_pos hu hS).le hL]
  have k4e : dist y.1 w = Real.sin B / S * L := by
    have hh := pjH y z R
    change dist y.1 w ^ 2 = r ^ 2 + 1 - 2 * r * Real.cos B at hh
    have aek : dist y.1 w ^ 2 = (Real.sin B / S * L) ^ 2 := by
      calc
        _ = (r - Real.cos B) ^ 2 + Real.sin B ^ 2 := by nlinarith only [hh, Real.sin_sq_add_cos_sq B]
        _ = _ := by rw [hRB, mul_pow, hL2]; field_simp
    nlinarith only [aek, dist_nonneg (x := y.1) (y := w), mul_nonneg (div_pos hv hS).le hL]
  have ahd : dist x y ≤ L := by
    have hh := dist_triangle x.1 w y.1
    rw [dist_comm w y.1, eMg, k4e] at hh
    have ajC : Real.sin A / S * L + Real.sin B / S * L = L := by
      rw [← add_mul, ← add_div, show Real.sin A + Real.sin B = S from rfl, div_self hS.ne', one_mul]
    exact hh.trans_eq ajC
  have wsv : L ^ 2 = 2 - 2 * Real.cos (A + B) := by
    rw [Real.cos_add]
    dsimp only [S] at hL2
    nlinarith only [hL2, Real.sin_sq_add_cos_sq A, Real.sin_sq_add_cos_sq B]
  have hcos : Real.cos (A + B) ≤ 1 - dist x y ^ 2 / 2 := by
    nlinarith only [wsv, sq_le_sq₀ (dist_nonneg (x := x) (y := y)) hL |>.mpr ahd]
  exact (Real.arccos_le_arccos hcos).trans_eq (Real.arccos_cos (add_pos hA hB).le hsum.le)
theorem wsw (x y : at4 p hc) :
    bPR x y = 2 * Real.arcsin (dist x y / 2) := by
  have nW : -(1 : ℝ) ≤ dist x y / 2 := by linarith [dist_nonneg (x := x) (y := y)]
  have tW : dist x y / 2 ≤ 1 := by linarith [jMh x y]
  have hcos : Real.cos (2 * Real.arcsin (dist x y / 2)) = 1 - dist x y ^ 2 / 2 := by
    rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (Real.arcsin (dist x y / 2)),
      Real.sin_arcsin nW tW]
    ring
  change Real.arccos _ = _
  rw [← hcos]
  apply Real.arccos_cos
  · exact mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr (div_nonneg dist_nonneg (by norm_num)))
  · linarith [Real.arcsin_le_pi_div_two (dist x y / 2)]
theorem wsx {c : ℝ} (hc1 : 1 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : at4 p hc,
      dist x y < δ → bPR x y ≤ c * dist x y := by
  let f := fun s : ℝ => 2 * Real.arcsin (s / 2)
  have hd : HasDerivAt f 1 0 := by
    have h0 : HasDerivAt Real.arcsin 1 (id (0 : ℝ) / 2) := by
      simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    have hh := (h0.comp 0 ((hasDerivAt_id (0 : ℝ)).div_const 2)).const_mul 2
    simpa [f] using hh
  have hlim : Tendsto (fun s : ℝ => f s / s) (𝓝[>] 0) (𝓝 1) := by
    simpa [f, smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have cQ : ∀ᶠ s : ℝ in 𝓝[>] 0, f s / s < c := hlim.eventually (gt_mem_nhds hc1)
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp cQ
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  by_cases heq : x = y
  · subst y
    simp [bPR]
  have hpos : 0 < dist x y := dist_pos.mpr heq
  have hh := hsub ⟨hpos, hxy⟩
  rw [wsw]
  exact ((div_lt_iff₀ hpos).mp hh).le
private theorem kIe {a b : ℝ≥0∞}
    (h : ∀ c : ℝ, 1 < c → a ≤ ENNReal.ofReal c * b) : a ≤ b := by
  by_cases hb : b = ⊤
  · simp [hb]
  have hfinite : ENNReal.ofReal (2 : ℝ) * b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hfinite (h 2 (by norm_num))
  apply (ENNReal.toReal_le_toReal ha hb).mp
  apply (le_iff_forall_one_lt_le_mul₀ ENNReal.toReal_nonneg).mpr
  intro c hc
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) (h c hc)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ c)] at hh
  simpa only [mul_comm] using hh
theorem wsy {n : ℕ}
    (hcover : ∀ x : at4 p hc,
      ∃ (d : ar7 hc n) (z : d.Level), (d.aRo z).1 = x) :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    ∀ γ : ℝ → at4 p hc, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ →
      ENNReal.ofReal (bPR (γ 0) (γ 1)) ≤ (btO hcover).pathELength γ 0 1 := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  intro γ hγ
  let g := btO hcover
  let : Bundle.RiemannianBundle
      (TangentSpace (𝓡 n) : at4 p hc → Type _) := ⟨g.toRiemannianMetric⟩
  apply kIe
  intro c hc1
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨δ, hδ, hangle⟩ := wsx (hc := hc) hc1
  let U := fun s : unitInterval => (fun t : unitInterval => γ t) ⁻¹' Metric.ball (γ s) (δ / 2)
  have hUopen : ∀ s, IsOpen (U s) := fun s =>
    Metric.isOpen_ball.preimage (hγ.continuous.comp continuous_subtype_val)
  have hUcover : univ ⊆ ⋃ s, U s := by
    intro s _
    apply mem_iUnion.mpr
    exact ⟨s, by change dist (γ s) (γ s) < δ / 2; rw [dist_self]; positivity⟩
  obtain ⟨t, ht0, dMq, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hUopen hUcover
  have hstep (k : ℕ) : ENNReal.ofReal (bPR (γ (t k)) (γ (t (k + 1)))) ≤
      ENNReal.ofReal c * g.pathELength γ (t k) (t (k + 1)) := by
    obtain ⟨s, hts⟩ := hsub k
    have htime : (t k : ℝ) ≤ t (k + 1) := dMq (Nat.le_succ k)
    have hleft : dist (γ (t k)) (γ s) < δ / 2 := hts ⟨le_rfl, htime⟩
    have hright : dist (γ (t (k + 1))) (γ s) < δ / 2 := hts ⟨htime, le_rfl⟩
    have tO : dist (γ (t k)) (γ (t (k + 1))) < δ := by
      have hh := dist_triangle (γ (t k)) (γ s) (γ (t (k + 1)))
      rw [dist_comm (γ s) (γ (t (k + 1)))] at hh
      linarith
    have ahd : edist (γ (t k)) (γ (t (k + 1))) ≤ g.pathELength γ (t k) (t (k + 1)) :=
      (wsz hcover _ _).trans
        (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl htime)
    calc
      _ ≤ ENNReal.ofReal (c * dist (γ (t k)) (γ (t (k + 1)))) :=
        ENNReal.ofReal_le_ofReal (hangle _ _ tO)
      _ = ENNReal.ofReal c * edist (γ (t k)) (γ (t (k + 1))) := by
        rw [ENNReal.ofReal_mul hc0, edist_dist]
      _ ≤ _ := by gcongr
  have hind (k : ℕ) : ENNReal.ofReal (bPR (γ 0) (γ (t k))) ≤
      ENNReal.ofReal c * g.pathELength γ 0 (t k) := by
    induction k with
    | zero =>
        rw [ht0]
        change ENNReal.ofReal (bPR (γ 0) (γ 0)) ≤ _
        rw [(lIk _ _).mpr rfl, ENNReal.ofReal_zero]
        exact bot_le
    | succ k ih =>
        calc
          _ ≤ ENNReal.ofReal (bPR (γ 0) (γ (t k)) +
              bPR (γ (t k)) (γ (t (k + 1)))) :=
            ENNReal.ofReal_le_ofReal (wsu _ _ _)
          _ = ENNReal.ofReal (bPR (γ 0) (γ (t k))) +
              ENNReal.ofReal (bPR (γ (t k)) (γ (t (k + 1)))) :=
            ENNReal.ofReal_add (jMi _ _) (jMi _ _)
          _ ≤ ENNReal.ofReal c * g.pathELength γ 0 (t k) +
              ENNReal.ofReal c * g.pathELength γ (t k) (t (k + 1)) := add_le_add ih (hstep k)
          _ = _ := by
            rw [← mul_add]
            congr 1
            exact Manifold.pathELength_add (I := 𝓡 n) (γ := γ)
              (t k).property.1 (dMq (Nat.le_succ k))
  have hfinal := hind N
  rw [hN N le_rfl] at hfinal
  exact hfinal
theorem wsA {n : ℕ}
    (hcover : ∀ x : at4 p hc,
      ∃ (d : ar7 hc n) (z : d.Level), (d.aRo z).1 = x) :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    ∀ x y : at4 p hc,
      ENNReal.ofReal (bPR x y) ≤ (btO hcover).edist x y := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  intro x y
  let : Bundle.RiemannianBundle
      (TangentSpace (𝓡 n) : at4 p hc → Type _) :=
    ⟨(btO hcover).toRiemannianMetric⟩
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt (I := 𝓡 n) hr zero_lt_one
  have hle := wsy hcover γ hγ
  rw [h0, h1] at hle
  exact hle.trans_lt hlen
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
open Poincare.air.alU
private theorem wsB
    {n : ℕ} (hn : 1 ≤ n) {S : Type*} [MetricSpace S]
    [Qd (Qb ℝ (Fin n)) S] (x : S) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : S, y ≠ x ∧ dist x y < ε := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : PerfectSpace (Qb ℝ (Fin n)) := perfectSpace_of_module ℝ _
  let e := chartAt (Qb ℝ (Fin n)) x
  have hx : x ∈ e.source := mem_chart_source _ x
  have hxe : e x ∈ e.target := e.map_source hx
  have hball : e.symm ⁻¹' Metric.ball x ε ∈ 𝓝 (e x) := by
    apply (e.continuousAt_symm hxe).preimage_mem_nhds
    simpa only [e.left_inv hx] using Metric.ball_mem_nhds x hε
  obtain ⟨u, hu, c0i⟩ := nhdsWithin_neBot.mp
    (inferInstance : NeBot (𝓝[≠] (e x)))
    (inter_mem (e.open_target.mem_nhds hxe) hball)
  have hneq : u ≠ e x := by simpa using c0i
  refine ⟨e.symm u, ?_, ?_⟩
  · intro h
    exact hneq ((e.right_inv hu.1).symm.trans (congrArg e h))
  · simpa only [mem_preimage, Metric.mem_ball, dist_comm] using hu.2
theorem wsC
    {m n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [NoncompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (g : RiemannianMetric m M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW) (p : M) (hn : 1 ≤ n) :
    letI := g.toMetricSpace
    let hc := g.a4u D hcomplete hsec p
    ∀ hcover : ∀ x : at4 p hc,
      ∃ (d : ar7 hc n) (z : d.Level), (d.aRo z).1 = x,
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    ∀ x y : at4 p hc,
      (btO hcover).edist x y = ENNReal.ofReal (Real.arccos (1 - dist x y ^ 2 / 2)) := by
  let := g.toMetricSpace
  dsimp only
  intro hcover
  let hc := g.a4u D hcomplete hsec p
  let := aZX hc n hcover
  let := a4t hc n hcover
  let gL := btO hcover
  intro x y
  apply le_antisymm _ (wsA hcover x y)
  have tO (z : at4 p hc) (hxz : dist x z < 2) :
      gL.edist x z ≤ ENNReal.ofReal (Real.arccos (1 - dist x z ^ 2 / 2)) :=
    g.wsD D hcomplete hsec p hcover x z hxz
  by_cases hxy : dist x y < 2
  · exact tO y hxy
  have hxy2 : dist x y = 2 := le_antisymm (jMh x y) (le_of_not_gt hxy)
  have hangle : Real.arccos (1 - dist x y ^ 2 / 2) = Real.pi := by
    rw [hxy2]
    norm_num
  change gL.edist x y ≤ ENNReal.ofReal (Real.arccos (1 - dist x y ^ 2 / 2))
  rw [hangle]
  let A := {z : at4 p hc | gL.edist x z ≤ ENNReal.ofReal Real.pi}
  have hA : IsClosed A := by
    let : Bundle.RiemannianBundle
        (TangentSpace (𝓡 n) : at4 p hc → Type _) := ⟨gL.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : at4 p hc → Type _) :=
      ⟨⟨gL.inner, gL.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace (at4 p hc) := EMetricSpace.ofRiemannianMetric (𝓡 n) _
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hyA : y ∈ closure A := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨z, hzy, hyz⟩ := wsB hn y hε
    have hbound := g.pjJ
      D hcomplete hsec p x y z hxy2
    have hpos : 0 < dist y z := dist_pos.mpr hzy.symm
    have hxz : dist x z < 2 := by nlinarith [dist_nonneg (x := x) (y := z)]
    refine ⟨z, ?_, ?_⟩
    · exact (tO z hxz).trans (ENNReal.ofReal_le_ofReal (Real.arccos_le_pi _))
    · simpa only [dist_comm] using hyz
  change y ∈ A
  rwa [hA.closure_eq] at hyA
end PoincareMT.RiemannianMetric
universe u
namespace PoincareMT.bY
open Poincare.air.alU
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter PoincareMT Manifold
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X} (hc : ap7 p)
def b1Z (z : at4 p hc) :
    aLt p hc :=
  ⟨z.val, by rw [z.property]; exact zero_lt_one⟩
@[simp] theorem ae7j (z : at4 p hc) :
    (b1Z hc z).val = z.val := rfl
variable {hc} {n : ℕ}
  (hne : Nonempty (aLt p hc))
  (hcover : ∀ z : at4 p hc,
    ∃ (d : ar7 hc n) (x : d.Level), (d.aRo x).1 = z)
theorem wwC :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (b1Z hc) ∧
      ∀ z, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) (b1Z hc) z) := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  let D := wsh hne hcover
  let j : at4 p hc → cSG × at4 p hc :=
    fun z => (⟨1, by change (0 : ℝ) < 1; norm_num⟩, z)
  have hj : ContMDiff (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ j :=
    contMDiff_const.prodMk contMDiff_id
  have heq : D ∘ j = b1Z hc := by
    funext z
    apply Subtype.ext
    change aGL hc 1 z.val = z.val
    exact c2g hc _
  have hi : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (b1Z hc) := by
    rw [← heq]
    exact D.contMDiff.comp hj
  let N : aLt p hc → at4 p hc :=
    fun a => (D.symm a).2
  have hN : ContMDiff (𝓡 (n + 1)) (𝓡 n) ∞ N := contMDiff_snd.comp D.symm.contMDiff
  have hleft : N ∘ b1Z hc = id := by
    rw [← heq]
    funext z
    exact congrArg Prod.snd (D.symm_apply_apply (j z))
  refine ⟨hi, fun z => ?_⟩
  have hd := mfderiv_comp z (hN.mdifferentiable (by simp) _) (hi.mdifferentiable (by simp) z)
  rw [hleft, mfderiv_id] at hd
  exact (ContinuousLinearMap.leftInverse_of_comp hd.symm).injective
variable (hc) {Q : Type*} (f : Q → aLt p hc)
  (hunit : {a : aLt p hc | alk hc a.val = 1} ⊆ range f)
def c2j (z : at4 p hc) : Q :=
  Classical.choose (hunit (show alk hc (b1Z hc z).val = 1
    from z.property))
theorem fTR (z : at4 p hc) :
    f (c2j hc f hunit z) = b1Z hc z :=
  Classical.choose_spec (hunit z.property)
theorem wwh
    [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Q]
    [IsManifold (𝓡 (n + 1)) ∞ Q] (hf : Topology.IsOpenEmbedding f) :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ f →
      ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (c2j hc f hunit) ∧
      ∀ z, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) (c2j hc f hunit) z) := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  intro buX
  obtain ⟨hi, hdi⟩ := wwC hne hcover
  have hb : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (c2j hc f hunit) := by
    intro z
    let : Nonempty Q := ⟨c2j hc f hunit z⟩
    have heq : c2j hc f hunit = Function.invFun f ∘ b1Z hc := by
      funext w
      apply hf.injective
      rw [fTR hc f hunit w, Function.comp_apply,
        Function.invFun_eq (hunit w.property)]
    rw [heq]
    exact ((adN.gD2 buX hf.injective).contMDiffAt
      (hf.isOpen_range.mem_nhds (hunit z.property))).comp z (hi z)
  refine ⟨hb, fun z => ?_⟩
  have heq : f ∘ c2j hc f hunit = b1Z hc :=
    funext (fTR hc f hunit)
  have hd := mfderiv_comp z (buX.mdifferentiable (by simp) _) (hb.mdifferentiable (by simp) z)
  rw [heq] at hd
  have hinj : Function.Injective ((mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) f
      (c2j hc f hunit z)).comp
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (c2j hc f hunit) z)) := by
    rw [← hd]
    exact hdi z
  intro u v huv
  apply hinj
  exact congrArg (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) f
    (c2j hc f hunit z)) huv
end Poincare.air.alU
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 8
open Set Filter Function
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qq M]
  {S : akq 3 M} {G : apL S} {q : ℕ → M}
  {L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1}
  {B : G.dGs L}
  {N : Type*} [Qa N]
  [Qd (Qb ℝ (Fin 2)) N] [Qf (𝓡 2) ∞ N]
  [T3Space N] [Qe N] [Qh N]
  {h : RiemannianMetric 2 N}
  {e : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L.f9.carrier}
  {base : N}
namespace fqi
variable (A : G.fqi L B h e base)
def center (k : ℕ) : M := q (L.subsequence (B.subsequence (k + A.offset)))
def level (k : ℕ) : ℝ := S.potential (A.center k)
theorem j31 (k : ℕ) (y : N) : S.potential (A.map k y) = A.level k :=
  A.qiO k y
def levelMap {a : ℝ}
    (hQ : ∀ x, a < S.potential x → 1 ≤ S.connection.aiZ S.potential x)
    (k : ℕ) (hk : a < A.level k) :
    N → akZ S.potential (S.metric.ahS S.a65) (A.level k) :=
  fun y => ⟨⟨A.map k y, by
    change 0 < Real.sqrt (S.connection.aiZ S.potential (A.map k y))
    exact Real.sqrt_pos.mpr (zero_lt_one.trans_le (hQ _ (by rw [A.j31]; exact hk)))⟩,
    A.j31 k y⟩
theorem qiP {a : ℝ}
    (hQ : ∀ x, a < S.potential x → 1 ≤ S.connection.aiZ S.potential x)
    (k : ℕ) (hk : a < A.level k) : Injective (A.levelMap hQ k hk) := by
  intro x y hxy
  apply A.graph_injective k
  exact congrArg (aai S.potential
    (S.metric.ahS S.a65) (A.level k)) hxy
theorem zey
    (hD : S.connection.adt) {a : ℝ}
    (hQ : ∀ x, a < S.potential x → 1 < S.connection.aiZ S.potential x)
    (hR : ∀ x, a < S.potential x → S.connection.aF x < 1)
    (k : ℕ) (hk : a < A.level k) (y : N) :
    (A.metric k).abj.aF y < 1 := by
  let U := S.metric.ahS S.a65
  let hreg := S.metric.atu S.a65
  let : Fact (Module.finrank ℝ (Qb ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu S.a65 U hreg 2 (A.level k)
  let := alx S.a65 U hreg 2 (A.level k)
  let F := A.levelMap (fun x hx => (hQ x hx).le) k hk
  have heq := aO.zfY
    S.a65 U hreg (A.level k) S.metric (A.metric k)
    (A.metric k).abj F (A.j30 k) (A.do4 k) y
  rw [heq]
  apply S.zeh hD U hreg (A.level k)
  · exact hR (A.map k y) (by rw [A.j31]; exact hk)
  · exact hQ (A.map k y) (by rw [A.j31]; exact hk)
variable [CompactSpace N] [Qq N]
theorem zgq {a : ℝ}
    (hQ : ∀ x, a < S.potential x → 1 ≤ S.connection.aiZ S.potential x)
    (hR : ∀ x, a < S.potential x → S.connection.aF x ≤ 1)
    {Φ : ℝ → M → M} (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x)
      (S.connection.cih S.potential))
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hs : Qm (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (Function.uncurry Φ))
    (c3E : e (base, 0) = L.base)
    (i j : ℕ) (hi : a < A.level i) (hij : A.level i ≤ A.level j)
    (hcenter : Φ (A.level j - A.level i) (A.center i) = A.center j) :
    (A.metric i).e6.real univ ≤ (A.metric j).e6.real univ := by
  let F := A.levelMap hQ i hi
  let F' := A.levelMap hQ j (hi.trans_le hij)
  have hbase : Φ (A.level j - A.level i)
      (aai S.potential (S.metric.ahS S.a65)
        (A.level i) (F base)) =
      aai S.potential (S.metric.ahS S.a65)
        (A.level j) (F' base) := by
    change Φ (A.level j - A.level i) (A.map i base) = A.map j base
    rw [A.map_base c3E, A.map_base c3E]
    exact hcenter
  obtain ⟨_, _, _, aeW⟩ :=
    S.connection.zga
      S.a65 hQ
      (fun x hx v _ => S.zfp x (hR x hx) v)
      h0 hΦ hadd hs hi hij F F' (A.j30 i) (A.j30 j)
      (A.qiP hQ i hi) (A.qiP hQ j (hi.trans_le hij))
      (A.mmP i) (A.mmP j) (A.metric i) (A.metric j)
      (A.do4 i) (A.do4 j) base base hbase
  exact aeW
theorem zew {a : ℝ}
    (hQ : ∀ x, a < S.potential x → 1 ≤ S.connection.aiZ S.potential x)
    (hR : ∀ x, a < S.potential x → S.connection.aF x ≤ 1)
    {Φ : ℝ → M → M} (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x)
      (S.connection.cih S.potential))
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hs : Qm (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (Function.uncurry Φ))
    (c3E : e (base, 0) = L.base) (tW : ∀ k, a < A.level k)
    (oW : Monotone A.level)
    (hcenter : ∀ i j, i ≤ j → Φ (A.level j - A.level i) (A.center i) = A.center j) :
    Monotone (fun k => (A.metric k).e6.real univ) := by
  intro i j hij
  exact A.zgq hQ hR h0 hΦ hadd hs c3E i j (tW i)
    (oW hij) (hcenter i j hij)
end fqi
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter Function
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qq M]
  {S : akq 3 M} (G : apL S) {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
  (B : G.dGs L)
  {N : Type*} [Qa N] [T3Space N] [CompactSpace N]
  [Qe N] [Qh N]
  [Qd (Qb ℝ (Fin 2)) N] [Qf (𝓡 2) ∞ N]
theorem zfr
    (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (h : RiemannianMetric 2 N)
    (e : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L.f9.carrier)
    (aoS : ∀ z, B.potential (e z) = z.2)
    (ad7 : ∀ (z : N × ℝ)
      (v w : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      (L.m4.metric 0).inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
        h.inner z.1 v.1 w.1 + v.2 * w.2)
    (base : N) (c3E : e (base, 0) = L.base) :
    Nonempty (G.fqi L B h e base) := by
  classical
  let F : ℕ → ℝ × N → ℝ := fun k z =>
    G.bDD L (B.subsequence k) (e (z.2, z.1))
  let V : ℕ → Set (ℝ × N) := fun k =>
    {z | e (z.2, z.1) ∈ L.exhaustion (B.subsequence k)}
  have hswap : Qm (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞
      (fun z : ℝ × N => e (z.2, z.1)) :=
    e.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hV (k : ℕ) : IsOpen (V k) := (L.ae9 _).preimage hswap.continuous
  have hdomain := B.qiC G L e e.contMDiff 1
  have hsmooth : ∀ᶠ k in atTop,
      Qi (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (F k) (V k) ∧
        Icc (-1 : ℝ) 1 ×ˢ (univ : Set N) ⊆ V k := by
    filter_upwards [hdomain] with k hk
    refine ⟨(G.iF0 L (B.subsequence k)).comp
      hswap.contMDiffOn (fun _ hx => hx), ?_⟩
    intro z hz
    exact hk z.2 z.1 hz.1
  have zL (δ : ℝ) (hδ : 0 < δ) :=
    B.zfK G L h e e.contMDiff aoS ad7 1 hδ
  obtain ⟨u, hroot, hu⟩ := Poincare.Manifold.zfX
    F V hV (by norm_num : (0 : ℝ) < 1) h.cV hsmooth
    (fun δ hδ => (zL δ hδ).mono fun k hk y s hs => (hk y s hs).1)
    (fun δ hδ => (zL δ hδ).mono fun k hk y s hs =>
      (hk y s ⟨hs.1.le, hs.2.le⟩).2.1)
    (fun δ hδ => (zL δ hδ).mono fun k hk y s hs v =>
      (hk y s ⟨hs.1.le, hs.2.le⟩).2.2 v)
  have jg := (G.iFZ L hD p alQ).comp
    B.ahP.tendsto_atTop
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (hroot.and (hdomain.and (jg.eventually_gt_atTop 0)))
  let v : ℕ → N → ℝ := fun k => u (k + k₀)
  have adX (k : ℕ) := hk₀ (k + k₀) (Nat.le_add_left _ _)
  have hv (k : ℕ) : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ (v k) := (adX k).1.1
  have bE0 (k : ℕ) (y : N) : v k y ∈ Ioo (-1) 1 := ((adX k).1.2.1 y).1
  have zgk (k : ℕ) (y : N) :
      G.bDD L (B.subsequence (k + k₀)) (e (y, v k y)) = 0 :=
    ((adX k).1.2.1 y).2
  have d3h (k : ℕ) : v k base = 0 := by
    have hzero : F (k + k₀) (0, base) = 0 := by
      change G.bDD L (B.subsequence (k + k₀)) (e (base, 0)) = 0
      rw [c3E, G.mmL]
    exact (((adX k).1.2.2 base 0 (by constructor <;> norm_num)).mp hzero).symm
  have hmem (k : ℕ) (y : N) : e (y, v k y) ∈ L.exhaustion (B.subsequence (k + k₀)) :=
    (adX k).2.1 y (v k y) ⟨(bE0 k y).1.le, (bE0 k y).2.le⟩
  let ψ : ℕ → N → M := fun k => G.eXT L B e (v k) (k + k₀)
  have hψ (k : ℕ) : Qm (𝓡 2) (𝓡 3) ∞ (ψ k) := by
    intro y
    exact ((G.gM0 L (B.subsequence (k + k₀))).contMDiffAt
      ((L.ae9 _).mem_nhds (hmem k y))).comp y
        ((e.contMDiff (y, v k y)).comp y ((contMDiff_id.prodMk (hv k)) y))
  have g8L (k : ℕ) : Injective (ψ k) := by
    intro x y hxy
    have heq := (G.zgl L (B.subsequence (k + k₀)))
      (hmem k x) (hmem k y) hxy
    exact congrArg Prod.fst (e.injective heq)
  have hψi (k : ℕ) (y : N) : Injective (mfderiv (𝓡 2) (𝓡 3) (ψ k) y) := by
    let E := G.bwy L (B.subsequence (k + k₀))
    let j : N → N × ℝ := fun z => (z, v k z)
    have hj : Qm (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ j := contMDiff_id.prodMk (hv k)
    have hE := (G.zgm L
      (B.subsequence (k + k₀))) ⟨e (y, v k y), hmem k y⟩
    have hE' : MDifferentiableAt (𝓡 3) (𝓡 3) E (e (j y)) :=
      hE.contMDiffAt.mdifferentiableAt (by simp)
    have hej : MDifferentiableAt (𝓡 2) (𝓡 3) (e ∘ j) y :=
      (e.contMDiff.comp hj).mdifferentiable (by simp) y
    have hcomp := mfderiv_comp y hE' hej
    change mfderiv (𝓡 2) (𝓡 3) (ψ k) y = _ at hcomp
    rw [hcomp]
    have hcomp' := mfderiv_comp y (e.contMDiff.mdifferentiable (by simp) (j y))
      (hj.mdifferentiable (by simp) y)
    rw [hcomp']
    apply (hE.mfderivToContinuousLinearEquiv (by simp)).injective.comp
    apply (e.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
    have hjd := mfderiv_prodMk mdifferentiableAt_id ((hv k).mdifferentiable (by simp) y)
    simp only [id_eq] at hjd
    change Injective (mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun z => (z, v k z)) y)
    rw [hjd, mfderiv_id]
    intro a b hab
    exact congrArg Prod.fst hab
  let aa1 : ℕ → RiemannianMetric 2 N := fun k =>
    RiemannianMetric.Induced.aOU S.metric (ψ k) (hψ k) (hψi k)
  have hinner (k : ℕ) (y : N) (a b : Qg (𝓡 2) y) :
      (aa1 k).inner y a b = S.metric.inner (ψ k y)
        (mfderiv (𝓡 2) (𝓡 3) (ψ k) y a) (mfderiv (𝓡 2) (𝓡 3) (ψ k) y b) := rfl
  have cbM (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k in atTop,
      (∀ y, |v k y| ≤ δ) ∧ ∀ y (a : Qg (𝓡 2) y),
        |mvfderiv (𝓡 2) (v k) y a| ≤ δ * h.cV y a :=
    (tendsto_add_atTop_nat k₀).eventually (hu δ hδ)
  have aEL (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop,
      ∀ y (a : Qg (𝓡 2) y),
        |(aa1 k).inner y a a - (h.inner y a a + (mvfderiv (𝓡 2) (v k) y a) ^ 2)| ≤
          ε * (h.inner y a a + (mvfderiv (𝓡 2) (v k) y a) ^ 2) := by
    let K := e '' (univ ×ˢ Icc (-1 : ℝ) 1)
    have hK : Qk K := (isCompact_univ.prod isCompact_Icc).image e.continuous
    filter_upwards [(B.ahP.tendsto_atTop.comp (tendsto_add_atTop_nat k₀)).eventually
      (G.zgn L K hK hε)] with k hk
    intro y a
    let j : N → L.f9.carrier := fun z => e (z, v k z)
    have hj : Qm (𝓡 2) (𝓡 3) ∞ j := e.contMDiff.comp (contMDiff_id.prodMk (hv k))
    have hpoint : j y ∈ K := ⟨(y, v k y), ⟨mem_univ _,
      ⟨(bE0 k y).1.le, (bE0 k y).2.le⟩⟩, rfl⟩
    have hcomp := mfderiv_comp y
      (((G.gM0 L (B.subsequence (k + k₀))).contMDiffAt
        ((L.ae9 _).mem_nhds (hmem k y))).mdifferentiableAt (by simp))
      (hj.mdifferentiable (by simp) y)
    have hprod := h.zfZ (L.m4.metric 0) e ad7 (hv k) y a
    have hh := hk.2 (j y) hpoint (mfderiv (𝓡 2) (𝓡 3) j y a)
    rw [hinner]
    change mfderiv (𝓡 2) (𝓡 3) (ψ k) y = _ at hcomp
    rw [hcomp]
    change |S.metric.inner _ _ _ - _| ≤ _
    rw [← hprod]
    exact hh
  refine ⟨{
    offset := k₀
    height := v
    bYb := hv
    zgo := bE0
    qiN := d3h
    arY := hmem
    qiO := ?_
    j30 := hψ
    graph_injective := g8L
    mmP := hψi
    metric := aa1
    do4 := hinner
    zgp := cbM
    qig := h.zf1 aa1 v aEL
      (fun η hη => (cbM η hη).mono fun _ hk => hk.2)
  }⟩
  intro k y
  exact (G.zfk L (B.subsequence (k + k₀))
    (adX k).2.2.ne' (e (y, v k y))).mp (zgk k y)
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xtt
    (P : aBn.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {K aXv : ℝ} (hK : 0 < K) (cnI : 0 < aXv)
    (pointwise : ∀ theta : ℝ, theta < 1 → ∀ v ∈ Icc 0 theta,
      ∀ z : cZ,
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
    ∃ Q0 : ℝ, 0 < Q0 ∧ 128 ≤ Q0 ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ _prior : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ b ∈ abg O ∩ aOG p,
            F.parameters.delta b ≤ cutoff) →
        ∀ {base Q a : ℝ}, base ∈ Ico (wO p.i) O.H → Q0 ≤ Q →
          nO⁻¹ ^ 2 ≤ Q →
          apl F (abg O ∩ Iio base) nO →
        ∀ ha : a ∈ Ico (-1 : ℝ) 0, ∀ y : (F.slice base).carrier,
          (F.connection base).aF y = Q →
        ∀ E : rJ F (F.slice base) base Q (Icc a 0)
            ((F.metric base).ball y (aXv / Real.sqrt Q)),
          (∀ hs z, z ∈ (F.metric base).ball y (aXv / Real.sqrt Q) →
            HEq (E.forward 0 hs z) z) →
          (∀ s hs z, z ∈ (F.metric base).ball y (aXv / Real.sqrt Q) →
            (F.connection (base + s / Q)).aF (E.forward s hs z) ≤ K * Q) →
          let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
          let t := base + a / Q
          (∀ z ∈ (F.metric base).ball y (aXv / Real.sqrt Q),
            ∀ v : TangentSpace (𝓡 3) z,
            (F.metric t).inner (E.forward a bottom z)
                (mfderiv (𝓡 3) (𝓡 3) (E.forward a bottom) z v)
                (mfderiv (𝓡 3) (𝓡 3) (E.forward a bottom) z v) ≤
              2 * (F.metric base).inner z v v) →
          ∀ (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
          ∀ (i : Fin (F.event t hT).w6) (contact : (F.slice base).carrier),
            contact ∈ (F.metric base).ball y (aXv / Real.sqrt Q) →
            E.forward a bottom contact ∈ ((F.event t hT).caps i).carrier →
            ajR F base y F.parameters.epsilon F.parameters.C := by
  obtain ⟨azj, aIQ, aI8, a4a, exd, er0, b0t, radii⟩ :=
    xBA P S p hp hK cnI.le
  have hR : 0 < aI8 := by linarith [S.n5.s9.radius_pos]
  obtain ⟨Ac, exf, Qc, _hAc, _hRAc, exg, fXV, hQc, compact⟩ :=
    jT9 S p (by positivity : 0 < 2 * aI8)
      (pointwise azj (exd.trans er0))
  obtain ⟨A, cTo, iwI, hRA, _hA, cSW, _hetaIHalf, factory⟩ := radii Ac
  let eta := min cTo exf
  have jh : 0 < eta := lt_min cSW exg
  have auU : eta ≤ 1 / 1000 := (min_le_right _ _).trans fXV
  refine ⟨max 128 Qc, hQc.trans_le (le_max_right _ _), le_max_left _ _, ?_⟩
  intro nO aqL akr
  obtain ⟨cCh, dE1, iwJ, included⟩ :=
    factory eta jh (min_le_left _ _) nO aqL akr
  obtain ⟨dqn, cOy, _hdeltaCLast, transfer⟩ :=
    compact A iwI.le eta jh (min_le_right _ _) nO aqL akr
  refine ⟨min cCh dqn, lt_min dE1 cOy,
    (min_le_left _ _).trans iwJ, ?_⟩
  intro F O hH prior aGd ab5 next overlap base Q a hBase aAE
    aN1 auz ha y jg E agZ etI
  dsimp only
  intro d7 hT hn i contact kS hcap
  obtain ⟨hd, iwK, closed, initial, comparison, fnm, captured,
    _included, top⟩ := included F O hH prior aGd ab5
      (next.bwg (min_le_left _ _))
      (fun b hb => (overlap b hb).trans (min_le_left _ _)) hBase
      ((le_max_left _ _).trans aAE) auz ha y E agZ etI d7
      hT i contact kS hcap
  let t := base + a / Q
  let d := (base - t) / (F.parameters.h t) ^ 2
  have hQ : 0 < Q := E.iO
  have hy : y ∈ (F.metric base).ball y (aXv / Real.sqrt Q) := by
    change (F.metric base).edist y y < ENNReal.ofReal (aXv / Real.sqrt Q)
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr (div_pos cnI (Real.sqrt_pos.mpr hQ))
  have hzero : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have htop : d ∈ Icc 0 d := ⟨hd.le, le_rfl⟩
  obtain ⟨z, _hz, hzy, eU9⟩ := iwE
    hR hRA.le jh auU closed initial comparison hzero
      (fnm hzero) (captured y hy)
  have z5 : F.n5 = S.n5 := by
    rw [prior.alW, hp.ayk]
    exact S.brb
  have hzR : S.n5.metric.edist 0 z ≤ ENNReal.ofReal (2 * aI8) := by
    simpa only [z5] using eU9
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have lB : t + d / ((F.parameters.h t)⁻¹ ^ 2) = base := by
    rw [dTP]
    dsimp only [d]
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hh).ne']
    ring
  have hpoint : (⟨t + d / ((F.parameters.h t)⁻¹ ^ 2),
      closed.forward d htop (initial.chart z)⟩ : Σ s, (F.slice s).carrier) =
        ⟨base, y⟩ := by
    apply Sigma.ext lB
    rw [hzy]
    exact top htop y hy
  let cCt (w : Σ s, (F.slice s).carrier) : Prop :=
    w.1 ∈ Ico (wO p.i) O.H →
    Qc ≤ (F.connection w.1).aF w.2 →
    nO⁻¹ ^ 2 ≤ (F.connection w.1).aF w.2 →
    apl F (abg O ∩ Iio w.1) nO →
    (F.connection w.1).aF w.2 * (w.1 - t) ∈ Icc 0 1 →
    ajR F w.1 w.2 S.setup.epsilon S.setup.C
  have adh : cCt ⟨t + d / ((F.parameters.h t)⁻¹ ^ 2),
      closed.forward d htop (initial.chart z)⟩ :=
    transfer F O hH prior aGd ab5 (next.bwg (min_le_right _ _))
      (fun b hb => (overlap b hb).trans (min_le_right _ _)) t hT i (Icc 0 d)
      closed initial comparison hzero (fnm hzero) hh d htop
      ⟨hd.le, iwK.le⟩ (Subset.refl _) z hzR
  have eVa : cCt ⟨base, y⟩ := (congrArg cCt hpoint).mp adh
  have lY5 : Q * (base - t) = -a := by
    dsimp only [t]
    field_simp [hQ.ne']
    ring
  have eLP : Q * (base - t) ∈ Icc 0 1 := by
    rw [lY5]
    exact ⟨by linarith only [ha.2], by linarith only [ha.1]⟩
  have dUM : ajR F base y S.setup.epsilon S.setup.C := by
    apply eVa hBase
    · simpa only [jg] using (le_max_right 128 Qc).trans aAE
    · simpa only [jg] using aN1
    · exact auz
    · simpa only [jg] using eLP
  have oQ : F.parameters.epsilon = S.setup.epsilon := by rw [prior.aaX, hp.ayk]
  have hC : F.parameters.C = S.setup.C := by rw [prior.C_eq, hp.ayk]
  simpa only [oQ, hC] using dUM
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {g0 : k5}
  {K : agd} {I : aPV K g}
private theorem xDK (N : d9 g)
    {y z : M} (hz : z ∈ N.lK) :
    ENNReal.ofReal (N.scale / 2 * |(N.dD y).2|) ≤
      adk g (N.region (-N.epsilon⁻¹) 0 ∪ N.lK) y z := by
  apply le_sInf
  rintro L ⟨p, hp, hp0, hp1, hmem, rfl⟩
  have hzero : (N.dD z).2 = 0 := (M36.b2a N).mp hz |>.2
  have o7 : MapsTo p (Icc (0 : ℝ) 1) N.carrier := by
    intro t ht
    exact ((M36.gGW N).mp (hmem (mem_image_of_mem p ht))).1
  have ju := N.wTW zero_le_one hp o7
  rw [hp0, hp1, hzero, zero_sub, abs_neg] at ju
  have hcancel : ENNReal.ofReal (N.scale / 2) * ENNReal.ofReal (2 / N.scale) = 1 := by
    rw [← ENNReal.ofReal_mul (div_nonneg N.iO.le (by norm_num))]
    have h : N.scale / 2 * (2 / N.scale) = 1 := by field_simp [N.iO.ne']
    rw [h, ENNReal.ofReal_one]
  calc
    _ = ENNReal.ofReal (N.scale / 2) * ENNReal.ofReal |(N.dD y).2| :=
      ENNReal.ofReal_mul (div_nonneg N.iO.le (by norm_num))
    _ ≤ ENNReal.ofReal (N.scale / 2) *
        (ENNReal.ofReal (2 / N.scale) * g.pathELength p 0 1) :=
      mul_le_mul_right ju _
    _ = g.pathELength p 0 1 := by rw [← mul_assoc, hcancel, one_mul]
theorem xDL
    (R : aCQ g0 I) {y : M}
    (hy : y ∈ I.b9.region (-I.b9.epsilon⁻¹) 0)
    (p : ℝ → R.output.carrier)
    (hp : Qi 𝓘(ℝ, ℝ) (𝓡 3) 1 p (Icc (0 : ℝ) 1))
    (hp0 : p 0 = R.collapse y) (hp1 : p 1 = R.tip) :
    ENNReal.ofReal (I.b9.scale / 2 * |(I.b9.dD y).2|) ≤
      R.metric.pathELength p 0 1 := by
  let cap := R.at6 '' g0.metric.ball 0 (g0.s9.radius + 4)
  let V := I.b9.region (-I.b9.epsilon⁻¹) 0 ∪ I.b9.lK
  have hstart : p 0 ∈ (closure cap)ᶜ := by
    rw [hp0, R.dqp]
    exact mem_image_of_mem R.collapse hy
  have htip : R.tip ∈ cap := by
    refine ⟨0, ?_, R.ius⟩
    change g0.metric.edist 0 0 < ENNReal.ofReal (g0.s9.radius + 4)
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr (by linarith [g0.s9.radius_pos])
  have ax8 : p 1 ∉ (closure cap)ᶜ := by
    rw [hp1]
    exact not_not_intro (subset_closure htip)
  obtain ⟨t, ht, afW, aeP⟩ := hp.continuousOn.ir4
    zero_le_one isClosed_closure.isOpen_compl hstart ax8
  have agO : p t ∈ R.collapse '' I.b9.lK := by
    rw [R.bTK]
    exact frontier_closure_subset (frontier_compl (closure cap) ▸ afW)
  obtain ⟨z, hz, hzt⟩ := agO
  have hprefix : MapsTo p (Icc (0 : ℝ) t) (R.collapse '' V) := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hst | rfl
    · have hneg : p s ∈ R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 0 := by
        rw [← R.dqp]
        exact aeP s ⟨hs.1, hst⟩
      exact image_mono subset_union_left hneg
    · exact ⟨z, Or.inr hz, hzt⟩
  let clock : ℝ → ℝ := fun s => t * s
  let path := p ∘ clock
  have lB : ContDiff ℝ 1 clock := contDiff_const.mul contDiff_id
  have pKp : MapsTo clock (Icc (0 : ℝ) 1) (Icc 0 t) := by
    intro s hs
    exact ⟨mul_nonneg ht.1.le hs.1,
      (mul_le_mul_of_nonneg_left hs.2 ht.1.le).trans_eq (mul_one t)⟩
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2
  have abf : Qi 𝓘(ℝ, ℝ) (𝓡 3) 1 path (Icc 0 1) :=
    (hp.mono hsub).comp lB.contMDiff.contMDiffOn pKp
  have fF5 : path 0 = R.collapse y := by
    simpa only [path, Function.comp_apply, clock, mul_zero] using hp0
  have lZs : path 1 = R.collapse z := by
    simpa only [path, Function.comp_apply, clock, mul_one] using hzt.symm
  have hmon : MonotoneOn clock (Icc (0 : ℝ) 1) := by
    intro s _ r _ hsr
    exact mul_le_mul_of_nonneg_left hsr ht.1.le
  have hd : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 3) p (Icc (clock 0) (clock 1)) := by
    simpa only [clock, mul_zero, mul_one] using
      (hp.mono hsub).mdifferentiableOn one_ne_zero
  have uj : R.metric.pathELength path 0 1 = R.metric.pathELength p 0 t := by
    let : Bundle.RiemannianBundle (Qg (𝓡 3) : R.output.carrier → Type _) :=
      ⟨R.metric.toRiemannianMetric⟩
    have h := Manifold.pathELength_comp_of_monotoneOn (I := 𝓡 3) (M := R.output.carrier) zero_le_one
      hmon (lB.differentiable one_ne_zero).differentiableOn hd
    convert! h using 1
    simp only [clock, mul_zero, mul_one]
    rfl
  have hint : adk R.metric (R.collapse '' V) (R.collapse y) (R.collapse z) ≤
      R.metric.pathELength path 0 1 := by
    apply sInf_le
    exact ⟨path, abf, fF5, lZs,
      image_subset_iff.mpr (fun s hs => hprefix (pKp hs)), rfl⟩
  rw [R.pBn y (Or.inl hy) z (Or.inr hz)] at hint
  exact (xDK I.b9 hz).trans
    (hint.trans (uj.le.trans (M36.dpO R.metric p le_rfl ht.2)))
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
theorem xFy
    {x : cZ} (hx : x ∈ N.patch.carrier)
    (ju : |(N.patch.inverse x).2| ≤ 1) :
    g0.metric.ball x ((20 / 29 : ℝ) * (gamma⁻¹ - 2)) ⊆ N.patch.carrier := by
  have hL : (1200 : ℝ) ≤ gamma⁻¹ := by
    have h := inv_anti₀ N.epsilon_pos cQ
    norm_num at h
    exact h
  let r := (20 / 29 : ℝ) * (gamma⁻¹ - 2)
  have hr : 0 < r := by dsimp only [r]; linarith
  let a := gamma⁻¹ - 1
  have ha : a < gamma⁻¹ := by dsimp only [a]; linarith
  let U := N.patch.coordinate '' (univ ×ˢ Ioo (-a) a)
  let K := N.patch.coordinate '' (univ ×ˢ Icc (-a) a)
  have hU : IsOpen U := N.patch.gGE ha.le
  have hK : IsClosed K := (N.patch.lSv ha).isClosed
  have hUK : U ⊆ K := image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have w7 : closure U ⊆ K := closure_minimal hUK hK
  have hKC : K ⊆ N.patch.carrier := N.patch.fWq ha
  have hxU : x ∈ U := by
    refine ⟨N.patch.inverse x, ⟨mem_univ _, ?_⟩, N.patch.aZ2 hx⟩
    apply abs_lt.mp
    dsimp only [a]
    linarith only [ju, hL]
  intro y hy
  by_contra aoF
  have hyU : y ∉ U := fun h => aoF (hKC (hUK h))
  obtain ⟨p, hp0, hp1, hp, uj, _⟩ := g0.metric.cY5 x y hy
  obtain ⟨t, ht, afW, _, aeP⟩ := hp.continuousOn.fll
    zero_le_one hU (hp0.symm ▸ hxU) (hp1.symm ▸ hyU)
  have ebX : p t ∈ K := w7 (frontier_subset_closure afW)
  have lYJ : p t ∉ U := by
    simpa only [hU.interior_eq] using afW.2
  have bqV : |(N.patch.inverse (p t)).2| = a :=
    N.patch.lSw ha ebX lYJ
  have hprefix : MapsTo p (Icc 0 t) N.patch.carrier :=
    fun s hs => hKC (w7 (aeP hs))
  let clock : ℝ → ℝ := fun s => t * s
  let path := p ∘ clock
  have lB : ContDiff ℝ 1 clock := contDiff_const.mul contDiff_id
  have cuX : MapsTo clock (Icc (0 : ℝ) 1) (Icc 0 t) := by
    intro s hs
    exact ⟨mul_nonneg ht.1.le hs.1,
      (mul_le_mul_of_nonneg_left hs.2 ht.1.le).trans_eq (mul_one t)⟩
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2
  have abf : Qi 𝓘(ℝ, ℝ) (𝓡 3) 1 path (Icc 0 1) :=
    (hp.mono hsub).comp lB.contMDiff.contMDiffOn cuX
  have himage : MapsTo path (Icc (0 : ℝ) 1) N.patch.carrier :=
    fun s hs => hprefix (cuX hs)
  have hmon : MonotoneOn clock (Icc (0 : ℝ) 1) := by
    intro r _ s _ hrs
    exact mul_le_mul_of_nonneg_left hrs ht.1.le
  have hd : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 3) p (Icc (clock 0) (clock 1)) := by
    simpa only [clock, mul_zero, mul_one] using
      (hp.mono hsub).mdifferentiableOn one_ne_zero
  have u7 : g0.metric.pathELength path 0 1 = g0.metric.pathELength p 0 t := by
    let : Bundle.RiemannianBundle (Qg (𝓡 3) : cZ → Type _) :=
      ⟨g0.metric.toRiemannianMetric⟩
    have h := Manifold.pathELength_comp_of_monotoneOn (I := 𝓡 3) (M := cZ) zero_le_one
      hmon (lB.differentiable one_ne_zero).differentiableOn hd
    convert! h using 1
    simp only [clock, mul_zero, mul_one]
    rfl
  have ebY : g0.metric.pathELength path 0 1 ≤ g0.metric.pathELength p 0 1 :=
    u7.le.trans (M36.dpO _ _ le_rfl ht.2)
  have mJ := xBS
    N cQ hdisjoint tO path abf himage
  have fF5 : path 0 = x := by
    simpa only [path, Function.comp_apply, clock, mul_zero] using hp0
  have lZs : path 1 = p t := by simp only [path, Function.comp_apply, clock, mul_one]
  rw [fF5, lZs, edist_dist, Real.dist_eq] at mJ
  have adp : |(N.patch.inverse (p t)).2| ≤
      |(N.patch.inverse x).2 - (N.patch.inverse (p t)).2| + |(N.patch.inverse x).2| := by
    calc
      _ = |((N.patch.inverse (p t)).2 - (N.patch.inverse x).2) +
          (N.patch.inverse x).2| := by congr 1; ring
      _ ≤ |(N.patch.inverse (p t)).2 - (N.patch.inverse x).2| +
          |(N.patch.inverse x).2| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm (N.patch.inverse (p t)).2 (N.patch.inverse x).2]
  have bWB : gamma⁻¹ - 2 ≤
      |(N.patch.inverse x).2 - (N.patch.inverse (p t)).2| := by
    rw [bqV] at adp
    dsimp only [a] at adp
    linarith only [adp, ju]
  have hstrict : ENNReal.ofReal (29 / 20 : ℝ) * g0.metric.pathELength path 0 1 <
      ENNReal.ofReal |(N.patch.inverse x).2 - (N.patch.inverse (p t)).2| := by
    calc
      _ ≤ ENNReal.ofReal (29 / 20 : ℝ) * g0.metric.pathELength p 0 1 :=
        mul_le_mul_right ebY _
      _ < ENNReal.ofReal (29 / 20 : ℝ) * ENNReal.ofReal r :=
        ENNReal.mul_lt_mul_right (by norm_num) ENNReal.ofReal_ne_top uj
      _ = ENNReal.ofReal (gamma⁻¹ - 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 29 / 20)]
        congr 1
        dsimp only [r]
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal bWB
  exact not_lt_of_ge mJ hstrict
theorem pI8
    {x : cZ} (hx : x ∈ N.patch.carrier)
    (ju : |(N.patch.inverse x).2| ≤ 1) :
    ENNReal.ofReal (g0.s9.radius + 4 + (20 / 29 : ℝ) * (gamma⁻¹ - 2)) ≤
      g0.metric.edist 0 x := by
  have hL : (1200 : ℝ) ≤ gamma⁻¹ := by
    have h := inv_anti₀ N.epsilon_pos cQ
    norm_num at h
    exact h
  exact xFz g0.metric
    (by linarith : 0 < (20 / 29 : ℝ) * (gamma⁻¹ - 2))
    (by linarith [g0.s9.radius_pos] : 0 < g0.s9.radius + 4)
    (xFy N cQ hdisjoint tO hx ju) hdisjoint
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
  [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
def a0Y (initial : asT F t hT i A) :
    cZ → (F.event t hT).terminal.carrier :=
  fun x => (F.event t hT).aaA.map
    ((F.event t hT).abT.inverse (initial.chart x))
theorem lYa
    (initial : asT F t hT i A) {U : Set cZ}
    (hsource : U ⊆ F.n5.metric.ball 0 A)
    (kO : ∀ x ∈ U, initial.chart x ∉ ((F.event t hT).caps i).carrier) :
    Qi (𝓡 3) (𝓡 3) ∞ (a0Y initial) U ∧
      InjOn (a0Y initial) U ∧
      MapsTo (a0Y initial) U
        (((F.event t hT).vP i).b9.region
          (-((F.event t hT).vP i).b9.epsilon⁻¹) 0) := by
  let E := F.event t hT
  let p := E.abT.inverse ∘ initial.chart
  have hret (x : cZ) (hx : x ∈ U) :=
    eU7 hT i initial (hsource hx) (kO x hx)
  have hp : Qi (𝓡 3) (𝓡 3) ∞ p U :=
    E.abT.yF.comp (initial.a4n.mono hsource)
      (fun x hx => show initial.chart x ∈ E.at5 from
        interior_subset (hret x hx).1)
  have hreg (x : cZ) (hx : x ∈ U) : p x ∈ E.aBF :=
    E.bjp (interior_subset (hret x hx).2.1)
  have hf : Qi (𝓡 3) (𝓡 3) ∞ (a0Y initial) U :=
    E.aaA.agA.comp hp (fun x hx => hreg x hx)
  refine ⟨hf, ?_, fun x hx => (hret x hx).2.2⟩
  intro x hx y hy hxy
  have bHP : p x = p y := by
    calc
      p x = E.aaA.inverse (E.aaA.map (p x)) :=
        (E.aaA.tA (hreg x hx)).symm
      _ = E.aaA.inverse (E.aaA.map (p y)) :=
        congrArg E.aaA.inverse hxy
      _ = p y := E.aaA.tA (hreg y hy)
  have lC := congrArg E.abT.map bHP
  change E.abT.map (E.abT.inverse (initial.chart x)) =
    E.abT.map (E.abT.inverse (initial.chart y)) at lC
  rw [E.abT.z7 (interior_subset (hret x hx).1),
    E.abT.z7 (interior_subset (hret y hy).1)] at lC
  have hinv := congrArg initial.inverse lC
  rwa [initial.tA (hsource hx), initial.tA (hsource hy)] at hinv
theorem xyn
    (initial : asT F t hT i A) {U : Set cZ}
    (hU : IsOpen U) (hsource : U ⊆ F.n5.metric.ball 0 A)
    (kO : ∀ x ∈ U, initial.chart x ∉ ((F.event t hT).caps i).carrier)
    {x : cZ} (hx : x ∈ U) (v w : Qg (𝓡 3) x) :
    (F.event t hT).ani.inner (a0Y initial x)
      (mfderiv (𝓡 3) (𝓡 3) (a0Y initial) x v)
      (mfderiv (𝓡 3) (𝓡 3) (a0Y initial) x w) =
      (F.metric t).inner (initial.chart x)
        (mfderiv (𝓡 3) (𝓡 3) initial.chart x v)
        (mfderiv (𝓡 3) (𝓡 3) initial.chart x w) := by
  let E := F.event t hT
  let p := E.abT.inverse ∘ initial.chart
  have hret (y : cZ) (hy : y ∈ U) :=
    eU7 hT i initial (hsource hy) (kO y hy)
  have hp : Qi (𝓡 3) (𝓡 3) ∞ p U :=
    E.abT.yF.comp (initial.a4n.mono hsource)
      (fun y hy => show initial.chart y ∈ E.at5 from
        interior_subset (hret y hy).1)
  have hpx : p x ∈ interior E.acu := (hret x hx).2.1
  have hreg : p x ∈ E.aBF := E.bjp (interior_subset hpx)
  have pK3 := ((hp x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have xFP := ((E.abT.agA.mono interior_subset _ hpx).contMDiffAt
    (isOpen_interior.mem_nhds hpx)).mdifferentiableAt (by simp)
  have xFQ := ((E.aaA.agA _ hreg).contMDiffAt
    (E.aBF_open.mem_nhds hreg)).mdifferentiableAt (by simp)
  have heq : E.abT.map ∘ p =ᶠ[𝓝 x] initial.chart := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact E.abT.z7 (interior_subset (hret y hy).1)
  have hdR : mfderiv (𝓡 3) (𝓡 3) initial.chart x =
      (mfderiv (𝓡 3) (𝓡 3) E.abT.map (p x)).comp
        (mfderiv (𝓡 3) (𝓡 3) p x) :=
    heq.mfderiv_eq.symm.trans (mfderiv_comp x xFP pK3)
  have hdF : mfderiv (𝓡 3) (𝓡 3) (a0Y initial) x =
      (mfderiv (𝓡 3) (𝓡 3) E.aaA.map (p x)).comp
        (mfderiv (𝓡 3) (𝓡 3) p x) := mfderiv_comp x xFQ pK3
  have d7 := E.bTJ (p x) (interior_subset hpx)
    (mfderiv (𝓡 3) (𝓡 3) p x v) (mfderiv (𝓡 3) (𝓡 3) p x w)
  have hpoint : E.abT.map (p x) = initial.chart x := heq.self_of_nhds
  rw [hpoint] at d7
  rw [hdF, hdR]
  exact d7.symm
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xCA
    (P : aBn.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    {m M R : ℝ} (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) :
    ∃ zeta K Q0 : ℝ, 0 < zeta ∧ zeta ≤ 1 / 8 ∧ 0 < K ∧ 0 < Q0 ∧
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
      ∀ (T : ℝ) (hT : T ∈ F.lG), ∀ [Nonempty (F.slice T).carrier],
      ∀ (i : Fin (F.event T hT).w6) (old : bPS F T hT i),
        Q * (base - T) ∈ Icc (0 : ℝ) 1 →
        m ≤ Q / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) →
        Q / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) ≤ M →
      let N := ((F.event T hT).vP i).b9
      let q := N.scale⁻¹ ^ 2
      ∃ (left : ℝ), left ≤ -1 - 4 * zeta ∧
      ∃ (U : TopologicalSpace.Opens (F.event T hT).terminal.carrier),
        (U : Set (F.event T hT).terminal.carrier) = N.region (-(R + 1)) (R + 1) ∧
        (U : Set (F.event T hT).terminal.carrier).Nonempty ∧
      ∃ D : rJ F (F.event T hT).terminal T q (Icc left (-1 / 2)) U,
        (∀ s (hs : s ∈ Icc left (-1 / 2)) (hs' : s ∈ Ioo (-1 : ℝ) 0),
          ∀ x ∈ U, D.forward s hs x = old.cylinder.forward s hs' x) ∧
        (∀ s (hs : s ∈ Icc left (-1 / 2)), s ∈ Icc (-1 - 4 * zeta) (-1 + zeta) →
          ∀ x ∈ U, (F.connection (T + s / q)).iQ
            (D.forward s hs x) ≤ K * q) := by
  obtain ⟨L, d, Q0, _hL, _hmL, hd, _hdm, _hdOne, hQ0, search⟩ :=
    xCB P S B p hp hm hM
      (show 0 < R + 1 by linarith only [hR]) (show (0 : ℝ) < 1 by norm_num)
  let zeta := min (1 / 8) (d / (16 * M))
  let K := (13 * max (4 * L) 1) * M
  have axi : 0 < zeta := lt_min (by norm_num) (div_pos hd (by positivity))
  have dE7 : zeta ≤ 1 / 8 := min_le_left _ _
  have pJ5 : zeta * (16 * M) ≤ d :=
    (le_div_iff₀ (by positivity : 0 < 16 * M)).mp (min_le_right _ _)
  have hK : 0 < K := mul_pos (by positivity) hM
  refine ⟨zeta, K, Q0, axi, dE7, hK, hQ0, ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, hlast, ecA⟩ := search nO aqL akr
  refine ⟨cutoff, aix, hlast, ?_⟩
  intro F O hH prior aGd aLl next overlap base Q hBase aAE aCi
    auz T hT hn i old aoM hmH hHM
  let N := ((F.event T hT).vP i).b9
  let q := N.scale⁻¹ ^ 2
  let H := Q / q
  let lZc := -1 + d / (4 * H)
  let c := H * (lZc + 1 / 2)
  let shift := -(Q * (base - T)) - H / 2
  let origin := base + shift / Q
  let phi := fun s : ℝ => -1 / 2 + s / H
  let U : TopologicalSpace.Opens (F.event T hT).terminal.carrier :=
    ⟨N.region (-(R + 1)) (R + 1), N.cuS _ _⟩
  have hq : 0 < q := sq_pos_of_pos (inv_pos.mpr N.iO)
  have a8C : 0 < H := hm.trans_le hmH
  have hQ : 0 < Q := (mul_pos hm hq).trans_le ((le_div_iff₀ hq).mp hmH)
  have hne : (U : Set (F.event T hT).terminal.carrier).Nonempty := by
    have hcN : N.center ∈ N.carrier := N.abQ N.aay
    have hc0 : (N.dD N.center).2 = 0 :=
      (N.ewd hcN).mp N.aay
    refine ⟨N.center, hcN, ?_⟩
    rw [hc0]
    constructor <;> linarith only [hR]
  obtain ⟨hc, b, hb, E, z8, aMu, hbounds, atN⟩ :=
    ecA F O hH prior aGd aLl next overlap hBase aAE aCi
      auz T hT i old aoM hmH hHM
  have hb0 : b ≤ 0 := hb.2.trans hc.le
  have lB (s : ℝ) : origin + s / Q = T + (-1 / 2 + s / (Q / q)) / q := by
    dsimp only [origin, shift, H]
    field_simp [hQ.ne', hq.ne']
    ring
  have yP (x : (F.event T hT).terminal.carrier) (_hx : x ∈ U) :
      (⟨origin + 0 / Q, E.forward 0 ⟨hb0, le_rfl⟩ x⟩ : Σ t, (F.slice t).carrier) =
        ⟨T + (-1 / 2) / q, old.cylinder.forward (-1 / 2) (by norm_num) x⟩ := by
    have h := aMu 0 ⟨hc.le, le_rfl⟩ ⟨hb0, le_rfl⟩
      (by dsimp only; norm_num)
    have hp := congrArg
      (fun p : (t : ℝ) × ((F.event T hT).terminal.carrier → (F.slice t).carrier) =>
        (⟨p.1, p.2 x⟩ : Σ t, (F.slice t).carrier)) h
    have aW0 : phi 0 ∈ Ioo (-1 : ℝ) 0 := by
      dsimp only [phi]
      norm_num
    have heval := congrArg
      (fun z : Ioo (-1 : ℝ) 0 =>
        (⟨T + z.val / q, old.cylinder.forward z.val z.property x⟩ :
          Σ t, (F.slice t).carrier))
      (show (⟨phi 0, aW0⟩ : Ioo (-1 : ℝ) 0) = ⟨-1 / 2, by norm_num⟩ by
        apply Subtype.ext
        simp only [phi, zero_div, add_zero])
    exact (show (⟨origin + 0 / Q, E.forward 0 ⟨hb0, le_rfl⟩ x⟩ :
        Σ t, (F.slice t).carrier) = ⟨T + phi 0 / q,
          old.cylinder.forward (phi 0) aW0 x⟩ from hp).trans heval
  obtain ⟨hmem, D, yA, hagree⟩ := xAK E old.cylinder hb0
    (fun _ hx => hx.1) lB yP
  let left := -1 / 2 + b / H
  have hleft : left ≤ -1 - 4 * zeta := by
    have apU : 4 * zeta ≤ 3 * d / (4 * M) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * M)).mpr
      nlinarith only [pJ5, hd.le]
    exact atN.le.trans (by linarith only [apU])
  refine ⟨left, hleft, U, rfl, hne, D, hagree, ?_⟩
  intro s hs abC x hx
  let psi := fun v : ℝ => H * (v + 1 / 2)
  have xCC : b ≤ psi s := (hmem hs).1
  have xCE : zeta ≤ d / (4 * H) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * H)).mpr
    have hmul := mul_le_mul_of_nonneg_left hHM axi.le
    nlinarith only [hmul, pJ5, mul_nonneg axi.le hM.le]
  have xCF : s ≤ lZc := by
    dsimp only [lZc]
    linarith only [abC.2, xCE]
  have xCG : psi s ≤ c :=
    mul_le_mul_of_nonneg_left (add_le_add xCF le_rfl) a8C.le
  have aq1 := hbounds (psi s) ⟨xCC, xCG⟩ x hx
  have hnorm := congrArg
    (fun p : Σ t, (F.slice t).carrier => (F.connection p.1).iQ p.2)
    (yA s hs x)
  change (F.connection (T + s / q)).iQ (D.forward s hs x) =
    (F.connection (origin + psi s / Q)).iQ
      (E.forward (psi s) (hmem hs) x) at hnorm
  rw [hnorm]
  apply (le_abs_self _).trans (aq1.2.1.trans ?_)
  have b1n : Q ≤ M * q := (div_le_iff₀ hq).mp hHM
  calc
    (13 * max (4 * L) 1) * Q ≤ (13 * max (4 * L) 1) * (M * q) :=
      mul_le_mul_of_nonneg_left b1n (by positivity)
    _ = K * q := by dsimp only [K]; ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xy0
    {F : kW.{u}} {T : ℝ} (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
    (old : bPS F T hT i)
    (U : Set (F.event T hT).terminal.carrier) (hU : IsOpen U)
    (abH : U ⊆ ((F.event T hT).vP i).b9.region
      (-((F.event T hT).vP i).b9.epsilon⁻¹) 0) :
    ∃ E : rJ F (F.event T hT).terminal T
        (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) (Ioc (-1 : ℝ) 0) U,
      (∀ s (hs : s ∈ Ioo (-1 : ℝ) 0) (hs' : s ∈ Ioc (-1 : ℝ) 0) x,
        E.forward s hs' x = old.cylinder.forward s hs x) ∧
      ∀ hs x, HEq (E.forward 0 hs x)
        ((F.event T hT).abT.map ((F.event T hT).aaA.inverse x)) := by
  classical
  let event := F.event T hT
  let q := (event.vP i).b9.scale⁻¹ ^ 2
  let e := old.cylinder.restrict Subset.rfl ordConnected_Ioo
    (fun x hx => (abH hx).1)
  let top := (rH.dTQ event.aaA).symm.trans
    (rH.dTQ event.abT)
  have htop (x : event.terminal.carrier) (hx : x ∈ U) : x ∈ top.source := by
    change x ∈ interior (univ : Set event.terminal.carrier) ∧
      event.aaA.inverse x ∈ interior event.acu
    exact ⟨by simp, iwi hT i (abH hx)⟩
  have xy1 (x : event.terminal.carrier) (hx : x ∈ U) :
      top x ∈ interior event.at5 :=
    (rH.dTQ event.abT).map_source
      (iwi hT i (abH hx))
  let iwj (t : ℝ) (ht : T = t) :
      Qo (𝓡 3) (𝓡 3) event.terminal.carrier (F.slice t).carrier ∞ :=
    Eq.ndrec (motive := fun r => Qo (𝓡 3) (𝓡 3)
      event.terminal.carrier (F.slice r).carrier ∞) top ht
  have xy2 (t : ℝ) (ht : T = t) : (iwj t ht).source = top.source := by
    cases ht
    rfl
  have xy3 (t : ℝ) (ht : T = t) (x : event.terminal.carrier) :
      HEq (iwj t ht x) (top x) := by
    cases ht
    rfl
  have xy4 (t : ℝ) (ht : T = t) (hS : t ∈ F.lG)
      [Nonempty (F.slice t).carrier] (x : event.terminal.carrier) (hx : x ∈ U) :
      iwj t ht x ∈ interior (F.event t hS).at5 := by
    cases ht
    exact xy1 x hx
  let chart (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) :
      Qo (𝓡 3) (𝓡 3) event.terminal.carrier
        (F.slice (T + s / q)).carrier ∞ :=
    if hs0 : s = 0 then
      iwj (T + s / q) (by rw [hs0, zero_div, add_zero])
    else rH.aWD e hU s ⟨hs.1, lt_of_le_of_ne hs.2 hs0⟩
  have hsource (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) : U ⊆ (chart s hs).source := by
    by_cases hs0 : s = 0
    · subst s
      dsimp only [chart]
      rw [dif_pos rfl, xy2]
      exact htop
    · dsimp only [chart]
      rw [dif_neg hs0]
      exact Subset.refl U
  have hold (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) (hs0 : s < 0)
      (x : event.terminal.carrier) : chart s hs x = old.cylinder.forward s ⟨hs.1, hs0⟩ x := by
    dsimp only [chart]
    rw [dif_neg hs0.ne]
    rfl
  have lB : StrictMono (fun s : ℝ => T + s / q) := by
    intro s t hst
    simpa only [add_comm] using
      add_lt_add_left ((div_lt_div_iff_of_pos_right old.cylinder.iO).mpr hst) T
  have hpre (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0)
      (ht : T + s / q ∈ Ico event.kQ T) (x : event.terminal.carrier) (hx : x ∈ U) :
      (event.abr ⟨T + s / q, ht⟩).symm (old.cylinder.forward s hs x) =
        event.aaA.inverse x := by
    rw [old.gEc s hs ht x (abH hx).1]
    exact (event.abr _).symm_apply_apply _
  have xy5 (t0 : ℝ) (ht0 : T = t0) (hS : t0 ∈ F.lG)
      [Nonempty (F.slice t0).carrier] (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0)
      (ht : T + s / q ∈ Ico (F.event t0 hS).kQ t0)
      (x : event.terminal.carrier) (hx : x ∈ U) :
      ((F.event t0 hS).abr ⟨T + s / q, ht⟩).symm
        (old.cylinder.forward s hs x) ∈ interior (F.event t0 hS).acu := by
    cases ht0
    rw [hpre s hs ht x hx]
    exact iwi hT i (abH hx)
  have xy6 (t0 : ℝ) (ht0 : T = t0) (hS : t0 ∈ F.lG)
      [Nonempty (F.slice t0).carrier] (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0)
      (ht : T + s / q ∈ Ico (F.event t0 hS).kQ t0)
      (x : event.terminal.carrier) (hx : x ∈ U) :
      (F.event t0 hS).abT.map
        (((F.event t0 hS).abr ⟨T + s / q, ht⟩).symm
          (old.cylinder.forward s hs x)) = iwj t0 ht0 x := by
    cases ht0
    rw [hpre s hs ht x hx]
    rfl
  let E : rJ F event.terminal T q (Ioc (-1 : ℝ) 0) U := {
    iO := old.cylinder.iO
    aJd := ordConnected_Ioc
    afN := by
      rintro _ ⟨s, hs, rfl⟩
      rcases lt_or_eq_of_le hs.2 with hs0 | rfl
      · exact old.cylinder.afN (mem_image_of_mem _ ⟨hs.1, hs0⟩)
      · simpa only [zero_div, add_zero] using F.aiI hT
    forward := fun s hs => chart s hs
    inverse := fun s hs => (chart s hs).symm
    aa6 := fun s hs => (chart s hs).contMDiffOn.mono (hsource s hs)
    yF := by
      intro s hs
      apply (chart s hs).contMDiffOn_invFun.mono
      rintro _ ⟨x, hx, rfl⟩
      exact (chart s hs).map_source (hsource s hs hx)
    tA := fun s hs x hx => (chart s hs).left_inv (hsource s hs hx)
    z7 := by
      rintro s hs _ ⟨x, hx, rfl⟩
      exact (chart s hs).right_inv ((chart s hs).map_source (hsource s hs hx))
    aNd := by
      intro l r hlr hJ hfree s hs t ht hs' ht' x hx
      rcases lt_or_eq_of_le hs.2 with hs0 | rfl
      · rcases lt_or_eq_of_le ht.2 with ht0 | rfl
        · rw [hold s hs hs0 x, hold t ht ht0 x]
          exact old.cylinder.aNd l r hlr hJ hfree
            s ⟨hs.1, hs0⟩ t ⟨ht.1, ht0⟩ hs' ht' x (abH hx).1
        · have hS : T + 0 / q ∈ F.lG := by simpa only [zero_div, add_zero] using hT
          exact (Set.disjoint_left.mp hfree hS
            ⟨hs'.1.trans_lt (lB hs0), ht'.2⟩).elim
      · rcases lt_or_eq_of_le ht.2 with ht0 | rfl
        · have hS : T + 0 / q ∈ F.lG := by simpa only [zero_div, add_zero] using hT
          exact (Set.disjoint_left.mp hfree hS
            ⟨ht'.1.trans_lt (lB ht0), hs'.2⟩).elim
        · exact az4.iqj _ _ _
    bcA := by
      intro s hs hS _ aXo
      rintro _ ⟨x, hx, rfl⟩
      rcases lt_or_eq_of_le hs.2 with hs0 | rfl
      · rw [hold s hs hs0 x]
        obtain ⟨t, ht, hts⟩ := aXo
        exact old.cylinder.bcA s ⟨hs.1, hs0⟩ hS
          ⟨t, ⟨ht.1, hts.trans hs0⟩, hts⟩ (mem_image_of_mem _ (abH hx).1)
      · dsimp only [chart]
        rw [dif_pos rfl]
        exact xy4 _ _ hS x hx
    aVR := by
      intro s hs hS _ t ht ht' x hx
      have hts : t < s := lB.lt_iff_lt.mp ht'.2
      rcases lt_or_eq_of_le hs.2 with hs0 | rfl
      · rw [hold t ht (hts.trans hs0) x]
        exact old.cylinder.aVR s ⟨hs.1, hs0⟩ hS
          t ⟨ht.1, hts.trans hs0⟩ ht' x (abH hx).1
      · rw [hold t ht hts x]
        exact xy5 _ (by rw [zero_div, add_zero]) hS t ⟨ht.1, hts⟩ ht' x hx
    aY5 := by
      intro s hs hS _ t ht ht' x hx
      have hts : t < s := lB.lt_iff_lt.mp ht'.2
      rcases lt_or_eq_of_le hs.2 with hs0 | rfl
      · rw [hold t ht (hts.trans hs0) x, hold s hs hs0 x]
        exact old.cylinder.aY5 s ⟨hs.1, hs0⟩ hS
          t ⟨ht.1, hts.trans hs0⟩ ht' x (abH hx).1
      · rw [hold t ht hts x]
        dsimp only [chart]
        rw [dif_pos rfl]
        exact xy6 _ _ hS t ⟨ht.1, hts⟩ ht' x hx
  }
  refine ⟨E, fun s hs hs' x => hold s hs' hs.2 x, ?_⟩
  intro hs x
  change HEq (chart 0 hs x) (top x)
  dsimp only [chart]
  rw [dif_pos rfl]
  exact xy3 _ _ x
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xCN
    (P : aBn.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    {aXv : ℝ} (cnI : 0 < aXv)
    (pointwise : ∀ theta : ℝ, theta < 1 → ∀ v ∈ Icc 0 theta,
      ∀ z : cZ,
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
    ∃ Q0 tau : ℝ, 0 < Q0 ∧ 0 < tau ∧ tau ≤ 1 ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ _prior : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ b ∈ abg O ∩ aOG p,
            F.parameters.delta b ≤ cutoff) →
        ∀ (W : al9 F) (H : apc W)
          {base Q a : ℝ} (ht : base ∈ H.generalized.interval),
          base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
          apl F (abg O ∩ Iio base) nO →
        ∀ ha : a ∈ Ico (-tau) 0, ∀ x : (H.generalized.slice base).carrier,
          H.generalized.scalar ⟨base, x⟩ = Q →
        ∀ E : rJ F (F.slice base) base Q (Icc a 0)
            ((F.metric base).ball (H.history.forward base ht x) (aXv / Real.sqrt Q)),
          (∀ hs y,
            y ∈ (F.metric base).ball (H.history.forward base ht x) (aXv / Real.sqrt Q) →
              HEq (E.forward 0 hs y) y) →
          let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
          let t := base + a / Q
          ∀ (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
          ∀ (i : Fin (F.event t hT).w6) (contact : (F.slice base).carrier),
            contact ∈ (F.metric base).ball (H.history.forward base ht x) (aXv / Real.sqrt Q) →
            E.forward a bottom contact ∈ ((F.event t hT).caps i).carrier →
            ajR F base (H.history.forward base ht x)
              F.parameters.epsilon F.parameters.C := by
  obtain ⟨pJ8, tau, azj, aIQ, aI8, xCO, kB, cnl,
    a4a, exd, er0, b0t, radii⟩ :=
    xCP P S B p hp cnI.le
  have hR : 0 < aI8 := by linarith [S.n5.s9.radius_pos]
  obtain ⟨Ac, exf, Qc, _hAc, _hRAc, exg, fXV, hQc, compact⟩ :=
    jT9 S p (by positivity : 0 < 2 * aI8)
      (pointwise azj (exd.trans er0))
  obtain ⟨A, cTo, iwI, hRA, _hA, cSW, _hetaIHalf, factory⟩ := radii Ac
  let eta := min cTo exf
  have jh : 0 < eta := lt_min cSW exg
  have auU : eta ≤ 1 / 1000 := (min_le_right _ _).trans fXV
  refine ⟨max pJ8 Qc, tau, xCO.trans_le (le_max_left _ _),
    kB, cnl, ?_⟩
  intro nO aqL akr
  obtain ⟨cCh, dE1, iwJ, included⟩ :=
    factory eta jh (min_le_left _ _) nO aqL akr
  obtain ⟨dqn, cOy, _hdeltaCLast, transfer⟩ :=
    compact A iwI.le eta jh (min_le_right _ _) nO aqL akr
  refine ⟨min cCh dqn, lt_min dE1 cOy,
    (min_le_left _ _).trans iwJ, ?_⟩
  intro F O hH prior aGd ab5 next overlap W H base Q a ht hBase aAE
    aN1 auz ha x jg E agZ
  dsimp only
  intro hT hn i contact kS hcap
  obtain ⟨hd, iwK, closed, initial, comparison, fnm, captured,
    _included, top⟩ := included F O hH prior aGd ab5
      (next.bwg (min_le_left _ _))
      (fun b hb => (overlap b hb).trans (min_le_left _ _)) W H ht hBase
      ((le_max_left _ _).trans aAE) aN1 auz ha x jg E agZ
      hT i contact kS hcap
  let t := base + a / Q
  let d := (base - t) / (F.parameters.h t) ^ 2
  let y := H.history.forward base ht x
  have hQ : 0 < Q := E.iO
  have hy : y ∈ (F.metric base).ball y (aXv / Real.sqrt Q) := by
    change (F.metric base).edist y y < ENNReal.ofReal (aXv / Real.sqrt Q)
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr (div_pos cnI (Real.sqrt_pos.mpr hQ))
  have hzero : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have htop : d ∈ Icc 0 d := ⟨hd.le, le_rfl⟩
  obtain ⟨z, _hz, hzy, eU9⟩ := iwE
    hR hRA.le jh auU closed initial comparison hzero
      (fnm hzero) (captured y hy)
  have z5 : F.n5 = S.n5 := by
    rw [prior.alW, hp.ayk]
    exact S.brb
  have hzR : S.n5.metric.edist 0 z ≤ ENNReal.ofReal (2 * aI8) := by
    simpa only [z5] using eU9
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have lB : t + d / ((F.parameters.h t)⁻¹ ^ 2) = base := by
    rw [dTP]
    dsimp only [d]
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hh).ne']
    ring
  have hpoint : (⟨t + d / ((F.parameters.h t)⁻¹ ^ 2),
      closed.forward d htop (initial.chart z)⟩ : Σ s, (F.slice s).carrier) =
        ⟨base, y⟩ := by
    apply Sigma.ext lB
    rw [hzy]
    exact top htop y hy
  let cCt (w : Σ s, (F.slice s).carrier) : Prop :=
    w.1 ∈ Ico (wO p.i) O.H →
    Qc ≤ (F.connection w.1).aF w.2 →
    nO⁻¹ ^ 2 ≤ (F.connection w.1).aF w.2 →
    apl F (abg O ∩ Iio w.1) nO →
    (F.connection w.1).aF w.2 * (w.1 - t) ∈ Icc 0 1 →
    ajR F w.1 w.2 S.setup.epsilon S.setup.C
  have adh : cCt ⟨t + d / ((F.parameters.h t)⁻¹ ^ 2),
      closed.forward d htop (initial.chart z)⟩ :=
    transfer F O hH prior aGd ab5 (next.bwg (min_le_right _ _))
      (fun b hb => (overlap b hb).trans (min_le_right _ _)) t hT i (Icc 0 d)
      closed initial comparison hzero (fnm hzero) hh d htop
      ⟨hd.le, iwK.le⟩ (Subset.refl _) z hzR
  have eVa : cCt ⟨base, y⟩ := (congrArg cCt hpoint).mp adh
  have hscalar : (F.connection base).aF y = Q :=
    (H.aBH base ht x).trans jg
  have lY5 : Q * (base - t) = -a := by
    dsimp only [t]
    field_simp [hQ.ne']
    ring
  have eLP : Q * (base - t) ∈ Icc 0 1 := by
    rw [lY5]
    exact ⟨by linarith only [ha.2], by linarith only [ha.1, cnl]⟩
  have dUM : ajR F base y S.setup.epsilon S.setup.C := by
    apply eVa hBase
    · simpa only [hscalar] using (le_max_right pJ8 Qc).trans aAE
    · simpa only [hscalar] using aN1
    · exact auz
    · simpa only [hscalar] using eLP
  have oQ : F.parameters.epsilon = S.setup.epsilon := by rw [prior.aaX, hp.ayk]
  have hC : F.parameters.C = S.setup.C := by rw [prior.C_eq, hp.ayk]
  simpa only [oQ, hC] using dUM
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xA8
    (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    (pointwise : ∀ theta : ℝ, theta < 1 → ∀ v ∈ Icc 0 theta,
      ∀ z : cZ,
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
    ∃ Q0 : ℝ, 0 < Q0 ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ _prior : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ b ∈ abg O ∩ aOG p,
            F.parameters.delta b ≤ cutoff) →
        ∀ {base Q : ℝ}, base ∈ Ico (wO p.i) O.H →
          Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
          apl F (abg O ∩ Iio base) nO →
          ∀ x : (F.slice base).carrier, (F.connection base).aF x = Q →
          ∀ hT : base ∈ F.lG, ∀ [Nonempty (F.slice base).carrier],
          ∀ i : Fin (F.event base hT).w6,
            x ∈ ((F.event base hT).caps i).carrier →
            ajR F base x F.parameters.epsilon F.parameters.C := by
  let R : ℝ := S.n5.s9.radius + 6
  have hR : 0 < R := by
    dsimp only [R]
    linarith [S.n5.s9.radius_pos]
  obtain ⟨pJE, xA9, Q0, lYV, eqQ, lYW, auU, hQ0, compact⟩ :=
    jT9 S p (theta := 0) (R := 2 * R)
      (by positivity) (fun v hv z => pointwise 0 (by norm_num) v hv z)
  let eta := xA9
  obtain ⟨iwD, ecq, birth⟩ :=
    lYY S.n5 S.constants lYV lYW
  refine ⟨Q0, hQ0, ?_⟩
  intro nO aqL akr
  obtain ⟨xBa, xBb, xBc, transfer⟩ :=
    compact pJE le_rfl eta lYW le_rfl nO aqL akr
  let cutoff := min iwD xBa
  refine ⟨cutoff, lt_min ecq xBb,
    (min_le_right _ _).trans xBc, ?_⟩
  intro F O hH prior aGd ab5 next overlap base Q hBase aAE aN1 auz
    x hscalar hT hn i hcap
  have awR : F.n5 = S.n5 := by
    rw [prior.alW, hp.ayk]
    exact S.brb
  have aPY : F.aj5 = S.constants := prior.aZ0
  have hepsilon : F.parameters.epsilon = S.setup.epsilon := by
    rw [prior.aaX, hp.ayk]
  have hC : F.parameters.C = S.setup.C := by rw [prior.C_eq, hp.ayk]
  have oq : HEq (O.aUS prior.alW).anT
      S.apM.agW.flow := by
    apply (Proofs.wI.b2q O prior.alW).trans
    rw [hp.ayk]
    exact S.b6Y
  have xBd : 0 < base :=
    (show 0 < wO p.i by unfold wO; positivity).trans_le hBase.1
  have hdelta : F.parameters.delta base ≤ iwD :=
    (next.bcC base ⟨⟨xBd.le, hBase.2⟩, hBase.1⟩).trans (min_le_left _ _)
  have bMt : (O.aUS prior.alW).anT.base.lifetime = 1 := by
    have hpair : (⟨F.n5, (O.aUS prior.alW).anT⟩ :
        Σ g : k5, anL g) =
        ⟨S.n5, S.apM.agW.flow⟩ :=
      Sigma.ext awR oq
    exact (congrArg (fun p : Σ g : k5, anL g =>
      p.2.base.lifetime) hpair).trans S.apM.agW.aNY
  obtain ⟨e, initial, comparison, based⟩ :=
    birth F awR aPY (O.aUS prior.alW).anT
      bMt base hT hdelta i
  have hh : 0 < F.parameters.h base :=
    F.parameters.h_pos base (F.ao7 (F.aiI hT))
  have o9 := ((F.event base hT).caps i).bTI hcap
  have hrad : F.n5.s9.radius =
      S.n5.s9.radius :=
    congrArg (fun g : k5 => g.s9.radius) awR
  change (F.metric base).edist ((F.event base hT).caps i).tip x ≤
    ENNReal.ofReal (F.parameters.h base *
      (F.n5.s9.radius + 5)) at o9
  have lYZ : x ∈ (F.metric base).ball ((F.event base hT).caps i).tip
      (R * F.parameters.h base) := by
    change (F.metric base).edist ((F.event base hT).caps i).tip x <
      ENNReal.ofReal (R * F.parameters.h base)
    apply lt_of_le_of_lt o9
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hR hh)).mpr
    rw [hrad]
    dsimp only [R]
    nlinarith only [hh, S.n5.s9.radius_pos]
  have hzero : (0 : ℝ) ∈ Icc 0 0 := ⟨le_rfl, le_rfl⟩
  obtain ⟨z, hz, hzx, hzR⟩ := iwE hR
    (by linarith only [hR, eqQ]) lYW auU e initial comparison
      hzero (based _) lYZ
  have eU9 : S.n5.metric.edist 0 z ≤ ENNReal.ofReal (2 * R) := by
    simpa only [awR] using hzR
  have fnk : initial.chart z ∈
      (F.metric base).ball ((F.event base hT).caps i).tip
        (pJE * F.parameters.h base) :=
    comparison.choose_spec.2.2.2.1 ▸ mem_image_of_mem initial.chart hz
  have hpoint : (⟨base + 0 / ((F.parameters.h base)⁻¹ ^ 2),
      e.forward 0 hzero (initial.chart z)⟩ : Σ s, (F.slice s).carrier) = ⟨base, x⟩ := by
    apply Sigma.ext (by simp)
    exact (based hzero (initial.chart z) fnk).trans (heq_of_eq hzx)
  let cCt (w : Σ s, (F.slice s).carrier) : Prop :=
    w.1 ∈ Ico (wO p.i) O.H →
    Q0 ≤ (F.connection w.1).aF w.2 →
    nO⁻¹ ^ 2 ≤ (F.connection w.1).aF w.2 →
    apl F (abg O ∩ Iio w.1) nO →
    (F.connection w.1).aF w.2 * (w.1 - base) ∈ Icc 0 1 →
    ajR F w.1 w.2 S.setup.epsilon S.setup.C
  have adh : cCt ⟨base + 0 / ((F.parameters.h base)⁻¹ ^ 2),
      e.forward 0 hzero (initial.chart z)⟩ :=
    transfer F O hH prior aGd ab5
      (next.bwg (min_le_right _ _))
      (fun b hb => (overlap b hb).trans (min_le_right _ _)) base hT i (Icc 0 0)
      e initial comparison hzero (based hzero) hh 0 hzero hzero (Subset.refl _) z eU9
  have eVa : cCt ⟨base, x⟩ := (congrArg cCt hpoint).mp adh
  have ae8 : ajR F base x S.setup.epsilon S.setup.C := by
    apply eVa hBase
    · simpa only [hscalar] using aAE
    · simpa only [hscalar] using aN1
    · exact auz
    · simp
  simpa only [hepsilon, hC] using ae8
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem pGK
    (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {aXv : ℝ} (cnI : 0 < aXv)
    (pointwise : ∀ theta : ℝ, theta < 1 → ∀ v ∈ Icc 0 theta,
      ∀ z : cZ,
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
    ∃ Q0 : ℝ, 0 < Q0 ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ _prior : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ b ∈ abg O ∩ aOG p,
            F.parameters.delta b ≤ cutoff) →
        ∀ (W : al9 F) (H : apc W)
          {base Q : ℝ} (ht : base ∈ H.generalized.interval),
          base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
          apl F (abg O ∩ Iio base) nO →
        ∀ x : (H.generalized.slice base).carrier,
          H.generalized.scalar ⟨base, x⟩ = Q →
        ∀ hT : base ∈ F.lG, ∀ [Nonempty (F.slice base).carrier],
        ∀ (i : Fin (F.event base hT).w6) (contact : (F.slice base).carrier),
          contact ∈ (F.metric base).ball (H.history.forward base ht x) (aXv / Real.sqrt Q) →
          contact ∈ ((F.event base hT).caps i).carrier →
          ajR F base (H.history.forward base ht x)
            F.parameters.epsilon F.parameters.C := by
  obtain ⟨gH6, R, pKI, hR, factory⟩ :=
    xEP S cnI
  have aja : 0 < R := by linarith [S.n5.s9.radius_pos]
  obtain ⟨Ac, exf, Qc, _hAc, xEQ, exg, fXV, _hQc, compact⟩ :=
    jT9 S p (by positivity : 0 < 2 * R)
      (pointwise 0 (by norm_num))
  obtain ⟨iwD, ecq, birth⟩ :=
    factory Ac (by linarith only [aja, xEQ]) exf exg fXV
  refine ⟨max gH6 Qc, pKI.trans_le (le_max_left _ _), ?_⟩
  intro nO aqL akr
  obtain ⟨dqn, cOy, xER, transfer⟩ :=
    compact Ac le_rfl exf exg le_rfl nO aqL akr
  refine ⟨min iwD dqn, lt_min ecq cOy,
    (min_le_right _ _).trans xER, ?_⟩
  intro F O hH prior aGd ab5 next overlap W H base Q ht hBase aAE
    aN1 auz x jg hT hn i contact kS hcap
  have hbase : 0 < base :=
    (show 0 < wO p.i by unfold wO; positivity).trans_le hBase.1
  have hQ : 0 < Q := pKI.trans_le ((le_max_left _ _).trans aAE)
  have z5 : F.n5 = S.n5 := by
    rw [prior.alW, hp.ayk]
    exact S.brb
  have oQ : F.parameters.epsilon = S.setup.epsilon := by rw [prior.aaX, hp.ayk]
  have hC : F.parameters.C = S.setup.C := by rw [prior.C_eq, hp.ayk]
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq := (Proofs.wI.b2q O prior.alW).trans bjw
  have aya : apl F (Ico 0 base) nO := by
    intro b hb
    exact auz b ⟨⟨hb.1, hb.2.trans hBase.2⟩, hb.2⟩
  have hdelta : F.parameters.delta base ≤ iwD :=
    (next.bcC base ⟨⟨hbase.le, hBase.2⟩, hBase.1⟩).trans (min_le_left _ _)
  obtain ⟨j, e, initial, comparison, based, _capture, z, hz, hzy, eU9⟩ :=
    birth F z5 prior.aZ0 oQ hC
      (O.aUS prior.alW).anT oq W H ht hbase hQ
      ab5 aya aN1 x jg ((le_max_left _ _).trans aAE) hT hdelta
      i contact kS hcap
  have hzR : S.n5.metric.edist 0 z ≤ ENNReal.ofReal (2 * R) := by
    simpa only [z5] using eU9
  have fnk : initial.chart z ∈ (F.metric base).ball ((F.event base hT).caps j).tip
      (Ac * F.parameters.h base) :=
    comparison.choose_spec.2.2.2.1 ▸ mem_image_of_mem initial.chart hz
  have hh : 0 < F.parameters.h base := F.parameters.h_pos base hbase.le
  have hzero : (0 : ℝ) ∈ Icc 0 0 := ⟨le_rfl, le_rfl⟩
  let y := H.history.forward base ht x
  have hpoint : (⟨base + 0 / ((F.parameters.h base)⁻¹ ^ 2),
      e.forward 0 hzero (initial.chart z)⟩ : Σ s, (F.slice s).carrier) =
        ⟨base, y⟩ := by
    apply Sigma.ext (by simp)
    exact (based hzero (initial.chart z) fnk).trans (heq_of_eq hzy)
  let cCt (w : Σ s, (F.slice s).carrier) : Prop :=
    w.1 ∈ Ico (wO p.i) O.H →
    Qc ≤ (F.connection w.1).aF w.2 →
    nO⁻¹ ^ 2 ≤ (F.connection w.1).aF w.2 →
    apl F (abg O ∩ Iio w.1) nO →
    (F.connection w.1).aF w.2 * (w.1 - base) ∈ Icc 0 1 →
    ajR F w.1 w.2 S.setup.epsilon S.setup.C
  have adh : cCt ⟨base + 0 / ((F.parameters.h base)⁻¹ ^ 2),
      e.forward 0 hzero (initial.chart z)⟩ :=
    transfer F O hH prior aGd ab5 (next.bwg (min_le_right _ _))
      (fun b hb => (overlap b hb).trans (min_le_right _ _)) base hT j (Icc 0 0)
      e initial comparison hzero (based hzero) hh 0 hzero hzero (Subset.refl _) z hzR
  have eVa : cCt ⟨base, y⟩ := (congrArg cCt hpoint).mp adh
  have hscalar : (F.connection base).aF y = Q :=
    (H.aBH base ht x).trans jg
  have dUM : ajR F base y S.setup.epsilon S.setup.C := by
    apply eVa hBase
    · simpa only [hscalar] using (le_max_right gH6 Qc).trans aAE
    · simpa only [hscalar] using aN1
    · exact auz
    · simp
  simpa only [oQ, hC] using dUM
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afhk :
    NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afhl :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance actualCompatBilinAdd :
    NormedAddCommGroup Bilin := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afhm :
    NormedSpace ℝ Bilin := ContinuousLinearMap.toNormedSpace
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance afhn : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afho : Qd E G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance afhp : Qf (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
local notation "U" => (fun j : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space j) (G.exhaustion.ak0 j))
variable (d K : ℕ → ℝ)
  (hc : ∀ j, -H.toReal + d j / 4 ∈ acV H)
  (A : ∀ j, ℕ → bY 3
    (TopologicalSpace.Opens.mk (G.exhaustion.space j) (G.exhaustion.ak0 j))
    (Icc (-(H.toReal + d j / 2)) 0))
  (adD :
    let seq := aDa F W history zG ajo
      ajD al4 alf
    let Us := fun j : ℕ => TopologicalSpace.Opens.mk
      (G.exhaustion.space j) (G.exhaustion.ak0 j)
    ∀ j, ∀ᶠ k : ℕ in atTop,
      ∃ hI : Icc (-H.toReal + d j / 4) 0 ⊆ Icc (-G.exhaustion.time k) 0,
        G.exhaustion.space j ⊆ G.exhaustion.space k ∧
        ∃ (b : ℝ) (hb : b < -(H.toReal + d j / 2)),
          ∃ e : rJ (F (G.subsequence k)) G.limit.rS
              (zG (G.subsequence k)) (seq.scale (G.subsequence k))
              (Icc b 0) (G.exhaustion.space j),
            (∀ s (hs : s ∈ Icc (-H.toReal + d j / 4) 0) (hs' : s ∈ Icc b 0),
              ∀ x ∈ G.exhaustion.space j,
                e.forward s hs' x = (history (G.subsequence k)).history.forward
                  (zG (G.subsequence k) + s / seq.scale (G.subsequence k))
                  (bei G k s (hI hs))
                  ((G.embedding k).forward s (hI hs) x)) ∧
            (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ G.exhaustion.space j,
              |((F (G.subsequence k)).connection (zG (G.subsequence k) +
                s / seq.scale (G.subsequence k))).iQ (e.forward s hs x)| ≤
                  K j * seq.scale (G.subsequence k)) ∧
            (∀ s ∈ Icc (-(H.toReal + d j / 2)) 0, ∀ x : Us j,
              |((A j k).connection s).iQ x| ≤ K j) ∧
            (∀ s (hs : s ∈ Icc (-(H.toReal + d j / 2)) 0) (x : Us j),
              ∀ v w : Qg (𝓡 3) x,
                ((A j k).metric s).inner x v w = e.abL s
                  ⟨hb.le.trans hs.1, hs.2⟩ x.val
                  (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Us j → G.limit.rS.carrier) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Us j → G.limit.rS.carrier) x w)) ∧
            ∀ s (_hs : s ∈ Icc (-(H.toReal + d j / 2)) 0)
              (hs' : s ∈ Icc (-G.exhaustion.time k) 0) (x : Us j),
              ∀ v w : Qg (𝓡 3) x,
                ((A j k).metric s).inner x v w = (G.embedding k).abL s hs' x.val
                  (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Us j → G.limit.rS.carrier) x v)
                  (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Us j → G.limit.rS.carrier) x w))
include adD hc in
theorem xNO
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (j l : ℕ) {t : ℝ}
    (htj : t ∈ Icc (-(H.toReal + d j / 2)) 0)
    (htl : t ∈ Icc (-(H.toReal + d l / 2)) 0)
    (Φ : Qo (𝓡 3) (𝓡 3) E (U j) ∞)
    (Ψ : Qo (𝓡 3) (𝓡 3) E (U l) ∞) (z w : E)
    (hpoint : (Φ z).val = (Ψ w).val) (v1 u1 v2 u2 : E)
    (hv : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) (Φ z)
        (mfderiv (𝓡 3) (𝓡 3) Φ z v1) =
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U l → G.limit.rS.carrier) (Ψ w)
        (mfderiv (𝓡 3) (𝓡 3) Ψ w v2))
    (hu : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) (Φ z)
        (mfderiv (𝓡 3) (𝓡 3) Φ z u1) =
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U l → G.limit.rS.carrier) (Ψ w)
        (mfderiv (𝓡 3) (𝓡 3) Ψ w u2))
    (B1 B2 : Bilin)
    (xOF : ∀ v u, Tendsto (fun k =>
      ((A j (σ k)).metric t).c7 Φ z v u) atTop (𝓝 (B1 v u)))
    (xOG : ∀ v u, Tendsto (fun k =>
      ((A l (σ k)).metric t).c7 Ψ w v u) atTop (𝓝 (B2 v u))) :
    B1 v1 u1 = B2 v2 u2 := by
  have hpair : ∀ᶠ k in atTop,
      ((A j (σ k)).metric t).c7 Φ z v1 u1 =
        ((A l (σ k)).metric t).c7 Ψ w v2 u2 := by
    filter_upwards [hσ.tendsto_atTop.eventually (adD j),
      hσ.tendsto_atTop.eventually (adD l)] with k hj hl
    obtain ⟨hIj, _hspacej, bj, hbj, e, lWd, _hnormj, _hboundj, xOH, _holdj⟩ := hj
    obtain ⟨hIl, _hspacel, bl, hbl, f, xOI, _hnorml, _hboundl, xOJ, _holdl⟩ := hl
    have hI : Icc t 0 ⊆ Icc bj 0 := Icc_subset_Icc (hbj.le.trans htj.1) le_rfl
    have hJ : Icc t 0 ⊆ Icc bl 0 := Icc_subset_Icc (hbl.le.trans htl.1) le_rfl
    have hzero : ∀ x ∈ G.exhaustion.space j ∩ G.exhaustion.space l,
        e.forward 0 (hI ⟨htj.2, le_rfl⟩) x =
          f.forward 0 (hJ ⟨htj.2, le_rfl⟩) x := by
      intro x hx
      exact (lWd 0 ⟨(hc j).1, le_rfl⟩ _ x hx.1).trans
        (xOI 0 ⟨(hc l).1, le_rfl⟩ _ x hx.2).symm
    have hx : (Φ z).val ∈ G.exhaustion.space j ∩ G.exhaustion.space l := by
      refine ⟨(Φ z).property, ?_⟩
      rw [hpoint]
      exact (Ψ w).property
    have heq := l10 e f (G.exhaustion.ak0 j)
      (G.exhaustion.ak0 l) htj.2 hI hJ hzero hx
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) (Φ z)
        (mfderiv (𝓡 3) (𝓡 3) Φ z v1))
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) (Φ z)
        (mfderiv (𝓡 3) (𝓡 3) Φ z u1))
    have hleft := xOH t htj (Φ z)
      (mfderiv (𝓡 3) (𝓡 3) Φ z v1) (mfderiv (𝓡 3) (𝓡 3) Φ z u1)
    have hright := xOJ t htl (Ψ w)
      (mfderiv (𝓡 3) (𝓡 3) Ψ w v2) (mfderiv (𝓡 3) (𝓡 3) Ψ w u2)
    change ((A j (σ k)).metric t).c7 Φ z v1 u1 = _ at hleft
    change ((A l (σ k)).metric t).c7 Ψ w v2 u2 = _ at hright
    apply hleft.trans
    apply heq.trans
    rw [hv, hu, hpoint]
    exact hright.symm
  exact tendsto_nhds_unique (xOF v1 u1)
    ((xOG v2 u2).congr' (hpair.mono fun _ hk => hk.symm))
include adD in
theorem xNR
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (j : ℕ) {t : ℝ}
    (ht : t ∈ acV H)
    (htj : t ∈ Icc (-(H.toReal + d j / 2)) 0)
    (Φ : Qo (𝓡 3) (𝓡 3) E (U j) ∞) (z : E) (B : Bilin)
    (hconv : ∀ v w, Tendsto (fun k =>
      ((A j (σ k)).metric t).c7 Φ z v w) atTop (𝓝 (B v w))) :
    B = ((G.limit.flow.metric t).atF
      (Subtype.val : U j → G.limit.rS.carrier)
      (Poincare.auM (𝓡 3) (U j))).c7 Φ z := by
  have yA : ∀ᶠ k : ℕ in atTop,
      ∃ htk : t ∈ Icc (-G.exhaustion.time (σ k)) 0,
        ∀ (x : U j) (v w : Qg (𝓡 3) x),
          ((A j (σ k)).metric t).inner x v w =
            (G.embedding (σ k)).abL t htk x.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x w) := by
    filter_upwards [hσ.tendsto_atTop.eventually (adD j),
      hσ.tendsto_atTop.eventually (G.exhaustion.bJr {t} isCompact_singleton
        (singleton_subset_iff.mpr ht))] with k hk htime
    obtain ⟨_hI, _hspace, _b, _hb, _e, _hmap, _hnorm, _hbound, _hread, hold⟩ := hk
    exact ⟨htime (mem_singleton _), fun x v w =>
      hold t htj (htime (mem_singleton _)) x v w⟩
  exact pOd G j σ hσ ht
    (fun k => (A j (σ k)).metric t) yA Φ z B hconv
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
variable {ι M : Type*} [Qa M] [Qd E M]
  [Qf (𝓡 3) ∞ M]
  (U : ι → TopologicalSpace.Opens M) (W : ι → Set E) (hW : ∀ i, IsOpen (W i))
  [∀ i, Nonempty (Piece W i)]
variable (Φ : ∀ i, Qo (𝓡 3) (𝓡 3) E (U i) ∞)
  (hsource : ∀ i, W i ⊆ (Φ i).source)
include hsource in
omit [Qf (𝓡 3) ∞ M] in
theorem gIA :
    letI : ∀ i, ChartedSpace E (Piece W i) :=
      fun i => (hW i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, IsManifold (𝓡 3) ∞ (Piece W i) :=
      fun i => (hW i).isOpenEmbedding_subtypeVal.isManifold_singleton
    let q : ∀ i, Piece W i → M := fun i x => (Φ i x).val
    (∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (q i)) ∧
      (∀ i (x : Piece W i) (v : E), mfderiv (𝓡 3) (𝓡 3) (q i) x v =
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U i → M) (Φ i x)
          (mfderiv (𝓡 3) (𝓡 3) (Φ i) (x : E) v)) ∧
      ∀ i, range (q i) = (fun z : E => (Φ i z).val) '' W i := by
  let : ∀ i, ChartedSpace E (Piece W i) :=
    fun i => (hW i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 3) ∞ (Piece W i) :=
    fun i => (hW i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let q : ∀ i, Piece W i → M := fun i x => (Φ i x).val
  have hq : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (q i) := by
    intro i x
    have hp := (Poincare.bHw (𝓡 3) (W i) (hW i) ∞ x).comp
      (𝓡 3) (U i) ((Φ i).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (hsource i x.property))
    exact hp.comp (𝓡 3) M (Poincare.auM
      (𝓡 3) (U i) (Φ i x))
  refine ⟨hq, ?_, ?_⟩
  · intro i x v
    have iJ : adN.aeT W hW (q i) =ᶠ[𝓝 (x : E)]
        (fun z : E => (Φ i z).val) := by
      filter_upwards [(hW i).mem_nhds x.property] with z hz
      exact adN.a6H W hW (q i) ⟨z, hz⟩
    have hd := adN.cRn W hW x ((hq i).contMDiff x)
    rw [iJ.mfderiv_eq] at hd
    have hc := mfderiv_comp (x : E)
      ((Poincare.auM (𝓡 3) (U i)).mdifferentiable
        (by simp) (Φ i x))
      ((Φ i).mdifferentiableAt (by simp) (hsource i x.property))
    exact (congrArg (fun L => L v) hd).symm.trans (congrArg (fun L => L v) hc)
  · intro i
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
include hsource in
omit [Qf (𝓡 3) ∞ M] in
theorem xOi
    (B : ι → E → Bilin)
    (hpair : ∀ i j (x : Piece W i) (y : Piece W j), (Φ i x).val = (Φ j y).val →
      ∀ a b c d : E,
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U i → M) (Φ i x)
            (mfderiv (𝓡 3) (𝓡 3) (Φ i) (x : E) a) =
          mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → M) (Φ j y)
            (mfderiv (𝓡 3) (𝓡 3) (Φ j) (y : E) c) →
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U i → M) (Φ i x)
            (mfderiv (𝓡 3) (𝓡 3) (Φ i) (x : E) b) =
          mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → M) (Φ j y)
            (mfderiv (𝓡 3) (𝓡 3) (Φ j) (y : E) d) →
        B i x a b = B j y c d) :
    letI : ∀ i, ChartedSpace E (Piece W i) :=
      fun i => (hW i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, IsManifold (𝓡 3) ∞ (Piece W i) :=
      fun i => (hW i).isOpenEmbedding_subtypeVal.isManifold_singleton
    ∀ (g : ∀ i, RiemannianMetric 3 (Piece W i)),
      (∀ i (x : Piece W i) v w, (g i).inner x v w = B i x v w) →
    let q : ∀ i, Piece W i → M := fun i x => (Φ i x).val
    ∀ i j (x : Piece W i) (y : Piece W j), q i x = q j y → ∀ a b c d : E,
      mfderiv (𝓡 3) (𝓡 3) (q i) x a = mfderiv (𝓡 3) (𝓡 3) (q j) y c →
      mfderiv (𝓡 3) (𝓡 3) (q i) x b = mfderiv (𝓡 3) (𝓡 3) (q j) y d →
      (g i).inner x a b = (g j).inner y c d := by
  let : ∀ i, ChartedSpace E (Piece W i) :=
    fun i => (hW i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 3) ∞ (Piece W i) :=
    fun i => (hW i).isOpenEmbedding_subtypeVal.isManifold_singleton
  intro g hcoeff
  obtain ⟨_hq, hd, _himage⟩ := gIA U W hW Φ hsource
  dsimp only
  intro i j x y hxy a b c d ha hb
  rw [hcoeff, hcoeff]
  apply hpair i j x y hxy a b c d
  · simpa only [hd] using ha
  · simpa only [hd] using hb
include hsource in
theorem xOk
    (g0 : RiemannianMetric 3 M)
    (B : ι → E → Bilin)
    (hB : ∀ i (x : Piece W i), B i x =
      (g0.atF (Subtype.val : U i → M)
        (Poincare.auM (𝓡 3) (U i))).c7
          (Φ i) x) :
    letI : ∀ i, ChartedSpace E (Piece W i) :=
      fun i => (hW i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, IsManifold (𝓡 3) ∞ (Piece W i) :=
      fun i => (hW i).isOpenEmbedding_subtypeVal.isManifold_singleton
    ∀ (g : ∀ i, RiemannianMetric 3 (Piece W i)),
      (∀ i (x : Piece W i) v w, (g i).inner x v w = B i x v w) →
    let q : ∀ i, Piece W i → M := fun i x => (Φ i x).val
    ∀ i (x : Piece W i) (v w : E), (g i).inner x v w = g0.inner (q i x)
      (mfderiv (𝓡 3) (𝓡 3) (q i) x v) (mfderiv (𝓡 3) (𝓡 3) (q i) x w) := by
  let : ∀ i, ChartedSpace E (Piece W i) :=
    fun i => (hW i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 3) ∞ (Piece W i) :=
    fun i => (hW i).isOpenEmbedding_subtypeVal.isManifold_singleton
  intro g hcoeff
  obtain ⟨_hq, hd, _himage⟩ := gIA U W hW Φ hsource
  dsimp only
  intro i x v w
  rw [hcoeff, hB, hd, hd]
  rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter Poincare.Gluing
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afiD :
    NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afiE :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afiF :
    NormedAddCommGroup V := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afiG :
    NormedSpace ℝ V := ContinuousLinearMap.toNormedSpace
private theorem xPF
    {M : Type*} [Qa M] [Qd E M] [Qf (𝓡 3) ∞ M]
    {J : Set ℝ} (hJ : IsOpen J)
    (A : ℕ → bY 3 M J) (F : bY 3 M J)
    (nQ : ∀ (x : M) (r : ℕ) (K : Set (ℝ × E)), Qk K →
      K ⊆ J ×ˢ (extChartAt (𝓡 3) x).target → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ r (fun p : ℝ × E =>
          ((A k).metric p.1).c7 (extChartAt (𝓡 3) x).symm p.2))
        (iteratedFDeriv ℝ r (fun p : ℝ × E =>
          (F.metric p.1).c7 (extChartAt (𝓡 3) x).symm p.2)) atTop K)
    (jG : ∀ eta : ℝ, 0 < eta → ∀ᶠ k in atTop, ∀ t ∈ J,
      ∀ (x : M) (v w : Qg (𝓡 3) x),
        -eta ≤ ((A k).connection t).oH x v w) :
    ∀ t ∈ J, ∀ x, (F.connection t).aaO x := by
  have hscalar (x : M) (r : ℕ) (j b : Fin 3) (K : Set (ℝ × E))
      (hK : Qk K) (hKU : K ⊆ J ×ˢ (extChartAt (𝓡 3) x).target) :
      TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ r (fun p : ℝ × E =>
          ((A k).metric p.1).c7 (extChartAt (𝓡 3) x).symm p.2
            (EuclideanSpace.basisFun (Fin 3) ℝ j) (EuclideanSpace.basisFun (Fin 3) ℝ b)))
        (iteratedFDeriv ℝ r (fun p : ℝ × E =>
          (F.metric p.1).c7 (extChartAt (𝓡 3) x).symm p.2
            (EuclideanSpace.basisFun (Fin 3) ℝ j) (EuclideanSpace.basisFun (Fin 3) ℝ b)))
        atTop K := by
    let Ω := J ×ˢ (extChartAt (𝓡 3) x).target
    have hΩ : IsOpen Ω := hJ.prod (isOpen_extChartAt_target x)
    have hsmooth (G : bY 3 M J) :
        ContDiffOn ℝ ∞ (fun p : ℝ × E =>
          (G.metric p.1).c7 (extChartAt (𝓡 3) x).symm p.2) Ω := by
      intro p hp
      exact (G.smooth.cbK hJ
        ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hp.2).contMDiffAt
          (extChartAt_target_mem_nhds' hp.2)) hp.1).contDiffWithinAt
    let L : V →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ j))
    have h := Poincare.Analysis.Calculus.eSh
      L hΩ (hsmooth F) (fun p hp => ⟨Ω, hΩ, hp,
        Eventually.of_forall fun k => hsmooth (A k)⟩) (nQ x)
    exact h.2 r K hK hKU
  intro t ht x
  have hj := RiemannianMetric.lWH
    (fun k => (A k).metric) F.metric (fun k => (A k).smooth) F.smooth hJ ht x
    (fun r _ a b => RiemannianMetric.lWI r
      (hscalar x r a b) ⟨ht, mem_extChartAt_target x⟩)
  apply pFt
    (fun k => (A k).connection t) (F.connection t) x hj.1
  intro eta jh
  exact (jG eta jh).mono fun k hk => hk t ht
private theorem xPG
    {ι : Type*} (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    {J : Set ℝ} (hJ : IsOpen J) (A : ℕ → bY 3 M J)
    (i : ι) (e : Piece U i → M)
    (he : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e)
    (F : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
      bY 3 (Piece U i) J)
    (B : ℝ × E → V)
    (hcoeff : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
      ∀ t ∈ J, ∀ (x : Piece U i) v w, (F.metric t).inner x v w = B (t, x) v w)
    (nQ : ∀ m K, IsCompact K → K ⊆ J ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (fun p : ℝ × E =>
        ((A k).metric p.1).c7
          (adN.aeT U hU e) p.2))
      (iteratedFDeriv ℝ m B) atTop K)
    (jG : ∀ eta : ℝ, 0 < eta → ∀ᶠ k in atTop, ∀ t ∈ J,
      ∀ (x : M) (v w : TangentSpace (𝓡 3) x),
        -eta ≤ ((A k).connection t).oH x v w) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ t ∈ J, ∀ x, (F.connection t).aaO x := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  let l2m := fun k => (A k).cQ6 (U i) (hU i) e he
  apply xPF hJ l2m F
  · intro x m K hK hKU
    rw [adN.fNQ U hU] at hKU
    have hseq (k : ℕ) : EqOn
        (fun p : ℝ × E => ((A k).metric p.1).c7
          (adN.aeT U hU e) p.2)
        (fun p : ℝ × E => ((l2m k).metric p.1).c7
          (extChartAt (𝓡 3) x).symm p.2) (J ×ˢ U i) := by
      intro p hp
      exact (adN.jBg U hU
        ((A k).metric p.1) e he x ⟨p.2, hp.2⟩).symm
    have hlim : EqOn B (fun p : ℝ × E => (F.metric p.1).c7
        (extChartAt (𝓡 3) x).symm p.2) (J ×ˢ U i) := by
      intro p hp
      have zF : B p = (F.metric p.1).inner ⟨p.2, hp.2⟩ := by
        ext v w
        exact (hcoeff p.1 hp.1 ⟨p.2, hp.2⟩ v w).symm
      exact zF.trans (RiemannianMetric.dx3
        (U i) (hU i) (F.metric p.1) x ⟨p.2, hp.2⟩).symm
    exact ((nQ m K hK hKU).congr (Eventually.of_forall fun k =>
      (Poincare.Analysis.Calculus.baA
        (hJ.prod (hU i)) (hseq k) m).mono hKU)).congr_right
      ((Poincare.Analysis.Calculus.baA
        (hJ.prod (hU i)) hlim m).mono hKU)
  · intro eta jh
    filter_upwards [jG eta jh] with k hk t ht x v w
    rw [M36.cyk ((l2m k).connection t)
      ((A k).connection t) (f := e) isOpen_univ he.contMDiff.contMDiffOn
      (fun _ _ _ _ => rfl) (mem_univ x) v w]
    exact hk t ht _ _ _
theorem xPb
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    {T d R ρ : ℝ} (hd : 0 < d) (hc : -T + d / 4 ≤ 0)
    (hρ : 0 < ρ) (hρR : ρ < R)
    (A : ℕ → bY 3 M (Icc (-(T + d / 2)) 0))
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E M ∞)
    (hsource : Φ.source = Metric.ball 0 R) (B : ℝ × E → V)
    (qO : ∀ m K, IsCompact K →
      K ⊆ Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 ρ → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m (fun p : ℝ × E =>
          ((A k).metric (p.1 + (-T + d / 4))).c7 Φ p.2))
        (iteratedFDeriv ℝ m B) atTop K)
    (jG : ∀ eta : ℝ, 0 < eta → ∀ᶠ k in atTop, ∀ t ∈ Icc (-(T + d / 2)) 0,
      ∀ (x : M) (v w : TangentSpace (𝓡 3) x),
        -eta ≤ ((A k).connection t).oH x v w) :
    let W := fun _ : Unit => Metric.ball (0 : E) ρ
    let hW : ∀ i, IsOpen (W i) := fun _ => Metric.isOpen_ball
    letI : Nonempty (W ()) := ⟨⟨0, Metric.mem_ball_self hρ⟩⟩
    letI := (hW ()).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hW ()).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ F : bY 3 (Piece W ()) (Ioo (-T - d / 8) (-T + d / 4)),
      (∀ t ∈ Ioo (-T - d / 8) (-T + d / 4), ∀ (x : Piece W ()) v w,
        (F.metric t).inner x v w = B (t - (-T + d / 4), x) v w) →
      ∀ t ∈ Ioo (-T - d / 8) (-T + d / 4), ∀ x,
        (F.connection t).aaO x := by
  classical
  let W := fun _ : Unit => Metric.ball (0 : E) ρ
  let hW : ∀ i, IsOpen (W i) := fun _ => Metric.isOpen_ball
  let : Nonempty (W ()) := ⟨⟨0, Metric.mem_ball_self hρ⟩⟩
  let : ∀ i, Nonempty (Piece W i) := fun _ => ⟨⟨0, Metric.mem_ball_self hρ⟩⟩
  let := (hW ()).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hW ()).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  dsimp only
  intro F hcoeff
  let J := Ioo (-((3 * d / 4) / 2)) 0
  let c := -T + d / 4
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
    exact ⟨-d / 4, ⟨by linarith, by linarith⟩, -d / 8,
      ⟨by linarith, by linarith⟩, by linarith⟩
  let A' : ℕ → bY 3 M J := fun k => (A k).translate c hmap ordConnected_Ioo hne
  have aEP : (fun s : ℝ => s + c) '' J ⊆ Ioo (-T - d / 8) (-T + d / 4) := by
    rintro _ ⟨s, hs, rfl⟩
    dsimp [J, c] at hs ⊢
    constructor <;> linarith [hs.1, hs.2]
  let F' := F.translate c aEP ordConnected_Ioo hne
  have glT : ∀ s ∈ J, ∀ (x : Piece W ()) v w,
      (F'.metric s).inner x v w = B (s, x) v w := by
    intro s hs x v w
    change (F.metric (s + c)).inner x v w = B (s, x) v w
    simpa only [c, add_sub_cancel_right] using hcoeff (s + c) (aEP ⟨s, hs, rfl⟩) x v w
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
  have l2n : ∀ m K, IsCompact K → K ⊆ J ×ˢ W () → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (fun p : ℝ × E =>
        ((A' k).metric p.1).c7
          (adN.aeT W hW e) p.2))
      (iteratedFDeriv ℝ m B) atTop K := by
    intro m K hK hKΩ
    exact (qO m K hK hKΩ).congr (Eventually.of_forall fun k =>
      (Poincare.Analysis.Calculus.baA
        (isOpen_Ioo.prod (hW ())) (adD k) m).mono hKΩ)
  have erX : ∀ eta : ℝ, 0 < eta → ∀ᶠ k in atTop, ∀ s ∈ J,
      ∀ (x : M) (v w : TangentSpace (𝓡 3) x),
        -eta ≤ ((A' k).connection s).oH x v w := by
    intro eta jh
    filter_upwards [jG eta jh] with k hk s hs x v w
    exact hk (s + c) (hmap ⟨s, hs, rfl⟩) x v w
  have hop := xPG W hW isOpen_Ioo A' () e he F' B
    glT l2n erX
  intro t ht x
  have hs : t - c ∈ J := by
    dsimp [J, c]
    constructor <;> linarith [ht.1, ht.2]
  have h := hop (t - c) hs x
  change (F.connection (t - c + c)).aaO x at h
  convert h using 1 <;> congr 1 <;> ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je wI
theorem xKM
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          a4C p nO cutoff F O →
          ∀ T : ℝ, T ∈ abg O → wO p.i ≤ T →
            ∀ x : (F.slice T).carrier, auT F T x →
              (F.connection T).aF x ≤ nO⁻¹ ^ 2 →
              ∀ r : ℝ, 0 < r → r ≤ p.setup.epsilon →
                ∀ test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
                  ((F.metric T).ball x r),
                  (∀ hs y, y ∈ (F.metric T).ball x r → HEq (test.forward 0 hs y) y) →
                  (∀ s hs y, y ∈ (F.metric T).ball x r →
                    (F.connection (T + s / 1)).iQ
                      (test.forward s hs y) ≤ r⁻¹ ^ 2) →
                  ENNReal.ofReal (k * r ^ 3) ≤
                    m7 (F.metric T) ((F.metric T).ball x r) := by
  obtain ⟨eVr, ixK, large⟩ := pMv P S p hp
  let k := min eVr (ecK * eVr)
  have hk : 0 < k := lt_min ixK (mul_pos pNa ixK)
  refine ⟨k, hk, ?_⟩
  intro nO aqL akr
  obtain ⟨rho, jD, l1I, ixL, l1k, l1l, low⟩ :=
    xK4 P S p hp aqL akr
  obtain ⟨fm8, l1m, _hlargeLast, volume⟩ :=
    large nO rho aqL akr jD
  let cutoff := min ixL fm8
  have pNb : cutoff ≤ ixL := min_le_left _ _
  have pNc : cutoff ≤ fm8 := min_le_right _ _
  refine ⟨cutoff, lt_min l1k l1m, pNb.trans l1l, ?_⟩
  intro F O inputs T hTO hTi x mo nW r hr b61 test agZ kq
  have hT : 0 < T := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 32)
    (bro p.i)).trans_le hTi
  have hTF : T ∈ F.vO := O.adn hTO
  by_cases abo : rho ≤ r
  · have z9 := volume F O (inputs.cb3 pNc) T hT hTF hTO hTi
      x mo r hr b61 abo test agZ kq
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_left eVr (ecK * eVr)) (pow_nonneg hr.le 3))).trans z9
  · obtain ⟨e, jUS, jRp⟩ := low F O (inputs.cb3 pNb) T hTO hTi x nW
    have hsubset : (F.metric T).ball x rho ⊆ (F.metric T).ball x (2 * rho) := by
      intro y hy
      exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [jD]))
    let l0K := e.restrict (Subset.refl (Icc (-rho ^ 2) 0)) ordConnected_Icc hsubset
    have xK5 : rho ≤ p.setup.epsilon :=
      l1I.trans (akr.trans (p.bd5 _))
    have z9 := volume F O (inputs.cb3 pNc) T hT hTF hTO hTi
      x mo rho jD xK5 le_rfl l0K
      (fun hs y hy => jUS hs y (hsubset hy))
      (fun s hs y hy => jRp s hs y (hsubset hy))
    have cQ := xK6 hTF x jD hr
      (le_of_not_ge abo) ixK e jUS jRp z9
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_right eVr (ecK * eVr)) (pow_nonneg hr.le 3))).trans cQ
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter TopologicalSpace Poincare.Gluing
open scoped Manifold ContDiff Topology NNReal
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
private theorem xqX (X : Type*) [Qa X]
    [T2Space X] [LocallyCompactSpace X] : T3Space X := inferInstance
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
local notation "gSource" => (fun k : ℕ =>
  RiemannianMetric.aFF (gPhysical k) (center k))
local notation "e" => (fun (k j : ℕ) (hjk : j ≤ k) => bGn.maps (data k j hjk))
local notation "total" => (fun k n => btV jD e k
  (Sigma.fst (label n)) (Sigma.snd (label n)))
local notation "point" => (fun k : ℕ => (Subtype.mk (center k) mem_connectedComponent : M k))
include data jD
theorem xqY
    (P : aBn.{u}) (kB : ∀ j, 0 < tau j)
    (atx : ∀ j, 2 * rho j < R j)
    (cQ : ∀ j s, |s| ≤ 2 * rho j →
      ((13 * max (4 * L j / 3) 1) * s ^ 2) *
        Real.exp (max 1 ((13 * max (4 * L j / 3) 1) * s ^ 2)) ≤ 3)
    (hQ : Tendsto Q atTop atTop)
    (hA : ∀ a : ℝ, 0 < a → ∃ j, a ≤ A j)
    (hfloor : ∀ k, (r k)⁻¹ ^ 2 ≤ Q k)
    (bm6 : ∀ k, (F k).parameters.epsilon = S.setup.epsilon)
    (hC : ∀ k, (F k).parameters.C = S.setup.C)
    (axr : ∀ k, apl (F k) (Ico 0 (base k)) (r k)) :
    ∃ nu : ℕ → ℕ, StrictMono nu ∧ ∃ K0 : ℝ, 1 ≤ K0 ∧
      ∀ a : ℝ, 0 < a → ∀ᶠ k in atTop,
        ∀ z ∈ ((F (nu k)).metric (base (nu k))).ball (center (nu k))
            (a / Real.sqrt (Q (nu k))),
          ((F (nu k)).connection (base (nu k))).aF z ≤ (2 * K0) * Q (nu k) := by
  classical
  let : ∀ k, MetricSpace (M k) :=
    fun k => bT2 (gPhysical k) (center k)
  let : ∀ n, Nonempty (U n) := fun n => ⟨bDq (jD (label n).1)⟩
  let : ∀ n, Qd E (U n) :=
    fun n => (U n).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ n, Qf (𝓡 3) ∞ (U n) :=
    fun n => (U n).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ n, LocallyCompactSpace (U n) := fun n => (U n).isOpen.locallyCompactSpace
  obtain ⟨sigma, oO, _hlate, B0, hB0, bfJ, aG6, gHp, jTe,
    D, hD, he, hc, jG, ho, hconn, hbase, bIQ⟩ :=
    xqB S B p F obs W H base Q r A aGF tau K L R rho N
      center data jD P kB atx cQ
  let hpoint := fun n n' x y =>
    (hD n n').tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let c := fun n => cCl (rho 0) (rho (label n).1) / 2
  let overlap := adN.a7W hpoint (fun _ => (3 / 2 : ℝ≥0))
    he c hc jG ho hconn
  obtain ⟨hT2, aZC, hO, cj5, _hcompat, jKz, hconnected,
    gQ, hgQ, xqZ, V, hV, hVc, hVp, hVK, pFX, bV6,
    kappa, aaS, f, hf, akM, lWw, _hescape⟩ := bIQ
  let : T2Space (Quotient overlap.setoid) := hT2
  let : SecondCountableTopology (Quotient overlap.setoid) := aZC
  let : Qq (Quotient overlap.setoid) := hconnected
  let := atE Uset hU overlap
  let := aQU Uset hU overlap hO
  let : LocallyCompactSpace (Quotient overlap.setoid) := ChartedSpace.locallyCompactSpace E _
  let : T3Space (Quotient overlap.setoid) := xqX _
  let DQ : aO gQ := gQ.abj
  have yP (n : ℕ) (x : U n) (v w : Qg (𝓡 3) x) :
      B0 n x v w = gQ.inner (overlap.include n x)
        (mfderiv (𝓡 3) (𝓡 3) (overlap.include n) x v)
        (mfderiv (𝓡 3) (𝓡 3) (overlap.include n) x w) :=
    (jKz n x v w).symm.trans (xqZ n x v w)
  obtain ⟨G, _hGzero, oFM⟩ := xq0
    S B p F obs W H base Q r A aGF tau K L R rho N center data jD
    P kB atx cQ oO B0 aG6 hB0 gHp
    (fun n => bfJ n 0) jTe cj5 jKz
  obtain ⟨_he', _hc', _hlower', _ho', _hconn', germs⟩ := xq1
    S B p F obs W H base Q r A aGF tau K L R rho N center data jD
    P kB atx cQ hQ oO B0 aG6 hB0 gHp
    (fun n => bfJ n 0) jTe G oFM D hD
  have hfinite := germs hO gQ yP V hV hVc hVK pFX bV6
  obtain ⟨charts, yQ, _hchartSource, htarget, xq2, _hcoeff, pFY⟩ :=
    xq3 Uset hU overlap hO gQ B0 yP
  let nu := sigma ∘ kappa
  have hnu : StrictMono nu := oO.comp aaS
  have hmono : Monotone V := monotone_nat_of_le_succ fun j =>
    subset_closure.trans (pFX j)
  let bound := fun n => max ((label n).1 + 1 + R (label n).1) (rho 0 / 2)
  have lWx := (pFZ jD e point
    (fun j => (j : ℝ) + 1 + R j)
    (fun k => (data k 0 (Nat.zero_le k)).zero)
    (fun k j hjk i x y => ((data k j hjk).distances i x y).2)
    (fun k j hjk => (data k j hjk).lWu)).1
  let coord := fun k n => adN.aeT Uset hU (total (nu k) n)
  have hbound (k n : ℕ) (z : E) (hz : z ∈ (charts n).target) :
      dist (point (nu k)) (coord k n z) ≤ bound n := by
    have hzU : z ∈ U n := by rwa [htarget] at hz
    let x : U n := ⟨z, hzU⟩
    change dist (point (nu k))
      (adN.aeT Uset hU (total (nu k) n) x.val) ≤ bound n
    rw [adN.a6H]
    exact lWx (nu k) (label n).1 (label n).2 x
  have xq4 : ∀ n C, Qk C → C ⊆ (charts n).target → TendstoUniformlyOn
      (fun k z => dist (f k ((charts n).symm z)) (coord k n z)) (fun _ => 0) atTop C := by
    intro n C hC hCn
    rw [yQ n]
    exact xq5 Uset hU overlap.include
      (fun k => M (nu k)) f (fun k => total (nu k)) akM n C hC
      (by rwa [htarget] at hCn)
  have xq6 : ∀ n m C, Qk C → C ⊆ (charts n).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((gSource (nu k)).c7
        (f k ∘ (charts n).symm)))
      (iteratedFDeriv ℝ m (gQ.c7 (charts n).symm)) atTop C := by
    intro n m C hC hCn
    have hCU : C ⊆ U n := by rwa [htarget] at hCn
    have abE := (lWw n m C hC hCU).congr_right
      (fun z hz => (pFY n m z (hCU hz)).symm)
    rw [yQ n] at abE ⊢
    exact abE
  obtain ⟨xq7, _hbound0, ahv⟩ := xqf
    S B p F obs W H base Q r A aGF tau K L R rho N center data P
    gQ DQ hgQ nu hnu kB hA V hV hmono hVc bV6 hVK
    (overlap.include 0 (bDq (jD (label 0).1))) hVp f
    (fun k => ⟨(hf k).1, (hf k).2.1⟩)
    (fun k => (hf k).2.2.trans (hbase (kappa k))) charts xq2
    coord bound hbound xq4 xq6 hfloor bm6 hC axr
    (fun n => tau (label n).1 / 4) G overlap.include hfinite
  have b6x := xq8
    S B p F obs W H base Q r A aGF tau K L R rho N center data jD
    gQ DQ nu hnu (fun n => (charts n).symm) ahv htarget
    (fun n m C hC hCU => ((bfJ n m C hC hCU).seq_tendstoUniformlyOn
      kappa aaS.tendsto_atTop).congr_right
        (fun z hz => (pFY n m z (hCU hz)).symm))
  exact ⟨nu, hnu, max 1 (3 * xq7), b6x⟩
end Family
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem ybY (C : nJ g)
    {b : ℝ} (hb : b < C.epsilon⁻¹) :
    frontier C.carrier ⊆ closure (C.j9.region b C.epsilon⁻¹) := by
  obtain ⟨a, ha, hab⟩ := exists_between (max_lt hb
    (neg_lt_self (inv_pos.mpr C.epsilon_pos)))
  have hprefix := (C.l7q hab).2
  intro x hx
  have rP := C.j9.l7r
    (a := a) (b := a)
    (by rw [C.afa]; exact (le_max_right _ _).trans_lt ha)
    (by rw [C.afa]; exact hab)
    (C.gJN hx)
  rw [C.afa] at rP
  have mo := rP.resolve_left fun hn =>
    (C.rO.frontier_eq ▸ hx).2 (hprefix (Or.inr hn))
  apply closure_mono _ mo
  intro y hy
  exact ⟨hy.1, (lt_of_le_of_lt (le_max_left _ _) ha).trans hy.2.1, hy.2.2⟩
theorem pV8 (C D : nJ g)
    (nZ : (D.aa4 ∩ C.carrier).Nonempty)
    (aso : ¬ D.aa4 ⊆ C.carrier) :
    ∃ x : M, x ∈ frontier C.carrier ∧
      x ∈ frontier C.j9.carrier ∧
      x ∈ closure (C.j9.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) ∧
      x ∈ D.tZ.lK := by
  obtain ⟨x, hx, hxD⟩ := C.l7s D nZ aso
  exact ⟨x, hx, C.gJN hx,
    C.ybY
      (by have h := inv_pos.mpr C.epsilon_pos; linarith) hx,
    D.ar5 ▸ hxD⟩
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Manifold
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem yc6 (N : d9 g)
    {a b d : ℝ} (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹)
    {p x : M} (hp : p ∈ N.region a b)
    (hda : d ≤ (N.dD p).2 - a)
    (hdb : d ≤ b - (N.dD p).2)
    (hx : x ∉ N.cO '' (univ ×ˢ Icc a b)) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * d) ≤ g.edist p x := by
  let : Bundle.RiemannianBundle (Qg (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  by_contra h
  have hdist : Manifold.riemannianEDist (𝓡 3) p x <
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * d) := lt_of_not_ge h
  obtain ⟨γ, hγ0, hγ1, hγ, uj, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hdist (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨t, ht, o7, fq, -⟩ := N.dCd
    (show (0 : ℝ) ≤ 1 by norm_num) ha hb hγ.continuous.continuousOn
      (hγ0.symm ▸ hp) (hγ1.symm ▸ hx)
  have hvalue : d ≤ |(N.dD (γ t)).2 -
      (N.dD (γ 0)).2| := by
    rw [hγ0]
    rcases fq with hleft | hright
    · rw [hleft, abs_of_neg (by linarith [hp.2.1])]
      linarith
    · rw [hright, abs_of_pos (by linarith [hp.2.2])]
      exact hdb
  have hax := (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hvalue (mul_nonneg N.iO.le (Real.sqrt_nonneg _)))).trans
      (N.fTj ht.1.le hγ o7)
  have hmono : g.pathELength γ 0 t ≤ g.pathELength γ 0 1 :=
    Manifold.pathELength_mono le_rfl ht.2
  exact (not_lt_of_ge (hax.trans hmono)) uj
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.d9
private theorem ydf
    {s t X Z G R a b : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : a ≤ 1 / 200) (hb : b ≤ 1 / 200)
    (hst : s ≤ 2 * t) (hts : t ≤ 2 * s) (hZ : Z ^ 2 ≤ X)
    (hlo : (1 - a) * s * X ≤ G) (hhi : G ≤ (1 + a) * s * X)
    (hlo' : (1 - b) * t ≤ G) (bZX : G ≤ (1 + b) * t)
    (b59 : (9 / 25 : ℝ) * X - (1 / 2 : ℝ) * Z ^ 2 ≤ R)
    (b1x : R ≤ 7 / 50) : (1 / 4 : ℝ) ≤ |Z| ∧ |Z| ≤ (3 / 2 : ℝ) := by
  have hX : 0 ≤ X := (sq_nonneg Z).trans hZ
  have nW : (199 / 200 : ℝ) * s * X ≤ G := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hs.le hX)]
  have tW : G ≤ (201 / 200 : ℝ) * s * X := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hs.le hX)]
  have bRW : (199 / 200 : ℝ) * t ≤ G := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht.le]
  have b8Y : G ≤ (201 / 200 : ℝ) * t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht.le]
  have oWi : (49 / 100 : ℝ) ≤ X := by
    by_contra h
    have hp := mul_pos hs (sub_pos.mpr (lt_of_not_ge h))
    nlinarith
  have oWj : X ≤ (41 / 20 : ℝ) := by
    by_contra h
    have hp := mul_pos hs (sub_pos.mpr (lt_of_not_ge h))
    nlinarith
  constructor
  · by_contra h
    have habs : |Z| < (1 / 4 : ℝ) := lt_of_not_ge h
    nlinarith [sq_abs Z, abs_nonneg Z]
  · by_contra h
    have habs : (3 / 2 : ℝ) < |Z| := lt_of_not_ge h
    nlinarith [sq_abs Z, abs_nonneg Z]
variable {M : Type*} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem ydg
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200) (hP : P.epsilon ≤ 1 / 200)
    {x : M} (hx : x ∈ N.carrier ∩ P.carrier) :
    let w := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      P.cO (P.dD x) (0, 1)
    let u := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x w
    (1 / 4 : ℝ) ≤ |u.2| ∧ |u.2| ≤ (3 / 2 : ℝ) := by
  let D := N.connection
  let z := N.dD x
  let z' := P.dD x
  let w := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.cO z' (0, 1)
  let u := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x w
  let X := ada 0 z u u
  have hz : z ∈ N.acG := N.aa3 x hx.1
  have hz' : z' ∈ P.acG := P.aa3 x hx.2
  have hmap : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u = w :=
    N.c1h hx.1 w
  have cmk : N.cO z = x := N.aif hx.1
  have fhO : P.cO z' = x := P.aif hx.2
  have hunit : ada 0 z' (0, 1) (0, 1) = 1 := by
    simp [ada]
  have hZ : u.2 ^ 2 ≤ X := by
    have dAn : 0 ≤ inner ℝ
        (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) z.1 u.1)
        (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) z.1 u.1) :=
      real_inner_self_nonneg
    dsimp [X, ada]
    nlinarith
  have d7 := N.bAA hz.2 u
  change (1 - N.epsilon) * N.scale ^ 2 * X ≤
      g.inner (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u) ∧
      g.inner (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u) ≤
      (1 + N.epsilon) * N.scale ^ 2 * X at d7
  rw [hmap, cmk] at d7
  have aMg := P.bAA hz'.2 (0, 1)
  rw [hunit, mul_one, mul_one] at aMg
  change (1 - P.epsilon) * P.scale ^ 2 ≤ g.inner (P.cO z') w w ∧
    g.inner (P.cO z') w w ≤ (1 + P.epsilon) * P.scale ^ 2 at aMg
  rw [fhO] at aMg
  have cIy := N.jXH D hN z hz u
  rw [hmap, cmk] at cIy
  have pWN := P.jXH D hP z' hz' (0, 1)
  rw [hunit, fhO] at pWN
  have b59 : (9 / 25 : ℝ) * X - (1 / 2 : ℝ) * u.2 ^ 2 ≤ D.e4 x w w := by
    have h := (abs_le.mp cIy).1
    change -(7 / 50 * X) ≤ D.e4 x w w - 1 / 2 * (X - u.2 ^ 2) at h
    linarith
  have b1x : D.e4 x w w ≤ 7 / 50 := by
    have h := (abs_le.mp pWN).2
    change D.e4 x w w - 1 / 2 * (1 - (1 : ℝ) ^ 2) ≤ 7 / 50 * 1 at h
    norm_num at h
    exact h
  exact ydf (sq_pos_of_pos N.iO) (sq_pos_of_pos P.iO)
    hN hP (P.jXG N hP hN hx.2 hx.1)
    (N.jXG P hN hP hx.1 hx.2) hZ
    d7.1 d7.2 aMg.1 aMg.2 b59 b1x
theorem yc8
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200) (hP : P.epsilon ≤ 1 / 200)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹)
    (hx : P.cO (q, s) ∈ N.carrier) :
    (1 / 4 : ℝ) ≤ |deriv (fun t => (N.dD (P.cO (q, t))).2) s| ∧
      |deriv (fun t => (N.dD (P.cO (q, t))).2) s| ≤ (3 / 2 : ℝ) := by
  have hz : (q, s) ∈ P.acG := ⟨mem_univ _, hs⟩
  have h := N.ydg P hN hP ⟨hx, P.acj hz⟩
  rw [P.aib hz] at h
  rw [(N.pfu P q hs hx).deriv]
  exact h
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle NNReal
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem yc7
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200) (hP : P.epsilon ≤ 1 / 200)
    {a : ℝ} (ha : a ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹)
    (hmem : ∀ q : aZ, P.cO (q, a) ∈ N.carrier)
    (q r : aZ) :
    |(N.dD (P.cO (q, a))).2 -
      (N.dD (P.cO (r, a))).2| ≤ 9 := by
  let f : aZ → ℝ := fun p => (N.dD (P.cO (p, a))).2
  have jU (p : aZ) :=
    P.acz.contMDiffAt
      (P.aJf.mem_nhds
        (show (p, a) ∈ P.acG from ⟨mem_univ _, ha⟩))
  have hinv (p : aZ) := N.afX.contMDiffAt
    (N.rO.mem_nhds (hmem p))
  have hf : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ f := by
    intro p
    exact contMDiffAt_snd.comp p ((hinv p).comp p
      ((jU p).comp p (contMDiffAt_id.prodMk contMDiffAt_const)))
  have hbound (p : aZ) (v : Qg (𝓡 2) p) :
      |mvfderiv (𝓡 2) f p v| ≤ (21 / 10 : ℝ) * (ady 2).cV p v := by
    let x := P.cO (p, a)
    let z := N.dD x
    let w := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.cO (p, a) (v, 0)
    let u := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x w
    let X := ada 0 z u u
    let Y := (ady 2).inner p v v
    have hderiv : mvfderiv (𝓡 2) f p v = u.2 := by
      have hpair := (hasMFDerivAt_id (I := 𝓡 2) p).prodMk
        (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) a p)
      have hh := (hinv p).mdifferentiableAt (by simp)
      have hm := (jU p).mdifferentiableAt (by simp)
      have hcomp := hh.hasMFDerivAt.comp p (hm.hasMFDerivAt.comp p hpair)
      have hsnd := (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))
        (N.dD x)).comp p hcomp
      exact congrArg (fun L => L v) hsnd.mfderiv
    have hY : 0 ≤ Y := by
      by_cases hv : v = 0
      · simp [Y, hv]
      · exact ((ady 2).pos p v hv).le
    have hZ : u.2 ^ 2 ≤ X := by
      have dAn : 0 ≤ inner ℝ
          (mfderiv (𝓡 2) (𝓡 3) (fun y : aZ => y.1) z.1 u.1)
          (mfderiv (𝓡 2) (𝓡 3) (fun y : aZ => y.1) z.1 u.1) :=
        real_inner_self_nonneg
      dsimp [X, ada]
      nlinarith
    have hX : 0 ≤ X := (sq_nonneg u.2).trans hZ
    have hmap := N.c1h (hmem p) w
    have hz := N.aa3 x (hmem p)
    have nW := (N.bAA hz.2 u).1
    change (1 - N.epsilon) * N.scale ^ 2 * X ≤
      g.inner (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u) at nW
    rw [hmap, N.aif (hmem p)] at nW
    have tW := (P.bAA (z := (p, a)) ha (v, 0)).2
    have aPC : ada 0 (p, a) (v, 0) (v, 0) = 2 * Y := by
      simp only [Y, ada, buU,
        RiemannianMetric.a8E, sub_zero, mul_one, zero_mul, add_zero]
    change g.inner x w w ≤ (1 + P.epsilon) * P.scale ^ 2 *
      ada 0 (p, a) (v, 0) (v, 0) at tW
    rw [aPC] at tW
    have hlo : (199 / 200 : ℝ) * N.scale ^ 2 * X ≤ g.inner x w w := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hN) (mul_nonneg (sq_nonneg N.scale) hX)]
    have hhi : g.inner x w w ≤ (201 / 100 : ℝ) * P.scale ^ 2 * Y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hP) (mul_nonneg (sq_nonneg P.scale) hY)]
    have eqC := N.jXG P hN hP (hmem p)
      (P.acj ⟨mem_univ _, ha⟩)
    have hXY : X ≤ (41 / 10 : ℝ) * Y := by
      have hs : 0 < N.scale ^ 2 := sq_pos_of_pos N.iO
      have oWb := mul_le_mul_of_nonneg_right eqC hY
      nlinarith
    rw [hderiv]
    change |u.2| ≤ (21 / 10 : ℝ) * Real.sqrt Y
    nlinarith [sq_abs u.2, Real.sq_sqrt hY, Real.sqrt_nonneg Y, abs_nonneg u.2]
  let : PreconnectedSpace (ajl 2) := inferInstanceAs (PreconnectedSpace aZ)
  have hdist := (ady 2).dyE
    (hf.of_le (by simp)) (K := (21 / 10 : ℝ≥0)) (by norm_num) hbound q r
  have hpi : ((ady 2).edist q r).toReal ≤ Real.pi := by
    rw [cGd (by norm_num), ENNReal.toReal_ofReal
      (Real.arccos_nonneg _)]
    exact Real.arccos_le_pi _
  change |f q - f r| ≤ 9
  norm_num only [NNReal.coe_div, NNReal.coe_ofNat] at hdist
  linarith [Real.pi_le_four]
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem yce :
    ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ 1 / 200 → B.epsilon ≤ 1 / 200 →
        ∀ s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹,
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∃ (r : ℝ) (D : Qn CylModel CylModel
            e8 e8 ∞),
          0 < r ∧ (∀ p : e8, (D p).2 = p.2) ∧
          ∀ t : ℝ, |t| < r →
            s + t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ ∧
            (∀ q : aZ, B.cO (q, s + t) ∈ A.carrier) ∧
            ∀ q : aZ,
              (D (q, t)).1 = (A.dD (B.cO (q, s + t))).1 := by
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc
  obtain ⟨R, hR, ad6⟩ := A.lr7 B hs hc
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : 2 * r < R := by dsimp [r]; linarith
  let b : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  let σ : ℝ → ℝ := fun t => s + t * b t
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.add (contDiff_id.mul b.contDiff)
  have bCU (t : ℝ) (ht : |t| < r) : σ t = s + t := by
    have hb : b t = 1 := b.one_of_mem_closedBall
      (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht.le)
    simp only [σ, hb, mul_one]
  have aWY (t : ℝ) : |t * b t| < R := by
    by_cases ht : |t| < 2 * r
    · have hle : |t * b t| ≤ |t| := by
        rw [abs_mul, abs_of_nonneg b.nonneg]
        nlinarith [b.le_one (x := t), abs_nonneg t]
      exact hle.trans_lt (ht.trans hrR)
    · have hb : b t = 0 := b.zero_of_le_dist
        (by simpa [Real.dist_eq] using le_of_not_gt ht)
      simpa only [hb, mul_zero, abs_zero] using hR
  have hbound (t : ℝ) : σ t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
    obtain ⟨q⟩ := (inferInstance : Nonempty aZ)
    exact (ad6 q (t * b t) (aWY t)).1
  have aor (t : ℝ) (q : aZ) : B.cO (q, σ t) ∈ A.carrier :=
    (ad6 q (t * b t) (aWY t)).2
  choose f hf using fun t => pWo A B hA hB (hbound t) (aor t)
  have bMa : Qm CylModel (𝓡 2) ∞
      (fun p : e8 => f p.2 p.1) := by
    have heq : (fun p : e8 => f p.2 p.1) =
        fun p => (A.dD (B.cO (p.1, σ p.2))).1 :=
      funext fun p => hf p.2 p.1
    rw [heq]
    have jU : Qm CylModel CylModel ∞
        (fun p : e8 => A.dD
          (B.cO (p.1, σ p.2))) := by
      intro p
      apply (A.afX.contMDiffAt
        (A.rO.mem_nhds (aor p.2 p.1))).comp p
      apply (B.acz.contMDiffAt
        (B.aJf.mem_nhds ⟨mem_univ _, hbound p.2⟩)).comp p
      exact (contMDiff_fst.prodMk (hσ.contMDiff.comp contMDiff_snd)).contMDiffAt
    exact contMDiff_fst.comp jU
  obtain ⟨D, hD⟩ := aOB.igO f bMa
  refine ⟨r, D, hr, ?_, ?_⟩
  · intro p
    rw [hD]
  · intro t ht
    refine ⟨bCU t ht ▸ hbound t, ?_, ?_⟩
    · intro q
      simpa only [bCU t ht] using aor t q
    · intro q
      rw [hD]
      simpa only [bCU t ht] using hf t q
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem gJT
    (A B : d9 g) (hA : A.epsilon ≤ 1 / 200) (hB : B.epsilon ≤ 1 / 200)
    {s : ℝ} (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (hc : ∀ q : aZ, B.cO (q, s) ∈ A.carrier) :
    ∃ h : aZ → ℝ,
      Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ q, h q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹) ∧
      range (fun q : aZ => B.cO (q, s)) =
        range (fun q : aZ => A.cO (q, h q)) ∧
      at2 A.carrier A.lK
        (range (fun q : aZ => B.cO (q, s))) := by
  obtain ⟨e, he⟩ := A.pWo B hA hB hs hc
  let h : aZ → ℝ :=
    fun q => (A.dD (B.cO (e.symm q, s))).2
  have hh : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ h := by
    have jU : Qm (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q => A.dD (B.cO (e.symm q, s))) := by
      intro q
      exact (A.afX.contMDiffAt
        (A.rO.mem_nhds (hc (e.symm q)))).comp q
        ((B.dRR hs).comp e.symm.contMDiff q)
    exact contMDiff_snd.comp jU
  have hdom (q : aZ) : h q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ :=
    (A.aa3 _ (hc (e.symm q))).2
  have r7 (q : aZ) :
      A.cO (q, h q) = B.cO (e.symm q, s) := by
    have jU : (q, h q) = A.dD (B.cO (e.symm q, s)) := by
      refine Prod.ext ?_ (show h q = _ from rfl)
      rw [← he, e.apply_symm_apply]
    rw [jU, A.aif (hc (e.symm q))]
  have hrange : range (fun q : aZ => B.cO (q, s)) =
      range (fun q : aZ => A.cO (q, h q)) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨e q, by simpa only [e.symm_apply_apply] using r7 (e q)⟩
    · rintro ⟨q, rfl⟩
      exact ⟨e.symm q, (r7 q).symm⟩
  refine ⟨h, hh, hdom, hrange, ?_⟩
  have hzero (q : aZ) : (0 : ℝ) ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr A.epsilon_pos), inv_pos.mpr A.epsilon_pos⟩
  have bvO := A.fhK (fun _ => 0) h contMDiff_const hh hzero hdom
  rwa [A.bkT, ← hrange] at bvO
theorem jXy
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200) (hP : P.epsilon ≤ 1 / 200)
    {a : ℝ} (ha : a ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹)
    (hmem : ∀ q : aZ, P.cO (q, a) ∈ N.carrier) :
    ∃ (D : Qn (𝓡 3) (𝓡 3) M M ∞) (K : Set M),
      Qk K ∧ K ⊆ N.carrier ∪ P.carrier ∧
      (∀ x, x ∉ K → D x = x) ∧ D '' P.lK = N.lK := by
  obtain ⟨h, hh, hdom, sO, _⟩ := N.gJT P hN hP ha hmem
  obtain ⟨DN, KN, hKN, l4N, l4O, _, l4P⟩ :=
    N.fn7 h hh hdom
  obtain ⟨DP, KP, hKP, l4Q, l4R, _, l4S⟩ :=
    P.fn7 (fun _ => a) contMDiff_const (fun _ => ha)
  refine ⟨DP.trans DN.symm, KN ∪ KP, hKN.union hKP,
    union_subset_union l4N l4Q, ?_, ?_⟩
  · intro x hx
    change DN.symm (DP x) = x
    rw [l4R x (fun h => hx (Or.inr h))]
    have hfix := l4O x (fun h => hx (Or.inl h))
    exact (congrArg DN.symm hfix).symm.trans (DN.symm_apply_apply x)
  · change (DN.symm ∘ DP) '' P.lK = N.lK
    rw [image_comp, l4S, sO, ← l4P]
    exact DN.toEquiv.symm_image_image _
theorem pV9
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200) (hP : P.epsilon ≤ 1 / 200)
    (hcenter : N.center ∈ P.carrier) :
    ∃ (D : Qn (𝓡 3) (𝓡 3) M M ∞) (K : Set M),
      Qk K ∧ K ⊆ N.carrier ∪ P.carrier ∧
      (∀ x, x ∉ K → D x = x) ∧ D '' P.lK = N.lK := by
  exact N.jXy P hN hP
    (P.aa3 N.center hcenter).2
    (P.l7D N hP hN hcenter)
end PoincareMT.d9
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aGO
open alE.Terminal.Gluing
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
include B in
theorem yhz (P : eyc.{u})
    {ι : Type u} [Fintype ι]
    (J : ι → aPV F.aj5 (N.limit.extension.extended.metric T))
    (R : ∀ i, aCQ F.n5 (J i))
    (cuts : ∀ i, bk1 (J i).b9)
    (ach : Pairwise (fun i j => Disjoint (J i).b9.carrier (J j).b9.carrier))
    (cuC : Pairwise (fun i j => Disjoint (cuts i).tail (cuts j).tail))
    (hcenter : ∀ i, (J i).b9.center ∈
      boZ (N.limit.extension.extended.connection T) I.rho)
    (l8W : ∀ i, Disjoint (cuts i).tail
      {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2})
    (l8X : ∀ i, Disjoint (J i).b9.lK
      {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2})
    (hcover : ∀ K : aRs N.limit.extension,
      (K.component ∩ {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2}).Nonempty →
      ∀ e : av6 K, ∃ i n, Subtype.val '' e.tail n ⊆ (cuts i).tail)
    (htime : ∀ i, (J i).time = T)
    (hdelta : ∀ i, (J i).b9.epsilon = F.parameters.delta T)
    (jg : ∀ i, (J i).b9.scale = F.parameters.h T)
    (dFJ : I.bjz.Nonempty)
    (ν : ι → aIR N.limit.extension (F.parameters.delta T))
    (iAX : ∀ i, (J i).b9 = (ν i).atU
      ((hdelta i) ▸ (J i).b9.aiJ)) :
    Nonempty (cKg I) := by
  let D := N.limit.extension.extended.connection T
  let U := dVl D I.rho J cuts
  have lP : {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2} ⊆ U := by
    have ahw : ∀ i, Disjoint (cuts i).tail {x | D.aF x ≤ I.rho⁻¹ ^ 2} := by
      simpa only [N.limit.bcI] using l8W
    have cOi : ∀ i, Disjoint (J i).b9.lK
        {x | D.aF x ≤ I.rho⁻¹ ^ 2} := by
      simpa only [N.limit.bcI] using l8X
    simpa only [N.limit.bcI] using
      ygl D I.rho J cuts ahw cOi
  have hU : Nonempty U := by
    obtain ⟨x, hx⟩ := B.pXh.mp dFJ
    exact ⟨⟨x, lP hx⟩⟩
  have hd : Pairwise (fun i j => Disjoint
      ((J i).aAn : Set (N.limit.extension.extended.slice T).carrier)
      (J j).aAn) := by
    intro i j hij
    exact (ach hij).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
  let σ := I.l8U H.reference.kQ H.reference.ag9
  exact B.yhA P σ
    (I.ygV H.reference.kQ H.reference.ag9)
    J R U hU hd (ygi D I.rho J cuts) ach
    (pX1 D I.rho J cuts ach cuC hcenter)
    (ygj D I.rho J cuts)
    (N.limit.yec I.rho J cuts hcover)
    lP htime hdelta jg cuts
    (ygk D I.rho J cuts ach cuC hcenter R)
    dFJ ν iAX
end PoincareMT.aGO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
private theorem xVo
    {F : uO.{u}} {C : l5.{u}}
    {origin q T L a : ℝ} {U W : Set C.carrier} {ι : Type*}
    (e : abI F C origin q (Icc (-T) 0) W)
    (hU : IsOpen U) (hW : IsOpen W) (hne : U.Nonempty)
    (hcompact : Qk (closure U)) (hKW : closure U ⊆ W)
    (hL : L ≤ -T) (ha : -T < a) (ha0 : a ≤ 0)
    (V : ι → Set C.carrier)
    (d : ∀ i, abI F C origin q (Icc L a) (V i))
    (hV : ∀ i, IsOpen (V i))
    (hcover : ∀ x ∈ closure U, ∃ i, x ∈ V i)
    (axB : ∀ i x, x ∈ V i →
      (d i).aaF a ⟨hL.trans ha.le, le_rfl⟩ x =
        e.aaF a ⟨ha.le, ha0⟩ x) :
    ∃ g : abI F C origin q (Icc L 0) U,
      (∀ s (hs : s ∈ Icc (-T) 0) x, x ∈ U →
        g.aaF s ⟨hL.trans hs.1, hs.2⟩ x = e.aaF s hs x) ∧
      (∀ s (hs : s ∈ Icc L 0) (hsa : s ≤ a), ∀ x, x ∈ U →
        ∃ i, x ∈ V i ∧ g.aaF s hs x = (d i).aaF s ⟨hs.1, hsa⟩ x) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let K := closure U
  let pick : K → ι := fun x => Classical.choose (hcover x.1 x.2)
  have bmn (x : K) : x.1 ∈ V (pick x) := Classical.choose_spec (hcover x.1 x.2)
  let retain : C.carrier → K := fun x =>
    if hx : x ∈ K then ⟨x, hx⟩ else ⟨x₀, subset_closure hx₀⟩
  have alI {x : C.carrier} (hx : x ∈ K) : (retain x).1 = x := by
    simp only [retain, dif_pos hx]
  let f : ∀ s, s ∈ Icc L 0 → C.carrier → (F.slice (origin + s / q)).carrier :=
    fun s hs x => if hsa : s ≤ a then
      (d (pick (retain x))).forward s ⟨hs.1, hsa⟩ (retain x).1
    else e.forward s ⟨ha.le.trans (le_of_lt (lt_of_not_ge hsa)), hs.2⟩ x
  have cnT (i : ι) (s : ℝ) (hs : s ∈ Icc L a) {x : C.carrier}
      (hx : x ∈ K) (hxi : x ∈ V i) :
      f s ⟨hs.1, hs.2.trans ha0⟩ x = (d i).forward s hs x := by
    have hxj : x ∈ V (pick (retain x)) := by
      simpa only [retain, dif_pos hx] using bmn (⟨x, hx⟩ : K)
    have heq := iyL (d (pick (retain x))) (d i)
      ordConnected_Icc hxj hxi (s := a) ⟨hL.trans ha.le, le_rfl⟩
      ((axB _ x hxj).trans (axB i x hxi).symm) s hs
    dsimp only [f]
    rw [dif_pos hs.2, alI hx]
    exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  have b0H (s : ℝ) (hs : s ∈ Icc (-T) 0) {x : C.carrier} (hx : x ∈ K) :
      f s ⟨hL.trans hs.1, hs.2⟩ x = e.forward s hs x := by
    by_cases hsa : s ≤ a
    · let i := pick (retain x)
      have hxi : x ∈ V i := by
        simpa only [i, retain, dif_pos hx] using bmn (⟨x, hx⟩ : K)
      rw [cnT i s ⟨hL.trans hs.1, hsa⟩ hx hxi]
      exact eq_of_heq (Sigma.mk.inj_iff.mp
        (jVZ (d i) e ordConnected_Icc ordConnected_Icc
          hxi (hKW hx) (s := a) ⟨hL.trans ha.le, le_rfl⟩ ⟨ha.le, ha0⟩
          (axB i x hxi) s ⟨hL.trans hs.1, hsa⟩ hs)).2
    · simp only [f, dif_neg hsa]
  have hinj (s : ℝ) (hs : s ∈ Icc L 0) : InjOn (f s hs) K := by
    intro x hx y hy hxy
    by_cases hsa : s ≤ a
    · let i := pick (retain x)
      let j := pick (retain y)
      have hxi : x ∈ V i := by
        simpa only [i, retain, dif_pos hx] using bmn (⟨x, hx⟩ : K)
      have hyj : y ∈ V j := by
        simpa only [j, retain, dif_pos hy] using bmn (⟨y, hy⟩ : K)
      rw [cnT i s ⟨hs.1, hsa⟩ hx hxi,
        cnT j s ⟨hs.1, hsa⟩ hy hyj] at hxy
      have heq := iyL (d i) (d j) ordConnected_Icc
        hxi hyj (s := s) ⟨hs.1, hsa⟩
        (congrArg (fun z => (⟨origin + s / q, z⟩ : F.point)) hxy)
        a ⟨hL.trans ha.le, le_rfl⟩
      rw [axB i x hxi, axB j y hyj] at heq
      have hsp : e.forward a ⟨ha.le, ha0⟩ x = e.forward a ⟨ha.le, ha0⟩ y :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      simpa only [e.tA _ _ (hKW hx), e.tA _ _ (hKW hy)] using
        congrArg (e.inverse a ⟨ha.le, ha0⟩) hsp
    · have hso : s ∈ Icc (-T) 0 := ⟨ha.le.trans (le_of_lt (lt_of_not_ge hsa)), hs.2⟩
      rw [b0H s hso hx, b0H s hso hy] at hxy
      simpa only [e.tA _ _ (hKW hx), e.tA _ _ (hKW hy)] using
        congrArg (e.inverse s hso) hxy
  let G : Icc L 0 × K → F.point := fun p => ⟨origin + p.1.1 / q, f p.1.1 p.1.2 p.2.1⟩
  have bqU : Function.Injective G := by
    rintro ⟨s, x⟩ ⟨t, y⟩ hst
    have hc : s.1 = t.1 := by
      have ht := congrArg Sigma.fst hst
      change origin + s.1 / q = origin + t.1 / q at ht
      exact (div_left_inj' e.iO.ne').mp (add_left_cancel ht)
    have hsub : s = t := Subtype.ext hc
    subst t
    have hsp : f s.1 s.2 x.1 = f s.1 s.2 y.1 :=
      eq_of_heq (Sigma.mk.inj_iff.mp hst).2
    exact Prod.ext rfl (Subtype.ext (hinj s.1 s.2 x.2 y.2 hsp))
  have bZ8 : Ql G := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hpa : p.1.1 < a
    · obtain ⟨i, hpi⟩ := hcover p.2.1 p.2.2
      let O : Set (Icc L 0 × K) := {z | z.1.1 < a ∧ z.2.1 ∈ V i}
      have hO : IsOpen O :=
        (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
          ((hV i).preimage (continuous_subtype_val.comp continuous_snd))
      let H : O → Icc L a × V i := fun z =>
        (⟨z.1.1.1, z.1.1.2.1, z.2.1.le⟩, ⟨z.1.2.1, z.2.2⟩)
      have hH : Ql H :=
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
          (fun z => ⟨z.1.1.2.1, z.2.1.le⟩)).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
          (fun z => z.2.2))
      have hcont : Ql (fun z : O => G z.1) := by
        convert (d i).embedding.continuous.comp hH using 1
        funext z
        exact congrArg (fun w => (⟨origin + z.1.1.1 / q, w⟩ : F.point))
          (cnT i z.1.1.1 ⟨z.1.1.2.1, z.2.1.le⟩ z.1.2.2 z.2.2)
      exact (continuousOn_iff_continuous_domRestrict.mpr hcont).continuousAt
        (hO.mem_nhds ⟨hpa, hpi⟩)
    · have hpo : -T < p.1.1 := ha.trans_le (le_of_not_gt hpa)
      let O : Set (Icc L 0 × K) := {z | -T < z.1.1}
      have hO : IsOpen O := isOpen_lt continuous_const
        (continuous_subtype_val.comp continuous_fst)
      let H : O → Icc (-T) 0 × W := fun z =>
        (⟨z.1.1.1, z.2.le, z.1.1.2.2⟩, ⟨z.1.2.1, hKW z.1.2.2⟩)
      have hH : Ql H :=
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
          (fun z => ⟨z.2.le, z.1.1.2.2⟩)).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
          (fun z => hKW z.1.2.2))
      have hcont : Ql (fun z : O => G z.1) := by
        convert e.embedding.continuous.comp hH using 1
        funext z
        exact congrArg (fun w => (⟨origin + z.1.1.1 / q, w⟩ : F.point))
          (b0H z.1.1.1 ⟨z.2.le, z.1.1.2.2⟩ z.1.2.2)
      exact (continuousOn_iff_continuous_domRestrict.mpr hcont).continuousAt (hO.mem_nhds hpo)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  have : CompactSpace (Icc L 0) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : T2Space F.point := F.dni
  have l3E : Topology.IsEmbedding G := (bZ8.isClosedEmbedding bqU).isEmbedding
  have buX (s : ℝ) (hs : s ∈ Icc L 0) : Qi (𝓡 3) (𝓡 3) ∞ (f s hs) U := by
    intro x hx
    by_cases hsa : s ≤ a
    · obtain ⟨i, hxi⟩ := hcover x (subset_closure hx)
      apply ContMDiffAt.contMDiffWithinAt
      apply ((d i).aa6 s ⟨hs.1, hsa⟩).contMDiffAt (hV i |>.mem_nhds hxi)
        |>.congr_of_eventuallyEq
      filter_upwards [(hU.inter (hV i)).mem_nhds ⟨hx, hxi⟩] with y hy
      exact cnT i s ⟨hs.1, hsa⟩ (subset_closure hy.1) hy.2
    · have hso : s ∈ Icc (-T) 0 := ⟨ha.le.trans (le_of_lt (lt_of_not_ge hsa)), hs.2⟩
      apply ContMDiffAt.contMDiffWithinAt
      apply (e.aa6 s hso).contMDiffAt
        (hW.mem_nhds (hKW (subset_closure hx))) |>.congr_of_eventuallyEq
      filter_upwards [hU.mem_nhds hx] with y hy
      exact b0H s hso (subset_closure hy)
  let inv : ∀ s, s ∈ Icc L 0 → (F.slice (origin + s / q)).carrier → C.carrier :=
    fun s hs y => if hy : y ∈ f s hs '' U then Classical.choose hy else x₀
  have hleft (s : ℝ) (hs : s ∈ Icc L 0) : LeftInvOn (inv s hs) (f s hs) U := by
    intro x hx
    have hi : f s hs x ∈ f s hs '' U := mem_image_of_mem _ hx
    simp only [inv, dif_pos hi]
    exact hinj s hs (subset_closure (Classical.choose_spec hi).1) (subset_closure hx)
      (Classical.choose_spec hi).2
  have hright (s : ℝ) (hs : s ∈ Icc L 0) : LeftInvOn (f s hs) (inv s hs) (f s hs '' U) := by
    intro y hy
    simp only [inv, dif_pos hy]
    exact (Classical.choose_spec hy).2
  have cGy (s : ℝ) (hs : s ∈ Icc L 0) :
      Qi (𝓡 3) (𝓡 3) ∞ (inv s hs) (f s hs '' U) := by
    rintro y ⟨x, hx, rfl⟩
    by_cases hsa : s ≤ a
    · obtain ⟨i, hxi⟩ := hcover x (subset_closure hx)
      have hfx := cnT i s ⟨hs.1, hsa⟩ (subset_closure hx) hxi
      have hopen := dU5
        ((d i).restrict Subset.rfl inter_subset_right) (hU.inter (hV i)) s ⟨hs.1, hsa⟩
      change IsOpen ((d i).forward s ⟨hs.1, hsa⟩ '' (U ∩ V i)) at hopen
      have hmem : f s hs x ∈ (d i).forward s ⟨hs.1, hsa⟩ '' (U ∩ V i) :=
        ⟨x, ⟨hx, hxi⟩, hfx.symm⟩
      have oL := dU5 (d i) (hV i) s ⟨hs.1, hsa⟩
      have iyM : f s hs x ∈ (d i).forward s ⟨hs.1, hsa⟩ '' V i :=
        ⟨x, hxi, hfx.symm⟩
      apply ContMDiffAt.contMDiffWithinAt
      apply ((d i).yF s ⟨hs.1, hsa⟩).contMDiffAt (oL.mem_nhds iyM)
        |>.congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hmem] with z hz
      rcases hz with ⟨w, hw, rfl⟩
      rw [← cnT i s ⟨hs.1, hsa⟩ (subset_closure hw.1) hw.2, hleft s hs hw.1]
      rw [cnT i s ⟨hs.1, hsa⟩ (subset_closure hw.1) hw.2]
      exact ((d i).tA s ⟨hs.1, hsa⟩ hw.2).symm
    · have hso : s ∈ Icc (-T) 0 := ⟨ha.le.trans (le_of_lt (lt_of_not_ge hsa)), hs.2⟩
      have hUW : U ⊆ W := fun _ hz => hKW (subset_closure hz)
      have hopen := dU5 (e.restrict Subset.rfl hUW) hU s hso
      change IsOpen (e.forward s hso '' U) at hopen
      have hmem : f s hs x ∈ e.forward s hso '' U := ⟨x, hx, (b0H s hso (subset_closure hx)).symm⟩
      have oL := dU5 e hW s hso
      have iyM : f s hs x ∈ e.forward s hso '' W :=
        ⟨x, hUW hx, (b0H s hso (subset_closure hx)).symm⟩
      apply ContMDiffAt.contMDiffWithinAt
      apply (e.yF s hso).contMDiffAt (oL.mem_nhds iyM)
        |>.congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hmem] with z hz
      rcases hz with ⟨w, hw, rfl⟩
      rw [← b0H s hso (subset_closure hw), hleft s hs hw]
      rw [b0H s hso (subset_closure hw)]
      exact (e.tA s hso (hUW hw)).symm
  have crn (s : ℝ) (hs : s ∈ Icc L 0) (x : C.carrier) (hx : x ∈ U) :
      ∃ b, ∃ y : (F.box b).carrier.carrier, ∃ delta : ℝ, 0 < delta ∧
        ∀ s' (hs' : s' ∈ Icc L 0), |s' - s| < delta →
          ∃ hb : origin + s' / q ∈ (F.box b).interval,
            f s' hs' x = (F.box b).forward (origin + s' / q) hb y := by
    by_cases hsa : s < a
    · obtain ⟨i, hxi⟩ := hcover x (subset_closure hx)
      obtain ⟨b, y, delta, hdelta, hv⟩ := (d i).aAZ s ⟨hs.1, hsa.le⟩ x hxi
      refine ⟨b, y, min delta (a - s), lt_min hdelta (sub_pos.mpr hsa), ?_⟩
      intro s' hs' iJ
      have hna := (lt_min_iff.mp iJ).2
      have hsa' : s' ≤ a := by have := (abs_lt.mp hna).2; linarith
      obtain ⟨hb, atC⟩ := hv s' ⟨hs'.1, hsa'⟩ ((lt_min_iff.mp iJ).1)
      exact ⟨hb, (cnT i s' ⟨hs'.1, hsa'⟩ (subset_closure hx) hxi).trans atC⟩
    · have hso : -T < s := ha.trans_le (le_of_not_gt hsa)
      obtain ⟨b, y, delta, hdelta, hv⟩ := e.aAZ s ⟨hso.le, hs.2⟩ x
        (hKW (subset_closure hx))
      refine ⟨b, y, min delta (s + T), lt_min hdelta (by linarith), ?_⟩
      intro s' hs' iJ
      have hna := (lt_min_iff.mp iJ).2
      have pQs : -T ≤ s' := by have := (abs_lt.mp hna).1; linarith
      obtain ⟨hb, atC⟩ := hv s' ⟨pQs, hs'.2⟩ ((lt_min_iff.mp iJ).1)
      exact ⟨hb, (b0H s' ⟨pQs, hs'.2⟩ (subset_closure hx)).trans atC⟩
  let g : abI F C origin q (Icc L 0) U := {
    iO := e.iO
    forward := f
    inverse := inv
    aa6 := buX
    yF := cGy
    tA := hleft
    z7 := hright
    embedding := l3E.comp
      (Topology.IsEmbedding.id.prodMap (Topology.IsEmbedding.inclusion subset_closure))
    aAZ := crn }
  refine ⟨g, ?_, ?_⟩
  · intro s hs x hx
    exact congrArg (fun z => (⟨origin + s / q, z⟩ : F.point))
      (b0H s hs (subset_closure hx))
  · intro s hs hsa x hx
    obtain ⟨i, hxi⟩ := hcover x (subset_closure hx)
    exact ⟨i, hxi, congrArg (fun z => (⟨origin + s / q, z⟩ : F.point))
      (cnT i s ⟨hs.1, hsa⟩ (subset_closure hx) hxi)⟩
theorem xUR
    (jo : kD.{u}) :
    ∃ atS K : ℝ, 0 < atS ∧ atS ≤ 1 / 200 ∧ 0 < K ∧
      ∀ {M B c : ℝ}, 0 < M → 0 ≤ B → K * M ≤ B →
        0 < c → c ≤ 1 / (4 * M) →
      ∀ {F : uO.{u}} {C : l5.{u}}
        {origin q T a : ℝ} {U W : Set C.carrier},
      ∀ (e : abI F C origin q (Icc (-T) 0) W),
        IsOpen U → IsOpen W → U.Nonempty → Qk (closure U) → closure U ⊆ W →
      ∀ (hTc : c ≤ T) (ha : -T < a) (hac : a ≤ -T + c),
        (∀ s hs x, x ∈ W → F.scalar (e.aaF s hs x) ≤ M * q) →
        (∀ s hs x, x ∈ W → |F.aPX (e.aaF s hs x)| ≤ B * q) →
        (∀ x ∈ closure U, ∃ epsilon, epsilon ≤ atS ∧
          ∃ N : zS F (origin + a / q) epsilon,
            N.center = e.forward a ⟨ha.le, by linarith⟩ x) →
        ∃ g : abI F C origin q (Icc (-(T + c)) 0) U,
          (∀ s (hs : s ∈ Icc (-T) 0) x, x ∈ U →
            g.aaF s ⟨by linarith [hs.1], hs.2⟩ x = e.aaF s hs x) ∧
          (∀ s hs x, x ∈ U → F.scalar (g.aaF s hs x) ≤ M * q) ∧
          (∀ s hs x, x ∈ U → |F.aPX (g.aaF s hs x)| ≤ B * q) := by
  obtain ⟨aLY, K, aja, a2H, hK, acn⟩ :=
    pQq.{u}
  obtain ⟨avU, aAO, _hSsmall, l3F⟩ :=
    pP9 jo
  refine ⟨min aLY avU, K, lt_min aja aAO,
    (min_le_left _ _).trans a2H, hK, ?_⟩
  intro M B c hM _hB hKM hc hcM F C origin q T a U W e hU hW hne hcompact hKW
    hTc ha hac hscalar kq ach
  have ha0 : a ≤ 0 := by linarith
  have bjy : a ∈ Icc (-T) 0 := ⟨ha.le, ha0⟩
  choose epsilon hepsilon N hcenter using fun x : closure U => ach x.1 x.2
  let V : closure U → Set C.carrier := fun i => W ∩ (e.forward a bjy) ⁻¹' (N i).carrier
  have hV (i : closure U) : IsOpen (V i) :=
    (e.aa6 a bjy).continuousOn.isOpen_inter_preimage hW (N i).rO
  have hcover : ∀ x ∈ closure U, ∃ i, x ∈ V i := by
    intro x hx
    refine ⟨⟨x, hx⟩, hKW hx, ?_⟩
    change e.forward a bjy x ∈ (N ⟨x, hx⟩).carrier
    rw [← hcenter ⟨x, hx⟩]
    exact (N ⟨x, hx⟩).abQ (N ⟨x, hx⟩).aay
  have b2d (i : closure U) : (N i).scale⁻¹ ^ 2 ≤ M * q := by
    have jg : (N i).scale =
        (Real.sqrt ((F.connection (origin + a / q)).aF (N i).center))⁻¹ := by
      rw [(N i).bII, neg_div, Real.rpow_neg (N i).aiy.le,
        Real.sqrt_eq_rpow]
    rw [jg, inv_inv, Real.sq_sqrt (N i).aiy.le, hcenter i]
    exact hscalar a bjy i.1 (hKW i.2)
  have baO (i : closure U) : ∀ s ∈ Icc (-(T + c)) a,
      (s - a) * ((N i).scale⁻¹ ^ 2) / q ∈ Ioc (-1) 0 := by
    intro s hs
    have hRi : 0 < (N i).scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (N i).iO)
    have jVW : c * (4 * M) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4 * M)).mp hcM
    have hslope : (a - s) * ((N i).scale⁻¹ ^ 2) ≤ 2 * c * (M * q) := by
      calc
        (a - s) * ((N i).scale⁻¹ ^ 2) ≤ (2 * c) * ((N i).scale⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith [hs.1]) hRi.le
        _ ≤ 2 * c * (M * q) := mul_le_mul_of_nonneg_left (b2d i) (by positivity)
    have kF : 2 * c * (M * q) ≤ q / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right jVW e.iO.le]
    refine ⟨(lt_div_iff₀ e.iO).mpr ?_,
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2)
        hRi.le) e.iO.le⟩
    nlinarith [hslope.trans kF, e.iO]
  let d (i : closure U) : abI F C origin q
      (Icc (-(T + c)) a) (V i) :=
    jVY e hW bjy (N i) (baO i)
  have axB (i : closure U) (x : C.carrier) (hx : x ∈ V i) :
      (d i).aaF a ⟨by linarith, le_rfl⟩ x = e.aaF a bjy x := by
    rw [eVH]
    have hid (r : ℝ) (hr : r ∈ Ioc (-1) 0) (hr0 : r = 0) :
        (N i).alC.aaF r hr (e.forward a bjy x) = e.aaF a bjy x := by
      subst r
      change (N i).alC.aaF 0 hr (e.forward a bjy x) =
        (⟨origin + a / q, e.forward a bjy x⟩ : F.point)
      exact (N i).bWY hr (e.forward a bjy x) hx.2
    exact hid _ _ (by ring)
  obtain ⟨g, bMI, gI0⟩ := xVo e hU hW hne hcompact hKW
    (by linarith : -(T + c) ≤ -T) ha ha0 V d hV hcover axB
  refine ⟨g, bMI, ?_, ?_⟩
  · intro s hs x hx
    by_cases hsa : s ≤ a
    · obtain ⟨i, hxi, hpoint⟩ := gI0 s hs hsa x hx
      rw [hpoint, eVH]
      exact ((l3F (N i) ((hepsilon i).trans (min_le_right _ _))
        (e.forward a bjy x) hxi.2).2.2 _ (baO i s ⟨hs.1, hsa⟩)).trans
        (hscalar a bjy x hxi.1)
    · have hso : s ∈ Icc (-T) 0 := ⟨ha.le.trans (le_of_lt (lt_of_not_ge hsa)), hs.2⟩
      rw [bMI s hso x hx]
      exact hscalar s hso x (hKW (subset_closure hx))
  · intro s hs x hx
    by_cases hsa : s ≤ a
    · obtain ⟨i, hxi, hpoint⟩ := gI0 s hs hsa x hx
      rw [hpoint, eVH]
      calc
        _ ≤ K * ((N i).scale⁻¹ ^ 2) :=
          acn (N i) ((hepsilon i).trans (min_le_left _ _))
            (baO i s ⟨hs.1, hsa⟩) (e.forward a bjy x) hxi.2
        _ ≤ K * (M * q) := mul_le_mul_of_nonneg_left (b2d i) hK.le
        _ = (K * M) * q := (mul_assoc _ _ _).symm
        _ ≤ B * q := mul_le_mul_of_nonneg_right hKM e.iO.le
    · have hso : s ∈ Icc (-T) 0 := ⟨ha.le.trans (le_of_lt (lt_of_not_ge hsa)), hs.2⟩
      rw [bMI s hso x hx]
      exact kq s hso x (hKW (subset_closure hx))
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
private noncomputable def pQD
    (F : uO.{u}) (t q : ℝ) (hq : 0 < q)
    (W : Set (F.slice t).carrier) :
    abI F (F.slice t) t q ({0} : Set ℝ) W := by
  let lB (s : ℝ) (hs : s ∈ ({0} : Set ℝ)) : t + s / q = t := by
    rw [mem_singleton_iff.mp hs]
    simp only [zero_div, add_zero]
  let transport {a b : ℝ} (h : a = b) :
      (F.slice a).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (F.slice b).carrier :=
    h ▸ Diffeomorph.refl (𝓡 3) (F.slice a).carrier ∞
  let e (s : ℝ) (hs : s ∈ ({0} : Set ℝ)) := transport (lB s hs).symm
  have hpoint {a b : ℝ} (h : a = b) (x : (F.slice a).carrier) :
      (⟨b, transport h x⟩ : F.point) = ⟨a, x⟩ := by
    cases h
    rfl
  refine {
    iO := hq
    forward := fun s hs => e s hs
    inverse := fun s hs => (e s hs).symm
    aa6 := fun s hs => (e s hs).contMDiff.contMDiffOn
    yF := fun s hs => (e s hs).symm.contMDiff.contMDiffOn
    tA := fun s hs x _ => (e s hs).left_inv x
    z7 := fun s hs x _ => (e s hs).right_inv x
    embedding := ?_
    aAZ := ?_ }
  · have he := (F.dBs t).comp (Topology.IsEmbedding.subtypeVal (p := W))
    have hh := he.comp (Homeomorph.uniqueProd ↥({0} : Set ℝ) W).isEmbedding
    convert! hh using 1
    funext p
    exact hpoint (lB p.1.1 p.1.2).symm p.2.1
  · intro s hs x _hx
    obtain ⟨b, ht, y, hy⟩ := F.bIK (t + s / q) (e s hs x)
    refine ⟨b, y, 1, zero_lt_one, ?_⟩
    intro s' hs' _hnear
    have hs0 : s' = s := (mem_singleton_iff.mp hs').trans (mem_singleton_iff.mp hs).symm
    cases hs0
    exact ⟨ht, hy.symm⟩
private theorem jV0
    (F : uO.{u}) (t q : ℝ) (hq : 0 < q)
    (W : Set (F.slice t).carrier) (hzero : (0 : ℝ) ∈ ({0} : Set ℝ))
    (x : (F.slice t).carrier) :
    (pQD F t q hq W).aaF 0 hzero x = (⟨t, x⟩ : F.point) := by
  let transport {a b : ℝ} (h : a = b) :
      (F.slice a).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (F.slice b).carrier :=
    h ▸ Diffeomorph.refl (𝓡 3) (F.slice a).carrier ∞
  have hcast {a b : ℝ} (h : a = b) (y : (F.slice a).carrier) :
      (⟨b, transport h y⟩ : F.point) = ⟨a, y⟩ := by
    cases h
    rfl
  exact hcast _ x
private theorem xV5
    {F : uO.{u}} {origin q c : ℝ}
    (hq : 0 < q) (hc : 0 < c) {U : Set (F.slice origin).carrier} {ι : Type*}
    (hU : IsOpen U) (hne : U.Nonempty) (hcompact : Qk (closure U))
    (V : ι → Set (F.slice origin).carrier)
    (d : ∀ i, abI F (F.slice origin) origin q (Icc (-c) 0) (V i))
    (hV : ∀ i, IsOpen (V i)) (hcover : ∀ x ∈ closure U, ∃ i, x ∈ V i)
    (axB : ∀ i x, x ∈ V i →
      (d i).aaF 0 ⟨by linarith, le_rfl⟩ x = (⟨origin, x⟩ : F.point)) :
    ∃ g : abI F (F.slice origin) origin q (Icc (-c) 0) U,
      (∀ hzero x, x ∈ U → g.aaF 0 hzero x = (⟨origin, x⟩ : F.point)) ∧
      (∀ i s hs x, x ∈ U → x ∈ V i → g.aaF s hs x = (d i).aaF s hs x) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let K := closure U
  let pick : K → ι := fun x => Classical.choose (hcover x.1 x.2)
  have bmn (x : K) : x.1 ∈ V (pick x) := Classical.choose_spec (hcover x.1 x.2)
  let retain : (F.slice origin).carrier → K := fun x =>
    if hx : x ∈ K then ⟨x, hx⟩ else ⟨x₀, subset_closure hx₀⟩
  have alI {x : (F.slice origin).carrier} (hx : x ∈ K) : (retain x).1 = x := by
    simp only [retain, dif_pos hx]
  let f : ∀ s, s ∈ Icc (-c) 0 → (F.slice origin).carrier →
      (F.slice (origin + s / q)).carrier :=
    fun s hs x => (d (pick (retain x))).forward s hs (retain x).1
  have cnT (i : ι) (s : ℝ) (hs : s ∈ Icc (-c) 0)
      {x : (F.slice origin).carrier} (hx : x ∈ K) (hxi : x ∈ V i) :
      f s hs x = (d i).forward s hs x := by
    have hxj : x ∈ V (pick (retain x)) := by
      simpa only [retain, dif_pos hx] using bmn (⟨x, hx⟩ : K)
    have heq := iyL (d (pick (retain x))) (d i)
      ordConnected_Icc hxj hxi (s := 0) ⟨by linarith, le_rfl⟩
      ((axB _ x hxj).trans (axB i x hxi).symm) s hs
    dsimp only [f]
    rw [alI hx]
    exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  have hinj (s : ℝ) (hs : s ∈ Icc (-c) 0) : InjOn (f s hs) K := by
    intro x hx y hy hxy
    obtain ⟨i, hxi⟩ := hcover x hx
    obtain ⟨j, hyj⟩ := hcover y hy
    rw [cnT i s hs hx hxi, cnT j s hs hy hyj] at hxy
    have heq := iyL (d i) (d j) ordConnected_Icc
      hxi hyj hs (congrArg (fun z => (⟨origin + s / q, z⟩ : F.point)) hxy)
      0 ⟨by linarith, le_rfl⟩
    rw [axB i x hxi, axB j y hyj] at heq
    exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  let G : Icc (-c) 0 × K → F.point := fun p => ⟨origin + p.1.1 / q, f p.1.1 p.1.2 p.2.1⟩
  have bqU : Function.Injective G := by
    rintro ⟨s, x⟩ ⟨r, y⟩ heq
    have hsr : s.1 = r.1 := by
      have ht := congrArg Sigma.fst heq
      change origin + s.1 / q = origin + r.1 / q at ht
      exact (div_left_inj' hq.ne').mp (add_left_cancel ht)
    have hsub : s = r := Subtype.ext hsr
    subst r
    exact Prod.ext rfl (Subtype.ext (hinj s.1 s.2 x.2 y.2
      (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)))
  have bZ8 : Ql G := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨i, hpi⟩ := hcover p.2.1 p.2.2
    let O : Set (Icc (-c) 0 × K) := {z | z.2.1 ∈ V i}
    have hO : IsOpen O :=
      (hV i).preimage (continuous_subtype_val.comp continuous_snd)
    let H : O → Icc (-c) 0 × V i := fun z => (z.1.1, ⟨z.1.2.1, z.2⟩)
    have hH : Ql H :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
          (fun z => z.2))
    have hcont : Ql (fun z : O => G z.1) := by
      convert (d i).embedding.continuous.comp hH using 1
      funext z
      exact congrArg (fun w => (⟨origin + z.1.1.1 / q, w⟩ : F.point))
        (cnT i z.1.1.1 z.1.1.2 z.1.2.2 z.2)
    exact (continuousOn_iff_continuous_domRestrict.mpr hcont).continuousAt
      (hO.mem_nhds hpi)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  have : CompactSpace (Icc (-c) 0) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : T2Space F.point := F.dni
  have l3E : Topology.IsEmbedding G := (bZ8.isClosedEmbedding bqU).isEmbedding
  have buX (s : ℝ) (hs : s ∈ Icc (-c) 0) : Qi (𝓡 3) (𝓡 3) ∞ (f s hs) U := by
    intro x hx
    obtain ⟨i, hxi⟩ := hcover x (subset_closure hx)
    apply ContMDiffAt.contMDiffWithinAt
    apply ((d i).aa6 s hs).contMDiffAt ((hV i).mem_nhds hxi)
      |>.congr_of_eventuallyEq
    filter_upwards [(hU.inter (hV i)).mem_nhds ⟨hx, hxi⟩] with y hy
    exact cnT i s hs (subset_closure hy.1) hy.2
  let inv : ∀ s, s ∈ Icc (-c) 0 → (F.slice (origin + s / q)).carrier →
      (F.slice origin).carrier :=
    fun s hs y => if hy : y ∈ f s hs '' U then Classical.choose hy else x₀
  have hleft (s : ℝ) (hs : s ∈ Icc (-c) 0) : LeftInvOn (inv s hs) (f s hs) U := by
    intro x hx
    have hi : f s hs x ∈ f s hs '' U := mem_image_of_mem _ hx
    simp only [inv, dif_pos hi]
    exact hinj s hs (subset_closure (Classical.choose_spec hi).1) (subset_closure hx)
      (Classical.choose_spec hi).2
  have hright (s : ℝ) (hs : s ∈ Icc (-c) 0) :
      LeftInvOn (f s hs) (inv s hs) (f s hs '' U) := by
    intro y hy
    simp only [inv, dif_pos hy]
    exact (Classical.choose_spec hy).2
  have cGy (s : ℝ) (hs : s ∈ Icc (-c) 0) :
      Qi (𝓡 3) (𝓡 3) ∞ (inv s hs) (f s hs '' U) := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨i, hxi⟩ := hcover x (subset_closure hx)
    have hfx := cnT i s hs (subset_closure hx) hxi
    have hopen := dU5
      ((d i).restrict Subset.rfl inter_subset_right) (hU.inter (hV i)) s hs
    change IsOpen ((d i).forward s hs '' (U ∩ V i)) at hopen
    have hmem : f s hs x ∈ (d i).forward s hs '' (U ∩ V i) :=
      ⟨x, ⟨hx, hxi⟩, hfx.symm⟩
    have oL := dU5 (d i) (hV i) s hs
    have iyM : f s hs x ∈ (d i).forward s hs '' V i := ⟨x, hxi, hfx.symm⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply ((d i).yF s hs).contMDiffAt (oL.mem_nhds iyM)
      |>.congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rcases hz with ⟨w, hw, rfl⟩
    rw [← cnT i s hs (subset_closure hw.1) hw.2, hleft s hs hw.1]
    rw [cnT i s hs (subset_closure hw.1) hw.2]
    exact ((d i).tA s hs hw.2).symm
  have crn (s : ℝ) (hs : s ∈ Icc (-c) 0) (x : (F.slice origin).carrier) (hx : x ∈ U) :
      ∃ b, ∃ y : (F.box b).carrier.carrier, ∃ delta : ℝ, 0 < delta ∧
        ∀ s' (hs' : s' ∈ Icc (-c) 0), |s' - s| < delta →
          ∃ hb : origin + s' / q ∈ (F.box b).interval,
            f s' hs' x = (F.box b).forward (origin + s' / q) hb y := by
    obtain ⟨i, hxi⟩ := hcover x (subset_closure hx)
    obtain ⟨b, y, delta, hdelta, hv⟩ := (d i).aAZ s hs x hxi
    refine ⟨b, y, delta, hdelta, ?_⟩
    intro s' hs' iJ
    obtain ⟨hb, heq⟩ := hv s' hs' iJ
    exact ⟨hb, (cnT i s' hs' (subset_closure hx) hxi).trans heq⟩
  let g : abI F (F.slice origin) origin q (Icc (-c) 0) U := {
    iO := hq
    forward := f
    inverse := inv
    aa6 := buX
    yF := cGy
    tA := hleft
    z7 := hright
    embedding := l3E.comp
      (Topology.IsEmbedding.id.prodMap (Topology.IsEmbedding.inclusion subset_closure))
    aAZ := crn }
  refine ⟨g, ?_, ?_⟩
  · intro hzero x hx
    obtain ⟨i, hxi⟩ := hcover x (subset_closure hx)
    exact (congrArg (fun z => (⟨origin + 0 / q, z⟩ : F.point))
      (cnT i 0 hzero (subset_closure hx) hxi)).trans (axB i x hxi)
  · intro i s hs x hx hxi
    exact congrArg (fun z => (⟨origin + s / q, z⟩ : F.point))
      (cnT i s hs (subset_closure hx) hxi)
private theorem xV6
    {q R M c s : ℝ} (hq : 0 < q) (hR : 0 < R) (hM : 0 < M)
    (hc : 0 < c) (hcM : c ≤ 1 / (4 * M)) (b2d : R ≤ M * q)
    (hs : s ∈ Icc (-c) 0) : s * R / q ∈ Icc (-(1 / 2 : ℝ)) 0 := by
  have hc4 : c * (4 * M) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4 * M)).mp hcM
  have hbound : (-s) * R ≤ c * (M * q) :=
    (mul_le_mul_of_nonneg_right (by linarith [hs.1]) hR.le).trans
      (mul_le_mul_of_nonneg_left b2d hc.le)
  have aiw : c * (M * q) ≤ q / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hc4 hq.le]
  refine ⟨(le_div_iff₀ hq).mpr ?_,
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs.2 hR.le) hq.le⟩
  nlinarith [hbound.trans aiw]
theorem xV7
    (jo : kD.{u}) :
    ∃ dqU ddQ : ℝ, 0 < dqU ∧ dqU ≤ 1 / 200 ∧ 0 < ddQ ∧
      ∀ {M B c : ℝ}, 0 < M → 0 ≤ B → ddQ * M ≤ B → 0 < c → c ≤ 1 / (4 * M) →
      ∀ {F : uO.{u}} {t q : ℝ}, 0 < q →
      ∀ {U W : Set (F.slice t).carrier},
        IsOpen U → IsOpen W → U.Nonempty → Qk (closure U) → closure U ⊆ W →
        (∀ x ∈ W, F.scalar ⟨t, x⟩ ≤ M * q) →
        (∀ x ∈ closure U, ∃ epsilon, epsilon ≤ dqU ∧
          ∃ N : zS F t epsilon, N.center = x) →
        ∃ g : abI F (F.slice t) t q (Icc (-c) 0) U,
          (∀ hzero x, x ∈ U → g.aaF 0 hzero x = (⟨t, x⟩ : F.point)) ∧
          (∀ s hs x, x ∈ U → F.scalar (g.aaF s hs x) ≤ M * q) ∧
          (∀ s hs x, x ∈ U → |F.aPX (g.aaF s hs x)| ≤ B * q) ∧
          (∀ s hs x, x ∈ U → chx F
            (g.aaF s hs x) bMH 1) := by
  obtain ⟨aLY, ddQ, aja, a2H, hK, acn⟩ :=
    pQq.{u}
  obtain ⟨avU, aAO, _hSsmall, l3F⟩ :=
    pP9 jo
  obtain ⟨exK, l3A, _hNCsmall, ark⟩ :=
    pQn.{u}
  refine ⟨min aLY (min avU exK), ddQ,
    lt_min aja (lt_min aAO l3A), (min_le_left _ _).trans a2H, hK, ?_⟩
  intro M B c hM _hB hKM hc hcM F t q hq U W hU hW hne hcompact hKW hscalar ach
  let e₀ := pQD F t q hq W
  have hzero : (0 : ℝ) ∈ ({0} : Set ℝ) := mem_singleton 0
  have xV8 : ∀ x ∈ closure U, ∃ epsilon, epsilon ≤ min aLY (min avU exK) ∧
      ∃ N : zS F (t + 0 / q) epsilon, N.center = e₀.forward 0 hzero x := by
    have aeF {a b epsilon : ℝ} (h : a = b)
        (N : zS F a epsilon) (y : (F.slice b).carrier)
        (hy : HEq y N.center) :
        ∃ N' : zS F b epsilon, N'.center = y := by
      cases h
      exact ⟨N, (eq_of_heq hy).symm⟩
    intro x hx
    obtain ⟨epsilon, hepsilon, N, hcenter⟩ := ach x hx
    refine ⟨epsilon, hepsilon, aeF (by simp : t = t + 0 / q) N
      (e₀.forward 0 hzero x) ?_⟩
    rw [hcenter]
    exact (Sigma.mk.inj_iff.mp (jV0 F t q hq W hzero x)).2
  choose epsilon hepsilon N hcenter using fun x : closure U => xV8 x.1 x.2
  let V : closure U → Set (F.slice t).carrier :=
    fun i => W ∩ (e₀.forward 0 hzero) ⁻¹' (N i).carrier
  have hV (i : closure U) : IsOpen (V i) :=
    (e₀.aa6 0 hzero).continuousOn.isOpen_inter_preimage hW (N i).rO
  have hcover : ∀ x ∈ closure U, ∃ i, x ∈ V i := by
    intro x hx
    refine ⟨⟨x, hx⟩, hKW hx, ?_⟩
    change e₀.forward 0 hzero x ∈ (N ⟨x, hx⟩).carrier
    rw [← hcenter ⟨x, hx⟩]
    exact (N ⟨x, hx⟩).abQ (N ⟨x, hx⟩).aay
  have b2d (i : closure U) : (N i).scale⁻¹ ^ 2 ≤ M * q := by
    have jg : (N i).scale =
        (Real.sqrt ((F.connection (t + 0 / q)).aF (N i).center))⁻¹ := by
      rw [(N i).bII, neg_div, Real.rpow_neg (N i).aiy.le,
        Real.sqrt_eq_rpow]
    rw [jg, inv_inv, Real.sq_sqrt (N i).aiy.le, hcenter i]
    change F.scalar (e₀.aaF 0 hzero i.1) ≤ M * q
    rw [jV0]
    exact hscalar i.1 (hKW i.2)
  have kF (i : closure U) : ∀ s ∈ Icc (-c) 0,
      (s - 0) * ((N i).scale⁻¹ ^ 2) / q ∈ Icc (-(1 / 2 : ℝ)) 0 := by
    intro s hs
    simpa only [sub_zero] using xV6 hq
      (sq_pos_of_pos (inv_pos.mpr (N i).iO)) hM hc hcM (b2d i) hs
  have baO (i : closure U) : ∀ s ∈ Icc (-c) 0,
      (s - 0) * ((N i).scale⁻¹ ^ 2) / q ∈ Ioc (-1) 0 := by
    intro s hs
    exact ⟨lt_of_lt_of_le (by norm_num) (kF i s hs).1, (kF i s hs).2⟩
  let d (i : closure U) : abI F (F.slice t) t q (Icc (-c) 0) (V i) :=
    jVY e₀ hW hzero (N i) (baO i)
  have axB (i : closure U) (x : (F.slice t).carrier) (hx : x ∈ V i) :
      (d i).aaF 0 ⟨by linarith, le_rfl⟩ x = (⟨t, x⟩ : F.point) := by
    rw [eVH]
    have hid (r : ℝ) (hr : r ∈ Ioc (-1) 0) (hr0 : r = 0) :
        (N i).alC.aaF r hr (e₀.forward 0 hzero x) = e₀.aaF 0 hzero x := by
      subst r
      exact (N i).bWY hr (e₀.forward 0 hzero x) hx.2
    exact (hid _ _ (by ring)).trans (jV0 F t q hq W hzero x)
  obtain ⟨g, aLD, gI0⟩ := xV5 hq hc
    hU hne hcompact V d hV hcover axB
  refine ⟨g, aLD, ?_, ?_, ?_⟩
  · intro s hs x hx
    obtain ⟨i, hxi⟩ := hcover x (subset_closure hx)
    rw [gI0 i s hs x hx hxi, eVH]
    have h := ((l3F (N i)
      ((hepsilon i).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (e₀.forward 0 hzero x) hxi.2).2.2 _ (baO i s hs))
    change F.scalar _ ≤ F.scalar (e₀.aaF 0 hzero x) at h
    rw [jV0] at h
    exact h.trans (hscalar x hxi.1)
  · intro s hs x hx
    obtain ⟨i, hxi⟩ := hcover x (subset_closure hx)
    rw [gI0 i s hs x hx hxi, eVH]
    calc
      _ ≤ ddQ * ((N i).scale⁻¹ ^ 2) := acn (N i)
        ((hepsilon i).trans (min_le_left _ _)) (baO i s hs) (e₀.forward 0 hzero x) hxi.2
      _ ≤ ddQ * (M * q) := mul_le_mul_of_nonneg_left (b2d i) hK.le
      _ = (ddQ * M) * q := (mul_assoc _ _ _).symm
      _ ≤ B * q := mul_le_mul_of_nonneg_right hKM hq.le
  · intro s hs x hx
    let i : closure U := ⟨x, subset_closure hx⟩
    have hxi : x ∈ V i := by
      refine ⟨hKW (subset_closure hx), ?_⟩
      change e₀.forward 0 hzero x ∈ (N i).carrier
      rw [← hcenter i]
      exact (N i).abQ (N i).aay
    rw [gI0 i s hs x hx hxi, eVH, ← hcenter i]
    exact ark (N i)
      ((hepsilon i).trans ((min_le_right _ _).trans (min_le_right _ _)))
      (baO i s hs) (kF i s hs).1
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
theorem xYj :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      l8 ≤ 1 / (64 * Real.pi) ∧
      ∀ {F : uO.{u}} {T : ℝ}
        {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qe M] [Qh M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        (A : aKf.{u})
        (H : zX F T M) (Q : arM H)
        {epsilon : ℝ},
        0 < epsilon → epsilon ≤ l8 → epsilon ≤ A.l8 →
        ∀ (horn : apt Q.extension epsilon) (rho level : ℝ),
          ∃ N : aIR Q.extension epsilon,
            N.center ∈ horn.carrier ∧
            level < (Q.extension.extended.connection T).aF N.center ∧
            N.carrier ⊆ horn.carrier ∧ Nonempty (bcK horn N rho) := by
  obtain ⟨aLZ, hp₁, _hs₁, hscalar⟩ := pQ1.{u}
  obtain ⟨a9d, hp₂, _hs₂, aDB⟩ := l27.{u}
  obtain ⟨btK, hp₃, hs₃, hf₃, xYO⟩ := pO4.{u}
  refine ⟨min aLZ (min a9d btK), lt_min hp₁ (lt_min hp₂ hp₃),
    ((min_le_right _ _).trans (min_le_right _ _)).trans hs₃,
    ((min_le_right _ _).trans (min_le_right _ _)).trans hf₃, ?_⟩
  intro F T M _ _ _ _ _ _ _ _ A H Q epsilon aqp he hA horn rho level
  classical
  have he₁ : epsilon ≤ aLZ := he.trans (min_le_left _ _)
  have he₂ : epsilon ≤ a9d :=
    (he.trans (min_le_right _ _)).trans (min_le_left _ _)
  have he₃ : epsilon ≤ btK :=
    (he.trans (min_le_right _ _)).trans (min_le_right _ _)
  have kF : epsilon < 1 / 2 := (he₃.trans hs₃).trans_lt (by norm_num)
  obtain ⟨b, _hb0, _hb1, hcompact, hconnected, _hprefix, fq, nW⟩ :=
    xYM Q horn rho
  let P := horn.parameterization '' (univ ×ˢ Icc 0 b)
  let R := (Q.extension.extended.connection T).aF
  obtain ⟨p, _hp, hmax⟩ := hcompact.exists_isMaxOn hconnected.nonempty
    (Q.extension.extended.connection T).ayr.continuousOn
  obtain ⟨c, hc0, hc1, tW⟩ := pRs Q horn (max level (2 * R p))
  have aaW : (Metric.sphere (0 : Qb ℝ (Fin 3)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨s, hs⟩ := aaW
  let q : aZ := ⟨s, hs⟩
  let t := (c + 1) / 2
  have hct : c < t := by dsimp only [t]; linarith
  have ht1 : t < 1 := by dsimp only [t]; linarith
  let x := horn.parameterization (q, t)
  have hx : x ∈ horn.carrier := by
    have h := (horn.coordinate (q, ⟨t, hc0.trans hct.le, ht1⟩)).property
    rwa [horn.aLn] at h
  have hxR : max level (2 * R p) < R x := tW q t hct ht1
  obtain ⟨N, hcenter⟩ := horn.cKc x hx
  have baI : N.center ∈ horn.carrier := by
    rw [hcenter]
    exact hx
  have dny (y : (Q.extension.extended.slice T).carrier) (hy : y ∈ N.carrier) :
      R p < R y := by
    have hcomp := (hscalar N he₁ y hy).1
    rw [hcenter] at hcomp
    have ckE : 2 * R p < R x := (le_max_right _ _).trans_lt hxR
    change R x / 2 < R y at hcomp
    linarith
  have kO : Disjoint N.carrier P :=
    disjoint_left.mpr (fun y hy hyP => (dny y hy).not_ge (hmax hyP))
  let V := atU N kF
  have lU : N.carrier ⊆ horn.carrier := by
    apply jV7 horn V.aNT.isPreconnected
      ⟨N.center, N.abQ N.aay, baI⟩
    exact disjoint_left.mpr (fun y hy hyb => disjoint_left.mp kO hy (fq hyb))
  obtain ⟨_, _, _, _, _, hsep⟩ :=
    aDB Q.extension aqp he₂ horn V rfl baI
  have hr : 32 * Real.pi < V.epsilon⁻¹ := by
    have hbound : 64 * Real.pi ≤ epsilon⁻¹ := by
      simpa only [one_div, inv_inv] using inv_anti₀ aqp (he₃.trans hf₃)
    change 32 * Real.pi < epsilon⁻¹
    linarith [Real.pi_pos]
  have ad6 : N.cO '' (univ ×ˢ Icc (-(32 * Real.pi)) (32 * Real.pi)) ⊆
      horn.carrier := (V.bAR hr).trans lU
  have aAc := xYO Q.extension A aqp he₃ hA horn N baI ad6
  obtain ⟨cut, _hcutP⟩ := xYP
    horn N kF rho hsep hconnected.isPreconnected fq nW lU kO aAc
  refine ⟨N, baI, ?_, lU, ⟨cut⟩⟩
  rw [hcenter]
  exact (le_max_left _ _).trans_lt hxR
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
theorem xTt
    {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon) (kF : epsilon < 1 / 2) :
    N.lK ⊆ (F.metric t).ball N.center
      ((2 * Real.pi + 1) / Real.sqrt ((F.connection t).aF N.center)) := by
  let P := atU N kF
  intro y hy
  have hdist := P.bR1
    P.aay hy
  change (F.metric t).edist N.center y ≤ ENNReal.ofReal (2 * Real.pi * N.scale) at hdist
  have jg : N.scale =
      (Real.sqrt ((F.connection t).aF N.center))⁻¹ := by
    rw [N.bII, neg_div, Real.rpow_neg N.aiy.le, Real.sqrt_eq_rpow]
  have aao : (2 * Real.pi + 1) * N.scale =
      (2 * Real.pi + 1) / Real.sqrt ((F.connection t).aF N.center) := by
    rw [jg, div_eq_mul_inv]
  change (F.metric t).edist N.center y < ENNReal.ofReal _
  apply hdist.trans_lt
  rw [← aao]
  exact (ENNReal.ofReal_lt_ofReal_iff
    (mul_pos (by positivity) N.iO)).mpr (by nlinarith [N.iO])
theorem pPP :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : ℕ → Type u} [∀ k, Qa (M k)]
        [∀ k, Qd (Qb ℝ (Fin 3)) (M k)]
        [∀ k, Qf (𝓡 3) ∞ (M k)] [∀ k, Qe (M k)]
        [∀ k, Qh (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
        [∀ k, SecondCountableTopology (M k)]
        {F : ℕ → uO.{u}} {T : ℕ → ℝ}
        (H : ∀ k, zX (F k) (T k) (M k))
        (Q : ∀ k, arM (H k))
        (x : ∀ k, ((Q k).extension.extended.slice (T k)).carrier)
        (hpos : ∀ k, 0 < ((Q k).extension.extended.connection (T k)).aF (x k))
        (hdiv : Tendsto (fun k =>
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
            bT0 (a10 H Q x hpos hdiv) →
            (∀ k, (N k).lK ⊆
              (a10 H Q x hpos hdiv).aj2 k (2 * Real.pi + 1)) ∧
            ∀ R : ℝ, 2 * Real.pi + 3 < R → ∀ᶠ k : ℕ in atTop,
              ∃ b63 cb5 : ((Q k).extension.extended.slice (T k)).carrier,
                b63 ∈ (a10 H Q x hpos hdiv).aj2 k (2 * R) \
                  (a10 H Q x hpos hdiv).aj2 k R ∧
                cb5 ∈ (a10 H Q x hpos hdiv).aj2 k (2 * R) \
                  (a10 H Q x hpos hdiv).aj2 k R ∧
                ¬ JoinedIn (N k).lKᶜ b63 cb5 := by
  obtain ⟨aLZ, hpos₁, bXb, _, l2W⟩ :=
    xRU.{u}
  obtain ⟨a9d, hpos₂, _, aeF⟩ := l27.{u}
  refine ⟨min aLZ a9d, lt_min hpos₁ hpos₂,
    (min_le_left _ _).trans bXb, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H Q x hpos hdiv jo A K B accuracy
    hK hB aix hconstant cQ hA horn hx fq N hcenter ahJ
  have pPQ (k : ℕ) : accuracy k ≤ aLZ :=
    (cQ k).trans (min_le_left _ _)
  have kF (k : ℕ) : accuracy k < 1 / 2 :=
    ((pPQ k).trans bXb).trans_lt (by norm_num)
  constructor
  · intro k y hy
    have hball := xTt (N k) (kF k) hy
    change ((Q k).extension.extended.metric (T k)).edist (N k).center y <
      ENNReal.ofReal ((2 * Real.pi + 1) /
        Real.sqrt (((Q k).extension.extended.connection (T k)).aF
          (N k).center)) at hball
    change ((Q k).extension.extended.metric (T k)).edist (x k) y <
      ENNReal.ofReal ((2 * Real.pi + 1) /
        Real.sqrt (((Q k).extension.extended.connection (T k)).aF (x k)))
    simpa only [hcenter k] using hball
  · intro R hR
    have aja : 0 < R := by linarith [Real.pi_pos]
    have xTu := l2W H Q x hpos hdiv jo A hK hB aix hconstant
      pPQ hA horn hx fq N hcenter
    have lU := gIW H Q x hpos hdiv
      jo hK hB aix hconstant horn hx fq (2 * R + 1) (by positivity)
    filter_upwards [xTu, ahJ (2 * R) (by positivity), lU] with k aAc hcompact hin
    let g := (Q k).extension.extended.metric (T k)
    let P := atU (N k) (kF k)
    have jg : (N k).scale =
        (Real.sqrt (((Q k).extension.extended.connection (T k)).aF (x k)))⁻¹ := by
      rw [(N k).bII, neg_div, Real.rpow_neg (N k).aiy.le,
        Real.sqrt_eq_rpow, hcenter k]
    have bxk (a : ℝ) : g.ball P.center (a * P.scale) =
        (a10 H Q x hpos hdiv).aj2 k a := by
      change g.ball (N k).center (a * (N k).scale) =
        g.ball (x k) (a /
          Real.sqrt (((Q k).extension.extended.connection (T k)).aF (x k)))
      rw [hcenter k, jg, div_eq_mul_inv]
    let : Bundle.RiemannianBundle
        (Qg (𝓡 3) : ((Q k).extension.extended.slice (T k)).carrier → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (Qb ℝ (Fin 3))
        (Qg (𝓡 3) : ((Q k).extension.extended.slice (T k)).carrier → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace ((Q k).extension.extended.slice (T k)).carrier :=
      EMetricSpace.ofRiemannianMetric (𝓡 3) _
    have afe : Ql (fun y => g.edist (x k) y) :=
      continuous_const.edist continuous_id
    have hclosure : closure (g.ball P.center (2 * R * P.scale)) ⊆ (horn k).carrier := by
      rw [bxk]
      apply subset_trans ?_ hin
      have hclosed : IsClosed {y | g.edist (x k) y ≤
          ENNReal.ofReal ((2 * R) /
            Real.sqrt (((Q k).extension.extended.connection (T k)).aF (x k)))} :=
        isClosed_le afe continuous_const
      have hsub : closure ((a10 H Q x hpos hdiv).aj2 k (2 * R)) ⊆
          {y | g.edist (x k) y ≤ ENNReal.ofReal ((2 * R) /
            Real.sqrt (((Q k).extension.extended.connection (T k)).aF (x k)))} := by
        apply closure_minimal ?_ hclosed
        intro y hy
        change g.edist (x k) y < ENNReal.ofReal ((2 * R) /
          Real.sqrt (((Q k).extension.extended.connection (T k)).aF (x k))) at hy
        exact hy.le
      intro y hy
      change g.edist (x k) y < ENNReal.ofReal ((2 * R + 1) /
        Real.sqrt (((Q k).extension.extended.connection (T k)).aF (x k)))
      have hle : g.edist (x k) y ≤ ENNReal.ofReal ((2 * R) /
          Real.sqrt (((Q k).extension.extended.connection (T k)).aF (x k))) :=
        hsub hy
      apply hle.trans_lt
      apply (ENNReal.ofReal_lt_ofReal_iff
        (div_pos (by positivity) (Real.sqrt_pos.2 (hpos k)))).mpr
      exact (div_lt_div_iff_of_pos_right (Real.sqrt_pos.2 (hpos k))).2 (by linarith)
    obtain ⟨_, _, _, _, _, hsep⟩ := aeF (Q k).extension (N k).epsilon_pos
      ((cQ k).trans (min_le_right _ _)) (horn k) P rfl (by
        change (N k).center ∈ (horn k).carrier
        rw [hcenter k]
        exact hx k)
    have bBP : Qk (closure (g.ball P.center (2 * R * P.scale))) := by
      rwa [bxk]
    obtain ⟨b63, cb5, hym, hyp, hnot⟩ :=
      xSw P hsep aAc hR bBP hclosure
    refine ⟨b63, cb5, ?_, ?_, hnot⟩
    · change b63 ∈ g.ball P.center (2 * R * P.scale) \ g.ball P.center (R * P.scale) at hym
      rw [bxk, bxk] at hym
      exact hym
    · change cb5 ∈ g.ball P.center (2 * R * P.scale) \ g.ball P.center (R * P.scale) at hyp
      rw [bxk, bxk] at hyp
      exact hyp
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem l5h
    (H : zX F T M) (g9 : kD.{u})
    (t : ℝ) (ht : t ∈ Ico H.reference.kQ T)
    (x : H.aej g9) (r : ℝ)
    (l7 : H.reference.inverse t ht ''
      (F.metric t).ball (H.reference.forward t ht x) r ⊆ H.reference.anV) :
    H.aWF g9 t ht
      ((F.metric t).ball (H.reference.forward t ht x) r) =
      ((H.am8 g9).metric t).ball x r := by
  have hdist (z : M) : (H.reference.flow.metric t).edist (x : M) z =
      (F.metric t).edist (H.reference.forward t ht x) (H.reference.forward t ht z) :=
    RiemannianMetric.cN0 _ _ (H.reference.ase t ht)
      (fun a v w => (H.reference.amg t ht a v w).symm) x z
  have hball : (H.reference.flow.metric t).ball (x : M) r ⊆ H.aej g9 := by
    intro z hz
    apply l7
    refine ⟨H.reference.forward t ht z, ?_, H.reference.tA t ht z⟩
    change (F.metric t).edist (H.reference.forward t ht x)
      (H.reference.forward t ht z) < ENNReal.ofReal r
    rwa [← hdist z]
  rw [H.pSs g9 ht.2,
    RiemannianMetric.x2G _ _
      (H.reference.flow.lhh (H.aej g9) t) x r hball]
  ext z
  change (F.metric t).edist (H.reference.forward t ht x)
      (H.reference.forward t ht z) < ENNReal.ofReal r ↔
    (H.reference.flow.metric t).edist (x : M) (z : M) < ENNReal.ofReal r
  rw [hdist]
theorem x2H
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : IsCompact A) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
      ∀ N : nJ (F.metric t),
      H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
      ∀ x : H.aej g9, H.reference.forward t ht x ∈ N.core →
      let r := N.ajj (H.reference.forward t ht x)
      let S := H.aWF g9 t ht
        ((F.metric t).ball (H.reference.forward t ht x) r)
      (H.awp g9).ball x (r / c) ⊆ S ∧
      S ⊆ (H.awp g9).ball x (c * r) ∧
      IsCompact (closure ((H.awp g9).ball x (r / c))) := by
  have hcpos : 0 < c := zero_lt_one.trans hc
  filter_upwards [H.izr g9 hA hc] with t hnorm
  intro ht N w7 x hx
  dsimp only
  let r := N.ajj (H.reference.forward t ht x)
  let B := (F.metric t).ball (H.reference.forward t ht x) r
  have hr : 0 < r := N.aOC _ hx
  have hBN : B ⊆ N.carrier := fun z hz => N.aZP _ hx (subset_closure hz)
  have foa : H.reference.inverse t ht '' B ⊆ Subtype.val '' A :=
    (image_mono hBN).trans w7
  have exZ : H.reference.inverse t ht '' B ⊆ H.reference.anV := by
    rintro z hz
    obtain ⟨a, _, rfl⟩ := foa hz
    exact a.property
  have bxk := H.l5h g9 t ht x r exZ
  have hsubset : ((H.am8 g9).metric t).ball x r ⊆ A := by
    rw [← bxk]
    exact H.dq0 g9 t ht B foa
  have hclosed : closure (((H.am8 g9).metric t).ball x r) ⊆ A :=
    closure_minimal hsubset hA.isClosed
  have hcompact : IsCompact (closure (((H.am8 g9).metric t).ball x r)) :=
    hA.of_isClosed_subset isClosed_closure hclosed
  have cTi : ∀ z, ((H.am8 g9).metric t).edist x z ≤ ENNReal.ofReal r → z ∈ A := by
    intro z hz
    apply hclosed
    rwa [RiemannianMetric.gJd _ x hr]
  have hcr : c * (r / c) ≤ r := by rw [mul_div_cancel₀ _ (ne_of_gt hcpos)]
  rw [bxk]
  exact ⟨RiemannianMetric.l5f _ _ x hr hcpos hcr
      (fun z hz v => (hnorm z (cTi z hz) v).2),
    RiemannianMetric.dxi _ _ x r c hcpos
      (fun z hz v => (hnorm z (hsubset hz) v).1),
    RiemannianMetric.x2F _ _ x hr hcpos hcr
      hcompact (fun z hz v => (hnorm z (cTi z hz) v).2)⟩
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.aho
theorem x3n {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : b ≤ c ^ 2 * a) :
    a ^ (-1 / 2 : ℝ) ≤ c * b ^ (-1 / 2 : ℝ) := by
  have hpow := Real.rpow_le_rpow_of_nonpos hb hab (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  rw [Real.mul_rpow (sq_nonneg c) ha.le] at hpow
  have l5j : (c ^ 2) ^ (-1 / 2 : ℝ) = c⁻¹ := by
    rw [← Real.rpow_natCast_mul hc.le]
    norm_num [Real.rpow_neg_one]
  rw [l5j] at hpow
  have h := mul_le_mul_of_nonneg_left hpow hc.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] using h
end PoincareMT.aho
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x3o
    (H : zX F T M) (g9 : kD.{u})
    (t : ℝ) (ht : t ∈ Ico H.reference.kQ T) (K : Set (F.slice t).carrier)
    (l7 : H.reference.inverse t ht '' K ⊆ H.reference.anV) :
    aog ((H.am8 g9).metric t)
      (H.aWF g9 t ht K) = aog (F.metric t) K := by
  let S := H.reference.forward t ht ⁻¹' K
  have hS : S ⊆ H.aej g9 := by
    intro x hx
    exact l7 ⟨H.reference.forward t ht x, hx, H.reference.tA t ht x⟩
  have hdiam := aho.pS0
    (H.aej g9) (H.reference.flow.metric t) ((H.am8 g9).metric t)
    (fun y v w => by
      rw [Poincare.Geometry.Manifold.ahV.a6g]
      exact (H.dqZ g9 ht.2.ne y v w).symm) S hS
  change aog ((H.am8 g9).metric t)
    (H.aWF g9 t ht K) =
      aog (H.reference.flow.metric t) S at hdiam
  rw [hdiam]
  exact (Homothety.b4U _ _ _ 1 (by norm_num)
    (H.reference.jWB t ht)).inY K
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
namespace aBD
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {D : aO g} {C : ℝ}
theorem x2h (N : aBD g D C)
    {x y : M} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier)
    (v w : Qg (𝓡 3) y) :
    C⁻¹ * D.aF x * (g.inner y v v * g.inner y w w - (g.inner y v w) ^ 2) ≤
      D.jW y v w v w := by
  obtain ⟨B, hB⟩ := N.compact.bddAbove_image D.ayr.continuousOn
  have hb : BddAbove (range (fun z : N.carrier => D.aF z.1)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hB ⟨z.1, z.2, rfl⟩
  have hsup : D.aF x ≤ aem g D N.carrier :=
    le_csSup hb ⟨⟨x, hx⟩, rfl⟩
  apply D.kJi
  intro a b ha hb hab
  exact (mul_le_mul_of_nonneg_left hsup (inv_pos.mpr N.an2).le).trans
    (N.a6h y hy a b ⟨ha, hb, hab⟩).le
end aBD
namespace zX
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pST
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : aBD (F.metric t) (F.connection t) H.constant,
        H.reference.forward t ht x ∈ N.carrier)
    {y z : H.aej g9} (hy : y ∈ connectedComponent x)
    (hz : z ∈ connectedComponent x) (v w : Qg (𝓡 3) y) :
    H.constant⁻¹ * (H.agV g9).aF z *
        ((H.awp g9).inner y v v * (H.awp g9).inner y w w -
          ((H.awp g9).inner y v w) ^ 2) ≤
      (H.agV g9).jW y v w v w := by
  have hm (a b : Qg (𝓡 3) y) :
      Tendsto (fun t => (H.reference.flow.metric t).inner (y : M) a b) (𝓝[<] T)
        (𝓝 ((H.awp g9).inner y a b)) :=
    H.jWn g9 y.property a b
  have hleft := ((H.cTE g9 z).const_mul H.constant⁻¹).mul
    (((hm v v).mul (hm w w)).sub ((hm v w).pow 2))
  apply le_of_tendsto_of_tendsto_of_frequently hleft
    (H.x1c g9 y v w v w)
  apply hfreq.mono
  rintro t ⟨ht, N, hxN⟩
  let N' := H.reference.jWC t ht N
  have o7 : N'.carrier = connectedComponent (x : M) :=
    H.reference.l5b t ht N hxN
  have hym : (y : M) ∈ N'.carrier := by
    rw [o7]
    exact continuous_subtype_val.image_connectedComponent_subset x ⟨y, hy, rfl⟩
  have hzm : (z : M) ∈ N'.carrier := by
    rw [o7]
    exact continuous_subtype_val.image_connectedComponent_subset x ⟨z, hz, rfl⟩
  exact N'.x2h hzm hym v w
theorem pSU
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : aBD (F.metric t) (F.connection t) H.constant,
        H.reference.forward t ht x ∈ N.carrier)
    {y z : H.aej g9} (hy : y ∈ connectedComponent x)
    (hz : z ∈ connectedComponent x) (v w : Qg (𝓡 3) y)
    (hvw : aO.afl (H.awp g9) y v w) :
    H.constant⁻¹ * (H.agV g9).aF z ≤
      (H.agV g9).oH y v w := by
  have h := H.pST g9 x hfreq hy hz v w
  simpa only [aO.oH, hvw.1, hvw.2.1, hvw.2.2,
    mul_one, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, div_one] using h
theorem pSV
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : aBD (F.metric t) (F.connection t) H.constant,
        H.reference.forward t ht x ∈ N.carrier)
    (hpos : 0 < (H.agV g9).aF x) :
    ∀ y ∈ connectedComponent x, ∀ v w : Qg (𝓡 3) y,
      aO.afl (H.awp g9) y v w →
      0 < (H.agV g9).oH y v w ∧
        (2 * H.constant)⁻¹ * aem (H.awp g9)
          (H.agV g9) (connectedComponent x) <
            (H.agV g9).oH y v w := by
  intro y hy v w hvw
  have x2i := (mul_pos (inv_pos.mpr H.an2) hpos).trans_le
    (H.pSU g9 x hfreq hy
      mem_connectedComponent v w hvw)
  have hsup : aem (H.awp g9) (H.agV g9)
      (connectedComponent x) ≤ H.constant * (H.agV g9).oH y v w := by
    unfold aem
    apply csSup_le (s := range (fun z : connectedComponent x =>
      (H.agV g9).aF z.1)) ⟨_, ⟨⟨x, mem_connectedComponent⟩, rfl⟩⟩
    rintro _ ⟨z, rfl⟩
    have hz := H.pSU g9 x hfreq hy
      z.property v w hvw
    have hm := mul_le_mul_of_nonneg_left hz H.an2.le
    simpa only [← mul_assoc, mul_inv_cancel₀ H.an2.ne', one_mul] using hm
  have xg : 0 ≤ (2 * H.constant)⁻¹ := by positivity [H.an2]
  have abK := mul_le_mul_of_nonneg_left hsup xg
  have heq : (2 * H.constant)⁻¹ *
      (H.constant * (H.agV g9).oH y v w) =
        (H.agV g9).oH y v w / 2 := by
    field_simp [H.an2.ne']
  rw [heq] at abK
  exact ⟨x2i, abK.trans_lt (by linarith)⟩
theorem x2j
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : aBD (F.metric t) (F.connection t) H.constant,
        H.reference.forward t ht x ∈ N.carrier)
    {y : H.aej g9} (hy : y ∈ connectedComponent x) :
    6 * (H.constant⁻¹ * (H.agV g9).aF x) ≤
      (H.agV g9).aF y := by
  apply jgn
  intro v w hvw
  have h := H.pST g9 x hfreq
    hy mem_connectedComponent v w
  simpa only [hvw.1, hvw.2.1, hvw.2.2, mul_one,
    zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using h
end zX
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
def bvX.cAk {kind : bay} {Y : Set M}
    (K : bvX kind Y) (U : Opens M) (hYU : Y ⊆ U) :
    bvX kind ((Subtype.val : U → M) ⁻¹' Y) where
  model := K.model
  az6 := K.az6
  aEV := K.aEV
  aKT := K.aKT
  aXi := K.aXi
  aZO := K.aZO
  forward := fun y => ⟨K.forward y, hYU (K.cBp y)⟩
  inverse := fun x => K.inverse x.val
  cBp := fun y => K.cBp y
  tA := fun x hx => Subtype.ext (K.tA x.val hx)
  z7 := K.z7
  aa6 := by
    let := K.az6
    let := K.aEV
    apply (ContMDiff.subtypeVal_comp_iff U _).mp
    exact K.aa6
  yF := by
    let := K.az6
    let := K.aEV
    exact K.yF.comp contMDiff_subtype_val.contMDiffOn (fun _ hx => hx)
def aDp.cAk {kind : bay} {Y : Set M}
    (K : aDp kind Y) (U : Opens M) (hYU : Y ⊆ U) :
    aDp kind ((Subtype.val : U → M) ⁻¹' Y) where
  model := K.model
  homeomorph := by
    letI := K.model.bXs
    have hi : Topology.IsEmbedding (Subtype.val : U → M) := .subtypeVal
    exact (hi.homeomorphOfSubsetRange (fun y hy => ⟨⟨y, hYU hy⟩, rfl⟩)).trans K.homeomorph
  connected := by
    constructor
    · obtain ⟨x, hx⟩ := K.connected.nonempty
      exact ⟨⟨x, hYU hx⟩, hx⟩
    · have hi : Topology.IsInducing (Subtype.val : U → M) := .subtypeVal
      apply hi.isPreconnected_image.mp
      have himage : (Subtype.val : U → M) '' ((Subtype.val : U → M) ⁻¹' Y) = Y :=
        Set.image_preimage_eq_of_subset (fun y hy => ⟨⟨y, hYU hy⟩, rfl⟩)
      rw [himage]
      exact K.connected.isPreconnected
  compact := Topology.IsInducing.subtypeVal.isCompact_preimage' K.compact
    (by simpa only [Subtype.range_coe] using hYU)
  component := by
    obtain ⟨x, hx⟩ := K.component
    have hxU : x ∈ U := hYU (hx ▸ mem_connectedComponent)
    refine ⟨⟨x, hxU⟩, ?_⟩
    rw [aho.izu
      (⟨x, hxU⟩ : U) (by simpa only [← hx] using hYU)]
    rw [hx]
    rfl
  bI9 := K.bI9.cAk U hYU
  dS0 := by
    obtain ⟨e, he⟩ := K.dS0
    refine ⟨e, fun x => ?_⟩
    exact he ⟨x.val.val, x.property⟩
def aDp.pSS {kind : bay} {Y : Set M}
    (K : aDp kind Y) (U : Opens M) (hYU : Y ⊆ U)
    (x : U) (hx : (x : M) ∈ Y) :
    aDp kind (connectedComponent x) := by
  have heq : ((Subtype.val : U → M) ⁻¹' Y) = connectedComponent x := by
    obtain ⟨p, hp⟩ := K.component
    have hcomp : Y = connectedComponent (x : M) :=
      hp.trans (connectedComponent_eq (hp ▸ hx))
    rw [aho.izu x
      (by simpa only [← hcomp] using hYU), hcomp]
    rfl
  exact heq ▸ K.cAk U hYU
theorem aBD.x2g
    {g : RiemannianMetric 3 M} {D : aO g} {C : ℝ}
    (N : aBD g D C) (U : Opens M) (hNU : N.carrier ⊆ U)
    (x : U) (hx : (x : M) ∈ N.carrier) :
    Nonempty (aDp bay.bFK
      (connectedComponent x)) ∨
      Nonempty (aDp bay.boG
        (connectedComponent x)) := by
  rcases N.topology with hK | hK
  · obtain ⟨K⟩ := hK
    exact Or.inl ⟨K.pSS U hNU x hx⟩
  · obtain ⟨K⟩ := hK
    exact Or.inr ⟨K.pSS U hNU x hx⟩
namespace zX
variable [Qe M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] {F : uO.{u}} {T : ℝ}
theorem l5a
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : aBD (F.metric t) (F.connection t) H.constant,
        H.reference.forward t ht x ∈ N.carrier) :
    Qk (connectedComponent x) ∧
      (Nonempty (aDp bay.bFK
        (connectedComponent x)) ∨
        Nonempty (aDp bay.boG
          (connectedComponent x))) := by
  obtain ⟨s, bcL, hsT, hcap⟩ := H.pSJ g9 x
  have izv : ∀ᶠ t in 𝓝[<] T, s ≤ t :=
    (eventually_ge_nhds hsT).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht, N, hxN⟩, hst⟩ := (hfreq.and_eventually izv).exists
  obtain ⟨_, hreg, _, hcompact⟩ := hcap t ht hst N hxN
  let N' := H.reference.jWC t ht N
  have o7 : N'.carrier = connectedComponent (x : M) :=
    H.reference.l5b t ht N hxN
  have hNU : N'.carrier ⊆ H.aej g9 := by
    rw [o7]
    exact hreg
  have hx' : (x : M) ∈ N'.carrier := by
    rw [o7]
    exact mem_connectedComponent
  exact ⟨hcompact, N'.x2g (H.aej g9) hNU x hx'⟩
end zX
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x5j
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9)
    (hQ : 0 < (H.agV g9).aF x) :
    ∃ a : ℝ, H.reference.kQ < a ∧ a < T ∧
      ∀ t (ht : t ∈ Ico H.reference.kQ T), a < t →
        ∀ N : zS F t H.epsilon,
          N.center = H.reference.forward t ht x →
          (F.connection t).aF N.center <
            (H.agV g9).aF x →
          let c := (H.agV g9).aF x /
            (F.connection t).aF N.center
          let d := (H.agV g9).aF x * (T - t)
          1 ≤ c ∧ c ≤ 6 / 5 ∧ c - 1 ≤ H.epsilon / 4 ∧
            0 ≤ d ∧ d ≤ H.epsilon / 4 := by
  let Q := (H.agV g9).aF x
  have hscalar := H.cTE g9 x
  have hratio : Tendsto (fun t => Q / H.reference.scalar t x) (𝓝[<] T) (𝓝 1) := by
    simpa only [Q, Pi.div_def, div_self hQ.ne'] using
      (tendsto_const_nhds (x := Q)).div hscalar hQ.ne'
  have htime : Tendsto (fun t : ℝ => Q * (T - t)) (𝓝[<] T) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := Q)).mul
      ((tendsto_const_nhds (x := T)).sub hid)
  have cQ : ∀ᶠ t in 𝓝[<] T,
      Q / H.reference.scalar t x < 6 / 5 ∧
        Q / H.reference.scalar t x - 1 < H.epsilon / 4 ∧
        Q * (T - t) < H.epsilon / 4 := by
    have hε := H.epsilon_pos
    have hepsilon : 0 < H.epsilon / 4 := by positivity
    have fnI : Tendsto (fun t => Q / H.reference.scalar t x - 1)
        (𝓝[<] T) (𝓝 0) := by simpa using hratio.sub_const 1
    filter_upwards [hratio.eventually_lt_const (by norm_num : (1 : ℝ) < 6 / 5),
      fnI.eventually_lt_const hepsilon, htime.eventually_lt_const hepsilon]
      with t h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨s, hsT, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp cQ
  obtain ⟨b, hb, hbT⟩ := exists_between H.reference.ag9
  refine ⟨max s b, hb.trans_le (le_max_right _ _), max_lt hsT hbT, ?_⟩
  intro t ht hat N hcenter hbelow
  obtain ⟨h₁, h₂, h₃⟩ := hs ⟨(le_max_left s b).trans_lt hat, ht.2⟩
  have heq : (F.connection t).aF N.center = H.reference.scalar t x := by
    rw [hcenter, H.reference.aBH]
    rfl
  refine ⟨?_, ?_, ?_, ?_, h₃.le⟩
  · apply (le_div_iff₀ N.aiy).2
    simpa only [one_mul] using hbelow.le
  · simpa only [heq] using h₁.le
  · simpa only [heq] using h₂.le
  · exact mul_nonneg hQ.le (sub_nonneg.mpr ht.2.le)
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
  (hΩ : H.reference.anV.Nonempty)
  {t : ℝ} (ht : t ∈ Ioo H.reference.kQ T)
  (N : zS F t H.epsilon) (x₀ : H.aej g9)
  (hR : (F.connection t).aF N.center <
    (H.agV g9).aF x₀)
def fZo :
    abI (H.bA6 g9 hΩ).extended (H.gJm g9)
      T ((H.agV g9).aF x₀) (Ioc (-1) 0)
      (H.cnV g9 ⟨ht.1.le, ht.2⟩ ⁻¹' N.carrier) := by
  let d := H.gJn g9 hΩ ⟨ht.1.le, ht.2⟩ N x₀
  have hQ : 0 < (H.agV g9).aF x₀ := N.aiy.trans hR
  have hold : ∀ s ∈ Ioc (-1 : ℝ) 0,
      T + s / (H.agV g9).aF x₀ ≤ t →
        (T + s / (H.agV g9).aF x₀ - t) * (N.scale⁻¹ ^ 2) ∈
          Ioc (-1 : ℝ) 0 := by
    intro s hs hst
    rw [N.izL]
    exact (aho.pTM ht.2 N.aiy hR hs).2.1 hst
  refine abI.jWS (F := (H.bA6 g9 hΩ).extended)
    (b := Sum.inr PUnit.unit) d hQ ht.1 (show Ioc H.reference.kQ T ⊆
      ((H.bA6 g9 hΩ).extended.box (Sum.inr PUnit.unit)).interval from subset_rfl) hold ?_
  intro s hs hl hc x hx
  exact H.pTG g9 hΩ ⟨ht.1.le, ht.2⟩ N x₀
    ⟨hl, hc.trans_lt ht.2⟩ (hold s hs hc) x hx
theorem x5W (h : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0)
    (x : H.aej g9) :
    (H.fZo g9 hΩ ht N x₀ hR).aaF 0 h x =
      (⟨T, (H.aQH g9).symm x⟩ : H.bQe g9) := by
  simp only [fZo, abI.jWS,
    abI.aaF, abI.ddY]
  have lB : T + 0 / (H.agV g9).aF x₀ = T := by simp
  have j8 : ¬ T + 0 / (H.agV g9).aF x₀ ≤ t := by
    simpa only [lB] using ht.2.not_ge
  simp only [dif_neg j8]
  change (⟨T + 0 / _, (H.cnX g9 hΩ).forward _ _ x⟩ : H.bQe g9) = _
  have hpoint (r s : ℝ) (hr : r ∈ Ioc H.reference.kQ T)
      (hs : s ∈ Ioc H.reference.kQ T) (hrs : r = s) :
      (⟨r, (H.cnX g9 hΩ).forward r hr x⟩ : H.bQe g9) =
      ⟨s, (H.cnX g9 hΩ).forward s hs x⟩ := by
    subst s
    rfl
  rw [hpoint _ T _ ⟨H.reference.ag9, le_rfl⟩ lB,
    H.l5R g9]
def x5X : Qn (𝓡 3) (𝓡 3)
    ((H.bA6 g9 hΩ).extended.slice T).carrier (H.aej g9) ∞ where
  toEquiv := (H.aQH g9).toEquiv
  contMDiff_toFun := H.izN g9
  contMDiff_invFun := H.l5S g9
def foh :
    abI (H.bA6 g9 hΩ).extended
      ((H.bA6 g9 hΩ).extended.slice T)
      T ((H.agV g9).aF x₀) (Ioc (-1) 0)
      ((H.cnV g9 ⟨ht.1.le, ht.2⟩ ∘ H.aQH g9) ⁻¹' N.carrier) :=
  (H.fZo g9 hΩ ht N x₀ hR).dU8
    (H.x5X g9 hΩ)
theorem x5Y (h : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0)
    (x : ((H.bA6 g9 hΩ).extended.slice T).carrier) :
    (H.foh g9 hΩ ht N x₀ hR).aaF 0 h x =
      (⟨T, x⟩ : (H.bA6 g9 hΩ).extended.point) := by
  rw [foh, abI.l5T]
  change (H.fZo g9 hΩ ht N x₀ hR).aaF 0 h
    (H.aQH g9 x) = _
  rw [H.x5W g9 hΩ ht N x₀ hR,
    Homeomorph.symm_apply_apply]
end PoincareMT.zX
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
namespace amn
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon : ℝ}
def cAk (N : amn g epsilon) (U : Opens M)
    (hNU : N.carrier ⊆ U) (gU : RiemannianMetric 3 U)
    (d7 : ∀ (x : U) (v w : Qg (𝓡 3) x),
      g.inner (x : M) (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x w) = gU.inner x v w) :
    amn gU epsilon := by
  have hbase : N.basepoint ∈ N.carrier := N.arX ▸ mem_connectedComponent
  have yI (y : N.model.carrier) : N.forward y ∈ N.carrier :=
    N.bPm ▸ mem_range_self y
  let j : N.model.carrier → U := fun y => ⟨N.forward y, hNU (yI y)⟩
  have hj : Qm (𝓡 3) (𝓡 3) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff U j).mp N.aa6
  have hcomp : (Subtype.val : U → M) ∘ j = N.forward := rfl
  have hpull : bax gU j = bax g N.forward := by
    funext y v
    have hd := mfderiv_comp y
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (j y))
      (hj.mdifferentiable (by simp) y)
    rw [hcomp] at hd
    have hv (w : Qg (𝓡 3) y) :
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) (j y)
          (mfderiv (𝓡 3) (𝓡 3) j y w) = mfderiv (𝓡 3) (𝓡 3) N.forward y w :=
      (congrArg (fun A => A w) hd).symm
    have h := d7 (j y) (mfderiv (𝓡 3) (𝓡 3) j y (v 0))
      (mfderiv (𝓡 3) (𝓡 3) j y (v 1))
    rw [hv, hv] at h
    exact h.symm
  refine {
    epsilon_pos := N.epsilon_pos
    basepoint := ⟨N.basepoint, hNU hbase⟩
    carrier := (Subtype.val : U → M) ⁻¹' N.carrier
    arX := ?_
    compact := Topology.IsInducing.subtypeVal.isCompact_preimage' N.compact
      (by simpa only [Subtype.range_coe] using hNU)
    model := N.model
    bSX := N.bSX
    ctt := N.ctt
    afY := N.afY
    aCP := N.aCP
    bPl := N.bPl
    forward := j
    inverse := fun x => N.inverse x.val
    bPm := ?_
    az5 := ?_
    aa6 := hj
    yF := N.yF.comp contMDiff_subtype_val.contMDiffOn (fun _ hx => hx)
    tA := N.tA
    z7 := fun x hx => Subtype.ext (N.z7 hx)
    scale := N.scale
    iO := N.iO
    aj0 := ?_ }
  · rw [aho.izu
      (⟨N.basepoint, hNU hbase⟩ : U) (by simpa only [← N.arX] using hNU)]
    rw [N.arX]
    rfl
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact yI y
    · intro hx
      exact ⟨N.inverse x.val, Subtype.ext (N.z7 hx)⟩
  · exact Topology.IsOpenEmbedding.of_comp j U.isOpen.isOpenEmbedding_subtypeVal
      (hcomp ▸ N.az5)
  · rw [hpull]
    exact N.aj0
@[simp] theorem afkE (N : amn g epsilon) (U : Opens M)
    (hNU : N.carrier ⊆ U) (gU : RiemannianMetric 3 U)
    (d7 : ∀ (x : U) (v w : Qg (𝓡 3) x),
      g.inner (x : M) (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x w) = gU.inner x v w) :
    (N.cAk U hNU gU d7).carrier = (Subtype.val : U → M) ⁻¹' N.carrier := rfl
end amn
namespace a5T
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {F : uO.{u}} {T : ℝ}
def pSN (R : a5T F T M)
    (t : ℝ) (ht : t ∈ Ico R.kQ T) {epsilon : ℝ}
    (N : amn (F.metric t) epsilon) :
    amn (R.flow.metric t) epsilon :=
  N.boV (R.jWB t ht)
theorem x1G (R : a5T F T M)
    (t : ℝ) (ht : t ∈ Ico R.kQ T) {epsilon : ℝ}
    (N : amn (F.metric t) epsilon) {x : M}
    (hx : R.forward t ht x ∈ N.carrier) :
    (R.pSN t ht N).carrier = connectedComponent x := by
  change R.ase t ht ⁻¹' N.carrier = connectedComponent x
  have hc := connectedComponent_eq (N.arX ▸ hx)
  rw [N.arX, hc]
  exact (M48.preimage_connectedComponent (R.ase t ht).toHomeomorph
    (R.forward t ht x)).trans (congrArg connectedComponent (R.tA t ht x))
end a5T
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
theorem x0s :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active,
          ∃ (D : Qn (𝓡 3) (𝓡 3) M M ∞) (K : Set M),
            Qk K ∧ K ⊆ C.aeA ∧
            (∀ x, x ∉ K → D x = x) ∧
            D '' (C.aeA : Set M) = C.aeA ∧
            D '' (C.b9 i).lK = (C.b9 j).lK := by
  obtain ⟨ε₀, hε₀, cQ, sO⟩ := d9.pSe.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε
  let R (i j : ℤ) : Prop :=
    ∃ (D : Qn (𝓡 3) (𝓡 3) M M ∞) (K : Set M),
      Qk K ∧ K ⊆ C.aeA ∧
      (∀ x, x ∉ K → D x = x) ∧
      D '' (C.b9 i).lK = (C.b9 j).lK
  have hrefl (i : ℤ) : R i i :=
    ⟨Diffeomorph.refl (𝓡 3) M ∞, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl, by simp⟩
  have hsymm {i j : ℤ} (h : R i j) : R j i := by
    obtain ⟨D, K, hK, hKU, hfix, hs⟩ := h
    refine ⟨D.symm, K, hK, hKU, ?_, ?_⟩
    · intro x hx
      exact (congrArg D.symm (hfix x hx)).symm.trans (D.symm_apply_apply x)
    · rw [← hs]
      exact D.toEquiv.symm_image_image _
  have adx {i j k : ℤ} (hij : R i j) (hjk : R j k) : R i k := by
    obtain ⟨D, K, hK, hKU, aUU, hD⟩ := hij
    obtain ⟨F, L, hL, hLU, arE, hF⟩ := hjk
    refine ⟨D.trans F, K ∪ L, hK.union hL, union_subset hKU hLU, ?_, ?_⟩
    · intro x hx
      change F (D x) = x
      rw [aUU x (fun h => hx (Or.inl h)), arE x (fun h => hx (Or.inr h))]
    · change (F ∘ D) '' (C.b9 i).lK = (C.b9 k).lK
      rw [image_comp, hD, hF]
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
    obtain ⟨D, K, hK, hKU, hfix, hs⟩ := sO
      (C.b9 (i + 1)) (C.b9 i) (he'.symm ▸ hε) (he.symm ▸ hε) ha hmem
    exact ⟨D, K, hK, hKU.trans (union_subset (hsub _ hi') (hsub _ hi)), hfix, hs⟩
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
  obtain ⟨D, K, hK, hKU, hfix, hs⟩ := hR
  exact ⟨D, K, hK, hKU, hfix,
    aEd.fn5 D.toHomeomorph
      (fun x hx => hfix x (fun h => hx (hKU h))), hs⟩
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff
namespace Poincare
open PoincareMT
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem z1f
    (c : Qj e8 E3)
    (hc : Qi CylModel (𝓡 3) ∞ c c.source)
    (hci : Qi (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ)
    (hsource : (univ : Set aZ) ×ˢ Ioo (-δ) δ ⊆ c.source)
    (hzero : ∀ q : aZ, c (q, 0) = (q : E3))
    (mo : ∀ (q : aZ) (t : ℝ), 0 < t → t < δ → 1 < ‖c (q, t)‖)
    (R : ℝ) (hR : 0 < R) :
    ∃ (η : ℝ) (F : Qn (𝓡 3) (𝓡 3) E3 E3 ∞),
      0 < η ∧ η < δ ∧ η < R ∧
      F '' closedBall 0 1 = closedBall 0 1 ∧
      (∀ p : e8, |p.2| < η →
        F (Real.exp p.2 • (p.1 : E3)) = c p) ∧
      (∀ x : E3, ‖x‖ ≤ Real.exp (-R) ∨ Real.exp R ≤ ‖x‖ → F x = x) := by
  obtain ⟨η, D, hη, hηδ, hηR, hagree, hout⟩ :=
    z1g c hc hci hδ hsource hzero mo R hR
  have asP (q : aZ) : D (q, 0) = (q, 0) := by
    apply bBi.injective
    apply Subtype.ext
    simpa [j85, hzero] using
      hagree (q, 0) (by simpa using hη)
  obtain ⟨F, hball, hF, cQ⟩ :=
    z1h D R
      (fun p hp => hout p (by have := neg_le_abs p.2; linarith)) asP
  have ad6 (p : e8) (hp : |p.2| < η) :
      F (Real.exp p.2 • (p.1 : E3)) = c p := (hF p).trans (hagree p hp)
  have hfix (x : E3) (hx : ‖x‖ ≤ Real.exp (-R) ∨ Real.exp R ≤ ‖x‖) : F x = x := by
    by_cases hx0 : x = 0
    · subst x
      exact cQ 0 (by simpa using Real.exp_pos (-R))
    · let p := bBi.symm ⟨x, hx0⟩
      have hp : Real.exp p.2 • (p.1 : E3) = x :=
        congrArg Subtype.val (bBi.apply_symm_apply ⟨x, hx0⟩)
      have hnorm : ‖x‖ = Real.exp p.2 := by
        rw [← hp, norm_smul]
        simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hbound : R ≤ |p.2| := by
        rw [hnorm] at hx
        rcases hx with hx | hx
        · have := Real.exp_le_exp.mp hx
          have := neg_le_abs p.2
          linarith
        · exact (Real.exp_le_exp.mp hx).trans (le_abs_self p.2)
      calc
        F x = F (Real.exp p.2 • (p.1 : E3)) := congrArg F hp.symm
        _ = Real.exp (D p).2 • ((D p).1 : E3) := hF p
        _ = x := by rw [hout p hbound]; exact hp
  exact ⟨η, F, hη, hηδ, hηR, hball, ad6, hfix⟩
end Poincare
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace IsManifold
open scoped Manifold ContDiff Topology
namespace PoincareMT.bUE
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem z2R
    (F : aZ → vG)
    (hF : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ F)
    (p : Qj vG E3)
    (hp : Qi (𝓡 3) (𝓡 3) ∞ p p.source)
    (hpi : Qi (𝓡 3) (𝓡 3) ∞ p.symm p.target)
    (hFs : ∀ q, F q ∈ p.source) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun q => p (F q)) := by
  have hsm : Qm (𝓡 2) (𝓡 3) ∞ (fun q => p (F q)) := by
    intro q
    exact (hp.contMDiffAt (p.open_source.mem_nhds (hFs q))).comp q (hF.contMDiff q)
  refine ⟨?_, (hsm.continuous.isClosedEmbedding ?_).isEmbedding⟩
  · have ajq := hF.isImmersion
    refine ⟨ajq.complement, inferInstance, inferInstance, ?_⟩
    intro q
    have hi := ajq.isImmersionOfComplement_complement q
    have lC : p.symm.trans hi.codChart ∈ maximalAtlas (𝓡 3) ∞ E3 := by
      apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · exact (contMDiffOn_of_mem_maximalAtlas hi.codChart_mem_maximalAtlas).comp
          (hpi.mono inter_subset_left) inter_subset_right
      · exact hp.comp
          ((contMDiffOn_symm_of_mem_maximalAtlas hi.codChart_mem_maximalAtlas).mono
            inter_subset_left) inter_subset_right
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      hsm.continuous.continuousAt hi.equiv hi.domChart (p.symm.trans hi.codChart)
      hi.mem_domChart_source ?_ hi.domChart_mem_maximalAtlas lC ?_
    · refine ⟨p.map_source (hFs q), ?_⟩
      change p.symm (p (F q)) ∈ hi.codChart.source
      rw [p.left_inv (hFs q)]
      exact hi.mem_codChart_source
    · intro y hy
      convert hi.writtenInCharts hy using 1
      dsimp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe]
      change hi.codChart (p.symm (p (F ((hi.domChart.extend (𝓡 2)).symm y)))) = _
      rw [p.left_inv (hFs _)]
      rfl
  · intro q w hqw
    exact hF.isEmbedding.injective (p.injOn (hFs q) (hFs w) hqw)
theorem qCj
    (F : aZ → vG)
    (hF : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ F)
    (a : vG) (ha : a ∉ range F) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ e : Qj e8 vG,
        e.source = univ ×ˢ Ioo (-δ) δ ∧
        e.target ⊆ {a}ᶜ ∧
        Qi CylModel (𝓡 3) ∞ e e.source ∧
        Qi (𝓡 3) CylModel ∞ e.symm e.target ∧
        ∀ q : aZ, e (q, 0) = F q := by
  let p := aK0 a
  have hps : p.source = {a}ᶜ := cUG a
  have hpt : p.target = univ := c36 a
  have hp := contMDiffOn_of_mem_maximalAtlas (c37 a)
  have hpi := contMDiffOn_symm_of_mem_maximalAtlas (c37 a)
  have hFs (q : aZ) : F q ∈ p.source := by
    rw [hps]
    intro h
    exact ha ⟨q, mem_singleton_iff.mp h⟩
  obtain ⟨b, hbs, _, hb, hbi, hbF⟩ := Poincare.Manifold.kG.zuM
    (fun q => p (F q)) (z2R F hF p hp hpi hFs)
  let j := (Poincare.bDJ.toOpenPartialHomeomorph.trans b).trans p.symm
  have cQ3 (q : aZ) : (q, (0 : ℝ)) ∈ j.source := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (q, (0 : ℝ)) ∈ Poincare.bDJ.source
      simp
    · change Poincare.bDJ (q, 0) ∈ b.source
      simpa only [Poincare.mx2,
        Poincare.iJU] using hbs q.property
    · change b (Poincare.bDJ (q, 0)) ∈ p.target
      rw [hpt]
      exact mem_univ _
  have hj : Qi CylModel (𝓡 3) ∞ j j.source := hpi.comp
    (hb.comp (Poincare.bDJ.contMDiffOn.mono
      (fun _ hz => hz.1.1)) (fun _ hz => hz.1.2)) (fun _ hz => hz.2)
  have hji : Qi (𝓡 3) CylModel ∞ j.symm j.target :=
    (Poincare.bDJ.symm.contMDiffOn.comp
      (hbi.mono inter_subset_left) inter_subset_right).comp
      (hp.mono inter_subset_left) inter_subset_right
  let W : Opens e8 := ⟨j.source, j.open_source⟩
  obtain ⟨δ, hδ, hδs⟩ := aOB.dn3 W cQ3
  let V : Set e8 := univ ×ˢ Ioo (-δ) δ
  have hVs : V ⊆ j.source := fun z hz => hδs z (abs_lt.mpr hz.2)
  let e := j.restrOpen V (isOpen_univ.prod isOpen_Ioo)
  have hes : e.source = V := inter_eq_right.mpr hVs
  refine ⟨δ, hδ, e, hes, ?_, hj.mono inter_subset_left, hji.mono inter_subset_left, ?_⟩
  · intro x hx
    exact hps.subset hx.1.1
  · intro q
    change p.symm (b (Poincare.bDJ (q, 0))) = F q
    rw [Poincare.mx2, Poincare.iJU,
      hbF, p.left_inv (hFs q)]
end PoincareMT.bUE
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qa M]
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T3Space M]
  {g : RiemannianMetric 3 M}
structure boW (C : nJ g) (H : avV g)
    (T : aaz g C.epsilon) : Prop where
  bJc : 0 ∈ T.shape.active
  nonnegative : ∀ j ∈ T.shape.active, 0 ≤ j
  bPP : T.b9 0 = C.j9
  axq : T.axq ⊆ insert C.j9 H.vP
  centers : ∀ j ∈ T.shape.active, 0 < j → (T.b9 j).center ∈ H.X \ C.carrier
  separating : ∀ j ∈ T.shape.active, (T.b9 j).IsSeparating
  dpc : T.fS8
theorem pd9 (C : nJ g)
    (H : avV g) (hsep : C.j9.IsSeparating) :
    ∃ T : aaz g C.epsilon,
      C.boW H T ∧ T.shape = .finite 0 0 := by
  have initial (ε : ℝ) (he : C.j9.epsilon = ε) :
      ∃ T : aaz g ε,
        T.shape = .finite 0 0 ∧ T.b9 = (fun _ => C.j9) ∧
          T.axq = {C.j9} := by
    subst ε
    exact ⟨aaz.singleton C.j9, rfl, rfl, rfl⟩
  obtain ⟨T, hshape, ach, hsource⟩ := initial C.epsilon C.afa
  refine ⟨T, ?_, hshape⟩
  constructor
  · simp [hshape, ae6.active]
  · intro j hj
    simp only [hshape, ae6.active, mem_Icc] at hj
    exact hj.1
  · rw [ach]
  · rw [hsource]
    exact singleton_subset_iff.mpr (mem_insert _ _)
  · intro j hj hjpos
    simp only [hshape, ae6.active, mem_Icc] at hj
    omega
  · intro j _
    simpa only [ach] using hsep
  · intro j hj b53
    simp only [hshape, ae6.active, mem_Icc] at hj b53
    omega
theorem adtP {ι : Type*} [Nonempty ι]
    (C : nJ g) (H : avV g)
    (T : ι → aaz g C.epsilon)
    (hdir : Directed aaz.IsExtension T)
    (dRl : ∀ n, C.boW H (T n)) :
    ∃ L : aaz g C.epsilon,
      C.boW H L ∧ ∀ n, (T n).IsExtension L := by
  classical
  obtain ⟨L, aaD, hsource, hext, _⟩ :=
    aaz.pea T hdir
  have agz (j : ℤ) (hj : j ∈ L.shape.active) :
      ∃ n, j ∈ (T n).shape.active := by
    rw [aaD] at hj
    exact mem_iUnion.mp hj
  let n₀ : ι := Classical.choice inferInstance
  refine ⟨L, ?_, hext⟩
  constructor
  · exact (hext n₀).1 (dRl n₀).bJc
  · intro j hj
    obtain ⟨n, hn⟩ := agz j hj
    exact (dRl n).nonnegative j hn
  · rw [← (hext n₀).2.2 0 (dRl n₀).bJc]
    exact (dRl n₀).bPP
  · intro N hN
    rw [hsource] at hN
    obtain ⟨n, hn⟩ := mem_iUnion.mp hN
    exact (dRl n).axq hn
  · intro j hj hjpos
    obtain ⟨n, hn⟩ := agz j hj
    rw [← (hext n).2.2 j hn]
    exact (dRl n).centers j hn hjpos
  · intro j hj
    obtain ⟨n, hn⟩ := agz j hj
    rw [← (hext n).2.2 j hn]
    exact (dRl n).separating j hn
  · intro j hj b53
    obtain ⟨n, hn⟩ := agz j hj
    obtain ⟨m, hm⟩ := agz (j + 1) b53
    obtain ⟨p, hnp, hmp⟩ := hdir n m
    have hpj := hnp.1 hn
    have jHS := hmp.1 hm
    rw [← (hext p).2.2 j hpj, ← (hext p).2.2 (j + 1) jHS]
    exact (dRl p).dpc j hpj jHS
theorem adtQ (C : nJ g)
    (H : avV g) (hsep : C.j9.IsSeparating) :
    ∃ T : aaz g C.epsilon,
      C.boW H T ∧
      ∀ S : aaz g C.epsilon,
        C.boW H S → T.IsExtension S → S.IsExtension T := by
  classical
  let A := {T : aaz g C.epsilon // C.boW H T}
  have : Nonempty A := by
    obtain ⟨T, hT, _⟩ := C.pd9 H hsep
    exact ⟨⟨T, hT⟩⟩
  let r : A → A → Prop := fun T S => T.1.IsExtension S.1
  have hbound (s : Set A) (hs : IsChain r s) (hne : s.Nonempty) :
      ∃ L : A, ∀ T ∈ s, r T L := by
    let : Nonempty s := hne.to_subtype
    have hdir : Directed aaz.IsExtension (fun T : s => T.1.1) := by
      intro T S
      by_cases he : T.1 = S.1
      · refine ⟨S, ?_, aaz.IsExtension.refl _⟩
        simpa only [he] using aaz.IsExtension.refl S.1.1
      · rcases hs T.2 S.2 he with hTS | hST
        · exact ⟨S, hTS, aaz.IsExtension.refl _⟩
        · exact ⟨T, aaz.IsExtension.refl _, hST⟩
    obtain ⟨L, hL, hext⟩ := C.adtP H
      (fun T : s => T.1.1) hdir (fun T => T.1.2)
    exact ⟨⟨L, hL⟩, fun T hT => hext ⟨T, hT⟩⟩
  obtain ⟨T, hT⟩ := exists_maximal_of_nonempty_chains_bounded hbound
    (fun hTS hSU => aaz.IsExtension.trans hTS hSU)
  exact ⟨T.1, T.2, fun S hS hTS => hT ⟨S, hS⟩ hTS⟩
theorem pei :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (H : avV g), H.epsilon ≤ ε₀ →
        ∀ C : nJ g, C ∈ H.caps →
          ∃ T : aaz g C.epsilon,
            C.boW H T ∧
            ∀ S : aaz g C.epsilon,
              C.boW H S → T.IsExtension S → S.IsExtension T := by
  obtain ⟨ε₁, hε₁, _, hsep⟩ := lE4.{u}
  refine ⟨min ε₁ (1 / 1000), lt_min hε₁ (by norm_num), min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g H hH C hC
  exact C.adtQ H
    (hsep C ((H.aPS C hC).trans_le (hH.trans (min_le_left _ _))))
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
  [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [T2Space M] in
private theorem ads6 (C : nJ g) :
    Disjoint C.core (closure C.j9.carrier) := by
  rw [disjoint_left]
  intro x hx hcl
  obtain ⟨y, aMC, cRA⟩ := mem_closure_iff.mp hcl C.core C.d9s hx
  exact disjoint_left.mp C.byD (C.aUF aMC) cRA
theorem l5C :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [Qe M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ a : ℝ, a ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ →
          Disjoint C.vQ (closure (C.j9.region a C.epsilon⁻¹)) := by
  obtain ⟨ε₁, hε₁, cQ, w7⟩ :=
    d9.pfr.{u}
  obtain ⟨ε₂, hε₂, _, abH⟩ := rWw.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε
  have hr : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have hrad : (0.75 : ℝ) * C.epsilon⁻¹ < C.tZ.epsilon⁻¹ := by
    rw [C.aA0]
    linarith
  have hneg := abH C (hε.trans (min_le_right _ _))
  have ads7 := (C.tZ.dDv hrad).of_isClosed_subset
    isClosed_closure hneg
  have eIY := hneg.trans
    ((C.tZ.bAR hrad).trans C.aEz)
  have aiw : Disjoint C.vQ
      (closure (C.j9.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹)) := by
    rw [disjoint_left]
    intro x hx hxp
    have ads8 : x ∉ C.core := fun hxc => disjoint_left.mp C.ads6 hxc
      (closure_mono (C.j9.bW9 _ _) hxp)
    have eJ3 : x ∈ C.aa4 :=
      C.ggT.symm ▸ ⟨hx, ads8⟩
    have hpos := w7 C.j9 C.tZ
      (C.afa.trans_le (hε.trans (min_le_left _ _)))
      (C.aA0.trans C.afa.symm)
      ⟨x, by simpa only [C.afa] using hxp,
        C.ar5 ▸ eJ3⟩
    rw [C.afa, C.aA0] at hpos
    have ads9 := (C.tZ.dDv hrad).of_isClosed_subset
      isClosed_closure hpos
    have eH9 := hpos.trans
      ((C.tZ.bAR hrad).trans C.aEz)
    let K := C.j9.cO ''
      (univ ×ˢ Icc (-C.epsilon⁻¹ / 2) (C.epsilon⁻¹ / 2))
    have hlo : -C.j9.epsilon⁻¹ < -C.epsilon⁻¹ / 2 := by
      rw [C.afa]; linarith
    have hhi : C.epsilon⁻¹ / 2 < C.j9.epsilon⁻¹ := by
      rw [C.afa]; linarith
    have hK := C.j9.aOz hlo hhi
    have hKsub : K ⊆ C.carrier := by
      rintro _ ⟨z, hz, rfl⟩
      exact C.aoh (C.j9.acj
        ⟨mem_univ _, hlo.trans_le hz.2.1, hz.2.2.trans_lt hhi⟩)
    have hcover : C.carrier =
        (C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2))) ∪
          (K ∪ closure (C.j9.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹)) := by
      apply Subset.antisymm
      · intro y hy
        rcases C.b1R ▸ hy with lP | j6
        · exact Or.inl (Or.inl lP)
        · have jU := (C.j9.aa3 y j6).2
          rw [C.afa] at jU
          by_cases hn : (C.j9.dD y).2 < -C.epsilon⁻¹ / 2
          · exact Or.inl (Or.inr (subset_closure ⟨j6, jU.1, hn⟩))
          · by_cases hp : C.epsilon⁻¹ / 2 < (C.j9.dD y).2
            · exact Or.inr (Or.inr (subset_closure ⟨j6, hp, jU.2⟩))
            · exact Or.inr (Or.inl ⟨C.j9.dD y,
                ⟨mem_univ _, le_of_not_gt hn, le_of_not_gt hp⟩,
                C.j9.aif j6⟩)
      · exact union_subset (union_subset C.a3e eIY)
          (union_subset hKsub eH9)
    exact C.dcu
      (hcover ▸ (C.aCB.union ads7).union (hK.union ads9))
  intro a ha
  let b := max a (C.epsilon⁻¹ / 2)
  let K := C.j9.cO '' (univ ×ˢ Icc a b)
  have hlo : -C.j9.epsilon⁻¹ < a := by simpa only [C.afa] using ha.1
  have hhi : b < C.j9.epsilon⁻¹ := by
    rw [C.afa]
    exact max_lt ha.2 (by linarith)
  have hK := C.j9.aOz hlo hhi
  have hKsub : K ⊆ C.j9.carrier := by
    rintro _ ⟨z, hz, rfl⟩
    exact C.j9.acj ⟨mem_univ _, hlo.trans_le hz.2.1, hz.2.2.trans_lt hhi⟩
  have hreg : C.j9.region a C.epsilon⁻¹ ⊆
      K ∪ C.j9.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹ := by
    intro y hy
    by_cases hp : C.epsilon⁻¹ / 2 < (C.j9.dD y).2
    · exact Or.inr ⟨hy.1, hp, hy.2.2⟩
    · exact Or.inl ⟨C.j9.dD y,
        ⟨mem_univ _, hy.2.1.le, (le_of_not_gt hp).trans (le_max_right _ _)⟩,
        C.j9.aif hy.1⟩
  rw [disjoint_left]
  intro x hx hxp
  have h := closure_mono hreg hxp
  rw [closure_union, hK.isClosed.closure_eq] at h
  exact h.elim
    (fun hKx => disjoint_left.mp C.byD hx (hKsub hKx))
    (fun hQx => disjoint_left.mp aiw hx hQx)
omit [T2Space M] in
private theorem g1G (C : nJ g) {a b : ℝ}
    (hab : a < b) {x : M} (hx : x ∈ C.j9.carrier) :
    x ∈ closure (C.j9.region a b) ↔
      a ≤ (C.j9.dD x).2 ∧ (C.j9.dD x).2 ≤ b := by
  have himage : C.j9.aMz.symm.IsImage
      (C.j9.region a b) ((univ : Set aZ) ×ˢ Ioo a b) := by
    intro y hy
    change (C.j9.dD y).1 ∈ univ ∧
      (C.j9.dD y).2 ∈ Ioo a b ↔
        y ∈ C.j9.carrier ∧ a < (C.j9.dD y).2 ∧
          (C.j9.dD y).2 < b
    simp only [mem_univ, true_and, mem_Ioo, show y ∈ C.j9.carrier from hy]
  have h := himage.closure.apply_mem_iff hx
  change C.j9.dD x ∈ closure ((univ : Set aZ) ×ˢ Ioo a b) ↔
    x ∈ closure (C.j9.region a b) at h
  simpa only [closure_prod_eq, closure_univ, closure_Ioo hab.ne,
    mem_prod, mem_univ, true_and, mem_Icc] using h.symm
private theorem adta (C : nJ g)
    {a : ℝ} (ha : -C.epsilon⁻¹ < a) {x : M} (hx : x ∈ C.aa4) :
    x ∈ closure (C.j9.region (-C.epsilon⁻¹) a) := by
  have aiw : x ∈ closure (C.j9.reversed.region
      (C.j9.reversed.epsilon⁻¹ / 2) C.j9.reversed.epsilon⁻¹) := by
    simpa only [d9.a26, d9.b1u,
      C.afa, neg_div] using C.aUy hx
  have hout : x ∉ C.j9.reversed.carrier :=
    fun h => disjoint_left.mp C.byD (C.boX hx) h
  have h := C.j9.reversed.jLn aiw hout
    (b := -a) (by rw [d9.a26, C.afa]; linarith)
  simpa only [d9.a26, d9.b1u,
    C.afa, neg_neg] using h
theorem dTm :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ a : ℝ, a ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ →
          let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) a)
          IsCompact K ∧ K ⊆ C.carrier ∧
            interior K = C.vQ ∪ C.j9.region (-C.epsilon⁻¹) a ∧
            frontier K = range (fun q : aZ => C.j9.cO (q, a)) ∧
            IsConnected (interior K) ∧ C.vQ ⊆ interior K := by
  obtain ⟨ε₁, hε₁, cQ, hcompact⟩ := ntd.{u}
  obtain ⟨ε₂, hε₂, _, mo⟩ := l5C.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε a ha
  let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) a)
  obtain ⟨hK, hKsub⟩ := hcompact C (hε.trans (min_le_left _ _)) a ha.2
  have hdisj := mo C (hε.trans (min_le_right _ _)) a ha
  have bQc : K = C.carrier \ C.j9.region a C.epsilon⁻¹ := by
    ext x
    constructor
    · intro hx
      refine ⟨hKsub hx, ?_⟩
      intro hpos
      rcases hx with lP | hneg
      · exact disjoint_left.mp C.byD lP hpos.1
      · have hax := (C.g1G ha.1 hpos.1).mp hneg
        exact (not_lt_of_ge hax.2) hpos.2.1
    · rintro ⟨hx, eUx⟩
      rcases C.b1R ▸ hx with lP | j6
      · exact Or.inl lP
      · have hdom := (C.j9.aa3 x j6).2
        rw [C.afa] at hdom
        have hax : (C.j9.dD x).2 ≤ a := by
          by_contra h
          exact eUx ⟨j6, lt_of_not_ge h, hdom.2⟩
        exact Or.inr ((C.g1G ha.1 j6).mpr ⟨hdom.1.le, hax⟩)
  have fIg : interior K = C.carrier \ closure (C.j9.region a C.epsilon⁻¹) := by
    rw [bQc, sdiff_eq, interior_inter, C.rO.interior_eq, interior_compl]
    rfl
  have hinterior : interior K = C.vQ ∪ C.j9.region (-C.epsilon⁻¹) a := by
    rw [fIg]
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      rcases C.b1R ▸ hx with lP | j6
      · exact Or.inl lP
      · have hdom := (C.j9.aa3 x j6).2
        rw [C.afa] at hdom
        have hax : (C.j9.dD x).2 < a := by
          by_contra h
          exact hn ((C.g1G ha.2 j6).mpr ⟨le_of_not_gt h, hdom.2.le⟩)
        exact Or.inr ⟨j6, hdom.1, hax⟩
    · rintro (lP | hneg)
      · exact ⟨C.a3e lP, fun h => disjoint_left.mp hdisj lP h⟩
      · refine ⟨C.aoh hneg.1, ?_⟩
        intro h
        exact (not_lt_of_ge ((C.g1G ha.2 hneg.1).mp h).1) hneg.2.2
  have afW : frontier K =
      range (fun q : aZ => C.j9.cO (q, a)) := by
    rw [frontier, hK.isClosed.closure_eq, hinterior]
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      have hxC := hKsub hx
      have j6 : x ∈ C.j9.carrier :=
        (C.b1R ▸ hxC).resolve_left (fun h => hn (Or.inl h))
      have hdom := (C.j9.aa3 x j6).2
      rw [C.afa] at hdom
      have hneg : x ∈ closure (C.j9.region (-C.epsilon⁻¹) a) :=
        hx.resolve_left (fun h => hn (Or.inl h))
      have hle := ((C.g1G ha.1 j6).mp hneg).2
      have heq : (C.j9.dD x).2 = a := by
        apply le_antisymm hle
        by_contra h
        exact hn (Or.inr ⟨j6, hdom.1, lt_of_not_ge h⟩)
      refine ⟨(C.j9.dD x).1, ?_⟩
      have hz : ((C.j9.dD x).1, a) = C.j9.dD x :=
        Prod.ext rfl heq.symm
      change C.j9.cO ((C.j9.dD x).1, a) = x
      rw [hz, C.j9.aif j6]
    · rintro ⟨q, rfl⟩
      have hqa : (q, a) ∈ C.j9.acG :=
        ⟨mem_univ _, by simpa only [C.afa] using ha⟩
      have j6 := C.j9.acj hqa
      refine ⟨Or.inr ((C.g1G ha.1 j6).mpr ?_), ?_⟩
      · rw [C.j9.aib hqa]
        exact ⟨ha.1.le, le_rfl⟩
      · rintro (lP | hneg)
        · exact disjoint_left.mp C.byD lP j6
        · have hlt := hneg.2.2
          rw [C.j9.aib hqa] at hlt
          exact lt_irrefl a hlt
  have hconn : IsConnected (C.vQ ∪ C.j9.region (-C.epsilon⁻¹) a) := by
    let x := C.tZ.center
    have hxB : x ∈ C.aa4 :=
      C.ar5.symm ▸ C.tZ.aay
    have aj8 := C.boX hxB
    have cEr := C.adta ha.1 hxB
    have hneg := C.j9.aXh
      (by rw [C.afa]) (by rw [C.afa]; exact ha.2.le) ha.1
    have gWt : IsConnected (insert x (C.j9.region (-C.epsilon⁻¹) a)) :=
      hneg.subset_closure (subset_insert _ _) (insert_subset cEr subset_closure)
    have hu := C.jXF.union ⟨x, aj8, by simp⟩ gWt
    rw [union_insert] at hu
    have hxU : x ∈ C.vQ ∪ C.j9.region (-C.epsilon⁻¹) a := Or.inl aj8
    rw [Set.insert_eq_of_mem hxU] at hu
    exact hu
  exact ⟨hK, hKsub, hinterior, afW, hinterior.symm ▸ hconn,
    hinterior.symm ▸ subset_union_left⟩
end PoincareMT.nJ
end
