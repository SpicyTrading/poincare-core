/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Data.Int.Init
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import PoincareCore.Part434
import PoincareCore.Part435
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => MeasurableSpace
local notation:max "Qe" => OpenPartialHomeomorph
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => IsManifold
local notation:max "Qh" => BorelSpace
local notation:max "Qi" => IsCompact
local notation:max "Qj" => TangentSpace
local notation:max "Qk" => ContDiffOn
local notation:max "Ql" => Diffeomorph
local notation:max "Qm" => ContMDiff
local notation:max "Qn" => DifferentiableAt
local notation:max "Qo" => ContDiff
local notation:max "Qp" => ContMDiffAt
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
  [Qc (Qb ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
theorem ovs (F : bY n M (Icc a b))
    (c : Bool → ℝ → ℝ → M) (hc : ∀ u, akG F (c u) (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (sigma : Bool → aZI)
    (oO : ∀ u, Qo ℝ 1 (sigma u).map)
    (A : agw (F.metric t)
      ((fun x => c false x t) ∘ (sigma false).map)
      ((fun x => c true x t) ∘ (sigma true).map))
    {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt (F.metric t)
      (fun x => c false x t) (fun x => c true x t))
    (hAc : Qf (𝓡 2) (𝓡 n) 1 A.map S)
    (hAi : Qf (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ (F.metric t) A.map p 0 0 =
        r⁻¹ * xZ (F.metric t) A.map p 1 1 ∧
      xZ (F.metric t) A.map p 0 1 = 0)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    {K R : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ p ∈ ay3, (F.connection t).oH (A.map p)
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (0 : Fin 2) 1))
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (1 : Fin 2) 1)) ≤ K)
    (m5 : ∀ (q : M) (v : Qj (𝓡 n) q),
      -(F.connection t).e4 q v v ≤ R * (F.metric t).inner q v v) :
    ∀ eta : ℝ, 0 < eta → ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ B : agw (F.metric (t + h))
          (fun x => c false x (t + h)) (fun x => c true x (t + h)),
        B.area ≤ A.area + h * ((K + 2 * R) * A.area + eta) := by
  have hAd : Qf (𝓡 2) (𝓡 n) 1 A.map pJ :=
    hAc.mono (fun _ hp => hp.2.2)
  obtain ⟨epsilon, hepsilon, htime, v, hbase, -, -, -, em0, uuZ, acg, hder⟩ :=
    uu0 F (hc false) (hc true) ht
      (sigma false) (sigma true) (oO false) (oO true) A hAd hAi hr ai4 aD2
  let energy := fun s => ∫ p in pJ,
    aE9 (F.metric (t + s)) r (v s) p
  let asX := r⁻¹ * ∫ x in Icc (0 : ℝ) c9,
    bCy (F.metric t) v 1 (g8 x 1) -
      bCy (F.metric t) v 1 (g8 x 0)
  let T := fun p =>
    r * (F.connection t).e4 (A.map p)
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) +
    r⁻¹ * (F.connection t).e4 (A.map p)
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  let d := asX - ∫ p in pJ, T p
  have hd : HasDerivAt energy d 0 := by
    dsimp only at hder
    rw [show v 0 = A.map from funext hbase] at hder
    exact hder
  have aev (u : Bool) (x : ℝ) :
      jV (n := n) (fun s => v s (g8 x (if u then 1 else 0))) 0 =
        adK F (c u) t ((sigma u).map x) := by
    cases u
    · exact em0 x
    · exact uuZ x
  have aqc : asX ≤ K * A.area :=
    (uu1 F c hc ht sigma oO A hr ai4 hAc hAi
      aD2 hinj hK hsec v hbase aev).2
  have hR : -(∫ p in pJ, T p) ≤ 2 * R * A.area :=
    uuQ (F.connection t) A hr hAd aD2 m5
  have apU : d ≤ (K + 2 * R) * A.area := by
    dsimp only [d]
    nlinarith only [aqc, hR]
  have hcenter : energy 0 = A.area := by
    dsimp only [energy]
    rw [add_zero, show v 0 = A.map from funext hbase]
    exact h6K A hr aD2
  have aMu (s : ℝ) (hs : s ∈ Ioo (-epsilon) epsilon) :
      ∃ B : agw (F.metric (t + s))
          (fun x => c false x (t + s)) (fun x => c true x (t + s)),
        B.area ≤ energy s := by
    obtain ⟨B, hmap, -⟩ := acg s hs (F.metric (t + s))
    have hB := B.oug hr (B.fJ6 r)
    have hE : (∫ p in pJ,
        aE9 (F.metric (t + s)) r B.map p) = energy s :=
      integral_congr_ae (h6L (F.metric (t + s)) r hmap)
    obtain ⟨C, hC⟩ := oua F (hc false) (hc true)
      (Ioo_subset_Icc_self (htime s hs)) (sigma false) (sigma true) B
    exact ⟨C, hC.trans_le (hB.trans_eq hE)⟩
  have hquot : Tendsto (fun h => (energy h - energy 0) / h) (𝓝[>] 0) (𝓝 d) := by
    simpa only [zero_add, smul_eq_mul, ← div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have cQ : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo (-epsilon) epsilon :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, hepsilon⟩)
  intro eta jh
  have ae3 := hquot.eventually (Iio_mem_nhds (lt_add_of_pos_right d jh))
  filter_upwards [ae3, cQ, self_mem_nhdsWithin] with h hh hs hpos
  obtain ⟨B, hB⟩ := aMu h hs
  refine ⟨B, hB.trans ?_⟩
  have hdiff := (div_le_iff₀ hpos).mp hh.le
  rw [hcenter] at hdiff
  have hinc := mul_le_mul_of_nonneg_left apU hpos.le
  linarith
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem uuk
    {eta rho : ℝ → ℝ} (jh : Qo ℝ ∞ eta)
    (p8 : Function.Periodic eta c9)
    (jD : Qo ℝ ∞ rho) (hcompact : HasCompactSupport rho) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      |eta x| ≤ C ∧ |deriv eta x| ≤ C ∧ |rho x| ≤ C ∧ |deriv rho x| ≤ C := by
  have hP : 0 < c9 := by unfold c9; positivity
  have hdc := jh.continuous_deriv (by simp)
  have eK8 : Function.Periodic (deriv eta) c9 := by
    intro x
    have hfun : (fun y => eta (y + c9)) = eta := funext p8
    have hh := congrArg (fun f : ℝ → ℝ => deriv f x) hfun
    simpa only [deriv_comp_add_const] using hh
  have hc0 := p8.compact_of_continuous hP.ne' jh.continuous
  have hc1 := eK8.compact_of_continuous hP.ne' hdc
  obtain ⟨C0, hC0⟩ := hc0.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨C1, hC1⟩ := hc1.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨C2, hC2⟩ := jD.continuous.bounded_above_of_compact_support hcompact
  have hc3 := jD.continuous_deriv (by simp)
  obtain ⟨C3, hC3⟩ := hc3.bounded_above_of_compact_support hcompact.deriv
  let C := max 0 (max C0 (max C1 (max C2 C3)))
  have h0 : C0 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have h1 : C1 ≤ C := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have h2 : C2 ≤ C := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h3 : C3 ≤ C := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨C, le_max_left _ _, fun x => ?_⟩
  exact ⟨(hC0 _ (mem_range_self x)).trans h0, (hC1 _ (mem_range_self x)).trans h1,
    (hC2 x).trans h2, (hC3 x).trans h3⟩
theorem uqK
    (T : ℝ → aW ≃ₜ aW) (kJ : ∀ t p, T t p 1 = p 1)
    {eta rho : ℝ → ℝ} (jh : Qo ℝ ∞ eta)
    (p8 : Function.Periodic eta c9)
    (jD : Qo ℝ ∞ rho) (hcompact : HasCompactSupport rho)
    (aRK : ∀ᶠ t : ℝ in 𝓝 0, ∀ x s,
      T t (g8 x s) = g8 (x + t * eta x * rho s) s)
    {f g h : aW → ℝ} (hf : Integrable f mu) (hg : Integrable g mu)
    (hh : Integrable h mu) (r : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ p in S,
      (r * (1 + t * (deriv eta ((T t).symm p 0) * rho (p 1))) * f p +
        r⁻¹ * (1 + t * (deriv eta ((T t).symm p 0) * rho (p 1)))⁻¹ *
          ((t * (eta ((T t).symm p 0) * deriv rho (p 1))) ^ 2 * f p +
            (t * (eta ((T t).symm p 0) * deriv rho (p 1))) * g p + h p)) / 2)
      (∫ p in S, (r * ((deriv eta (p 0) * rho (p 1)) * f p) +
        r⁻¹ * ((eta (p 0) * deriv rho (p 1)) * g p -
          (deriv eta (p 0) * rho (p 1)) * h p)) / 2) 0 := by
  let A := fun (t : ℝ) (p : aW) => deriv eta ((T t).symm p 0) * rho (p 1)
  let B := fun (t : ℝ) (p : aW) => eta ((T t).symm p 0) * deriv rho (p 1)
  let A0 := fun p : aW => deriv eta (p 0) * rho (p 1)
  let B0 := fun p : aW => eta (p 0) * deriv rho (p 1)
  obtain ⟨C, hC, hb⟩ := uuk jh p8 jD hcompact
  have hA (t : ℝ) (p : aW) : |A t p| ≤ C ^ 2 := by
    dsimp only [A]
    rw [abs_mul, pow_two]
    exact mul_le_mul (hb _).2.1 (hb _).2.2.1 (abs_nonneg _) hC
  have hB (t : ℝ) (p : aW) : |B t p| ≤ C ^ 2 := by
    dsimp only [B]
    rw [abs_mul, pow_two]
    exact mul_le_mul (hb _).1 (hb _).2.2.2 (abs_nonneg _) hC
  have hp0 : Continuous (fun p : aW => p 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).continuous
  have hp1 : Continuous (fun p : aW => p 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : aW →L[ℝ] ℝ).continuous
  have hAm (t : ℝ) : AEStronglyMeasurable (A t) mu :=
    (((jh.continuous_deriv (by simp)).comp (hp0.comp (T t).symm.continuous)).mul
      (jD.continuous.comp hp1)).aestronglyMeasurable
  have hBm (t : ℝ) : AEStronglyMeasurable (B t) mu :=
    ((jh.continuous.comp (hp0.comp (T t).symm.continuous)).mul
      ((jD.continuous_deriv (by simp)).comp hp1)).aestronglyMeasurable
  have ep3 : AEStronglyMeasurable A0 mu :=
    (((jh.continuous_deriv (by simp)).comp hp0).mul
      (jD.continuous.comp hp1)).aestronglyMeasurable
  have k9Y : AEStronglyMeasurable B0 mu :=
    ((jh.continuous.comp hp0).mul
      ((jD.continuous_deriv (by simp)).comp hp1)).aestronglyMeasurable
  have hAl (p : aW) : Tendsto (fun t => A t p) (𝓝 0) (𝓝 (A0 p)) :=
    (((jh.continuous_deriv (by simp)).continuousAt.tendsto.comp
      (oAg T kJ eta rho
        (fun x => (hb x).1) aRK p)).mul_const (rho (p 1)))
  have hBl (p : aW) : Tendsto (fun t => B t p) (𝓝 0) (𝓝 (B0 p)) :=
    ((jh.continuous.continuousAt.tendsto.comp
      (oAg T kJ eta rho
        (fun x => (hb x).1) aRK p)).mul_const (deriv rho (p 1)))
  exact usQ hA hB hAm hBm ep3 k9Y hAl hBl
    hf hg hh r
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n m : ℕ} {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem ugY
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 : ℝ → P.charts.Point)
    (axj : Qm 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (a5p : aKM P ad9 time) (q0 : Q.circle.Point)
    {e : Q.charts.Point → E}
    (he : Qm (𝓡 ((n + 1) + 1)) (𝓡 m) ∞ e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    {axK : E →L[ℝ] aW}
    (bb9 : ∀ q, axK (e q) = aSK q.1.2)
    {c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {D : ℝ}
    (A : ah9 (n := (n + 1) + 1) e axK
      (anB Q q0 ∘ ad9) c1 H0 H1 (c9 / circumference) D)
    (hA : Qf (𝓡 2) (𝓡 ((n + 1) + 1)) 1 A.annulus.map S)
    (hc1 : Continuous (e ∘ c1))
    (hH0 : ∀ y, H0 (y + c9) = H0 y + D)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + D)
    (hquot : ∀ y, P.circle.quotient (H0 y) = (ad9 y).2)
    (B : Q.charts.Point → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : Continuous B) {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hpos : ∀ q v, 0 ≤ B q v v) {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : Q.charts.Point) (v : E),
      v ∈ range (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q) → ‖v‖ ^ 2 ≤ C * B q v v)
    {modulus : ℝ} (hmod : 0 < modulus)
    (ai4 : ∀ W : ah9 (n := (n + 1) + 1) e axK
        (anB Q q0 ∘ ad9) c1 H0 H1 (c9 / circumference) D,
      A.annulus.anI B modulus ≤ W.annulus.anI B modulus)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) c9) :
    ∃ width beta K : ℝ, 0 < width ∧ 0 < beta ∧ 0 ≤ K ∧
      (∀ x ∈ Icc (x0 - width) (x0 + width), width < x ∧ x + width < c9) ∧
      width < 1 ∧ ∀ x ∈ Icc (x0 - width) (x0 + width), ∀ r ∈ Ioc (0 : ℝ) width,
        A.annulus.cHE B x r ≤ K * r ^ beta ∧
          ∀ i : Fin 2, (∫ p in closedBall (g8 x 0) r ∩ S,
            ‖A.annulus.column i p‖ ^ 2) ≤ K * r ^ beta := by
  obtain ⟨width, C0, hw, hC0, ko, hw1, hcomp⟩ :=
    ug3 P Q time ad9 axj a5p q0
      he hei yA bb9 A hA hc1 hH0 hH1 hquot B hB hb hpos hmod ai4 hx0
  have mK : ∀ x ∈ Icc (x0 - width) (x0 + width), ∀ epsilon R : ℝ,
      0 < epsilon → R ≤ width → ∀ᵐ r ∂volume.restrict (Icc epsilon R),
        A.annulus.cHE B x r ≤ C0 * A.annulus.eMQ x r := by
    intro x hx epsilon R hepsilon hR
    exact hcomp x hx epsilon R hepsilon hR
  obtain ⟨beta, aam, K, hK, aoK⟩ := A.annulus.ug4 B hB
    hei.isEmbedding hb hpos hC atg hw hC0 ko hw1 mK
  have hK0 : K ≤ (1 + 2 * C) * K := by nlinarith
  have hK1 : 2 * C * K ≤ (1 + 2 * C) * K := by nlinarith
  refine ⟨width, beta, (1 + 2 * C) * K, hw, aam, by positivity, ko, hw1, ?_⟩
  intro x hx r hr
  have hpow : 0 ≤ r ^ beta := Real.rpow_nonneg hr.1.le _
  refine ⟨(aoK x hx r hr).trans (mul_le_mul_of_nonneg_right hK0 hpow), ?_⟩
  intro i
  calc
    _ ≤ 2 * C * A.annulus.cHE B x r :=
      A.annulus.ug5 B hB hei.isEmbedding hb hpos hC atg x r i
    _ ≤ 2 * C * (K * r ^ beta) :=
      mul_le_mul_of_nonneg_left (aoK x hx r hr) (by positivity)
    _ = (2 * C * K) * r ^ beta := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK1 hpow
end PoincareMT.M64
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
theorem k7T :
    closure bSA = {y : Cover | y.1 ∈ Icc (0 : ℝ) 1} := by
  have hprod : bSA = Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    ext y
    simp [bSA]
  rw [hprod, closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), closure_univ]
  ext y
  simp
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem uiw
    {H : Plane → ℝ} {V : Cover → ℝ} (hHc : Continuous H)
    (hHs : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    {P : ℝ} (hP : P ≠ 0) (e : Qe Cover Cover)
    (hsource : e.source = ajY) (htarget : e.target = bSA)
    (he : (e : Cover → Cover) = a1C H V P)
    (hes : Qk ℝ ∞ e e.source) (hei : Qk ℝ ∞ e.symm e.target)
    (av3 : ∀ z ∈ e.source, e (z + (0, 1)) = e z + (0, 1)) :
    ∃ (K : ℝ≥0) (F : Cover → Plane),
      LipschitzWith K F ∧ EqOn F (a2S e) e.target ∧
      MapsTo F (closure e.target) (closure aaP) ∧
      (∀ y ∈ closure e.target, H (F y) = y.1) ∧
      (∀ y ∈ closure e.target, F (y + (0, 1)) = F y) ∧
      (∀ t : ℝ, ‖F (0, t)‖ = 1) ∧ (∀ t : ℝ, ‖F (1, t)‖ = 2) := by
  obtain ⟨K, hK⟩ := uix D hHc hHs ab7 hinner o9
    hdV hP e hsource htarget he hes hei
  obtain ⟨F, hF, hFeq⟩ := hK.extend_finite_dimension
  have hFc := hF.continuous
  have hmaps : MapsTo F e.target aaP := by
    intro y hy
    rw [← hFeq hy]
    exact bWw (hsource ▸ e.map_target hy)
  have k7U := hmaps.closure_of_continuousOn hFc.continuousOn
  have aoS : ∀ y ∈ closure e.target, H (F y) = y.1 := by
    apply closure_minimal _ (isClosed_eq (hHc.comp hFc) continuous_fst)
    intro y hy
    change H (F y) = y.1
    rw [← hFeq hy]
    have h := congrArg Prod.fst (e.right_inv hy)
    rw [he] at h
    exact h
  have p8 : ∀ y ∈ closure e.target, F (y + (0, 1)) = F y := by
    apply closure_minimal _
      (isClosed_eq (hFc.comp (continuous_id.add continuous_const)) hFc)
    intro y hy
    change F (y + (0, 1)) = F y
    have hy' : y + (0, 1) ∈ e.target := by
      rw [htarget] at hy ⊢
      simpa [bSA] using hy
    rw [← hFeq hy', ← hFeq hy]
    exact ov4 e hsource htarget av3 hy
  have hzero (t : ℝ) : (0, t) ∈ closure e.target := by
    rw [htarget, k7T]
    norm_num
  have hone (t : ℝ) : (1, t) ∈ closure e.target := by
    rw [htarget, k7T]
    norm_num
  have hclosed : closure aaP ⊆ {x : Plane | 0 ≤ a2T x} :=
    closure_minimal (fun x hx => ((csL x).mpr hx).le)
      (isClosed_le continuous_const eq8.continuous)
  obtain ⟨c, hc, hsep⟩ :=
    k7V D hHc hHs ab7 hinner o9
  refine ⟨_, F, hF, hFeq.symm, k7U, aoS, p8, ?_, ?_⟩
  · intro t
    have hm := hclosed (k7U (hzero t))
    have hn := (dPU _).mp hm
    have hs := (hsep _ hm).1
    rw [aoS _ (hzero t)] at hs
    dsimp only at hs
    nlinarith
  · intro t
    have hm := hclosed (k7U (hone t))
    have hn := (dPU _).mp hm
    have hs := (hsep _ hm).2
    rw [aoS _ (hone t)] at hs
    dsimp only at hs
    nlinarith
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
theorem oE0
    {gamma : ℝ → d6} (hg : Qo ℝ ∞ gamma) {A B p : ℝ}
    (hinj : InjOn gamma (Icc A B))
    (l7 : ∀ t ∈ Ioo A B, deriv gamma t ≠ 0) (hp : p ∈ Ioo A B)
    {K U V : Set d6} (hK : Qi K) (hpK : gamma p ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma '' Icc A B ∪ K) (hfV : frontier V = frontier U)
    {F : Qe d6 d6}
    {f : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (D : ajc F f a b ua wa ub wb ra rb)
    (jG : D.akz ⊆ gamma '' Icc A B) (hpoint : gamma p ∈ D.akz)
    (ao4 : ∀ e : Bool, gamma p ≠ (D.ajE e).map 0)
    (hsub : D.carrier ⊆ closure U) :
    ∃ W : Set d6, IsOpen W ∧ gamma p ∈ W ∧
      W ∩ closure U ⊆ D.carrier := by
  let cuts (e : Bool) := (D.ajE e).map '' Icc (0 : ℝ) 1
  have ahw (e : Bool) : Qi (cuts e) :=
    isCompact_Icc.image_of_continuousOn (D.ajE e).smooth.continuousOn
  have oFJ (e : Bool) : gamma p ∉ cuts e := by
    rintro ⟨t, ht, htp⟩
    have ht0 := (eNB D e ht).mp (htp.symm ▸ hpoint)
    exact ao4 e (htp.symm.trans (congrArg (D.ajE e).map ht0))
  let E := D.bqG ∪ cuts false ∪ cuts true
  have hE : IsClosed E :=
    ((D.eNT.union (ahw false)).union (ahw true)).isClosed
  have hpE : gamma p ∉ E := by
    rintro ((htop | hleft) | hright)
    · exact disjoint_left.mp (gvS D) htop hpoint
    · exact oFJ false hleft
    · exact oFJ true hright
  have hpD : gamma p ∈ D.carrier := D.aoL.frontier_subset
    (D.b9t (Or.inl (Or.inl (Or.inl hpoint))))
  apply h9T hg hinj l7 hp
    hK hpK hU hV hUV cW (hfV.trans cW) D.aoL
    D.cPj hsub hpD (hE.isOpen_compl.mem_nhds hpE)
  intro z hz
  rw [D.fF2] at hz
  rcases hz.2 with ((nW | htop) | hleft) | hright
  · exact Or.inl (jG nW)
  · exact (hz.1 (Or.inl (Or.inl htop))).elim
  · apply False.elim (hz.1 (Or.inl (Or.inr ?_)))
    change z ∈ (D.ajE false).map '' Icc (0 : ℝ) 1
    simpa only [D.aVu, Bool.false_eq_true, if_false] using hleft
  · apply False.elim (hz.1 (Or.inr ?_))
    change z ∈ (D.ajE true).map '' Icc (0 : ℝ) 1
    simpa only [D.aVu, if_true] using hright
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
private theorem lec {n : ℕ} (c : Fin (n + 1) → ℝ)
    {p : ℝ} (hp0 : c 0 < p) (dQp : p < c (Fin.last n)) :
    ∃ i : Fin n, p ∈ Icc (c i.castSucc) (c i.succ) := by
  classical
  have hex : ∃ k : Fin (n + 1), p < c k := ⟨Fin.last n, dQp⟩
  let j := Fin.find (fun k => p < c k) hex
  have hj : p < c j := Fin.find_spec hex
  have hjpos : 0 < j.val := by
    by_contra hn
    have hzero : j = 0 := Fin.ext (show j.val = 0 by omega)
    rw [hzero] at hj
    linarith
  let i : Fin n := ⟨j.val - 1, by have h := j.isLt; omega⟩
  have hij : i.succ = j := Fin.ext (by dsimp [i]; omega)
  refine ⟨i, ?_, hij ▸ hj.le⟩
  exact le_of_not_gt (Fin.find_min hex (show i.castSucc < j by
    rw [← hij]
    exact Fin.castSucc_lt_succ))
theorem oFw
    {gamma d : ℝ → d6} (hg : Qo ℝ ∞ gamma)
    {T a b : ℝ} (ha : 0 < a) (hb : b < T)
    (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {C U V : Set d6} (hC : Qi C)
    (kO : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ C)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc 0 T ∪ C)
    (hfV : frontier V = gamma '' Icc 0 T ∪ C)
    {n : ℕ} (c : Fin (n + 1) → ℝ) (hc : StrictMono c)
    (fO : c 0 = a) (hlast : c (Fin.last n) = b)
    (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
    (G : Fin n → Qe ℝ ℝ) (f : Fin n → ℝ → ℝ)
    (lengths : Fin (n + 1) → ℝ)
    (B : ∀ i : Fin n,
      ajc
        (m8.trans (L i).symm).toHomeomorph.toOpenPartialHomeomorph
        (f i) (G i (c i.castSucc)) (G i (c i.succ))
        (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
        (L i (d (c i.succ))).1 (L i (d (c i.succ))).2
        (lengths i.castSucc) (lengths i.succ))
    (fq : ∀ i, (B i).akz = gamma '' Icc (c i.castSucc) (c i.succ) ∧
      (B i).akV = segment ℝ (gamma (c i.castSucc))
        (gamma (c i.castSucc) + lengths i.castSucc • d (c i.castSucc)) ∧
      (B i).ajW = segment ℝ (gamma (c i.succ))
        (gamma (c i.succ) + lengths i.succ • d (c i.succ)))
    (wD : ∀ i, (B i).carrier ⊆ closure U ∧ (B i).carrier \ (B i).akz ⊆ U)
    (hadj : ∀ i j : Fin n, i.succ = j.castSucc →
      (B i).carrier ∩ (B j).carrier = segment ℝ (gamma (c i.succ))
        (gamma (c i.succ) + lengths i.succ • d (c i.succ))) :
    ∀ p ∈ Ioo a b, ∃ W : Set d6,
      IsOpen W ∧ gamma p ∈ W ∧ W ∩ closure U ⊆ ⋃ i, (B i).carrier := by
  classical
  intro p hp
  let K := ⋃ i, (B i).carrier
  let E := (⋃ i, (B i).bqG) ∪
    (⋃ i, ⋃ (_ : c i.castSucc = a), (B i).akV) ∪
      (⋃ i, ⋃ (_ : c i.succ = b), (B i).ajW)
  have aB9 : IsClosed K := isClosed_iUnion_of_finite (fun i => (B i).aoL)
  have bSL : closure (interior K) = K :=
    Poincare.Topology.fF7
      (fun i => (B i).carrier) (fun i => (B i).aoL)
      (fun i => (B i).cPj)
  have hKsub : K ⊆ closure U := iUnion_subset (fun i => (wD i).1)
  have hpT : p ∈ Ioo (0 : ℝ) T := ⟨ha.trans hp.1, hp.2.trans hb⟩
  have j8 (k : Fin (n + 1)) : c k ∈ Icc a b := by
    constructor
    · simpa only [fO] using hc.monotone (Fin.zero_le k)
    · simpa only [hlast] using hc.monotone (Fin.le_last k)
  have h9V (k : Fin (n + 1)) : c k ∈ Icc (0 : ℝ) T :=
    ⟨ha.le.trans (j8 k).1, (j8 k).2.trans hb.le⟩
  have hpK : gamma p ∈ K := by
    obtain ⟨i, hi⟩ := lec c (fO ▸ hp.1) (hlast ▸ hp.2)
    apply mem_iUnion.mpr
    refine ⟨i, (B i).aoL.frontier_subset ?_⟩
    apply (B i).b9t
    apply Or.inl (Or.inl (Or.inl ?_))
    rw [(fq i).1]
    exact ⟨p, hi, rfl⟩
  have d62 : Disjoint U (gamma '' Icc 0 T) := by
    have h : Disjoint (interior U) (frontier U) := disjoint_interior_frontier
    have h' : Disjoint U (gamma '' Icc 0 T ∪ C) := by
      simpa only [hU.interior_eq, hfU] using h
    exact h'.mono_right subset_union_left
  have fLy : gamma p ∈ gamma '' Icc 0 T := ⟨p, Ioo_subset_Icc_self hpT, rfl⟩
  have lee (i : Fin n) : ((B i).ajE false).map 0 = gamma (c i.castSucc) := by
    rw [erC]
    have h := dmT (L i).symm (B i)
    simp only [Prod.eta, (L i).symm_apply_apply] at h
    exact dQl (h.symm.trans (fq i).2.1)
  have lef (i : Fin n) : ((B i).ajE true).map 0 = gamma (c i.succ) := by
    rw [d65]
    have h := dau (L i).symm (B i)
    simp only [Prod.eta, (L i).symm_apply_apply] at h
    exact dQl (h.symm.trans (fq i).2.2)
  have h9W (i : Fin n) (right : Bool) :
      Qi (if right then (B i).ajW else (B i).akV) := by
    have h : Qi (((B i).ajE right).map '' Icc (0 : ℝ) 1) :=
      isCompact_Icc.image_of_continuousOn ((B i).ajE right).smooth.continuousOn
    exact (B i).aVu right ▸ h
  have hTop : Qi (⋃ i, (B i).bqG) :=
    isCompact_iUnion (fun i => (B i).eNT)
  have clh : Qi (⋃ i, ⋃ (_ : c i.castSucc = a), (B i).akV) := by
    apply isCompact_iUnion
    intro i
    apply isCompact_iUnion
    intro _
    have h := h9W i false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact h
  have b9X : Qi (⋃ i, ⋃ (_ : c i.succ = b), (B i).ajW) := by
    apply isCompact_iUnion
    intro i
    apply isCompact_iUnion
    intro _
    have h := h9W i true
    simp only [↓reduceIte] at h
    exact h
  have dQq : Qi E := (hTop.union clh).union b9X
  have hpE : gamma p ∉ E := by
    rintro ((htop | hleft) | hright)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp htop
      exact disjoint_left.mp d62
        (oFx (B i) (wD i).2 hi) fLy
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hleft
      obtain ⟨hia, hi⟩ := mem_iUnion.mp hi
      have h := jxs (B i) false (wD i).2
        d62 ⟨hi, fLy⟩
      rw [mem_singleton_iff, lee] at h
      have hpi := hinj (Ioo_subset_Icc_self hpT) (h9V i.castSucc) h
      exact hp.1.ne' (hpi.trans hia)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hright
      obtain ⟨hib, hi⟩ := mem_iUnion.mp hi
      have h := jxs (B i) true (wD i).2
        d62 ⟨hi, fLy⟩
      rw [mem_singleton_iff, lef] at h
      have hpi := hinj (Ioo_subset_Icc_self hpT) (h9V i.succ) h
      exact hp.2.ne (hpi.trans hib)
  apply h9T hg hinj l7 hpT
    hC (kO p hpT) hU hV hdisj hfU hfV aB9 bSL hKsub hpK
    (dQq.isClosed.isOpen_compl.mem_nhds hpE)
  intro z hz
  have cW := (oFy c hc fO hlast L G f lengths B
    fq hadj).2 hz.2
  rcases cW with ((jG | htop) | hleft) | hright
  · obtain ⟨t, ht, rfl⟩ := jG
    exact Or.inl ⟨t, ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩, rfl⟩
  · exact False.elim (hz.1 (Or.inl (Or.inl htop)))
  · exact False.elim (hz.1 (Or.inl (Or.inr hleft)))
  · exact False.elim (hz.1 (Or.inr hright))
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
variable {F : Qe d6 d6}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
theorem uPB (right : Bool) :
    (B.ajE right).map 0 ∉ (if right then B.akV else B.ajW) := by
  have abZ : (if right then B.akV else B.ajW) =
      (B.ajE (!right)).map '' Icc (0 : ℝ) 1 := by
    rw [B.aVu]
    cases right <;> rfl
  rw [abZ]
  rintro ⟨u, hu, heq⟩
  let e : ℝ := if right then 1 else 0
  let e' : ℝ := if !right then 1 else 0
  have he : e ∈ Icc (0 : ℝ) 1 := by cases right <;> simp [e]
  have he' : e' ∈ Icc (0 : ℝ) 1 := by cases right <;> simp [e']
  rw [B.bSf, B.bSf] at heq
  change B.coordinates (m8.symm (e', u * B.height e')) =
    B.coordinates (m8.symm (e, 0 * B.height e)) at heq
  rw [zero_mul] at heq
  have hs := eNH B he
    ⟨le_rfl, (B.height_pos he).le⟩
  have hs' := eNH B he'
    ⟨mul_nonneg hu.1 (B.height_pos he').le, by nlinarith [hu.2, B.height_pos he']⟩
  have h := congrArg (fun q => (m8 q).1) (B.coordinates.injOn hs' hs heq)
  simp only [m8.apply_symm_apply] at h
  cases right <;> norm_num [e, e'] at h
theorem gvO (right : Bool) :
    ∃ N : Set d6, IsOpen N ∧ (B.ajE right).map 0 ∈ N ∧
      N ∩ frontier B.carrier ⊆ B.akz ∪
        (B.ajE right).map '' Icc (0 : ℝ) 1 := by
  let other := if right then B.akV else B.ajW
  have abZ : other = (B.ajE (!right)).map '' Icc (0 : ℝ) 1 := by
    rw [B.aVu]
    cases right <;> rfl
  have hcompact : Qi other := by
    rw [abZ]
    exact isCompact_Icc.image_of_continuousOn (B.ajE (!right)).smooth.continuousOn
  have uPC := (eNB B right (by norm_num)).mpr rfl
  refine ⟨(B.bqG ∪ other)ᶜ,
    (B.eNT.union hcompact).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro (htop | abZ)
    · exact disjoint_left.mp (gvS B) htop uPC
    · exact uPB B right abZ
  · rintro z ⟨hzN, avH⟩
    rw [B.fF2] at avH
    rw [B.aVu]
    rcases avH with ((jG | htop) | hleft) | hright
    · exact Or.inl jG
    · exact False.elim (hzN (Or.inl htop))
    · cases right
      · exact Or.inr hleft
      · exact False.elim (hzN (Or.inr hleft))
    · cases right
      · exact False.elim (hzN (Or.inr hright))
      · exact Or.inr hright
end Band
section ia8
variable (L : (ℝ × ℝ) ≃L[ℝ] d6)
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc
    (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
    lo a b ua wa ub wb ra rb)
theorem uPD :
    (B.ajE false).map 1 = L (a, lo a) + ra • L (ua, wa) := by
  rw [B.bSf]
  change B.coordinates (m8.symm (0, 1 * B.height 0)) = _
  rw [one_mul, B.c8p]
  exact jyo L B B.interface.ce3
theorem uPE :
    (B.ajE true).map 1 = L (b, lo b) + rb • L (ub, wb) := by
  rw [B.bSf]
  change B.coordinates (m8.symm (1, 1 * B.height 1)) = _
  rw [one_mul, B.crF]
  exact jyp L B B.interface.ce2
theorem oFA (right : Bool) :
    (B.ajE right).map '' Icc (0 : ℝ) 1 =
      segment ℝ ((B.ajE right).map 0) ((B.ajE right).map 1) := by
  rw [B.aVu]
  cases right
  · rw [erC, uPD]
    exact dmT L B
  · rw [d65, uPE]
    exact dau L B
end ia8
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
theorem uO4
    {A B : Set d6} (hB : closure (interior B) = B)
    (hinter : A ∩ B ⊆ frontier B) : A ∩ B ⊆ frontier A := by
  have hd : Disjoint (interior A) (interior B) := by
    apply disjoint_left.mpr
    intro z hzA hzB
    exact disjoint_left.mp disjoint_interior_frontier hzB
      (hinter ⟨interior_subset hzA, interior_subset hzB⟩)
  have hd' := hd.closure_right isOpen_interior
  rw [hB] at hd'
  exact fun _ hz => ⟨subset_closure hz.1, fun hint => disjoint_left.mp hd' hint hz.2⟩
section Band
variable {F : Qe d6 d6}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
theorem h9k
    {C A : Set d6} (hAC : A ⊆ C)
    (hinter : C ∩ B.carrier ⊆ B.akV ∪ B.ajW) :
    A ∩ B.carrier ⊆ frontier A := by
  apply uO4 B.cPj
  intro z hz
  apply B.b9t
  rcases hinter ⟨hAC hz.1, hz.2⟩ with hl | hr
  · exact Or.inl (Or.inr hl)
  · exact Or.inr hr
theorem oEF
    (face : auq d6) (right : Bool)
    {U K C N : Set d6}
    (wD : B.carrier \ B.akz ⊆ U) (hdisj : Disjoint U K)
    (n8 : face.carrier ⊆ C)
    (hinter : C ∩ B.carrier ⊆ B.akV ∪ B.ajW)
    (aeG : N ∩ C ⊆ face.carrier)
    (cW : N ∩ frontier face.carrier ⊆ K ∪ (face.boundary 0).map '' Icc (0 : ℝ) 1)
    (dap : (B.ajE right).map '' Icc (0 : ℝ) 1 ⊆ N)
    (eNF : (B.ajE right).map '' Icc (0 : ℝ) 1 ⊆ C)
    (hbase : (B.ajE right).map 0 ∈ (face.boundary 0).map '' Icc (0 : ℝ) 1) :
    (B.ajE right).map '' Icc (0 : ℝ) 1 ⊆
      (face.boundary 0).map '' Icc (0 : ℝ) 1 := by
  rintro z ⟨t, ht, rfl⟩
  by_cases ht0 : t = 0
  · exact ht0 ▸ hbase
  have hzN := dap ⟨t, ht, rfl⟩
  have hzC := eNF ⟨t, ht, rfl⟩
  have hzB := B.aoL.frontier_subset
    (B.cPt right ⟨t, ht, rfl⟩)
  have avH := h9k B n8 hinter
    ⟨aeG ⟨hzN, hzC⟩, hzB⟩
  apply (cW ⟨hzN, avH⟩).resolve_left
  intro hzK
  exact disjoint_left.mp hdisj (oIc B right
    wD ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩, rfl⟩) hzK
theorem oFB
    (face : auq d6)
    (C : Qe d6 d6)
    (basis : AffineBasis (Fin 3) ℝ d6)
    (hsource : convexHull ℝ (range basis) ⊆ C.source)
    (o7 : face.carrier = C '' convexHull ℝ (range basis))
    (fq : ∀ k : Fin 3, (face.boundary k).map = C ∘
      adz (basis (k.succAbove 0)) (basis (k.succAbove 1)))
    (right terminal : Bool) {N : Set d6}
    (hbase : (B.ajE right).map 0 =
      (face.boundary 0).map (if terminal then 1 else 0))
    (acH : (face.boundary 0).map (if terminal then 0 else 1) ∉ N)
    (dap : (B.ajE right).map '' Icc (0 : ℝ) 1 ⊆ N)
    (aLO : (B.ajE right).map '' Icc (0 : ℝ) 1 ⊆
      (face.boundary 0).map '' Icc (0 : ℝ) 1)
    (hinter : face.carrier ∩ B.carrier ⊆ frontier face.carrier) :
    (B.ajE right).map '' Ioo (0 : ℝ) 1 ⊆ interior (face.carrier ∪ B.carrier) := by
  rintro z ⟨u, hu, rfl⟩
  have hzN := dap ⟨u, Ioo_subset_Icc_self hu, rfl⟩
  obtain ⟨t, ht, htu⟩ := aLO ⟨u, Ioo_subset_Icc_self hu, rfl⟩
  have oId : (B.ajE right).map u ≠ (B.ajE right).map 0 := by
    intro heq
    exact hu.1.ne' (B.jxt right (Ioo_subset_Icc_self hu)
      (by norm_num) heq)
  have ht0 : t ≠ 0 := by
    intro ht0
    rw [ht0] at htu
    cases terminal
    · exact oId (htu.symm.trans hbase.symm)
    · exact acH (htu.symm ▸ hzN)
  have ht1 : t ≠ 1 := by
    intro ht1
    rw [ht1] at htu
    cases terminal
    · exact acH (htu.symm ▸ hzN)
    · exact oId (htu.symm.trans hbase.symm)
  rw [← htu]
  exact uO5 face C basis hsource o7 fq
    B 0 right ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩ hu
    htu aLO hinter
end Band
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane
open aeO
namespace PoincareMT
theorem lcN
    {r : ℝ} (hr : 0 < r)
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (positive : Bool)
    (hsource : ∀ i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (F i).source)
    (hFi : ∀ i, ContDiffOn ℝ ∞ (F i).symm (F i).target)
    (fO : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (s, 0) = H (aey 0 i (s, 0)))
    (kJ : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (0, s) = H (aey 0 i (0, s)))
    (ahd : ∀ i t, F i ((1 - t) * r, t * r) =
      (1 - t) • F i (r, 0) + t • F i (0, r))
    (aus : ∀ i,
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
        H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    {K : Set d6}
    (aQm : (fun t : ℝ => H (0, t * r)) '' Icc 0 1 ∪
      (fun t : ℝ => H (t * r, 0)) '' Icc 0 1 ⊆ K) :
    let C := ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
    IsCompact C ∧ closure (interior C) = C ∧
      ∃ lines : List (d6 →ᵃ[ℝ] ℝ),
        (∀ l ∈ lines, Function.Surjective l) ∧
        frontier C ⊆ K ∪ ⋃ l ∈ lines, {z | l z = 0} := by
  classical
  obtain ⟨hcompact, l7, cW⟩ := oD9
    H F hr positive hsource hF hFi fO kJ ahd aus
  refine ⟨hcompact, l7, ?_⟩
  let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
  let chord (i : {i : Bool × Bool // occupied i}) :=
    (fun t : ℝ => F i ((1 - t) * r, t * r)) '' Icc (0 : ℝ) 1
  obtain ⟨lines, aRR, hcover⟩ := jw8
    (fun i : {i : Bool × Bool // occupied i} => F i (r, 0))
    (fun i => F i (0, r)) (s := ⋃ i, chord i) (by
      intro z hz
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hz
      refine mem_iUnion.mpr ⟨i, ?_⟩
      dsimp only
      rw [ahd, segment_eq_image]
      exact ⟨t, ht, rfl⟩)
  refine ⟨lines, aRR, ?_⟩
  intro z hz
  rcases cW hz with (aJ1 | aPC) | htop
  · exact Or.inl (aQm (Or.inl aJ1))
  · exact Or.inl (aQm (Or.inr aPC))
  · right
    obtain ⟨i, hi⟩ := mem_iUnion.mp htop
    obtain ⟨hi, hz⟩ := mem_iUnion.mp hi
    exact hcover (mem_iUnion.mpr ⟨⟨i, hi⟩, hz⟩)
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
private theorem oE1
    {F : Qe d6 d6}
    {f : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc F f a b ua wa ub wb ra rb) (right : Bool) :
    (fun z => B.coordinates (m8.symm (if right then 1 else 0, z))) ''
      Icc (0 : ℝ) (B.height (if right then 1 else 0)) =
        if right then B.ajW else B.akV := by
  cases right
  · exact B.cGN
  · exact B.cyZ
theorem ldt
    {F : Qe d6 d6}
    {f : ℝ → ℝ} {a b ua wa ub wb ra rb sa sb : ℝ}
    (B : ajc F f a b ua wa ub wb ra rb)
    (C : ajc F f a b ua wa ub wb sa sb)
    (aM4 : ∀ q, C.coordinates q = B.coordinates q) (sW : C.rE ⊆ B.rE)
    (right : Bool) :
    C.carrier ∩ (if right then B.ajW else B.akV) =
      if right then C.ajW else C.akV := by
  let e : ℝ := if right then 1 else 0
  have he : e ∈ Icc (0 : ℝ) 1 := by cases right <;> simp [e]
  rw [← oE1 B right, ← oE1 C right]
  ext p
  constructor
  · rintro ⟨hpC, z, hz, hzp⟩
    obtain ⟨q, hq, hqp⟩ := C.bOw ▸ hpC
    have heq : B.coordinates (m8.symm (e, z)) = B.coordinates q :=
      hzp.trans (hqp.symm.trans (aM4 q))
    have hqeq := B.coordinates.injOn (eNH B he hz)
      (B.a2C (sW hq)) heq
    have hqe : (m8 q).1 = e := by
      simpa only [m8.apply_symm_apply] using
        (congrArg (fun x => (m8 x).1) hqeq).symm
    have hq' := C.a7A ▸ hq
    refine ⟨(m8 q).2, ⟨hq'.2.1, ?_⟩, ?_⟩
    · simpa only [hqe] using hq'.2.2
    · change C.coordinates (m8.symm (e, (m8 q).2)) = p
      rw [← hqe, Prod.eta, m8.symm_apply_apply]
      exact hqp
  · rintro ⟨z, hz, rfl⟩
    have hq : m8.symm (e, z) ∈ C.rE := by
      rw [C.a7A]
      simpa only [mem_ofPred_eq, m8.apply_symm_apply, mem_Icc, e]
        using And.intro he hz
    have hqB := B.a7A ▸ sW hq
    have hzB : z ∈ Icc (0 : ℝ) (B.height e) := by
      simpa only [m8.apply_symm_apply, mem_Icc] using hqB.2
    refine ⟨?_, z, hzB, (aM4 _).symm⟩
    rw [C.bOw]
    exact ⟨m8.symm (e, z), hq, rfl⟩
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
theorem oE3
    {F : Qe d6 d6}
    {f : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc F f a b ua wa ub wb ra rb) :
    Disjoint B.akV B.ajW := by
  have hleft : B.akV = (B.ajE false).map '' Icc (0 : ℝ) 1 :=
    (B.aVu false).symm
  have hright : B.ajW = (B.ajE true).map '' Icc (0 : ℝ) 1 :=
    (B.aVu true).symm
  rw [hleft, hright]
  apply disjoint_left.mpr
  rintro z ⟨s, hs, hsz⟩ ⟨t, ht, htz⟩
  have heq := hsz.trans htz.symm
  rw [B.bSf, B.bSf] at heq
  have hh0 : 0 < B.height 0 := B.height_pos (by norm_num)
  have hh1 : 0 < B.height 1 := B.height_pos (by norm_num)
  have hs' := eNH B (by norm_num : (0 : ℝ) ∈ Icc 0 1)
    (z := s * B.height 0)
    ⟨mul_nonneg hs.1 hh0.le, by nlinarith [hs.2]⟩
  have ht' := eNH B (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    (z := t * B.height 1)
    ⟨mul_nonneg ht.1 hh1.le, by nlinarith [ht.2]⟩
  have h := congrArg (fun q => (m8 q).1) (B.coordinates.injOn hs' ht' heq)
  norm_num only [m8.apply_symm_apply, Prod.fst] at h
theorem uGj
    {F : Qe d6 d6}
    {f : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc F f a b ua wa ub wb ra rb) (right : Bool)
    {K Z X Y Z' S T : Set d6}
    (hBZ : B.carrier ∩ Z ⊆ if right then B.akV else B.ajW)
    (hK : Disjoint K (B.carrier ∪ Z)) (hY : Y ⊆ B.carrier) (hZ : Z' ⊆ Z)
    (hS : S ⊆ K) (hT : T ⊆ (if right then B.ajW else B.akV) ∩ Y)
    (kS : (K ∪ (B.carrier ∪ Z)) ∩ X = S ∪ T) :
    K ∩ X = S ∧ Y ∩ X = T ∧ Disjoint Z' X := by
  have ahw : Disjoint (if right then B.ajW else B.akV)
      (if right then B.akV else B.ajW) := by
    cases right
    · exact oE3 B
    · exact (oE3 B).symm
  have hSX : S ⊆ X := fun _ hs => (kS.symm.subset (Or.inl hs)).2
  have hTX : T ⊆ X := fun _ ht => (kS.symm.subset (Or.inr ht)).2
  refine ⟨subset_antisymm ?_ (subset_inter hS hSX),
    subset_antisymm ?_ (subset_inter (fun _ ht => (hT ht).2) hTX), ?_⟩
  · rintro z ⟨hzK, hzX⟩
    rcases kS.subset ⟨Or.inl hzK, hzX⟩ with hzS | hzT
    · exact hzS
    · exact (disjoint_left.mp hK hzK (Or.inl (hY (hT hzT).2))).elim
  · rintro z ⟨hzY, hzX⟩
    rcases kS.subset ⟨Or.inr (Or.inl (hY hzY)), hzX⟩ with hzS | hzT
    · exact (disjoint_left.mp hK (hS hzS) (Or.inl (hY hzY))).elim
    · exact hzT
  · apply disjoint_left.mpr
    intro z hzZ hzX
    rcases kS.subset ⟨Or.inr (Or.inr (hZ hzZ)), hzX⟩ with hzS | hzT
    · exact disjoint_left.mp hK (hS hzS) (Or.inr (hZ hzZ))
    · exact disjoint_left.mp ahw (hT hzT).1 (hBZ ⟨hY (hT hzT).2, hZ hzZ⟩)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem uJn
    {V E : Type*} [Fintype V] [Fintype E] (ends : E → V × V)
    (aDj : ∀ e, (ends e).1 ≠ (ends e).2) :
    (∑ v : V, (Nat.card {e : E // (ends e).1 = v ∨ (ends e).2 = v} : ℝ)) =
      2 * Fintype.card E := by
  classical
  have hdegree (v : V) :
      (Nat.card {e : E // (ends e).1 = v ∨ (ends e).2 = v} : ℝ) =
        ∑ e : E, ((if (ends e).1 = v then (1 : ℝ) else 0) +
          if (ends e).2 = v then 1 else 0) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hleft : (ends e).1 = v
    · have hright : (ends e).2 ≠ v := fun h => aDj e (hleft.trans h.symm)
      simp only [hleft, hright, true_or, if_true, if_false, add_zero]
    · by_cases hright : (ends e).2 = v <;> simp only [hleft, hright, false_or,
        if_true, if_false, zero_add]
  simp_rw [hdegree]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring
theorem uJo
    {I : Type*} [Finite I] (face : I → auq d6)
    (F : I → OpenPartialHomeomorph d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source) :
    let _ := Fintype.ofFinite (Euler.ali F b)
    (∑ v : Euler.ali F b, (Nat.card {e :
        {e : aSA face // Nat.card {p : I × Fin 3 //
          au9 face p.1 p.2 = e} = 1} //
      (Euler.bx8 face F b e.1).1 = v ∨
        (Euler.bx8 face F b e.1).2 = v} : ℝ)) =
      2 * Nat.card {e : aSA face // Nat.card {p : I × Fin 3 //
        au9 face p.1 p.2 = e} = 1} := by
  classical
  let _ := Fintype.ofFinite (Euler.ali F b)
  let E := {e : aSA face // Nat.card {p : I × Fin 3 //
    au9 face p.1 p.2 = e} = 1}
  let _ := Fintype.ofFinite E
  simpa only [Nat.card_eq_fintype_card] using uJn
    (fun e : E => Euler.bx8 face F b e.1)
    (fun e => Euler.uJp face F b hsource e.1)
open Classical in
theorem uJq
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → OpenPartialHomeomorph d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (cW : ∀ i j, i ≠ j → (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    {g : RiemannianMetric 2 d6} (D : aO g)
    (Q : ∀ i, RiemannianMetric.a5j g (awf (F i) (b i))) :
    let _ := Fintype.ofFinite (Euler.ali F b)
    (∫ x in ⋃ i, (face i).carrier, D.aF x ∂g.e6) +
      2 * (∑ p : I × Fin 3, if ∀ q : I × Fin 3,
          au9 face q.1 q.2 = au9 face p.1 p.2 → q = p then
        a31 D (F p.1) (b p.1) (Q p.1) (p.2 + 1) ((p.2 + 1) + 1)
        else 0) +
      2 * (∑ v : Euler.ali F b,
        ((2 - (Nat.card {e : {e : aSA face //
          Nat.card {p : I × Fin 3 // au9 face p.1 p.2 = e} = 1} //
            (Euler.bx8 face F b e.1).1 = v ∨
              (Euler.bx8 face F b e.1).2 = v} : ℝ) / 2) * Real.pi -
          avo g F b v.1)) =
      4 * Real.pi * ((Nat.card (Euler.ali F b) : ℝ) -
        Nat.card (aSA face) + Nat.card I) := by
  classical
  let _ := Fintype.ofFinite (Euler.ali F b)
  let E := {e : aSA face // Nat.card {p : I × Fin 3 //
    au9 face p.1 p.2 = e} = 1}
  let degree (v : Euler.ali F b) : ℝ := Nat.card {e : E //
    (Euler.bx8 face F b e.1).1 = v ∨
      (Euler.bx8 face F b e.1).2 = v}
  have uJr : (∑ v, degree v) = 2 * Nat.card E :=
    uJo face F b hsource
  have c9l : 3 * (Nat.card I : ℝ) + Nat.card E =
      2 * Nat.card (aSA face) := by
    exact_mod_cast uJs face F b hsource o7 fq cW
  have jw4 := n2R g F b
  have aCa : (∑ i, ∑ k : Fin 3, (Real.pi - au8 g (F i) (b i) k)) =
      3 * Real.pi * Nat.card I - ∑ i, ∑ k : Fin 3, au8 g (F i) (b i) k := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.card_eq_fintype_card]
    ring
  have uJt : (∑ v : Euler.ali F b,
      ((2 - degree v / 2) * Real.pi - avo g F b v.1)) =
      2 * Real.pi * Nat.card (Euler.ali F b) - Real.pi * Nat.card E -
        ∑ i, ∑ k : Fin 3, au8 g (F i) (b i) k := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      ← Finset.sum_div, uJr, jw4]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    ring
  have hgb := uJu face F b hF hFi hsource
    o7 fq cW D Q
  rw [aCa] at hgb
  change _ + 2 * (∑ v : Euler.ali F b,
    ((2 - degree v / 2) * Real.pi - avo g F b v.1)) = _
  rw [uJt]
  have hcard : (Fintype.card I : ℝ) = Nat.card I := by rw [Nat.card_eq_fintype_card]
  rw [hcard] at hgb
  nlinarith [congrArg (fun x : ℝ => Real.pi * x) c9l]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
open agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
local notation "Strip" => Set.preimage (fun p : Plane => p 1) (Ioo (0 : ℝ) 1)
def bO6 (eps : ℝ) (z : Cover) : Plane :=
  g8 (c9 * z.2) (eps + (1 - 2 * eps) * (z.1 - 1))
def eNh (eps : ℝ) : Set Plane :=
  {p | 0 < ‖p‖ ∧ eps + (1 - 2 * eps) * (‖p‖ - 1) ∈ Ioo (0 : ℝ) 1}
theorem la1 (eps : ℝ) :
    Qo ℝ ∞ (bO6 eps) := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · simpa [bO6, g8] using
      (contDiff_const.mul contDiff_snd :
        Qo ℝ ∞ (fun z : Cover => c9 * z.2))
  · simpa [bO6, g8] using
      (contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const)) :
        Qo ℝ ∞ (fun z : Cover => eps + (1 - 2 * eps) * (z.1 - 1)))
private theorem uxO {eps : ℝ}
    (oQ : eps < 1 / 2) (z : Cover) :
    Function.Injective (fderiv ℝ (bO6 eps) z) := by
  have ha : 1 - 2 * eps ≠ 0 := by linarith
  have hP : c9 ≠ 0 := by unfold c9; positivity
  let S : Plane → Cover := fun p => (1 + (p 1 - eps) / (1 - 2 * eps), p 0 / c9)
  have hS : Qo ℝ ∞ S := by
    exact (contDiff_const.add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).div_const
        (1 - 2 * eps))).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const c9)
  have hleft : S ∘ bO6 eps = id := by
    funext w
    apply Prod.ext
    · change 1 + (eps + (1 - 2 * eps) * (w.1 - 1) - eps) / (1 - 2 * eps) = w.1
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ha]
      ring
    · dsimp [S, bO6, g8]
      field_simp [hP]
  have hD := fderiv_comp z (hS.differentiable (by simp) _)
    ((la1 eps).differentiable (by simp) z)
  intro u v huv
  have heq : fderiv ℝ (S ∘ bO6 eps) z u =
      fderiv ℝ (S ∘ bO6 eps) z v := by
    rw [hD]
    exact congrArg (fderiv ℝ S (bO6 eps z)) huv
  simpa only [hleft, fderiv_id, ContinuousLinearMap.id_apply] using heq
theorem la2 (eps : ℝ) :
    IsOpen (eNh eps) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_Ioo.preimage
      (continuous_const.add (continuous_const.mul (continuous_norm.sub continuous_const))))
theorem la3 {eps : ℝ}
    (hpos : 0 < eps) (cQ : eps < 1 / 2) :
    ap4 ⊆ eNh eps := by
  intro p hp
  have ha : 0 < 1 - 2 * eps := by linarith
  have hlo := mul_nonneg ha.le (sub_nonneg.mpr hp.1)
  have hhi := mul_le_mul_of_nonneg_left (show ‖p‖ - 1 ≤ 1 by linarith [hp.2]) ha.le
  exact ⟨lt_of_lt_of_le zero_lt_one hp.1, by constructor <;> nlinarith⟩
private theorem oBR (radius theta : ℝ) :
    afM (radius, theta / c9) = r9 radius theta := by
  have hangle : 2 * Real.pi * (theta / c9) = theta := by
    unfold c9
    field_simp
  ext i
  fin_cases i <;> simp [afM, bvw, r9,
    EuclideanSpace.basisFun_apply, hangle]
theorem uxP
    {M : Type*} {f : Plane → M} {F : Plane → M} {eps : ℝ}
    (hdesc : ∀ z : Cover, 0 < z.1 →
      F (afM z) = f (bO6 eps z))
    {p : Plane} (hp : 0 < p 1 + 1) :
    F (caz p) = f (g8 (p 0) (eps + (1 - 2 * eps) * p 1)) := by
  have hP : c9 ≠ 0 := by unfold c9; positivity
  rw [caz, hdesc _ hp]
  congr 1
  simp [bO6, feu, hP]
variable {n : ℕ} {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin n)) M]
private theorem uxQ
    {f : Plane → M} {F : Plane → M} {eps : ℝ}
    (cQ : eps < 1 / 2)
    (hf : Qf (𝓡 2) (𝓡 n) ∞ f Strip)
    (ajq : ∀ p ∈ Strip, Function.Injective (mfderiv (𝓡 2) (𝓡 n) f p))
    (hdesc : ∀ z : Cover, 0 < z.1 →
      F (afM z) = f (bO6 eps z))
    {z : Cover} (hz : 0 < z.1) (aa9 : bO6 eps z ∈ Strip) :
    Qp (𝓡 2) (𝓡 n) ∞ F (afM z) ∧
      Function.Injective (mfderiv (𝓡 2) (𝓡 n) F (afM z)) := by
  have hfo : Qp (𝓡 2) (𝓡 n) ∞ f (bO6 eps z) :=
    hf.contMDiffAt ((isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous).mem_nhds aa9)
  have hT : Qp 𝓘(ℝ, Cover) (𝓡 2) ∞ (bO6 eps) z :=
    contMDiffAt_iff_contDiffAt.mpr (la1 eps).contDiffAt
  have hcomp := hfo.comp z hT
  obtain ⟨q, hq, hqz, heq⟩ := h7q hdesc hz
  have hqM : Qp (𝓡 2) 𝓘(ℝ, Cover) ∞ q (afM z) :=
    contMDiffAt_iff_contDiffAt.mpr hq
  have uxR : Qp 𝓘(ℝ, Cover) (𝓡 n) ∞
      (f ∘ bO6 eps) (q (afM z)) := hqz.symm ▸ hcomp
  have hF := (uxR.comp _ hqM).congr_of_eventuallyEq heq
  refine ⟨hF, ?_⟩
  have hcover : F ∘ afM =ᶠ[𝓝 z] f ∘ bO6 eps := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with w hw
    exact hdesc w hw
  have aA8 : MDifferentiableAt 𝓘(ℝ, Cover) (𝓡 2) afM z :=
    mdifferentiableAt_iff_differentiableAt.mpr
      (bfx.differentiable (by simp) z)
  have hD := hcover.mfderiv_eq (I := 𝓘(ℝ, Cover)) (I' := 𝓡 n)
  rw [mfderiv_comp z (hF.mdifferentiableAt (by simp)) aA8,
    mfderiv_comp z (hfo.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, mfderiv_eq_fderiv] at hD
  have hinj : Function.Injective
      ((mfderiv (𝓡 2) (𝓡 n) F (afM z)).comp (fderiv ℝ afM z)) := by
    rw [hD]
    exact (ajq _ aa9).comp (uxO cQ z)
  obtain ⟨A, hA⟩ := h7p hz.ne'
  rw [← hA] at hinj
  intro u v huv
  obtain ⟨u, rfl⟩ := A.surjective u
  obtain ⟨v, rfl⟩ := A.surjective v
  exact congrArg A (hinj huv)
theorem uxS
    {f : Plane → M}
    (p8 : ∀ x s : ℝ, f (g8 (x + c9) s) = f (g8 x s))
    (hf : Qf (𝓡 2) (𝓡 n) ∞ f Strip)
    (ajq : ∀ p ∈ Strip, Function.Injective (mfderiv (𝓡 2) (𝓡 n) f p))
    {eps : ℝ} (hpos : 0 < eps) (cQ : eps < 1 / 2) :
    ∃ F : Plane → M,
      (∀ z : Cover, 0 < z.1 → F (afM z) = f (bO6 eps z)) ∧
      IsOpen (eNh eps) ∧
      ap4 ⊆ eNh eps ∧
      Qf (𝓡 2) (𝓡 n) ∞ F (eNh eps) ∧
      (∀ p ∈ eNh eps,
        Function.Injective (mfderiv (𝓡 2) (𝓡 n) F p)) ∧
      (∀ theta : ℝ, F (r9 1 theta) = f (g8 theta eps)) ∧
      ∀ theta : ℝ, F (r9 2 theta) = f (g8 theta (1 - eps)) := by
  obtain ⟨F, hdesc⟩ := ow8
    (f ∘ bO6 eps) (by
      intro r t
      change f (g8 (c9 * (t + 1)) _) =
        f (g8 (c9 * t) _)
      rw [mul_add, mul_one, p8])
  have l7 {p : Plane} (hp : p ∈ eNh eps) :
      Qp (𝓡 2) (𝓡 n) ∞ F p ∧
        Function.Injective (mfderiv (𝓡 2) (𝓡 n) F p) := by
    obtain ⟨z, hz, rfl⟩ := gur (norm_pos_iff.mp hp.1)
    apply uxQ cQ hf ajq hdesc hz
    change eps + (1 - 2 * eps) * (z.1 - 1) ∈ Ioo (0 : ℝ) 1
    simpa only [afM, csN, abs_of_pos hz] using hp.2
  refine ⟨F, hdesc, la2 eps,
    la3 hpos cQ,
    (fun p hp => (l7 hp).1.contMDiffWithinAt), (fun p hp => (l7 hp).2), ?_, ?_⟩
  · intro theta
    have h := hdesc (1, theta / c9) (by norm_num)
    have hP : c9 ≠ 0 := by unfold c9; positivity
    have hangle : c9 * (theta / c9) = theta := by field_simp [hP]
    simpa only [oBR, Function.comp_apply, bO6, Prod.fst, Prod.snd,
      sub_self, mul_zero, add_zero, hangle] using h
  · intro theta
    have h := hdesc (2, theta / c9) (by norm_num)
    have hP : c9 ≠ 0 := by unfold c9; positivity
    have hangle : c9 * (theta / c9) = theta := by field_simp [hP]
    have oQ : eps + (1 - 2 * eps) = 1 - eps := by ring
    simpa only [oBR, Function.comp_apply, bO6, Prod.fst, Prod.snd,
      show (2 : ℝ) - 1 = 1 by norm_num, mul_one, hangle, oQ] using h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold
namespace PoincareMT.avb
private theorem t3S
    {H : aW → lQ} {E : lQ → lQ}
    {U : Set aW} {W : Set lQ}
    (hU : IsOpen U) (hW : IsOpen W) (hH : Qk ℝ ∞ H U)
    (hE : Qk ℝ ∞ E W) (hmap : MapsTo H U W)
    {z : aW} (hz : z ∈ U) (u v : aW) :
    fderiv ℝ (fderiv ℝ (E ∘ H)) z u v =
      fderiv ℝ (fderiv ℝ E) (H z) (fderiv ℝ H z u) (fderiv ℝ H z v) +
        fderiv ℝ E (H z) (fderiv ℝ (fderiv ℝ H) z u v) := by
  have hHd := (hH.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hHD : Qn ℝ (fderiv ℝ H) z :=
    ((hH.fderiv_of_isOpen (m := ∞) hU (by simp)).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hED : Qn ℝ (fderiv ℝ E) (H z) :=
    ((hE.fderiv_of_isOpen (m := ∞) hW (by simp)).contDiffAt
      (hW.mem_nhds (hmap hz))).differentiableAt (by simp)
  have iJ : fderiv ℝ (E ∘ H) =ᶠ[𝓝 z]
      fun w => (fderiv ℝ E (H w)).comp (fderiv ℝ H w) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact fderiv_comp w ((hE.contDiffAt (hW.mem_nhds (hmap hw))).differentiableAt (by simp))
      ((hH.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))
  have t3T : Qn ℝ (fun w => fderiv ℝ E (H w)) z := hED.comp z hHd
  rw [iJ.fderiv_eq, fderiv_clm_comp t3T hHD]
  have hchain : fderiv ℝ (fun w => fderiv ℝ E (H w)) z =
      (fderiv ℝ (fderiv ℝ E) (H z)).comp (fderiv ℝ H z) :=
    (hED.hasFDerivAt.comp z hHd.hasFDerivAt).fderiv
  simp only [hchain, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _
private theorem k4R
    (E : Qe lQ lQ)
    (hE : Qk ℝ ∞ E E.source) (hEs : Qk ℝ ∞ E.symm E.target)
    {y : lQ} (hy : y ∈ E.source) (v : lQ) :
    fderiv ℝ E.symm (E y) (fderiv ℝ E y v) = v := by
  have heq : (E.symm ∘ E) =ᶠ[𝓝 y] id := by
    filter_upwards [E.open_source.mem_nhds hy] with x hx
    exact E.left_inv hx
  have hd := ((hEs.contDiffAt (E.open_target.mem_nhds (E.map_source hy))).differentiableAt
    (by simp)).hasFDerivAt.comp y
      ((hE.contDiffAt (E.open_source.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hh := congrArg (fun A : lQ →L[ℝ] lQ => A v) hd.fderiv
  rw [heq.fderiv_eq, fderiv_id] at hh
  exact hh.symm
private theorem oqf
    (g : RiemannianMetric 3 lQ)
    (E : Qe lQ lQ)
    (hE : Qk ℝ ∞ E E.source) (hEs : Qk ℝ ∞ E.symm E.target)
    {K : Set lQ} (hK : Qi K) (hKS : K ⊆ E.source) :
    ∃ lower upper : ℝ, 0 < lower ∧ 0 ≤ upper ∧
      ∀ y ∈ K, ∀ v : lQ,
        lower * ‖v‖ ^ 2 ≤ g.c7 E.symm (E y) v v ∧
          g.c7 E.symm (E y) v v ≤ upper * ‖v‖ ^ 2 := by
  let G := fun y => g.c7 E.symm (E y)
  have hG : ContinuousOn G K := by
    have hcoeff : ContinuousOn (g.c7 E.symm) E.target := by
      intro y hy
      exact (g.aii
        (hEs.contDiffAt (E.open_target.mem_nhds hy)).contMDiffAt).continuousAt.continuousWithinAt
    exact hcoeff.comp (hE.continuousOn.mono hKS) (fun y hy => E.map_source (hKS hy))
  have hpos (y : lQ) (hy : y ∈ K) (v : lQ) (hv : v ≠ 0) :
      0 < G y v v := by
    change 0 < g.inner (E.symm (E y))
      (mfderiv (𝓡 3) (𝓡 3) E.symm (E y) v) (mfderiv (𝓡 3) (𝓡 3) E.symm (E y) v)
    apply g.pos
    rw [mfderiv_eq_fderiv]
    intro hz
    have hh := k4R E.symm hEs hE (E.map_source (hKS hy)) v
    have hz' : fderiv ℝ E.symm (E y) v = 0 := by simpa +instances only using! hz
    have hh' : fderiv ℝ E y (fderiv ℝ E.symm (E y) v) = v := by
      simpa +instances only [OpenPartialHomeomorph.symm_symm, E.left_inv (hKS hy)] using! hh
    rw [hz', map_zero] at hh'
    exact hv hh'.symm
  let S := K ×ˢ sphere (0 : lQ) 1
  have hS : Qi S := hK.prod (isCompact_sphere _ _)
  have hfun : ContinuousOn (fun z : lQ × lQ => G z.1 z.2 z.2) S :=
    (((hG.comp continuousOn_fst (fun _ hz => hz.1)).clm_apply continuousOn_snd).clm_apply
      continuousOn_snd)
  have mo (z : lQ × lQ) (hz : z ∈ S) : 0 < G z.1 z.2 z.2 := by
    apply hpos z.1 hz.1 z.2
    intro heq
    have hn := mem_sphere_zero_iff_norm.mp hz.2
    rw [heq, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨lower, jG, hlo⟩ := hS.exists_forall_le' hfun mo
  obtain ⟨upper, hhi⟩ := hS.exists_bound_of_continuousOn hfun
  refine ⟨lower, max upper 0, jG, le_max_right _ _, ?_⟩
  intro y hy v
  by_cases hv : v = 0
  · simp [hv]
  let w : lQ := (‖v‖⁻¹ : ℝ) • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hrep : ‖v‖ • w = v := by
    simp only [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hwS : (y, w) ∈ S := ⟨hy, mem_sphere_zero_iff_norm.mpr hw⟩
  have heq : G y v v = ‖v‖ ^ 2 * G y w w := by
    calc
      _ = G y (‖v‖ • w) (‖v‖ • w) := by rw [hrep]
      _ = _ := by simp only [map_smul, smul_apply, smul_eq_mul]; ring
  change lower * ‖v‖ ^ 2 ≤ G y v v ∧ G y v v ≤ max upper 0 * ‖v‖ ^ 2
  rw [heq]
  constructor
  · simpa only [mul_comm lower] using mul_le_mul_of_nonneg_left (hlo _ hwS) (sq_nonneg ‖v‖)
  · rw [mul_comm (max upper 0)]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((hhi _ hwS).trans (le_max_left _ _))) (sq_nonneg ‖v‖)
theorem t3U
    {g : RiemannianMetric 3 lQ} (D : aO g)
    {H : aW → lQ} {U : Set aW} (hU : IsOpen U)
    (hH : Qk ℝ ∞ H U)
    (E : Qe lQ lQ)
    (hE : Qk ℝ ∞ E E.source) (hmap : MapsTo H U E.source)
    (heq : ∀ z ∈ U, (∑ i : Fin 2, fderiv ℝ (fderiv ℝ H) z
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) +
      ∑ i : Fin 2, ak2.ajw D (H z)
        (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0)
    {z : aW} (hz : z ∈ U) :
    (∑ i : Fin 2, fderiv ℝ (fderiv ℝ (E ∘ H)) z
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      ∑ i : Fin 2,
        (fderiv ℝ (fderiv ℝ E) (H z)
          (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ i)) -
        fderiv ℝ E (H z) (ak2.ajw D (H z)
          (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ i)))) := by
  simp_rw [t3S hU E.open_source hH hE hmap hz]
  rw [Finset.sum_add_distrib, ← map_sum, eq_neg_of_add_eq_zero_left (heq z hz), map_neg,
    Finset.sum_sub_distrib, map_sum, sub_eq_add_neg]
set_option maxHeartbeats 1800000 in
theorem t3V
    {g : RiemannianMetric 3 lQ} (D : aO g)
    {H : aW → lQ} {U : Set aW} {K : Set lQ}
    (hU : IsOpen U) (hH : Qk ℝ ∞ H U)
    (hK : Qi K) (hHK : MapsTo H U K)
    (E : Qe lQ lQ)
    (hE : Qk ℝ ∞ E E.source) (hEs : Qk ℝ ∞ E.symm E.target)
    (hKS : K ⊆ E.source) (j : Fin 3)
    (heq : ∀ z ∈ U, (∑ i : Fin 2, fderiv ℝ (fderiv ℝ H) z
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) +
      ∑ i : Fin 2, ak2.ajw D (H z)
        (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0)
    (hdiag : ∀ z ∈ U,
      g.inner (H z) (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
      g.inner (H z) (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
        (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 1)))
    (aIE : ∀ z ∈ U,
      g.inner (H z) (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U,
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ (E ∘ H)) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤
        C * ∑ k : Fin 3, if k = j then 0 else
          ∑ i : Fin 2, (fderiv ℝ (E ∘ H) z (EuclideanSpace.basisFun (Fin 2) ℝ i) k) ^ 2 := by
  classical
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hE1 := hE.fderiv_of_isOpen (m := ∞) E.open_source (by simp)
  have hE2 := hE1.fderiv_of_isOpen (m := ∞) E.open_source (by simp)
  obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn (hE1.continuousOn.mono hKS)
  obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn (hE2.continuousOn.mono hKS)
  obtain ⟨BG, hBG, hGB⟩ := aLT.k3A D hK
  have fH3 : ContinuousOn (fun y => fderiv ℝ E.symm (E y)) K :=
    (hEs.fderiv_of_isOpen (m := ∞) E.open_target (by simp)).continuousOn.comp
      (hE.continuousOn.mono hKS) (fun y hy => E.map_source (hKS hy))
  obtain ⟨BA, hBA⟩ := hK.exists_bound_of_continuousOn fH3
  obtain ⟨lower, upper, jG, j4, d7⟩ := oqf g E hE hEs hK hKS
  let Q := max B2 0 + max B1 0 * BG
  let A := max BA 0
  let T := 2 * upper / lower
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hA : 0 ≤ A := le_max_right _ _
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  refine ⟨Q * A ^ 2 * T, by positivity, ?_⟩
  intro z hz
  let v := fun i : Fin 2 => fderiv ℝ H z (b i)
  let w := fun i : Fin 2 => fderiv ℝ (E ∘ H) z (b i)
  have hy : H z ∈ K := hHK hz
  have hs : H z ∈ E.source := hKS hy
  have hHd := (hH.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hEd := (hE.contDiffAt (E.open_source.mem_nhds hs)).differentiableAt (by simp)
  have hw (i : Fin 2) : w i = fderiv ℝ E (H z) (v i) := by
    dsimp only [w, v]
    rw [fderiv_comp z hEd hHd, ContinuousLinearMap.comp_apply]
  have wL (i : Fin 2) : fderiv ℝ E.symm (E (H z)) (w i) = v i := by
    rw [hw]
    exact k4R E hE hEs hs (v i)
  let G := g.c7 E.symm (E (H z))
  have hG (a c : lQ) : G a c = g.inner (H z)
      (fderiv ℝ E.symm (E (H z)) a) (fderiv ℝ E.symm (E (H z)) c) := by
    simp +instances only [G, RiemannianMetric.c7,
      ContinuousLinearMap.bilinearComp_apply, mfderiv_eq_fderiv]
    convert! congrArg (fun y : lQ => g.jd y
      (fderiv ℝ E.symm (E (H z)) a) (fderiv ℝ E.symm (E (H z)) c)) (E.left_inv hs) using 1
  have hcols (i k : Fin 2) : G (w i) (w k) = g.inner (H z) (v i) (v k) := by
    rw [hG, wL, wL]
  have adx : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 ≤ T *
      ∑ k : Fin 3, if k = j then 0 else w 0 k ^ 2 + w 1 k ^ 2 :=
    t3d G
      (fun a c => by rw [hG, hG]; exact g.symm _ _ _) jG j4
      (fun a => (d7 _ hy a).1) (fun a => (d7 _ hy a).2) j (w 0) (w 1)
      (by rw [hcols, hcols]; exact hdiag z hz) (by rw [hcols]; exact aIE z hz)
  have oqg (i : Fin 2) : ‖v i‖ ≤ A * ‖w i‖ := by
    rw [← wL i]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hBA _ hy).trans (le_max_left _ _)) (norm_nonneg _))
  have hsum : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 ≤ A ^ 2 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by
    have h0 := pow_le_pow_left₀ (norm_nonneg (v 0)) (oqg 0) 2
    have h1 := pow_le_pow_left₀ (norm_nonneg (v 1)) (oqg 1) 2
    rw [mul_pow] at h0 h1
    nlinarith
  have hterm (i : Fin 2) :
      ‖fderiv ℝ (fderiv ℝ E) (H z) (v i) (v i) -
        fderiv ℝ E (H z) (ak2.ajw D (H z) (v i) (v i))‖ ≤
          Q * ‖v i‖ ^ 2 := by
    have kJ : ‖fderiv ℝ (fderiv ℝ E) (H z) (v i) (v i)‖ ≤ max B2 0 * ‖v i‖ ^ 2 := by
      calc
        _ ≤ ‖fderiv ℝ (fderiv ℝ E) (H z)‖ * ‖v i‖ * ‖v i‖ :=
          (fderiv ℝ (fderiv ℝ E) (H z)).le_opNorm₂ _ _
        _ ≤ max B2 0 * ‖v i‖ * ‖v i‖ := by gcongr; exact (hB2 _ hy).trans (le_max_left _ _)
        _ = _ := by ring
    have fO : ‖fderiv ℝ E (H z) (ak2.ajw D (H z) (v i) (v i))‖ ≤
        max B1 0 * (BG * ‖v i‖ ^ 2) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((hB1 _ hy).trans (le_max_left _ _)) (hGB _ hy _)
          (norm_nonneg _) (le_max_right _ _))
    exact (norm_sub_le _ _).trans (by dsimp only [Q]; nlinarith)
  have ab7 : ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ (E ∘ H)) z (b i) (b i)‖ ≤
      Q * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
    rw [t3U D hU hH E hE (fun x hx => hKS (hHK hx)) heq hz]
    calc
      _ ≤ ∑ i : Fin 2, ‖fderiv ℝ (fderiv ℝ E) (H z) (v i) (v i) -
          fderiv ℝ E (H z) (ak2.ajw D (H z) (v i) (v i))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i : Fin 2, Q * ‖v i‖ ^ 2 := Finset.sum_le_sum (fun i _ => hterm i)
      _ = _ := by rw [Fin.sum_univ_two]; ring
  change ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ (E ∘ H)) z (b i) (b i)‖ ≤
    Q * A ^ 2 * T * ∑ k : Fin 3, if k = j then 0 else ∑ i : Fin 2, w i k ^ 2
  have hright : (∑ k : Fin 3, if k = j then 0 else ∑ i : Fin 2, w i k ^ 2) =
      ∑ k : Fin 3, if k = j then 0 else w 0 k ^ 2 + w 1 k ^ 2 := by
    simp only [Fin.sum_univ_two]
  rw [hright]
  calc
    _ ≤ Q * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := ab7
    _ ≤ Q * (A ^ 2 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)) := mul_le_mul_of_nonneg_left hsum hQ
    _ ≤ Q * (A ^ 2 * (T * ∑ k : Fin 3, if k = j then 0 else w 0 k ^ 2 + w 1 k ^ 2)) := by
      gcongr
    _ = _ := by ring
private theorem t3W (H : aW → lQ)
    (z u v : ℂ) :
    fderiv ℝ (fderiv ℝ (H ∘ Complex.orthonormalBasisOneI.repr)) z u v =
      fderiv ℝ (fderiv ℝ H) (Complex.orthonormalBasisOneI.repr z)
        (Complex.orthonormalBasisOneI.repr u) (Complex.orthonormalBasisOneI.repr v) := by
  let e := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have h := e.iteratedFDerivWithin_comp_right H uniqueDiffOn_univ (mem_univ (e z)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  have hh := congrArg (fun T => T ![u, v]) h
  simpa only [iteratedFDeriv_two_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    Function.comp_apply, ContinuousLinearEquiv.coe_coe, Matrix.cons_val_zero,
    Matrix.cons_val_one, e, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hh
theorem t2D
    {g : RiemannianMetric 3 lQ} (D : aO g)
    {H : aW → lQ} {z : ℂ}
    (hH : ContDiffAt ℝ ∞ H (Complex.orthonormalBasisOneI.repr z))
    (heq : amO.ahO (amO.amD (H ∘ Complex.orthonormalBasisOneI.repr)) z =
      amO.bfp D (H ∘ Complex.orthonormalBasisOneI.repr) z
        (amO.amD (H ∘ Complex.orthonormalBasisOneI.repr) z)) :
    (∑ i : Fin 2, fderiv ℝ (fderiv ℝ H) (Complex.orthonormalBasisOneI.repr z)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) +
      ∑ i : Fin 2, ak2.ajw D (H (Complex.orthonormalBasisOneI.repr z))
        (fderiv ℝ H (Complex.orthonormalBasisOneI.repr z) (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ H (Complex.orthonormalBasisOneI.repr z)
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0 := by
  let e := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hHs : ContDiffAt ℝ ∞ (H ∘ Complex.orthonormalBasisOneI.repr) z :=
    hH.comp z e.contDiff.contDiffAt
  have hcol (v : ℂ) : fderiv ℝ (H ∘ Complex.orthonormalBasisOneI.repr) z v =
      fderiv ℝ H (e z) (e v) :=
    congrArg (fun L : ℂ →L[ℝ] lQ => L v)
      (((hH.differentiableAt (by simp)).hasFDerivAt.comp z e.hasFDerivAt).fderiv)
  have he1 : e 1 = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i; fin_cases i <;>
      simp [e, Complex.orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have heI : e Complex.I = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;>
      simp [e, Complex.orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  rw [amO.jse hHs, amO.k23] at heq
  have hh := congrArg (fun v : Fin 3 → ℂ => (2 : ℂ) • v) heq
  simp only [smul_smul, mul_neg, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    one_smul, neg_one_smul] at hh
  simp only [t3W, hcol] at hh
  change amO.aTt
    (fderiv ℝ (fderiv ℝ H) (e z) (e 1) (e 1) +
      fderiv ℝ (fderiv ℝ H) (e z) (e Complex.I) (e Complex.I)) =
    -amO.aTt
      (ak2.ajw D (H (e z))
        (fderiv ℝ H (e z) (e 1)) (fderiv ℝ H (e z) (e 1)) +
        ak2.ajw D (H (e z))
          (fderiv ℝ H (e z) (e Complex.I)) (fderiv ℝ H (e z) (e Complex.I))) at hh
  rw [he1, heI] at hh
  ext k
  have hk := congrArg (fun v : Fin 3 → ℂ => (v k).re) hh
  simp only [amO.aTt, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, PiLp.proj_apply,
    Pi.neg_apply, Complex.neg_re, Complex.ofReal_re, PiLp.add_apply] at hk
  simpa only [Fin.sum_univ_two, PiLp.add_apply, PiLp.zero_apply, e,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using add_eq_zero_iff_eq_neg.mpr hk
theorem t2E
    (g : RiemannianMetric 3 lQ) {H : aW → lQ} {z : ℂ} {a : ℝ}
    (hH : DifferentiableAt ℝ H (Complex.orthonormalBasisOneI.repr z))
    (abP : ∀ v : ℂ,
      g.inner (H (Complex.orthonormalBasisOneI.repr z))
        (fderiv ℝ (H ∘ Complex.orthonormalBasisOneI.repr) z v)
        (fderiv ℝ (H ∘ Complex.orthonormalBasisOneI.repr) z v) = a * ‖v‖ ^ 2) :
    let x := Complex.orthonormalBasisOneI.repr z
    let v := fderiv ℝ H x (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    let w := fderiv ℝ H x (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    g.inner (H x) v v = g.inner (H x) w w ∧ g.inner (H x) v w = 0 := by
  let e := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let v := fderiv ℝ H (e z) (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let w := fderiv ℝ H (e z) (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have hcol (b : ℂ) : fderiv ℝ (H ∘ Complex.orthonormalBasisOneI.repr) z b =
      fderiv ℝ H (e z) (e b) :=
    congrArg (fun L : ℂ →L[ℝ] lQ => L b) (hH.hasFDerivAt.comp z e.hasFDerivAt).fderiv
  have he1 : e 1 = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i; fin_cases i <;>
      simp [e, Complex.orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have heI : e Complex.I = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;>
      simp [e, Complex.orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have hv : g.inner (H (e z)) v v = a := by
    simpa +instances only [hcol, he1, norm_one, one_pow, mul_one] using! abP 1
  have hw : g.inner (H (e z)) w w = a := by
    simpa +instances only [hcol, heI, Complex.norm_I, one_pow, mul_one] using! abP Complex.I
  have hsum := abP (1 + Complex.I)
  rw [hcol, map_add, he1, heI, map_add] at hsum
  have hnorm : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    norm_num [Complex.sq_norm, Complex.normSq_apply]
  rw [hnorm] at hsum
  change g.inner (H (e z)) (v + w) (v + w) = a * 2 at hsum
  simp only [map_add, add_apply] at hsum
  have hsym := g.symm (H (e z)) w v
  change g.inner (H (e z)) v v = g.inner (H (e z)) w w ∧ g.inner (H (e z)) v w = 0
  exact ⟨hv.trans hw.symm, by linarith⟩
theorem t3X (g : RiemannianMetric 3 lQ)
    {H : aW → lQ} {U K : Set aW}
    (hU : IsOpen U) (hUK : U ⊆ K) (hK : IsCompact K)
    (hHc : ContinuousOn H K) (hH : ContDiffOn ℝ ∞ H U)
    (E : OpenPartialHomeomorph lQ lQ)
    (hE : ContDiffOn ℝ ∞ E E.source) (hEs : ContDiffOn ℝ ∞ E.symm E.target)
    (hsource : MapsTo H K E.source)
    (hdiag : ∀ z ∈ U,
      g.inner (H z) (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
      g.inner (H z) (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
        (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 1)))
    (aIE : ∀ z ∈ U,
      g.inner (H z) (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = 0) :
    let G := fun z => g.c7 E.symm (E (H z))
    ContinuousOn G K ∧
      (∀ z ∈ K, ∀ v w, G z v w = G z w v) ∧
      (∀ z ∈ K, ∀ v : lQ, v ≠ 0 → 0 < G z v v) ∧
      (∀ z ∈ U,
        G z (fderiv ℝ (E ∘ H) z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (fderiv ℝ (E ∘ H) z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
        G z (fderiv ℝ (E ∘ H) z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
          (fderiv ℝ (E ∘ H) z (EuclideanSpace.basisFun (Fin 2) ℝ 1))) ∧
      (∀ z ∈ U,
        G z (fderiv ℝ (E ∘ H) z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (fderiv ℝ (E ∘ H) z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = 0) := by
  let G := fun z => g.c7 E.symm (E (H z))
  have hcoeff : ContinuousOn (g.c7 E.symm) E.target := by
    intro y hy
    exact (g.aii
      (hEs.contDiffAt (E.open_target.mem_nhds hy)).contMDiffAt).continuousAt.continuousWithinAt
  have hc : ContinuousOn G K := hcoeff.comp (hE.continuousOn.comp hHc hsource)
    (fun z hz => E.map_source (hsource hz))
  obtain ⟨lower, _upper, jG, _hupper, hbound⟩ :=
    oqf g E hE hEs (hK.image_of_continuousOn hHc)
      (by rintro _ ⟨z, hz, rfl⟩; exact hsource hz)
  have hG (z : aW) (hz : z ∈ K) (v w : lQ) :
      G z v w = g.inner (H z) (fderiv ℝ E.symm (E (H z)) v)
        (fderiv ℝ E.symm (E (H z)) w) := by
    simp +instances only [G, RiemannianMetric.c7,
      ContinuousLinearMap.bilinearComp_apply, mfderiv_eq_fderiv]
    convert! congrArg (fun y : lQ => g.jd y
      (fderiv ℝ E.symm (E (H z)) v) (fderiv ℝ E.symm (E (H z)) w))
        (E.left_inv (hsource hz)) using 1
  have hcols (z : aW) (hz : z ∈ U) (i k : Fin 2) :
      G z (fderiv ℝ (E ∘ H) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ (E ∘ H) z (EuclideanSpace.basisFun (Fin 2) ℝ k)) =
      g.inner (H z) (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ H z (EuclideanSpace.basisFun (Fin 2) ℝ k)) := by
    have hs := hsource (hUK hz)
    rw [hG z (hUK hz), fderiv_comp z
      ((hE.contDiffAt (E.open_source.mem_nhds hs)).differentiableAt (by simp))
      ((hH.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply, k4R E hE hEs hs]
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · intro z hz v w
    rw [hG z hz, hG z hz]
    exact g.symm _ _ _
  · intro z hz v hv
    exact (mul_pos jG (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      (hbound (H z) (mem_image_of_mem H hz) v).1
  · intro z hz
    rw [hcols z hz, hcols z hz]
    exact hdiag z hz
  · intro z hz
    rw [hcols z hz]
    exact aIE z hz
end PoincareMT.avb
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff SchwartzMap
namespace PoincareMT.avb
private theorem t4w {N : ℕ} {U : Set aW}
    (hU : IsOpen U)
    (X : atO (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) U)
    (hX : ContDiffOn ℝ ∞ X.value U)
    (hD : ∀ i, MemLp (X.derivative i) 2 (volume.restrict U)) {C : ℝ}
    (hgrowth : ∀ z ∈ U,
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤
        C * ∑ i : Fin 2, ‖fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2) :
    let f := fun k z => (∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) k
    (∀ k, IntegrableOn (f k) U) ∧
      (∀ k, ∀ᵐ z ∂volume.restrict U,
        |f k z| ≤ C * ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ∧
      ∀ k (test : 𝓢(aW, ℝ)), HasCompactSupport test → tsupport test ⊆ U →
        (∫ z in U, ∑ i : Fin 2, X.derivative i z k *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
            -(∫ z in U, f k z * test z) := by
  classical
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let f := fun k z => (∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z (b i) (b i)) k
  have hX1 : ContDiffOn ℝ 1 (id ∘ X.value) U := hX.of_le (by simp)
  have hcol (i : Fin 2) : (fun z => fderiv ℝ X.value z (b i))
      =ᵐ[volume.restrict U] X.derivative i :=
    aLT.jsE hU X X.value hX1 (ae_of_all _ fun _ => rfl) i
  have dmg : IntegrableOn (fun z => ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) U :=
    integrable_finsetSum _ (fun i _ => (hD i).norm.integrable_sq)
  have hfc (k : Fin N) : ContinuousOn (f k) U := by
    have h2 := (hX.fderiv_of_isOpen (m := ∞) hU (by simp)).fderiv_of_isOpen
      (m := ∞) hU (by simp)
    change ContinuousOn ((EuclideanSpace.proj (𝕜 := ℝ) k) ∘
      fun z => ∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z (b i) (b i)) U
    apply (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn
    apply continuousOn_finsetSum
    intro i _
    exact (h2.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hfg (k : Fin N) : ∀ᵐ z ∂volume.restrict U,
      |f k z| ≤ C * ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr hcol, ae_restrict_mem hU.measurableSet] with z hd hz
    have hp := PiLp.norm_apply_le
      (∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z (b i) (b i)) k
    rw [Real.norm_eq_abs] at hp
    exact hp.trans (by simpa only [b, hd] using hgrowth z hz)
  refine ⟨(fun k => (dmg.const_mul C).mono'
    ((hfc k).aestronglyMeasurable hU.measurableSet)
      (by simpa only [Real.norm_eq_abs] using hfg k)), hfg, ?_⟩
  intro k test hc hs
  let row := fun i z => (fderiv ℝ X.value z (b i)) k
  have hrow (i : Fin 2) : ContDiffOn ℝ 1 (row i) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn
      ((hX.fderiv_of_isOpen (m := 1) hU (by decide)).clm_apply contDiffOn_const)
  have fJI (i : Fin 2) (z : aW) (hz : z ∈ U) :
      fderiv ℝ (row i) z (b i) = (fderiv ℝ (fderiv ℝ X.value) z (b i) (b i)) k := by
    have hDf : DifferentiableAt ℝ (fderiv ℝ X.value) z :=
      ((hX.fderiv_of_isOpen (m := 1) hU (by decide)).contDiffAt
        (hU.mem_nhds hz)).differentiableAt
        one_ne_zero
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z
      (hDf.clm_apply (differentiableAt_const (b i))).hasFDerivAt
    have hh := congrArg (fun L : aW →L[ℝ] ℝ => L (b i)) hd.fderiv
    change fderiv ℝ (row i) z (b i) =
      (fderiv ℝ (fun z => fderiv ℝ X.value z (b i)) z (b i)) k at hh
    rw [fderiv_clm_apply hDf (differentiableAt_const (b i))] at hh
    simpa only [ContinuousLinearMap.comp_apply, fderiv_fun_const, Pi.zero_apply, zero_apply,
      map_zero, add_apply, zero_add, ContinuousLinearMap.flip_apply] using hh
  have hi (i : Fin 2) := aLT.jsD hU (hrow i) test hc hs (b i)
  have aaj : (∫ z in U, ∑ i : Fin 2, row i z * fderiv ℝ test z (b i)) =
      -(∫ z in U, f k z * test z) := by
    rw [integral_finsetSum _ (fun i _ => (hi i).2.1)]
    have k4Y : (fun z => f k z * test z) =ᵐ[volume.restrict U]
        fun z => ∑ i : Fin 2, fderiv ℝ (row i) z (b i) * test z := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      simp only [fJI _ z hz, f, Fin.sum_univ_two, PiLp.add_apply, add_mul]
    rw [integral_congr_ae k4Y, integral_finsetSum _ (fun i _ => (hi i).1)]
    simp_rw [(hi _).2.2]
    rw [Finset.sum_neg_distrib, neg_neg]
  calc
    _ = ∫ z in U, ∑ i : Fin 2, row i z * fderiv ℝ test z (b i) := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hcol] with z hz
      simp only [row, hz, b]
    _ = _ := aaj
private theorem k4Z {N : ℕ} {R beta Λ : ℝ} (hR : 0 < R)
    (X : atO (id : Qb ℝ (Fin N) → Qb ℝ (Fin N))
      (ball (0 : aW) R))
    (Y : atO (id : Qb ℝ (Fin N) → Qb ℝ (Fin N))
      (ball (0 : aW) (R / 4)))
    (hY : ∀ i z, Y.derivative i z = if 0 ≤ z 1 then X.derivative i z else
      (if i = 0 then (-1 : ℝ) else 1) • X.derivative i (akb z))
    (avF : ∀ x ∈ closedBall (0 : aW) (R / 4), ∀ r : ℝ, 0 < r → r ≤ R / 4 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ≤
        Λ * r ^ (2 * beta)) :
    ∀ x ∈ ball (0 : aW) (R / 16), ∀ r : ℝ, 0 < r → r ≤ R / 32 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2) ≤
        (2 * Λ) * r ^ (2 * beta) := by
  classical
  let f := fun z => ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2
  let K := closedBall (0 : aW) (R / 2)
  have hKX : K ⊆ ball (0 : aW) R := closedBall_subset_ball (by linarith)
  have hf : IntegrableOn f K := integrable_finsetSum _ fun i _ =>
    (X.a0B i K (isCompact_closedBall _ _) hKX).norm.integrable_sq
  have hpre : akb ⁻¹' K = K := by
    ext z
    simp only [K, mem_preimage, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
  have hfr : IntegrableOn (fun z => f (akb z)) K := by
    have hh := (akb.measurePreserving.restrict_preimage_emb
      akb.toHomeomorph.measurableEmbedding K).integrable_comp_of_integrable hf
    change Integrable (fun z => f (akb z)) (volume.restrict K)
    simpa only [hpre, Function.comp_def] using hh
  intro x hx r hr hrr
  have hxn : ‖x‖ < R / 16 := mem_ball_zero_iff.mp hx
  have hball : closedBall x r ⊆ ball (0 : aW) (R / 4) := by
    apply closedBall_subset_ball'
    rw [dist_zero_right]
    linarith
  have bSx : closedBall x r ⊆ K := hball.trans
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  have hYI : IntegrableOn (fun z => ∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2)
      (closedBall x r) := integrable_finsetSum _ fun i _ =>
    (Y.a0B i _ (isCompact_closedBall _ _) hball).norm.integrable_sq
  have hpoint (z : aW) :
      (∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2) ≤ f z + f (akb z) := by
    have hf0 (w : aW) : 0 ≤ f w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hz : 0 ≤ z 1
    · simpa only [hY, if_pos hz] using le_add_of_nonneg_right (hf0 (akb z))
    · have he : (∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2) = f (akb z) := by
        simp only [hY, if_neg hz, Fin.sum_univ_two, f]
        norm_num
      rw [he]
      exact le_add_of_nonneg_left (hf0 z)
  have k40 : akb ⁻¹' closedBall (akb x) r =
      closedBall x r := by
    ext z
    simp only [mem_preimage, mem_closedBall, LinearIsometryEquiv.dist_map]
  have apo : (∫ z in closedBall x r, f (akb z)) =
      ∫ z in closedBall (akb x) r, f z := by
    have hh := akb.measurePreserving.setIntegral_preimage_emb
      akb.toHomeomorph.measurableEmbedding f
        (closedBall (akb x) r)
    simpa only [k40] using hh
  have hxc : x ∈ closedBall (0 : aW) (R / 4) :=
    mem_closedBall_zero_iff.mpr (by linarith)
  have hxr : akb x ∈ closedBall (0 : aW) (R / 4) := by
    simpa only [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map] using hxc
  calc
    _ ≤ ∫ z in closedBall x r, f z + f (akb z) :=
      setIntegral_mono_on hYI ((hf.mono_set bSx).add (hfr.mono_set bSx))
        measurableSet_closedBall (fun z _ => hpoint z)
    _ = (∫ z in closedBall x r, f z) +
        ∫ z in closedBall (akb x) r, f z := by
      rw [integral_add (hf.mono_set bSx) (hfr.mono_set bSx), apo]
    _ ≤ Λ * r ^ (2 * beta) + Λ * r ^ (2 * beta) :=
      add_le_add (avF x hxc r hr (by linarith))
        (avF _ hxr r hr (by linarith))
    _ = _ := by ring
set_option maxHeartbeats 1800000 in
theorem t4x {N : ℕ} {R C H beta Λ : ℝ} (hR : 0 < R)
    (X : atO (id : Qb ℝ (Fin N) → Qb ℝ (Fin N))
      (ball (0 : aW) R))
    (hX : Qk ℝ ∞ X.value (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (hXc : ContinuousOn X.value (closedBall (0 : aW) (R / 2)))
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hb : 0 < beta) (hΛ : 0 ≤ Λ)
    (aru : ∀ x ∈ closedBall (0 : aW) (R / 2),
      ∀ z ∈ closedBall (0 : aW) (R / 2),
      ‖X.value z - X.value x‖ ≤ H * dist z x ^ beta)
    (hzero : ∀ z ∈ closedBall (0 : aW) (R / 2), z 1 = 0 → X.value z = 0)
    (hgrowth : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1},
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤
        C * ∑ i : Fin 2, ‖fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2)
    (avF : ∀ x ∈ closedBall (0 : aW) (R / 4), ∀ r : ℝ, 0 < r → r ≤ R / 4 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ≤
        Λ * r ^ (2 * beta)) :
    Qk ℝ 1 X.value (closedBall (0 : aW) (R / 64) ∩ {z | 0 ≤ z 1}) := by
  classical
  let U := ball (0 : aW) (R / 4) ∩ {z | 0 < z 1}
  let K := closedBall (0 : aW) (R / 4) ∩ {z | 0 ≤ z 1}
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have hKU : K ⊆ ball (0 : aW) R := fun z hz =>
    closedBall_subset_ball (by linarith) hz.1
  have hK : Qi K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hUK : U ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have csC : K ⊆ closedBall (0 : aW) (R / 2) := fun z hz =>
    closedBall_subset_closedBall (by linarith) hz.1
  have eMo : U ⊆ ball (0 : aW) R ∩ {z | 0 < z 1} := fun z hz =>
    ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  let A := aLT.restrict_map X (hUK.trans hKU)
  have hD (i : Fin 2) : MemLp (A.derivative i) 2 (volume.restrict U) :=
    (X.a0B i K hK hKU).mono_measure (Measure.restrict_mono_set volume hUK)
  obtain ⟨Y, hYv, hYD, hYc, fJJ⟩ := oqo
    (show 0 < R / 4 by positivity) A X.value (ae_of_all _ fun _ => rfl)
    (X.bmw K hK hKU) (fun i => X.a0B i K hK hKU) hb hH
    (hXc.mono csC) (fun x hx z hz => aru x (csC hx) z (csC hz))
    (fun z hz he => hzero z (csC hz) he)
  let f := fun k z => (∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z
    (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) k
  obtain ⟨hf, hfg, hfeq⟩ := t4w hU A (hX.mono eMo) hD
    (fun z hz => hgrowth z (eMo hz))
  have hDI (i : Fin 2) : IntegrableOn (A.derivative i) U := by
    have : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hUK).trans_lt hK.measure_lt_top).ne
    exact (hD i).integrable (by norm_num)
  obtain ⟨hgI, hgeq⟩ := opS A.derivative Y hYD hDI f hf hfeq
  have hnorm (D : Fin 2 → Qb ℝ (Fin N)) :
      (∑ k : Fin N, ∑ i : Fin 2, D i k ^ 2) = ∑ i : Fin 2, ‖D i‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp only [EuclideanSpace.real_norm_sq_eq]
  have hgrowth' := opT A.derivative Y hYD f (fun k => by
    simpa only [hnorm, f, U, A, aLT.restrict_map] using hfg k)
  have fJK := k4Z hR X Y hYD avF
  have aao : 8 * (R / 32) = R / 4 := by ring
  let Z : atO
      (id : Qb ℝ (Fin N) → Qb ℝ (Fin N))
      (ball (0 : aW) (8 * (R / 32))) := {
    value := Y.value
    derivative := Y.derivative
    bmw := by simpa only [aao] using Y.bmw
    a0B := by simpa only [aao] using Y.a0B
    aUg := by simpa only [aao] using Y.aUg }
  have l7 : Qk ℝ 1 Y.value (ball (0 : aW) (R / 32)) := by
    apply opI 0 (show 0 < R / 32 by positivity) Z
      (f := fun k z => if 0 ≤ z 1 then f k z else -f k (akb z))
      (C := C) (H := 2 * H) (beta := beta) (Λ := 2 * Λ)
    · simpa only [Z, aao] using hYc.mono ball_subset_closedBall
    · simpa only [aao] using hgI
    · simpa only [Z, aao] using hgeq
    · exact hC
    · positivity
    · exact hb
    · positivity
    · simpa only [Z, aao, hnorm] using hgrowth'
    · simpa only [Z, aao] using
        (fun x hx z hz => fJJ x (ball_subset_closedBall hx) z (ball_subset_closedBall hz))
    · simpa only [Z, show 2 * (R / 32) = R / 16 by ring] using fJK
  apply l7.congr_mono
  · intro z hz
    exact (hYv z).trans (if_pos hz.2) |>.symm
  · intro z hz
    exact closedBall_subset_ball (by linarith) hz.1
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
local macro "P.m04.local_derivative_estimates_small" : term =>
  `(PoincareMT.kD.local_derivative_estimates_small
    (PoincareMT.kD.toCalculus $(Lean.mkIdent `P.m04)))
set_option autoImplicit false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
theorem yNK
    (P : b6R.{u})
    (S : aew.{u})
    {epsilon C kappa r0 mu : ℝ} {T0 : ℝ≥0∞}
    (H : bf6 S epsilon C kappa r0 mu)
    (hbound : bDu S)
    (bww : eWV S kappa r0)
    (hT0 : 0 < T0) :
    ∃ T : ℝ, 0 < T ∧ ENNReal.ofReal T < T0 ∧
      Nonempty (ab9 S (Ioc (-T) 0)) := by
  obtain ⟨d, _hdnonneg, akF, yNL⟩ := ENNReal.lt_iff_exists_real_btwn.mp hT0
  have hd : 0 < d := ENNReal.ofReal_pos.mp akF
  let T := min bww.ccl d / 2
  have hT : 0 < T := half_pos (lt_min bww.ccl_pos hd)
  have yNM : T < bww.ccl := by
    have hle := min_le_left bww.ccl d
    dsimp only [T]
    linarith [lt_min bww.ccl_pos hd]
  have hTd : T < d := by
    have hle := min_le_right bww.ccl d
    dsimp only [T]
    linarith [lt_min bww.ccl_pos hd]
  have b9P : ENNReal.ofReal T < T0 :=
    (ENNReal.ofReal_le_ofReal hTd.le).trans_lt yNL
  obtain ⟨rho, v, jD, hv, z9⟩ :=
    gLB P.m04 H hbound
  have aAA : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < ENNReal.ofReal T →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta →
        ∀ᶠ k : ℕ in atTop,
          Nonempty (aJN S k A t B eta) := by
    intro t _ht htT
    have mgb : t < bww.ccl :=
      ((ENNReal.ofReal_lt_ofReal_iff hT).mp htT).trans yNM
    have hI : Icc (-t) 0 ⊆ Icc (-bww.ccl) 0 :=
      Icc_subset_Icc (neg_le_neg mgb.le) le_rfl
    refine ⟨bww.apC, bww.mfe, ?_⟩
    intro A hA eta jh
    filter_upwards [bww.cylinders A hA eta jh] with k hk
    obtain ⟨E⟩ := hk
    exact ⟨{
      embedding := Cylinder.restrict E.embedding hI Subset.rfl
      aL2 := fun hs x hx => E.aL2 (hI hs) x hx
      apC := fun s hs x hx => E.apC s (hI hs) x hx
      bA1 := fun s hs x hx =>
        E.bA1 s (hI hs) x hx }⟩
  obtain ⟨G⟩ := iDf
    P.m04.local_derivative_estimates_small j0F.{0, 0}
    j0G.{0} j0H.{0, 0, 0, 0, 0}
    S (ENNReal.ofReal_pos.mpr hT) jD hv bww.bXL aAA z9
  exact ⟨T, hT, b9P, ⟨gLC hT ▸ G⟩⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe v u
namespace PoincareMT.a0P
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace bY.aMS bY.aTa
  oz.cbE oz.dDq
def eSn
    {M : Type u} [Qa M]
    [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    [Qd M] [Qh M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qq M]
    (K : oz 3 M) (epsilon C : ℝ) (p : M) : Prop :=
  ∃ delta : ℝ, 0 < delta ∧ delta < epsilon ∧
    ∃ A : nJ (K.flow.metric 0),
      A.epsilon = epsilon ∧ A.aan ≤ C ∧ p ∈ A.core ∧
      ∀ x : M, x ∉ A.core → ∃ N : amh K 0 delta, N.center = x
theorem eSn.of_ulift
    {M : Type u} [Qa M]
    [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    [Qd M] [Qh M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qq M]
    {K : oz 3 M} {epsilon C : ℝ} {p : M}
    (h : eSn (K.ulift : oz 3 (ULift.{v} M))
      epsilon C (ULift.up p)) : eSn K epsilon C p := by
  obtain ⟨delta, hd, hde, A, hA, hAC, hp, ach⟩ := h
  refine ⟨delta, hd, hde, K.flow.inZ 0 A, hA, hAC, hp, ?_⟩
  intro x hx
  obtain ⟨N, hN⟩ := ach (ULift.up x) hx
  exact ⟨K.inJ N, congrArg ULift.down hN⟩
theorem wgh
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ kappa : ℝ, 0 < kappa → ∀ C₀ : ℝ, 0 < C₀ →
        ∃ C : ℝ, 0 < C ∧
          ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
            ∀ S : ami kappa,
              (∀ k, aRm (S.term k).flow) →
              Tendsto (fun k => au4 ((S.term k).flow.flow.metric 0) univ)
                atTop atTop →
              (∀ k, ¬ ∃ N : amh (S.term k).flow 0 epsilon,
                N.center = (S.term k).base) →
              (∀ k, ¬ cbF (S.term k).flow epsilon C (S.term k).base) →
              ∃ G : aFe S,
                bdZ G ∧
                ¬ Qi (univ : Set G.limit.carrier.carrier) ∧
                aRm G.limit.flow ∧
                (¬ ∃ N : amh G.limit.flow 0 epsilon,
                  N.center = G.limit.base) ∧
                ¬ eSn G.limit.flow epsilon C₀ G.limit.base := by
  obtain ⟨l8, aIk, cQ, aeF⟩ :=
    aqw.we2 P
  refine ⟨l8, aIk, cQ, ?_⟩
  intro kappa aaS C₀ hC₀
  obtain ⟨C, hC, inC⟩ := aeF kappa aaS C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro epsilon _ hepsilon S hsource hdiam dDs cSu
  obtain ⟨L⟩ := P.cSn ⟨kappa, aaS, S⟩
  refine ⟨L.convergence, L.cmU,
    L.inD hdiam,
    L.cmU.eSk hsource, ?_, ?_⟩
  · rintro ⟨N, hcenter⟩
    have bSG : epsilon < 1 / 200 :=
      (hepsilon.trans cQ).trans_lt (by norm_num)
    obtain ⟨k, Nk, hbase, _, _⟩ :=
      (L.cmU.lEb
        N hcenter bSG).exists
    exact dDs (L.convergence.subsequence k) ⟨Nk, hbase⟩
  · rintro ⟨delta, _, hdelta, A, clY, cSv, hbase, ad6⟩
    obtain ⟨e, he, nT, hconv⟩ := L.cmU.dTg
    have inE : A.epsilon ≤ l8 := clY ▸ hepsilon
    obtain ⟨k, B, inF, hBC, _, lP, _, _, _, _, gC8⟩ :=
      (inC hconv (fun k t ht x hx => nT k t 0 x ht le_rfl hx)
        A inE cSv delta (clY ▸ hdelta)
        (fun x hx => ad6 x hx.2)).exists
    apply cSu (L.convergence.subsequence k)
    refine ⟨B, inF.trans clY, hBC.le, ?_, ?_⟩
    · rw [lP]
      exact ⟨L.convergence.limit.base, hbase, congrArg Prod.snd (he k).2⟩
    · intro x hx hxc
      exact clY ▸ gC8 x ⟨hx, hxc⟩
end PoincareMT.a0P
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
  awl.connectedSpace bY.aMS bY.aTa
  oz.cbE oz.dDq
theorem wf8
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∀ kappa : ℝ, 0 < kappa → ∀ C₀ : ℝ, 0 < C₀ →
          ∃ C : ℝ, 0 < C ∧
            ∀ S : ami kappa,
              (∀ k, aRm (S.term k).flow) →
              Tendsto (fun k => au4 ((S.term k).flow.flow.metric 0) univ)
                atTop atTop →
              (∀ k, ¬ ∃ N : amh (S.term k).flow 0 epsilon,
                N.center = (S.term k).base) →
              (∀ k, ¬ ∃ A : nJ ((S.term k).flow.flow.metric 0),
                A.epsilon = epsilon ∧ A.aan ≤ C ∧ (S.term k).base ∈ A.core) →
              ∃ G : aFe S,
                bdZ G ∧
                let L : oz 3 (ULift.{u} G.limit.carrier.carrier) :=
                  G.limit.flow.ulift
                ¬ IsCompact (univ : Set (ULift.{u} G.limit.carrier.carrier)) ∧
                aRm L ∧
                (¬ ∃ N : amh L 0 epsilon,
                  N.center = ULift.up G.limit.base) ∧
                (¬ ∃ A : nJ (L.flow.metric 0),
                  A.epsilon = epsilon ∧ A.aan ≤ C₀ ∧
                    ULift.up G.limit.base ∈ A.core) ∧
                ¬ Nonempty (bfV L) ∧
                ¬ Nonempty (bvY L) ∧
                ¬ Nonempty (ais L) := by
  obtain ⟨l8, aIk, cQ, abE⟩ :=
    wf9 P
  refine ⟨l8, aIk, cQ, ?_⟩
  intro epsilon hepsilon hε kappa aaS C₀ hC₀
  let B := max C₀ (bXt P epsilon)
  have hB : 0 < B := hC₀.trans_le (le_max_left _ _)
  obtain ⟨C, hC, abE⟩ := abE kappa aaS B hB
  refine ⟨C, hC, ?_⟩
  intro S hno hdiam ach hcap
  obtain ⟨G, T, amp, bLX, dDs, cSu⟩ :=
    abE epsilon hepsilon hε S hno hdiam ach hcap
  let L : oz 3 (ULift.{u} G.limit.carrier.carrier) := G.limit.flow.ulift
  have peU : aRm L :=
    G.limit.flow.lEf bLX
  have lFp : ¬ ∃ N : amh L 0 epsilon,
      N.center = ULift.up G.limit.base := by
    rintro ⟨N, hN⟩
    exact dDs ⟨G.limit.flow.inJ N, by simp [hN]⟩
  have peV : ¬ ∃ A : nJ (L.flow.metric 0),
      A.epsilon = epsilon ∧ A.aan ≤ B ∧ ULift.up G.limit.base ∈ A.core := by
    rintro ⟨A, hA, hAB, hx⟩
    exact cSu ⟨G.limit.flow.flow.inZ 0 A, hA, hAB, hx⟩
  refine ⟨G, T, ?_, peU, lFp, ?_, ?_,
    peU.imB, ?_⟩
  · intro hcompact
    apply amp
    simpa only [image_univ, EquivLike.range_eq_univ] using
      hcompact.image (Homeomorph.ulift : ULift.{u} G.limit.carrier.carrier ≃ₜ
        G.limit.carrier.carrier).continuous
  · rintro ⟨A, hA, hAC, hx⟩
    exact peV ⟨A, hA, hAC.trans (le_max_left _ _), hx⟩
  · rintro ⟨model⟩
    exact lFp (model.gCD le_rfl hepsilon
      ((hε.trans cQ).trans_lt (by norm_num)) (ULift.up G.limit.base))
  · rintro ⟨model⟩
    obtain ⟨A, hA, hAC, _, hcover⟩ := model.wga P
      le_rfl hepsilon ((hε.trans cQ).trans (by norm_num))
    rcases hcover (ULift.up G.limit.base) with hx | hN
    · exact peV ⟨A, hA, hAC ▸ le_max_right _ _, hx⟩
    · exact lFp hN
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem whz :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 10000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon = N.epsilon →
        ∀ x : M, x ∈ frontier N.carrier →
        x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) →
        x ∈ P.lK →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          {y : M | y ∈ P.carrier ∧ -N.epsilon⁻¹ < σ * (P.dD y).2 ∧
            σ * (P.dD y).2 < -N.epsilon⁻¹ / 2} ⊆
              N.region (-(0.2 : ℝ) * N.epsilon⁻¹) ((0.6 : ℝ) * N.epsilon⁻¹) := by
  obtain ⟨ε₁, hε₁, cQ, aqD⟩ := wht.{u}
  obtain ⟨ε₂, hε₂, _, hprefix⟩ := whv.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hε heq x ag8 hx hxP
  obtain ⟨σ, hσ, sW, horder⟩ := aqD N P (hε.trans (min_le_left _ _)) heq x ag8 hx hxP
  refine ⟨σ, hσ, ?_⟩
  rintro y ⟨hyP, cN2, cN3⟩
  let R := N.epsilon⁻¹
  let q := (P.dD y).1
  let u := σ * (P.dD y).2
  let t₀ := σ * (-(0.03 : ℝ) * R)
  let v := -σ
  let δ := (0.04 : ℝ) * R
  let L := -u - (0.03 : ℝ) * R
  let s₀ := (N.dD (P.cO (q, t₀))).2
  have hR : 0 < R := inv_pos.mpr N.epsilon_pos
  have hu : -R < u ∧ u < -R / 2 := ⟨cN2, cN3⟩
  have hL : (0.47 : ℝ) * R < L ∧ L < (0.97 : ℝ) * R := by
    dsimp only [L]
    constructor <;> linarith [hu.1, hu.2]
  have alq : 0 < L := (mul_pos (by norm_num) hR).trans hL.1
  have hδ : 0 < δ := mul_pos (by norm_num) hR
  have hδL : δ ≤ L := by dsimp only [δ]; linarith [hL.1]
  have hv : v = 1 ∨ v = -1 := by
    dsimp only [v]
    rcases hσ with rfl | rfl <;> norm_num
  have jU (s : ℝ) : t₀ + v * s = σ * (-(0.03 : ℝ) * R - s) := by
    dsimp only [t₀, v]
    ring
  have hdom (s : ℝ) (hs : s ∈ Icc 0 L) :
      t₀ + v * s ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹ := by
    rw [jU, heq]
    change -R < σ * (-(0.03 : ℝ) * R - s) ∧
      σ * (-(0.03 : ℝ) * R - s) < R
    rcases hσ with rfl | rfl <;> constructor <;> nlinarith [hs.1, hs.2, hL.2]
  have fPg : MapsTo (fun s => P.cO (q, t₀ + v * s))
      (Icc 0 δ) N.carrier := by
    intro s hs
    change P.cO (q, t₀ + v * s) ∈ N.carrier
    rw [jU]
    apply (sW q (-(0.03 : ℝ) * R - s) ?_).1
    change -(0.08 : ℝ) * R < -(0.03 : ℝ) * R - s ∧
      -(0.03 : ℝ) * R - s < -(0.02 : ℝ) * R
    dsimp only [δ] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hstart := sW q (-(0.03 : ℝ) * R) (by
    change -(0.08 : ℝ) * R < -(0.03 : ℝ) * R ∧
      -(0.03 : ℝ) * R < -(0.02 : ℝ) * R
    constructor <;> linarith)
  have hs₀ : (0.9 : ℝ) * R < s₀ ∧ s₀ < (0.99 : ℝ) * R := hstart.2
  have bqZ : (N.dD (P.cO (q, t₀ + v * δ))).2 < s₀ := by
    have he : t₀ + v * δ = σ * (-(0.07 : ℝ) * R) := by
      dsimp only [t₀, v, δ]
      ring
    rw [he]
    exact horder q
  have hderiv (s : ℝ) (hs : s ∈ Icc 0 L)
      (aRG : MapsTo (fun r => P.cO (q, t₀ + v * r)) (Icc 0 s) N.carrier) :
      (-1.1 : ℝ) ≤ v * deriv (fun t => (N.dD (P.cO (q, t))).2)
        (t₀ + v * s) ∧
      v * deriv (fun t => (N.dD (P.cO (q, t))).2)
        (t₀ + v * s) ≤ (-0.9 : ℝ) := by
    apply hprefix N P (hε.trans (min_le_right _ _))
      (heq.trans_le (hε.trans (min_le_right _ _))) q hv hδ fPg bqZ hs.1
      (fun r hr => hdom r ⟨hr.1, hr.2.trans (max_le hδL hs.2)⟩) aRG s
    exact ⟨hs.1, le_rfl⟩
  obtain ⟨aRG, ju⟩ := N.whq P q
    hdom hstart.1 (rfl : (N.dD (P.cO (q, t₀))).2 = s₀)
    hderiv (by
      apply lt_min <;> change -R < _ <;> linarith [hs₀.1, hL.2]) (by
      apply max_lt <;> change _ < R <;> linarith [hs₀.2])
  have htarget : t₀ + v * L = (P.dD y).2 := by
    calc
      _ = σ * u := by dsimp only [t₀, v, L]; ring
      _ = _ := by dsimp only [u]; rcases hσ with rfl | rfl <;> ring
  have dAt : P.cO (q, t₀ + v * L) = y := by
    rw [htarget]
    exact P.aif hyP
  have hbounds := ju L ⟨alq.le, le_rfl⟩
  rw [dAt] at hbounds
  refine ⟨dAt ▸ aRG ⟨alq.le, le_rfl⟩, ?_, ?_⟩
  · change -(0.2 : ℝ) * R < _
    linarith [hbounds.1, hs₀.1, hL.2]
  · change _ < (0.6 : ℝ) * R
    linarith [hbounds.2, hs₀.2, hL.1]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.aaz
theorem vbp :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a b : ℤ},
      C.shape = ae6.finite a b →
      epsilon ≤ oB →
      (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
        closure ((C.b9 i).region (epsilon⁻¹ / 2) epsilon⁻¹) ⊆
            (C.b9 (i + 1)).carrier ∧
          closure ((C.b9 (i + 1)).region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) ⊆
            (C.b9 i).carrier) →
      ∀ (N' : d9 g),
      N' ∈ C.axq →
      N'.epsilon = epsilon →
      N'.center ∈ closure ((C.b9 a).region (-epsilon⁻¹) 0) →
      N'.center ∉ (⋃ i ∈ C.shape.active, (C.b9 i).carrier) →
      ∃ (R : d9 g) (D : aaz g epsilon),
        (R = N' ∨ R = N'.reverse) ∧
        R.btt N' ∧
        D.shape = ae6.finite (a - 1) b ∧
        D.axq = C.axq ∧
        D.b9 = Function.update C.b9 (a - 1) R ∧
        (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
          closure ((D.b9 i).region (epsilon⁻¹ / 2) epsilon⁻¹) ⊆
              (D.b9 (i + 1)).carrier ∧
            closure ((D.b9 (i + 1)).region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) ⊆
              (D.b9 i).carrier) := by
  classical
  obtain ⟨bSK, hP, jBU, hpair⟩ := d9.oQE.{u}
  obtain ⟨bg9, hC, _, lnm⟩ :=
    d9.lnl.{u}
  obtain ⟨c9i, hD, _, lnn⟩ :=
    d9.oQ4.{u}
  obtain ⟨avU, hS, _, jg⟩ :=
    d9.b1i.{u} (α := 1 / 1000) (by norm_num)
  let B := Real.sqrt 2 * (Real.pi + 1)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hden : 0 < 1000 * (B + 1) := by positivity
  refine ⟨min bSK (min bg9 (min c9i (min avU (1 / (1000 * (B + 1)))))),
    lt_min hP (lt_min hC (lt_min hD (lt_min hS (div_pos zero_lt_one hden)))),
    (min_le_left _ _).trans jBU, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a b hshape he hsep aG2
    N' hsource hepsilon hy aoF
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Bundle.RiemannianBundle (Qj (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcomm (x y : M) : g.edist x y = g.edist y x :=
    Manifold.riemannianEDist_comm
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  obtain ⟨i0, hi0⟩ := C.aBj
  have hab : a ≤ b := ((aaD i0).mp hi0).1.trans ((aaD i0).mp hi0).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  let N := C.b9 a
  have hNe : N.epsilon = epsilon := C.aaX a ha
  have ePw : N.IsSeparating := hsep a ha
  have aqp : 0 < epsilon := hNe ▸ N.epsilon_pos
  let L := epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr aqp
  have hr : 0 < N.scale := N.iO
  have heP : epsilon ≤ bSK := he.trans (min_le_left _ _)
  have heC : epsilon ≤ bg9 :=
    he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heD : epsilon ≤ c9i :=
    he.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heS : epsilon ≤ avU := he.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have cQ : epsilon ≤ 1 / (1000 * (B + 1)) := he.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have aed := (le_div_iff₀ hden).mp cQ
  have ae2m : epsilon ≤ 1 / 1000 := by nlinarith [mul_pos aqp hB]
  have hBL : B ≤ L / 1000 := by
    have hBe : B * epsilon ≤ 1 / 1000 := by nlinarith [aqp]
    calc
      B ≤ (1 / 1000) / epsilon := (le_div_iff₀ aqp).mpr hBe
      _ = L / 1000 := by dsimp only [L]; ring
  have fg0 : (999 : ℝ) / 1000 ≤ Real.sqrt (1 - epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have gx4 : Real.sqrt (1 + epsilon) ≤ (1001 : ℝ) / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have fOk : N'.center ∉ N.carrier := by
    intro hx
    exact aoF (mem_iUnion₂.mpr ⟨a, ha, hx⟩)
  have jCa : N'.center ∈ closure (N.reverse.region 0 N.reverse.epsilon⁻¹) := by
    change N'.center ∈ closure (N.reverse.region 0 N.epsilon⁻¹)
    simpa only [d9.bFP, neg_zero, hNe] using hy
  obtain ⟨T, lno, ie0, _, es9, lnp, ie1, _, _⟩ :=
    hpair N.reverse N' (by change N.epsilon ≤ bSK; rw [hNe]; exact heP)
      (hepsilon.trans hNe.symm) ePw jCa fOk
  obtain ⟨R, atG, fg1⟩ : ∃ R : d9 g,
      (R = N' ∨ R = N'.reverse) ∧
        ∀ p q : ℝ, T.region p q = R.region (-q) (-p) := by
    rcases lno with h | h
    · refine ⟨N'.reverse, Or.inr rfl, ?_⟩
      intro p q
      rw [h, d9.bFP]
      simp only [neg_neg]
    · refine ⟨N', Or.inl rfl, ?_⟩
      intro p q
      rw [h]
      exact N'.bFP p q
  have hRc : R.center = N'.center := by rcases atG with rfl | rfl <;> rfl
  have hRr : R.scale = N'.scale := by rcases atG with rfl | rfl <;> rfl
  have hRu : R.carrier = N'.carrier := by rcases atG with rfl | rfl <;> rfl
  have hRe : R.epsilon = epsilon := by rcases atG with rfl | rfl <;> exact hepsilon
  have fg2 : T.carrier = R.carrier := ie0.2.2.2.1.trans hRu.symm
  have hTc : T.center = N'.center := ie0.2.2.1
  have hTe : T.epsilon = N.reverse.epsilon :=
    ie0.1.trans (hepsilon.trans hNe.symm)
  have aeG : R.btt N' := by
    rcases atG with rfl | rfl
    · refine ⟨rfl, rfl, rfl, rfl, rfl, 1, Or.inl rfl, ?_⟩
      intro z _
      simp only [one_mul]
    · refine ⟨rfl, rfl, rfl, rfl, rfl, -1, Or.inr rfl, ?_⟩
      intro z _
      change N'.cO (z.1, -z.2) = N'.cO (z.1, -1 * z.2)
      simp
  have aiw : R.region (epsilon⁻¹ / 2) epsilon⁻¹ ⊆ N.carrier ∧
      N.region (-epsilon⁻¹) (-epsilon⁻¹ / 2) ⊆ R.carrier := by
    constructor
    · have h := lnp.2
      change T.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆ N.carrier at h
      rw [fg1] at h
      simpa only [hNe, neg_div, neg_neg] using h
    · have h := lnp.1
      change N.reverse.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ T.carrier at h
      simpa only [d9.bFP, hNe, fg2, neg_div] using h
  have adq : R.carrier ∩ N.carrier ⊆
      R.region (-epsilon⁻¹ / 2) epsilon⁻¹ ∩
        N.region (-epsilon⁻¹) (epsilon⁻¹ / 2) := by
    intro x hx
    have h := ie1 ⟨hx.2, fg2.symm ▸ hx.1⟩
    constructor
    · have hh := h.2
      change x ∈ T.region (-N.epsilon⁻¹) (N.epsilon⁻¹ / 2) at hh
      rw [fg1] at hh
      simpa only [hNe, neg_div, neg_neg] using hh
    · have hh := h.1
      change x ∈ N.reverse.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹ at hh
      simpa only [d9.bFP, hNe, neg_div, neg_neg] using hh
  have hinter : (R.carrier ∩ N.carrier).Nonempty := by
    obtain ⟨x, hxN, hxT⟩ := es9
    exact ⟨x, fg2 ▸ hxT, hxN⟩
  have hyT : T.center ∈ closure (N.reverse.region 0 N.reverse.epsilon⁻¹) := by
    rw [hTc]
    exact jCa
  have oRa : T.center ∉ N.reverse.carrier := by rw [hTc]; exact fOk
  have oRb := lnm N.reverse T
    (by change N.epsilon ≤ bg9; rw [hNe]; exact heC) hTe hyT oRa
  have lnq := lnn N.reverse T
    (by change N.epsilon ≤ c9i; rw [hNe]; exact heD) hTe ePw hyT oRa
    lnp.2
  have hclosed : closure (R.region (epsilon⁻¹ / 2) epsilon⁻¹) ⊆ N.carrier ∧
      closure (N.region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) ⊆ R.carrier := by
    constructor
    · change closure (T.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2)) ⊆ N.carrier
        at lnq
      rw [fg1] at lnq
      simpa only [hNe, neg_div, neg_neg] using lnq
    · change closure (N.reverse.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ⊆ T.carrier
        at oRb
      simpa only [d9.bFP, hNe, fg2, neg_div] using oRb
  have vcn : (N.carrier ∩ R.carrier).Nonempty := by
    obtain ⟨x, hxR, hxN⟩ := hinter
    exact ⟨x, hxN, hxR⟩
  have hratio := (jg N R (by rw [hNe]; exact heS)
    (by rw [hRe]; exact heS) vcn).2
  have oRc := (jg R N (by rw [hRe]; exact heS)
    (by rw [hNe]; exact heS) hinter).2
  have etb : R.scale ≤ (1001 : ℝ) / 1000 * N.scale :=
    ((div_lt_iff₀ N.iO).mp
      (show R.scale / N.scale < (1001 : ℝ) / 1000 by
        linarith [(abs_lt.mp hratio).2])).le
  have epY : (999 : ℝ) / 1000 * R.scale ≤ N.scale :=
    ((lt_div_iff₀ R.iO).mp
      (show (999 : ℝ) / 1000 < N.scale / R.scale by
        linarith [(abs_lt.mp oRc).1])).le
  have gx5 : N.scale ≤ (1001 : ℝ) / 1000 * R.scale :=
    ((div_lt_iff₀ R.iO).mp
      (show N.scale / R.scale < (1001 : ℝ) / 1000 by
        linarith [(abs_lt.mp oRc).2])).le
  have dBO : 0 < R.scale := R.iO
  have bqz :
      ENNReal.ofReal ((0.99 : ℝ) * R.scale * epsilon⁻¹) ≤ g.edist R.center N.center ∧
        g.edist R.center N.center ≤ ENNReal.ofReal ((1.01 : ℝ) * R.scale * epsilon⁻¹) := by
    rw [hcomm R.center N.center, hRc]
    have hc := N.jBW
      (closure_mono (fun _ hx => hx.1) hy) fOk
    rw [hNe] at hc
    constructor
    · apply (ENNReal.ofReal_le_ofReal ?_).trans hc.1
      change (0.99 : ℝ) * R.scale * L ≤ N.scale * Real.sqrt (1 - epsilon) * L
      calc
        _ ≤ ((999 / 1000) * R.scale) * (999 / 1000) * L := by
          nlinarith [mul_pos R.iO hL]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul epY fg0 (by norm_num) N.iO.le) hL.le
    · apply hc.2.trans (ENNReal.ofReal_le_ofReal ?_)
      change N.scale * Real.sqrt (1 + epsilon) * (L + B) ≤ (1.01 : ℝ) * R.scale * L
      calc
        _ ≤ ((1001 / 1000) * R.scale) * (1001 / 1000) * (L + B) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul gx5 gx4 (Real.sqrt_nonneg _) (by positivity))
            (by positivity)
        _ ≤ ((1001 / 1000) * R.scale) * (1001 / 1000) * (L + L / 1000) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hBL) (by positivity)
        _ ≤ _ := by nlinarith [mul_pos R.iO hL]
  obtain ⟨a0, b0, ha0, hb0, _, _, _, _, _, hcover⟩ :=
    N.es2 ePw
  obtain ⟨H, hH, lU, aec, aeB, _, hdist⟩ :=
    N.ePm ePw a0 b0 ha0 hb0
  have hout {x : M} (hxK : x ∈ connectedComponent N.center) (hx : x ∉ N.carrier) :
      H x = -L ∨ H x = L := by
    rw [← hcover] at hxK
    rcases hxK with (hxA | hxS) | hxB
    · exact Or.inl (by simpa only [hNe] using aec x ⟨hxA, hx⟩)
    · exact False.elim (hx (N.abQ hxS))
    · exact Or.inr (by simpa only [hNe] using aeB x ⟨hxB, hx⟩)
  have hyK : N'.center ∈ connectedComponent N.center :=
    closure_minimal (fun _ hx => N.a86 hx.1)
      isClosed_connectedComponent hy
  have hyH : H N'.center = -L := by
    have cRB : N.region (-epsilon⁻¹) 0 ⊆ {x | H x ≤ 0} := by
      intro x hx
      change H x ≤ 0
      rw [lU x hx.1]
      exact hx.2.2.le
    have bTc : H N'.center ≤ 0 :=
      closure_minimal cRB (isClosed_le hH continuous_const) hy
    rcases hout hyK fOk with h | h
    · exact h
    · linarith
  have jBV : H R.center = -L := by rw [hRc]; exact hyH
  have hRK : R.carrier ⊆ connectedComponent N.center := by
    intro x hx
    have hm := R.a86 hx
    rw [hRc, ← connectedComponent_eq hyK] at hm
    exact hm
  have j4 {x : M} (hx : x ∈ R.carrier) :
      g.edist x R.center ≤
        ENNReal.ofReal ((1003003001 : ℝ) / 1000000000 * N.scale * L) := by
    have hc := (R.aDr R.center).mp R.aay
    have hu := R.dnD hx hc.1
    rw [hc.2, zero_sub, abs_neg, hRe] at hu
    have ju : |(R.dD x).2| ≤ L := by
      simpa only [hRe] using (abs_lt.mpr (R.aa3 x hx).2).le
    apply hu.trans (ENNReal.ofReal_le_ofReal ?_)
    change R.scale * Real.sqrt (1 + epsilon) * (|(R.dD x).2| + B) ≤ _
    calc
      _ ≤ ((1001 / 1000) * N.scale) * (1001 / 1000) *
          (|(R.dD x).2| + B) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul etb gx4 (Real.sqrt_nonneg _) (by positivity))
          (by positivity)
      _ ≤ ((1001 / 1000) * N.scale) * (1001 / 1000) * (L + L / 1000) :=
        mul_le_mul_of_nonneg_left (add_le_add ju hBL) (by positivity)
      _ = _ := by ring
  have a4m {x : M} (hx : x ∈ R.region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) :
      H x = -L := by
    have atQ : x ∉ N.carrier := by
      intro hxN
      have hh := (adq ⟨hx.1, hxN⟩).1.2.1
      exact (not_lt_of_ge hh.le) hx.2.2
    rcases hout (hRK hx.1) atQ with h | h
    · exact h
    · have hd := hdist x R.center
      rw [h, jBV, hNe] at hd
      have nW : ENNReal.ofReal ((1998 : ℝ) / 1000 * N.scale * L) ≤
          g.edist x R.center := by
        apply (ENNReal.ofReal_le_ofReal ?_).trans hd
        rw [show L - -L = 2 * L by ring, abs_of_pos (by positivity : 0 < 2 * L)]
        calc
          _ = N.scale * (999 / 1000) * (2 * L) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left fg0 N.iO.le) (by positivity)
      have hstrict : ENNReal.ofReal ((1003003001 : ℝ) / 1000000000 * N.scale * L) <
          ENNReal.ofReal ((1998 : ℝ) / 1000 * N.scale * L) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        nlinarith [mul_pos N.iO hL]
      exact False.elim ((not_le_of_gt hstrict) (nW.trans (j4 hx.1)))
  have lnr : ∀ x ∈ (⋃ i ∈ C.shape.active, (C.b9 i).carrier), -L < H x := by
    have ie2 {x : M} (hx : x ∈ N.carrier) : -L < H x := by
      rw [lU x hx]
      simpa only [hNe] using (N.aa3 x hx).2.1
    by_cases jCb : a < b
    · have ePx {j : ℤ} (hj : j ∈ Ioc a b) : j ∈ C.shape.active :=
        (aaD j).mpr ⟨hj.1.le, hj.2⟩
      have ahw : ∀ j : ℤ, ∃ s : ℝ, j ∈ Ioc a b →
          s ∈ Ioo (-L) 0 ∧ Disjoint (C.b9 j).carrier (N.region (-L) s) := by
        intro j
        by_cases hj : j ∈ Ioc a b
        · obtain ⟨s, hs, hd⟩ := C.bcp a ha j (ePx hj) hj.1
          exact ⟨s, fun _ => ⟨hs, hd⟩⟩
        · exact ⟨0, fun hj' => False.elim (hj hj')⟩
      choose s hs using ahw
      let J := Finset.Ioc a b
      have hbJ : b ∈ J := Finset.mem_Ioc.mpr ⟨jCb, le_rfl⟩
      let Q := J.image s
      have hQ : Q.Nonempty := ⟨s b, Finset.mem_image.mpr ⟨b, hbJ, rfl⟩⟩
      let m := Q.min' hQ
      have hm : m ∈ Ioo (-L) 0 := by
        obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp (Q.min'_mem hQ)
        dsimp only [m]
        rw [← hjm]
        exact (hs j (Finset.mem_Ioc.mp hj)).1
      have hmin {j : ℤ} (hj : j ∈ Ioc a b) : m ≤ s j :=
        Q.min'_le (s j) (Finset.mem_image.mpr ⟨j, Finset.mem_Ioc.mpr hj, rfl⟩)
      let t := (-L + m) / 2
      have bya : -L < t := by dsimp only [t]; linarith [hm.1]
      have htm : t < m := by dsimp only [t]; linarith [hm.1]
      have aOw : t < 0 := htm.trans hm.2
      have ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
        rw [hNe]
        exact ⟨bya, aOw.trans hL⟩
      let U := ⋃ j ∈ Ioc a b, (C.b9 j).carrier
      have hU : IsConnected U := by
        apply IsConnected.biUnion_of_chain (t := Ioc a b)
          ⟨b, jCb, le_rfl⟩ ordConnected_Ioc
        · intro j _
          exact (C.b9 j).aNT
        · intro j hj b53
          have hj1 : j + 1 ∈ Ioc a b := by
            simpa only [Order.succ_eq_add_one] using b53
          simpa only [Order.succ_eq_add_one] using
            C.aX5 j (ePx hj) (ePx hj1)
      have kO {x : M} (hx : x ∈ U) :
          x ∉ range (fun q : aZ => N.cO (q, t)) := by
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        rintro ⟨q, hq⟩
        have bpT : x ∈ N.region (-L) (s j) := by
          rw [← hq]
          refine ⟨N.acj ⟨mem_univ _, ht⟩, ?_⟩
          rw [N.aon (q, t) ht]
          exact ⟨bya, htm.trans_le (hmin hj)⟩
        exact Set.disjoint_left.mp (hs j hj).2 hxj bpT
      let q0 := (N.dD N.center).1
      let w := N.cO (q0, 3 * L / 4)
      have aGy : 3 * L / 4 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
        rw [hNe]
        change -L < 3 * L / 4 ∧ 3 * L / 4 < L
        constructor <;> linarith
      have hwN : w ∈ N.carrier := N.acj ⟨mem_univ _, aGy⟩
      have dRs : H w = 3 * L / 4 := by
        rw [lU w hwN, N.aon (q0, 3 * L / 4) aGy]
      have ha1 : a + 1 ∈ Ioc a b := ⟨by omega, by omega⟩
      have hwU : w ∈ U := by
        apply mem_iUnion₂.mpr
        refine ⟨a + 1, ha1, (C.aBY a ha (ePx ha1)).1 ?_⟩
        refine ⟨hwN, ?_⟩
        rw [N.aon (q0, 3 * L / 4) aGy]
        change L / 2 < 3 * L / 4 ∧ 3 * L / 4 < L
        constructor <;> linarith
      have hUK : U ⊆ connectedComponent N.center := by
        have hwK := N.a86 hwN
        have hsub := hU.subset_connectedComponent hwU
        rw [← connectedComponent_eq hwK] at hsub
        exact hsub
      have lns : ∀ x ∈ U, H x ≠ t := by
        intro x hx hxt
        by_cases hxN : x ∈ N.carrier
        · apply kO hx
          refine ⟨(N.dD x).1, ?_⟩
          rw [lU x hxN] at hxt
          rw [← hxt]
          exact N.an7 hxN
        · rcases hout (hUK hx) hxN with h | h <;> linarith
      have mo : ∀ x ∈ U, t < H x := fun x hx =>
        hU.isPreconnected.lt_of_ne hH.continuousOn lns
          ⟨w, hwU, by rw [dRs]; linarith⟩ hx
      intro x hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      by_cases hja : j = a
      · subst j
        exact ie2 hxj
      · obtain ⟨vco, hjb⟩ := (aaD j).mp hj
        have hjU : j ∈ Ioc a b := ⟨by omega, hjb⟩
        exact bya.trans (mo x (mem_iUnion₂.mpr ⟨j, hjU, hxj⟩))
    · intro x hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      obtain ⟨vco, hjb⟩ := (aaD j).mp hj
      have hja : j = a := by omega
      subst j
      exact ie2 hxj
  have fOl {j : ℤ} (hj : j ∈ C.shape.active) :
      Disjoint (C.b9 j).carrier (R.region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) := by
    apply Set.disjoint_left.mpr
    intro x hxj hxR
    have hh := lnr x (mem_iUnion₂.mpr ⟨j, hj, hxj⟩)
    rw [a4m hxR] at hh
    exact (lt_irrefl _) hh
  have akf {j : ℤ} (hj : j ∈ C.shape.active) : (C.b9 j).center ≠ R.center := by
    intro h
    apply aoF
    apply mem_iUnion₂.mpr
    refine ⟨j, hj, ?_⟩
    rw [← hRc, ← h]
    exact (C.b9 j).abQ (C.b9 j).aay
  let V := Function.update C.b9 (a - 1) R
  have bhp : V (a - 1) = R := Function.update_self _ _ _
  have aC6 {i : ℤ} (hi : i ∈ C.shape.active) : V i = C.b9 i := by
    have gx6 : a ≤ i := ((aaD i).mp hi).1
    have hine : i ≠ a - 1 := by omega
    exact Function.update_of_ne hine R C.b9
  have hold {i : ℤ} (hi : i ∈ Icc (a - 1) b) (hne : i ≠ a - 1) :
      i ∈ C.shape.active := by
    apply (aaD i).mpr
    rcases hi with ⟨hia, hib⟩
    exact ⟨by omega, hib⟩
  have ctN {i : ℤ} (hi : i ∈ Icc (a - 1) b) (hi1 : i + 1 ∈ Icc (a - 1) b)
      (hne : i ≠ a - 1) : i ∈ C.shape.active ∧ i + 1 ∈ C.shape.active := by
    rcases hi with ⟨hia, hib⟩
    rcases hi1 with ⟨gx7, jCc⟩
    exact ⟨(aaD i).mpr ⟨by omega, hib⟩,
      (aaD (i + 1)).mpr ⟨by omega, jCc⟩⟩
  have etd : a - 1 + 1 = a := by omega
  let D : aaz g epsilon := {
    shape := .finite (a - 1) b
    b9 := V
    axq := C.axq
    selected := by
      intro i hi
      change i ∈ Icc (a - 1) b at hi
      by_cases hin : i = a - 1
      · subst i
        exact ⟨N', hsource, bhp ▸ aeG⟩
      · have hio := hold hi hin
        simpa only [aC6 hio] using C.selected i hio
    aBj := ⟨a, by omega, hab⟩
    aaX := by
      intro i hi
      change i ∈ Icc (a - 1) b at hi
      by_cases hin : i = a - 1
      · subst i
        rw [bhp]
        exact hRe
      · rw [aC6 (hold hi hin)]
        exact C.aaX i (hold hi hin)
    boJ := by
      intro i hi j hj hij
      change i ∈ Icc (a - 1) b at hi
      change j ∈ Icc (a - 1) b at hj
      by_cases hin : i = a - 1
      · subst i
        have hjo := hold hj (Ne.symm hij)
        rw [bhp, aC6 hjo]
        exact (akf hjo).symm
      · have hio := hold hi hin
        by_cases hjn : j = a - 1
        · subst j
          rw [aC6 hio, bhp]
          exact akf hio
        · have hjo := hold hj hjn
          rw [aC6 hio, aC6 hjo]
          exact C.boJ hio hjo hij
    aX5 := by
      intro i hi hi1
      change i ∈ Icc (a - 1) b at hi
      change i + 1 ∈ Icc (a - 1) b at hi1
      by_cases hin : i = a - 1
      · subst i
        rw [etd, bhp, aC6 ha]
        exact hinter
      · obtain ⟨hio, aOy⟩ := ctN hi hi1 hin
        rw [aC6 hio, aC6 aOy]
        exact C.aX5 i hio aOy
    aBY := by
      intro i hi hi1
      change i ∈ Icc (a - 1) b at hi
      change i + 1 ∈ Icc (a - 1) b at hi1
      by_cases hin : i = a - 1
      · subst i
        rw [etd, bhp, aC6 ha]
        exact aiw
      · obtain ⟨hio, aOy⟩ := ctN hi hi1 hin
        rw [aC6 hio, aC6 aOy]
        exact C.aBY i hio aOy
    aGi := by
      intro i hi hi1
      change i ∈ Icc (a - 1) b at hi
      change i + 1 ∈ Icc (a - 1) b at hi1
      by_cases hin : i = a - 1
      · subst i
        rw [etd, bhp, aC6 ha]
        exact adq
      · obtain ⟨hio, aOy⟩ := ctN hi hi1 hin
        rw [aC6 hio, aC6 aOy]
        exact C.aGi i hio aOy
    bcp := by
      intro i hi j hj hij
      change i ∈ Icc (a - 1) b at hi
      change j ∈ Icc (a - 1) b at hj
      have hjo : j ∈ C.shape.active := by
        apply (aaD j).mpr
        rcases hi with ⟨hia, hib⟩
        rcases hj with ⟨hja, hjb⟩
        exact ⟨by omega, hjb⟩
      by_cases hin : i = a - 1
      · subst i
        refine ⟨-epsilon⁻¹ / 2, ⟨by change -L < -L / 2; linarith,
          by change -L / 2 < 0; linarith⟩, ?_⟩
        rw [aC6 hjo, bhp]
        exact fOl hjo
      · have hio := hold hi hin
        simpa only [aC6 hio, aC6 hjo] using
          C.bcp i hio j hjo hij
    bkI := by
      intro i hi hi1
      change i ∈ Icc (a - 1) b at hi
      change i + 1 ∈ Icc (a - 1) b at hi1
      by_cases hin : i = a - 1
      · subst i
        rw [etd, bhp, aC6 ha]
        exact bqz
      · obtain ⟨hio, aOy⟩ := ctN hi hi1 hin
        rw [aC6 hio, aC6 aOy]
        exact C.bkI i hio aOy }
  refine ⟨R, D, atG, aeG, rfl, rfl, rfl, ?_⟩
  intro i hi hi1
  change i ∈ Icc (a - 1) b at hi
  change i + 1 ∈ Icc (a - 1) b at hi1
  change closure ((V i).region (epsilon⁻¹ / 2) epsilon⁻¹) ⊆ (V (i + 1)).carrier ∧
    closure ((V (i + 1)).region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) ⊆ (V i).carrier
  by_cases hin : i = a - 1
  · subst i
    rw [etd, bhp, aC6 ha]
    exact hclosed
  · obtain ⟨hio, aOy⟩ := ctN hi hi1 hin
    rw [aC6 hio, aC6 aOy]
    exact aG2 i hio aOy
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem oQ3 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) (X : Set M),
      epsilon ≤ oB →
      (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
      X ⊆ (⋃ i ∈ C.shape.active, (C.b9 i).carrier) →
      ∃ T : auu g X,
        T.epsilon = epsilon ∧ HEq T.chain C ∧
        T.carrier = (⋃ i ∈ C.shape.active, (C.b9 i).carrier) := by
  classical
  obtain ⟨oB, he0, fOh, lC⟩ := oQD.{u}
  refine ⟨oB, he0, fOh, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C X hepsilon hsep an4
  obtain ⟨k, hk⟩ := C.aBj
  have aqp : 0 < epsilon := by
    rw [← C.aaX k hk]
    exact (C.b9 k).epsilon_pos
  let L : ℝ := epsilon⁻¹
  let a : ℝ := 23 * L / 32
  let b : ℝ := 25 * L / 32
  let d : ℝ := 3 * L / 4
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
  have alq : 0 < L := inv_pos.mpr aqp
  have akF : 0 < d := by dsimp [d]; positivity
  have hdmem : d ∈ Ioo (-L) L := by
    dsimp [d]
    constructor <;> linarith
  have daB (i : ℤ) (hi : i ∈ C.shape.active) {x : M}
      (hx : x ∈ (C.b9 i).carrier) : x ∈ U :=
    mem_iUnion₂.mpr ⟨i, hi, hx⟩
  have hWsub (i : ℤ) (hi : i ∈ C.shape.active) : W i ⊆ U := by
    intro x hx
    dsimp only [W] at hx
    rw [if_pos hi] at hx
    exact daB i hi hx.1.1
  obtain ⟨e, F, B, P, _, _, he, fO, _, hell, j4, hbounds,
    bam, bFN, hPs, hPi, oA⟩ := lC C hepsilon hsep k hk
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
  let V : Set e8 := match C.shape with
    | .finite _ _ => {z | ell z.1 < z.2 ∧ z.2 < upper z.1}
    | .forward _ => {z | ell z.1 < z.2}
    | .backward _ => {z | z.2 < upper z.1}
    | .aD7 => univ
  change ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ell at hell
  change ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ upper at j4
  change ∀ r : aZ, ell r ≤ -L ∧ L ≤ upper r at hbounds
  change P.source = U at bam
  change P.target = V at bFN
  have oT (r : aZ) : ell r < upper r := by
    have hr := hbounds r
    linarith
  have htarget : P.target = match C.shape with
      | .finite _ _ => {z | ell z.1 < z.2 ∧ z.2 < upper z.1}
      | .forward _ => {z | ell z.1 < z.2}
      | .backward _ => {z | z.2 < upper z.1}
      | .aD7 => univ := by
    simpa [V] using bFN
  obtain ⟨T0, middle, agG, ePt, ePu⟩ :
      ∃ (T0 : ae2 U) (middle : aZ → ℝ),
        Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ middle ∧
        (∀ q : aZ, (q, middle q) ∈ P.target) ∧
        T0.asu = range (fun q => P.symm (q, middle q)) := by
    obtain ⟨T0, _, _, agG, ePt, ePu⟩ :=
      ae2.lm4 C.shape ell upper
        hell j4 oT P bam htarget hPs hPi
    exact ⟨T0, _, agG, ePt, ePu⟩
  have lnk : ∀ i ∈ C.shape.active,
      at2 U (C.b9 i).lK T0.asu := by
    intro i hi
    obtain ⟨aMX, ctM, hes, hei, _, as4, hed⟩ := he i hi
    change (e i).source = univ ×ˢ Ioo (-L) L at aMX
    change ∀ r : aZ, e i (r, d) ∈ W i at hed
    let q : aZ → aZ := (B i).symm
    let height : aZ → ℝ := fun r => (F i (q r, d)).2
    have ju : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ height :=
      ((F i).contMDiff.comp
        ((B i).symm.contMDiff.prodMk contMDiff_const)).snd
    have a8z (r : aZ) : (q r, d) ∈ (e i).source := by
      rw [aMX]
      exact ⟨mem_univ _, hdmem⟩
    have daT (r : aZ) : F i (q r, d) = (r, height r) := by
      apply Prod.ext
      · exact ((fO i (q r, d)).1).trans ((B i).apply_symm_apply r)
      · rfl
    have hPg (r : aZ) : P (e i (q r, d)) = (r, height r) := by
      calc
        P (e i (q r, d)) = F i ((e i).symm (e i (q r, d))) :=
          (oA i).1 (hed (q r))
        _ = F i (q r, d) := congrArg (F i) ((e i).left_inv (a8z r))
        _ = (r, height r) := daT r
    have ieQ (r : aZ) : (r, height r) ∈ P.target := by
      rw [← hPg r]
      exact P.map_source (bam.symm ▸ hWsub i hi (hed (q r)))
    have hjoin (r : aZ) : P.symm (r, height r) = e i (q r, d) := by
      rw [← hPg r]
      exact P.left_inv (bam.symm ▸ hWsub i hi (hed (q r)))
    let R : Ql ((𝓡 2).prod 𝓘(ℝ, ℝ))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞ :=
      (B i).symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
    let J : Qe e8 M :=
      R.toHomeomorph.toOpenPartialHomeomorph.trans (e i)
    have fOi : J.source = univ ×ˢ Ioo (-L) L := by
      ext z
      change (z ∈ univ ∧ (q z.1, z.2) ∈ (e i).source) ↔
        z ∈ univ ×ˢ Ioo (-L) L
      rw [aMX]
      simp only [mem_prod, mem_univ, true_and]
    have hJs : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ J J.source :=
      hes.comp R.contMDiff.contMDiffOn (fun z hz => hz.2)
    have hJi : Qf (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ J.symm J.target :=
      R.symm.contMDiff.comp_contMDiffOn (hei.mono (fun x hx => hx.1))
    have sO (c : ℝ) (hc : c ∈ Ioo (-L) L) :
        Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
          (fun r : aZ => e i (q r, c)) := by
      have h := J.ieR hJs hJi
        (RiemannianMetric.alu 2) c
        (fun r => fOi.symm ▸ ⟨mem_univ r, hc⟩)
      exact h
    let alpha : ℝ → ℝ := fun t => Real.smoothTransition (4 * t)
    let beta : ℝ → ℝ := fun t => Real.smoothTransition (4 * t - 3)
    have has : Qm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ alpha :=
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul contDiff_id)).contMDiff
    have hbs : Qm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ beta :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff
    have fgV (t : ℝ) : alpha t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have fgW (t : ℝ) : beta t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have bTa (t : ℝ) (ht : 1 / 4 ≤ t) : alpha t = 1 := by
      apply Real.smoothTransition.one_of_one_le
      linarith
    have aDA (t : ℝ) (ht : t ≤ 3 / 4) : beta t = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      linarith
    have d8a (t : ℝ) : d * alpha t ∈ Ioo (-L) L := by
      have ha := fgV t
      refine ⟨lt_of_lt_of_le (neg_lt_zero.mpr alq) (mul_nonneg akF.le ha.1), ?_⟩
      calc
        d * alpha t ≤ d * 1 := mul_le_mul_of_nonneg_left ha.2 akF.le
        _ = d := mul_one d
        _ < L := hdmem.2
    have hconvex (r : aZ) :
        @Convex ℝ ℝ _ _ _ DistribMulAction.toDistribSMul.toSMul
          {s : ℝ | (r, s) ∈ P.target} := by
      rw [bFN]
      cases hshape : C.shape with
      | finite first last =>
        simp only [V, hshape, Set.mem_ofPred_eq]
        change @Convex ℝ ℝ _ _ _ DistribMulAction.toDistribSMul.toSMul
          (Ioo (ell r) (upper r))
        exact convex_Ioo _ _
      | forward first =>
        simp only [V, hshape, Set.mem_ofPred_eq]
        change @Convex ℝ ℝ _ _ _ DistribMulAction.toDistribSMul.toSMul
          (Ioi (ell r))
        exact convex_Ioi _
      | backward last =>
        simp only [V, hshape, Set.mem_ofPred_eq]
        change @Convex ℝ ℝ _ _ _ DistribMulAction.toDistribSMul.toSMul
          (Iio (upper r))
        exact convex_Iio _
      | aD7 =>
        simp only [V, hshape]
        change @Convex ℝ ℝ _ _ _ DistribMulAction.toDistribSMul.toSMul
          (univ : Set ℝ)
        exact convex_univ
    let aSQ : ℝ × aZ → ℝ := fun z =>
      (1 - beta z.1) * height z.2 + beta z.1 * middle z.2
    have bVT : Qm (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ aSQ :=
      ((contMDiff_const.sub (hbs.comp contMDiff_fst)).mul
        (ju.comp contMDiff_snd)).add
        ((hbs.comp contMDiff_fst).mul (agG.comp contMDiff_snd))
    have d8b (t : ℝ) (r : aZ) : (r, aSQ (t, r)) ∈ P.target := by
      change (1 - beta t) * height r + beta t * middle r ∈
        {s : ℝ | (r, s) ∈ P.target}
      simpa only [smul_eq_mul] using
        (hconvex r (ieQ r) (ePt r)
          (sub_nonneg.mpr (fgW t).2) (fgW t).1 (by ring))
    let H0 : ℝ × aZ → M := fun z => e i (q z.2, d * alpha z.1)
    let H1 : ℝ × aZ → M := fun z => P.symm (z.2, aSQ z)
    have h0s : Qm (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H0 := by
      apply hes.comp_contMDiff
        (((B i).symm.contMDiff.comp contMDiff_snd).prodMk
          (contMDiff_const.mul (has.comp contMDiff_fst)))
      intro z
      rw [aMX]
      exact ⟨mem_univ _, d8a z.1⟩
    have h1s : Qm (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H1 :=
      hPi.comp_contMDiff (contMDiff_snd.prodMk bVT)
        (fun z => d8b z.1 z.2)
    have ieS (t : ℝ) : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
        (fun r : aZ => H0 (t, r)) :=
      sO (d * alpha t) (d8a t)
    have ieT (t : ℝ) : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
        (fun r : aZ => H1 (t, r)) :=
      let r7 : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun r : aZ => aSQ (t, r)) := by
        change ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
          (fun r : aZ => (1 - beta t) * height r + beta t * middle r)
        exact (contMDiff_const.mul ju).add (contMDiff_const.mul agG)
      P.symm.jBL hPi hPs (RiemannianMetric.alu 2)
        (fun r => aSQ (t, r))
        r7
        (d8b t)
    have ieU (t : ℝ) : range (fun r : aZ => H0 (t, r)) ⊆ U := by
      rintro x ⟨r, rfl⟩
      apply daB i hi
      rw [← ctM]
      apply (e i).map_source
      rw [aMX]
      exact ⟨mem_univ _, d8a t⟩
    have ieV (t : ℝ) : range (fun r : aZ => H1 (t, r)) ⊆ U := by
      rintro x ⟨r, rfl⟩
      exact bam ▸ P.map_target (d8b t r)
    have fgX (t : ℝ) (ht : 1 / 4 ≤ t) (r : aZ) :
        H0 (t, r) = e i (q r, d) := by
      dsimp only [H0]
      rw [bTa t ht, mul_one]
    have fgY (t : ℝ) (ht : t ≤ 3 / 4) (r : aZ) :
        H1 (t, r) = e i (q r, d) := by
      dsimp only [H1, aSQ]
      rw [aDA t ht, sub_zero, one_mul, zero_mul, add_zero]
      exact hjoin r
    let H : ℝ × aZ → M := fun z =>
      if z.1 ≤ 1 / 2 then H0 z else H1 z
    have hH0 (z : ℝ × aZ) (hz : z.1 < 3 / 4) : H z = H0 z := by
      change (if z.1 ≤ 1 / 2 then H0 z else H1 z) = H0 z
      split_ifs with ht
      · rfl
      · exact (fgY z.1 hz.le z.2).trans
          (fgX z.1 (by linarith) z.2).symm
    have hH1 (z : ℝ × aZ) (hz : 1 / 4 < z.1) : H z = H1 z := by
      change (if z.1 ≤ 1 / 2 then H0 z else H1 z) = H1 z
      split_ifs with ht
      · exact (fgX z.1 hz.le z.2).trans
          (fgY z.1 (by linarith) z.2).symm
      · rfl
    have hHs : Qf (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H univ := by
      have ieW : Qf (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H0 univ :=
        h0s.contMDiffOn
      have ieX : Qf (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H1 univ :=
        h1s.contMDiffOn
      apply contMDiffOn_of_locally_contMDiffOn
      intro z _
      by_cases ht : z.1 < 3 / 4
      · refine ⟨{w : ℝ × aZ | w.1 < 3 / 4},
          isOpen_lt continuous_fst continuous_const, ht, ?_⟩
        exact ieW.congr_mono (fun w hw => hH0 w hw.2) (subset_univ _)
      · refine ⟨{w : ℝ × aZ | 1 / 4 < w.1},
          isOpen_lt continuous_const continuous_fst, ?_, ?_⟩
        · change (1 / 4 : ℝ) < z.1
          linarith
        · exact ieX.congr_mono (fun w hw => hH1 w hw.2) (subset_univ _)
    refine ⟨H, hHs.mono (subset_univ _), ?_, ?_, ?_⟩
    · intro t _
      by_cases ht : t ≤ 1 / 2
      · have hf : (fun r : aZ => H (t, r)) = fun r => H0 (t, r) := by
          funext r
          exact if_pos ht
        rw [hf]
        exact ⟨ieS t, ieU t⟩
      · have hf : (fun r : aZ => H (t, r)) = fun r => H1 (t, r) := by
          funext r
          exact if_neg ht
        rw [hf]
        exact ⟨ieT t, ieV t⟩
    · have ha0 : alpha 0 = 0 :=
        Real.smoothTransition.zero_of_nonpos (by norm_num)
      have hf : (fun r : aZ => H (0, r)) =
          fun r => (C.b9 i).cO (q r, 0) := by
        funext r
        change (if (0 : ℝ) ≤ 1 / 2 then H0 (0, r) else H1 (0, r)) = _
        rw [if_pos (by norm_num)]
        dsimp only [H0]
        rw [ha0, mul_zero]
        exact as4 (q r)
      rw [hf, ← (C.b9 i).cRx]
      ext x
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨q r, rfl⟩
      · rintro ⟨r, rfl⟩
        refine ⟨B i r, ?_⟩
        change (C.b9 i).cO ((B i).symm (B i r), 0) = _
        rw [(B i).symm_apply_apply]
    · have hb1 : beta 1 = 1 :=
        Real.smoothTransition.one_of_one_le (by norm_num)
      rw [ePu]
      congr 1
      funext r
      change (if (1 : ℝ) ≤ 1 / 2 then H0 (1, r) else H1 (1, r)) = _
      rw [if_neg (by norm_num)]
      dsimp only [H1, aSQ]
      rw [hb1, sub_self, zero_mul, one_mul, zero_add]
  let T : auu g X :=
    { epsilon := epsilon
      epsilon_pos := aqp
      aBZ := hepsilon.trans fOh
      carrier := U
      rO := bam ▸ P.open_source
      aCA := an4
      chain := C
      aCZ_chain_union := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
        · intro hx
          obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
          exact mem_iUnion₂.mpr ⟨i.1, i.2, hxi⟩
      cylinder := T0
      bTb := lnk }
  exact ⟨T, rfl, HEq.rfl, rfl⟩
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem vsf :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier →
        A.carrier ∩ B.carrier ⊆
          A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
            B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2) →
        ∀ b s : ℝ,
        b ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
        s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ →
        b < -A.epsilon⁻¹ / 2 → s < -B.epsilon⁻¹ / 2 →
        ∀ (U : Opens M) (L K S : Set M), A.carrier ⊆ U →
        ∀ (F : Ql CylModel (𝓡 3) e8 U ∞)
          (T₀ : Ql CylModel (𝓡 3) e8 A.aeb ∞),
        (∀ p : e8, 0 < p.2 → (F p : M) = T₀ p) →
        (∀ p : e8, b < (A.dD (T₀ p)).2 ↔ 0 < p.2) →
        Qi K →
        frontier K ⊆ S ∪ range (fun q : aZ => A.cO (q, b)) →
        (U : Set M) = (L ∪ K) ∪ A.region b A.epsilon⁻¹ →
        Disjoint B.carrier S → Disjoint B.carrier L →
        Disjoint (A.region b A.epsilon⁻¹) K →
        ∀ r : ℝ, 0 < r →
        (∀ q t, t ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
          b - r < t → t ≤ b → A.cO (q, t) ∈ K) →
        ∃ (D : Ql CylModel (𝓡 3) e8 ↥(U ⊔ B.aeb) ∞)
          (T : Ql CylModel (𝓡 3) e8 B.aeb ∞)
          (K' : Set M) (r' : ℝ)
          (E : Ql CylModel CylModel e8 e8 ∞),
          0 < r' ∧ Qi K' ∧
          (frontier K' ⊆ S ∪ range (fun q : aZ => B.cO (q, s))) ∧
          ((U ⊔ B.aeb : Opens M) : Set M) = (L ∪ K') ∪ B.region s B.epsilon⁻¹ ∧
          Disjoint (B.region s B.epsilon⁻¹) K' ∧
          (∀ q t, t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ →
            s - r' < t → t ≤ s → B.cO (q, t) ∈ K') ∧
          (∀ p : e8, 0 < p.2 → (D p : M) = T p) ∧
          (∀ p : e8, s < (B.dD (T p)).2 ↔ 0 < p.2) ∧
          (∀ p : e8, p.2 ≤ 0 → (D (E.symm p) : M) = F p) ∧
          (∀ p : e8, p.2 ≤ 0 → (E.symm p).2 < 0) ∧
          Disjoint (U : Set M) (B.region (B.epsilon⁻¹ / 2) B.epsilon⁻¹) := by
  obtain ⟨ε₁, hε₁, cQ, r7⟩ := lr2.{u}
  obtain ⟨ε₂, hε₂, _, abp⟩ := vse.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB hneg ars b s hb hs hbq hsq
    U L K S hAU F T₀ cgF cml hK cW hdecomp kO dRV j4 r hr ad6
  have hc (q : aZ) : B.cO (q, s) ∈ A.carrier := by
    have hz : (q, s) ∈ B.acG := ⟨mem_univ _, hs⟩
    apply hneg
    refine ⟨B.acj hz, ?_⟩
    rw [B.aib hz]
    exact ⟨hs.1, hsq⟩
  obtain ⟨f, hf, hdom, hrange, _⟩ := r7 A B
    (hA.trans (min_le_left _ _)) (hB.trans (min_le_left _ _)) hs hc
  obtain ⟨kH, _, _⟩ := A.lsf B f hf.continuous hdom hs hsq hrange
    hneg ars
  obtain ⟨hbf, hK', arA, dbB, bp0, j8, hsep, r', hr', cgE⟩ :=
    A.vr7 B f hf.continuous hdom hb hs hbq hsq hrange hneg ars
      U L K S hAU hK cW hdecomp kO dRV j4 r hr ad6
  obtain ⟨D, T, E, bMb, aX6, alI, _, dn6, _⟩ := abp A B
    (hA.trans (min_le_right _ _)) (hB.trans (min_le_right _ _)) s hs hc f hf hdom
      hrange.symm kH U F T₀ b hbf cgF cml j8 hsep
  have dbC : Disjoint (U : Set M) (B.region (B.epsilon⁻¹ / 2) B.epsilon⁻¹) := by
    apply disjoint_left.mpr
    intro x hxU hxB
    rw [hdecomp] at hxU
    rcases hxU with (hxL | hxK) | hxA
    · exact disjoint_left.mp dRV hxB.1 hxL
    · apply disjoint_left.mp bp0 (Or.inl hxK)
      refine ⟨hxB.1, ?_, hxB.2.2⟩
      have hi := inv_pos.mpr B.epsilon_pos
      linarith [hxB.2.1]
    · exact (not_lt_of_ge (ars ⟨hxA.1, hxB.1⟩).2.2.2.le) hxB.2.1
  refine ⟨D, T, K ∪ A.cIx (fun _ => b) f, r', E, hr', hK', arA,
    dbB, bp0.symm, ?_, bMb, aX6, alI, dn6, dbC⟩
  intro q t ht nW tW
  have hz : (q, t) ∈ B.acG := ⟨mem_univ _, ht⟩
  apply cgE _ (B.acj hz)
  · simpa only [B.aib hz] using nW
  · simpa only [B.aib hz] using tW
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
theorem at2.ePZ {U V S₀ S₁ : Set M}
    (h : at2 U S₀ S₁) (hUV : U ⊆ V) :
    at2 V S₀ S₁ := by
  obtain ⟨H, hH, aQ8, hzero, hone⟩ := h
  exact ⟨H, hH, fun t ht => ⟨(aQ8 t ht).1, ((aQ8 t ht).2).trans hUV⟩,
    hzero, hone⟩
namespace d9
theorem vrF :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier →
        A.carrier ∩ B.carrier ⊆
          A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
            B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2) →
        ∃ T : ae2 (A.carrier ∪ B.carrier),
          at2 (A.carrier ∪ B.carrier) A.lK T.asu ∧
          at2 (A.carrier ∪ B.carrier) B.lK T.asu := by
  obtain ⟨ε₁, hε₁, bXb, hpair⟩ := vr2.{u}
  obtain ⟨ε₂, hε₂, _, fPt⟩ := lr2.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans bXb, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB hneg ars
  obtain ⟨U, D, hU, asP⟩ := hpair A B
    (hA.trans (min_le_left _ _)) (hB.trans (min_le_left _ _)) hneg ars
  obtain ⟨E, bqq⟩ := A.etU
  let q₀ := (A.dD A.center).1
  let T : ae2 (U : Set M) :=
    ae2.dCe U (E.trans D) q₀
  have agG : T.asu =
      range (fun q : aZ => (D (q, 0) : M)) := by
    dsimp only [T]
    rw [ae2.fPw]
    congr 1
    funext q
    change (D (E ⟨(q, 1 / 2), mem_univ _, by norm_num⟩) : M) = _
    rw [bqq q]
  let s := -3 * B.epsilon⁻¹ / 4
  have am1 : 0 < B.epsilon⁻¹ := inv_pos.mpr B.epsilon_pos
  have hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
    dsimp [s]
    constructor <;> linarith
  have hsq : s < -B.epsilon⁻¹ / 2 := by dsimp [s]; linarith
  have aRG (q : aZ) : B.cO (q, s) ∈ A.carrier := by
    apply hneg
    refine ⟨B.acj ⟨mem_univ _, hs⟩, ?_⟩
    rw [B.aib ⟨mem_univ _, hs⟩]
    exact ⟨hs.1, hsq⟩
  obtain ⟨_, _, _, _, gzh⟩ := fPt A B
    (hA.trans (min_le_right _ _)) (hB.trans (min_le_right _ _)) hs aRG
  have aQp : (0 : ℝ) ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ :=
    ⟨neg_neg_of_pos am1, am1⟩
  have fOW : at2 B.carrier B.lK
      (range (fun q : aZ => B.cO (q, s))) := by
    simpa only [B.bkT] using B.fhK
      (fun _ => 0) (fun _ => s) contMDiff_const contMDiff_const
      (fun _ => aQp) (fun _ => hs)
  have hAU : A.carrier ⊆ (U : Set M) := by
    intro x hx
    rw [hU]
    exact Or.inl hx
  have hBU : B.carrier ⊆ (U : Set M) := by
    intro x hx
    rw [hU]
    exact Or.inr hx
  have hout : ∃ T : ae2 (U : Set M),
      at2 (U : Set M) A.lK T.asu ∧
      at2 (U : Set M) B.lK T.asu := by
    refine ⟨T, ?_, ?_⟩
    · rw [agG, asP]
      exact gzh.ePZ hAU
    · rw [agG, asP]
      exact fOW.ePZ hBU
  exact hU ▸ hout
end d9
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem vnZ :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 10000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon = N.epsilon →
        ∀ x : M, x ∈ frontier N.carrier →
        x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) →
        x ∈ P.lK →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ y ∈ P.carrier, ∀ u, u = σ * (P.dD y).2 →
            -N.epsilon⁻¹ < u → u < -(0.07 : ℝ) * N.epsilon⁻¹ →
            y ∈ N.carrier ∧
            (0.9 : ℝ) * N.epsilon⁻¹ -
                (1.1 : ℝ) * (-u - (0.03 : ℝ) * N.epsilon⁻¹) ≤
              (N.dD y).2 ∧
            (N.dD y).2 ≤ (0.99 : ℝ) * N.epsilon⁻¹ -
                (0.9 : ℝ) * (-u - (0.03 : ℝ) * N.epsilon⁻¹) := by
  obtain ⟨ε₁, hε₁, cQ, aqD⟩ := vot.{u}
  obtain ⟨ε₂, hε₂, _, hprefix⟩ :=
    vou.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hε heq x ag8 hx hxP
  obtain ⟨σ, hσ, sW, horder⟩ := aqD N P
    (hε.trans (min_le_left _ _)) heq x ag8 hx hxP
  refine ⟨σ, hσ, ?_⟩
  intro y hyP u hueq vov vow
  let R := N.epsilon⁻¹
  let q := (P.dD y).1
  let t₀ := σ * (-(0.03 : ℝ) * R)
  let v := -σ
  let δ := (0.04 : ℝ) * R
  let L := -u - (0.03 : ℝ) * R
  let s₀ := (N.dD (P.cO (q, t₀))).2
  have hR : 0 < R := inv_pos.mpr N.epsilon_pos
  have hu : -R < u ∧ u < -(0.07 : ℝ) * R := by
    simpa only [R] using ⟨vov, vow⟩
  have hL : (0.04 : ℝ) * R < L ∧ L < (0.97 : ℝ) * R := by
    dsimp only [L]
    constructor <;> linarith [hu.1, hu.2]
  have alq : 0 < L := (mul_pos (by norm_num) hR).trans hL.1
  have hδ : 0 < δ := mul_pos (by norm_num) hR
  have hδL : δ ≤ L := by
    dsimp only [δ]
    linarith [hL.1]
  have hv : v = 1 ∨ v = -1 := by
    dsimp only [v]
    rcases hσ with rfl | rfl <;> norm_num
  have jU (s : ℝ) : t₀ + v * s = σ * (-(0.03 : ℝ) * R - s) := by
    dsimp only [t₀, v]
    ring
  have hdom (s : ℝ) (hs : s ∈ Icc 0 L) :
      t₀ + v * s ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹ := by
    rw [jU, heq]
    change -R < σ * (-(0.03 : ℝ) * R - s) ∧
      σ * (-(0.03 : ℝ) * R - s) < R
    rcases hσ with rfl | rfl <;> constructor <;>
      nlinarith [hs.1, hs.2, hL.2]
  have fPg : MapsTo (fun s => P.cO (q, t₀ + v * s))
      (Icc 0 δ) N.carrier := by
    intro s hs
    change P.cO (q, t₀ + v * s) ∈ N.carrier
    rw [jU]
    apply (sW q (-(0.03 : ℝ) * R - s) ?_).1
    change -(0.08 : ℝ) * R < -(0.03 : ℝ) * R - s ∧
      -(0.03 : ℝ) * R - s < -(0.02 : ℝ) * R
    dsimp only [δ] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hstart := sW q (-(0.03 : ℝ) * R) (by
    change -(0.08 : ℝ) * R < -(0.03 : ℝ) * R ∧
      -(0.03 : ℝ) * R < -(0.02 : ℝ) * R
    constructor <;> linarith)
  have hs₀ : (0.9 : ℝ) * R < s₀ ∧ s₀ < (0.99 : ℝ) * R := hstart.2
  have bqZ :
      (N.dD (P.cO (q, t₀ + v * δ))).2 < s₀ := by
    have he : t₀ + v * δ = σ * (-(0.07 : ℝ) * R) := by
      dsimp only [t₀, v, δ]
      ring
    rw [he]
    exact horder q
  have hderiv (s : ℝ) (hs : s ∈ Icc 0 L)
      (aRG : MapsTo (fun r => P.cO (q, t₀ + v * r))
        (Icc 0 s) N.carrier) :
      (-1.1 : ℝ) ≤ v * deriv (fun t =>
        (N.dD (P.cO (q, t))).2)
          (t₀ + v * s) ∧
      v * deriv (fun t =>
        (N.dD (P.cO (q, t))).2)
          (t₀ + v * s) ≤ (-0.9 : ℝ) := by
    apply hprefix N P (hε.trans (min_le_right _ _))
      (heq.trans_le (hε.trans (min_le_right _ _))) q hv hδ fPg
      bqZ hs.1
      (fun r hr => hdom r ⟨hr.1, hr.2.trans (max_le hδL hs.2)⟩)
      aRG s
    exact ⟨hs.1, le_rfl⟩
  obtain ⟨aRG, ju⟩ := N.vox
    P q hdom hstart.1
    (rfl : (N.dD (P.cO (q, t₀))).2 = s₀)
    hderiv
    (by
      apply lt_min <;> change -R < _ <;> linarith [hs₀.1, hL.2])
    (by
      apply max_lt <;> change _ < R <;> linarith [hs₀.2])
  have htarget : t₀ + v * L = (P.dD y).2 := by
    calc
      _ = σ * u := by dsimp only [t₀, v, L]; ring
      _ = _ := by rw [hueq]; rcases hσ with rfl | rfl <;> ring
  have dAt : P.cO (q, t₀ + v * L) = y := by
    rw [htarget]
    exact P.aif hyP
  have hbounds := ju L ⟨alq.le, le_rfl⟩
  rw [dAt] at hbounds
  refine ⟨dAt ▸ aRG ⟨alq.le, le_rfl⟩, ?_, ?_⟩
  · have jG : (0.9 : ℝ) * R - 1.1 * L ≤
        (N.dD y).2 := by
      linarith [hbounds.1, hs₀.1]
    simpa only [R, L] using jG
  · have j4 : (N.dD y).2 ≤
        (0.99 : ℝ) * R - 0.9 * L := by
      linarith [hbounds.2, hs₀.2]
    simpa only [R, L] using j4
end PoincareMT.d9
namespace PoincareMT.nF
open Set
open scoped Manifold ContDiff Bundle _root_.Topology ENNReal
universe v
variable {M : Type v} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
  [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [Qd M] [Qh M] [T3Space M] in
theorem ifO (N : d9 g)
    (hε : N.epsilon ≤ 1 / 1000) {x : M}
    (hx : g.edist N.center x ≤
      ENNReal.ofReal ((0.3 : ℝ) * N.scale * N.epsilon⁻¹)) :
    x ∈ N.region (-((0.31 : ℝ) * N.epsilon⁻¹))
      ((0.31 : ℝ) * N.epsilon⁻¹) := by
  by_contra hout
  have hinv : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have nW := N.gyG
    (mul_pos (by norm_num) hinv)
    (by nlinarith [inv_pos.mpr N.epsilon_pos]) N.aay hout
  have oQ : N.epsilon ≤ (0.001 : ℝ) := by
    norm_num at hε ⊢
    nlinarith [hε]
  have hsq : (0.999 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [N.epsilon_pos, oQ]
  have hcoeff : 0 ≤ (0.31 : ℝ) * N.scale * N.epsilon⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) N.iO.le) hinv.le
  have hmul := mul_le_mul_of_nonneg_right hsq hcoeff
  have hlt : ENNReal.ofReal ((0.3 : ℝ) * N.scale * N.epsilon⁻¹) <
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) *
        ((0.31 : ℝ) * N.epsilon⁻¹)) := by
    have hpos : 0 < N.scale * Real.sqrt (1 - N.epsilon) *
        ((0.31 : ℝ) * N.epsilon⁻¹) := by
      have agR : 0 < Real.sqrt (1 - N.epsilon) :=
        Real.sqrt_pos.2 (by nlinarith [oQ])
      exact mul_pos (mul_pos N.iO agR)
        (mul_pos (by norm_num) hinv)
    apply (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
    have hprod : 0 < N.scale * N.epsilon⁻¹ :=
      mul_pos N.iO hinv
    calc
      (0.3 : ℝ) * N.scale * N.epsilon⁻¹ <
          (0.999 : ℝ) * ((0.31 : ℝ) * N.scale * N.epsilon⁻¹) := by
        nlinarith [hprod]
      _ ≤ Real.sqrt (1 - N.epsilon) *
          ((0.31 : ℝ) * N.scale * N.epsilon⁻¹) := hmul
      _ = N.scale * Real.sqrt (1 - N.epsilon) *
          ((0.31 : ℝ) * N.epsilon⁻¹) := by ring
  exact (not_lt_of_ge (nW.trans hx)) hlt
omit [Qd M] [Qh M] [T2Space M] [T3Space M] in
theorem dnx {U V : Set M} (hVU : V ⊆ U)
    {p q : M} : adk g U p q ≤ adk g V p q := by
  unfold adk
  apply sInf_le_sInf
  rintro L ⟨γ, hγ, h0, h1, hV, rfl⟩
  exact ⟨γ, hγ, h0, h1, fun x hx => hVU (hV hx), rfl⟩
omit [Qd M] [Qh M] [T2Space M] [T3Space M] in
theorem lpA {U : Set M} {p q : M} :
    adk g U p q = adk g U q p := by
  unfold adk
  have hle : ∀ a b : M,
      sInf {L | ∃ γ : ℝ → M,
        Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
          γ 0 = a ∧ γ 1 = b ∧ γ '' Icc (0 : ℝ) 1 ⊆ U ∧
            L = g.pathELength γ 0 1} ≤
      sInf {L | ∃ γ : ℝ → M,
        Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
          γ 0 = b ∧ γ 1 = a ∧ γ '' Icc (0 : ℝ) 1 ⊆ U ∧
            L = g.pathELength γ 0 1} := by
    intro a b
    apply sInf_le_sInf
    rintro L ⟨γ, hγ, h0, h1, hU, rfl⟩
    let rev : ℝ → ℝ := fun t => 1 - t
    have hrev : MapsTo rev (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    have voy : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 (γ ∘ rev)
        (Icc (0 : ℝ) 1) := by
      exact hγ.comp ((contMDiff_const.sub contMDiff_id).contMDiffOn) hrev
    have voz : (γ ∘ rev) '' Icc (0 : ℝ) 1 ⊆ U := by
      rintro y ⟨t, ht, rfl⟩
      exact hU ⟨rev t, hrev ht, rfl⟩
    have hlen : g.pathELength (γ ∘ rev) 0 1 =
        g.pathELength γ 0 1 := by
      let : Bundle.RiemannianBundle (Qj (𝓡 3) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      change Manifold.pathELength (𝓡 3) (γ ∘ rev) 0 1 =
        Manifold.pathELength (𝓡 3) γ 0 1
      simpa only [rev, sub_self, sub_zero] using
        (Manifold.pathELength_comp_of_antitoneOn (I := 𝓡 3) (M := M) (γ := γ)
          (f := rev) zero_le_one
          (fun _ _ _ _ h => sub_le_sub_left h 1)
          ((differentiable_const (1 : ℝ)).sub differentiable_id).differentiableOn
          (by simpa only [rev, sub_self, sub_zero] using
            hγ.mdifferentiableOn one_ne_zero))
    refine ⟨γ ∘ rev, voy, ?_, ?_, voz, hlen.symm⟩
    · simpa [rev] using h1
    · simpa [rev] using h0
  exact le_antisymm (hle p q) (hle q p)
theorem lpz (N : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    (hA : (1000 : ℝ) ≤ N.epsilon⁻¹) {U : Set M}
    (hNU : N.carrier ⊆ U) {z : M} (hz : z ∈ N.carrier)
    (hmin : ENNReal.ofReal ((0.3 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      adk g U N.center z) :
    (0.292 : ℝ) * N.epsilon⁻¹ ≤ |(N.dD z).2| := by
  have hcenter : N.center ∈ N.carrier :=
    N.abQ N.aay
  have hmono := dnx (g := g) hNU
    (p := N.center) (q := z)
  have hax := N.cma hcenter hz
  have c1c : (N.dD N.center).2 = 0 :=
    (N.bqW hcenter).mp N.aay
  rw [c1c, sub_zero] at hax
  have hbound := hmin.trans (hmono.trans hax)
  have yT : Real.sqrt (1 + N.epsilon) ≤ (1.0005 : ℝ) := by
    have feH : 0 ≤ Real.sqrt (1 + N.epsilon) := Real.sqrt_nonneg _
    have c09 : (Real.sqrt (1 + N.epsilon)) ^ 2 = 1 + N.epsilon := by
      rw [Real.sq_sqrt]
      nlinarith [N.epsilon_pos]
    nlinarith [c09]
  have oVk : Real.sqrt 2 ≤ (1.415 : ℝ) := by
    have feH : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have c09 : (Real.sqrt 2) ^ 2 = 2 := by norm_num
    nlinarith [c09]
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hreal : (0.3 : ℝ) * N.scale * N.epsilon⁻¹ ≤
      N.scale * Real.sqrt (1 + N.epsilon) *
        (|(N.dD z).2| + Real.sqrt 2 * (Real.pi + 1)) := by
    have hnonneg : 0 ≤ N.scale * Real.sqrt (1 + N.epsilon) *
        (|(N.dD z).2| + Real.sqrt 2 * (Real.pi + 1)) := by
      have gyW : 0 ≤ Real.pi := Real.pi_pos.le
      have cZD : 0 ≤ |(N.dD z).2| +
          Real.sqrt 2 * (Real.pi + 1) := by
        exact add_nonneg (abs_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (by nlinarith))
      exact mul_nonneg (mul_nonneg N.iO.le (Real.sqrt_nonneg _)) cZD
    exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hbound
  have jg : 0 < N.scale := N.iO
  have hinv : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hconst : Real.sqrt 2 * (Real.pi + 1) ≤ (7.1 : ℝ) := by
    have gyW : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith [mul_le_mul oVk (by nlinarith [hpi])
      (by positivity) (by positivity)]
  have hsum : |(N.dD z).2| +
      Real.sqrt 2 * (Real.pi + 1) ≤ |(N.dD z).2| + 7.1 :=
    by
      linarith [hconst]
  have xg : Real.sqrt (1 + N.epsilon) *
      (|(N.dD z).2| + Real.sqrt 2 * (Real.pi + 1)) ≤
      (1.0005 : ℝ) * (|(N.dD z).2| + 7.1) := by
    calc
      _ ≤ (1.0005 : ℝ) *
          (|(N.dD z).2| + Real.sqrt 2 * (Real.pi + 1)) :=
        mul_le_mul_of_nonneg_right yT (by positivity)
      _ ≤ (1.0005 : ℝ) * (|(N.dD z).2| + 7.1) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
  have j4 := mul_le_mul_of_nonneg_left xg N.iO.le
  have oVl : (0.3 : ℝ) * N.scale * N.epsilon⁻¹ ≤
      N.scale * ((1.0005 : ℝ) *
        (|(N.dD z).2| + 7.1)) :=
    hreal.trans (by simpa only [mul_assoc] using j4)
  nlinarith [mul_le_mul_of_nonneg_left hA N.iO.le]
omit [Qd M] [Qh M] [T2Space M] [T3Space M] in
theorem jDw (U : Set M) {p q r : M} :
    adk g U p r ≤
      adk g U p q + adk g U q r := by
  let d₁ := adk g U p q
  let d₂ := adk g U q r
  by_cases htop : d₁ + d₂ = (⊤ : ℝ≥0∞)
  · simpa only [d₁, d₂, htop] using
      (le_top : adk g U p r ≤ (⊤ : ℝ≥0∞))
  have hfinite : d₁ + d₂ ≠ (⊤ : ℝ≥0∞) := htop
  have voA : d₁ ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top hfinite le_self_add
  have voB : d₂ ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top hfinite (by
      exact le_add_left le_rfl)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let δ : ℝ≥0∞ := ε / 2
  have hδpos : 0 < δ := by
    dsimp only [δ]
    exact ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
  obtain ⟨α, hα0, hα1, hα, hαU, dbw⟩ :=
    dRK g (ENNReal.lt_add_right voA hδpos.ne')
  obtain ⟨β, hβ0, hβ1, hβ, hβU, dQS⟩ :=
    dRK g (ENNReal.lt_add_right voB hδpos.ne')
  obtain ⟨σ, hσ0, hσ1, hσ, hσU, c1d⟩ :=
    fhD g hα hβ hαU hβU (hα1.trans hβ0.symm)
  have abf := bIS g zero_le_one hσ hσU
  rw [hσ0, hσ1, hα0, hβ1] at abf
  calc
    adk g U p r ≤ g.pathELength σ 0 1 := abf
    _ = g.pathELength α 0 1 + g.pathELength β 0 1 := c1d
    _ ≤ (d₁ + δ) + (d₂ + δ) := (ENNReal.add_lt_add dbw dQS).le
    _ = d₁ + d₂ + ε := by
      dsimp only [δ]
      calc
        (d₁ + ε / 2) + (d₂ + ε / 2) = d₁ + d₂ + (ε / 2 + ε / 2) := by ac_rfl
        _ = d₁ + d₂ + ε := by rw [ENNReal.add_halves]
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vK8
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (v : Module.Basis (Fin n) ℝ (G.Horizontal x))
    {Z : G.Horizontal x} {s b : ℝ} (hb : (Z, b) ∈ E.domain)
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) (hlt : s < b)
    (hz : (Z, s) ∈ aFx G E) :
    Qn ℝ (dCH E v Z) s ∧
      deriv (dCH E v Z) s ≤ 0 := by
  have hnhds : {r | (Z, r) ∈ E.domain} ∈ 𝓝 s := by
    apply mem_of_superset (isOpen_Ioo.mem_nhds ⟨hpos, hlt⟩)
    intro r hr
    exact (E.bIZ Z).out (E.bkW Z) hb ⟨hr.1.le, hr.2.le⟩
  have ha := (o2o j5 E hs hpos).hasDerivAt hnhds
  have hJ := lx0 v8 jo j5 E v hb hs hpos hlt hz
  have hp := gzJ E hs hpos
  have hq : G.e9.rW ((E.adZ Z s hs hpos).curve s) = T - s ^ 2 := by
    rw [hp]
    exact E.clock Z s hs
  have hqeq : (⟨(E.adZ Z s hs hpos).curve s, hq⟩ : (G.slices (T - s ^ 2)).Point) =
      ⟨E.gamma Z s, E.clock Z s hs⟩ := Subtype.ext hp
  have hL := oX5 v8 jo j5 E hs hpos hz hp hq
  rw [hqeq, hp, Real.sqrt_sq hpos.le] at hL
  have hden : 2 * s ^ 2 * s = 2 * s ^ 3 := by ring
  rw [hden] at hL
  exact ⟨(o2z hpos ha hJ).differentiableAt,
    vK3 hpos ha hJ (o2n E v Z s) hL⟩
theorem o2t
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (v : Module.Basis (Fin n) ℝ (G.Horizontal x))
    {τ : ℝ} (H : alT G T τ x E) {Z : G.Horizontal x} (hZ : Z ∈ H.carrier) :
    AntitoneOn (dCH E v Z) (Ioc 0 (Real.sqrt τ)) := by
  have hb := H.awG Z hZ
  have l7 (s : ℝ) (hs : s ∈ Ioo 0 (Real.sqrt τ)) :=
    vK8 v8 jo j5 E v hb
      ((E.bIZ Z).out (E.bkW Z) hb ⟨hs.1.le, hs.2.le⟩) hs.1 hs.2
      (lul v8 jo j5 E H hZ hs)
  apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 (Real.sqrt τ))
    (vKA jo j5 E v hb (Real.sqrt_pos.mpr H.ai5))
  · intro s hs
    rw [interior_Ioc] at hs
    exact (l7 s hs).1.differentiableWithinAt
  · intro s hs
    rw [interior_Ioc] at hs
    exact (l7 s hs).2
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
private theorem vyQ {T τ : ℝ} (f : G.Point → ℝ)
    (q r : (G.slices (T - τ)).Point) (h : q = r)
    (hr : ∀ v w : G.Horizontal r.val,
      arB G.wC r.val v w + baM G r f v w =
        G.e9.q8.inner r.val v w / (2 * τ)) :
    ∀ v w : G.Horizontal q.val,
      arB G.wC q.val v w + baM G q f v w =
        G.e9.q8.inner q.val v w / (2 * τ) := by
  subst q
  exact hr
private theorem vyR {T τ : ℝ} (f : G.Point → ℝ)
    (q : (G.slices (T - τ)).Point) (y : G.Point) (h : q.val = y)
    (hq : ∀ v w : G.Horizontal q.val,
      arB G.wC q.val v w + baM G q f v w =
        G.e9.q8.inner q.val v w / (2 * τ)) :
    ∀ v w : G.Horizontal y,
      arB G.wC y v w +
        baM G q f (h.symm ▸ v) (h.symm ▸ w) =
          G.e9.q8.inner y v w / (2 * τ) := by
  subst y
  exact hq
theorem vyS
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {T : ℝ} {x : G.Point} (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
    (hz : (Z, s) ∈ aFx G E)
    (H : alT G T (s ^ 2) x E) (hZ : Z ∈ H.carrier) :
    Nonempty (oYc G T (s ^ 2) x E H Z
      (doo E hs hpos H hZ)) := by
  let p := doo E hs hpos H hZ
  let O := range (fun z : aFx G E => E.gamma z.1.1 z.1.2)
  let dR := fun t => aQB G (afA G.wC)
    (p.curve t)
  obtain ⟨b, hb⟩ := fh7 G (H.av4 Z)
  have hy : H.av4 Z ∈ O := by
    rw [eQD E hpos H hZ]
    exact ⟨⟨(Z, s), hz⟩, rfl⟩
  have oD := ih0 jo j5 E (H.ahe Z)
    (by rw [H.bPn Z hZ]; exact hy)
  have htime := vyA E hs hpos H hZ
    v8 jo j5 hz
  have oR := vyC E hs hpos H hZ
    v8 jo j5 hz b hb
  have ab7 := vyE E hs hpos H hZ
    v8 jo j5 hz
  let delta := (n : ℝ) / (2 * s ^ 2) -
    afA G.wC (H.av4 Z) -
    bIY G p dR / (2 * s ^ 2 * Real.sqrt (s ^ 2)) -
    ct6 (τ₁ := 0) G x (H.ahe Z)
  have hd := vyO (sq_pos_of_pos hpos) (n : ℝ)
    (aQx G T 0 (s ^ 2) x (H.av4 Z))
    (afA G.wC (H.av4 Z))
    (bIY G p dR)
    (aQB G (azw G T 0 x) (H.av4 Z))
    (ct6 (τ₁ := 0) G x (H.ahe Z))
    (dCk (T := T) (τ₁ := 0) G x (H.av4 Z) b)
    htime oR
  refine ⟨{
    ai5 := sq_pos_of_pos hpos
    lur := hZ
    vyT := oX6 E hs hpos H hZ
    vyU := p.aQy
    gzK := b
    vyV := hb
    iim := O
    vyW := eQw E
    vyX := hy
    fh8 := azw G T 0 x
    vyY := fun _ _ => rfl
    vyZ := fPO jo j5 E
    vy0 := oD
    doq := dR
    vy1 := fun _ _ => rfl
    vy2 := ltV j5 E hs hpos
    vy3 := rfl
    delta := delta
    vy4 := rfl
    vy5 := sub_nonneg.mpr ab7
    vy6 := htime
    vy7 := oR
    aUC := ab7
    vy8 := hd.1
    vy9 := hd.2.1
    vza := hd.2.2
    vzb := ?_ }⟩
  intro fPP
  have hp := gzJ E hs hpos
  have hq : G.e9.rW ((E.adZ Z s hs hpos).curve s) = T - s ^ 2 := by
    rw [hp]
    exact E.clock Z s hs
  have sO := oX7 E hs hpos H hZ hq
  have hscalar : afA G.wC (H.av4 Z) =
      afA G.wC ((E.adZ Z s hs hpos).curve s) :=
    congrArg (afA G.wC)
      ((eQD E hpos H hZ).trans hp.symm)
  change ct6 (τ₁ := 0) G x (H.ahe Z) =
    (n : ℝ) / (2 * s ^ 2) - afA G.wC (H.av4 Z) -
      bIY G (doo E hs hpos H hZ)
        (fun t => aQB G (afA G.wC)
          ((doo E hs hpos H hZ).curve t)) /
        (2 * s ^ 2 * Real.sqrt (s ^ 2)) at fPP
  rw [luk, sO, hscalar] at fPP
  apply vyR (azw G T 0 x)
    (H.ahe Z) (H.av4 Z) (H.bPn Z hZ)
  apply vyQ (azw G T 0 x)
    (H.ahe Z) ⟨(E.adZ Z s hs hpos).curve s, hq⟩ sO
  exact vxl v8 jo j5 E hs hpos hz hp hq fPP
theorem vwx
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (G : wN n X time I) : oXr G := by
  intro T x E z hz
  rcases z with ⟨Z, s⟩
  have hs := dRZ E hz
  have hpos := fP2 E hz
  obtain ⟨H, hZ⟩ := eQx E hz
  exact ⟨s ^ 2, H, sq_pos_of_pos hpos, hZ, (Real.sqrt_sq hpos.le).symm,
    doo E hs hpos H hZ, oX6 E hs hpos H hZ,
    vyS v8 jo j5 E hs hpos hz H hZ⟩
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter PoincareMT Manifold
open scoped Manifold ContDiff Topology
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X} {hc : ap7 p} {n : ℕ}
  (hne : Nonempty (aLt p hc))
  (hcover : ∀ z : at4 p hc,
    ∃ (d : ar7 hc n) (x : d.Level), (d.aRo x).1 = z)
theorem wv4 :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ∀ z (v w : TangentSpace (𝓡 n) z),
      (btO hcover).inner z v w =
        (bXD hne hcover).inner (b1Z hc z)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) (b1Z hc) z v)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) (b1Z hc) z w) := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  let r : cSG := ⟨1, by change (0 : ℝ) < 1; norm_num⟩
  let j : at4 p hc → cSG × at4 p hc :=
    fun z => (r, z)
  have hj : ContMDiff (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ j :=
    contMDiff_const.prodMk contMDiff_id
  have aA8 := lIf hne hcover
  have heq : b6B hc ∘ j = b1Z hc := by
    funext z
    apply Subtype.ext
    exact c2g hc z.val
  intro z v w
  have hdj (a : TangentSpace (𝓡 n) z) :
      mfderiv (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) j z a = (0, a) := by
    change mfderiv (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) (fun y => (r, y)) z a = _
    have hd := mfderiv_prodMk (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 n)
      (f := fun _ : at4 p hc => r) (g := id) (x := z)
      mdifferentiableAt_const mdifferentiableAt_id
    have hh := congrArg (fun L => L a) hd
    simp only [mfderiv_const, mfderiv_id] at hh
    convert! hh using 1
  have hd := mfderiv_comp z (aA8.mdifferentiable (by simp) (j z))
    (hj.mdifferentiable (by simp) z)
  rw [heq] at hd
  have hv := congrArg (fun L => L v) hd
  have hw := congrArg (fun L => L w) hd
  change mfderiv (𝓡 n) (𝓡 (n + 1)) (b1Z hc) z v =
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (b6B hc) (j z)
      (mfderiv (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) j z v) at hv
  change mfderiv (𝓡 n) (𝓡 (n + 1)) (b1Z hc) z w =
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (b6B hc) (j z)
      (mfderiv (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) j z w) at hw
  rw [hdj] at hv hw
  have hm := wsk hne hcover (j z) 0 0 v w
  have hbase : b6B hc (j z) = b1Z hc z :=
    congrFun heq z
  calc
    (btO hcover).inner z v w =
        (bXD hne hcover).inner (b6B hc (j z))
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (b6B hc) (j z) (0, v))
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (b6B hc) (j z) (0, w)) := by
      simpa [j, r] using hm.symm
    _ = (bXD hne hcover).inner (b6B hc (j z))
          (mfderiv (𝓡 n) (𝓡 (n + 1)) (b1Z hc) z v)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) (b1Z hc) z w) :=
      congrArg₂ (fun a b : EuclideanSpace ℝ (Fin (n + 1)) =>
        (bXD hne hcover).inner (b6B hc (j z)) a b) hv.symm hw.symm
    _ = _ := congrArg (fun q : aLt p hc =>
      (bXD hne hcover).inner q
        (mfderiv (𝓡 n) (𝓡 (n + 1)) (b1Z hc) z v)
        (mfderiv (𝓡 n) (𝓡 (n + 1)) (b1Z hc) z w)) hbase
variable (hc) [ProperSpace X]
    {Q : Type*} [Qa Q]
    [Qc (Qb ℝ (Fin (n + 1))) Q] [Qg (𝓡 (n + 1)) ∞ Q]
    (f : Q → aLt p hc) (hf : Topology.IsOpenEmbedding f)
    (hunit : {a : aLt p hc | alk hc a.val = 1} ⊆ range f)
    (V : TopologicalSpace.Opens Q)
    (hKV : f ⁻¹' {a : aLt p hc | alk hc a.val = 1} ⊆ V)
include hf in
theorem wvG :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ∀ hlocal : IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ f,
    let gQ := (bXD hne hcover).atF f hlocal
    let gV := gQ.atF Subtype.val
      (Poincare.auM (𝓡 (n + 1)) V)
    ∀ z (v w : TangentSpace (𝓡 n) z),
      (btO hcover).inner z v w =
        gV.inner (eaF hc f hunit V hKV z)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) (eaF hc f hunit V hKV) z v)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) (eaF hc f hunit V hKV) z w) := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  intro hlocal
  dsimp only
  let gQ := (bXD hne hcover).atF f hlocal
  let he := Poincare.auM (𝓡 (n + 1)) V
  let gV := gQ.atF Subtype.val he
  let b := eaF hc f hunit V hKV
  let A : V → aLt p hc := f ∘ Subtype.val
  have hA : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ A := hlocal.contMDiff.comp he.contMDiff
  have hb := (pkV hc hne hcover f hf hunit V hKV hlocal).1
  have hm (x : V) (a d : TangentSpace (𝓡 (n + 1)) x) :
      gV.inner x a d = (bXD hne hcover).inner (A x)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) A x a)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) A x d) := by
    rw [show A = f ∘ Subtype.val from rfl,
      mfderiv_comp x (hlocal.mdifferentiable (by simp) x.val) (he.mdifferentiable (by simp) x)]
    rfl
  have hAb : A ∘ b = b1Z hc := funext (fTR hc f hunit)
  intro z v w
  change (btO hcover).inner z v w = gV.inner (b z)
    (mfderiv (𝓡 n) (𝓡 (n + 1)) b z v) (mfderiv (𝓡 n) (𝓡 (n + 1)) b z w)
  rw [hm]
  have hd := mfderiv_comp z (hA.mdifferentiable (by simp) (b z)) (hb.mdifferentiable (by simp) z)
  rw [hAb] at hd
  have hdv (a : TangentSpace (𝓡 n) z) :
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) A (b z) (mfderiv (𝓡 n) (𝓡 (n + 1)) b z a) =
        mfderiv (𝓡 n) (𝓡 (n + 1)) (b1Z hc) z a :=
    (congrArg (fun L => L a) hd).symm
  rw [hdv, hdv]
  rw [show A (b z) = b1Z hc z from congrFun hAb z]
  exact wv4 hne hcover z v w
end Poincare.air.alU
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Set Filter TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.akq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qd M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qq M]
theorem zeo
    (S : akq 3 M)
    (hP : byO.{u}) (hM : ¬ CompactSpace M) :
    ¬ ∀ x : M, ∀ v : Qj (𝓡 3) x, v ≠ 0 →
      0 < S.connection.e4 x v v := by
  intro m5
  have hD := hP.curvature.acO 3 M S.metric S.connection
  obtain ⟨a₀, ha₀⟩ := S.j3K hD 1
  obtain ⟨a₁, ha₁⟩ := S.zep hP m5
  let a := max a₀ a₁
  have hQ (y : M) (hy : a < S.potential y) :
      1 < S.connection.aiZ S.potential y :=
    ha₀ y ((le_max_left _ _).trans hy.le)
  have hR (y : M) (hy : a < S.potential y) :
      S.connection.aF y < 1 :=
    ha₁ y ((le_max_right _ _).trans hy.le)
  have b1n := fun y hy => (hQ y hy).le
  obtain ⟨x, hx⟩ := S.zeq hM a
  obtain ⟨Φ, h0, hΦ, hadd, hs⟩ :=
    S.connection.zer S.complete S.a65
  let q : ℕ → M := fun k => Φ (k : ℝ) x
  have hstart : a < S.potential (Φ 0 x) := by rwa [h0]
  have alQ := S.zes b1n (hΦ x) hstart x
  obtain ⟨G⟩ := gMT S
  obtain ⟨L, hc⟩ := G.qif hP.curvature q
  obtain ⟨B⟩ := G.zet L hD x alQ hc
  let : Fact (Module.finrank ℝ (Qb ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun y (_ : y ∈ (⊤ : Opens L.f9.carrier)) =>
    RiemannianMetric.awM B.f2g y
  let := ahu B.a65
    (⊤ : Opens L.f9.carrier) hreg 2 0
  let := alx B.a65
    (⊤ : Opens L.f9.carrier) hreg 2 0
  let N := RiemannianMetric.aty B.potential
  let h := RiemannianMetric.arI B.a65
    (⊤ : Opens L.f9.carrier) hreg 0 (L.m4.metric 0)
  obtain ⟨hconn, hcompact, _, hunit, e, _, _, c3E, ⟨A⟩⟩ :=
    G.zeu L B hP hD x alQ hc
  let : Qq N := hconn
  let : CompactSpace N := hcompact
  have oW (k : ℕ) : A.level k = S.potential x +
      (L.subsequence (B.subsequence (k + A.offset)) : ℝ) :=
    S.mmG b1n h0 hΦ hx _
  have tW (k : ℕ) : a < A.level k := by
    rw [oW]
    exact hx.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hmono : Monotone A.level := by
    intro i j hij
    rw [oW, oW]
    have hij' : L.subsequence (B.subsequence (i + A.offset)) ≤
        L.subsequence (B.subsequence (j + A.offset)) :=
      L.ahP.monotone
        (B.ahP.monotone (Nat.add_le_add_right hij _))
    apply add_le_add le_rfl
    exact_mod_cast hij'
  have hcenter (i j : ℕ) (_hij : i ≤ j) :
      Φ (A.level j - A.level i) (A.center i) = A.center j :=
    S.zev b1n h0 hΦ hadd hx _ _
  have aeW := A.zew b1n (fun y hy => (hR y hy).le)
    h0 hΦ hadd hs c3E tW hmono hcenter
  exact h.zex A.metric hunit
    (A.zey hD hQ hR 0 (tW 0))
    (fun k => aeW (Nat.zero_le k)) A.qig
theorem zez
    (S : akq 3 M)
    (hP : byO.{u}) (hM : ¬ CompactSpace M) :
    ∃ (x : M) (v w : Qj (𝓡 3) x),
      S.metric.inner x v v = 1 ∧ S.metric.inner x w w = 1 ∧
      S.metric.inner x v w = 0 ∧ S.connection.jW x v w v w = 0 :=
  S.connection.zen
    (hP.curvature.acO 3 M S.metric S.connection)
    S.cUe (S.zeo hP hM)
end PoincareMT.akq
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
private theorem xG5
    {g0 : k5} {A eta r : ℝ}
    (jh : 0 < eta) (hr : 0 < r) (hA : r + 2 < A)
    (ahJ : g0.metric.ball 0 A ⊆ g0.metric.ball 0 (eta⁻¹ + 1)) :
    r < eta⁻¹ ∧ eta < 1 := by
  have hrad : 0 < r + 2 := by linarith
  obtain ⟨z, hz⟩ := exists_norm_eq cZ
    ((M36.bPU g0 (r + 2)).mpr hrad).le
  have heq : g0.metric.edist 0 z = ENNReal.ofReal (r + 2) := by
    rw [M36.cht, hz, M36.cS0]
  have hin : z ∈ g0.metric.ball 0 A := by
    change g0.metric.edist 0 z < _
    rw [heq]
    exact (ENNReal.ofReal_lt_ofReal_iff (hrad.trans hA)).mpr hA
  have hout := ahJ hin
  change g0.metric.edist 0 z < ENNReal.ofReal (eta⁻¹ + 1) at hout
  rw [heq] at hout
  have hrange : r + 2 < eta⁻¹ + 1 :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < eta⁻¹ + 1)).mp hout
  have hinv : 1 < eta⁻¹ := by linarith
  refine ⟨by linarith, ?_⟩
  have h := mul_lt_mul_of_pos_left hinv jh
  simpa only [mul_one, mul_inv_cancel₀ jh.ne'] using h
theorem pKP
    {F : kW.{u}} {t : ℝ} (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    {A r : ℝ} (initial : asT F t hT i A)
    (hr : 0 < r) (hA : r + 2 < A)
    {x : cZ} (hx : x ∈ F.n5.metric.ball 0 r)
    (kO : initial.chart x ∉ ((F.event t hT).caps i).carrier) :
    |(((F.event t hT).vP i).b9.dD
      (a0Y initial x)).2| < 4 * r := by
  let E := F.event t hT
  let N := (E.vP i).b9
  let R := E.ah7 i
  let y := a0Y initial x
  have hxA : x ∈ F.n5.metric.ball 0 A :=
    hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hA]))
  have hret := eU7 hT i initial hxA kO
  have hy : y ∈ N.region (-N.epsilon⁻¹) 0 := hret.2.2
  obtain ⟨eta, jh, Q, _hdelta, ahJ, ace⟩ := initial.fk7
  obtain ⟨boA, ial⟩ := xG5 jh hr hA ahJ
  have pLn := xG6 Q ial.le boA.le hx
  have hpre : E.abT.inverse (initial.chart x) ∈ E.aBF :=
    E.bjp (interior_subset hret.2.1)
  have abE : E.aaA.inverse y = E.abT.inverse (initial.chart x) :=
    E.aaA.tA hpre
  have hpoint : E.abT.map (E.aaA.inverse y) = initial.chart x := by
    rw [abE]
    exact E.abT.z7 (interior_subset hret.1)
  have xG7 : Q.map x = R.collapse y := by
    apply E.cJq i
    calc
      E.atJ i (Q.map x) = initial.chart x := (ace x hxA).symm
      _ = E.abT.map (E.aaA.inverse y) := hpoint.symm
      _ = E.atJ i (R.collapse y) := (E.cJr i y hy).symm
  rw [xG7] at pLn
  have ju := (xEs R hy).trans_lt pLn
  have hreal : N.scale / 2 * |(N.dD y).2| < 2 * N.scale * r :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos (mul_pos (by norm_num) N.iO) hr)).mp ju
  change |(N.dD y).2| < 4 * r
  nlinarith only [hreal, N.iO]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT.je
open Proofs.wI
theorem pJc
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6}
    {S : anL F.n5} {A eta Lambda : ℝ}
    {J : Set ℝ} {V : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J V)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hzero : (0 : ℝ) ∈ J) (hbase : ∀ y ∈ V, HEq (e.forward 0 hzero y) y)
    (jh : 0 < eta) (auU : eta ≤ 1 / 1000) (aA9 : 0 < Lambda)
    (aed : 1 ≤ (1 - ((F.event t hT).vP i).b9.epsilon) * Lambda ^ 2)
    {U : Set cZ} (hU : IsOpen U)
    (hsource : U ⊆ F.n5.metric.ball 0 A)
    (kO : ∀ x ∈ U, initial.chart x ∉ ((F.event t hT).caps i).carrier)
    {p : ℝ → cZ}
    (hp : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 p (Icc 0 1))
    (himage : MapsTo p (Icc (0 : ℝ) 1) U) :
    edist
        (((((F.event t hT).vP i).b9.dD
          (a0Y initial (p 0))).2))
        (((((F.event t hT).vP i).b9.dD
          (a0Y initial (p 1))).2)) ≤
      ENNReal.ofReal ((101 / 100 : ℝ) * Lambda) *
        F.n5.metric.pathELength p 0 1 := by
  let old := ((F.event t hT).vP i).b9
  let f : cZ → ℝ := fun z => (old.dD
    (a0Y initial z)).2
  have hf (z : cZ) (hz : z ∈ U) :
      Qp (𝓡 3) (𝓘(ℝ, ℝ)) 1 f z := by
    obtain ⟨hmap, _, abH⟩ := lYa initial hsource kO
    have hzf := abH hz
    have jU := old.afX (a0Y initial z) hzf.1
    have aEP := (hmap z hz).contMDiffAt (hU.mem_nhds hz)
    exact ((jU.contMDiffAt (old.rO.mem_nhds hzf.1)).snd.comp z
      aEP).of_le (by simp)
  let : Bundle.RiemannianBundle
      (Qj (𝓡 3) : cZ → Type _) :=
    ⟨F.n5.metric.toRiemannianMetric⟩
  have hnorm (z : cZ) (w : Qj (𝓡 3) z) :
      ‖w‖ = F.n5.metric.cV z w := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  let K : ℝ≥0 := Real.toNNReal ((101 / 100 : ℝ) * Lambda)
  have hK (z : cZ) (hz : z ∈ U) :
      ‖mvfderiv (𝓡 3) f z‖ₑ ≤
        ENNReal.ofReal ((101 / 100 : ℝ) * Lambda) := by
    apply ContinuousLinearMap.opENorm_le_bound
    intro w
    have hder := xym e initial comparison hzero hbase
      jh auU aA9 aed hU hsource kO hz w
    have hb := ENNReal.ofReal_le_ofReal hder
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (101 / 100 : ℝ) * Lambda)] at hb
    simpa only [← ofReal_norm, hnorm, Real.norm_eq_abs] using hb
  exact Poincare.eKT
    (M := cZ) (E := Qb ℝ (Fin 3)) (F := ℝ)
    (I := 𝓡 3) (s := U) (f := f) (K := K)
    hf (fun z hz => by exact hK z hz) hp himage
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
theorem xET
    {F : kW.{u}} {T : ℝ} (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
    {A : ℝ} (initial : asT F T hT i A)
    {x : cZ} (hx : x ∈ F.n5.metric.ball 0 A)
    (kO : initial.chart x ∉ ((F.event T hT).caps i).carrier) :
    (F.metric T).edist ((F.event T hT).caps i).tip (initial.chart x) ≤
      ENNReal.ofReal (F.parameters.h T * (F.n5.s9.radius + 5 +
        Real.sqrt (1 + ((F.event T hT).vP i).b9.epsilon) *
          |(((F.event T hT).vP i).b9.dD
            (a0Y initial x)).2|)) := by
  let E := F.event T hT
  let N := (E.vP i).b9
  let R := E.ah7 i
  let y := a0Y initial x
  let y0 := N.cO ((N.dD y).1, 0)
  have hret := eU7 hT i initial hx kO
  have hy : y ∈ N.region (-N.epsilon⁻¹) 0 := hret.2.2
  have hpre : E.abT.inverse (initial.chart x) ∈ E.aBF :=
    E.bjp (interior_subset hret.2.1)
  have abE : E.aaA.inverse y = E.abT.inverse (initial.chart x) :=
    E.aaA.tA hpre
  have hpoint : E.atJ i (R.collapse y) = initial.chart x := by
    rw [E.cJr i y hy, abE]
    exact E.abT.z7 (interior_subset hret.1)
  have mJ := xyO R (N.dD y).1 hy.2
  change R.metric.edist (R.collapse (N.cO (N.dD y)))
    (R.collapse y0) ≤ ENNReal.ofReal
      (N.scale * Real.sqrt (1 + N.epsilon) * |(N.dD y).2|) at mJ
  rw [M36.bk7 N hy.1] at mJ
  have aar := R.metric.bSm (F.metric T)
    ((E.bJh i).of_le (by simp)) (by norm_num : (0 : ℝ) < 1)
    (fun p w => by simpa only [one_pow, one_mul] using (E.chj i p w w).le)
    (R.collapse y) (R.collapse y0)
  simp only [ENNReal.ofReal_one, one_mul] at aar
  rw [hpoint] at aar
  have abf := aar.trans mJ
  have agO : y0 ∈ N.lK := by
    rw [N.amF]
    exact ⟨((N.dD y).1, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have cW : R.collapse y0 ∈ frontier (R.at6 ''
      F.n5.metric.ball 0 (F.n5.s9.radius + 4)) := by
    rw [← R.bTK]
    exact mem_image_of_mem R.collapse agO
  have hcap : E.atJ i (R.collapse y0) ∈ (E.caps i).carrier := by
    rw [← E.b6F i]
    exact mem_image_of_mem (E.atJ i) (frontier_subset_closure cW)
  have o9 := (E.caps i).bTI hcap
  have jg : N.scale = F.parameters.h T := E.chg i
  have hh : 0 < F.parameters.h T := jg ▸ N.iO
  rw [jg] at abf
  let : Bundle.RiemannianBundle (Qj (𝓡 3) : (F.slice T).carrier → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have ano : (F.metric T).edist (E.atJ i (R.collapse y0)) (initial.chart x) =
      (F.metric T).edist (initial.chart x) (E.atJ i (R.collapse y0)) :=
    Manifold.riemannianEDist_comm
  calc
    (F.metric T).edist (E.caps i).tip (initial.chart x) ≤
        (F.metric T).edist (E.caps i).tip (E.atJ i (R.collapse y0)) +
          (F.metric T).edist (E.atJ i (R.collapse y0)) (initial.chart x) :=
      Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal (F.parameters.h T * (F.n5.s9.radius + 5)) +
        ENNReal.ofReal (F.parameters.h T * Real.sqrt (1 + N.epsilon) *
          |(N.dD y).2|) := by
      rw [ano]
      exact add_le_add o9 abf
    _ = _ := by
      rw [← ENNReal.ofReal_add
        (mul_nonneg hh.le (by linarith [F.n5.s9.radius_pos]))
        (mul_nonneg (mul_nonneg hh.le (Real.sqrt_nonneg _)) (abs_nonneg _))]
      congr 1
      ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open Proofs.je
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem pJ2
    {F : kW.{u}} {T : ℝ} (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
    {x : (F.event T hT).terminal.carrier}
    (hx : x ∈ ((F.event T hT).vP i).b9.region
      (-((F.event T hT).vP i).b9.epsilon⁻¹) 0)
    (v w : TangentSpace (𝓡 3) x) :
    let top := (F.event T hT).abT.map ∘ (F.event T hT).aaA.inverse
    (F.metric T).inner (top x)
      (mfderiv (𝓡 3) (𝓡 3) top x v) (mfderiv (𝓡 3) (𝓡 3) top x w) =
        (F.event T hT).ani.inner x v w := by
  let event := F.event T hT
  have hpre := iwi hT i hx
  have hreg := event.bjp (interior_subset hpre)
  have hinv := (event.aaA.yF.contMDiffAt
    (by simp : (univ : Set event.terminal.carrier) ∈ 𝓝 x)).mdifferentiableAt (by simp)
  have hret := (event.abT.agA.contMDiffAt
    (mem_interior_iff_mem_nhds.mp hpre)).mdifferentiableAt (by simp)
  have hlim := (event.aaA.agA.contMDiffAt
    (event.aBF_open.mem_nhds hreg)).mdifferentiableAt (by simp)
  have heq : event.aaA.map ∘ event.aaA.inverse =ᶠ[𝓝 x] id :=
    Filter.Eventually.of_forall (fun y => event.aaA.z7 (mem_univ y))
  have hderiv := (mfderiv_comp x hlim hinv).symm.trans heq.mfderiv_eq
  have hv := congrArg (fun L => L v) hderiv
  have hw := congrArg (fun L => L w) hderiv
  simp only [mfderiv_id] at hv hw
  change mfderiv (𝓡 3) (𝓡 3) event.aaA.map (event.aaA.inverse x)
    (mfderiv (𝓡 3) (𝓡 3) event.aaA.inverse x v) = v at hv
  change mfderiv (𝓡 3) (𝓡 3) event.aaA.map (event.aaA.inverse x)
    (mfderiv (𝓡 3) (𝓡 3) event.aaA.inverse x w) = w at hw
  have hm := event.bTJ (event.aaA.inverse x) (interior_subset hpre)
    (mfderiv (𝓡 3) (𝓡 3) event.aaA.inverse x v)
    (mfderiv (𝓡 3) (𝓡 3) event.aaA.inverse x w)
  rw [hv, hw] at hm
  rw [event.aaA.z7 (mem_univ x)] at hm
  change (F.metric T).inner _ (mfderiv (𝓡 3) (𝓡 3)
    (event.abT.map ∘ event.aaA.inverse) x v)
    (mfderiv (𝓡 3) (𝓡 3) (event.abT.map ∘ event.aaA.inverse) x w) = _
  rw [mfderiv_comp x hret hinv]
  exact hm
theorem pJ3
    {F : kW.{u}} {T q : ℝ} (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
    {I : Set ℝ} {V : Set (F.event T hT).terminal.carrier}
    (e : rJ F (F.event T hT).terminal T q I V)
    (hzero : (0 : ℝ) ∈ I)
    (hmap : ∀ x, HEq (e.forward 0 hzero x)
      ((F.event T hT).abT.map ((F.event T hT).aaA.inverse x)))
    {x : (F.event T hT).terminal.carrier}
    (hx : x ∈ ((F.event T hT).vP i).b9.region
      (-((F.event T hT).vP i).b9.epsilon⁻¹) 0)
    (v w : Qj (𝓡 3) x) :
    e.abL 0 hzero x v w = q * (F.event T hT).ani.inner x v w := by
  let top := (F.event T hT).abT.map ∘ (F.event T hT).aaA.inverse
  have aUT : (⟨T + 0 / q, e.forward 0 hzero⟩ :
      (t : ℝ) × ((F.event T hT).terminal.carrier → (F.slice t).carrier)) = ⟨T, top⟩ := by
    apply Sigma.ext (by simp only [zero_div, add_zero])
    apply Function.hfunext rfl
    intro y z hyz
    cases hyz
    exact hmap y
  have yA := congrArg
    (fun p : (t : ℝ) × ((F.event T hT).terminal.carrier → (F.slice t).carrier) =>
      q * (F.metric p.1).inner (p.2 x)
        (mfderiv (𝓡 3) (𝓡 3) p.2 x v) (mfderiv (𝓡 3) (𝓡 3) p.2 x w)) aUT
  exact yA.trans (congrArg (q * ·) (pJ2 hT i hx v w))
private theorem pJ4
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I J : Set ℝ} {U V : Set C.carrier}
    (e : rJ F C origin scale I U)
    (f : rJ F C origin scale J V) (hU : IsOpen U)
    {s : ℝ} (hs : s ∈ I) (ht : s ∈ J)
    (hmap : EqOn (e.forward s hs) (f.forward s ht) U)
    {x : C.carrier} (hx : x ∈ U) (v w : Qj (𝓡 3) x) :
    e.abL s hs x v w = f.abL s ht x v w := by
  have heq : e.forward s hs =ᶠ[𝓝 x] f.forward s ht := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hmap hy
  simp only [rJ.abL, heq.mfderiv_eq]
  exact congrArg (fun y : (F.slice (origin + s / scale)).carrier =>
    scale * (F.metric (origin + s / scale)).inner y
      (mfderiv (𝓡 3) (𝓡 3) (f.forward s ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (f.forward s ht) x w)) (hmap hx)
theorem xCy
    {F : kW.{u}} {T left : ℝ} (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
    (old : bPS F T hT i)
    {U V : Set (F.event T hT).terminal.carrier}
    (D : rJ F (F.event T hT).terminal T
      (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) (Icc left (-1 / 2)) U)
    (e : rJ F (F.event T hT).terminal T
      (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) (Icc left 0) V)
    (hV : IsOpen V)
    (abH : V ⊆ ((F.event T hT).vP i).b9.region
      (-((F.event T hT).vP i).b9.epsilon⁻¹) 0)
    (aya : ∀ s (hs : s ∈ Icc left (-1 / 2)) (hs' : s ∈ Icc left 0),
      ∀ x ∈ V, e.forward s hs' x = D.forward s hs x)
    (hold : ∀ s (hs : s ∈ Ioo (-1 : ℝ) 0) (hs' : s ∈ Icc left 0),
      ∀ x ∈ V, e.forward s hs' x = old.cylinder.forward s hs x)
    (hzero : ∀ hs x, HEq (e.forward 0 hs x)
      ((F.event T hT).abT.map ((F.event T hT).aaA.inverse x)))
    (s : ℝ) (hs : s ∈ Icc left 0) (z : e8)
    (hz : ((F.event T hT).vP i).b9.cO z ∈ V)
    (v w : aiK z) :
    dE9 old D s z v w =
      azP e ((F.event T hT).vP i).b9.cO s z v w := by
  let N := ((F.event T hT).vP i).b9
  by_cases hp : s ≤ -1
  · have hsD : s ∈ Icc left (-1 / 2) := ⟨hs.1, by linarith only [hp]⟩
    have hm := pJ4 e D hV hs hsD (aya s hsD hs) hz
      (mfderiv Ic (𝓡 3) N.cO z v) (mfderiv Ic (𝓡 3) N.cO z w)
    simpa only [dE9, if_pos hp, azP,
      dif_pos hsD, dif_pos hs, rJ.abL, N] using hm.symm
  · by_cases hs0 : s = 0
    · subst s
      have hm := pJ3 hT i e hs (hzero hs) (abH hz)
        (mfderiv Ic (𝓡 3) N.cO z v) (mfderiv Ic (𝓡 3) N.cO z w)
      simpa only [dE9, if_neg hp, if_true, oP,
        azP, dif_pos hs, rJ.abL, N] using hm.symm
    · have cva : s ∈ Ioo (-1 : ℝ) 0 := ⟨lt_of_not_ge hp, lt_of_le_of_ne hs.2 hs0⟩
      have hm := pJ4 e old.cylinder hV hs cva
        (hold s cva hs) hz (mfderiv Ic (𝓡 3) N.cO z v)
        (mfderiv Ic (𝓡 3) N.cO z w)
      simpa only [dE9, if_neg hp, if_neg hs0, azP,
        dif_pos cva, dif_pos hs, rJ.abL, N] using hm.symm
theorem xCz
    {F : kW.{u}} {C : l5.{u}}
    {g : RiemannianMetric 3 C.carrier} (N : d9 g)
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale I U)
    (lambda c s : ℝ) (hs : s ∈ I) {z : e8}
    (hz : lambda * z.2 + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v w : aiK z) :
    azP e (N.cO ∘ ayO lambda c) s z v w =
      awJ lambda c (azP e N.cO s) z v w := by
  have hN := (N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show ayO lambda c z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from
        ⟨mem_univ _, hz⟩))).mdifferentiableAt (by simp)
  have hA : MDifferentiableAt Ic Ic (ayO lambda c) z :=
    (eUV lambda c).contMDiffAt.mdifferentiableAt (by simp)
  simp only [azP, dif_pos hs, awJ,
    mfderiv_comp z hN hA, ContinuousLinearMap.comp_apply,
    ivT, Function.comp_apply]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter Poincare.Gluing
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance affK :
    NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance affL :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance affM :
    NormedAddCommGroup Bilin := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance affN :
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
private local instance affO : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance affP : Qc E G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance affQ : Qg (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
local notation "U" => (fun j : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space j) (G.exhaustion.ak0 j))
theorem xNN
    (d K : ℕ → ℝ) (hd : ∀ j, 0 < d j)
    (hc : ∀ j, -H.toReal + d j / 4 ∈ acV H)
    (A : ∀ j, ℕ → bY 3 (U j) (Icc (-(H.toReal + d j / 2)) 0))
    (adD :
      let seq := aDa F W history zG ajo
        ajD al4 alf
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
              (∀ s ∈ Icc (-(H.toReal + d j / 2)) 0, ∀ x : U j,
                |((A j k).connection s).iQ x| ≤ K j) ∧
              (∀ s (hs : s ∈ Icc (-(H.toReal + d j / 2)) 0) (x : U j),
                ∀ v w : TangentSpace (𝓡 3) x,
                  ((A j k).metric s).inner x v w = e.abL s
                    ⟨hb.le.trans hs.1, hs.2⟩ x.val
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x w)) ∧
              ∀ s (_hs : s ∈ Icc (-(H.toReal + d j / 2)) 0)
                (hs' : s ∈ Icc (-G.exhaustion.time k) 0) (x : U j),
                ∀ v w : TangentSpace (𝓡 3) x,
                  ((A j k).metric s).inner x v w = (G.embedding k).abL s hs' x.val
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x w))
    (j N : ℕ → ℕ) (R ρ : ∀ m, Fin (N m + 1) → ℝ)
    (hρ : ∀ m i, 0 < ρ m i) (hρR : ∀ m i, ρ m i < R m i)
    (Φ : ∀ m, Fin (N m + 1) → PartialDiffeomorph (𝓡 3) (𝓡 3) E (U (j m)) ∞)
    (hsource : ∀ m i, (Φ m i).source = Metric.ball 0 (R m i))
    (hcover : ∀ m, closure (G.exhaustion.space m) ⊆
      ⋃ i, (fun z : E => (Φ m i z).val) '' Metric.ball 0 (ρ m i))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (B : ∀ m, Fin (N m + 1) → ℝ × E → Bilin)
    (hB : ∀ m i, ContDiffOn ℝ ∞ (B m i)
      (Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i)))
    (qO : ∀ m i r C, IsCompact C →
      C ⊆ Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i) →
        TendstoUniformlyOn (fun k => iteratedFDeriv ℝ r (fun p : ℝ × E =>
          ((A (j m) (σ k)).metric (p.1 + (-H.toReal + d (j m) / 4))).c7
            (Φ m i) p.2)) (iteratedFDeriv ℝ r (B m i)) atTop C)
    (hpoint : ∀ m i p,
      p ∈ Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i) →
        Tendsto (fun k =>
          ((A (j m) (σ k)).metric (p.1 + (-H.toReal + d (j m) / 4))).c7
            (Φ m i) p.2) atTop (𝓝 (B m i p)))
    (hsymm : ∀ m i p,
      p ∈ Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i) →
        ∀ v w, B m i p v w = B m i p w v)
    (jG : ∀ m i, ∃ a : ℝ, 0 < a ∧
      ∀ p ∈ Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i),
        ∀ v : E, a * ‖v‖ ^ 2 ≤ B m i p v v) :
    let Wb := fun p : Σ m, Fin (N m + 1) => Metric.ball (0 : E) (ρ p.1 p.2)
    let hWb : ∀ p, IsOpen (Wb p) := fun _ => Metric.isOpen_ball
    letI : ∀ p, Nonempty (Piece Wb p) := fun p => ⟨⟨0, Metric.mem_ball_self (hρ p.1 p.2)⟩⟩
    letI : ∀ p, ChartedSpace E (Piece Wb p) :=
      fun p => (hWb p).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ p, IsManifold (𝓡 3) ∞ (Piece Wb p) :=
      fun p => (hWb p).isOpenEmbedding_subtypeVal.isManifold_singleton
    let q : ∀ m i, Piece Wb ⟨m, i⟩ → G.limit.rS.carrier :=
      fun m i x => (Φ m i x).val
    ∃ Fc : ∀ m i, bY 3 (Piece Wb ⟨m, i⟩)
        (Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4)),
      ∃ Ag : ∀ m, bY 3 (U m)
          (Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4)),
        (∀ m, -H.toReal ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4)) ∧
        (∀ m t, t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4) →
          ∀ i (x : Piece Wb ⟨m, i⟩) (v w : E),
            ((Fc m i).metric t).inner x v w =
              B m i (t - (-H.toReal + d (j m) / 4), x) v w) ∧
        (∀ m t, t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4) →
          ∀ i (x : Piece Wb ⟨m, i⟩) (hx : q m i x ∈ U m) (v w : E),
            ((Fc m i).metric t).inner x v w = ((Ag m).metric t).inner ⟨q m i x, hx⟩
              (mfderiv (𝓡 3) (𝓡 3) (q m i) x v)
              (mfderiv (𝓡 3) (𝓡 3) (q m i) x w)) ∧
        (∀ m t, t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4) →
          t ∈ acV H → ∀ (x : U m) (v w : E),
            ((Ag m).metric t).inner x v w = (G.limit.flow.metric t).inner x.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x w)) ∧
        ∀ m n t,
          t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4) →
          t ∈ Ioo (-H.toReal - d (j n) / 8) (-H.toReal + d (j n) / 4) →
          ∀ (y : G.limit.rS.carrier) (hym : y ∈ U m) (hyn : y ∈ U n) (v w : E),
            ((Ag m).metric t).inner ⟨y, hym⟩ v w =
              ((Ag n).metric t).inner ⟨y, hyn⟩ v w := by
  classical
  let Wb := fun p : Σ m, Fin (N m + 1) => Metric.ball (0 : E) (ρ p.1 p.2)
  let hWb : ∀ p, IsOpen (Wb p) := fun _ => Metric.isOpen_ball
  let : ∀ p, Nonempty (Piece Wb p) := fun p => ⟨⟨0, Metric.mem_ball_self (hρ p.1 p.2)⟩⟩
  let : ∀ p, ChartedSpace E (Piece Wb p) :=
    fun p => (hWb p).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ p, IsManifold (𝓡 3) ∞ (Piece Wb p) :=
    fun p => (hWb p).isOpenEmbedding_subtypeVal.isManifold_singleton
  let q : ∀ m i, Piece Wb ⟨m, i⟩ → G.limit.rS.carrier :=
    fun m i x => (Φ m i x).val
  change ∃ Fc, ∃ Ag, _
  have htime (m : ℕ) {t : ℝ}
      (ht : t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4)) :
      t ∈ Icc (-(H.toReal + d (j m) / 2)) 0 := by
    constructor
    · linarith [ht.1, hd (j m)]
    · exact ht.2.le.trans (hc (j m)).1
  have hcv (m : ℕ) (i : Fin (N m + 1)) {t : ℝ}
      (ht : t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4))
      (z : E) (hz : z ∈ Metric.ball 0 (ρ m i)) (v w : E) :
      Tendsto (fun k => ((A (j m) (σ k)).metric t).c7 (Φ m i) z v w)
        atTop (𝓝 (B m i (t - (-H.toReal + d (j m) / 4), z) v w)) := by
    have hp : (t - (-H.toReal + d (j m) / 4), z) ∈
        Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i) := by
      refine ⟨⟨?_, ?_⟩, hz⟩ <;> linarith [ht.1, ht.2]
    have h := ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.tendsto _).comp
        (hpoint m i _ hp))
    simpa only [sub_add_cancel, Function.comp_def, ContinuousLinearMap.apply_apply] using h
  have hpair (m n : ℕ) (t : ℝ)
      (htm : t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4))
      (htn : t ∈ Ioo (-H.toReal - d (j n) / 8) (-H.toReal + d (j n) / 4))
      (i : Fin (N m + 1)) (l : Fin (N n + 1))
      (x : Piece Wb ⟨m, i⟩) (y : Piece Wb ⟨n, l⟩)
      (hxy : (Φ m i x).val = (Φ n l y).val) (a b c e : E)
      (ha : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j m) → G.limit.rS.carrier)
          (Φ m i x) (mfderiv (𝓡 3) (𝓡 3) (Φ m i) (x : E) a) =
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j n) → G.limit.rS.carrier)
          (Φ n l y) (mfderiv (𝓡 3) (𝓡 3) (Φ n l) (y : E) c))
      (hb : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j m) → G.limit.rS.carrier)
          (Φ m i x) (mfderiv (𝓡 3) (𝓡 3) (Φ m i) (x : E) b) =
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j n) → G.limit.rS.carrier)
          (Φ n l y) (mfderiv (𝓡 3) (𝓡 3) (Φ n l) (y : E) e)) :
      B m i (t - (-H.toReal + d (j m) / 4), x) a b =
        B n l (t - (-H.toReal + d (j n) / 4), y) c e := by
    exact xNO F W history zG ajo ajD
      al4 alf G d K hc A adD σ hσ (j m) (j n) (htime m htm) (htime n htn)
      (Φ m i) (Φ n l) x y hxy a b c e ha hb _ _
      (hcv m i htm x x.property) (hcv n l htn y y.property)
  have abp (m : ℕ) (i : Fin (N m + 1)) :
      ∃ Fc : bY 3 (Piece Wb ⟨m, i⟩)
          (Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4)),
        -H.toReal ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4) ∧
        ∀ t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4),
          ∀ (x : Piece Wb ⟨m, i⟩) (v w : E),
            (Fc.metric t).inner x v w = B m i (t - (-H.toReal + d (j m) / 4), x) v w := by
    obtain ⟨a, ha, hl⟩ := jG m i
    exact xNP (hd (j m)) (hc (j m)).1 (hρ m i) (hρR m i) ha
      (fun k => A (j m) (σ k)) (Φ m i) (hsource m i) (B m i) (hB m i)
      (hsymm m i) hl (qO m i)
  choose Fc hT hcoeff using abp
  have chL (m : ℕ) : ∃ Ag : bY 3 (U m)
        (Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4)),
      -H.toReal ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4) ∧
      (∀ t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4),
        ∀ i (x : Piece Wb ⟨m, i⟩) (hx : q m i x ∈ U m) (v w : E),
          ((Fc m i).metric t).inner x v w = (Ag.metric t).inner ⟨q m i x, hx⟩
            (mfderiv (𝓡 3) (𝓡 3) (q m i) x v) (mfderiv (𝓡 3) (𝓡 3) (q m i) x w)) ∧
      ∀ t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4),
        t ∈ acV H → ∀ (x : U m) (v w : E),
          (Ag.metric t).inner x v w = (G.limit.flow.metric t).inner x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x w) := by
    apply xNQ G m (j m) (N m) (d (j m))
      (hd (j m)) (R m) (ρ m) (hρ m) (hρR m) (Φ m) (hsource m) (hcover m) (B m)
      (Fc m) (fun t ht i => hcoeff m i t ht)
    · intro t ht i l x y hxy a b c e ha hb
      exact hpair m m t ht ht i l x y hxy a b c e ha hb
    · intro t ht cTs i x
      exact xNR F W history zG ajo ajD
        al4 alf G d K A adD σ hσ (j m) cTs (htime m ht)
        (Φ m i) x _ (hcv m i ht x x.property)
  choose Ag aLS yA hold using chL
  refine ⟨Fc, Ag, aLS, (fun m t ht i => hcoeff m i t ht), yA, hold, ?_⟩
  intro m n t htm htn y hym hyn v w
  have hsub (r : ℕ) (i : Fin (N r + 1)) : Wb ⟨r, i⟩ ⊆ (Φ r i).source := by
    rw [hsource r i]
    exact Metric.ball_subset_ball (hρR r i).le
  obtain ⟨hqm, hdm, _him⟩ := gIA (fun _ => U (j m))
    (fun i => Wb ⟨m, i⟩) (fun i => hWb ⟨m, i⟩) (Φ m) (hsub m)
  obtain ⟨hqn, hdn, _hin⟩ := gIA (fun _ => U (j n))
    (fun i => Wb ⟨n, i⟩) (fun i => hWb ⟨n, i⟩) (Φ n) (hsub n)
  have pN1 (r : ℕ) : ∀ z ∈ U r, ∃ i x, q r i x = z := by
    intro z hz
    obtain ⟨i, x, hx, heq⟩ := mem_iUnion.mp (hcover r (subset_closure hz))
    exact ⟨i, ⟨x, hx⟩, heq⟩
  apply xNS (U m) (U n) (q m) (q n)
    hqm hqn (pN1 m) (pN1 n)
    (fun i => (Fc m i).metric t) (fun i => (Fc n i).metric t)
    ((Ag m).metric t) ((Ag n).metric t) (yA m t htm) (yA n t htn) ?_
    y hym hyn v w
  intro i l x z hxz a b c e ha hb
  rw [hcoeff m i t htm, hcoeff n l t htn]
  apply hpair m n t htm htn i l x z hxz a b c e
  · exact (hdm i x a).symm.trans (ha.trans (hdn l z c))
  · exact (hdm i x b).symm.trans (hb.trans (hdn l z e))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Poincare.Gluing
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {S : aew.{u}} {H : ℝ≥0∞}
  (G : ab9 S (acV H))
private local instance afhH :
    Qa G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance afhI :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afhJ :
    Qg (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
local notation "U" => (fun m : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space m) (G.exhaustion.ak0 m))
theorem xON (d : ℕ → ℝ) (hd : ∀ m, 0 < d m)
    (A : ∀ m, bY 3 (U m) (Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4)))
    (lV : ∀ m n (y : G.limit.rS.carrier)
      (hym : y ∈ U m) (hyn : y ∈ U n) (v w : E),
        ((A m).metric (-H.toReal)).inner ⟨y, hym⟩ v w =
          ((A n).metric (-H.toReal)).inner ⟨y, hyn⟩ v w) :
    (∀ m, -H.toReal ∈ Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4)) ∧
      ∃ gE : RiemannianMetric 3 G.limit.rS.carrier,
        ∃ _DE : aO gE,
          ∀ m (x : U m) (v w : E), ((A m).metric (-H.toReal)).inner x v w =
            gE.inner x.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x w) := by
  classical
  have ht0 (m : ℕ) : -H.toReal ∈
      Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4) :=
    ⟨by linarith [hd m], by linarith [hd m]⟩
  let q : ∀ m, U m → G.limit.rS.carrier := fun _ => Subtype.val
  have hq (m : ℕ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (q m) :=
    Poincare.auM (𝓡 3) (U m)
  have hcover : ∀ y, ∃ m x, q m x = y := by
    intro y
    have hy : y ∈ ⋃ m, G.exhaustion.space m := by
      rw [G.exhaustion.bDj]
      exact mem_univ y
    obtain ⟨m, hm⟩ := mem_iUnion.mp hy
    exact ⟨m, ⟨y, hm⟩, rfl⟩
  have hpair : ∀ m n (x : U m) (y : U n), q m x = q n y → ∀ a b c e : E,
      mfderiv (𝓡 3) (𝓡 3) (q m) x a = mfderiv (𝓡 3) (𝓡 3) (q n) y c →
      mfderiv (𝓡 3) (𝓡 3) (q m) x b = mfderiv (𝓡 3) (𝓡 3) (q n) y e →
      ((A m).metric (-H.toReal)).inner x a b = ((A n).metric (-H.toReal)).inner y c e := by
    intro m n x y hxy a b c e ha hb
    have ha' : a = c := by
      simpa only [q,
        Poincare.Geometry.Manifold.ahV.bVA] using ha
    have hb' : b = e := by
      simpa only [q,
        Poincare.Geometry.Manifold.ahV.bVA] using hb
    have hyn : x.val ∈ U n := (congrArg (fun z => z ∈ U n) hxy).mpr y.property
    have hy : (⟨x.val, hyn⟩ : U n) = y := Subtype.ext hxy
    have h := lV m n x.val x.property hyn a b
    rw [hy] at h
    exact h.trans (congrArg₂ (fun v w : E => ((A n).metric (-H.toReal)).inner y v w) ha' hb')
  obtain ⟨gE, yA, _huniq⟩ := eoe
    (fun m => (A m).metric (-H.toReal)) q hq hcover hpair
  let DE : aO gE := gE.eJE
    (fun m => (A m).metric (-H.toReal)) (fun m => (A m).connection (-H.toReal)) q
    (fun m => (hq m).contMDiff)
    (fun m x => ⟨(hq m x).mfderivToContinuousLinearEquiv (by simp), rfl⟩) yA hcover
  exact ⟨ht0, gE, DE, yA⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter Poincare.Gluing
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afhK :
    NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afhL :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afhM :
    NormedAddCommGroup Bilin := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afhN :
    NormedSpace ℝ Bilin := ContinuousLinearMap.toNormedSpace
theorem xO9
    {N : ℕ} {P : Fin (N + 1) → Type*} {M : Type*}
    [∀ i, Qa (P i)] [Qa M]
    [∀ i, Qc E (P i)] [Qc E M]
    [∀ i, Qg (𝓡 3) ∞ (P i)] [Qg (𝓡 3) ∞ M]
    {T d : ℝ} (hd : 0 < d)
    (F : ∀ i, bY 3 (P i) (Ioo (-T - d / 8) (-T + d / 4)))
    (q : ∀ i, P i → M) (hq : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (q i))
    (U : TopologicalSpace.Opens M) (hcover : ∀ y ∈ U, ∃ i x, q i x = y)
    (A : bY 3 U (Ioo (-T - d / 8) (-T + d / 4)))
    (yA : ∀ t ∈ Ioo (-T - d / 8) (-T + d / 4),
      ∀ i (x : P i) (hx : q i x ∈ U) (v w : Qj (𝓡 3) x),
        ((F i).metric t).inner x v w = (A.metric t).inner ⟨q i x, hx⟩
          (mfderiv (𝓡 3) (𝓡 3) (q i) x v) (mfderiv (𝓡 3) (𝓡 3) (q i) x w))
    (yZ : ∀ i t, t ∈ Ioo (-T - d / 8) (-T + d / 4) → ∀ x,
      ((F i).connection t).aaO x) :
    ∃ L : bY 3 U (Icc (-(d / 32)) 0),
      (∀ s, L.metric s = A.metric (s - T)) ∧
      ∀ s ∈ Icc (-(d / 32)) 0, ∀ x,
        (L.connection s).aaO x := by
  classical
  have pOi : (fun s : ℝ => s + -T) '' Icc (-(d / 16)) 0 ⊆
      Ioo (-T - d / 8) (-T + d / 4) := by
    rintro _ ⟨s, hs, rfl⟩
    constructor <;> linarith [hs.1, hs.2]
  have xPa : (Icc (-(d / 16)) (0 : ℝ)).Nontrivial :=
    ⟨-(d / 16), ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩, by linarith⟩
  let Fc := fun i => (F i).translate (-T) pOi ordConnected_Icc xPa
  have hmap : (fun s : ℝ => s + -T) '' Icc (-(d / 32)) 0 ⊆
      Ioo (-T - d / 8) (-T + d / 4) := by
    rintro _ ⟨s, hs, rfl⟩
    constructor <;> linarith [hs.1, hs.2]
  have hne : (Icc (-(d / 32)) (0 : ℝ)).Nontrivial :=
    ⟨-(d / 32), ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩, by linarith⟩
  let L := A.translate (-T) hmap ordConnected_Icc hne
  refine ⟨L, fun s => ?_, ?_⟩
  · rfl
  · apply pGg (fun _ => d / 16) Fc q hq U Finset.univ
      (fun y hy => by
        obtain ⟨i, x, hx⟩ := hcover y hy
        exact ⟨i, Finset.mem_univ i, x, hx⟩)
      (fun _ _ => by linarith) L
    · intro s hs i _hsi x hx v w
      exact yA (s + -T) (hmap ⟨s, hs, rfl⟩) i x hx v w
    · intro i s hs x
      exact yZ i (s + -T) (pOi ⟨s, hs, rfl⟩) x
variable {S : aew.{u}} {H : ℝ≥0∞}
  (G : ab9 S (acV H))
private local instance afhO :
    Qa G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance afhP :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afhQ :
    Qg (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
local notation "U" => (fun m : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space m) (G.exhaustion.ak0 m))
theorem xOU
    (jVn : ℕ → kW.{u})
    (awX : ∀ k, ai7 (jVn k))
    (base Q : ℕ → ℝ) (hQ : Tendsto Q atTop atTop)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (j N : ℕ → ℕ)
    (d K : ℕ → ℝ) (hd : ∀ m, 0 < d m) (hK : ∀ m, 0 ≤ K m)
    (hc : ∀ m, -H.toReal + d m / 4 ≤ 0)
    (a6s : ∀ m, ℕ → bY 3 (U (j m)) (Icc (-(H.toReal + d m / 2)) 0))
    (aar : ∀ m, ∀ᶠ k in atTop, ∃ b, ∃ hb : b ≤ -(H.toReal + d m / 2),
      ∃ E0 : rJ (jVn (G.subsequence k)) G.limit.rS
        (base (G.subsequence k)) (Q (G.subsequence k)) (Icc b 0) (U (j m)),
        (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U (j m),
          |((jVn (G.subsequence k)).connection
            (base (G.subsequence k) + s / Q (G.subsequence k))).iQ
              (E0.forward s hs x)| ≤ K m * Q (G.subsequence k)) ∧
        (∀ s (hs : s ∈ Icc (-(H.toReal + d m / 2)) 0) (x : U (j m)),
          ∀ v w : TangentSpace (𝓡 3) x,
            ((a6s m k).metric s).inner x v w = E0.abL s
              ⟨hb.trans hs.1, hs.2⟩ x.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j m) → G.limit.rS.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j m) → G.limit.rS.carrier) x w)))
    (R ρ : ∀ m, Fin (N m + 1) → ℝ)
    (hρ : ∀ m i, 0 < ρ m i) (hρR : ∀ m i, ρ m i < R m i)
    (Φ : ∀ m, Fin (N m + 1) → PartialDiffeomorph (𝓡 3) (𝓡 3) E (U (j m)) ∞)
    (hsource : ∀ m i, (Φ m i).source = Metric.ball 0 (R m i))
    (hcover : ∀ m, closure (G.exhaustion.space m) ⊆
      ⋃ i, (fun z : E => (Φ m i z).val) '' Metric.ball 0 (ρ m i))
    (B : ∀ m, Fin (N m + 1) → ℝ × E → Bilin)
    (qO : ∀ m i r C, IsCompact C →
      C ⊆ Ioo (-((3 * d m / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i) → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ r (fun p : ℝ × E =>
          ((a6s m (σ k)).metric (p.1 + (-H.toReal + d m / 4))).c7
            (Φ m i) p.2)) (iteratedFDeriv ℝ r (B m i)) atTop C) :
    let W := fun p : Σ m, Fin (N m + 1) => Metric.ball (0 : E) (ρ p.1 p.2)
    let hW : ∀ p, IsOpen (W p) := fun _ => Metric.isOpen_ball
    letI : ∀ p, Nonempty (Piece W p) := fun p => ⟨⟨0, Metric.mem_ball_self (hρ p.1 p.2)⟩⟩
    letI : ∀ p, ChartedSpace E (Piece W p) :=
      fun p => (hW p).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ p, IsManifold (𝓡 3) ∞ (Piece W p) :=
      fun p => (hW p).isOpenEmbedding_subtypeVal.isManifold_singleton
    let q : ∀ m i, Piece W ⟨m, i⟩ → G.limit.rS.carrier :=
      fun m i x => (Φ m i x).val
    ∀ F : ∀ m i, bY 3 (Piece W ⟨m, i⟩)
        (Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4)),
      (∀ m t, t ∈ Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4) →
        ∀ i (x : Piece W ⟨m, i⟩) (v w : E),
          ((F m i).metric t).inner x v w = B m i (t - (-H.toReal + d m / 4), x) v w) →
      ∀ A : ∀ m, bY 3 (U m)
          (Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4)),
        (∀ m t, t ∈ Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4) →
          ∀ i (x : Piece W ⟨m, i⟩) (hx : q m i x ∈ U m) (v w : E),
            ((F m i).metric t).inner x v w = ((A m).metric t).inner ⟨q m i x, hx⟩
              (mfderiv (𝓡 3) (𝓡 3) (q m i) x v)
              (mfderiv (𝓡 3) (𝓡 3) (q m i) x w)) →
        ∀ gE : RiemannianMetric 3 G.limit.rS.carrier,
          (∀ m (x : U m) (v w : E), ((A m).metric (-H.toReal)).inner x v w =
            gE.inner x.val v w) →
          (∀ m, ConnectedSpace (U m)) ∧
            (∀ x y z : G.limit.rS.carrier, ∃ m,
              x ∈ U m ∧ y ∈ U m ∧ z ∈ U m) ∧
            ∃ L : ∀ m, bY 3 (U m) (Icc (-(d m / 32)) 0),
              (∀ m, 0 < d m / 32) ∧
              (∀ m s, (L m).metric s = (A m).metric (s - H.toReal)) ∧
              (∀ m (x : U m) (v w : E),
                ((L m).metric 0).inner x v w = gE.inner x.val v w) ∧
              ∀ m s, s ∈ Icc (-(d m / 32)) 0 → ∀ x,
                ((L m).connection s).aaO x := by
  classical
  let W := fun p : Σ m, Fin (N m + 1) => Metric.ball (0 : E) (ρ p.1 p.2)
  let hW : ∀ p, IsOpen (W p) := fun _ => Metric.isOpen_ball
  let : ∀ p, Nonempty (Piece W p) := fun p => ⟨⟨0, Metric.mem_ball_self (hρ p.1 p.2)⟩⟩
  let : ∀ p, ChartedSpace E (Piece W p) :=
    fun p => (hW p).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ p, IsManifold (𝓡 3) ∞ (Piece W p) :=
    fun p => (hW p).isOpenEmbedding_subtypeVal.isManifold_singleton
  let q : ∀ m i, Piece W ⟨m, i⟩ → G.limit.rS.carrier :=
    fun m i x => (Φ m i x).val
  dsimp only
  intro F hcoeff A yA gE yP
  have jG (m : ℕ) : ∀ eta : ℝ, 0 < eta → ∀ᶠ k in atTop,
      ∀ t ∈ Icc (-(H.toReal + d m / 2)) 0, ∀ (x : U (j m))
        (v w : TangentSpace (𝓡 3) x),
          -eta ≤ ((a6s m (σ k)).connection t).oH x v w := by
    exact xOL jVn awX
      (fun k => G.subsequence (σ k)) base Q (U (j m)) (hK m)
      (fun k => a6s m (σ k)) (hσ.tendsto_atTop.eventually (aar m))
      ((hQ.comp G.ahP.tendsto_atTop).comp hσ.tendsto_atTop)
  have lC (m : ℕ) (i : Fin (N m + 1)) :
      ∀ t ∈ Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4), ∀ x,
        ((F m i).connection t).aaO x := by
    exact xPb (hd m) (hc m) (hρ m i) (hρR m i)
      (fun k => a6s m (σ k)) (Φ m i) (hsource m i) (B m i) (qO m i)
      (jG m) (F m i) (fun t ht => hcoeff m t ht i)
  have hq (m : ℕ) : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (q m i) := by
    have hsub (i : Fin (N m + 1)) : W ⟨m, i⟩ ⊆ (Φ m i).source := by
      rw [hsource m i]
      exact Metric.ball_subset_ball (hρR m i).le
    exact (gIA (fun _ => U (j m))
      (fun i => W ⟨m, i⟩) (fun i => hW ⟨m, i⟩) (Φ m) hsub).1
  have agz (m : ℕ) : ∃ L : bY 3 (U m) (Icc (-(d m / 32)) 0),
      (∀ s, L.metric s = (A m).metric (s - H.toReal)) ∧
      ∀ s ∈ Icc (-(d m / 32)) 0, ∀ x,
        (L.connection s).aaO x := by
    apply xO9 (hd m) (F m) (q m) (hq m) (U m) ?_
      (A m) (yA m) (lC m)
    intro y hy
    obtain ⟨i, z, hz, heq⟩ := mem_iUnion.mp (hcover m (subset_closure hy))
    exact ⟨i, ⟨z, hz⟩, heq⟩
  choose L d7 yZ using agz
  refine ⟨fun m => isConnected_iff_connectedSpace.mp (G.exhaustion.l2f m),
    pFi U G.exhaustion.avu
      G.exhaustion.bDj,
    L, fun m => div_pos (hd m) (by norm_num), d7, ?_, yZ⟩
  intro m x v w
  rw [d7 m 0]
  simpa only [zero_sub] using yP m x v w
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
open wI
theorem xJY
    (P : alX.{u}) (S : afB.{u})
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        cutoff ≤ (Classical.choice (N.induction p hp)).cutoff nO ∧
        ∀ (F : kW.{u}) (O : adG F),
          a4C p nO cutoff F O →
          ∀ T : ℝ, T ∈ abg O → wO p.i ≤ T →
            ∀ x : (F.slice T).carrier, ∀ r : ℝ, 0 < r → r ≤ p.setup.epsilon →
              ∀ test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
                ((F.metric T).ball x r),
                (∀ hs y, y ∈ (F.metric T).ball x r → HEq (test.forward 0 hs y) y) →
                (∀ s hs y, y ∈ (F.metric T).ball x r →
                  (F.connection (T + s / 1)).iQ
                    (test.forward s hs y) ≤ r⁻¹ ^ 2) →
                ENNReal.ofReal (k * r ^ 3) ≤
                  m7 (F.metric T) ((F.metric T).ball x r) ∨
                (r < nO ∧ nO⁻¹ ^ 2 < (F.connection T).aF x ∧
                  ((∃ C : aBD (F.metric T) (F.connection T) F.parameters.C,
                    x ∈ C.carrier) ∨
                    ∃ C : amn (F.metric T) F.parameters.epsilon,
                      x ∈ C.carrier) ∧
                  ∀ (s : ℝ) (hs : s ∈ Icc (-r ^ 2) 0), -r ^ 2 / 8 ≤ s →
                    auT F (T + s / 1) (test.forward s hs x)) := by
  classical
  let Q := Classical.choice (N.induction p hp)
  obtain ⟨k0, hk0, xKv⟩ := xKw P S p hp
  let k := min k0 (Q.bv7 / 512)
  have hk : 0 < k := lt_min hk0 (div_pos Q.aqS (by norm_num))
  have hkQ : k ≤ Q.bv7 := (min_le_right _ _).trans (by linarith only [Q.aqS])
  refine ⟨k, hk, ?_⟩
  intro nO aqL akr
  obtain ⟨aeY, aPB, hlast, l04⟩ := xKv nO aqL akr
  let cutoff := min aeY (Q.cutoff nO)
  have ceI : cutoff ≤ aeY := min_le_left _ _
  have gCE : cutoff ≤ Q.cutoff nO := min_le_right _ _
  refine ⟨cutoff, lt_min aPB (Q.dcJ nO aqL akr).1,
    ceI.trans hlast, gCE, ?_⟩
  intro F O inputs T hTO hTi x r hr b61 test agZ kq
  let cTu := inputs.cb3 gCE
  have ark := Q.asd nO aqL akr F O cTu.b62
    cTu.old cTu.admissible cTu.amQ cTu.a6U
    cTu.scales cTu.canonical cTu.overlap
  have hre : r ≤ F.parameters.epsilon := by rwa [inputs.old.aaX]
  have hmono (k' : ℝ) (hle : k ≤ k')
      (hv : ENNReal.ofReal (k' * r ^ 3) ≤
        m7 (F.metric T) ((F.metric T).ball x r)) :
      ENNReal.ofReal (k * r ^ 3) ≤
        m7 (F.metric T) ((F.metric T).ball x r) :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (pow_nonneg hr.le 3))).trans hv
  by_cases z9 : ENNReal.ofReal (k * r ^ 3) ≤
      m7 (F.metric T) ((F.metric T).ball x r)
  · exact Or.inl z9
  have mo : auT F T x := by
    by_contra hnot
    exact z9 (hmono Q.bv7 hkQ
      (ark T hTO (O.adn hTO) x hnot r hr hre test agZ kq))
  rcases l04 F O (inputs.cb3 ceI) T hTO hTi x mo r hr b61
      test agZ kq with xKx | xO
  · exact (z9 (hmono k0 (min_le_left _ _) xKx)).elim
  · refine Or.inr ⟨xO.1, xO.2.1, xO.2.2, ?_⟩
    intro s hs iJ
    by_contra hnot
    have hsF : T + s / 1 ∈ F.vO := test.afN (mem_image_of_mem _ hs)
    have hsO : T + s / 1 ∈ abg O := by
      refine ⟨F.ao7 hsF, ?_⟩
      simp only [div_one]
      linarith only [hs.2, hTO.2]
    exact z9 (hmono (Q.bv7 / 512) (min_le_right _ _)
      (ixx P ark x hr hre test
        agZ kq hs iJ hsO hnot))
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qd M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
private theorem pWL
    (N P : d9 g) {x : M} {σ : ℝ} (hσ : |σ| = 1)
    (hx : x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹))
    (hout : x ∉ N.carrier) (hxP : x ∈ P.lK)
    (aWY : ∀ (q : aZ) (a b : ℝ),
      a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ →
      b ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ → a ≤ b →
      (1 / 4 : ℝ) * (b - a) ≤ σ * ((P.dD (N.cO (q, b))).2 -
        (P.dD (N.cO (q, a))).2) ∧
      σ * ((P.dD (N.cO (q, b))).2 -
        (P.dD (N.cO (q, a))).2) ≤ (3 / 2 : ℝ) * (b - a))
    (aE5 : ∀ (q p : aZ) (a : ℝ),
      a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ →
      |(P.dD (N.cO (q, a))).2 -
        (P.dD (N.cO (p, a))).2| ≤ 9)
    (q : aZ) {a : ℝ} (ha : a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹) :
    -(3 / 2 : ℝ) * (N.epsilon⁻¹ - a) - 9 ≤
      σ * (P.dD (N.cO (q, a))).2 ∧
      σ * (P.dD (N.cO (q, a))).2 ≤
        -(1 / 4 : ℝ) * (N.epsilon⁻¹ - a) + 9 := by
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
      c + (1 / 4 : ℝ) * (b - a) - 9 ≤ 0 ∧
        0 ≤ c + (3 / 2 : ℝ) * (N.epsilon⁻¹ - a) + 9 := by
    have bL9 := N.jLn hx hout hb
    have hpoint (y : M) (hy : y ∈ N.region b N.epsilon⁻¹) :
        c + (1 / 4 : ℝ) * (b - a) - 9 ≤ f y ∧
          f y ≤ c + (3 / 2 : ℝ) * (N.epsilon⁻¹ - a) + 9 := by
      let z := N.dD y
      have hz : z.2 ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ :=
        ⟨ha.1.trans (hab.trans hy.2.1), hy.2.2⟩
      have hd := aWY z.1 a z.2 ha hz (hab.trans hy.2.1).le
      have ho : |σ * ((P.dD (N.cO (z.1, a))).2 -
          (P.dD (N.cO (q, a))).2)| ≤ 9 := by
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
  have j4 : c + (1 / 4 : ℝ) * (N.epsilon⁻¹ - a) - 9 ≤ 0 := by
    apply le_on_closure (s := Ioo a N.epsilon⁻¹)
      (f := fun b => c + (1 / 4 : ℝ) * (b - a) - 9) (g := fun _ => (0 : ℝ))
      (fun b hb => (hbounds b hb.1 hb.2).1)
      (by fun_prop) continuousOn_const
    rw [closure_Ioo ha.2.ne]
    exact ⟨ha.2.le, le_rfl⟩
  change -(3 / 2 : ℝ) * (N.epsilon⁻¹ - a) - 9 ≤ c ∧
    c ≤ -(1 / 4 : ℝ) * (N.epsilon⁻¹ - a) + 9
  constructor <;> linarith
theorem yda
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200) (heq : P.epsilon = N.epsilon)
    {x : M} (ag8 : x ∈ frontier N.carrier)
    (hx : x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹))
    (hxP : x ∈ P.lK) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ (q : aZ) (a : ℝ), a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ →
        -(3 / 2 : ℝ) * (N.epsilon⁻¹ - a) - 9 ≤
            σ * (P.dD (N.cO (q, a))).2 ∧
          σ * (P.dD (N.cO (q, a))).2 ≤
            -(1 / 4 : ℝ) * (N.epsilon⁻¹ - a) + 9 := by
  have hP : P.epsilon ≤ 1 / 200 := heq.trans_le hN
  have hr : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  let S := Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹
  have hdom : S ⊆ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    intro a ha
    exact ⟨by dsimp [S] at ha; linarith [ha.1], ha.2⟩
  have aiw := N.l70
    P hN heq ⟨x, hx, hxP⟩
  have hmem (q : aZ) (a : ℝ) (ha : a ∈ S) :
      N.cO (q, a) ∈ P.carrier := by
    apply aiw
    apply subset_closure
    have hqa : (q, a) ∈ N.acG := ⟨mem_univ _, hdom ha⟩
    refine ⟨N.acj hqa, ?_⟩
    simpa only [N.aib hqa, S, mem_Ioo] using ha
  have aWY (q : aZ) (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :=
    (P.pWK N hP hN q S isPreconnected_Ioo hdom
      (hmem q)).2 a ha b hb hab
  have aE5 (q p : aZ) (a : ℝ) (ha : a ∈ S) :=
    P.yc7 N hP hN (hdom ha) (fun q => hmem q a ha) q p
  have hnontrivial : ∃ a ∈ S, ∃ b ∈ S, a < b := by
    refine ⟨3 * N.epsilon⁻¹ / 4, ?_, 7 * N.epsilon⁻¹ / 8, ?_, ?_⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  have hout : x ∉ N.carrier := (N.rO.frontier_eq ▸ ag8).2
  rcases P.yc9 N hP hN S isPreconnected_Ioo
      hdom hmem hnontrivial with hmono | hanti
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro q a ha
    refine pWL N P (σ := 1)
      (by norm_num) hx hout hxP ?_ aE5 q ha
    intro p a b ha hb hab
    have hd := aWY p a b ha hb hab
    have hnonneg := sub_nonneg.mpr ((hmono p).monotoneOn ha hb hab)
    simpa only [abs_of_nonneg hnonneg, one_mul] using hd
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro q a ha
    refine pWL N P (σ := -1)
      (by norm_num) hx hout hxP ?_ aE5 q ha
    intro p a b ha hb hab
    have hd := aWY p a b ha hb hab
    have atw := sub_nonpos.mpr ((hanti p).antitoneOn ha hb hab)
    simpa only [abs_of_nonpos atw, neg_one_mul] using hd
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
    (hd : Qn ℝ h 0) (hz : h 0 = 0)
    {r : ℝ} (hr : 0 < r) (hp : ∀ t, 0 < t → t < r → 0 < h t) :
    0 ≤ deriv h 0 := by
  apply ge_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht htr
  have ht0 : 0 < t := ht
  have hht : 0 ≤ h t := (hp t ht0 htr).le
  simpa only [zero_add, hz, sub_zero, smul_eq_mul] using
    mul_nonneg (inv_nonneg.mpr ht0.le) hht
theorem ycj :
    ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ 1 / 200 → B.epsilon ≤ 1 / 200 →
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
        ∃ (r : ℝ) (G : Ql CylModel CylModel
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
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc f hf hfd hrange kH
  obtain ⟨R, D, F, hR, hF, axY, ct1, _, bxg, hagree⟩ :=
    yci A B hA hB s hs hc
  let h : e8 → ℝ := fun p => (F p).2 - f p.1
  have hh : Qm CylModel 𝓘(ℝ, ℝ) ∞ h :=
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
    have hdiff := (((hh.comp ((contMDiff_const (c := q)).prodMk contMDiff_id)).contDiff).differentiable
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
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T} (horn : apt E epsilon)
theorem l7u (hε : epsilon ≤ 1 / 200)
    (N : d9 (E.extended.metric T)) (hN : N.epsilon ≤ 1 / 200)
    (hcenter : N.center ∈ horn.carrier) :
    ∃ (D : Ql (𝓡 3) (𝓡 3) (E.extended.slice T).carrier
        (E.extended.slice T).carrier ∞) (K : Set (E.extended.slice T).carrier),
      Qi K ∧ (∀ x, x ∉ K → D x = x) ∧
        D '' horn.aa4 = N.lK ∧ N.IsSeparating := by
  have kF : epsilon < 1 / 2 := hε.trans_lt (by norm_num)
  obtain ⟨N₀, hN₀⟩ := horn.tZ
  let P := N₀.atU kF
  have hp : P.center ∈ horn.carrier :=
    horn.l4w (hN₀ ▸ P.aay)
  have hcover : ∀ x ∈ horn.carrier,
      ∃ Q : d9 (E.extended.metric T), Q.epsilon ≤ 1 / 200 ∧ Q.center = x := by
    intro x hx
    obtain ⟨Q, hQ⟩ := horn.cKc x hx
    exact ⟨Q.atU kF, hε, hQ⟩
  obtain ⟨D, K, hK, hfix, aaW⟩ :=
    d9.pWc horn.carrier
      horn.c06 hcover P N hε hN hp hcenter
  have xO : D '' connectedComponent P.center = connectedComponent N.center := by
    have h := D.toHomeomorph.image_connectedComponentIn (s := univ) (x := P.center) (mem_univ _)
    simp only [connectedComponentIn_univ, image_univ, D.toHomeomorph.surjective.range_eq] at h
    apply h.trans
    symm
    apply connectedComponent_eq
    apply N.bhJ
    apply N.abQ
    rw [← aaW]
    exact mem_image_of_mem D P.aay
  have hsep : N.IsSeparating :=
    (P.dqT N D.toHomeomorph xO aaW).mp
      (horn.gI4 N₀ kF hN₀)
  refine ⟨D, K, hK, hfix, ?_, hsep⟩
  change D '' N₀.lK = N.lK at aaW
  rwa [hN₀] at aaW
theorem ybZ
    (A : aKf.{u}) (hεpos : 0 < epsilon)
    (hA : epsilon ≤ A.l8) :
    Nonempty (etJ (E.extended.metric T)
      (horn.pRE A hεpos hA)) := by
  have hε : epsilon ≤ 1 / 200 := hA.trans A.b2j
  apply A.a19 (E.extended.metric T) (horn.pRE A hεpos hA) hA
  intro N hN
  obtain ⟨_, _, _, _, _, hsep⟩ :=
    horn.l7u hε N (hN.1.trans_le hε) hN.2
  exact hsep
end PoincareMT.apt
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local macro "stage[" S:term "," T:term "," M:term "," B:term "]" : term =>
  `(∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
    ∃ e : aJN $S k A $T $B eta,
      (∀ s hs y, y ∈ ($S).aj2 k A →
        (($S).flow k).scalar (e.embedding.aaF s hs y) ≤ $M * ($S).scale k) ∧
      (∀ s hs y, y ∈ ($S).aj2 k A → chx
        (($S).flow k) (e.embedding.aaF s hs y) bMH 1))
theorem xVC
    (P : c2Y.{u}) :
    ∃ fYY fY0 : ℝ, 0 < fYY ∧ fYY ≤ 1 / 200 ∧ 0 < fY0 ∧
      ∀ {bA5 B c T : ℝ}, 0 < bA5 → 0 ≤ B → fY0 * bA5 ≤ B →
        0 < c → c ≤ 1 / (4 * bA5) → c ≤ T →
      ∀ {M : ℕ → Type u} [∀ k, Qa (M k)]
        [∀ k, Qc (Qb ℝ (Fin 3)) (M k)]
        [∀ k, Qg (𝓡 3) ∞ (M k)] [∀ k, Qd (M k)]
        [∀ k, Qh (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
        [∀ k, SecondCountableTopology (M k)]
        {F : ℕ → uO.{u}} {terminal : ℕ → ℝ}
        (H : ∀ k, zX (F k) (terminal k) (M k))
        (Q : ∀ k, arM (H k))
        (x : ∀ k, ((Q k).extension.extended.slice (terminal k)).carrier)
        (hpos : ∀ k, 0 < ((Q k).extension.extended.connection
          (terminal k)).aF (x k))
        (hdiv : Tendsto (fun k => ((Q k).extension.extended.connection
          (terminal k)).aF (x k)) atTop atTop)
        (cnR : aKf.{u}) {bA4 cnS bMJ : ℝ},
        0 < bA4 → 0 < cnS → 0 < bMJ →
        (∀ k, (H k).r₀⁻¹ ^ 2 < bA4) →
        (∀ k, (H k).awW = cnS) →
        (∀ k, (H k).constant ≤ bMJ) →
        (∀ k, anJ * (H k).epsilon ≤ fYY) →
        (∀ k, anJ * (H k).epsilon ≤ cnR.l8) →
      ∀ horn : ∀ k, apt (Q k).extension (anJ * (H k).epsilon),
        (∀ k, x k ∈ (horn k).carrier) →
        (∀ k, ∀ y ∈ (horn k).aa4,
          ((Q k).extension.extended.connection (terminal k)).aF y ≤ bA4) →
        bT0 (a10 H Q x hpos hdiv) →
        stage[a10 H Q x hpos hdiv, T, bA5, B] →
        stage[a10 H Q x hpos hdiv, T + c, bA5, B] := by
  classical
  obtain ⟨l3J, fY0, iyN, pQy, hM4, a7D⟩ :=
    xUQ P.m04
  obtain ⟨gIZ, ifW, _hRegularSmall, xVN⟩ :=
    xUY.{u, u}
  obtain ⟨pQz, fY2, _hAnnulusSmall, csG⟩ :=
    pPP.{u}
  let fYY := min l3J (min gIZ pQz)
  refine ⟨fYY, fY0, lt_min iyN (lt_min ifW fY2),
    (min_le_left _ _).trans pQy, hM4, ?_⟩
  intro bA5 B c T hM hB hKM hc hcM hcT M _ _ _ _ _ _ _ _ F terminal
    H Q x hpos hdiv cnR bA4 cnS bMJ b64 baZ ddO aix
    aVy hconstant hepsilon htop horn hx fq ahJ agz
  let S := a10 H Q x hpos hdiv
  have hT : 0 < T := hc.trans_le hcT
  have pQA (i : ℕ) : (H i).epsilon ≤ anJ * (H i).epsilon := by
    have hf : 1 ≤ anJ := le_trans (by norm_num) gIN
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (H i).epsilon_pos.le
  have xVO (i : ℕ) : (H i).epsilon ≤ l3J :=
    (pQA i).trans ((hepsilon i).trans (min_le_left _ _))
  have xVP (i : ℕ) : (H i).epsilon ≤ gIZ :=
    (pQA i).trans
      ((hepsilon i).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨a, iyO, xVQ⟩ := xU6 H S.scale
    S.aez (show -T + c / 2 < -T + 3 * c / 4 by linarith)
  have ha : -T < a := by linarith [iyO.1]
  have hac : a ≤ -T + c := by linarith [iyO.2]
  have cJU : a < 0 := by linarith [iyO.2]
  have bjy : a ∈ Icc (-T) 0 := ⟨ha.le, cJU.le⟩
  choose N hN using fun i => (horn i).cKc (x i) (hx i)
  intro A hA eta jh
  apply xVR
  intro phi jw
  let brp := dU7 S phi jw
  have l3K : bT0 brp :=
    fun R hR => jw.tendsto_atTop.eventually (ahJ R hR)
  have pQB : stage[brp, T, bA5, B] := by
    intro R hR delta hdelta
    filter_upwards [jw.tendsto_atTop.eventually (agz R hR delta hdelta)] with k hk
    obtain ⟨e, hscalar, ark⟩ := hk
    let e' : aJN brp k R T B delta := {
      embedding := e.embedding
      aL2 := e.aL2
      apC := e.apC
      bA1 := e.bA1 }
    exact ⟨e', hscalar, ark⟩
  have z9 := xVS brp (Filter.Eventually.of_forall fun i => by
    refine ⟨anJ * (H (phi i)).epsilon, ?_, N (phi i), hN (phi i)⟩
    exact ((hepsilon (phi i)).trans ((min_le_left _ _).trans pQy)).trans_lt
      (by norm_num))
  have dTV : ddw brp (ENNReal.ofReal T) :=
    xVA brp hT hB l3K z9
      (fun R hR delta hdelta => (pQB R hR delta hdelta).mono
        fun _ hi => ⟨hi.choose⟩)
  obtain ⟨G⟩ := P.m30.lVl brp (ENNReal.ofReal T) dTV
  have haJ : a ∈ acV (ENNReal.ofReal T) :=
    ⟨cJU.le, (ENNReal.ofReal_lt_ofReal_iff hT).mpr (by linarith)⟩
  have xVT (i : ℕ) : anJ * (H (phi i)).epsilon ≤ pQz :=
    (hepsilon (phi i)).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨a4l, xVU⟩ := csG
    (M := fun i => M (phi i)) (F := fun i => F (phi i))
    (T := fun i => terminal (phi i)) (fun i => H (phi i)) (fun i => Q (phi i))
    (fun i => x (phi i)) (fun i => hpos (phi i)) (hdiv.comp jw.tendsto_atTop)
    P.m04 cnR b64 baZ (fun i => aix (phi i))
    (fun i => aVy (phi i)) xVT (fun i => htop (phi i))
    (fun i => horn (phi i)) (fun i => hx (phi i)) (fun i => fq (phi i))
    (fun i => N (phi i)) (fun i => hN (phi i)) l3K
  obtain ⟨xVV, gamma, _hgammaContinuous, kN, _hanchor, eHA⟩ :=
    pPg G
      (fun i => (N (phi i)).lK)
      (show 0 < 2 * Real.pi + 1 by positivity) (Filter.Eventually.of_forall a4l)
      (show 0 ≤ 2 * Real.pi + 3 by positivity) xVU
  have adr : 0 < T - c / 4 := by linarith
  have xVW : Icc (-(T - c / 4)) 0 ⊆ acV (ENNReal.ofReal T) := by
    intro s hs
    exact ⟨hs.2, (ENNReal.ofReal_lt_ofReal_iff hT).mpr (by linarith [hs.1])⟩
  obtain ⟨_Blimit, _hBlimit, _hcurvature, C, a1D, H2, _hcomplete,
      aKe, _hsurfaceCurvature, dQ, _hheight, ad7, xVX,
      _hcurvatureProduct, jSS⟩ :=
    xVY P G.limit adr xVW gamma
      kN xVV (fun t ht => (eHA t ht).2.2)
  let : CompactSpace C.carrier := a1D
  let : Qq C.carrier := connectedSpace_iff_univ.mpr C.connected
  have pQC : a ∈ Icc (-(T - c / 4)) 0 := ⟨by linarith [iyO.1], cJU.le⟩
  have mo : ∀ z, 0 < (G.limit.flow.connection a).aF z := by
    intro z
    rw [← xVX a pQC z]
    exact xVZ (by linarith : -(T - c / 4) < 0)
      H2 aKe (dQ.symm G.limit.base).1 (by rw [jSS]; norm_num)
      a ⟨by linarith [iyO.1], cJU.le⟩ (dQ.symm z).1
  obtain ⟨K, hK, w7⟩ :=
    xVi G hA haJ bjy
  have aHH := xVN
    (M := fun i => M (phi i)) (F := fun i => F (phi i))
    (T := fun i => terminal (phi i)) (fun i => H (phi i)) (fun i => Q (phi i))
    (fun i => x (phi i)) (fun i => hpos (phi i)) (hdiv.comp jw.tendsto_atTop)
    G haJ cJU b64 ddO (fun i => aix (phi i))
    (fun i => hconstant (phi i)) (fun i => xVP (phi i))
    (fun i => xVQ (phi i)) (H2.metric a) dQ (ad7 a pQC)
    hK (fun z _ => mo z)
  refine ⟨G.subsequence, G.ahP, ?_⟩
  filter_upwards [G.ahP.tendsto_atTop.eventually
      (pQB (A + 1) (by linarith) 1 zero_lt_one),
    G.ahP.tendsto_atTop.eventually (l3K A hA),
    w7, aHH,
    (brp.bts.comp G.ahP.tendsto_atTop).eventually
      (eventually_ge_atTop (Real.exp (4 + bA5 / (2 * eta)) / eta))]
    with k hold hcompact xV0 jRG jg
  obtain ⟨old, xV1, xV2⟩ := hold
  obtain ⟨hak, _hKsource, hmatch⟩ := xV0
  obtain ⟨_, _hsource, ach⟩ := jRG
  let i := G.subsequence k
  have fLV : ∀ y ∈ closure (brp.aj2 i A), ∃ epsilon, epsilon ≤ l3J ∧
      ∃ N' : zS (brp.flow i)
        ((brp.base i).1 + a / brp.scale i) epsilon,
        N'.center = old.embedding.forward a bjy y := by
    intro y hy
    obtain ⟨z, hz, aap⟩ := hmatch B 1 old y hy
    obtain ⟨N', hcenter⟩ := ach z hz
    refine ⟨(H (phi i)).epsilon, xVO (phi i), N', ?_⟩
    have yI : old.embedding.forward a bjy y =
        (G.embedding k).forward a hak z := eq_of_heq (Sigma.mk.inj_iff.mp aap).2
    exact hcenter.trans yI.symm
  let ecW := (brp.flow i).metric (brp.base i).1
  let : Bundle.RiemannianBundle
      (Qj (𝓡 3) : ((brp.flow i).slice (brp.base i).1).carrier → Type _) :=
    ⟨ecW.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qb ℝ (Fin 3))
      (Qj (𝓡 3) : ((brp.flow i).slice (brp.base i).1).carrier → Type _) :=
    ⟨⟨ecW.inner, ecW.toContinuousRiemannianMetric.continuous,
      fun _ _ _ => rfl⟩⟩
  let : EMetricSpace ((brp.flow i).slice (brp.base i).1).carrier :=
    EMetricSpace.ofRiemannianMetric (𝓡 3) _
  have hq : 0 < brp.scale i := brp.aez i
  have yT : 0 < Real.sqrt (brp.scale i) := Real.sqrt_pos.mpr hq
  have hU : IsOpen (brp.aj2 i A) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hW : IsOpen (brp.aj2 i (A + 1)) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hnonempty : (brp.aj2 i A).Nonempty := by
    refine ⟨(brp.base i).2, ?_⟩
    change edist (brp.base i).2 (brp.base i).2 < ENNReal.ofReal (A / Real.sqrt (brp.scale i))
    simpa only [edist_self] using ENNReal.ofReal_pos.mpr (div_pos hA yT)
  have hKW : closure (brp.aj2 i A) ⊆ brp.aj2 i (A + 1) := by
    have hclosed : closure (brp.aj2 i A) ⊆
        {y | ecW.edist (brp.base i).2 y ≤ ENNReal.ofReal (A / Real.sqrt (brp.scale i))} := by
      apply closure_minimal
      · intro y hy
        exact (show ecW.edist (brp.base i).2 y <
          ENNReal.ofReal (A / Real.sqrt (brp.scale i)) from hy).le
      · exact isClosed_le (continuous_const.edist continuous_id) continuous_const
    intro y hy
    exact (hclosed hy).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (div_pos (show 0 < A + 1 by linarith) yT)).mpr
      ((div_lt_div_iff_of_pos_right yT).mpr (by linarith)))
  obtain ⟨g, bMI, jVX, xV3, xV4⟩ :=
    a7D hM hB hKM hc hcM old.embedding hU hW hnonempty hcompact hKW
      hcT ha hac xV1 old.apC xV2 fLV
  let next : aJN S (phi i) A (T + c) B eta := {
    embedding := g
    aL2 := by
      intro hzero y hy
      have exM : (0 : ℝ) ∈ Icc (-T) 0 := ⟨neg_nonpos.mpr hT.le, le_rfl⟩
      rw [bMI 0 exM y hy]
      exact old.aL2 exM y (hKW (subset_closure hy))
    apC := xV3
    bA1 := fun s hs y hy =>
      pQr
        (l3I P.m04 (H (phi i)) (Q (phi i)).extension)
        hM hq jh jg (g.aaF s hs y) (jVX s hs y hy) }
  exact ⟨next, jVX, xV4⟩
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qd M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [T2Space M] in
theorem x4i (C : nJ g)
    {p z : M} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hball : g.ball p r ⊆ C.carrier)
    (atI : aem g C.connection (g.ball p r) = r⁻¹ ^ 2)
    (hz : z ∈ g.ball p r)
    (hscalar : (1 / 2 : ℝ) < s ^ 2 * C.connection.aF z) :
    r < 2 * s := by
  have hbdd : BddAbove (range (fun x : g.ball p r => C.connection.aF x)) := by
    apply C.jWE.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, hball x.property⟩, rfl⟩
  have hle : C.connection.aF z ≤ r⁻¹ ^ 2 := by
    rw [← atI]
    exact le_csSup hbdd ⟨⟨z, hz⟩, rfl⟩
  have hmul := mul_lt_mul_of_pos_right
    (hscalar.trans_le (mul_le_mul_of_nonneg_left hle (sq_nonneg s))) (sq_pos_of_pos hr)
  have hcancel : s ^ 2 * r⁻¹ ^ 2 * r ^ 2 = s ^ 2 := by field_simp
  rw [hcancel] at hmul
  nlinarith
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nJ
theorem x4I :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
      ∀ C : nJ g, C.epsilon ≤ ε₀ →
      ∀ b ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹,
        aog g (C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b) ≤
          ENNReal.ofReal (11 / 10 : ℝ) * aog g C.carrier := by
  obtain ⟨ε₀, hε₀, cQ, aeF⟩ := pTg.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε b hb
  obtain ⟨E, hsource, htarget, hE, _, _, hbound⟩ := aeF C hε b hb
  have hdiam := g.pet g E.open_source
    (hE.of_le (by simp)) (by norm_num : (0 : ℝ) < 11 / 10) hbound
  rw [E.image_source_eq_target, htarget, hsource] at hdiam
  exact hdiam
end PoincareMT.nJ
namespace PoincareMT.aho
theorem x4J :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ}
        (H : zX F T M) (g9 : kD.{u})
        {A : Set (H.aej g9)}, IsCompact A →
        ∀ x₀ : H.aej g9, 0 < (H.agV g9).aF x₀ →
      ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
        ∀ N : nJ (F.metric t), N.epsilon ≤ ε₀ →
        N.aan ≤ H.constant → N.connection = F.connection t →
        H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
        H.reference.forward t ht x₀ ∈ N.core →
        ∀ b ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹,
        let S := H.aWF g9 t ht
          (N.vQ ∪ N.j9.region (-N.epsilon⁻¹) b)
        aog (H.awp g9) S <
          ENNReal.ofReal (2 * H.constant *
            aem (H.awp g9) (H.agV g9) S ^
              (-1 / 2 : ℝ)) := by
  obtain ⟨ε₀, hε₀, cQ, bTE⟩ :=
    nJ.x4I.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H g9 A hA x₀ hx₀
  let Q := (H.agV g9).aF x₀
  let c : ℝ := 11 / 10
  have hc : 1 < c := by norm_num [c]
  have hcpos := zero_lt_one.trans hc
  have hbase : ∀ᶠ t in 𝓝[<] T, Q / 2 < H.reference.scalar t x₀ :=
    (H.cTE g9 x₀).eventually (Ioi_mem_nhds (half_lt_self hx₀))
  have hδ : 0 < Q / 20 := by dsimp [Q]; positivity
  filter_upwards [hbase, H.l5k g9 hA hδ,
    H.l5c g9 hA hc] with t l5l hsup bs4
  intro ht N hε hconstant aeS w7 aj8 b hb
  dsimp only
  let U := N.vQ ∪ N.j9.region (-N.epsilon⁻¹) b
  let S := H.aWF g9 t ht U
  let S₀ := H.aWF g9 t ht N.carrier
  have hUsub : U ⊆ N.carrier :=
    union_subset N.a3e (fun _ hx => N.aoh hx.1)
  have hxS : x₀ ∈ S := Or.inl (N.aUF aj8)
  have x4K : x₀ ∈ S₀ := N.aWy aj8
  have pTm : S ⊆ S₀ := preimage_mono hUsub
  have l5I : S₀ ⊆ A := H.dq0 g9 t ht N.carrier w7
  have hSA : S ⊆ A := pTm.trans l5I
  have l7 : H.reference.inverse t ht '' N.carrier ⊆ H.reference.anV := by
    rintro y hy
    obtain ⟨x, _, rfl⟩ := w7 hy
    exact x.property
  have erN : H.reference.inverse t ht '' U ⊆ H.reference.anV :=
    (image_mono hUsub).trans l7
  let old := aem (F.metric t) N.connection N.carrier
  let new := aem (H.awp g9) (H.agV g9) S
  let full := aem (H.awp g9) (H.agV g9) S₀
  have jWF : 0 < old := N.c1T
  have x2R : Q / 2 < old := by
    have hpoint := N.fke (N.aWy aj8)
    have hscalar : N.connection.aF
        (H.reference.forward t ht x₀) = H.reference.scalar t x₀ := by
      rw [aeS, H.reference.aBH]
      rfl
    rw [hscalar] at hpoint
    exact l5l.trans_le hpoint
  have hbdd (V : Set (H.aej g9)) (hVA : V ⊆ A) :
      BddAbove (range (fun x : V => (H.agV g9).aF x)) := by
    apply (hA.bddAbove_image
      (H.agV g9).ayr.continuousOn).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨x, hVA x.property, rfl⟩
  have cCE : 0 < new :=
    hx₀.trans_le (le_csSup (hbdd S hSA) ⟨⟨x₀, hxS⟩, rfl⟩)
  have afkP : new ≤ full := by
    apply csSup_le
    · exact ⟨_, ⟨⟨x₀, hxS⟩, rfl⟩⟩
    · rintro _ ⟨x, rfl⟩
      exact le_csSup (hbdd S₀ l5I) ⟨⟨x, pTm x.property⟩, rfl⟩
  have yJ := hsup S₀ ⟨x₀, x4K⟩ l5I
  rw [H.l5m g9 t ht N.carrier l7,
    ← aeS] at yJ
  have acM : new ≤ c ^ 2 * old := by
    have hh := (abs_sub_lt_iff.mp yJ).2
    change full - old < Q / 20 at hh
    norm_num [c] at ⊢
    linarith
  have aoK := aho.x3n
    jWF cCE hcpos acM
  have pTn := (bs4 S hSA).1
  rw [H.x3o g9 t ht U erN] at pTn
  have x4L : aog (F.metric t) N.carrier ≤
      ENNReal.ofReal (H.constant * old ^ (-1 / 2 : ℝ)) :=
    N.aPT.le.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg jWF.le _)))
  have hreal : c * c * H.constant * old ^ (-1 / 2 : ℝ) <
      2 * H.constant * new ^ (-1 / 2 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left aoK
      (mul_pos (mul_pos hcpos hcpos) H.an2).le
    have hp : 0 < H.constant * new ^ (-1 / 2 : ℝ) :=
      mul_pos H.an2 (Real.rpow_pos_of_pos cCE _)
    dsimp [c] at hm ⊢
    nlinarith
  calc
    aog (H.awp g9) S ≤
        ENNReal.ofReal c * aog (F.metric t) U := pTn
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c * aog (F.metric t) N.carrier) :=
      mul_le_mul_right (bTE N hε b hb) _
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal c *
        ENNReal.ofReal (H.constant * old ^ (-1 / 2 : ℝ))) :=
      mul_le_mul_right (mul_le_mul_right x4L _) _
    _ = ENNReal.ofReal (c * c * H.constant * old ^ (-1 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_mul hcpos.le, ← ENNReal.ofReal_mul hcpos.le]
      congr 1
      ring
    _ < ENNReal.ofReal (2 * H.constant * new ^ (-1 / 2 : ℝ)) :=
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos (mul_pos (by norm_num) H.an2)
        (Real.rpow_pos_of_pos cCE _))).mpr hreal
end PoincareMT.aho
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.aho
structure l5B {M : Type u} [Qa M]
    [Qc (Qb ℝ (Fin 3)) M]
    (kind : bkU) (p : akp)
    (U K core B E V : Set M) where
  rO : IsOpen U
  aCB : Qi K
  aA1 : core.Nonempty
  jWM : core = interior K
  aIN : aRl kind p U
  eSd : E ⊆ U
  al8 : K = U \ E
  a87 : B = U ∩ frontier E
  aUy : B ⊆ closure V
  aoY : B ⊆ U
  aFw : frontier K = B
  bdR : ∀ x ∈ B, ∃ W : Set M, ∃ f : M → ℝ,
    IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      (∀ y ∈ W, y ∈ K ↔ f y ≤ 0) ∧ f x = 0 ∧
      Qf (𝓡 3) 𝓘(ℝ, ℝ) ∞ f W ∧
      ∃ v : Qj (𝓡 3) x, v ≠ 0 ∧ mvfderiv (𝓡 3) f x v ≠ 0
end PoincareMT.aho
namespace PoincareMT.nJ
end PoincareMT.nJ
namespace PoincareMT.aho
end PoincareMT.aho
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x2I
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qi A)
    (x₀ : H.aej g9)
    (hx₀ : 0 < (H.agV g9).aF x₀)
    {cnU : ℝ} (aNQ : 1 < cnU) :
    ∃ c : ℝ, 1 < c ∧ c < cnU ∧
      ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
        ∀ N : nJ (F.metric t), N.aan ≤ H.constant →
        N.connection = F.connection t →
        H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
        H.reference.forward t ht x₀ ∈ N.core →
        ∀ x : H.aej g9, H.reference.forward t ht x ∈ N.core →
        ∃ r : ℝ, 0 < r ∧
          N.ajj (H.reference.forward t ht x) / c ≤ r ∧
          r ≤ c * N.ajj (H.reference.forward t ht x) ∧
          aem (H.awp g9) (H.agV g9)
            ((H.awp g9).ball x r) = r⁻¹ ^ 2 ∧
          Qi (closure ((H.awp g9).ball x r)) := by
  let m := (H.agV g9).aF x₀ / 2
  have hm : 0 < m := half_pos hx₀
  let L := H.constant / m + 1
  have hL : 0 < L := by dsimp [L]; positivity [H.an2]
  have jg : H.constant ≤ m * L ^ 2 := by
    have hcancel : m * (H.constant / m) = H.constant := mul_div_cancel₀ _ (ne_of_gt hm)
    have hnonneg := mul_nonneg hm.le (sq_nonneg (H.constant / m))
    dsimp only [L]
    nlinarith [H.an2]
  obtain ⟨c, hc, fZj, apj⟩ :=
    H.x2J g9 hA L aNQ
  obtain ⟨δ, hδ, dOf⟩ := aho.x2K hc hL
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hscalar : ∀ᶠ t in 𝓝[<] T, m < H.reference.scalar t x₀ :=
    (H.cTE g9 x₀).eventually
      (Ioi_mem_nhds (half_lt_self hx₀))
  have hcont := (g9.acO 3 (H.aej g9) (H.awp g9)
    (H.agV g9)).atH.continuous
  refine ⟨c, hc, fZj, ?_⟩
  filter_upwards [hscalar, apj, H.x2L g9 hA hδ]
    with t hscalar apj x2M
  intro ht N hconstant aeS w7 cb8 x aj8
  let ρ := N.ajj (H.reference.forward t ht x)
  have hρ : 0 < ρ := N.aOC _ aj8
  have hbase : m ≤ N.connection.aF (H.reference.forward t ht x₀) := by
    rw [aeS, H.reference.aBH]
    exact hscalar.le
  have hρL : ρ ≤ L := (N.l5i hconstant hm hL jg
    (N.aWy cb8) hbase aj8).le
  obtain ⟨cQ, abo, R, hR, hcompact⟩ := apj ht N w7 x aj8 hρL
  obtain ⟨hleft, hright⟩ := dOf ρ hρ hρL
  have hab : ρ / c ≤ c * ρ := by
    have h₁ : ρ / c ≤ ρ := (div_le_iff₀ hcpos).mpr (by nlinarith)
    have h₂ : ρ ≤ c * ρ := by nlinarith
    exact h₁.trans h₂
  obtain ⟨r, hr, atI⟩ := x2N
    (H.awp g9) (H.agV g9) hcont x
    (div_pos hρ hcpos) hab hR hcompact cQ abo
    (x2M ht N aeS w7 _ aj8).le hleft hright
  refine ⟨r, (div_pos hρ hcpos).trans_le hr.1, hr.1, hr.2, atI, ?_⟩
  apply hcompact.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro y hy
  exact hy.trans_le (ENNReal.ofReal_le_ofReal (hr.2.trans hR.le))
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x4m
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qi A)
    (x₀ : H.aej g9)
    (hx₀ : 0 < (H.agV g9).aF x₀) :
    ∃ cnU : ℝ, 1 < cnU ∧ ∀ c : ℝ, 1 < c → c < cnU →
      ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
        ∀ N : nJ (F.metric t),
          N.epsilon ≤ nJ.fZk.{u} →
          N.aan ≤ H.constant → N.connection = F.connection t →
          H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
          H.reference.forward t ht x₀ ∈ N.core →
          ∀ x : H.aej g9, H.reference.forward t ht x ∈ N.core →
          ∀ r' : ℝ, N.ajj (H.reference.forward t ht x) / c ≤ r' →
            r' ≤ c * N.ajj (H.reference.forward t ht x) →
            ENNReal.ofReal ((3 / (4 * H.constant)) * r' ^ 3) ≤
              m7 (H.awp g9) ((H.awp g9).ball x r') := by
  obtain ⟨B, hB, hbounds⟩ := H.pTp g9 hA
  let K := 13 * max B (Real.exp 4)
  have hK : 0 < K := by dsimp [K]; positivity
  let m := (H.agV g9).aF x₀ / 2
  have hm : 0 < m := half_pos hx₀
  let L := H.constant / m + 1
  have hL : 0 < L := by dsimp [L]; positivity [H.an2]
  have jg : H.constant ≤ m * L ^ 2 := by
    have hcancel : m * (H.constant / m) = H.constant := mul_div_cancel₀ _ (ne_of_gt hm)
    have hnonneg := mul_nonneg hm.le (sq_nonneg (H.constant / m))
    dsimp only [L]
    nlinarith [H.an2]
  obtain ⟨cnU, aNQ, hratio⟩ := aho.x0V
    (L := L) hK.le (inv_pos.mpr (by positivity : 0 < B + 1))
  obtain ⟨δ, hδ, ddT⟩ := H.x3y g9 hA x₀ hx₀
  refine ⟨cnU, aNQ, ?_⟩
  intro c hc x4S
  have hcpos := zero_lt_one.trans hc
  have hbase : ∀ᶠ t in 𝓝[<] T, m < H.reference.scalar t x₀ :=
    (H.cTE g9 x₀).eventually_const_lt (half_lt_self hx₀)
  filter_upwards [hbounds, ddT, hbase,
    H.pSy g9 hA hc,
    H.izr g9 hA hc]
    with t hbounds ddT hbase z9 hnorm
  intro ht N hε hconstant aeS w7 cb8 x aj8 r' pTq x4T
  let y := H.reference.forward t ht x
  let r := N.ajj y
  have hr : 0 < r := N.aOC y aj8
  have hr' : 0 < r' := (div_pos hr hcpos).trans_le pTq
  obtain ⟨hscalar, kq, jG⟩ := hbounds ht N aeS w7
  have aYT : m ≤ N.connection.aF (H.reference.forward t ht x₀) := by
    rw [aeS]
    exact (H.reference.aBH t ht x₀).symm ▸ hbase.le
  have hrL : r ≤ L := (N.l5i hconstant hm hL jg
    (N.aWy cb8) aYT aj8).le
  have oq := hratio c hc x4S r ⟨jG y aj8, hrL⟩
  let q := r / c ^ 2
  have hq : 0 < q := div_pos hr (pow_pos hcpos 2)
  have hqr : q ≤ r := by
    apply (div_le_iff₀ (pow_pos hcpos 2)).mpr
    nlinarith [mul_pos hr (show 0 < c ^ 2 - 1 by nlinarith)]
  obtain ⟨hclosed, hcompact⟩ := ddT ht N hε hconstant aeS w7 cb8 y aj8
  have hI7 := N.x4U hconstant hK.le
    (by intro z hz; simpa only [aeS] using kq z hz) aj8
    (by change r < r + δ; linarith) hcompact (fun z hz => hclosed (subset_closure hz)) hq hqr
  let S := H.aWF g9 t ht ((F.metric t).ball y q)
  have l5J : (F.metric t).ball y q ⊆ N.carrier := by
    intro z hz
    apply N.aZP y aj8
    exact subset_closure (hz.trans_le (ENNReal.ofReal_le_ofReal hqr))
  have pTr := (image_mono l5J).trans w7
  have hSA : S ⊆ A := H.dq0 g9 t ht _ pTr
  have l7 : H.reference.inverse t ht '' (F.metric t).ball y q ⊆
      H.reference.anV := by
    rintro z hz
    obtain ⟨a, _, rfl⟩ := pTr hz
    exact a.property
  have bxk : S = ((H.am8 g9).metric t).ball x q :=
    H.l5h g9 t ht x q l7
  have hSopen : IsOpen S := by
    rw [bxk]
    let g := (H.am8 g9).metric t
    let : Bundle.RiemannianBundle (Qj (𝓡 3) : H.aej g9 → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (Qb ℝ (Fin 3))
        (Qj (𝓡 3) : H.aej g9 → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace (H.aej g9) := EMetricSpace.ofRiemannianMetric (𝓡 3) _
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have bER : S ⊆ (H.awp g9).ball x r' := by
    have hsub := RiemannianMetric.dxi
      ((H.am8 g9).metric t) (H.awp g9) x q c hcpos
      (fun z hz v => (hnorm z (hSA (bxk.symm ▸ hz)) v).1)
    rw [← bxk] at hsub
    have hcr : c * q = r / c := by dsimp [q]; field_simp
    rw [hcr] at hsub
    exact fun z hz => (hsub hz).trans_le (ENNReal.ofReal_le_ofReal pTq)
  have himage : (fun z : H.aej g9 => H.reference.forward t ht z) '' S =
      (F.metric t).ball y q := by
    apply subset_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hz
    · intro z hz
      let a : H.aej g9 := ⟨H.reference.inverse t ht z, l7 ⟨z, hz, rfl⟩⟩
      have haz : H.reference.forward t ht a = z := H.reference.z7 t ht z
      refine ⟨a, ?_, haz⟩
      change H.reference.forward t ht a ∈ (F.metric t).ball y q
      rwa [haz]
  have aE4 := H.pSz g9 ht hSopen.measurableSet
  rw [himage] at aE4
  have acM := (z9 S hSopen.measurableSet hSA).2
  rw [← aE4] at acM
  have hreal : c ^ 3 * (3 / (4 * H.constant) * r' ^ 3) ≤
      (RiemannianMetric.akE 3 K q / RiemannianMetric.akE 3 K r) *
        (H.constant⁻¹ * r ^ 3) := by
    have aoK : r' ^ 3 ≤ c ^ 3 * r ^ 3 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hr'.le x4T 3
    have hcoef : 0 < c ^ 3 * (3 / (4 * H.constant)) := by positivity [H.an2]
    have hbound := mul_le_mul_of_nonneg_left aoK hcoef.le
    have hstrict := mul_le_mul_of_nonneg_right oq.le
      (mul_pos (inv_pos.mpr H.an2) (pow_pos hr 3)).le
    calc
      _ ≤ c ^ 3 * (3 / (4 * H.constant)) * (c ^ 3 * r ^ 3) := by
        simpa only [mul_assoc] using hbound
      _ = ((3 / 4 : ℝ) * c ^ 6) * (H.constant⁻¹ * r ^ 3) := by ring
      _ ≤ _ := hstrict
  have fO : ENNReal.ofReal c ^ 3 * ENNReal.ofReal (3 / (4 * H.constant) * r' ^ 3) ≤
      ENNReal.ofReal (RiemannianMetric.akE 3 K q /
        RiemannianMetric.akE 3 K r) * ENNReal.ofReal (H.constant⁻¹ * r ^ 3) := by
    rw [← ENNReal.ofReal_pow hcpos.le, ← ENNReal.ofReal_mul (pow_pos hcpos 3).le,
      ← ENNReal.ofReal_mul (div_nonneg
        (RiemannianMetric.bl1 (by norm_num) hK.le hq).le
        (RiemannianMetric.bl1 (by norm_num) hK.le hr).le)]
    exact ENNReal.ofReal_le_ofReal hreal
  apply (ENNReal.mul_le_mul_iff_right
    (pow_ne_zero 3 (ENNReal.ofReal_pos.mpr hcpos).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp
  exact fO.trans (hI7.trans (acM.trans
    (mul_le_mul_right (by
      simpa only [Generalized.asS.auP]
        using measure_mono bER) _)))
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
def pSX (H : zX F T M)
    (g9 : kD.{u}) (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : aBD (F.metric t) (F.connection t) H.constant,
        H.reference.forward t ht x ∈ N.carrier)
    (hpos : 0 < (H.agV g9).aF x) :
    aBD (H.awp g9) (H.agV g9)
      (2 * H.constant) where
  an2 := mul_pos (by norm_num) H.an2
  basepoint := x
  carrier := connectedComponent x
  arX := rfl
  compact := (H.l5a g9 x hfreq).1
  topology := (H.l5a g9 x hfreq).2
  bPk y hy v w hvw :=
    (H.pSV g9 x hfreq hpos
      y hy v w hvw).1
  a6h y hy v w hvw :=
    (H.pSV g9 x hfreq hpos
      y hy v w hvw).2
  bIJ :=
    (H.pSY g9 x hfreq hpos).1
  bvH :=
    (H.pSY g9 x hfreq hpos).2
@[simp] theorem afkH (H : zX F T M)
    (g9 : kD.{u}) (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : aBD (F.metric t) (F.connection t) H.constant,
        H.reference.forward t ht x ∈ N.carrier)
    (hpos : 0 < (H.agV g9).aF x) :
    (H.pSX g9 x hfreq hpos).carrier = connectedComponent x := rfl
theorem x2l
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : aBD (F.metric t) (F.connection t) H.constant,
        H.reference.forward t ht x ∈ N.carrier)
    (hpos : 0 < (H.agV g9).aF x) :
    ∃ N : aBD (H.awp g9) (H.agV g9)
        (2 * H.constant), N.basepoint = x ∧ N.carrier = connectedComponent x ∧ x ∈ N.carrier :=
  ⟨H.pSX g9 x hfreq hpos, rfl, rfl, mem_connectedComponent⟩
end PoincareMT.zX
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
  (hΩ : H.reference.anV.Nonempty)
  {t : ℝ} (ht : t ∈ Ioo H.reference.kQ T)
  (N : zS F t H.epsilon) (x₀ : H.aej g9)
  (hR : (F.connection t).aF N.center <
    (H.agV g9).aF x₀)
include ht hR in
theorem x5J {s : ℝ}
    (hs : s ∈ Ioc (-1 : ℝ) 0)
    (aBW : T + s / (H.agV g9).aF x₀ ≤ t) :
    (T + s / (H.agV g9).aF x₀ - t) * N.scale⁻¹ ^ 2 ∈
      Ioc (-1 : ℝ) 0 := by
  rw [N.izL]
  exact (aho.pTM ht.2 N.aiy hR hs).2.1 aBW
theorem x6x {s : ℝ}
    (hs : s ∈ Ioc (-1 : ℝ) 0)
    (aBW : T + s / (H.agV g9).aF x₀ ≤ t)
    (hr : (T + s / (H.agV g9).aF x₀ - t) * N.scale⁻¹ ^ 2 ∈
      Ioc (-1 : ℝ) 0)
    (x : ((H.bA6 g9 hΩ).extended.slice T).carrier) :
    (H.foh g9 hΩ ht N x₀ hR).aaF s hs x =
      H.bQd g9 (N.alC.aaF
        ((T + s / (H.agV g9).aF x₀ - t) * N.scale⁻¹ ^ 2) hr
        (H.dq3 g9 ⟨ht.1.le, ht.2⟩ x)) := by
  rw [foh, abI.l5T]
  simp only [fZo, abI.jWS,
    abI.aaF, abI.ddY, dif_pos aBW]
  change (⟨T + s / (H.agV g9).aF x₀,
    (H.gJn g9 hΩ ⟨ht.1.le, ht.2⟩ N x₀).cTF _ hr
      (H.aQH g9 x)⟩ : H.bQe g9) = _
  rw [abI.jWQ,
    H.pTF g9 hΩ ⟨ht.1.le, ht.2⟩ N x₀]
  rfl
theorem x5K
    {δ : ℝ} (hεδ : H.epsilon ≤ δ)
    (w7 : MapsTo (H.reference.inverse t ⟨ht.1.le, ht.2⟩)
      N.carrier H.reference.anV)
    {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 0)
    (aBW : T + s / (H.agV g9).aF x₀ ≤ t)
    (hr : (T + s / (H.agV g9).aF x₀ - t) * N.scale⁻¹ ^ 2 ∈
      Ioc (-1 : ℝ) 0)
    (z : e8) (hz : z.2 ∈ Ioo (-δ⁻¹) δ⁻¹) :
    (H.fZn g9 hΩ ht N x₀ hR hεδ).aaF s hs
        (H.ddX g9 ⟨ht.1.le, ht.2⟩ (N.ba1 hεδ) x₀ z) =
      H.bQd g9 (N.alC.aaF
        ((T + s / (H.agV g9).aF x₀ - t) * N.scale⁻¹ ^ 2) hr
        (N.cO z)) := by
  change (H.foh g9 hΩ ht N x₀ hR).aaF s hs _ = _
  rw [H.x6x g9 hΩ ht N x₀ hR hs aBW hr]
  rw [H.pTS g9 ⟨ht.1.le, ht.2⟩ (N.ba1 hεδ) x₀
    (fun _ hy => w7 (N.iy4 hεδ hy)) z hz]
  rfl
end PoincareMT.zX
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
open aho.byV
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x1y
    (H : zX F T M) (g9 : kD.{u})
    (hepsilon : H.epsilon ≤ c28) (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : amn (F.metric t) H.epsilon,
        H.reference.forward t ht x ∈ N.carrier)
    (hpos : 0 < (H.agV g9).aF x) :
    ∃ N : amn (H.awp g9) (2 * H.epsilon),
      N.carrier = connectedComponent x ∧ x ∈ N.carrier := by
  have hε := H.epsilon_pos
  have hcompact := H.x1z g9 hepsilon x hfreq
  have hm : ⌊(2 * H.epsilon)⁻¹⌋₊ ≤ ⌊H.epsilon⁻¹⌋₊ :=
    Nat.floor_mono ((inv_le_inv₀ (by positivity) H.epsilon_pos).2 (by linarith [H.epsilon_pos]))
  have cYs := H.x1A g9 hepsilon x hpos hcompact
    ⌊(2 * H.epsilon)⁻¹⌋₊ hm (show 0 < H.epsilon ^ 2 / 2 by positivity)
  obtain ⟨t, ⟨N, o7, hx⟩, zL⟩ :=
    ((H.pSL g9 hepsilon x hfreq).and_eventually cYs).exists
  let NT := N.pSK (H.awp g9) (zL N hx (o7 ▸ subset_rfl))
  exact ⟨NT, o7, hx⟩
theorem x1C
    (H : zX F T M) (g9 : kD.{u})
    (hepsilon : H.epsilon ≤ c28) (x : H.aej g9)
    (hfreq : ∃ᶠ t in 𝓝[<] T, ∃ ht : t ∈ Ico H.reference.kQ T,
      ∃ N : amn (F.metric t) H.epsilon,
        H.reference.forward t ht x ∈ N.carrier)
    (hpos : 0 < (H.agV g9).aF x) :
    ∃ N : amn (H.awp g9)
        (anJ * H.epsilon),
      N.carrier = connectedComponent x ∧ x ∈ N.carrier := by
  obtain ⟨N, o7, hx⟩ :=
    H.x1y g9 hepsilon x hfreq hpos
  exact ⟨N.ba1
    (mul_le_mul_of_nonneg_right gIN H.epsilon_pos.le), o7, hx⟩
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare
open PoincareMT
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem qB3
    {M : Type*} [Qa M] [Qc E3 M]
    (b : Qe E3 M)
    (hbs : Metric.closedBall 0 1 ⊆ b.source)
    (hb : Qf (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : Qf (𝓡 3) (𝓡 3) ∞ b.symm b.target)
    (c : Qe e8 M)
    (hc : Qf CylModel (𝓡 3) ∞ c c.source)
    (hci : Qf (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ)
    (hsource : univ ×ˢ Ioo (-δ) δ ⊆ c.source)
    (hzero : c '' (univ ×ˢ ({0} : Set ℝ)) = b '' Metric.sphere 0 1)
    (mo : ∀ (q : aZ) (t : ℝ), 0 < t → t < δ →
      c (q, t) ∉ b '' Metric.closedBall 0 1) :
    ∃ (η : ℝ) (a : Qe E3 M),
      0 < η ∧ η < δ ∧ Metric.closedBall 0 1 ⊆ a.source ∧
      a.target = b.target ∧
      Qf (𝓡 3) (𝓡 3) ∞ a a.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ a.symm a.target ∧
      a '' Metric.closedBall 0 1 = b '' Metric.closedBall 0 1 ∧
      ∀ p : e8, |p.2| < η →
        Real.exp p.2 • (p.1 : E3) ∈ a.source ∧
        a (Real.exp p.2 • (p.1 : E3)) = c p := by
  let W : Opens e8 := ⟨(c.trans b.symm).source,
    (c.trans b.symm).open_source⟩
  have aTp (q : aZ) : (q, (0 : ℝ)) ∈ W := by
    refine ⟨hsource ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩, ?_⟩
    obtain ⟨x, hx, hxq⟩ := hzero.subset
      (mem_image_of_mem c (show (q, (0 : ℝ)) ∈ univ ×ˢ ({0} : Set ℝ) from ⟨mem_univ _, rfl⟩))
    change c (q, 0) ∈ b.target
    exact hxq ▸ b.map_source (hbs (Metric.sphere_subset_closedBall hx))
  obtain ⟨r, hr, hrW⟩ := aOB.dn3 W aTp
  let ε := min r δ
  have hε : 0 < ε := lt_min hr hδ
  have hεs : univ ×ˢ Ioo (-ε) ε ⊆ c.source := by
    intro z hz
    exact (hrW z ((abs_lt.mpr hz.2).trans_le (min_le_left _ _))).1
  have hεb : c '' (univ ×ˢ Ioo (-ε) ε) ⊆ b.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hrW z ((abs_lt.mpr hz.2).trans_le (min_le_left _ _))).2
  obtain ⟨η, a, hη, hηε, hrest⟩ := qnt
    b hbs hb hbi c hc hci hε hεs hεb hzero
    (fun q t ht htε => mo q t ht (htε.trans_le (min_le_right _ _)))
  exact ⟨η, a, hη, hηε.trans_le (min_le_right _ _), hrest⟩
end Poincare
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qd M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem lEY (D : nJ g)
    {U K : Set M} (hU : IsOpen U) (hcU : IsConnected U) (hK : IsClosed K)
    {s η : ℝ} (hη : 0 < η) (hlo : -D.epsilon⁻¹ < s - η)
    (hhi : s + η < D.epsilon⁻¹)
    (ad6 : D.j9.region (s - η) (s + η) ⊆ U)
    (hint : interior K = D.vQ ∪ D.j9.region (-D.epsilon⁻¹) s)
    (cW : frontier K = range (fun q : aZ =>
      D.j9.cO (q, s))) :
    IsConnected (U ∩ interior K) ∧ IsConnected (U \ K) ∧
      (U ∩ interior K) ∪ (U \ K) = U \ frontier K ∧
      (∀ x ∈ U ∩ interior K,
        connectedComponentIn (U \ frontier K) x = U ∩ interior K) ∧
      ∀ x ∈ U \ K, connectedComponentIn (U \ frontier K) x = U \ K := by
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qb ℝ (Fin 3)) M
  let V := D.j9.region (s - η) (s + η)
  have hs : s ∈ Ioo (-D.j9.epsilon⁻¹) D.j9.epsilon⁻¹ := by
    rw [D.afa]
    constructor <;> linarith
  have a80 : frontier K ⊆ V := by
    rw [cW]
    rintro x ⟨q, rfl⟩
    have hdom : (q, s) ∈ D.j9.acG := ⟨mem_univ _, hs⟩
    refine ⟨D.j9.acj hdom, ?_⟩
    rw [D.j9.aib hdom]
    constructor <;> dsimp <;> linarith
  have hleft : interior K ∩ V = D.j9.region (s - η) s := by
    rw [hint]
    apply Subset.antisymm
    · rintro x ⟨hc | he, hxV⟩
      · exact (disjoint_left.mp D.byD hc hxV.1).elim
      · exact ⟨he.1, hxV.2.1, he.2.2⟩
    · intro x hx
      refine ⟨Or.inr ⟨hx.1, hlo.trans hx.2.1, hx.2.2⟩, hx.1, hx.2.1, ?_⟩
      linarith [hx.2.2]
  have es7 (x : M) (hx : x ∈ V) :
      x ∈ K ↔ (D.j9.dD x).2 ≤ s := by
    constructor
    · intro hxK
      by_cases hi : x ∈ interior K
      · rw [hint] at hi
        rcases hi with hc | he
        · exact (disjoint_left.mp D.byD hc hx.1).elim
        · exact he.2.2.le
      · have hf : x ∈ frontier K := hK.frontier_eq ▸ ⟨hxK, hi⟩
        rw [cW] at hf
        obtain ⟨q, rfl⟩ := hf
        rw [D.j9.aib ⟨mem_univ _, hs⟩]
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · apply interior_subset
        rw [hint]
        exact Or.inr ⟨hx.1, hlo.trans hx.2.1, hlt⟩
      · apply hK.closure_eq ▸ frontier_subset_closure (s := K)
        rw [cW]
        refine ⟨(D.j9.dD x).1, ?_⟩
        rw [← heq]
        exact D.j9.aif hx.1
  have hright : Kᶜ ∩ V = D.j9.region s (s + η) := by
    apply Subset.antisymm
    · rintro x ⟨hxK, hxV⟩
      exact ⟨hxV.1, lt_of_not_ge (fun h => hxK ((es7 x hxV).mpr h)), hxV.2.2⟩
    · intro x hx
      have hxV : x ∈ V := ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
      exact ⟨fun hxK => (not_lt_of_ge ((es7 x hxV).mp hxK)) hx.2.1, hxV⟩
  apply Poincare.Topology.z1j hU hcU hK
    (D.j9.a5F _ _) ad6 a80
  · rw [hleft]
    apply D.j9.aXh
    · rw [D.afa]; exact hlo.le
    · rw [D.afa]; linarith
    · linarith
  · rw [hright]
    apply D.j9.aXh
    · rw [D.afa]; linarith
    · rw [D.afa]; exact hhi.le
    · linarith
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bYr
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S3" => vG
variable {M : Type u} [Qa M] [Qc E3 M] [T2Space M]
  {p : akp} {U : Set M}
  (S : ata M p U)
theorem z2G
    (b : Qe E3 S3) (hbs : closedBall 0 1 ⊆ b.source)
    (hb : Qf (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : Qf (𝓡 3) (𝓡 3) ∞ b.symm b.target)
    (hBB : Disjoint (b '' closedBall 0 1) (Neg.neg '' (b '' closedBall 0 1)))
    (cJI : ∀ q ∈ b '' closedBall 0 1, Quotient.mk' q ≠ p) :
    ∃ e : Qe E3 M,
      closedBall 0 1 ⊆ e.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      e '' closedBall 0 1 = S.cover '' (b '' closedBall 0 1) := by
  let f : E3 → M := S.cover ∘ b
  have hinj : InjOn f (closedBall 0 1) := by
    intro x hx y hy hxy
    rcases (S.fibers (b x) (b y)
      (cJI _ (mem_image_of_mem b hx))
      (cJI _ (mem_image_of_mem b hy))).mp hxy with h | h
    · exact b.injOn (hbs hx) (hbs hy) h
    · exact (disjoint_left.mp hBB (mem_image_of_mem b hx)
        ⟨b y, mem_image_of_mem b hy, h.symm⟩).elim
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 S3 ∞ := {
    toPartialEquiv := b.toPartialEquiv
    open_source := b.open_source
    open_target := b.open_target
    contMDiffOn_toFun := hb
    contMDiffOn_invFun := hbi }
  have hlocal (x : E3) (hx : x ∈ closedBall 0 1) :
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x :=
    (d.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (hbs hx)).comp (𝓡 3) M
      (S.aHq ⟨b x, cJI _ (mem_image_of_mem b hx)⟩)
  obtain ⟨e, hes, _, heq, he, hei⟩ :=
    Poincare.c0q (isCompact_closedBall 0 1) hinj hlocal
  refine ⟨e, hes, he, hei, ?_⟩
  calc
    e '' closedBall 0 1 = f '' closedBall 0 1 := image_congr (fun x hx => heq (hes hx))
    _ = S.cover '' (b '' closedBall 0 1) := image_comp _ _ _
include S in
theorem z1V
    {K : Set M} (hK : Qi K) (hKU : K ⊆ U)
    (l7 : closure (interior K) = K)
    (f : aZ → M) (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (cW : range f = frontier K) :
    (∃ e : Qe E3 M,
      closedBall 0 1 ⊆ e.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧ e '' closedBall 0 1 = K) ∨
      Nonempty (ata M p (interior K)) := by
  let L := {q : S3 | Quotient.mk' q ≠ p ∧ S.cover q ∈ K}
  obtain ⟨hL, hLK, _, hLf, csX, z2H⟩ := S.z2D hK hKU l7
  obtain ⟨F, hF, _, _, _, bt9, fE0⟩ := S.z2I f hf
    (fun q => hKU (hK.isClosed.frontier_subset (cW.subset (mem_range_self q))))
  have qCm : Neg.neg '' range F = range (fun q => -F q) :=
    (range_comp' Neg.neg F).symm
  obtain ⟨b, hbs, hb, hbi, hbF, hBB⟩ := Poincare.Projective.z2C
    F hF (by rwa [qCm])
  have fq : frontier L = b '' sphere 0 1 ∪ Neg.neg '' (b '' sphere 0 1) := by
    rw [hLf, ← cW, fE0, hbF, qCm]
  rcases z2J hL.isClosed csX z2H
      b hbs hb hbi hBB fq with hball | bMd
  · left
    have cJI (q : S3) (hq : q ∈ b '' closedBall 0 1) : Quotient.mk' q ≠ p :=
      (hball.superset (Or.inl hq)).1
    have himage : S.cover '' (b '' closedBall 0 1) = K := by
      apply Subset.antisymm
      · rintro _ ⟨q, hq, rfl⟩
        exact (hball.superset (Or.inl hq)).2
      · intro x hx
        obtain ⟨q, hq, hqx⟩ := hLK.superset hx
        rcases hball.subset hq with hqB | ⟨z, hzB, rfl⟩
        · exact ⟨q, hqB, hqx⟩
        · have hnz := (bev.antipode ⟨z, cJI z hzB⟩).property
          have hzq := (S.fibers (-z) z hnz (cJI z hzB)).mpr (Or.inr rfl)
          exact ⟨z, hzB, hzq.symm.trans hqx⟩
    obtain ⟨e, hes, he, hei, caG⟩ :=
      z2G S b hbs hb hbi hBB cJI
    exact ⟨e, hes, he, hei, caG.trans himage⟩
  · right
    obtain ⟨a, ha⟩ := Quotient.mk_surjective p
    have haL : a ∉ L := fun h => h.1 ha
    have haP : a ∈ b '' ball 0 1 ∪ Neg.neg '' (b '' ball 0 1) := by
      apply not_not.mp
      exact fun hn => haL (bMd.superset hn)
    have hchoose : ∃ a' : S3, Quotient.mk' a' = p ∧ a' ∈ b '' ball 0 1 := by
      rcases haP with haB | ⟨a', myg, hna'⟩
      · exact ⟨a, ha, haB⟩
      · refine ⟨a', ?_, myg⟩
        have hq : (Quotient.mk' (-a') : akp) = Quotient.mk' a' :=
          Quotient.sound (Or.inr rfl)
        exact hq.symm.trans ((congrArg Quotient.mk' hna').trans ha)
    obtain ⟨a', ha', myg⟩ := hchoose
    obtain ⟨_, c, _, hcs, _, hc, hci, hcB, hc0, _⟩ :=
      Poincare.z2h b hbs hb hbi myg
    have hD3 : c '' ball 0 1 = b '' ball 0 1 := by
      rw [c.cbD hcs hcB, ← b.cbD hbs rfl]
    have f4x : Disjoint (c '' closedBall 0 1) (Neg.neg '' (c '' closedBall 0 1)) := by
      rw [hcB]
      exact hBB
    have hcomp : a2a c = L := by
      rw [a2a, hD3]
      exact bMd.symm
    obtain ⟨_, _, T, _⟩ :=
      qB6 S a' ha' c hcs hc hci hc0 f4x
    have htarget : interior (S.cover '' a2a c) = interior K := by
      rw [hcomp, hLK]
    exact ⟨{ T with image_eq := T.image_eq.trans htarget }⟩
end PoincareMT.bYr
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem jKk :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ (T : aaz g C.epsilon) (a : ℤ), a ∈ T.shape.active →
          T.b9 a = C.j9 →
          (∀ j ∈ T.shape.active, a ≤ j) →
          (∀ j ∈ T.shape.active, a < j → (T.b9 j).center ∉ C.carrier) →
          C.carrier ∩ (T.aeA : Set M) = C.j9.carrier ∧
            Disjoint C.vQ (T.aeA : Set M) ∧
            ∃ cylinder : ae2 (C.carrier ∩ (T.aeA : Set M)),
              cylinder.asu = C.j9.lK := by
  obtain ⟨ε₀, hε₀, cQ, kO⟩ := rWB.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε T a ha fO asM akf
  have hdisj : Disjoint C.vQ (T.aeA : Set M) := by
    rw [disjoint_left]
    intro x aj8 hxT
    obtain ⟨j, hjx⟩ := mem_iUnion.mp hxT
    rcases (asM j.1 j.2).eq_or_lt with haj | haj
    · have gOl : T.b9 j.1 = C.j9 := haj ▸ fO
      exact disjoint_left.mp C.byD aj8 (gOl ▸ hjx)
    · exact disjoint_left.mp (kO C hε T a ha j.1 j.2 fO haj
        (akf j.1 j.2 haj)) hjx aj8
  have j6 : C.j9.carrier ⊆ (T.aeA : Set M) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, fO.symm ▸ hx⟩
  have hinter : C.carrier ∩ (T.aeA : Set M) = C.j9.carrier := by
    apply Subset.antisymm
    · rintro x ⟨hxC, hxT⟩
      rcases C.b1R ▸ hxC with aj8 | arW
      · exact False.elim (disjoint_left.mp hdisj aj8 hxT)
      · exact arW
    · intro x hx
      exact ⟨C.aoh hx, j6 hx⟩
  refine ⟨hinter, hdisj, ?_⟩
  rw [hinter]
  exact ⟨C.j9.fSy, C.j9.ac6N⟩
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
  [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qd M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem adsG (C D : nJ g)
    {U : Set M} (hU : IsPreconnected U) (hC : C.carrier ⊆ U)
    (hdis : Disjoint D.vQ C.carrier)
    (kS : (frontier U ∩ D.core).Nonempty) :
    (D.aa4 ∩ U).Nonempty := by
  obtain ⟨x, ag8, hxD⟩ := kS
  obtain ⟨y, hyD, hyU⟩ := mem_closure_iff.mp (frontier_subset_closure ag8)
    D.core D.d9s hxD
  obtain ⟨c, hc⟩ := C.aNT.nonempty
  have hout : (U \ D.vQ).Nonempty :=
    ⟨c, hC hc, fun h => disjoint_left.mp hdis h hc⟩
  have nZ := D.izB hU ⟨y, hyU, hyD⟩ hout
  rwa [inter_comm] at nZ
theorem adsx (C D : nJ g)
    (H : avV g) (T : aaz g C.epsilon)
    (hT : C.boW H T) (hdis : Disjoint D.vQ C.carrier)
    (kS : (frontier (C.carrier ∪ (T.aeA : Set M)) ∩ D.core).Nonempty) :
    (D.aa4 ∩ (C.carrier ∪ (T.aeA : Set M))).Nonempty := by
  have hcenter : C.j9.center ∈ C.j9.carrier :=
    C.j9.abQ C.j9.aay
  have nZ : (C.carrier ∩ (T.aeA : Set M)).Nonempty :=
    ⟨C.j9.center, C.aoh hcenter,
      mem_iUnion.mpr ⟨⟨0, hT.bJc⟩, hT.bPP.symm ▸ hcenter⟩⟩
  exact C.adsG D
    (C.aNT.union nZ T.exT).isPreconnected
    subset_union_left hdis kS
private theorem adsH (D : nJ g)
    {U : Set M} (hU : IsOpen U) (nZ : (D.aa4 ∩ U).Nonempty)
    (aso : ¬ D.aa4 ⊆ U) :
    (frontier U ∩ D.aa4).Nonempty := by
  by_contra h
  have hconn : IsConnected D.aa4 :=
    D.ar5.symm ▸ D.tZ.e9t
  let : Qq D.aa4 := isConnected_iff_connectedSpace.mp hconn
  have hdis : Disjoint (frontier U) D.aa4 :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
  have hclopen := isClopen_preimage_val hU hdis
  obtain ⟨x, hxD, hxU⟩ := nZ
  have kL := hclopen.eq_univ ⟨⟨x, hxD⟩, hxU⟩
  apply aso
  intro y hy
  have hmem : (⟨y, hy⟩ : D.aa4) ∈ Subtype.val ⁻¹' U := by
    rw [kL]
    exact mem_univ _
  exact hmem
theorem adsw :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 10000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C D : nJ g), C.epsilon ≤ ε₀ → D.epsilon = C.epsilon →
        ∀ (H : avV g) (T : aaz g C.epsilon),
          C.boW H T → ∀ b : ℤ, T.shape = .finite 0 b →
          (D.aa4 ∩ (C.carrier ∪ (T.aeA : Set M))).Nonempty →
          (¬ D.aa4 ⊆ C.carrier ∪ (T.aeA : Set M)) →
          ∃ z : M, z ∈ frontier (C.carrier ∪ (T.aeA : Set M)) ∧
            z ∈ frontier (T.b9 b).carrier ∧ z ∈ D.aa4 ∧
            ∃ a : ℝ, |a| = (0.05 : ℝ) * C.epsilon⁻¹ ∧
              a ∈ Ioo (-D.tZ.epsilon⁻¹) D.tZ.epsilon⁻¹ ∧
              range (fun q : aZ => D.tZ.cO (q, a)) ⊆
                (T.b9 b).region ((0.9 : ℝ) * C.epsilon⁻¹) C.epsilon⁻¹ ∧
              at2 D.tZ.carrier D.aa4
                (range (fun q : aZ => D.tZ.cO (q, a))) := by
  obtain ⟨ε₁, hε₁, -, afW⟩ := adsI.{u}
  obtain ⟨ε₂, hε₂, cQ, sO⟩ :=
    d9.pfp.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_right _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C D hε hDC H T hT b hshape nZ aso
  obtain ⟨z, avH, hzD⟩ := adsH D
    (C.rO.union T.aeA.isOpen) nZ aso
  obtain ⟨j, hj, hnext, e6F⟩ := afW C (hε.trans (min_le_left _ _)) H T hT z avH
  have hjb : j = b := by
    have hj' : 0 ≤ j ∧ j ≤ b := by simpa only [hshape, ae6.active, mem_Icc] using hj
    have hn' : ¬ (0 ≤ j + 1 ∧ j + 1 ≤ b) := by
      simpa only [hshape, ae6.active, mem_Icc] using hnext
    omega
  subst j
  have hbε : (T.b9 b).epsilon = C.epsilon := T.aaX b hj
  have hzN : z ∈ frontier (T.b9 b).carrier := by
    rw [(T.b9 b).rO.frontier_eq]
    refine ⟨closure_mono ((T.b9 b).bW9 _ _) e6F, ?_⟩
    intro hz
    exact ((C.rO.union T.aeA.isOpen).frontier_eq ▸ avH).2
      (Or.inr (mem_iUnion.mpr ⟨⟨b, hj⟩, hz⟩))
  obtain ⟨σ, hσ, hsub⟩ := sO (T.b9 b) D.tZ
    (hbε.trans_le (hε.trans (min_le_right _ _)))
    (D.aA0.trans (hDC.trans hbε.symm)) z hzN
    (by simpa only [hbε] using e6F) (D.ar5 ▸ hzD)
  let a := σ * (0.05 : ℝ) * C.epsilon⁻¹
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have hshift : 0 < (0.05 : ℝ) * C.epsilon⁻¹ := mul_pos (by norm_num) hR
  have ha : a ∈ Ioo (-D.tZ.epsilon⁻¹) D.tZ.epsilon⁻¹ := by
    rw [D.aA0, hDC]
    dsimp only [a]
    rcases hσ with rfl | rfl <;> constructor <;> nlinarith
  refine ⟨z, avH, hzN, hzD, a, ?_, ha, ?_, ?_⟩
  · dsimp only [a]
    rcases hσ with rfl | rfl
    · simp only [one_mul, abs_of_pos hshift]
    · rw [neg_one_mul, neg_mul, abs_neg, abs_of_pos hshift]
  · simpa only [hbε] using hsub
  · have hzero : (0 : ℝ) ∈
        Ioo (-D.tZ.epsilon⁻¹) D.tZ.epsilon⁻¹ :=
      ⟨neg_neg_of_pos (inv_pos.mpr D.tZ.epsilon_pos),
        inv_pos.mpr D.tZ.epsilon_pos⟩
    have bvO := D.tZ.fhK
      (fun _ => 0) (fun _ => a) contMDiff_const contMDiff_const (fun _ => hzero) (fun _ => ha)
    rwa [D.tZ.bkT, ← D.ar5] at bvO
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem adsE :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C D : nJ g), C.epsilon ≤ ε₀ → D.epsilon = C.epsilon →
          (D.aa4 ∩ C.carrier).Nonempty →
          (¬ D.aa4 ⊆ C.carrier) →
          C.carrier ⊆ D.carrier ∨
            (C.carrier ∪ D.carrier = connectedComponent C.tZ.center ∧
              Qi (C.carrier ∪ D.carrier)) := by
  obtain ⟨ε₁, hε₁, cQ, sO⟩ := adsA.{u}
  obtain ⟨ε₂, hε₂, _, aRQ⟩ := adsf.{u}
  obtain ⟨ε₃, hε₃, _, kS⟩ := rWs.{u}
  obtain ⟨ε₄, hε₄, _, aiw⟩ :=
    d9.gDq.{u}
  refine ⟨min ε₁ (min ε₂ (min ε₃ ε₄)),
    lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄)),
    ((min_le_left _ _).trans cQ).trans (by norm_num), ?_⟩
  intro M _ _ _ _ _ _ _ g C D hC hDC nZ aso
  have hC₁ := hC.trans (min_le_left _ _)
  have hC₂ := hC.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC₃ := hC.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hC₄ := hC.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨a, _, ha, tW⟩ := sO C D hC₁ hDC nZ aso
  obtain ⟨e, f, heC, hfD, heB, hfB, alI⟩ := aRQ C D hC₂ hDC ha
    (fun q => (tW (mem_range_self q)).1)
  rcases C.pWI D e f
      heC hfD (heB.trans hfB.symm) with ayt | hclosed
  · left
    have jG := C.adsF e alI (heB ▸ tW)
    obtain ⟨x, _, _, cRz, hxD⟩ := kS C D hC₃ nZ aso
    have j4 := aiw C.j9 D.tZ
      (C.afa.trans_le hC₄)
      (D.aA0.trans (hDC.trans C.afa.symm))
      ⟨x, by simpa only [C.afa] using cRz, hxD⟩
    intro y hy
    by_cases eKw : y ∈ C.j9.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹
    · apply D.aEz
      apply j4
      simpa only [C.afa] using subset_closure eKw
    · have aMC := image_mono C.aUF (jG ⟨hy, eKw⟩)
      rw [ayt] at aMC
      rw [← hfD]
      exact image_mono D.a3e aMC
  · exact Or.inr hclosed
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.nJ
theorem adtB :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {B ε : ℝ},
        0 < ε → ε ≤ ε₀ → ∀ S : ℕ → nJ g,
        (∀ n, (S n).aan ≤ B) → (∀ n, (S n).epsilon = ε) →
        ¬ ∀ n, (S n).carrier ⊆ (S (n + 1)).carrier ∧
          (frontier (S n).carrier ∩ (S (n + 1)).vQ).Nonempty := by
  obtain ⟨ε₀, hε₀, cQ, hstep⟩ := adtC.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g B ε hεpos hε S hB aap aF5
  obtain ⟨p, hp0⟩ := (S 0).aA1
  have hp : ∀ n, p ∈ (S n).carrier := by
    intro n
    induction n with
    | zero => exact (S 0).aWy hp0
    | succ n ih => exact (aF5 n).1 ih
  let D := (S 0).connection
  have am1 : 0 < B := (S 0).axN.trans_le (hB 0)
  have hscalar : 0 < D.aF p := (S 0).ahx p (hp 0)
  let δ : ℝ := (0.38 : ℝ) * (B * D.aF p) ^ (-1 / 2 : ℝ) * ε⁻¹
  let U : ℝ := B * D.aF p ^ (-1 / 2 : ℝ)
  have hδ : 0 < δ :=
    mul_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (mul_pos am1 hscalar) _)) (inv_pos.mpr hεpos)
  have hU : 0 < U := mul_pos am1 (Real.rpow_pos_of_pos hscalar _)
  let r : ℕ → ℝ≥0∞ := fun n => ⨅ z ∈ (S n).carrierᶜ, g.edist p z
  have hbound (n : ℕ) : r n ≤ ENNReal.ofReal U := by
    obtain ⟨q, hq, _⟩ := (aF5 n).2
    have hout : q ∈ (S n).carrierᶜ := ((S n).rO.frontier_eq ▸ hq).2
    have hd := (S n).pes (hB n) (hp n) (frontier_subset_closure hq)
    rw [(S n).connection.aMm D p] at hd
    exact (iInf_le_of_le q (iInf_le _ hout)).trans hd
  have hgrowth (n : ℕ) : r n + ENNReal.ofReal δ ≤ r (n + 1) := by
    have jg := ((S (n + 1)).adr9 D (hB (n + 1)) (hp (n + 1))).2.2
    have cO8 : ENNReal.ofReal δ ≤ ENNReal.ofReal
        ((0.38 : ℝ) * (S (n + 1)).tZ.scale * ε⁻¹) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left jg.le (by norm_num)) (inv_pos.mpr hεpos).le
    exact (add_le_add le_rfl cO8).trans
      (hstep hεpos hε (S n) (S (n + 1)) (aap n) (aap (n + 1))
        (aF5 n).1 (aF5 n).2 (hp n))
  have hnat (n : ℕ) : ENNReal.ofReal ((n : ℝ) * δ) ≤ r n := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero]; exact zero_le
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) hδ.le) hδ.le]
      exact (add_le_add ih le_rfl).trans (hgrowth n)
  obtain ⟨n, hn⟩ := exists_nat_gt (U / δ)
  have hnum : U < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  have hlt : ENNReal.ofReal U < ENNReal.ofReal ((n : ℝ) * δ) :=
    (ENNReal.ofReal_lt_ofReal_iff (hU.trans hnum)).mpr hnum
  exact (not_lt_of_ge ((hnat n).trans (hbound n))) hlt
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
open Classical in
theorem aaz.gfP :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      ∀ a b : ℤ, C.shape = ae6.finite a b →
        let L := epsilon⁻¹
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        let F : M → ℝ := fun x =>
          if x ∈ (C.b9 a).carrier then
            ((C.b9 a).dD x).2 else L
        ∀ (R : d9 g), R.epsilon = epsilon →
          R.center ∈ closure ((C.b9 b).region 0 L) →
          R.center ∉ U →
          ∀ f : aZ → ℝ,
            (∀ q, -(3 * L / 10) < f q ∧ f q < -(L / 5)) →
            Set.range (fun q : aZ =>
              (C.b9 b).cO (q, 3 * L / 4)) =
              Set.range (fun q : aZ =>
                R.cO (q, f q)) →
            (∀ q : aZ,
              7 * L / 10 < F ((C.b9 b).cO (q, 3 * L / 4))) ∧
            (∀ (q : aZ) (s : ℝ),
              -L < s → s ≤ -(L / 20) →
              R.cO (q, s) ∈ U ∧
                -(L / 5) < F (R.cO (q, s))) := by
  let B0 : ℝ := Real.sqrt 2 * (Real.pi + 1)
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  have hden : 0 < 10000 * (B0 + Real.pi + 1) := by positivity
  obtain ⟨es, agR, diu, jg⟩ :=
    d9.b1i.{u} (α := (1 / 1000 : ℝ))
      (by norm_num)
  obtain ⟨ea, hapos, _, mJ⟩ :=
    d9.ieC.{u}
      (η := (1 / 1000 : ℝ)) (by norm_num)
  obtain ⟨ek, hkpos, _, lP⟩ :=
    aaz.kwo.{u}
  refine ⟨min es (min ea (min ek (min (1 / 10000)
    (1 / (10000 * (B0 + Real.pi + 1)))))),
    lt_min agR (lt_min hapos (lt_min hkpos
      (lt_min (by norm_num) (div_pos zero_lt_one hden)))),
    (min_le_left _ _).trans diu, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C hepsilon a b hshape
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let L : ℝ := epsilon⁻¹
  let N := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let F : M → ℝ := fun x => if x ∈ N.carrier then (N.dD x).2 else L
  dsimp only
  intro R heR hy hout f hf r7
  change R.center ∈ closure (B.region 0 L) at hy
  change R.center ∉ U at hout
  change range (fun q : aZ => B.cO (q, 3 * L / 4)) =
    range (fun q : aZ => R.cO (q, f q)) at r7
  change (∀ q : aZ, 7 * L / 10 < F (B.cO (q, 3 * L / 4))) ∧
    (∀ (q : aZ) (s : ℝ), -L < s → s ≤ -(L / 20) →
      R.cO (q, s) ∈ U ∧ -(L / 5) < F (R.cO (q, s)))
  rcases le_min_iff.mp hepsilon with ⟨hes, hrest⟩
  rcases le_min_iff.mp hrest with ⟨hea, hrest⟩
  rcases le_min_iff.mp hrest with ⟨hek, hrest⟩
  rcases le_min_iff.mp hrest with ⟨aZV, c6k⟩
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb : b ∈ C.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
  have heN : N.epsilon = epsilon := C.aaX a ha
  have heB : B.epsilon = epsilon := C.aaX b hb
  have aqp : 0 < epsilon := heN ▸ N.epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have hNU : N.carrier ⊆ U := fun _ hx => mem_iUnion₂.mpr ⟨a, ha, hx⟩
  have hBU : B.carrier ⊆ U := fun _ hx => mem_iUnion₂.mpr ⟨b, hb, hx⟩
  have hyN : R.center ∉ N.carrier := fun hx => hout (hNU hx)
  have hyB : R.center ∉ B.carrier := fun hx => hout (hBU hx)
  have rSv : R.center ∈ closure (B.region 0 B.epsilon⁻¹) := by
    simpa only [heB] using hy
  have aL7 (x : M) (hx : x ∈ N.carrier) : F x = (N.dD x).2 := by
    simp only [F, if_pos hx]
  have ayo (x : M) (hx : x ∉ N.carrier) : F x = L := by
    simp only [F, if_neg hx]
  have hI1 := C.eFl hshape
  change ContinuousOn F U ∧ (∀ x ∈ U, F x ∈ Ioc (-L) L) ∧ _ at hI1
  obtain ⟨bzN, fOo, _⟩ := hI1
  obtain ⟨lo, hlo, c6n, hKcompact, hcover⟩ := lP C hek a b hshape
  let K : Set M := ⋃ i ∈ C.shape.active,
    (C.b9 i).cO '' (univ ×ˢ Icc (lo i) (3 * L / 4))
  change IsCompact K at hKcompact
  change U = (K ∪ N.region (-L) (lo a)) ∪ B.region (3 * L / 4) L at hcover
  rw [c6n] at hcover
  have hKsub : K ⊆ U := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    rcases hxi with ⟨z, hz, rfl⟩
    refine mem_iUnion₂.mpr ⟨i, hi, (C.b9 i).acj ?_⟩
    refine ⟨mem_univ _, ?_, ?_⟩ <;> rw [C.aaX i hi]
    · exact (hlo i hi).1.trans_le hz.2.1
    · change z.2 < L
      linarith [hz.2.2]
  have aB9 : IsClosed K := hKcompact.isClosed
  have cFv : IsOpen U :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (C.b9 i).rO
  have aed : (B0 + Real.pi + 1) * epsilon ≤ 1 / 10000 := by
    have h := (le_div_iff₀ hden).mp c6k
    nlinarith only [h]
  have nqB : B0 * epsilon ≤ 1 / 10000 := by
    nlinarith only [aed, aqp, mul_pos Real.pi_pos aqp]
  have dvP : B0 ≤ L / 10000 := by
    calc
      B0 ≤ (1 / 10000) / epsilon := (le_div_iff₀ aqp).mpr nqB
      _ = L / 10000 := by dsimp only [L]; ring
  have csM : (999 : ℝ) / 1000 ≤ Real.sqrt (1 - epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [aZV])
  have cZW : Real.sqrt (1 + epsilon) ≤ (1001 : ℝ) / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [aZV]⟩
  have evz : 0 < Real.sqrt (1 - epsilon) := by linarith
  have rSw : 0 < Real.sqrt (1 + epsilon) := Real.sqrt_pos.mpr (by linarith)
  have aE3 (A D : d9 g) (heA : A.epsilon = epsilon)
      (heD : D.epsilon = epsilon) (hAD : (A.carrier ∩ D.carrier).Nonempty)
      (x y : M) (t : ℝ) (ht : 0 ≤ t)
      (hdist : g.edist x y ≤
        ENNReal.ofReal (A.scale * Real.sqrt (1 + epsilon) * t)) :
      |D.aDE x - D.aDE y| ≤ (101 / 100 : ℝ) * t := by
    obtain ⟨z, hzA, hzD⟩ := hAD
    have hratio := (jg D A (by rw [heD]; exact hes)
      (by rw [heA]; exact hes) ⟨z, hzD, hzA⟩).2
    have nqC : A.scale ≤ (1001 / 1000 : ℝ) * D.scale := by
      apply (div_le_iff₀ D.iO).mp
      linarith only [(abs_lt.mp hratio).2]
    have hcoeff : A.scale * Real.sqrt (1 + epsilon) ≤
        (101 / 100 : ℝ) * (D.scale * Real.sqrt (1 - epsilon)) := by
      calc
        _ ≤ ((1001 / 1000 : ℝ) * D.scale) * (1001 / 1000) :=
          mul_le_mul nqC cZW (Real.sqrt_nonneg _)
            (mul_nonneg (by norm_num) D.iO.le)
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left csM D.iO.le
          linarith only [h, D.iO]
    have ahb := D.ctK x y
    rw [heD] at ahb
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg A.iO.le rSw.le) ht)).mp (ahb.trans hdist)
    have abK : D.scale * Real.sqrt (1 - epsilon) *
        |D.aDE x - D.aDE y| ≤
        (D.scale * Real.sqrt (1 - epsilon)) * ((101 / 100 : ℝ) * t) := by
      calc
        _ ≤ A.scale * Real.sqrt (1 + epsilon) * t := hreal
        _ ≤ ((101 / 100 : ℝ) * (D.scale * Real.sqrt (1 - epsilon))) * t :=
          mul_le_mul_of_nonneg_right hcoeff ht
        _ = _ := by ring
    exact (mul_le_mul_iff_right₀ (mul_pos D.iO evz)).mp abK
  have rSx (x : M) (hx : x ∈ N.carrier) : N.aDE x = L - |F x| := by
    rw [aL7 x hx]
    simp only [d9.aDE, if_pos hx, heN, L]
  have rSy : N.aDE R.center = 0 := by
    simp only [d9.aDE, if_neg hyN]
  have rSz (x : M) (hx : x ∈ N.carrier) : |F x| < L := by
    rw [aL7 x hx]
    apply abs_lt.mpr
    simpa only [heN, L, mem_Ioo] using (N.aa3 x hx).2
  have nqD (x : M) (hx : x ∈ B.carrier) :
      g.edist x R.center ≤ ENNReal.ofReal
        (B.scale * Real.sqrt (1 + epsilon) *
          (L - (B.dD x).2 + B0)) := by
    simpa only [heB, L, B0] using B.dRq hx rSv hyB
  let Q : Set M := B.region (L / 2) L
  have a1B : Q ⊆ U := fun _ hx => hBU hx.1
  have rSA (x : M) (hx : x ∈ Q) : 2 * L / 5 < |F x| := by
    by_cases hxN : x ∈ N.carrier
    · have hup := nqD x hx.1
      have ht : 0 ≤ L - (B.dD x).2 + B0 := by
        linarith [hx.2.2]
      have hd := aE3 B N heB heN ⟨x, hx.1, hxN⟩ x R.center
        (L - (B.dD x).2 + B0) ht hup
      rw [rSx x hxN, rSy, sub_zero,
        abs_of_nonneg (sub_nonneg.mpr (rSz x hxN).le)] at hd
      linarith only [hd, dvP, hL, hx.2.1]
    · rw [ayo x hxN, abs_of_pos hL]
      linarith
  have dss : Q = B.cO '' (univ ×ˢ Ioo (L / 2) L) := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨B.dD x, ⟨mem_univ _, hx.2⟩, B.an7 hx.1⟩
    · rintro x ⟨z, hz, rfl⟩
      have hzs : z.2 ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
        rw [heB]
        change -L < z.2 ∧ z.2 < L
        exact ⟨by linarith [hz.2.1], hz.2.2⟩
      refine ⟨B.acj ⟨mem_univ _, hzs⟩, ?_⟩
      rw [B.aon z hzs]
      exact hz.2
  have adgU : IsConnected Q := by
    rw [dss]
    apply (isConnected_univ.prod (isConnected_Ioo (by linarith : L / 2 < L))).image
    apply B.acz.continuousOn.mono
    intro z hz
    refine ⟨mem_univ _, ?_, ?_⟩ <;> rw [heB]
    · change -L < z.2
      linarith [hz.2.1]
    · exact hz.2.2
  have hQzero (x : M) (hx : x ∈ Q) : F x ≠ 0 := by
    intro hz
    have h := rSA x hx
    rw [hz, abs_zero] at h
    linarith
  have fXh (x : M) (hx : x ∈ Q) : 0 < F x := by
    rcases adgU.2.mapsTo_Ioi_or_Iio (bzN.mono a1B) hQzero with hp | hn
    · exact hp hx
    · exfalso
      by_cases nqE : a = b
      · have hxN : x ∈ N.carrier := by simpa only [N, B, nqE] using hx.1
        have hh : F x = (B.dD x).2 := by
          rw [aL7 x hxN]
          simp only [N, B, nqE]
        have abH : F x < 0 := hn hx
        rw [hh] at abH
        linarith [hx.2.1]
      have jCb : a < b := lt_of_le_of_ne hab nqE
      obtain ⟨c, hc, hdisjoint⟩ := C.bcp a ha b hb jCb
      change c ∈ Ioo (-L) 0 at hc
      change Disjoint B.carrier (N.region (-L) c) at hdisjoint
      let S : Set M := N.cO '' (univ ×ˢ Icc c (-(2 * L / 5)))
      have rSB : -N.epsilon⁻¹ < c := by simpa only [heN] using hc.1
      have rSC : -(2 * L / 5) < N.epsilon⁻¹ := by rw [heN]; change _ < L; linarith
      have aNE : IsClosed S := (N.aOz rSB rSC).isClosed
      have hSsub : S ⊆ N.carrier := by
        rintro z ⟨w, hw, rfl⟩
        exact N.acj
          ⟨mem_univ _, rSB.trans_le hw.2.1, hw.2.2.trans_lt rSC⟩
      have hQS : Q ⊆ S := by
        intro z hz
        have bLR : F z < 0 := hn hz
        have hzN : z ∈ N.carrier := by
          by_contra byN
          rw [ayo z byN] at bLR
          linarith
        have nW : c ≤ (N.dD z).2 := by
          by_contra hnot
          apply (Set.disjoint_left.mp hdisjoint) hz.1
          refine ⟨hzN, ?_, lt_of_not_ge hnot⟩
          simpa only [heN] using (N.aa3 z hzN).2.1
        have tW : (N.dD z).2 ≤ -(2 * L / 5) := by
          have h := rSA z hz
          rw [abs_of_neg bLR, aL7 z hzN] at h
          linarith
        exact ⟨N.dD z, ⟨mem_univ _, nW, tW⟩,
          N.an7 hzN⟩
      have hyQ : R.center ∈ closure Q := by
        have h := B.lnu rSv hyB
          (a := L / 2) (by rw [heB]; change _ < L; linarith)
        simpa only [heB] using h
      exact hyN (hSsub (closure_minimal hQS aNE hyQ))
  have sO : 3 * L / 4 ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
    rw [heB]
    change -L < 3 * L / 4 ∧ 3 * L / 4 < L
    constructor <;> linarith
  have fO (q : aZ) : 7 * L / 10 < F (B.cO (q, 3 * L / 4)) := by
    let x := B.cO (q, 3 * L / 4)
    have hxB : x ∈ B.carrier := B.acj ⟨mem_univ _, sO⟩
    have hh : (B.dD x).2 = 3 * L / 4 := by
      dsimp only [x]
      rw [B.aon (q, 3 * L / 4) sO]
    have hxQ : x ∈ Q := ⟨hxB, by rw [hh]; constructor <;> linarith⟩
    have mo : 0 < F x := fXh x hxQ
    by_cases hxN : x ∈ N.carrier
    · have hup := nqD x hxB
      rw [hh] at hup
      have hd := aE3 B N heB heN ⟨x, hxB, hxN⟩ x R.center
        (L - 3 * L / 4 + B0) (by linarith) hup
      rw [rSx x hxN, rSy, sub_zero,
        abs_of_nonneg (sub_nonneg.mpr (rSz x hxN).le), abs_of_pos mo] at hd
      change 7 * L / 10 < F x
      linarith only [hd, dvP, hL]
    · change 7 * L / 10 < F x
      rw [ayo x hxN]
      linarith
  have hcR := (R.aDr R.center).mp R.aay
  have adgV : (B.carrier ∩ R.carrier).Nonempty := by
    obtain ⟨z, hzR, hzB⟩ := mem_closure_iff.mp hy R.carrier R.rO hcR.1
    exact ⟨z, hzB.1, hzR⟩
  have adgW : R.aDE R.center = L := by
    simp only [d9.aDE, if_pos hcR.1, hcR.2, abs_zero, sub_zero, heR, L]
  have adgX (x : M) (hx : x ∈ closure (B.region 0 L))
      (atQ : x ∉ B.carrier) :
      g.edist x R.center ≤ ENNReal.ofReal (B.scale * Real.sqrt (1 + epsilon) * B0) := by
    let cB := B.scale * Real.sqrt (1 + epsilon)
    have hcB : 0 < cB := mul_pos B.iO rSw
    have hbound (d : ℝ) (hd : 0 < d) :
        g.edist x R.center ≤ ENNReal.ofReal (cB * (d + B0)) := by
      have hxB : x ∈ closure (B.region 0 B.epsilon⁻¹) := by
        simpa only [heB] using hx
      have htail := B.lnu hxB atQ
        (a := L - d) (by rw [heB]; change _ < L; linarith)
      have hsub : B.region (L - d) B.epsilon⁻¹ ⊆
          {z | g.edist z R.center ≤ ENNReal.ofReal (cB * (d + B0))} := by
        intro z hz
        have h := nqD z hz.1
        exact h.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (by linarith [hz.2.1]) hcB.le))
      have hclosed : IsClosed
          {z | g.edist z R.center ≤ ENNReal.ofReal (cB * (d + B0))} :=
        isClosed_le (continuous_id.edist continuous_const) continuous_const
      exact closure_minimal hsub hclosed htail
    have hfinite : g.edist x R.center ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 zero_lt_one)
    have hreal (d : ℝ) (hd : 0 < d) :
        (g.edist x R.center).toReal ≤ cB * (d + B0) := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound d hd)
      rwa [ENNReal.toReal_ofReal (mul_nonneg hcB.le (by positivity))] at h
    have abE : (g.edist x R.center).toReal ≤ cB * B0 := by
      apply le_of_forall_pos_le_add
      intro d hd
      calc
        _ ≤ cB * (d / cB + B0) := hreal (d / cB) (div_pos hd hcB)
        _ = cB * B0 + d := by field_simp [hcB.ne']; ring
    apply (ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (mul_nonneg hcB.le hB0.le)]
    exact abE
  have adgY (x : M) (hx : x ∈ closure (B.region 0 L)) (atQ : x ∉ U) :
      x ∈ R.carrier ∧ |(R.dD x).2| < L / 100 := by
    have hup := adgX x hx (fun hxB => atQ (hBU hxB))
    have hd := aE3 B R heB heR adgV x R.center B0 hB0.le hup
    rw [adgW] at hd
    have hxR : x ∈ R.carrier := by
      by_contra iVi
      rw [show R.aDE x = 0 by
        simp only [d9.aDE, if_neg iVi], zero_sub,
        abs_neg, abs_of_pos hL] at hd
      linarith only [hd, dvP, hL]
    refine ⟨hxR, ?_⟩
    have hdx : R.aDE x = L - |(R.dD x).2| := by
      simp only [d9.aDE, if_pos hxR, heR, L]
    rw [hdx, show (L - |(R.dD x).2|) - L =
      -|(R.dD x).2| by ring, abs_neg, abs_abs] at hd
    linarith only [hd, dvP, hL]
  have ju (q : aZ) (t : ℝ) (ht : t ∈ Ioo (-L) L)
      (hxN : R.cO (q, t) ∈ N.carrier) :
      DifferentiableAt ℝ
          (fun r => (N.dD (R.cO (q, r))).2) t ∧
        |deriv (fun r => (N.dD (R.cO (q, r))).2) t| ≤
          (101 / 100 : ℝ) := by
    have hz : (q, t) ∈ R.acG := by
      refine ⟨mem_univ _, ?_⟩
      simpa only [heR] using ht
    have hm := R.acz.contMDiffAt (R.aJf.mem_nhds hz)
    have hi := N.afX.contMDiffAt (N.rO.mem_nhds hxN)
    have hp : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun r : ℝ => (q, r)) t := contMDiffAt_const.prodMk contMDiffAt_id
    refine ⟨mdifferentiableAt_iff_differentiableAt.mp
      ((contMDiffAt_snd.comp t (hi.comp t (hm.comp t hp))).mdifferentiableAt (by simp)), ?_⟩
    have hxR : R.cO (q, t) ∈ R.carrier := R.acj hz
    have hratio := (jg N R (by rw [heN]; exact hes)
      (by rw [heR]; exact hes) ⟨R.cO (q, t), hxN, hxR⟩).2
    have hr : R.scale / N.scale ≤ 2 := by linarith [(abs_lt.mp hratio).2]
    obtain ⟨sigma, oO, mD⟩ := mJ R N
      (by rw [heR]; exact hea) (by rw [heN]; exact hea)
      (R.cO (q, t)) hxR hxN
    have he := R.kxr N hz hxN (τ := (1 / 1000 : ℝ))
      oO (by norm_num)
      hratio.le hr (by simpa only [mul_assoc] using mD.le)
    have nqF : |sigma| = 1 := by
      rcases oO with rfl | rfl <;> norm_num
    have adp := abs_add_le
      (deriv (fun r => (N.dD (R.cO (q, r))).2) t - sigma) sigma
    rw [sub_add_cancel, nqF] at adp
    linarith only [he, adp]
  have hbase (q : aZ) :
      R.cO (q, f q) ∈ U ∧ 7 * L / 10 < F (R.cO (q, f q)) := by
    have hx : R.cO (q, f q) ∈
        range (fun p : aZ => B.cO (p, 3 * L / 4)) := by
      rw [r7]
      exact mem_range_self q
    obtain ⟨p, hp⟩ := hx
    rw [← hp]
    exact ⟨hBU (B.acj ⟨mem_univ _, sO⟩), fO p⟩
  refine ⟨fO, ?_⟩
  intro q s bkN btx
  let I : Set ℝ := uIcc (f q) s
  let gamma : ℝ → M := fun t => R.cO (q, t)
  have u7 (t : ℝ) (ht : t ∈ I) : -L < t ∧ t ≤ -(L / 20) := by
    change t ∈ uIcc (f q) s at ht
    rcases le_total (f q) s with hfs | hsf
    · rw [uIcc_of_le hfs] at ht
      exact ⟨by linarith [(hf q).1, ht.1], ht.2.trans btx⟩
    · rw [uIcc_of_ge hsf] at ht
      exact ⟨bkN.trans_le ht.1, by linarith [(hf q).2, ht.2]⟩
  have aa9 (t : ℝ) (ht : t ∈ I) : t ∈ Ioo (-L) L :=
    ⟨(u7 t ht).1, by linarith [(u7 t ht).2]⟩
  have uj (t : ℝ) (ht : t ∈ I) : |t - f q| < 4 * L / 5 := by
    apply abs_lt.mpr
    constructor <;> linarith [(u7 t ht).1, (u7 t ht).2, (hf q).1, (hf q).2]
  have rSD : ContinuousOn gamma (Ioo (-L) L) := by
    apply R.acz.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
    intro t ht
    exact ⟨mem_univ _, by simpa only [heR, L, id_eq] using ht⟩
  have kN : ContinuousOn gamma I := rSD.mono aa9
  have rSE (t : ℝ) (ht : t ∈ I)
      (hprefix : MapsTo gamma (uIcc (f q) t) U) : -L / 5 < F (gamma t) := by
    have hsub : uIcc (f q) t ⊆ I := uIcc_subset_uIcc_left ht
    have hbound : |F (gamma t) - F (gamma (f q))| ≤
        (101 / 100 : ℝ) * |t - f q| := by
      apply Real.rQZ
        (f := fun r => F (gamma r))
        (c := L) (k := (101 / 100 : ℝ))
        (bzN.comp (kN.mono hsub) hprefix) (by norm_num)
      · intro r hr
        exact (fOo _ (hprefix hr)).2
      · intro r hr hbelow
        have hrI : r ∈ I := hsub (uIoo_subset_uIcc_self hr)
        have rSF := aa9 r hrI
        have hrN : gamma r ∈ N.carrier := by
          by_contra mOj
          rw [ayo _ mOj] at hbelow
          exact lt_irrefl _ hbelow
        have hc := rSD.continuousAt (isOpen_Ioo.mem_nhds rSF)
        have hmem : ∀ᶠ v in 𝓝 r, gamma v ∈ N.carrier :=
          hc.eventually (N.rO.mem_nhds hrN)
        have heq : (fun v => F (gamma v)) =ᶠ[𝓝 r]
            (fun v => (N.dD (R.cO (q, v))).2) := by
          filter_upwards [hmem] with v hv
          exact aL7 _ hv
        have hd := ju q r rSF hrN
        refine ⟨hd.1.congr_of_eventuallyEq heq, ?_⟩
        rw [heq.deriv_eq]
        exact hd.2
    have hstrict := hbound.trans_lt
      (mul_lt_mul_of_pos_left (uj t ht) (by norm_num : (0 : ℝ) < 101 / 100))
    have hstart : 7 * L / 10 < F (gamma (f q)) := (hbase q).2
    linarith only [(abs_lt.mp hstrict).1, hstart, hL]
  let Z : Set M := K ∪ closure (B.region (3 * L / 4) L)
  have b4N : IsClosed Z := aB9.union isClosed_closure
  have anG : Z ∩ gamma '' I ⊆ U := by
    rintro x ⟨hx, t, ht, rfl⟩
    rcases hx with hxK | eWa
    · exact hKsub hxK
    · by_contra atQ
      have hxpos : gamma t ∈ closure (B.region 0 L) := by
        apply closure_mono (s := B.region (3 * L / 4) L) ?_ eWa
        intro z hz
        exact ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
      have cQ := (adgY (gamma t) hxpos atQ).2
      have yQ : (R.dD (gamma t)).2 = t := by
        dsimp only [gamma]
        rw [R.aon (q, t) (by simpa only [heR] using aa9 t ht)]
      rw [yQ] at cQ
      linarith [(abs_lt.mp cQ).1, (u7 t ht).2]
  have crW (t : ℝ) (ht : t ∈ I) (hp : MapsTo gamma (uIcc (f q) t) U) :
      gamma t ∈ Z := by
    have tW := rSE t ht hp
    have hx := hp right_mem_uIcc
    rw [hcover] at hx
    rcases hx with (hxK | hxneg) | hxpos
    · exact Or.inl hxK
    · have nW : F (gamma t) < -L / 2 := by
        rw [aL7 _ hxneg.1]
        exact hxneg.2.2
      linarith
    · exact Or.inr (subset_closure hxpos)
  have abf : MapsTo gamma I U :=
    kN.rQE cFv b4N (hbase q).1 anG crW
  refine ⟨abf right_mem_uIcc, ?_⟩
  simpa only [neg_div, gamma] using rSE s right_mem_uIcc abf
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
open Classical in
theorem adhu :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a0 b0 : ℤ}
        (_ : C.shape = ae6.finite a0 b0), epsilon ≤ oB →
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
        connectedComponentIn (U \ S i t)
          ((C.b9 i).cO (q0 i, (t - L) / 2))
      let bmJ : ℤ → ℝ → Set M := fun i t =>
        connectedComponentIn (U \ S i t)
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
  obtain ⟨cQE, he1, hc1, abp⟩ := adhy.{u}
  obtain ⟨lmm, he2, _, ix8⟩ := kxv.{u}
  refine ⟨min cQE lmm, lt_min he1 he2, (min_le_left _ _).trans hc1, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a0 b0 hshape hepsilon k hk
  let L := epsilon⁻¹
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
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
  let bkH : ℤ → ℝ → Set M := fun i t => connectedComponentIn (U \ S i t)
    ((C.b9 i).cO (q0 i, (t - L) / 2))
  let bmJ : ℤ → ℝ → Set M := fun i t => connectedComponentIn (U \ S i t)
    ((C.b9 i).cO (q0 i, (t + L) / 2))
  let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
    ((C.b9 i).carrier ∩
      (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ)) ∩
      (if i + 1 ∈ C.shape.active then bkH i b else univ) else ∅
  obtain ⟨e, A, D, m, p, he, ca0, lmn, hshift, lmo, lmp, sW⟩ :=
    abp C (hepsilon.trans (min_le_left _ _))
  obtain ⟨F, B, c, hFk, hBk, hrec, fO, hmono, _, j4, jG⟩ :=
    PoincareMT.oQl hL A D m p ca0 lmn
      hshift lmo lmp k
  obtain ⟨H, hH⟩ := ix8 C hshape (hepsilon.trans (min_le_right _ _))
  obtain ⟨W', lmq, cIi, amu, _, hWU, d70, fN2, _⟩ :=
    C.adhz hshape H hH a b ha hab hb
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
  have hC7 := C.adhn hshape H hH e A D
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
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.ac7E :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (C : nJ g) (D : aaz g C.epsilon) {a b : ℤ},
      D.shape = ae6.finite a b →
      C.epsilon ≤ oB →
      D.b9 a = C.j9 →
      (∀ i ∈ D.shape.active, (D.b9 i).IsSeparating) →
      (∀ i ∈ D.shape.active, a < i → (D.b9 i).center ∉ C.carrier) →
      (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
        closure ((D.b9 i).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) ⊆
            (D.b9 (i + 1)).carrier ∧
          closure ((D.b9 (i + 1)).region
              (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier) →
      ∀ (N : d9 g),
      N ∈ D.axq →
      N.epsilon = C.epsilon →
      N.center ∈ closure ((D.b9 b).region 0 C.epsilon⁻¹) →
      N.center ∉ C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) →
      ∃ (R : d9 g) (E : aaz g C.epsilon),
        (R = N ∨ R = N.reverse) ∧
        R.btt N ∧
        E.shape = ae6.finite a (b + 1) ∧
        E.axq = D.axq ∧
        E.b9 = Function.update D.b9 (b + 1) R ∧
        E.b9 a = C.j9 ∧
        (∀ i ∈ E.shape.active, (E.b9 i).IsSeparating) ∧
        (∀ i ∈ E.shape.active, a < i → (E.b9 i).center ∉ C.carrier) ∧
        (∀ i ∈ E.shape.active, i + 1 ∈ E.shape.active →
          closure ((E.b9 i).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) ⊆
              (E.b9 (i + 1)).carrier ∧
            closure ((E.b9 (i + 1)).region
                (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) ⊆ (E.b9 i).carrier) := by
  classical
  obtain ⟨bFO, hF, bxR, yI⟩ :=
    aaz.oQB.{u}
  obtain ⟨avU, hS, _, bCO⟩ :=
    d9.ac7F.{u}
  refine ⟨min bFO avU, lt_min hF hS,
    (min_le_left _ _).trans bxR, ?_⟩
  intro M _ _ _ _ _ _ g C D a b hshape he hstart hsep hout aG2
    N hsource hepsilon hy aoF
  have aaD (i : ℤ) : i ∈ D.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  obtain ⟨i0, hi0⟩ := D.aBj
  have hab : a ≤ b := ((aaD i0).mp hi0).1.trans ((aaD i0).mp hi0).2
  have ha : a ∈ D.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb : b ∈ D.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
  have rO2 : N.center ∉ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) :=
    fun hx => aoF (Or.inr hx)
  have fWS : N.center ∉ C.carrier := fun hx => aoF (Or.inl hx)
  have lrj : N.center ∉ (D.b9 b).carrier :=
    fun hx => rO2 (mem_iUnion₂.mpr ⟨b, hb, hx⟩)
  have hlast : (D.b9 b).epsilon = C.epsilon := D.aaX b hb
  have ePw : N.IsSeparating :=
    bCO (D.b9 b) N
      (by rw [hlast]; exact he.trans (min_le_right _ _))
      (hepsilon.trans hlast.symm) (hsep b hb)
      (by simpa only [hlast] using hy) lrj
  obtain ⟨R, E, atG, aeG, e53, bWQ, e54, nni⟩ :=
    yI D hshape (he.trans (min_le_left _ _)) hsep aG2
      N hsource hepsilon hy rO2
  have hRc : R.center = N.center := aeG.2.2.1
  have hRs : R.lK = N.lK := aeG.2.2.2.2.1
  have ac7G : R.IsSeparating := by
    simpa only [d9.IsSeparating, hRc, hRs] using ePw
  have i5k : E.b9 (b + 1) = R := by
    rw [e54, Function.update_self]
  have cJT {i : ℤ} (hi : i ∈ D.shape.active) : E.b9 i = D.b9 i := by
    have hib : i ≤ b := ((aaD i).mp hi).2
    have hine : i ≠ b + 1 := by omega
    rw [e54, Function.update_of_ne hine]
  have rO3 (i : ℤ) : i ∈ E.shape.active ↔ i ∈ Icc a (b + 1) := by
    rw [e53]
    rfl
  refine ⟨R, E, atG, aeG, e53, bWQ, e54,
    (cJT ha).trans hstart, ?_, ?_, nni⟩
  · intro i hi
    by_cases dKI : i = b + 1
    · rw [dKI, i5k]
      exact ac7G
    · rcases (rO3 i).mp hi with ⟨hia, hib⟩
      have hio : i ∈ D.shape.active := (aaD i).mpr ⟨hia, by omega⟩
      rw [cJT hio]
      exact hsep i hio
  · intro i hi hai
    by_cases dKI : i = b + 1
    · rw [dKI, i5k, hRc]
      exact fWS
    · rcases (rO3 i).mp hi with ⟨hia, hib⟩
      have hio : i ∈ D.shape.active := (aaD i).mpr ⟨hia, by omega⟩
      rw [cJT hio]
      exact hout i hio hai
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem e55 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (A D : d9 g),
      A.epsilon ≤ oB → D.epsilon = A.epsilon →
      ∀ (q : aZ) (s0 s1 sigma c d : ℝ),
        s0 ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
        s1 ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
        (sigma = 1 ∨ sigma = -1) →
        A.cO (q, s0) ∈ D.carrier →
        0 < sigma * (D.scale * mvfderiv (𝓡 3)
          (fun x => (D.dD x).2) (A.cO (q, s0))
          (A.aMA (A.cO (q, s0)))) →
        -D.epsilon⁻¹ < c → d < D.epsilon⁻¹ →
        (∀ t ∈ uIcc s0 s1,
          c ≤ (D.dD (A.cO (q, s0))).2 +
              sigma * (t - s0) - (1 / 100 : ℝ) * |t - s0| ∧
            (D.dD (A.cO (q, s0))).2 +
                sigma * (t - s0) + (1 / 100 : ℝ) * |t - s0| ≤ d) →
        ∀ t ∈ uIcc s0 s1,
          A.cO (q, t) ∈ D.carrier ∧
          (D.dD (A.cO (q, t))).2 ∈ Icc c d ∧
          |(D.dD (A.cO (q, t))).2 -
              (D.dD (A.cO (q, s0))).2 -
                sigma * (t - s0)| ≤ (1 / 100 : ℝ) * |t - s0| ∧
          0 < sigma * (D.scale * mvfderiv (𝓡 3)
            (fun x => (D.dD x).2) (A.cO (q, t))
            (A.aMA (A.cO (q, t)))) := by
  obtain ⟨es, agR, diu, jg⟩ :=
    b1i.{u} (α := (1 / 1000 : ℝ)) (by norm_num)
  obtain ⟨eo, ggi, _, aAg⟩ :=
    e56.{u} (η := (1 / 1000 : ℝ))
      (by constructor <;> norm_num)
  refine ⟨min es eo, lt_min agR ggi, (min_le_left _ _).trans diu, ?_⟩
  intro M _ _ _ _ _ _ g A D hA he q s0 s1 sigma c d
    hs0 hs1 oO hstart hsign hc hd adjK
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  have hAs : A.epsilon ≤ es := hA.trans (min_le_left _ _)
  have hDs : D.epsilon ≤ es := by rw [he]; exact hAs
  have hAo : A.epsilon ≤ eo := hA.trans (min_le_right _ _)
  have hDo : D.epsilon ≤ eo := by rw [he]; exact hAo
  let I : Set ℝ := uIcc s0 s1
  let gamma : ℝ → M := fun t => A.cO (q, t)
  let h : ℝ → ℝ := fun t => (D.dD (gamma t)).2
  let b : ℝ → ℝ := fun t => D.scale * mvfderiv (𝓡 3)
    (fun x => (D.dD x).2) (gamma t) (A.aMA (gamma t))
  change 0 < sigma * b s0 at hsign
  change ∀ t ∈ I, gamma t ∈ D.carrier ∧ h t ∈ Icc c d ∧
    |h t - h s0 - sigma * (t - s0)| ≤ (1 / 100 : ℝ) * |t - s0| ∧
    0 < sigma * b t
  have aa9 (t : ℝ) (ht : t ∈ I) : t ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ := by
    change t ∈ uIcc s0 s1 at ht
    rcases le_total s0 s1 with hs | hs
    · rw [uIcc_of_le hs] at ht
      exact ⟨hs0.1.trans_le ht.1, ht.2.trans_lt hs1.2⟩
    · rw [uIcc_of_ge hs] at ht
      exact ⟨hs1.1.trans_le ht.1, ht.2.trans_lt hs0.2⟩
  have kN : ContinuousOn gamma I := by
    apply A.acz.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
    intro t ht
    exact ⟨mem_univ _, aa9 t ht⟩
  have hratio : |A.scale / D.scale - 1| < (1 / 1000 : ℝ) :=
    (jg D A hDs hAs
      ⟨gamma s0, hstart, A.acj ⟨mem_univ _, hs0⟩⟩).2
  have hr : A.scale / D.scale ≤ 2 := by linarith [(abs_lt.mp hratio).2]
  let K : Set M := D.cO '' (univ ×ˢ Icc c d)
  have aB9 : IsClosed K := (D.aOz hc hd).isClosed
  have hKsub : K ⊆ D.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact D.acj
      ⟨mem_univ _, hc.trans_le hz.2.1, hz.2.2.trans_lt hd⟩
  have hprefix (t : ℝ) (ht : t ∈ I)
      (hpref : MapsTo gamma (uIcc s0 t) D.carrier) :
      h t ∈ Icc c d ∧
        |h t - h s0 - sigma * (t - s0)| ≤ (1 / 100 : ℝ) * |t - s0| ∧
        0 < sigma * b t := by
    have hsub : uIcc s0 t ⊆ I := uIcc_subset_uIcc_left ht
    let S : Set e8 := {q} ×ˢ uIcc s0 t
    have hpre : IsPreconnected S := isPreconnected_singleton.prod isPreconnected_uIcc
    have hret : S ⊆ A.acG ∩ A.cO ⁻¹' D.carrier := by
      rintro ⟨p, r⟩ ⟨hp, hrmem⟩
      have hpq : p = q := mem_singleton_iff.mp hp
      subst p
      exact ⟨⟨mem_univ _, aa9 r (hsub hrmem)⟩, hpref hrmem⟩
    obtain ⟨rho, jD, mKh⟩ := aAg A D hAo hDo S hpre hret
    have mD (r : ℝ) (hrmem : r ∈ uIcc s0 t) :
        |1 - rho * b r| < (1 / 1000 : ℝ) := by
      simpa only [b, gamma, mul_assoc] using
        mKh (q, r) ⟨mem_singleton _, hrmem⟩
    have heq : rho = sigma := by
      have h0 := mD s0 left_mem_uIcc
      rcases jD with rfl | rfl <;> rcases oO with rfl | rfl
      · rfl
      · exfalso
        norm_num at h0 hsign
        linarith [(abs_lt.mp h0).2]
      · exfalso
        norm_num at h0 hsign
        linarith [(abs_lt.mp h0).2]
      · rfl
    rw [heq] at mD
    have hdiff (r : ℝ) (hrmem : r ∈ uIcc s0 t) : Qn ℝ h r := by
      have hz : (q, r) ∈ A.acG := ⟨mem_univ _, aa9 r (hsub hrmem)⟩
      have hm := A.acz.contMDiffAt (A.aJf.mem_nhds hz)
      have hi := D.afX.contMDiffAt
        (D.rO.mem_nhds (hpref hrmem))
      have hp : Qp 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
          (fun r : ℝ => (q, r)) r := contMDiffAt_const.prodMk contMDiffAt_id
      exact mdifferentiableAt_iff_differentiableAt.mp
        ((contMDiffAt_snd.comp r (hi.comp r (hm.comp r hp))).mdifferentiableAt (by simp))
    have hderiv (r : ℝ) (hrmem : r ∈ uIcc s0 t) :
        |deriv h r - sigma| ≤ 3 * (1 / 1000 : ℝ) := by
      exact A.kxr D
        ⟨mem_univ _, aa9 r (hsub hrmem)⟩ (hpref hrmem)
        oO (by norm_num) hratio.le hr (mD r hrmem).le
    let G : ℝ → ℝ := fun r => h r - sigma * (r - s0)
    have hY8 (r : ℝ) (hrmem : r ∈ uIcc s0 t) : Qn ℝ G r :=
      (hdiff r hrmem).sub ((differentiableAt_id.sub_const s0).const_mul sigma)
    have mmb (r : ℝ) (hrmem : r ∈ uIcc s0 t) :
        deriv G r = deriv h r - sigma := by
      have hfun : (h - fun y => sigma * (id y - s0)) = G := rfl
      simpa only [hfun, mul_one] using
        ((hdiff r hrmem).hasDerivAt.sub
          (((hasDerivAt_id r).sub_const s0).const_mul sigma)).deriv
    have a1t (r : ℝ) (hrmem : r ∈ uIcc s0 t) :
        ‖deriv G r‖ ≤ 3 * (1 / 1000 : ℝ) := by
      rw [mmb r hrmem, Real.norm_eq_abs]
      exact hderiv r hrmem
    have yJ : |h t - h s0 - sigma * (t - s0)| ≤
        (1 / 100 : ℝ) * |t - s0| := by
      have hm := Convex.norm_image_sub_le_of_norm_deriv_le hY8 a1t
        (convex_uIcc s0 t) left_mem_uIcc right_mem_uIcc
      have hG0 : G s0 = h s0 := by simp only [G, sub_self, mul_zero, sub_zero]
      have zF : G t - h s0 = h t - h s0 - sigma * (t - s0) := by
        dsimp only [G]
        ring
      rw [hG0, zF, Real.norm_eq_abs, Real.norm_eq_abs] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    have hbounds := adjK t ht
    change c ≤ h s0 + sigma * (t - s0) - (1 / 100 : ℝ) * |t - s0| ∧
      h s0 + sigma * (t - s0) + (1 / 100 : ℝ) * |t - s0| ≤ d at hbounds
    have ju : h t ∈ Icc c d := by
      have he := abs_le.mp yJ
      constructor <;> linarith [hbounds.1, hbounds.2, he.1, he.2]
    refine ⟨ju, yJ, ?_⟩
    linarith [(abs_lt.mp (mD t right_mem_uIcc)).2]
  have anG : K ∩ gamma '' I ⊆ D.carrier := fun _ hx => hKsub hx.1
  have crW (t : ℝ) (ht : t ∈ I)
      (hpref : MapsTo gamma (uIcc s0 t) D.carrier) : gamma t ∈ K := by
    exact ⟨D.dD (gamma t),
      ⟨mem_univ _, (hprefix t ht hpref).1⟩,
      D.an7 (hpref right_mem_uIcc)⟩
  have abf : MapsTo gamma I D.carrier :=
    kN.rQE D.rO aB9 hstart anG crW
  intro t ht
  exact ⟨abf ht, hprefix t ht (fun _ hrmem => abf (uIcc_subset_uIcc_left ht hrmem))⟩
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.d9
theorem i5l :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (A D : d9 g),
      A.epsilon ≤ oB → D.epsilon = A.epsilon →
      ∀ (p : aZ) (s : ℝ),
        s ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
        A.cO (p, s) ∈ D.carrier →
        |(D.dD (A.cO (p, s))).2| ≤
          (99 / 100 : ℝ) * D.epsilon⁻¹ →
        let h : aZ → ℝ := fun q =>
          (D.dD (A.cO (q, s))).2
        (∀ q : aZ, A.cO (q, s) ∈ D.carrier) ∧
        (∀ p q : aZ, |h q - h p| ≤ Real.pi) ∧
        ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧
          ∀ q : aZ,
            |deriv (fun r => (D.dD
                (A.cO (q, r))).2) s - sigma| ≤ (1 / 100 : ℝ) ∧
            0 < sigma * (D.scale * mvfderiv (𝓡 3)
              (fun x => (D.dD x).2) (A.cO (q, s))
              (A.aMA (A.cO (q, s)))) := by
  let B0 : ℝ := Real.sqrt 2 * (Real.pi + 1)
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  have hden : 0 < 10000 * (B0 + Real.pi + 1) := by positivity
  obtain ⟨es, agR, diu, jg⟩ :=
    b1i.{u} (α := (1 / 1000 : ℝ)) (by norm_num)
  obtain ⟨ea, hapos, _, aAg⟩ :=
    e56.{u}
      (η := (1 / 1000 : ℝ)) (by norm_num)
  obtain ⟨eh, bxO, _, aPC⟩ :=
    nq9.{u}
      (α := (1 : ℝ)) (by norm_num)
  refine ⟨min es (min ea (min eh (min (1 / 10000)
    (1 / (10000 * (B0 + Real.pi + 1)))))),
    lt_min agR (lt_min hapos (lt_min bxO
      (lt_min (by norm_num) (div_pos zero_lt_one hden)))),
    (min_le_left _ _).trans diu, ?_⟩
  intro M _ _ _ _ _ _ g A D hA heD p s hs hp adr
  classical
  dsimp only
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L : ℝ := A.epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr A.epsilon_pos
  rcases le_min_iff.mp hA with ⟨hes, hrest⟩
  rcases le_min_iff.mp hrest with ⟨hea, hrest⟩
  rcases le_min_iff.mp hrest with ⟨heh, hrest⟩
  rcases le_min_iff.mp hrest with ⟨aZV, c6k⟩
  have hDs : D.epsilon ≤ es := by rw [heD]; exact hes
  have hDa : D.epsilon ≤ ea := by rw [heD]; exact hea
  have hDh : D.epsilon ≤ eh := by rw [heD]; exact heh
  have aed : (B0 + Real.pi + 1) * A.epsilon ≤ 1 / 10000 := by
    have h := (le_div_iff₀ hden).mp c6k
    nlinarith only [h]
  have nqB : B0 * A.epsilon ≤ 1 / 10000 := by
    nlinarith only [aed, A.epsilon_pos, mul_pos Real.pi_pos A.epsilon_pos]
  have dvP : B0 ≤ L / 10000 := by
    calc
      B0 ≤ (1 / 10000) / A.epsilon :=
        (le_div_iff₀ A.epsilon_pos).mpr nqB
      _ = L / 10000 := by dsimp only [L]; ring
  have csM : (999 : ℝ) / 1000 ≤ Real.sqrt (1 - A.epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [aZV])
  have cZW : Real.sqrt (1 + A.epsilon) ≤ (1001 : ℝ) / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [aZV]⟩
  have evz : 0 < Real.sqrt (1 - A.epsilon) := by linarith only [csM]
  have hratio : |A.scale / D.scale - 1| < (1 / 1000 : ℝ) :=
    (jg D A hDs hes
      ⟨A.cO (p, s), hp, A.acj ⟨mem_univ _, hs⟩⟩).2
  have nqC : A.scale ≤ (1001 / 1000 : ℝ) * D.scale := by
    apply (div_le_iff₀ D.iO).mp
    linarith only [(abs_lt.mp hratio).2]
  have hcoeff : A.scale * Real.sqrt (1 + A.epsilon) ≤
      (101 / 100 : ℝ) * (D.scale * Real.sqrt (1 - A.epsilon)) := by
    calc
      _ ≤ ((1001 / 1000 : ℝ) * D.scale) * (1001 / 1000) :=
        mul_le_mul nqC cZW (Real.sqrt_nonneg _)
          (mul_nonneg (by norm_num) D.iO.le)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left csM D.iO.le
        linarith only [h, D.iO]
  have c7m : |(D.dD (A.cO (p, s))).2| ≤
      (99 / 100 : ℝ) * L := by
    simpa only [heD, L] using adr
  have adjL :
      0 ≤ L - |(D.dD (A.cO (p, s))).2| := by
    linarith only [c7m, hL]
  have oL (q : aZ) : A.cO (q, s) ∈ D.carrier := by
    by_contra hout
    have hdist := A.dnD
      (x := A.cO (p, s)) (y := A.cO (q, s))
      (A.acj ⟨mem_univ _, hs⟩)
      (A.acj ⟨mem_univ _, hs⟩)
    rw [A.aib ⟨mem_univ q, hs⟩,
      A.aib ⟨mem_univ p, hs⟩,
      sub_self, abs_zero, zero_add] at hdist
    have ahb := D.ctK
      (A.cO (p, s)) (A.cO (q, s))
    simp only [aDE, if_pos hp, if_neg hout, heD, sub_zero] at ahb
    change ENNReal.ofReal (D.scale * Real.sqrt (1 - A.epsilon) *
      abs (L - |(D.dD (A.cO (p, s))).2|)) ≤ _ at ahb
    rw [abs_of_nonneg adjL] at ahb
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg A.iO.le (Real.sqrt_nonneg _)) hB0.le)).mp
        (ahb.trans hdist)
    have abK : D.scale * Real.sqrt (1 - A.epsilon) *
        (L - |(D.dD (A.cO (p, s))).2|) ≤
        (D.scale * Real.sqrt (1 - A.epsilon)) * ((101 / 100 : ℝ) * B0) := by
      calc
        _ ≤ A.scale * Real.sqrt (1 + A.epsilon) * B0 := hreal
        _ ≤ ((101 / 100 : ℝ) * (D.scale * Real.sqrt (1 - A.epsilon))) * B0 :=
          mul_le_mul_of_nonneg_right hcoeff hB0.le
        _ = _ := by ring
    have hbound :=
      (mul_le_mul_iff_right₀ (mul_pos D.iO evz)).mp abK
    nlinarith only [hbound, c7m, dvP, hL]
  refine ⟨oL, ?_, ?_⟩
  · intro p' q
    have hsmooth := A.nre D hs oL
    have hslope (z : aZ) (v : TangentSpace (𝓡 2) z) :
        |mvfderiv (𝓡 2)
          (fun q : aZ => (D.dD (A.cO (q, s))).2)
          z v| ≤ (1 : ℝ) * (norm : EuclideanSpace ℝ (Fin 3) → ℝ)
            (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1) z v) :=
      aPC A D heh hDh (z, s) ⟨mem_univ _, hs⟩ (oL z) v
    simpa only [one_mul] using
      nrd hsmooth
        (show (0 : ℝ) < 1 by norm_num) hslope p' q
  · let S : Set e8 := univ ×ˢ Icc s s
    have hpre : IsPreconnected S :=
      isPreconnected_univ.prod (convex_Icc _ _).isPreconnected
    have hsub : S ⊆ A.acG ∩ A.cO ⁻¹' D.carrier := by
      rintro ⟨q, t⟩ ⟨_, ht⟩
      have ht' : t = s := le_antisymm ht.2 ht.1
      subst t
      exact ⟨⟨mem_univ _, hs⟩, oL q⟩
    obtain ⟨sigma, oO, mJ⟩ := aAg A D hea hDa S hpre hsub
    refine ⟨sigma, oO, ?_⟩
    intro q
    have hz : (q, s) ∈ S := ⟨mem_univ _, le_rfl, le_rfl⟩
    have hax : |1 - sigma * (D.scale * mvfderiv (𝓡 3)
        (fun x => (D.dD x).2) (A.cO (q, s))
        (A.aMA (A.cO (q, s))))| < (1 / 1000 : ℝ) := by
      simpa only [mul_assoc] using mJ (q, s) hz
    have hder := A.kxr D
      ⟨mem_univ q, hs⟩ (oL q) oO (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      hratio.le (by linarith only [(abs_lt.mp hratio).2]) hax.le
    constructor
    · exact hder.trans (by norm_num)
    · linarith only [(abs_lt.mp hax).2]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem aaz.ac8z :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (D : aaz g epsilon) {b : ℤ},
      D.shape = ae6.finite 0 b →
      epsilon ≤ oB →
      (∀ i ∈ D.shape.active, (D.b9 i).IsSeparating) →
      ∃ Q : Qe M M,
        Q.source = (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∧
        Q.target = (D.b9 0).carrier ∧
        Qf (𝓡 3) (𝓡 3) ∞ Q Q.source ∧
        Qf (𝓡 3) (𝓡 3) ∞ Q.symm Q.target ∧
        EqOn (Q : M → M) id ((D.b9 0).region (-epsilon⁻¹) 0) ∧
        EqOn (Q.symm : M → M) id ((D.b9 0).region (-epsilon⁻¹) 0) := by
  classical
  obtain ⟨oB, he0, cgi, lC⟩ :=
    aaz.oQD.{u}
  refine ⟨oB, he0, cgi, ?_⟩
  intro M _ _ _ _ _ _ g epsilon D b hshape cQ hsep
  have hb : (0 : ℤ) ≤ b := by
    obtain ⟨i, hi⟩ := D.aBj
    rw [hshape] at hi
    change 0 ≤ i ∧ i ≤ b at hi
    exact hi.1.trans hi.2
  have hzero : (0 : ℤ) ∈ D.shape.active := by
    rw [hshape]
    exact ⟨le_rfl, hb⟩
  have aeH : (0 - 1 : ℤ) ∉ D.shape.active := by
    rw [hshape]
    change ¬ ((0 : ℤ) ≤ 0 - 1 ∧ 0 - 1 ≤ b)
    omega
  have aqp : 0 < epsilon :=
    D.aaX 0 hzero ▸ (D.b9 0).epsilon_pos
  let L : ℝ := epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr aqp
  let a : ℝ := 23 * L / 32
  let cut : ℝ := 25 * L / 32
  let U : Set M := ⋃ i ∈ D.shape.active, (D.b9 i).carrier
  let q0 : ℤ → aZ := fun i =>
    ((D.b9 i).dD (D.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun q : aZ => (D.b9 i).cO (q, t))
  let bkH : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (S i t)ᶜ
      ((D.b9 i).cO (q0 i, (t - L) / 2))
  let bmJ : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (S i t)ᶜ
      ((D.b9 i).cO (q0 i, (t + L) / 2))
  let W : ℤ → Set M := fun i => if i ∈ D.shape.active then
    ((D.b9 i).carrier ∩
      (if i - 1 ∈ D.shape.active then bmJ (i - 1) a else univ)) ∩
      (if i + 1 ∈ D.shape.active then bkH i cut else univ) else ∅
  obtain ⟨e, F, B, P, hF0, hB0, he, _, _, _, j4, hbounds,
    bam, bFN, hP, hPi, bKJ⟩ := lC D cQ hsep 0 hzero
  obtain ⟨e6b, cXo, he0, dAo, adjB, _, _⟩ := he 0 hzero
  change (e 0).source = univ ×ˢ Ioo (-L) L at e6b
  change P.source = U at bam
  let upper : aZ → ℝ := fun q => (F b ((B b).symm q, L)).2
  have adjC : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ upper := by
    simpa only [hshape] using j4
  have c8K (q : aZ) : L ≤ upper q := by
    simpa only [hshape] using (hbounds q).2
  have htarget : P.target =
      {z : e8 | -L < z.2 ∧ z.2 < upper z.1} := by
    simpa only [hshape, hF0, hB0, Diffeomorph.symm_refl,
      Diffeomorph.coe_refl, id_eq] using bFN
  obtain ⟨G, _, _, _, adjD, a15, i6z⟩ :=
    Diffeomorph.adc2 (I := 𝓡 2) L hL upper adjC c8K
  let R : Qe M e8 :=
    P.transHomeomorph G.symm.toHomeomorph
  have dZB : R.target = (e 0).source := by
    change (G : e8 → e8) ⁻¹' P.target = (e 0).source
    rw [htarget, i6z, e6b]
  let Q : Qe M M := R.trans' (e 0) dZB
  have b1h : Q.source = U := bam
  have cJm : Q.target = (D.b9 0).carrier := cXo
  have hR : Qf (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ R P.source :=
    G.symm.contMDiff.comp_contMDiffOn hP
  have czZ : MapsTo R P.source (e 0).source := by
    intro x hx
    exact dZB ▸ R.map_source hx
  have hQ : Qf (𝓡 3) (𝓡 3) ∞ Q Q.source :=
    he0.comp hR czZ
  have wL : Qf (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun y => G ((e 0).symm y)) (e 0).target :=
    G.contMDiff.comp_contMDiffOn dAo
  have adjE : MapsTo (fun y => G ((e 0).symm y)) (e 0).target P.target := by
    intro y hy
    rw [htarget, ← a15]
    exact ⟨(e 0).symm y, e6b ▸ (e 0).map_target hy, rfl⟩
  have hQi : Qf (𝓡 3) (𝓡 3) ∞ Q.symm Q.target :=
    hPi.comp wL adjE
  have adjF : EqOn P (fun x => F 0 ((e 0).symm x)) (W 0) :=
    (bKJ 0).1
  have j8 : cut ∈ Ioo (-L) L := by
    dsimp only [cut]
    constructor <;> linarith only [hL]
  have adjG : 0 < cut := by
    dsimp only [cut]
    linarith only [hL]
  obtain ⟨H, _, hH, _, _, lmC, _⟩ := D.fgI hsep
  have abH : (D.b9 0).region (-L) 0 ⊆ W 0 := by
    intro x hx
    dsimp only [W]
    rw [if_pos hzero, if_neg aeH]
    refine ⟨⟨hx.1, mem_univ _⟩, ?_⟩
    split_ifs with hnext
    · have kH : bkH 0 cut =
          connectedComponent (D.b9 0).center ∩ (H 0) ⁻¹' Iio cut :=
        (lmC 0 hzero cut j8).1
      rw [kH]
      refine ⟨(D.b9 0).a86 hx.1, ?_⟩
      change H 0 x < cut
      rw [(hH 0 hzero).2.1 x hx.1]
      exact hx.2.2.trans adjG
    · exact mem_univ _
  have adjH (x : M) (hx : x ∈ (D.b9 0).region (-L) 0) :
      P x = (e 0).symm x := by
    simpa only [hF0, Diffeomorph.coe_refl, id_eq] using adjF (abH hx)
  have adjI (x : M) (hx : x ∈ (D.b9 0).carrier) :
      ((e 0).symm x).2 = ((D.b9 0).dD x).2 := by
    have hxt : x ∈ (e 0).target := cXo.symm ▸ hx
    have h := adjB ((e 0).symm x) ((e 0).map_target hxt)
    rw [(e 0).right_inv hxt] at h
    exact h.symm
  have hfix : EqOn (Q : M → M) id ((D.b9 0).region (-L) 0) := by
    intro x hx
    have hxt : x ∈ (e 0).target := cXo.symm ▸ hx.1
    have hs : ((e 0).symm x).2 < 0 := by
      rw [adjI x hx.1]
      exact hx.2.2
    have hGx : G.symm ((e 0).symm x) = (e 0).symm x :=
      adjD ⟨mem_univ _, hs.le⟩
    change e 0 (G.symm (P x)) = x
    rw [adjH x hx, hGx]
    exact (e 0).right_inv hxt
  have cUl : EqOn (Q.symm : M → M) id ((D.b9 0).region (-L) 0) := by
    intro x hx
    have hxs : x ∈ Q.source := by
      rw [b1h]
      exact mem_iUnion₂.mpr ⟨0, hzero, hx.1⟩
    change Q.symm x = x
    calc
      Q.symm x = Q.symm (Q x) := congrArg Q.symm (hfix hx).symm
      _ = x := Q.left_inv hxs
  exact ⟨Q, b1h, cJm, hQ, hQi, hfix, cUl⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
theorem d9.rTt :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N R : d9 g),
      N.epsilon ≤ oB → R.epsilon = N.epsilon →
        let L := N.epsilon⁻¹
        ∀ (X : Set M), R.carrier ⊆ X →
        ∀ (F : M → ℝ), ContinuousOn F X →
          (∀ x ∈ N.carrier, F x = (N.dD x).2) →
          (∀ x ∈ X, x ∉ N.carrier → F x = -L ∨ F x = L) →
          F R.center = L →
          ∀ x ∈ R.carrier, -L / 5 < F x := by
  let B0 : ℝ := Real.sqrt 2 * (Real.pi + 1)
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  have hden : 0 < 10000 * (B0 + 1) := by positivity
  obtain ⟨es, agR, diu, jg⟩ :=
    d9.b1i.{u} (α := (1 / 1000 : ℝ))
      (by norm_num)
  obtain ⟨ea, hapos, _, mJ⟩ :=
    d9.ieC.{u}
      (η := (1 / 1000 : ℝ)) (by norm_num)
  refine ⟨min es (min ea (min (1 / 10000) (1 / (10000 * (B0 + 1))))),
    lt_min agR (lt_min hapos (lt_min (by norm_num) (div_pos zero_lt_one hden))),
    (min_le_left _ _).trans diu, ?_⟩
  intro M _ _ _ _ _ _ g N R cQ heR
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L : ℝ := N.epsilon⁻¹
  dsimp only
  intro X hRX F hF aL7 ayo hcenter
  change F R.center = L at hcenter
  change ∀ x ∈ X, x ∉ N.carrier → F x = -L ∨ F x = L at ayo
  change ∀ x ∈ R.carrier, -L / 5 < F x
  rcases le_min_iff.mp cQ with ⟨hes, hrest⟩
  rcases le_min_iff.mp hrest with ⟨hea, hrest⟩
  rcases le_min_iff.mp hrest with ⟨c6k, aed⟩
  have hL : 0 < L := inv_pos.mpr N.epsilon_pos
  have bSY : 0 < N.scale := N.iO
  have hB0e : B0 * N.epsilon ≤ 1 / 10000 := by
    have h := (le_div_iff₀ hden).mp aed
    nlinarith only [h, N.epsilon_pos]
  have dvP : B0 ≤ L / 10000 := by
    calc
      B0 ≤ (1 / 10000) / N.epsilon := (le_div_iff₀ N.epsilon_pos).mpr hB0e
      _ = L / 10000 := by dsimp only [L]; ring
  have csM : (999 : ℝ) / 1000 ≤ Real.sqrt (1 - N.epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [c6k])
  have cZW : Real.sqrt (1 + N.epsilon) ≤ (1001 : ℝ) / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [c6k]⟩
  have hzero : (0 : ℝ) ∈ Ioo (-R.epsilon⁻¹) R.epsilon⁻¹ := by
    rw [heR]
    exact ⟨neg_lt_zero.mpr hL, hL⟩
  have hcR := (R.aDr R.center).mp R.aay
  have hyN : R.center ∉ N.carrier := by
    intro hy
    have h := (N.aa3 R.center hy).2.2
    rw [← aL7 R.center hy, hcenter] at h
    exact lt_irrefl L h
  have hbounds (x : M) (hx : x ∈ X) : F x ∈ Icc (-L) L := by
    by_cases hxN : x ∈ N.carrier
    · rw [aL7 x hxN]
      exact Ioo_subset_Icc_self (N.aa3 x hxN).2
    · rcases ayo x hx hxN with h | h <;> rw [h] <;>
        constructor <;> linarith only [hL]
  have hmem (x : M) (hx : x ∈ X) (hlo : -L < F x) (hhi : F x < L) :
      x ∈ N.carrier := by
    by_contra hxN
    rcases ayo x hx hxN with h | h
    · exact hlo.ne h.symm
    · exact hhi.ne h
  let J : aZ → ℝ := fun q => F (R.cO (q, 0))
  have hJ : Continuous J := by
    apply hF.comp_continuous
      (R.acz.continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) (fun q => ⟨mem_univ q, hzero⟩))
    intro q
    exact hRX (R.acj ⟨mem_univ q, hzero⟩)
  let q0 := (R.dD R.center).1
  have hq0 : R.cO (q0, 0) = R.center := by
    change R.cO ((R.dD R.center).1, 0) = R.center
    rw [← hcR.2]
    exact R.an7 hcR.1
  have hJ0 : J q0 = L := by simpa only [J, hq0] using hcenter
  have aaW (q : aZ) : 9 * L / 10 < J q := by
    by_contra hbad
    obtain ⟨p, hp⟩ := intermediate_value_univ₂ hJ continuous_const
      (le_of_not_gt hbad)
      (show (9 * L / 10 : ℝ) ≤ J q0 by rw [hJ0]; linarith only [hL])
    let z := R.cO (p, 0)
    change F z = 9 * L / 10 at hp
    have hzR : z ∈ R.carrier := R.acj ⟨mem_univ _, hzero⟩
    have hzN : z ∈ N.carrier := hmem z (hRX hzR)
      (by rw [hp]; linarith only [hL]) (by rw [hp]; linarith only [hL])
    have c3b : (R.dD z).2 = 0 :=
      congrArg Prod.snd (R.aon (p, 0) hzero)
    have gSG : N.aDE z = L / 10 := by
      rw [d9.aDE, if_pos hzN, ← aL7 z hzN, hp,
        abs_of_pos (by positivity : 0 < 9 * L / 10)]
      dsimp only [L]
      ring
    have ieP : N.aDE R.center = 0 := by
      simp only [d9.aDE, if_neg hyN]
    have hd := N.ctK z R.center
    rw [gSG, ieP, sub_zero, abs_of_pos (by positivity : 0 < L / 10)] at hd
    have hu := R.dnD hzR hcR.1
    rw [hcR.2, c3b, sub_self, abs_zero, zero_add, heR] at hu
    change g.edist z R.center ≤
      ENNReal.ofReal (R.scale * Real.sqrt (1 + N.epsilon) * B0) at hu
    have hratio := (jg N R hes (by rw [heR]; exact hes) ⟨z, hzN, hzR⟩).2
    have hr : R.scale ≤ (1001 / 1000 : ℝ) * N.scale := by
      apply (div_le_iff₀ N.iO).mp
      linarith only [(abs_lt.mp hratio).2]
    have hcoeff : R.scale * Real.sqrt (1 + N.epsilon) ≤
        (101 / 100 : ℝ) * N.scale := by
      calc
        _ ≤ ((1001 / 1000 : ℝ) * N.scale) * (1001 / 1000) :=
          mul_le_mul hr cZW (Real.sqrt_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith only [N.iO]
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg R.iO.le (Real.sqrt_nonneg _)) hB0.le)).mp
        (hd.trans hu)
    have hlo := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left csM N.iO.le) (by positivity : 0 ≤ L / 10)
    have j4 := (mul_le_mul_of_nonneg_right hcoeff hB0.le).trans
      (mul_le_mul_of_nonneg_left dvP (by positivity : 0 ≤ (101 / 100 : ℝ) * N.scale))
    nlinarith only [hreal, hlo, j4, mul_pos N.iO hL]
  have hmap (q : aZ) :
      ContinuousOn (fun t : ℝ => R.cO (q, t)) (Ioo (-L) L) := by
    apply R.acz.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
    intro t ht
    exact ⟨mem_univ _, by simpa only [heR, L, id_eq] using ht⟩
  have w8 (q : aZ) :
      ContinuousOn (fun t : ℝ => F (R.cO (q, t))) (Ioo (-L) L) := by
    apply hF.comp (hmap q)
    intro t ht
    exact hRX (R.acj ⟨mem_univ _, by simpa only [heR, L] using ht⟩)
  have aYO (q : aZ) (t : ℝ) (ht : t ∈ Ioo (-L) L)
      (hlo : -L < F (R.cO (q, t)))
      (hhi : F (R.cO (q, t)) < L) :
      DifferentiableAt ℝ (fun s => F (R.cO (q, s))) t ∧
        |deriv (fun s => F (R.cO (q, s))) t| ≤ (101 / 100 : ℝ) := by
    have hz : (q, t) ∈ R.acG :=
      ⟨mem_univ _, by simpa only [heR, L] using ht⟩
    have hxR := R.acj hz
    have hxN := hmem _ (hRX hxR) hlo hhi
    have hm := R.acz.contMDiffAt (R.aJf.mem_nhds hz)
    have hi := N.afX.contMDiffAt (N.rO.mem_nhds hxN)
    have hp : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun s : ℝ => (q, s)) t := contMDiffAt_const.prodMk contMDiffAt_id
    have hd : DifferentiableAt ℝ
        (fun s => (N.dD (R.cO (q, s))).2) t :=
      mdifferentiableAt_iff_differentiableAt.mp
        ((contMDiffAt_snd.comp t (hi.comp t (hm.comp t hp))).mdifferentiableAt (by simp))
    have hratio := (jg N R hes (by rw [heR]; exact hes)
      ⟨R.cO (q, t), hxN, hxR⟩).2
    have hr : R.scale / N.scale ≤ 2 := by linarith only [(abs_lt.mp hratio).2]
    obtain ⟨sigma, oO, mD⟩ := mJ R N (by rw [heR]; exact hea) hea
      (R.cO (q, t)) hxR hxN
    have he := R.kxr N hz hxN (τ := (1 / 1000 : ℝ))
      oO (by norm_num) hratio.le hr (by simpa only [mul_assoc] using mD.le)
    have nqF : |sigma| = 1 := by
      rcases oO with rfl | rfl <;> norm_num
    have adp := abs_add_le
      (deriv (fun s => (N.dD (R.cO (q, s))).2) t - sigma) sigma
    rw [sub_add_cancel, nqF] at adp
    have iJ := ((hmap q).continuousAt (isOpen_Ioo.mem_nhds ht)).eventually
      (N.rO.mem_nhds hxN)
    have heq : Filter.EventuallyEq (nhds t)
        (fun s => F (R.cO (q, s)))
        (fun s => (N.dD (R.cO (q, s))).2) :=
      iJ.mono (fun s hs => aL7 _ hs)
    refine ⟨hd.congr_of_eventuallyEq heq, ?_⟩
    rw [heq.deriv_eq]
    linarith only [he, adp]
  intro x hxR
  let q := (R.dD x).1
  let s := (R.dD x).2
  have hs : s ∈ Ioo (-L) L := by
    simpa only [heR, L] using (R.aa3 x hxR).2
  have dCh : |s| < L := abs_lt.mpr hs
  have hx : R.cO (q, s) = x := R.an7 hxR
  by_contra hbad
  let h : ℝ → ℝ := fun t => F (R.cO (q, t * s))
  have aa9 (t : ℝ) (ht : t ∈ Icc 0 1) : t * s ∈ Ioo (-L) L := by
    apply abs_lt.mp
    calc
      |t * s| = t * |s| := by rw [abs_mul, abs_of_nonneg ht.1]
      _ ≤ 1 * |s| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg s)
      _ < L := by simpa only [one_mul] using dCh
  have hh : ContinuousOn h (Icc 0 1) :=
    (w8 q).comp (continuous_id.mul continuous_const).continuousOn aa9
  have hh0 : 9 * L / 10 < h 0 := by simpa only [h, zero_mul, J] using aaW q
  have hh1 : h 1 ≤ -L / 5 := by
    simpa only [h, one_mul, hx] using le_of_not_gt hbad
  let S : Set ℝ := Icc 0 1 ∩ h ⁻¹' {-L / 5}
  have aNE : IsClosed S := hh.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hScompact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset aNE inter_subset_left
  have hS : S.Nonempty := by
    obtain ⟨t, ht, hvalue⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hh
      ⟨hh1, by linarith only [hh0, hL]⟩
    exact ⟨t, ht, hvalue⟩
  obtain ⟨tau, kB⟩ := hScompact.exists_isLeast hS
  have g1p : tau ∈ Icc 0 1 := kB.1.1
  have kxQ : h tau = -L / 5 := kB.1.2
  have kxR : 0 < tau := by
    apply lt_of_le_of_ne g1p.1
    intro heq
    rw [← heq] at kxQ
    linarith only [hh0, kxQ, hL]
  have hprefix (t : ℝ) (ht : t ∈ Icc 0 tau) : -L / 5 ≤ h t := by
    by_contra nW
    have g0J : h t < -L / 5 := lt_of_not_ge nW
    have bLf : t < tau := lt_of_le_of_ne ht.2 (by
      intro heq
      rw [heq, kxQ] at g0J
      exact lt_irrefl _ g0J)
    have hsub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (ht.2.trans g1p.2)
    obtain ⟨v, hv, hvalue⟩ := intermediate_value_Icc' ht.1 (hh.mono hsub)
      ⟨g0J.le, by linarith only [hh0, hL]⟩
    have hvS : v ∈ S := ⟨hsub hv, hvalue⟩
    exact (not_le_of_gt (hv.2.trans_lt bLf)) (kB.2 hvS)
  have hbound : |h tau - h 0| ≤ ((101 / 100 : ℝ) * |s|) * |tau - 0| := by
    apply Real.rQZ (c := L)
    · rw [uIcc_of_le kxR.le]
      exact hh.mono (Icc_subset_Icc le_rfl g1p.2)
    · positivity
    · intro t ht
      rw [uIcc_of_le kxR.le] at ht
      exact (hbounds _ (hRX (R.acj
        ⟨mem_univ _, by simpa only [heR, L] using
          (aa9           t ⟨ht.1, ht.2.trans g1p.2⟩)⟩))).2
    · intro t ht hbelow
      rw [uIoo_of_le kxR.le] at ht
      have biM : t ∈ Icc 0 1 := ⟨ht.1.le, ht.2.le.trans g1p.2⟩
      have hd := aYO q (t * s) (aa9 t biM)
        (by have hp := hprefix t ⟨ht.1.le, ht.2.le⟩; linarith only [hp, hL]) hbelow
      have hchain : HasDerivAt h
          (deriv (fun r => F (R.cO (q, r))) (t * s) * s) t := by
        simpa only [h, Function.comp_def, id_eq, one_mul] using
          hd.1.hasDerivAt.comp t ((hasDerivAt_id t).mul_const s)
      refine ⟨hchain.differentiableAt, ?_⟩
      rw [hchain.deriv, abs_mul]
      exact mul_le_mul_of_nonneg_right hd.2 (abs_nonneg s)
  have hstrict : |h tau - h 0| < (101 / 100 : ℝ) * L := by
    calc
      _ ≤ ((101 / 100 : ℝ) * |s|) * tau := by
        simpa only [sub_zero, abs_of_pos kxR] using hbound
      _ ≤ ((101 / 100 : ℝ) * |s|) * 1 :=
        mul_le_mul_of_nonneg_left g1p.2 (by positivity)
      _ < (101 / 100 : ℝ) * L := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left dCh (by norm_num :
          (0 : ℝ) < 101 / 100)
  have abo : (11 / 10 : ℝ) * L < |h tau - h 0| := by
    rw [kxQ, abs_of_neg (by linarith only [hh0, hL] : -L / 5 - h 0 < 0)]
    linarith only [hh0]
  linarith only [hstrict, abo, hL]
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem rW8 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier →
        A.carrier ∩ B.carrier ⊆
          A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
            B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2) →
        ∀ b s : ℝ,
        b ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
        s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ →
        b < -A.epsilon⁻¹ / 2 → s < -B.epsilon⁻¹ / 2 →
        ∀ (U : Opens M) (L K S : Set M), A.carrier ⊆ U →
        ∀ (F : Ql CylModel (𝓡 3) e8 U ∞)
          (T₀ : Ql CylModel (𝓡 3) e8 A.aeb ∞),
        (∀ p : e8, 0 < p.2 → (F p : M) = T₀ p) →
        (∀ p : e8, b < (A.dD (T₀ p)).2 ↔ 0 < p.2) →
        Qi K →
        frontier K ⊆ S ∪ range (fun q : aZ => A.cO (q, b)) →
        (U : Set M) = (L ∪ K) ∪ A.region b A.epsilon⁻¹ →
        Disjoint B.carrier S → Disjoint B.carrier L →
        Disjoint (A.region b A.epsilon⁻¹) K →
        ∀ r : ℝ, 0 < r →
        (∀ q t, t ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
          b - r < t → t ≤ b → A.cO (q, t) ∈ K) →
        ∃ (D : Ql CylModel (𝓡 3) e8 ↥(U ⊔ B.aeb) ∞)
          (T : Ql CylModel (𝓡 3) e8 B.aeb ∞)
          (K' : Set M) (r' : ℝ)
          (E : Ql CylModel CylModel e8 e8 ∞),
          0 < r' ∧ Qi K' ∧
          (frontier K' ⊆ S ∪ range (fun q : aZ => B.cO (q, s))) ∧
          ((U ⊔ B.aeb : Opens M) : Set M) = (L ∪ K') ∪ B.region s B.epsilon⁻¹ ∧
          Disjoint (B.region s B.epsilon⁻¹) K' ∧
          (∀ q t, t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ →
            s - r' < t → t ≤ s → B.cO (q, t) ∈ K') ∧
          (∀ p : e8, 0 < p.2 → (D p : M) = T p) ∧
          (∀ p : e8, s < (B.dD (T p)).2 ↔ 0 < p.2) ∧
          (∀ p : e8, p.2 ≤ 0 → (D (E.symm p) : M) = F p) ∧
          (∀ p : e8, p.2 ≤ 0 → (E.symm p).2 < 0) ∧
          Disjoint (U : Set M) (B.region (B.epsilon⁻¹ / 2) B.epsilon⁻¹) := by
  obtain ⟨ε₁, hε₁, cQ, r7⟩ := gDf.{u}
  obtain ⟨ε₂, hε₂, _, abp⟩ := aduZ.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB hneg ars b s hb hs hbq hsq
    U L K S hAU F T₀ cgF cml hK cW hdecomp kO dRV j4 r hr ad6
  have hc (q : aZ) : B.cO (q, s) ∈ A.carrier := by
    have hz : (q, s) ∈ B.acG := ⟨mem_univ _, hs⟩
    apply hneg
    refine ⟨B.acj hz, ?_⟩
    rw [B.aib hz]
    exact ⟨hs.1, hsq⟩
  obtain ⟨f, hf, hdom, hrange, _⟩ := r7 A B
    (hA.trans (min_le_left _ _)) (hB.trans (min_le_left _ _)) hs hc
  obtain ⟨kH, _, _⟩ := A.jXD B f hf.continuous hdom hs hsq hrange
    hneg ars
  obtain ⟨hbf, hK', arA, dbB, bp0, j8, hsep, r', hr', cgE⟩ :=
    A.pWB B f hf.continuous hdom hb hs hbq hsq hrange hneg ars
      U L K S hAU hK cW hdecomp kO dRV j4 r hr ad6
  obtain ⟨D, T, E, bMb, aX6, alI, _, dn6, _⟩ := abp A B
    (hA.trans (min_le_right _ _)) (hB.trans (min_le_right _ _)) s hs hc f hf hdom
      hrange.symm kH U F T₀ b hbf cgF cml j8 hsep
  have dbC : Disjoint (U : Set M) (B.region (B.epsilon⁻¹ / 2) B.epsilon⁻¹) := by
    apply disjoint_left.mpr
    intro x hxU hxB
    rw [hdecomp] at hxU
    rcases hxU with (hxL | hxK) | hxA
    · exact disjoint_left.mp dRV hxB.1 hxL
    · apply disjoint_left.mp bp0 (Or.inl hxK)
      refine ⟨hxB.1, ?_, hxB.2.2⟩
      have hi := inv_pos.mpr B.epsilon_pos
      linarith [hxB.2.1]
    · exact (not_lt_of_ge (ars ⟨hxA.1, hxB.1⟩).2.2.2.le) hxB.2.1
  refine ⟨D, T, K ∪ A.b6u (fun _ => b) f, r', E, hr', hK', arA,
    dbB, bp0.symm, ?_, bMb, aX6, alI, dn6, dbC⟩
  intro q t ht nW tW
  have hz : (q, t) ∈ B.acG := ⟨mem_univ _, ht⟩
  apply cgE _ (B.acj hz)
  · simpa only [B.aib hz] using nW
  · simpa only [B.aib hz] using tW
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
theorem at2.mono {U V S₀ S₁ : Set M}
    (h : at2 U S₀ S₁) (hUV : U ⊆ V) :
    at2 V S₀ S₁ := by
  obtain ⟨H, hH, aQ8, hzero, hone⟩ := h
  exact ⟨H, hH, fun t ht => ⟨(aQ8 t ht).1, ((aQ8 t ht).2).trans hUV⟩,
    hzero, hone⟩
namespace d9
theorem adtX :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier →
        A.carrier ∩ B.carrier ⊆
          A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
            B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2) →
        ∃ T : ae2 (A.carrier ∪ B.carrier),
          at2 (A.carrier ∪ B.carrier) A.lK T.asu ∧
          at2 (A.carrier ∪ B.carrier) B.lK T.asu := by
  obtain ⟨ε₁, hε₁, bXb, hpair⟩ := aduT.{u}
  obtain ⟨ε₂, hε₂, _, fPt⟩ := gDf.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans bXb, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB hneg ars
  obtain ⟨U, D, hU, asP⟩ := hpair A B
    (hA.trans (min_le_left _ _)) (hB.trans (min_le_left _ _)) hneg ars
  obtain ⟨E, bqq⟩ := A.etU
  let q₀ := (A.dD A.center).1
  let T : ae2 (U : Set M) :=
    ae2.dCe U (E.trans D) q₀
  have agG : T.asu =
      range (fun q : aZ => (D (q, 0) : M)) := by
    dsimp only [T]
    rw [ae2.fPw]
    congr 1
    funext q
    change (D (E ⟨(q, 1 / 2), mem_univ _, by norm_num⟩) : M) = _
    rw [bqq q]
  let s := -3 * B.epsilon⁻¹ / 4
  have am1 : 0 < B.epsilon⁻¹ := inv_pos.mpr B.epsilon_pos
  have hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
    dsimp [s]
    constructor <;> linarith
  have hsq : s < -B.epsilon⁻¹ / 2 := by dsimp [s]; linarith
  have aRG (q : aZ) : B.cO (q, s) ∈ A.carrier := by
    apply hneg
    refine ⟨B.acj ⟨mem_univ _, hs⟩, ?_⟩
    rw [B.aib ⟨mem_univ _, hs⟩]
    exact ⟨hs.1, hsq⟩
  obtain ⟨_, _, _, _, gzh⟩ := fPt A B
    (hA.trans (min_le_right _ _)) (hB.trans (min_le_right _ _)) hs aRG
  have aQp : (0 : ℝ) ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ :=
    ⟨neg_neg_of_pos am1, am1⟩
  have fOW : at2 B.carrier B.lK
      (range (fun q : aZ => B.cO (q, s))) := by
    simpa only [B.bkT] using B.fhK
      (fun _ => 0) (fun _ => s) contMDiff_const contMDiff_const
      (fun _ => aQp) (fun _ => hs)
  have hAU : A.carrier ⊆ (U : Set M) := by
    intro x hx
    rw [hU]
    exact Or.inl hx
  have hBU : B.carrier ⊆ (U : Set M) := by
    intro x hx
    rw [hU]
    exact Or.inr hx
  have hout : ∃ T : ae2 (U : Set M),
      at2 (U : Set M) A.lK T.asu ∧
      at2 (U : Set M) B.lK T.asu := by
    refine ⟨T, ?_, ?_⟩
    · rw [agG, asP]
      exact gzh.mono hAU
    · rw [agG, asP]
      exact fOW.mono hBU
  exact hU ▸ hout
end d9
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem qY2
    {E : Type*} [Qa E] {A B M : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ))) :
    akL H ∩ M = akL G := by
  have hmem (x : M) : (x : E) ∈ akL H ↔ (x : E) ∈ akL G := by
    let y := G.symm x
    let u : I := ⟨(y : ℝ × ℝ).1,y.property.1⟩
    let t : I := ⟨(y : ℝ × ℝ).2,y.property.2⟩
    have hy : (G ⟨(u,t),u.property,t.property⟩ : E) = x :=
      congrArg Subtype.val (G.apply_symm_apply x)
    have jU := dYv H G hMB flip oA u t
    have hh : (H.symm ⟨x,hMB x.property⟩ : E × ℝ).2 = (afQ flip t : ℝ) := by
      have h := congrArg Prod.snd jU
      simpa only [hy] using h
    rw [kgv H ⟨x,hMB x.property⟩,kgv G x,hh]
    exact qY1 flip t
  ext x
  constructor
  · intro hx
    exact (hmem ⟨x,hx.2⟩).mp hx.1
  · intro hx
    have hxM := bul G hx
    exact ⟨(hmem ⟨x,hxM⟩).mpr hx,hxM⟩
end PoincareMT.aY.aeQ
end
