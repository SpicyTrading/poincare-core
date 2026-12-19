/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import PoincareCore.Part420
import PoincareCore.Part421
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => MeasurableSpace
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => BorelSpace
local notation:max "Qh" => NormedAddCommGroup
local notation:max "Qi" => IsCompact
local notation:max "Qj" => ContDiff
local notation:max "Qk" => ContMDiffOn
local notation:max "Ql" => NormedSpace
local notation:max "Qm" => ContinuousOn
local notation:max "Qn" => OpenPartialHomeomorph
local notation:max "Qo" => ConnectedSpace
local notation:max "Qp" => TendstoUniformlyOn
local notation:max "Qq" => Continuous
local notation:max "Qr" => ContMDiff
local notation:max "Qs" => TendstoLocallyUniformlyOn
local notation:max "Qt" => Differentiable
local notation:max "Qu" => StrictMono
local notation:max "Qv" => AbsolutelyContinuousOnInterval
local notation:max "Qw" => MDifferentiableAt
local notation:max "Qx" => HasFDerivAt
local notation:max "Qy" => MetricSpace
local notation:max "Qz" => ContMDiffAt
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
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [CompactSpace M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem uhr
    (P : oY.ac5 F circumference) (t : ℝ)
    {c0 c1 : ℝ → P.charts.Point} (A : agw (P.flow.metric t) c0 c1)
    {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt (P.flow.metric t) c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ (P.flow.metric t) A.map p 0 0 =
        r⁻¹ * xZ (P.flow.metric t) A.map p 1 1 ∧
        xZ (P.flow.metric t) A.map p 0 1 = 0)
    (hAc : Qm A.map {p : aW | p 1 ∈ Icc (0 : ℝ) 1})
    (hAi : Qk (𝓡 2) (𝓡 (n + 1)) ∞ A.map aHP)
    (hzero : ∀ x, (c0 x).2 = P.circle.quotient 0)
    {delta : ℝ} (hdelta : 0 < delta) (cQ : delta < circumference)
    (hone : ∀ x, (c1 x).2 = P.circle.quotient delta) :
    ∃ c : ℝ, c ≠ 0 ∧ P.circle.quotient c = P.circle.quotient delta ∧
      ∀ p, p 1 ∈ Icc (0 : ℝ) 1 → (A.map p).2 = P.circle.quotient (c * p 1) := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  have hsnd : Qr (𝓡 (n + 1)) (𝓡 1) ∞
      (Prod.snd : P.charts.Point → P.circle.Point) :=
    contMDiff_snd.comp P.charts.aI7
  obtain ⟨L, c, hL, hLi, hquot, h0, h1, p8, hc⟩ :=
    M64.uet P.circle (Prod.snd ∘ A.map)
      (hsnd.continuous.comp_continuousOn hAc) (hsnd.comp_contMDiffOn hAi)
      (fun x s => congrArg Prod.snd (A.periodic x s))
      (fun x => by simp only [Function.comp_apply, A.bFl]; exact hzero x)
      (fun x => by simp only [Function.comp_apply, A.bLx]; exact hone x)
  have hsub : ay3 ⊆ aHP := by
    intro p hp
    exact hp 1 (mem_univ _)
  have hEq : ∀ p ∈ ay3,
      r * fderiv ℝ (fderiv ℝ L) p (EuclideanSpace.single (0 : Fin 2) 1)
          (EuclideanSpace.single (0 : Fin 2) 1) +
        r⁻¹ * fderiv ℝ (fderiv ℝ L) p (EuclideanSpace.single (1 : Fin 2) 1)
          (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by
    intro p hp
    apply udF P t A hr ai4 aD2
      (hAi.mono hsub) (hLi.mono hsub) _ hp
    intro q hq
    exact hquot q ⟨(hsub hq).1.le, (hsub hq).2.le⟩
  have aa9 := udX hLi p8 hEq
  have aWW := uer hr hL.continuousOn
    hLi aa9 p8 h0 h1
  have hc0 : c ≠ 0 := by
    intro he
    have hz : (delta : AddCircle circumference) = 0 := by
      simpa only [he, oY.a37.quotient, AddCircle.coe_zero] using hc.symm
    exact hdelta.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hdelta.le, cQ⟩).mp hz)
  refine ⟨c, hc0, hc, fun p hp => ?_⟩
  exact (hquot p hp).symm.trans (congrArg P.circle.quotient (aWW p hp))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric MeasureTheory Complex
open scoped Manifold ContDiff Topology
namespace PoincareMT.M64
open amO atB
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
set_option maxHeartbeats 1200000 in
theorem uwy (A : agw g c0 c1)
    {r : ℝ} (hr : 0 < r) (x : ℝ) (upper : Bool)
    (ai4 : A.area = aMt g c0 c1)
    (hAc : ContMDiffOn (𝓡 2) (𝓡 n) 1 A.map {p : aW | p 1 ∈ Icc (0 : ℝ) 1})
    (hAi : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    {c : ℝ → M} {sigma : ℝ → ℝ} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ c)
    (hcv : ∀ s, jV (n := n) c s ≠ 0) (oO : ContDiff ℝ 1 sigma)
    (hmono : Monotone sigma)
    (htrace : ∀ s, A.map (g8 s (if upper then 1 else 0)) = c (sigma s)) :
    let a := g8 x (if upper then 1 else 0)
    let q := chartAt (EuclideanSpace ℝ (Fin n)) (A.map a)
    let P := bSH r hr.ne' upper x
    let H := q ∘ A.map ∘ P
    ∃ (gE : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (DE : aO gE)
      (R d : ℝ), 0 < R ∧ R < 1 ∧ 0 < d ∧ d < R ∧
      let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
      let W := ball (0 : ℂ) R ∩ {z | 0 < z.im}
      let Kd := closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}
      let Wd := ball (0 : ℂ) d ∩ {z | 0 < z.im}
      let V := fun z => bdK (gE.jd (H z))
        (aEQ H R z)
      MapsTo (A.map ∘ P) K q.source ∧ ContDiffOn ℝ 1 H K ∧ ContDiffOn ℝ ∞ H W ∧
      (∀ z ∈ K, gE.jd =ᶠ[𝓝 (H z)] g.c7 q.symm) ∧
      (∀ z ∈ K, let T := fderivWithin ℝ H K z
        gE.inner (H z) (T 1) (T 1) = gE.inner (H z) (T I) (T I) ∧
          gE.inner (H z) (T 1) (T I) = 0) ∧
      (∀ z ∈ W, ahO (amD H) z = bfp DE H z (amD H z)) ∧
      ContinuousOn V Kd ∧ ContDiffOn ℝ 1 V Wd ∧
      (∀ z ∈ Kd, gE.inner (H z) (V z).1 (V z).1 = 1 ∧
        gE.inner (H z) (V z).1 (V z).2 = 0 ∧ gE.inner (H z) (V z).2 (V z).2 = 1) ∧
      MemLp (fun z => fderiv ℝ V z 1) 2 (volume.restrict Wd) ∧
      MemLp (fun z => fderiv ℝ V z I) 2 (volume.restrict Wd) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Kd, ∀ w ∈ Kd,
        ‖V z - V w‖ ≤ B * Real.sqrt ‖z - w‖) ∧
      ContDiffAt ℝ 1 (fun t : ℝ => (V (t : ℂ)).1) 0 := by
  let a := g8 x (if upper then 1 else 0)
  let q := chartAt (EuclideanSpace ℝ (Fin n)) (A.map a)
  let P := bSH r hr.ne' upper x
  let H := q ∘ A.map ∘ P
  obtain ⟨gE, DE, R, hR, hR1, hsrc, hH, hHi, d7, abP, heq, c98⟩ :=
    oBq A hr x upper ai4 hAc hAi aD2 hinj
  have eMk : c (sigma x) ∈ q.source := by
    rw [← htrace x]
    exact mem_chart_source _ _
  obtain ⟨hJ, hsJ, hcq, h8r⟩ := jv6 hc (A.map a) eMk (hcv (sigma x))
  let label := fun s : ℝ => sigma (x + r * s)
  have agN : ContDiff ℝ 1 label :=
    oO.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have clw : label 0 = sigma x := by simp [label]
  have laK : Monotone label := fun s t hst =>
    hmono (add_le_add le_rfl (mul_le_mul_of_nonneg_left hst hr.le))
  have hzero (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) :
      fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) z ≠ 0 := by
    intro hd
    have he : (1 : ℂ) = 0 := (c98 z hz) (by rw [hd]; rfl)
    exact one_ne_zero he
  have hb (s : ℝ) (_hs : ‖(s : ℂ)‖ ≤ R) : H (s : ℂ) = (q ∘ c) (label s) := by
    simp only [H, P, Function.comp_apply, jv8, htrace, label]
  obtain ⟨d, hd, hdR, hframe⟩ := uvu DE hR hJ hcq agN
    (Or.inl laK) (clw.symm ▸ hsJ) (clw.symm ▸ h8r)
    hH hHi hb abP heq hzero
  exact ⟨gE, DE, R, d, hR, hR1, hd, hdR,
    hsrc, hH, hHi, d7, abP, heq, hframe⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
theorem oBs {a : aW → ℝ}
    (ha : ContDiffOn ℝ ∞ a aHP) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hpos : ∀ x ∈ Icc (0 : ℝ) c9, 0 < a (g8 x s)) :
    Tendsto (fun m : ℕ => ∫ x in (0 : ℝ)..c9,
      fderiv ℝ (fun q => Real.log (a q + 1 / ((m : ℝ) + 1)))
        (g8 x s) (EuclideanSpace.single (1 : Fin 2) 1)) atTop
      (𝓝 (∫ x in (0 : ℝ)..c9,
        fderiv ℝ (fun q => Real.log (a q)) (g8 x s)
          (EuclideanSpace.single (1 : Fin 2) 1))) := by
  have hp (x : ℝ) : g8 x s ∈ aHP := hs
  have hP : (0 : ℝ) ≤ c9 := by unfold c9; positivity
  have hlim := uvl
    bWt ha s (fun x _ => hp x) hpos
  have heq : (∫ x in Icc (0 : ℝ) c9,
      fderiv ℝ a (g8 x s) (EuclideanSpace.single (1 : Fin 2) 1) /
        a (g8 x s)) =
      ∫ x in Icc (0 : ℝ) c9,
        fderiv ℝ (fun q => Real.log (a q)) (g8 x s)
          (EuclideanSpace.single (1 : Fin 2) 1) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hd := (ha.contDiffAt (bWt.mem_nhds (hp x))).differentiableAt
      (by simp)
    dsimp only
    rw [(hd.hasFDerivAt.log (hpos x hx).ne').fderiv]
    simp only [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [heq] at hlim
  simpa only [intervalIntegral.integral_of_le hP, integral_Icc_eq_integral_Ioc] using hlim
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem uwA
    (D : aO g) (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt g c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hA : Qk (𝓡 2) (𝓡 n) ∞ A.map aHP)
    {lo hi K : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi < 1) (hK : 0 ≤ K)
    (hsec : ∀ p ∈ ay3, D.oH (A.map p)
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (0 : Fin 2) 1))
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (1 : Fin 2) 1)) ≤ K)
    (uwC : ∀ x ∈ Icc (0 : ℝ) c9,
      0 < aE9 g r A.map (g8 x lo))
    (uwD : ∀ x ∈ Icc (0 : ℝ) c9,
      0 < aE9 g r A.map (g8 x hi)) :
    -(1 / 2 : ℝ) * r⁻¹ *
      ((∫ x in (0 : ℝ)..c9,
        fderiv ℝ (fun q => Real.log (aE9 g r A.map q))
          (g8 x hi) (EuclideanSpace.single (1 : Fin 2) 1)) -
        ∫ x in (0 : ℝ)..c9,
          fderiv ℝ (fun q => Real.log (aE9 g r A.map q))
            (g8 x lo) (EuclideanSpace.single (1 : Fin 2) 1)) ≤ K * A.area := by
  have hE := k64 (g := g) r bWt hA
  have hL := oBs hE ⟨hlo, hlh.trans_lt hhi⟩ uwC
  have hU := oBs hE ⟨hlo.trans_le hlh, hhi⟩ uwD
  have hbound := ge_of_tendsto ((hU.sub hL).const_mul r⁻¹)
    (Eventually.of_forall (fun m : ℕ =>
      uwE D A hr ai4 aD2 hA
        hlo hlh hhi hK (show 0 < 1 / ((m : ℝ) + 1) by positivity) hsec))
  linarith
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {d : ℕ} {c0 c1 : ℝ → M}
theorem uve
    (F : bY n M (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b)
    (A : agw (F.metric t) c0 c1) {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt (F.metric t) c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ (F.metric t) A.map p 0 0 =
        r⁻¹ * xZ (F.metric t) A.map p 1 1 ∧
      xZ (F.metric t) A.map p 0 1 = 0)
    (hA : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map
      {p : aW | p 1 ∈ Ioo (0 : ℝ) 1})
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hTF : ∀ s ∈ Ioo (-epsilon) epsilon, t + s ∈ Ioo a b)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    {dQ : ℝ × EuclideanSpace ℝ (Fin d) → M}
    (aaV : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 d)) (𝓡 n) ∞ dQ
      (Ioo (-epsilon) epsilon ×ˢ O))
    {h : aW → EuclideanSpace ℝ (Fin d)}
    (hh : ContDiffOn ℝ 1 h pJ) (hmap : MapsTo h pJ O)
    (hbase : ∀ p, dQ (0, h p) = A.map p)
    (aDY : ∀ s x y, dQ (s, h (g8 (x + c9) y)) =
      dQ (s, h (g8 x y))) :
    let v := fun s p => dQ (s, h p)
    let R := fun p =>
      r * (F.connection t).e4 (v 0 p)
        (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) +
      r⁻¹ * (F.connection t).e4 (v 0 p)
        (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
        (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    HasDerivAt (fun s => ∫ p in pJ,
        aE9 (F.metric (t + s)) r (v s) p)
      (r⁻¹ * (∫ x in Icc (0 : ℝ) c9,
        bCy (F.metric t) v 1 (g8 x 1) -
          bCy (F.metric t) v 1 (g8 x 0)) -
        ∫ p in pJ, R p) 0 := by
  let v := fun s p => dQ (s, h p)
  let J := bCy (F.metric t) v
  have oA0 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) (𝓡 n) ∞ dQ
      (Ioo (-epsilon) epsilon ×ˢ O) := by
    simpa +instances only [modelWithCornersSelf_prod, chartedSpaceSelf_prod] using! aaV
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon) epsilon := ⟨by linarith, hepsilon⟩
  have hv0 : ContMDiffOn (𝓡 2) (𝓡 n) 1 (v 0) pJ :=
    (aaV.of_le (by simp)).comp (contMDiffOn_const.prodMk hh.contMDiffOn)
      (fun _ hp => ⟨hzero, hmap hp⟩)
  have hV := oA1 isOpen_Ioo hO oA0 hh hmap hzero
  have hc (i : Fin 2) : ContinuousOn (J i) pJ :=
    oA2 (F.metric t) hv0 hV.continuousOn i
  have ajN := uuV A hbase aDY hc hA 0
  have ahw : (∫ y in Icc (0 : ℝ) 1, r * J 0 (g8 c9 y)) =
      ∫ y in Icc (0 : ℝ) 1, r * J 0 (g8 0 y) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact congrArg (fun z : ℝ => r * z) (ajN y hy)
  have htrace (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      IntegrableOn (fun x => J 1 (g8 x y)) (Icc (0 : ℝ) c9) volume := by
    have w8 : Continuous (fun x : ℝ => g8 x y) := by
      unfold g8
      fun_prop
    exact ((hc 1).comp w8.continuousOn
      (fun _ hx => ⟨hx.1, hx.2, hy.1, hy.2⟩)).integrableOn_compact isCompact_Icc
  have lU : ay3 ⊆ {p : aW | p 1 ∈ Ioo (0 : ℝ) 1} := by
    intro p hp
    exact hp 1 (mem_univ _)
  have hd := uvh F ht A hr ai4 aD2
    (hA.mono lU) hepsilon hTF hO oA0 hh hmap hbase
  apply hd.congr_deriv
  dsimp only
  change ((∫ x in Icc (0 : ℝ) c9, r⁻¹ * J 1 (g8 x 1)) -
      (∫ x in Icc (0 : ℝ) c9, r⁻¹ * J 1 (g8 x 0))) +
      ((∫ y in Icc (0 : ℝ) 1, r * J 0 (g8 c9 y)) -
        ∫ y in Icc (0 : ℝ) 1, r * J 0 (g8 0 y)) - _ = _
  rw [ahw, sub_self, add_zero, integral_const_mul, integral_const_mul,
    integral_sub (htrace 1 (by simp)) (htrace 0 (by simp)), mul_sub]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set MeasureTheory Metric
open scoped Topology ContDiff
namespace PoincareMT.bs8
open Proofs.lT
variable {C : Type*} [Qh C] [Ql ℝ C]
  [CompleteSpace C] [ProperSpace C]
theorem utW {beta : C → ℝ} {v d : ℝ → C} {L : ℝ → ℝ}
    {r rho k : ℝ} (hr : 0 < r) (jD : 0 < rho) (hk : k ≠ 0)
    (aam : ContDiffOn ℝ 1 beta (ball 0 (2 * rho)))
    (hv : AbsolutelyContinuousOnInterval v 0 Real.pi)
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 rho))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      v t - v s = ∫ theta in s..t, d theta)
    (hL : ContinuousOn L (Icc (0 : ℝ) Real.pi))
    (auN : ∀ theta ∈ Icc (0 : ℝ) Real.pi,
      lO (k * L theta) = lO (k * beta (v theta)))
    (c97 : ℝ → ℝ) (hb : ContinuousOn c97 (Icc (-r) r))
    (hbr : c97 r = L 0)
    (bs4 : ∀ s ∈ Icc (-r) r,
      lO (k * beta (bmy r (v 0) (v Real.pi) s)) =
        lO (k * c97 s)) :
    let B := guR beta v L
    let center := (1 / 2 : ℝ) • (v 0 + v Real.pi)
    let u := aYN B r center v 0
    let W := aTu B r center v d 0
    let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
    MemLp u 2 (volume.restrict S) ∧ (∀ i, MemLp (W i) 2 (volume.restrict S)) ∧
      (∀ z, lO (k * u z) =
        lO (k * aYN beta r center v 0 z)) ∧
      ∀ (test : aW → ℝ), ContDiff ℝ 1 test → ∀ i : Fin 2,
        (∫ z in S, W i z * test z + u z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
          r * (∫ theta in (0 : ℝ)..Real.pi,
            L theta * test (r • lO theta) * lO theta i) -
          (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
            ∫ s in (-r)..r, c97 s * test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  let B := guR beta v L
  let center := (1 / 2 : ℝ) • (v 0 + v Real.pi)
  have hvc : ContinuousOn v (Icc (0 : ℝ) Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using hv.continuousOn
  have hclosed : closedBall (0 : C) rho ⊆ ball 0 (2 * rho) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨hB, htrace, oAB⟩ := utX hk aam hvc
    (fun _ ht => hclosed (hvb ht)) hL auN
  let chord := bmy r (v 0) (v Real.pi)
  have ahd : Continuous chord := by
    change Continuous (fun s => bmy r (v 0) (v Real.pi) s)
    simp only [bmy, AffineMap.lineMap_apply_module]
    fun_prop
  have utY : MapsTo chord (Icc (-r) r) (ball 0 (2 * rho)) := by
    intro s hs
    apply hclosed
    apply (convex_closedBall (0 : C) rho).mapsTo_lineMap
      (hvb ⟨Real.pi_pos.le, le_rfl⟩) (hvb ⟨le_rfl, Real.pi_pos.le⟩)
    exact ⟨div_nonneg (by linarith [hs.1]) (by positivity),
      (div_le_one (by positivity : 0 < 2 * r)).mpr (by linarith [hs.2])⟩
  have hright : chord r = v 0 := by
    have hratio : (r + r) / (2 * r) = 1 := by
      rw [← two_mul, div_self (mul_ne_zero (by norm_num) hr.ne')]
    simp only [chord, bmy, hratio, AffineMap.lineMap_apply_one]
  have hbase : B (chord r) = c97 r := by
    rw [hright, hbr]
    exact htrace 0 ⟨le_rfl, Real.pi_pos.le⟩
  have hdiam (s : ℝ) (hs : s ∈ Icc (-r) r) : B (chord s) = c97 s := by
    have h := oAC isPreconnected_Icc hk
      (hB.continuousOn.comp ahd.continuousOn utY) hb
      (fun t ht => (oAB (chord t)).trans (bs4 t ht))
      (show r ∈ Icc (-r) r from ⟨by linarith, le_rfl⟩) s hs
    change B (chord s) = c97 s + (B (chord r) - c97 r) at h
    simpa only [hbase, sub_self, add_zero] using h
  have hDB : ContinuousOn (fderiv ℝ B) (closedBall 0 rho) :=
    (hB.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hclosed
  obtain ⟨K0, hK0⟩ := (isCompact_closedBall (0 : C) rho).exists_bound_of_continuousOn hDB
  let K := max K0 0
  have hK : 0 ≤ K := le_max_right _ _
  have hD (y : C) (hy : y ∈ closedBall 0 rho) : ‖fderiv ℝ B y‖ ≤ K :=
    (hK0 y hy).trans (le_max_left _ _)
  have h0 : center ∈ closedBall 0 rho := fJB
    (hvb ⟨le_rfl, Real.pi_pos.le⟩) (hvb ⟨Real.pi_pos.le, le_rfl⟩)
  obtain ⟨hu, hW⟩ := eMj hr jD hK hvc hB h0 hvb hd hD (0 : aW)
  refine ⟨hu, hW, fun z => oAB _, ?_⟩
  intro test af3 i
  rw [(jtk hr jD hK hv hB hvb hd hinc hD test af3 i).2]
  congr 1
  · congr 1
    apply intervalIntegral.integral_congr
    intro theta lX
    dsimp only
    rw [htrace theta (by simpa only [uIcc_of_le Real.pi_pos.le] using lX)]
  · congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    exact congrArg (fun t => t * test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (hdiam s (by simpa only [uIcc_of_le (by linarith : -r ≤ r)] using hs))
end PoincareMT.bs8
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT.bs8
open aqW avb Proofs.lT
theorem oAn {C : Type*} [Qh C] [Ql ℝ C]
    {v : ℝ → C} {v0 : C} {r rho : ℝ} (hr : 0 < r)
    (h0 : v0 ∈ closedBall 0 rho)
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 rho))
    {x z : aW} (hz : z ∈ closedBall x r ∩ {z | x 1 ≤ z 1}) :
    asZ r v0 v (bLy x z).1 (bLy x z).2 ∈
      closedBall 0 rho := by
  rw [← jto] at hz
  exact cfI hr h0 (hvb hz.2) hz.1
theorem uti {C M : Type*} [Qh C] [Ql ℝ C]
    {P : C → M} {beta : C → ℝ} {obs : M → aW} {k : ℝ}
    {v : ℝ → C} {v0 : C} {r rho : ℝ} (hr : 0 < r)
    (h0 : v0 ∈ closedBall 0 rho)
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 rho))
    (auN : ∀ y ∈ closedBall 0 rho, obs (P y) = lO (k * beta y))
    {x z : aW} (hz : z ∈ closedBall x r ∩ {z | x 1 ≤ z 1}) :
    obs (aYN P r v0 v x z) = lO (k * aYN beta r v0 v x z) :=
  auN _ (oAn hr h0 hvb hz)
theorem utj {n m N : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {P : Qa ℝ (Fin N) → M} {e : M → Qa ℝ (Fin m)}
    {v d : ℝ → Qa ℝ (Fin N)} {v0 : Qa ℝ (Fin N)}
    {r rho : ℝ} (hr : 0 < r) (jD : 0 < rho)
    (he : Qr (𝓡 n) (𝓡 m) 1 e)
    (hP : Qk (𝓡 N) (𝓡 n) 1 P (ball 0 (2 * rho)))
    (h0 : v0 ∈ closedBall 0 rho)
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 rho))
    {x z : aW} (hz : z ∈ closedBall x r ∩ {z | x 1 ≤ z 1}) (i : Fin 2) :
    aTu (e ∘ P) r v0 v d x i z ∈
      range (mfderiv (𝓡 n) (𝓡 m) e (aYN P r v0 v x z)) := by
  let p := bLy x z
  let y := asZ r v0 v p.1 p.2
  have hy : y ∈ ball 0 (2 * rho) :=
    (closedBall_subset_ball (by linarith)) (oAn hr h0 hvb hz)
  have hPd := (hP.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hD : fderiv ℝ (e ∘ P) y =
      (mfderiv (𝓡 n) (𝓡 m) e (P y)).comp (mfderiv (𝓡 N) (𝓡 n) P y) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp y ((he (P y)).mdifferentiableAt one_ne_zero) hPd
  refine ⟨r⁻¹ • (lO p.2 i • mfderiv (𝓡 N) (𝓡 n) P y (v p.2 - v0) +
    aoc p.2 i • mfderiv (𝓡 N) (𝓡 n) P y (d p.2)), ?_⟩
  change _ = r⁻¹ • (lO p.2 i • fderiv ℝ (e ∘ P) y (v p.2 - v0) +
    aoc p.2 i • fderiv ℝ (e ∘ P) y (d p.2))
  simp only [hD, map_smul, map_add]
  rfl
end PoincareMT.bs8
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "S" => interior pJ
local notation "I" => Icc (0 : ℝ) c9
theorem uq1 {N : ℕ} {x r : ℝ}
    (hr0 : 0 ≤ r) (hx : r < x) (hP : x + r < c9) (hr : r < 1)
    (u v dP6 dP7 : aW → Qa ℝ (Fin N))
    (cz1 cz2 : ℝ → Qa ℝ (Fin N)) (i : Fin 2)
    (hu : MemLp u 2 (volume.restrict (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})))
    (hv : MemLp v 2 (volume.restrict (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})))
    (hoU : MemLp dP6 2 (volume.restrict (closedBall (g8 x 0) r ∩ S)))
    (hoV : MemLp dP7 2 (volume.restrict (closedBall (g8 x 0) r ∩ S)))
    (ho : Qm cz1 I) (hn : Qm cz2 I)
    (heq : EqOn cz1 cz2 (I \ Icc (x - r) (x + r)))
    (alh : ∀ (test : aW → ℝ), Qj ℝ 1 test → ∀ j : Fin N,
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        v z j * test z + u z j * fderiv ℝ test z (basis i)) =
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        dP7 (z + g8 x 0) j * test z +
          dP6 (z + g8 x 0) j * fderiv ℝ test z (basis i)) +
      (basis 1) i *
        ((∫ s in (-r)..r, cz1 (s + x) j * test (s • basis 0)) -
          ∫ s in (-r)..r, cz2 (s + x) j * test (s • basis 0)))
    (phi : aW → ℝ) (jw : Qj ℝ 1 phi) :
    (∫ p in closedBall (g8 x 0) r ∩ S, phi p • v (p - g8 x 0)) +
      (∫ p in closedBall (g8 x 0) r ∩ S,
        fderiv ℝ phi p (basis i) • u (p - g8 x 0)) =
      (∫ p in closedBall (g8 x 0) r ∩ S, phi p • dP7 p) +
      (∫ p in closedBall (g8 x 0) r ∩ S, fderiv ℝ phi p (basis i) • dP6 p) +
      if i = 1 then
        (∫ y in I, phi (g8 y 0) • cz1 y) -
          ∫ y in I, phi (g8 y 0) • cz2 y else 0 := by
  have hp : MemLp phi 2 (volume.restrict (closedBall (g8 x 0) r ∩ S)) :=
    (biZ jw.continuous).mono_measure
    (Measure.restrict_mono inter_subset_right le_rfl)
  have hq : MemLp (fun p => fderiv ℝ phi p (basis i)) 2
      (volume.restrict (closedBall (g8 x 0) r ∩ S)) :=
    (biZ
    ((jw.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := basis i)))).mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl)
  have hc := jw.continuous.comp (dP1 0).continuous
  have hio : IntegrableOn (fun y => phi (g8 y 0) • cz1 y) I :=
    (hc.continuousOn.smul ho).integrableOn_compact isCompact_Icc
  have hin : IntegrableOn (fun y => phi (g8 y 0) • cz2 y) I :=
    (hc.continuousOn.smul hn).integrableOn_compact isCompact_Icc
  ext j
  have aqc : ((∫ y in I, phi (g8 y 0) • cz1 y) -
      ∫ y in I, phi (g8 y 0) • cz2 y) j =
      (∫ y in I, cz1 y j * phi (g8 y 0)) -
        ∫ y in I, cz2 y j * phi (g8 y 0) := by
    rw [PiLp.sub_apply, eval_integral_piLp hio.eval_piLp j,
      eval_integral_piLp hin.eval_piLp j]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_comm]
  rw [oAy (feB hu)
    (feB hv) hp hq j, PiLp.add_apply,
    oAy hoU hoV hp hq j]
  have aar := oAz hr0 hx hP hr
    (fun z => u z j) (fun z => v z j) (fun z => dP6 z j) (fun z => dP7 z j)
    (fun y => cz1 y j) (fun y => cz2 y j) i
    ((EuclideanSpace.proj j).continuous.comp_continuousOn ho)
    ((EuclideanSpace.proj j).continuous.comp_continuousOn hn)
    (fun y hy => congrArg (fun z => z j) (heq hy))
    (fun test af3 => alh test af3 j) phi jw
  rw [aar]
  congr 1
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply, aqc]
theorem uq2 {x r : ℝ}
    (hr0 : 0 ≤ r) (hx : r < x) (hP : x + r < c9) (hr : r < 1)
    (u v dP6 dP7 : aW → ℝ) (cz1 cz2 : ℝ → ℝ) (i : Fin 2)
    (hu : MemLp u 2 (volume.restrict (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})))
    (hv : MemLp v 2 (volume.restrict (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})))
    (hoU : MemLp dP6 2 (volume.restrict (closedBall (g8 x 0) r ∩ S)))
    (hoV : MemLp dP7 2 (volume.restrict (closedBall (g8 x 0) r ∩ S)))
    (ho : Qm cz1 I) (hn : Qm cz2 I)
    (heq : EqOn cz1 cz2 (I \ Icc (x - r) (x + r)))
    (alh : ∀ (test : aW → ℝ), Qj ℝ 1 test →
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        v z * test z + u z * fderiv ℝ test z (basis i)) =
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        dP7 (z + g8 x 0) * test z +
          dP6 (z + g8 x 0) * fderiv ℝ test z (basis i)) +
      (basis 1) i *
        ((∫ s in (-r)..r, cz1 (s + x) * test (s • basis 0)) -
          ∫ s in (-r)..r, cz2 (s + x) * test (s • basis 0)))
    (phi : aW → ℝ) (jw : Qj ℝ 1 phi) :
    (∫ p in closedBall (g8 x 0) r ∩ S, phi p * v (p - g8 x 0)) +
      (∫ p in closedBall (g8 x 0) r ∩ S,
        fderiv ℝ phi p (basis i) * u (p - g8 x 0)) =
      (∫ p in closedBall (g8 x 0) r ∩ S, phi p * dP7 p) +
      (∫ p in closedBall (g8 x 0) r ∩ S, fderiv ℝ phi p (basis i) * dP6 p) +
      if i = 1 then
        (∫ y in I, phi (g8 y 0) * cz1 y) -
          ∫ y in I, phi (g8 y 0) * cz2 y else 0 := by
  have hp : MemLp phi 2 (volume.restrict (closedBall (g8 x 0) r ∩ S)) :=
    (biZ jw.continuous).mono_measure
    (Measure.restrict_mono inter_subset_right le_rfl)
  have hq : MemLp (fun p => fderiv ℝ phi p (basis i)) 2
      (volume.restrict (closedBall (g8 x 0) r ∩ S)) :=
    (biZ
    ((jw.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := basis i)))).mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl)
  rw [laf (feB hu)
    (feB hv) hp hq,
    laf hoU hoV hp hq]
  rw [oAz hr0 hx hP hr u v dP6 dP7 cz1 cz2 i
    ho hn heq alh phi jw]
  congr 1
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply, mul_comm]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
variable {E : Type*} [Qh E] [Ql ℝ E] [CompleteSpace E]
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "I" => Icc (0 : ℝ) c9
local notation "a" => c9 / 2
local notation "ei" i => EuclideanSpace.single (i : Fin 2) (1 : ℝ)
theorem usy
    {u V : aW → E} (hu : Integrable u mu) (hV : Integrable V mu)
    {c0 c1 : ℝ → E} (hc0 : IntegrableOn c0 I volume) (hc1 : IntegrableOn c1 I volume)
    (alh : ∀ phi : aW → ℝ, Qj ℝ 1 phi →
      (∫ p in S, phi p • V p) + (∫ p in S, fderiv ℝ phi p (ei 1) • u p) =
        ∫ x in I, phi (g8 x 1) • c1 x - phi (g8 x 0) • c0 x)
    {f g : aW → ℝ} (hf : Qj ℝ 1 f) (hg : Qj ℝ 1 g) :
    (∫ p in S, cQD f g p • V p) +
      (∫ p in S, cQD (fun q => fderiv ℝ f q (ei 1))
        (fun q => fderiv ℝ g q (ei 1)) p • u p) =
      ∫ x in I, cQD f g (g8 x 1) • c1 x -
        cQD f g (g8 x 0) • c0 x := by
  have hl := (oAc measurable_id feF.1
    feF.2 hV hf hg).add
      (oAd measurable_id
        feF.1 feF.2 hu hf hg 1 (Or.inl rfl))
  obtain ⟨C, hC0, hC⟩ := k91 hf.continuous hg.continuous
  have hr : Tendsto (fun j => ∫ x in I,
      clE j f g (g8 x 1) • c1 x -
        clE j f g (g8 x 0) • c0 x) atTop
      (𝓝 (∫ x in I, cQD f g (g8 x 1) • c1 x -
        cQD f g (g8 x 0) • c0 x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => C * (‖c1 x‖ + ‖c0 x‖))
    · intro j
      have hm (s : ℝ) : AEStronglyMeasurable
          (fun x => clE j f g (g8 x s)) (volume.restrict I) :=
        ((h8d hf hg j).continuous.comp
          (dP1 s).continuous).aestronglyMeasurable
      exact ((hm 1).smul hc1.aestronglyMeasurable).sub ((hm 0).smul hc0.aestronglyMeasurable)
    · exact (hc1.norm.add hc0.norm).const_mul C
    · intro j
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have h0 : g8 x 0 ∈ pJ := ⟨hx.1, hx.2, le_rfl, zero_le_one⟩
      have h1 : g8 x 1 ∈ pJ := ⟨hx.1, hx.2, zero_le_one, le_rfl⟩
      calc
        _ ≤ ‖clE j f g (g8 x 1) • c1 x‖ +
            ‖clE j f g (g8 x 0) • c0 x‖ := norm_sub_le _ _
        _ ≤ C * ‖c1 x‖ + C * ‖c0 x‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_right (hC j _ h1) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hC j _ h0) (norm_nonneg _))
        _ = _ := by ring
    · filter_upwards [(usY (s := 0) ⟨le_rfl, zero_le_one⟩).2] with x hx
      have h0 : g8 x 0 0 ≠ a := hx
      have h1 : g8 x 1 0 ≠ a := hx
      apply tendsto_const_nhds.congr'
      filter_upwards [jvQ hf hg h0 1,
        jvQ hf hg h1 1] with j hj0 hj1
      rw [hj0.1, hj1.1]
  apply tendsto_nhds_unique hl
  exact hr.congr' (Eventually.of_forall fun j =>
    (alh _ (h8d hf hg j)).symm)
theorem usz
    {u V : aW → E} (hu : Integrable u mu) (hV : Integrable V mu) (D : E)
    (alh : ∀ phi : aW → ℝ, Qj ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p • V p) + (∫ p in S, fderiv ℝ phi p (ei 0) • u p) =
        (∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s)) • D)
    {f g : aW → ℝ} (hf : Qj ℝ 1 f) (hg : Qj ℝ 1 g)
    (hmatch : ∀ s ∈ Icc (0 : ℝ) 1, f (g8 a s) = g (g8 a s))
    (j6 : ∀ s ∈ Icc (0 : ℝ) 1,
      g (g8 c9 s) = f (g8 0 s)) :
    (∫ p in S, cQD f g p • V p) +
      (∫ p in S, cQD (fun q => fderiv ℝ f q (ei 0))
        (fun q => fderiv ℝ g q (ei 0)) p • u p) =
      (∫ s in Icc (0 : ℝ) 1, g (g8 c9 s)) • D := by
  have hl := (oAc measurable_id feF.1
    feF.2 hV hf hg).add
      (oAd measurable_id
        feF.1 feF.2 hu hf hg 0 (Or.inr hmatch))
  have hseq (j : ℕ) :
      (∫ p in S, clE j f g p • V p) +
        (∫ p in S, fderiv ℝ (clE j f g) p (ei 0) • u p) =
      (∫ s in Icc (0 : ℝ) 1, g (g8 c9 s)) • D := by
    have h := alh _ (h8d hf hg j) (by
      intro s hs
      rw [(k92 j s).1, (k92 j s).2]
      exact j6 s hs)
    simpa only [(k92 j _).2] using h
  apply tendsto_nhds_unique hl
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun j => (hseq j).symm)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem uqL
    {T : aW → aW} (hT : Qt ℝ T)
    {eta rho : ℝ → ℝ} (jh : Qt ℝ eta) {t : ℝ}
    (aRK : ∀ x s, T (g8 x s) = g8 (x + t * eta x * rho s) s)
    (p : aW) :
    fderiv ℝ T p e0 0 = 1 + t * deriv eta (p 0) * rho (p 1) := by
  have hpoint : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  have hfun : (fun x => T (g8 x (p 1)) 0) =
      fun x => x + t * eta x * rho (p 1) := by
    funext x
    rw [aRK]
    rfl
  have hd := guE hT (p 0) (p 1)
  rw [hpoint, hfun] at hd
  exact hd.unique ((hasDerivAt_id (p 0)).add
    (((jh (p 0)).hasDerivAt.const_mul t).mul_const (rho (p 1))))
theorem uqM
    {T : aW → aW} (hT : Qt ℝ T)
    {eta rho : ℝ → ℝ} (jD : Qt ℝ rho) {t : ℝ}
    (aRK : ∀ x s, T (g8 x s) = g8 (x + t * eta x * rho s) s)
    (p : aW) :
    fderiv ℝ T p e1 0 = t * eta (p 0) * deriv rho (p 1) := by
  have hpoint : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  have hfun : (fun s => T (g8 (p 0) s) 0) =
      fun s => p 0 + t * eta (p 0) * rho s := by
    funext s
    rw [aRK]
    rfl
  have hd := ozO hT (p 0) (p 1)
  rw [hpoint, hfun] at hd
  exact hd.unique (((jD (p 1)).hasDerivAt.const_mul (t * eta (p 0))).const_add (p 0))
theorem oAg
    (T : ℝ → aW ≃ₜ aW) (kJ : ∀ t p, T t p 1 = p 1)
    (eta rho : ℝ → ℝ) {C : ℝ} (hC : ∀ x, |eta x| ≤ C)
    (aRK : ∀ᶠ t : ℝ in 𝓝 0, ∀ x s,
      T t (g8 x s) = g8 (x + t * eta x * rho s) s)
    (p : aW) : Tendsto (fun t => (T t).symm p 0) (𝓝 0) (𝓝 (p 0)) := by
  let tau := fun t => jvK (T t) (kJ t) (p 1)
  let theta := fun x => eta x * rho (p 1)
  have hb (x : ℝ) : |theta x| ≤ C * |rho (p 1)| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)
  have hv : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, tau t x = x + t * theta x := by
    filter_upwards [aRK] with t ht x
    change T t (g8 x (p 1)) 0 = x + t * (eta x * rho (p 1))
    rw [ht]
    change x + t * eta x * rho (p 1) = _
    ring
  have h := us5 tau theta hb hv (p 0)
  have hpoint : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  change Tendsto (fun t => (T t).symm (g8 (p 0) (p 1)) 0) (𝓝 0) (𝓝 (p 0)) at h
  simpa only [hpoint] using h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem ozF
    {E : Type*} [Qh E] [Ql ℝ E] [CompleteSpace E]
    (T : aW ≃ₜ aW) (hT : Qt ℝ T)
    (hi : Qt ℝ T.symm) (kJ : ∀ p, T p 1 = p 1)
    (hpos : ∀ p, 0 < fderiv ℝ T p e0 0)
    (hzero : ∀ s, T (g8 0 s) = g8 0 s)
    (p8 : ∀ s, T (g8 c9 s) = g8 c9 s)
    (phi : aW → ℝ) (c : ℝ → E) (s : ℝ) :
    (∫ x in Icc (0 : ℝ) c9, dP2 T phi
      (g8 x s) • c x) =
    ∫ x in Icc (0 : ℝ) c9,
      phi (g8 x s) • c (T (g8 x s) 0) := by
  let tau := jvK T kJ s
  have ht : Qt ℝ tau := fun x =>
    (guE hT x s).differentiableAt
  have hm : Qu tau := strictMono_of_hasDerivAt_pos
    (fun x => guE hT x s)
    (fun x => hpos (g8 x s))
  have h0 : tau 0 = 0 := by change T (g8 0 s) 0 = 0; rw [hzero]; rfl
  have hP : tau c9 = c9 := by
    change T (g8 c9 s) 0 = c9
    rw [p8]
    rfl
  rw [← ur4 ht hm h0 hP
    (fun x => dP2 T phi (g8 x s) • c x)]
  apply integral_congr_ae
  filter_upwards [] with x
  have hpoint : g8 (tau x) s = T (g8 x s) :=
    (k9O kJ x s).symm
  rw [ur5 T kJ hT, hpoint, ← mul_smul,
    (ozG T hT hi kJ phi (g8 x s)).2]
  rfl
theorem ozc
    {E : Type*} [Qh E] [Ql ℝ E] [CompleteSpace E]
    (T : aW ≃ₜ aW) (hT : Qj ℝ ∞ T) (hi : Qj ℝ ∞ T.symm)
    (kJ : ∀ p, T p 1 = p 1) (hpos : ∀ p, 0 < fderiv ℝ T p e0 0)
    (hpre : T ⁻¹' S = S)
    (hzero : ∀ s, T (g8 0 s) = g8 0 s)
    (p8 : ∀ s, T (g8 c9 s) = g8 c9 s)
    (u V : aW → E) (d : E)
    (ajN : ∀ phi : aW → ℝ, Qj ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p • V p) + (∫ p in S, fderiv ℝ phi p e0 • u p) =
        (∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s)) • d)
    (phi : aW → ℝ) (hp : Qj ℝ 1 phi)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1,
      phi (g8 c9 s) = phi (g8 0 s)) :
    (∫ p in S, phi p • (fderiv ℝ T p e0 0 • V (T p))) +
      (∫ p in S, fderiv ℝ phi p e0 • u (T p)) =
      (∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s)) • d := by
  have hz (s : ℝ) : T.symm (g8 0 s) = g8 0 s :=
    (congrArg T.symm (hzero s)).symm.trans (T.symm_apply_apply _)
  have hP (s : ℝ) : T.symm (g8 c9 s) = g8 c9 s :=
    (congrArg T.symm (p8 s)).symm.trans (T.symm_apply_apply _)
  rw [ozH T hT hi kJ hpos hpre u V hp]
  rw [ajN _ (hp.comp (hi.of_le (by simp))) (by
    intro s hss
    simpa only [Function.comp_apply, hz, hP] using hs s hss)]
  simp only [Function.comp_apply, hP]
theorem ozb
    {E : Type*} [Qh E] [Ql ℝ E] [CompleteSpace E]
    (T : aW ≃ₜ aW) (hT : Qj ℝ ∞ T) (hi : Qj ℝ ∞ T.symm)
    (kJ : ∀ p, T p 1 = p 1) (hpos : ∀ p, 0 < fderiv ℝ T p e0 0)
    (hpre : T ⁻¹' S = S)
    (hzero : ∀ s, T (g8 0 s) = g8 0 s)
    (p8 : ∀ s, T (g8 c9 s) = g8 c9 s)
    {u V0 V1 : aW → E} (hu : MemLp u 2 mu)
    (hV0 : MemLp V0 2 mu) (hV1 : MemLp V1 2 mu)
    {c0 c1 : ℝ → E} (hc0 : Qq c0) (hc1 : Qq c1) (d : E)
    (fq : ∀ phi : aW → ℝ, Qj ℝ 1 phi →
      (∫ p in S, phi p • V1 p) + (∫ p in S, fderiv ℝ phi p e1 • u p) =
        ∫ x in Icc (0 : ℝ) c9,
          phi (g8 x 1) • c1 x - phi (g8 x 0) • c0 x)
    (ajN : ∀ phi : aW → ℝ, Qj ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p • V0 p) + (∫ p in S, fderiv ℝ phi p e0 • u p) =
        (∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s)) • d)
    (phi : aW → ℝ) (hp : Qj ℝ 1 phi) :
    (∫ p in S, phi p • (fderiv ℝ T p e1 0 • V0 (T p) + V1 (T p))) +
      (∫ p in S, fderiv ℝ phi p e1 • u (T p)) =
      ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 1) • c1 (T (g8 x 1) 0) -
          phi (g8 x 0) • c0 (T (g8 x 0) 0) := by
  let c96 := dP3 T phi
  let erk := dP2 T phi
  have hsmooth := k9P T hi hp (by simp)
  have ht := hT.differentiable (by simp)
  have hit := hi.differentiable (by simp)
  have hz (s : ℝ) : c96 (g8 0 s) = 0 :=
    ozI T hit hzero phi s
  have hP (s : ℝ) : c96 (g8 c9 s) = 0 :=
    ozI T hit p8 phi s
  have guK := ajN c96 hsmooth.1 (by intro s _; rw [hz, hP])
  simp only [hP, integral_zero, zero_smul] at guK
  rw [ozJ T hT hi kJ hpos hpre hu hV0 hV1 hp,
    guK, zero_add, fq erk hsmooth.2]
  have ozK {c : ℝ → E} (hc : Qq c) (s : ℝ) :
      IntegrableOn (fun x => erk (g8 x s) • c x) (Icc 0 c9) volume := by
    have hh := (hsmooth.2.continuous.comp
      (dP1 s).continuous).smul hc
    exact hh.continuousOn.integrableOn_compact isCompact_Icc
  have ozL {c : ℝ → E} (hc : Qq c) (s : ℝ) :
      IntegrableOn (fun x => phi (g8 x s) • c (T (g8 x s) 0))
        (Icc 0 c9) volume := by
    have hh := (hp.continuous.comp (dP1 s).continuous).smul
      (hc.comp (jvK T kJ s).continuous)
    exact hh.continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_sub (ozK hc1 1) (ozK hc0 0),
    ozF T ht hit kJ hpos hzero p8,
    ozF T ht hit kJ hpos hzero p8,
    integral_sub (ozL hc1 1) (ozL hc0 0)]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped Topology ContDiff intervalIntegral
namespace PoincareMT
theorem ut0
    {P Q : ℝ → ℝ} (hP : IntegrableOn P (Icc (0 : ℝ) 1) volume)
    (hQ : IntegrableOn Q (Icc (0 : ℝ) 1) volume)
    (alh : ∀ phi : ℝ → ℝ, Qj ℝ ∞ phi → HasCompactSupport phi →
      (∫ s in Icc (0 : ℝ) 1, deriv phi s * P s) +
        (∫ s in Icc (0 : ℝ) 1, phi s * Q s) = 0) :
    Qm (fun s => ∫ x in (0 : ℝ)..s, Q x) (Icc (0 : ℝ) 1) ∧
      (∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), P s = ∫ x in (0 : ℝ)..s, Q x) ∧
      (∫ x in (0 : ℝ)..1, Q x) = 0 := by
  have hp : IntervalIntegrable P volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hP
  have hq : IntervalIntegrable Q volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hQ
  obtain ⟨c, hc⟩ := M08.eNe (by norm_num : (0 : ℝ) < 1) P Q hp hq
    (by
      intro phi jw hcompact _
      have hg := alh phi jw hcompact
      simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        smul_eq_mul] at hg ⊢
      linarith)
  let H := fun s : ℝ => c + ∫ x in (0 : ℝ)..s, Q x
  have hI := hq.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hconst : Qv (fun _ : ℝ => c) 0 1 :=
    (contDiff_const : Qj ℝ 1 (fun _ : ℝ => c)).contDiffOn.absolutelyContinuousOnInterval
  have hH : Qv H 0 1 := hconst.add hI
  have fq (phi : ℝ → ℝ) (jw : Qj ℝ ∞ phi) (hcompact : HasCompactSupport phi) :
      H 1 * phi 1 - H 0 * phi 0 = 0 := by
    have ut1 : Qv phi 0 1 :=
      (jw.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn.absolutelyContinuousOnInterval
    have hi := hH.integral_mul_deriv_eq_deriv_mul ut1
    have hd : (∫ s in (0 : ℝ)..1, deriv H s * phi s) =
        ∫ s in (0 : ℝ)..1, Q s * phi s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hq.ae_hasDerivAt_integral] with s hs hmem
      exact congrArg (fun z => z * phi s)
        (((hs (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).const_add c).deriv)
    rw [hd] at hi
    simp only [intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at hi
    have hleft : (∫ s in Icc (0 : ℝ) 1, H s * deriv phi s) =
        ∫ s in Icc (0 : ℝ) 1, deriv phi s * P s := by
      apply integral_congr_ae
      filter_upwards [hc] with s hs
      rw [hs]
      exact mul_comm _ _
    rw [hleft] at hi
    have hright : (∫ s in Icc (0 : ℝ) 1, Q s * phi s) =
        ∫ s in Icc (0 : ℝ) 1, phi s * Q s := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => mul_comm _ _
    rw [hright] at hi
    linarith [alh phi jw hcompact]
  let bump : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  have hb0 : bump 0 = 1 := bump.one_of_mem_closedBall (by
    change dist (0 : ℝ) 0 ≤ 2
    norm_num)
  have hb1 : bump 1 = 1 := bump.one_of_mem_closedBall (by
    change dist (1 : ℝ) 0 ≤ 2
    norm_num [Real.dist_eq])
  have hz := fq (fun s => bump s * (1 - s))
    (bump.contDiff.mul (contDiff_const.sub contDiff_id)) bump.hasCompactSupport.mul_right
  have h1 := fq (fun s => bump s * s)
    (bump.contDiff.mul contDiff_id) bump.hasCompactSupport.mul_right
  simp only [hb0, hb1, sub_self, mul_zero, sub_zero, mul_one, zero_sub] at hz h1
  have hc0 : c = 0 := by
    simpa only [H, intervalIntegral.integral_same, add_zero] using neg_eq_zero.mp hz
  refine ⟨?_, ?_, ?_⟩
  · simpa only [uIcc_of_le zero_le_one] using hI.continuousOn
  · simpa only [hc0, zero_add] using hc
  · simpa only [H, hc0, zero_add] using h1
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT.M64
variable {n m : ℕ} {M : Type*} [Qb M] [CompactSpace M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem up2
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    {e : Q.charts.Point → E}
    (he : Qr (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e)
    (hei : IsClosedEmbedding e) (yA : q6.aKE (n := (n + 1) + 1) e)
    {R : E →L[ℝ] aW} (hR : ∀ q, R (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {D : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) D)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point)
    (B : Q.charts.Point → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qq B)
    (hpos : ∀ q v, 0 ≤ B q v v) {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : Q.charts.Point) (v : E),
      v ∈ range (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q) → ‖v‖ ^ 2 ≤ C * B q v v)
    {modulus : ℝ} (aYI : 0 < modulus)
    (ai4 : ∀ W : ah9 (n := (n + 1) + 1)
        e R c0 c1 H0 H1 (c9 / circumference) D,
      A.annulus.anI B modulus ≤ W.annulus.anI B modulus)
    (a : aW) (ha : a ∈ S) :
    ∃ rho : ℝ, 0 < rho ∧ closedBall a (2 * rho) ⊆ S ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∃ beta : ℝ, 0 < beta ∧
        ∀ b ∈ closedBall a rho, ∀ r ∈ Ioc (0 : ℝ) rho, ∀ i : Fin 2,
          (∫ p in ball b r, ‖A.annulus.column i p‖ ^ 2) ≤ K * r ^ beta := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  obtain ⟨C0, hC0, hcomp⟩ := ovB
    P Q he hei yA hR A g B hB hpos aYI ai4
  have hbounded : Bornology.IsBounded (range B) := (isCompact_range hB).isBounded
  obtain ⟨bound, hbound⟩ := hbounded.exists_norm_le
  have hb (q : Q.charts.Point) : ‖B q‖ ≤ bound := hbound _ (mem_range_self q)
  let L := C0 * (4 * C)
  have hL : 0 ≤ L := mul_nonneg hC0.le (mul_nonneg (by norm_num) hC)
  have hL2 : 0 < L + 2 := by linarith
  let q := (L + 1) / (L + 2)
  have hq : 0 < q := div_pos (by linarith) hL2
  have hq1 : q < 1 := (div_lt_one hL2).mpr (by linarith)
  have hstep (b : aW) (rho : ℝ) (jD : 0 < rho) (hKS : closedBall b rho ⊆ S) :
      A.annulus.b5w B b (rho * Real.exp (-1)) ≤ q * A.annulus.b5w B b rho := by
    let Y := A.annulus.b5w B b (rho * Real.exp (-1))
    let X := A.annulus.b5w B b rho
    have hball : ball b rho ⊆ S := ball_subset_closedBall.trans hKS
    have hYX : Y ≤ X := A.annulus.h6W B hB hei.isEmbedding hb hpos b
      (mul_le_of_le_one_right jD.le (Real.exp_le_one_iff.mpr (by norm_num))) hball
    have kU7 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
        Y ≤ C0 * A.annulus.czT b rho s := by
      filter_upwards [hcomp b rho jD hKS, ae_restrict_mem measurableSet_Icc] with s hs hsI
      have cQ : rho * Real.exp (-1) ≤ rho * Real.exp (-s) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hsI.2])) jD.le
      have abo : rho * Real.exp (-s) ≤ rho :=
        mul_le_of_le_one_right jD.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hsI.1))
      exact (A.annulus.h6W B hB hei.isEmbedding hb hpos b cQ
        ((ball_subset_ball abo).trans hball)).trans hs
    have fem : Y ≤ C0 * ∫ s in Icc (0 : ℝ) 1, A.annulus.czT b rho s := by
      have hi := integral_mono_ae (integrable_const Y)
        ((A.annulus.ou8 b jD hKS).const_mul C0) kU7
      rw [integral_const_mul] at hi
      simpa using hi
    have aTm := A.annulus.ou9
      B hB hei.isEmbedding hb hpos hC atg b jD hKS
    have hY : Y ≤ L * (X - Y) := fem.trans
      ((mul_le_mul_of_nonneg_left aTm hC0.le).trans_eq (by dsimp [L, X, Y]; ring))
    change Y ≤ (L + 1) / (L + 2) * X
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hL2).mpr
    nlinarith
  obtain ⟨delta, hdelta, hball⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  let rho := delta / 4
  have jD : 0 < rho := div_pos hdelta (by norm_num)
  have abo : closedBall a (2 * rho) ⊆ S :=
    (closedBall_subset_ball (show 2 * rho < delta by dsimp [rho]; linarith)).trans hball
  obtain ⟨beta, aam, K, hK, aoK⟩ :=
    oyl jD hq hq1 (A.annulus.energy_nonneg B hpos)
  refine ⟨rho, jD, abo, 2 * C * K, by positivity, beta, aam, ?_⟩
  intro b hbmem r hr i
  have hba : closedBall b rho ⊆ S :=
    (closedBall_subset_closedBall' (show rho + dist b a ≤ 2 * rho from by
      linarith [mem_closedBall.mp hbmem])).trans abo
  have hball (s : ℝ) (hs : s ≤ rho) : ball b s ⊆ S :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall hs).trans hba)
  have hmono : MonotoneOn (A.annulus.b5w B b) (Ioc (0 : ℝ) rho) := by
    intro s hs t ht hst
    exact A.annulus.h6W B hB hei.isEmbedding hb hpos b hst (hball t ht.2)
  have hbase := A.annulus.oxW B hB hei.isEmbedding hb hpos b rho
    (hball rho le_rfl)
  have cQ := aoK (A.annulus.b5w B b) hmono hbase
    (fun s hs => hstep b s hs.1 ((closedBall_subset_closedBall hs.2).trans hba)) r hr
  calc
    _ ≤ 2 * C * A.annulus.b5w B b r :=
      A.annulus.uno B hB hei.isEmbedding hb hpos hC atg b r
        (hball r hr.2) i
    _ ≤ 2 * C * (K * r ^ beta) := mul_le_mul_of_nonneg_left cQ (by positivity)
    _ = _ := by ring
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT.M64
open Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => interior pJ
local notation "E" => EuclideanSpace ℝ (Fin ((n + 1) + 1))
set_option maxHeartbeats 1600000 in
theorem oy7
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → EuclideanSpace ℝ (Fin m))
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e) (hei : IsEmbedding e)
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
    {modulus : ℝ} (aYI : 0 < modulus)
    (ai4 : ∀ C : ah9 (n := (n + 1) + 1)
        e axK c0 c1 H0 H1 (c9 / circumference) degree,
      A.annulus.anI B modulus ≤ C.annulus.anI B modulus)
    (q : Q.charts.Point) {u : aW → E} {W : Fin 2 → aW → E}
    {p0 : aW} {R : ℝ} (hR : 0 < R) (hRS : closedBall p0 R ⊆ S)
    (hu : Continuous u)
    (huT : MapsTo u (closedBall p0 R) (extChartAt (𝓡 ((n + 1) + 1)) q).target)
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (ball p0 R)))
    (hw : ∀ i j, aaK i (fun p => W i p j) (fun p => u p j) (ball p0 R))
    (hmap : EqOn ((extChartAt (𝓡 ((n + 1) + 1)) q).symm ∘ u)
      A.annulus.map (closedBall p0 R)) :
    let s := Real.sqrt modulus
    let D := aIg s (Real.sqrt_pos.mpr aYI).ne'
    ∃ radius : ℝ, q6.aRJ g q 1 (u ∘ D)
      (fun i p => aWo s i • W i (D p)) (D.symm p0) radius := by
  obtain ⟨rho, jD, atx, be4⟩ := upP
    P Q e he hei axK bb9 A g B hB hb hdiag modulus ai4
      q hR hRS hu huT hW hw hmap
  let s := Real.sqrt modulus
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr aYI).ne'
  have hs2 : s ^ 2 = modulus := Real.sq_sqrt aYI.le
  let D := aIg s hs
  let a' := D.symm p0
  let small := (rho / 4) * Real.exp (-1)
  have cQ : 0 < small := mul_pos (div_pos jD (by norm_num)) (Real.exp_pos _)
  have k2c : small < rho / 2 := by
    have hh := mul_lt_of_lt_one_right (div_pos jD (by norm_num : (0 : ℝ) < 4))
      (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))
    dsimp only [small]
    linarith
  have hopen : IsOpen (D ⁻¹' ball p0 small) := isOpen_ball.preimage D.continuous
  have ha' : a' ∈ D ⁻¹' ball p0 small := by
    change D (D.symm p0) ∈ ball p0 small
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      (mem_ball_self cQ : p0 ∈ ball p0 small)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen a' ha'
  let radius := r / 2
  have aao : 0 < radius := half_pos hr
  have hclosed : closedBall a' radius ⊆ D ⁻¹' ball p0 small :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hsource : closedBall a' radius ⊆ D ⁻¹' ball p0 R := by
    intro p hp
    exact (ball_subset_ball (show small ≤ R by linarith) :
      ball p0 small ⊆ ball p0 R) (hclosed hp)
  have oy8 : ball a' radius ⊆ D ⁻¹' ball p0 (rho / 2) := by
    intro p hp
    exact (ball_subset_ball k2c.le : ball p0 small ⊆ ball p0 (rho / 2))
      (hclosed (ball_subset_closedBall hp))
  let v := u ∘ D
  let V := fun i p => aWo s i • W i (D p)
  have hv : Continuous v := hu.comp D.continuous
  have hV (i : Fin 2) : MemLp (V i) 2 (volume.restrict (ball a' radius)) :=
    (((hW i).comp_measurePreserving (k9f s hs
      (ball p0 R))).const_smul (aWo s i)).mono_measure
        (Measure.restrict_mono (ball_subset_closedBall.trans hsource) le_rfl)
  have aaj (i : Fin 2) (j : Fin ((n + 1) + 1)) :
      aaK i (fun p => V i p j) (fun p => v p j) (ball a' radius) :=
    (oyf (hw i j) s hs).restrict isOpen_ball
      (ball_subset_closedBall.trans hsource)
  have af3 (phi : aW → E) (hp : ContDiff ℝ ∞ phi)
      (hps : tsupport phi ⊆ ball a' radius) :
      IntegrableOn (q6.a6l g q 1 v V phi) (ball a' radius) ∧
        (∫ p in ball a' radius, q6.a6l g q 1 v V phi p) = 0 := by
    let psi := phi ∘ D.symm
    have aad : ContDiff ℝ ∞ psi := hp.comp D.symm.contDiff
    have fEK : tsupport psi ⊆ ball p0 small := by
      change tsupport (phi ∘ D.toHomeomorph.symm) ⊆ ball p0 small
      rw [tsupport_comp_eq_preimage]
      intro p hp'
      have hm := hclosed (ball_subset_closedBall (hps hp'))
      change D (D.symm p) ∈ ball p0 small at hm
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hm
    let G := g.c7 (extChartAt (𝓡 ((n + 1) + 1)) q).symm
    let rate := fun p =>
      (modulus * (fderiv ℝ G (u p) (psi p) (W 0 p) (W 0 p) +
          2 * G (u p) (W 0 p) (fderiv ℝ psi p (EuclideanSpace.single 0 1))) +
        modulus⁻¹ * (fderiv ℝ G (u p) (psi p) (W 1 p) (W 1 p) +
          2 * G (u p) (W 1 p) (fderiv ℝ psi p (EuclideanSpace.single 1 1)))) / 2
    obtain ⟨hint, hzero⟩ := be4 psi aad fEK
    change IntegrableOn rate (ball p0 (rho / 2)) at hint
    change (∫ p in ball p0 (rho / 2), rate p) = 0 at hzero
    have heq (p : aW) : q6.a6l g q 1 v V phi p =
        2 * rate (D p) := by
      have h := upY g q s hs u W phi hp p
      dsimp only at h
      rw [hs2] at h
      rw [h]
      dsimp only [rate, G, psi, D]
      ring
    have hint' : IntegrableOn (q6.a6l g q 1 v V phi)
        (D ⁻¹' ball p0 (rho / 2)) := by
      have hmp := k9f s hs (ball p0 (rho / 2))
      apply (hmp.integrable_comp_of_integrable (hint.const_mul 2)).congr
      exact Eventually.of_forall fun p => (heq p).symm
    have hzero' : (∫ p in D ⁻¹' ball p0 (rho / 2),
        q6.a6l g q 1 v V phi p) = 0 := by
      simp_rw [heq]
      rw [k9g s hs (ball p0 (rho / 2)) (fun p => 2 * rate p),
        integral_const_mul, hzero, mul_zero]
    refine ⟨hint'.mono_set oy8, ?_⟩
    rw [← hzero']
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_ball.preimage D.continuous).measurableSet oy8
    intro p hp'
    have hnot : p ∉ tsupport phi := fun ht => hp'.2 (hps ht)
    simp only [q6.a6l, image_eq_zero_of_notMem_tsupport hnot,
      fderiv_of_notMem_tsupport ℝ hnot, map_zero, zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
  refine ⟨radius, aao, ?_, hv.continuousOn, ?_, ?_, aaj, ?_, ?_⟩
  · intro p hp
    exact huT (ball_subset_closedBall (hsource hp))
  · simpa using eM6 hv.continuousOn 2
      (a := a') (R := radius)
  · intro i; simpa using hV i
  · intro phi hp _ hps; exact (af3 phi hp hps).1
  · intro phi hp _ hps; exact (af3 phi hp hps).2
end PoincareMT.M64
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
theorem juV : SurjOn afM ajY aaP := by
  intro p hp
  have hp0 : 0 < ‖p‖ := zero_lt_one.trans hp.1
  have hunit : ‖‖p‖⁻¹ • p‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp0.le), inv_mul_cancel₀ hp0.ne']
  obtain ⟨t, -, ht⟩ := Proofs.lT.cOw ⟨‖p‖⁻¹ • p, hunit⟩
  refine ⟨(‖p‖, t / (2 * Real.pi)), hp, ?_⟩
  rw [k8f, ht, smul_inv_smul₀ hp0.ne']
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ukV (w : aeI D aaP)
    {H : Plane → ℝ} {V : Cover → ℝ} (hHc : Qq H)
    (hHs : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 w : Plane → ℝ))
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, Qx V (aVH D H z) z)
    (av3 : ∀ z ∈ ajY,
      V (z + (0, 1)) = V z + bmD D H (3 / 2))
    (hrange : ∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1)
    {z : Cover} (hz : z ∈ ajY) : D.gradient H (afM z) ≠ 0 := by
  have hP := guo D w hHc hHs aXS ab7 hinner o9
    (by norm_num : (3 / 2 : ℝ) ∈ Ioo 1 2)
  have hinj := owG D w hHc hHs aXS ab7 hinner o9
    hdV av3 hrange
  obtain ⟨U, W, hUo, hp, hUA, hWs, zF, hpair⟩ :=
    ukW D hHs ab7 hdV hP.ne' hinj hz
  exact ukX D hHc hHs ab7
    hinner o9 hWs hUo hUA zF hpair hp
theorem ukY (w : aeI D aaP)
    {H : Plane → ℝ} {V : Cover → ℝ} (hHc : Qq H)
    (hHs : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 w : Plane → ℝ))
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, Qx V (aVH D H z) z)
    (av3 : ∀ z ∈ ajY,
      V (z + (0, 1)) = V z + bmD D H (3 / 2))
    (hrange : ∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1)
    {p : Plane} (hp : p ∈ aaP) : D.gradient H p ≠ 0 := by
  obtain ⟨z, hz, rfl⟩ := juV hp
  exact ukV D w hHc hHs aXS ab7 hinner o9
    hdV av3 hrange hz
theorem ujz :
    ∃ (H : Plane → ℝ) (V : Cover → ℝ) (P : ℝ),
      Qq H ∧ Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP ∧
      (∀ x ∈ aaP, D.laplacian H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 1 → H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 2 → H x = 1) ∧
      (∀ x ∈ aaP, D.gradient H x ≠ 0) ∧
      0 < P ∧ P = bmD D H (3 / 2) ∧
      ContDiffOn ℝ ∞ V ajY ∧
      (∀ z ∈ ajY, Qx V (aVH D H z) z) ∧
      (∀ z ∈ ajY, V (z + (0, 1)) = V z + P) ∧
      ∃ hrange : ∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1,
        IsHomeomorph (dmy H V P hrange) := by
  obtain ⟨H, w, V, hHc, hHs, aXS, ab7, hinner, o9, hrange, hP, hVs, hdV, av3⟩ :=
    uj6 D
  exact ⟨H, V, bmD D H (3 / 2), hHc, hHs, ab7, hinner, o9,
    fun x hx => ukY D w hHc hHs aXS ab7 hinner o9
      hdV av3 hrange hx,
    hP, rfl, hVs, hdV, av3, hrange,
    ujZ D w hHc hHs aXS ab7 hinner o9 hdV av3 hrange⟩
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Matrix ENNReal Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uFB
    (G : RiemannianMetric 2 d6)
    {base alpha beta : ℝ → d6}
    (hb : Qj ℝ ∞ base) (ha : Qj ℝ ∞ alpha) (hc : Qj ℝ ∞ beta)
    {D A B p₀ : ℝ} (hD : 0 < D) (hA : 0 < A) (hB : 0 < B) (hp₀ : p₀ ∈ Ioo 0 D)
    (hbi : InjOn base (Icc 0 D)) (hai : InjOn alpha (Icc 0 A))
    (hci : InjOn beta (Icc 0 B))
    (bqE : base 0 = alpha 0) (bqF : base D = beta 0)
    (nZ : alpha A = beta B)
    (aM6 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base s = alpha t → s = 0 ∧ t = 0)
    (aO8 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base s = beta t → s = D ∧ t = 0)
    (ao6 : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, alpha s = beta t → s = A ∧ t = B)
    (uFE : ∀ t ∈ Ioo 0 D, deriv base t ≠ 0)
    (dAI : ∀ t ∈ Ioo 0 A, deriv alpha t ≠ 0)
    (bVF : ∀ t ∈ Ioo 0 B, deriv beta t ≠ 0)
    (aVI : G.og alpha (Ioo 0 A)) (aVJ : G.og beta (Ioo 0 B))
    (daq : LinearIndependent ℝ (![deriv base 0, deriv alpha 0] : Fin 2 → d6))
    (dar : LinearIndependent ℝ (![-deriv base D, deriv beta 0] : Fin 2 → d6))
    (ldm : ‖base 0‖ = 1) (ceo : ‖base D‖ = 1)
    (bvC : 0 < inner ℝ (base 0) (deriv alpha 0))
    (bAj : 0 < inner ℝ (base D) (deriv beta 0))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V)
    (hfU : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hfV : frontier V = frontier U) (hK : Qi (closure U))
    (hsub : closure U ⊆ ap4)
    {gamma : ℝ → d6} {L : ℝ}
    (kN : Qm gamma (Icc 0 L)) (hginj : InjOn gamma (Icc 0 L))
    (hg0 : gamma 0 = base p₀) (hgL : gamma L = alpha A)
    (abP : MapsTo gamma (Icc 0 L) (closure U))
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t →
      ∀ tau : ℝ → d6, Qm tau (Icc 0 1) →
        tau 0 = gamma s → tau 1 = gamma t → MapsTo tau (Icc 0 1) (closure U) →
          ENNReal.ofReal (t - s) ≤ a7Q G tau 0 1)
    (kS : ∃ t ∈ Ioo 0 L, gamma t ∈ base '' Icc 0 D) :
    ∃ u p c : ℝ, ∃ eta : ℝ → d6,
      u ∈ Ioo 0 L ∧ p ∈ Ioo 0 D ∧ c ≠ 0 ∧
      Qj ℝ ∞ eta ∧ EqOn eta gamma (Icc u L) ∧ InjOn eta (Icc u L) ∧
      eta u = base p ∧ eta L = alpha A ∧ MapsTo eta (Ioo u L) U ∧
      G.og eta (Icc u L) ∧ deriv eta u = c • deriv base p ∧
      (∀ t ∈ Icc u L, G.cV (eta t) (deriv eta t) = 1) ∧
      (∀ t ∈ Icc u L, deriv eta t ≠ 0) := by
  have kH := oEI G hb ha hc
    hD hA hB hp₀ hbi hai hci bqE bqF nZ aM6 aO8 ao6
    dAI bVF aVI aVJ daq dar ldm ceo bvC bAj
    hU hV hdisj hfU hfV hK hsub kN hginj hg0 hgL abP hlip hmin
  have aCa (t : ℝ) (ht : t ∈ Ioo 0 L) : gamma t ≠ base 0 ∧ gamma t ≠ base D := by
    constructor
    · intro heq
      exact kH t ht (Or.inl ⟨0, ⟨le_rfl, hA.le⟩, bqE.symm.trans heq.symm⟩)
    · intro heq
      exact kH t ht (Or.inr ⟨0, ⟨le_rfl, hB.le⟩, bqF.symm.trans heq.symm⟩)
  have aDB (p : ℝ) (hp : p ∈ Ioo 0 D) :
      base p ∉ alpha '' Icc 0 A ∪ beta '' Icc 0 B := by
    rintro (⟨t, ht, heq⟩ | ⟨t, ht, heq⟩)
    · exact hp.1.ne' (aM6 p (Ioo_subset_Icc_self hp) t ht heq.symm).1
    · exact hp.2.ne (aO8 p (Ioo_subset_Icc_self hp) t ht heq.symm).1
  have j6 : gamma L ∉ base '' Icc 0 D := by
    rintro ⟨p, hp, heq⟩
    exact hA.ne' (aM6 p hp A ⟨hA.le, le_rfl⟩ (heq.trans hgL)).2
  obtain ⟨u, p, c, eta, hu, hp, hup, hcne, jh, heq, hei, jxh, bPc,
      cyD, dAK, gvx⟩ :=
    uFd G hb hbi uFE
      ((isCompact_Icc.image ha.continuous).union (isCompact_Icc.image hc.continuous))
      aDB hU hV hdisj hfU hfV hK kN hginj abP hlip hmin kH aCa j6 kS
  exact ⟨u, p, c, eta, hu, hp, hcne, jh, heq, hei,
    (heq (left_mem_Icc.mpr hu.2.le)).trans hup,
    (heq (right_mem_Icc.mpr hu.2.le)).trans hgL, jxh, bPc, cyD, dAK, gvx⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
private theorem oDL
    (F : Qn (ℝ × ℝ) d6) {s : ℝ}
    (hs : (s, (0 : ℝ)) ∈ F.source) {C : Set d6} (hC : IsClosed C)
    (kO : F (s, 0) ∉ C) :
    ∃ delta > 0, ∀ z : ℝ, |z| < delta → F (s, z) ∉ C := by
  have hc : ContinuousAt (fun z : ℝ => F (s, z)) 0 :=
    (F.continuousAt hs).comp ((continuous_const.prodMk continuous_id).continuousAt)
  have iJ := hc.preimage_mem_nhds (hC.isOpen_compl.mem_nhds kO)
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp iJ
  refine ⟨delta, hdelta, fun z hz => hball ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hz
theorem lcq
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma)
    {a b : ℝ} (hab : a < b) (hinj : InjOn gamma (Icc a b))
    (l7 : ∀ t ∈ Icc a b, deriv gamma t ≠ 0)
    (d : ℝ → d6)
    (hd : ∀ t ∈ Icc a b, 0 < inner ℝ (ajJ (deriv gamma t)) (d t))
    {C : Set d6} (hC : IsClosed C)
    (kO : ∀ t ∈ Ioo a b, gamma t ∉ C)
    (cs5 cs6 : d6 →L[ℝ] ℝ)
    (dAD : cs5 (d a) = 0) (bkA : cs6 (d b) = 0)
    (d6T : 0 < cs5 (deriv gamma a)) (d6U : cs6 (deriv gamma b) < 0)
    {WA WB : Set d6} (hWA : IsOpen WA) (hWB : IsOpen WB)
    (haW : gamma a ∈ WA) (hbW : gamma b ∈ WB)
    (eNx : ∀ z ∈ C ∩ WA, cs5 (z - gamma a) ≤ 0)
    (cQJ : ∀ z ∈ C ∩ WB, cs6 (z - gamma b) ≤ 0) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ)
      (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
      (G : Fin n → OpenPartialHomeomorph ℝ ℝ) (f : Fin n → ℝ → ℝ)
      (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (G i).target)
      (P : ∀ i, aF9 (f i) (G i (c i.castSucc)) (G i (c i.succ))
        (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
        (L i (d (c i.succ))).1 (L i (d (c i.succ))).2),
      let F (i : Fin n) := (P i).aIh (L i).symm (G i).open_target (hf i)
      ∃ delta > 0, 0 < n ∧ StrictMono c ∧ c 0 = a ∧ c (Fin.last n) = b ∧
        (∀ i, Icc (c i.castSucc) (c i.succ) ⊆ (G i).source ∧
          StrictMonoOn (G i) (G i).source ∧ ContDiffOn ℝ ∞ (G i) (G i).source ∧
          (∀ t ∈ (G i).source, L i (gamma t) = (G i t, f i (G i t))) ∧
          G i '' Icc (c i.castSucc) (c i.succ) =
            Icc (G i (c i.castSucc)) (G i (c i.succ)) ∧
          Icc (G i (c i.castSucc)) (G i (c i.succ)) ⊆ (G i).target) ∧
        (∀ i, delta ≤ (P i).radius ∧
          Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta ⊆ (F i).source ∧
          (fun t => F i (t, 0)) '' Icc (0 : ℝ) 1 =
            gamma '' Icc (c i.castSucc) (c i.succ)) ∧
        (∀ i j : Fin n, i.succ < j.castSucc →
          Disjoint (F i '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta))
            (F j '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta))) ∧
        (∀ i j : Fin n, i.succ = j.castSucc →
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
          ∀ z w : ℝ, |z| < delta → |w| < delta →
            F i (t, z) = F j (s, w) → t = 1 ∧ s = 0) ∧
        ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < delta → F i (t, z) ∈ C →
          (c i.castSucc = a ∧ t = 0) ∨ (c i.succ = b ∧ t = 1) := by
  classical
  obtain ⟨n, c, L, G, f, hf, P, rho, jD, hn, hc, fO, hlast,
    r7, aa9, hdisjoint, hadj⟩ :=
    uCG hg hab hinj l7 d hd
  let F (i : Fin n) := (P i).aIh (L i).symm (G i).open_target (hf i)
  have hstep (i : Fin n) := hc (Fin.castSucc_lt_succ (i := i))
  have j8 (k : Fin (n + 1)) : c k ∈ Icc a b := by
    constructor
    · simpa only [fO] using hc.monotone (Fin.zero_le k)
    · simpa only [hlast] using hc.monotone (Fin.le_last k)
  have hleft (i : Fin n) : ∃ (ell : d6 →L[ℝ] ℝ) (W : Set d6),
      IsOpen W ∧ gamma (c i.castSucc) ∈ W ∧ ell (d (c i.castSucc)) = 0 ∧
      0 < ell (deriv gamma (c i.castSucc)) ∧
      ∀ z ∈ C ∩ W, ell (z - gamma (c i.castSucc)) ≤ 0 := by
    by_cases heq : c i.castSucc = a
    · exact ⟨cs5, WA, hWA, heq ▸ haW, by simpa only [heq] using dAD,
        by simpa only [heq] using d6T, by simpa only [heq] using eNx⟩
    · have ht : c i.castSucc ∈ Ioo a b :=
        ⟨lt_of_le_of_ne (j8 i.castSucc).1 (Ne.symm heq),
          (hstep i).trans_le (j8 i.succ).2⟩
      exact oDK hC (kO _ ht)
        (hd _ (j8 i.castSucc)) false
  have hright (i : Fin n) : ∃ (ell : d6 →L[ℝ] ℝ) (W : Set d6),
      IsOpen W ∧ gamma (c i.succ) ∈ W ∧ ell (d (c i.succ)) = 0 ∧
      ell (deriv gamma (c i.succ)) < 0 ∧
      ∀ z ∈ C ∩ W, ell (z - gamma (c i.succ)) ≤ 0 := by
    by_cases heq : c i.succ = b
    · exact ⟨cs6, WB, hWB, heq ▸ hbW, by simpa only [heq] using bkA,
        by simpa only [heq] using d6U, by simpa only [heq] using cQJ⟩
    · have ht : c i.succ ∈ Ioo a b :=
        ⟨(j8 i.castSucc).1.trans_lt (hstep i), lt_of_le_of_ne (j8 i.succ).2 heq⟩
      exact oDK hC (kO _ ht)
        (hd _ (j8 i.succ)) true
  choose uDp WL hWL hpL hkL htL hsL using hleft
  choose c0b WR hWR hpR hkR htR hsR using hright
  have oT (i : Fin n) := uDq hg
    (hstep i) (fun t ht => l7 t ⟨(j8 i.castSucc).1.trans ht.1,
      ht.2.trans (j8 i.succ).2⟩) (L i) (G i) (r7 i).2.2.1 (hf i)
    (r7 i).2.1 (r7 i).1 (r7 i).2.2.2.1 (r7 i).2.2.2.2.1 hC
    (fun t ht => kO t ⟨(j8 i.castSucc).1.trans_lt ht.1,
      ht.2.trans_le (j8 i.succ).2⟩) (d (c i.castSucc)) (d (c i.succ)) (P i)
    (uDp i) (c0b i) (hkL i) (hkR i) (htL i) (htR i)
    (hWL i) (hWR i) (hpL i) (hpR i) (hsL i) (hsR i)
  choose width oT hwP c0c lcr using oT
  have jwV (i : Fin n) : F i (0, 0) = gamma (c i.castSucc) := by
    rw [(P i).dAE]
    simp only [zero_mul, add_zero]
    rw [← (r7 i).2.2.2.1 _ ((r7 i).1 (left_mem_Icc.mpr (hstep i).le)),
      (L i).symm_apply_apply]
  have jwW (i : Fin n) : F i (1, 0) = gamma (c i.succ) := by
    rw [(P i).dAE]
    simp only [one_mul, add_sub_cancel]
    rw [← (r7 i).2.2.2.1 _ ((r7 i).1 (right_mem_Icc.mpr (hstep i).le)),
      (L i).symm_apply_apply]
  have uDr (i : Fin n) : ∃ epsilon > 0,
      c i.castSucc ≠ a → ∀ z : ℝ, |z| < epsilon → F i (0, z) ∉ C := by
    by_cases heq : c i.castSucc = a
    · exact ⟨1, zero_lt_one, fun hne => (hne heq).elim⟩
    · have ht : c i.castSucc ∈ Ioo a b :=
        ⟨lt_of_le_of_ne (j8 i.castSucc).1 (Ne.symm heq),
          (hstep i).trans_le (j8 i.succ).2⟩
      obtain ⟨epsilon, hepsilon, bqC⟩ := oDL (F i)
        (c0c i 0 (by simp) 0 (by simpa only [abs_zero] using oT i)) hC
        (jwV i ▸ kO _ ht)
      exact ⟨epsilon, hepsilon, fun _ => bqC⟩
  have uDs (i : Fin n) : ∃ epsilon > 0,
      c i.succ ≠ b → ∀ z : ℝ, |z| < epsilon → F i (1, z) ∉ C := by
    by_cases heq : c i.succ = b
    · exact ⟨1, zero_lt_one, fun hne => (hne heq).elim⟩
    · have ht : c i.succ ∈ Ioo a b :=
        ⟨(j8 i.castSucc).1.trans_lt (hstep i), lt_of_le_of_ne (j8 i.succ).2 heq⟩
      obtain ⟨epsilon, hepsilon, bqC⟩ := oDL (F i)
        (c0c i 1 (by simp) 0 (by simpa only [abs_zero] using oT i)) hC
        (jwW i ▸ kO _ ht)
      exact ⟨epsilon, hepsilon, fun _ => bqC⟩
  choose oDM uDt uDu using uDr
  choose oDN uDv uDw using uDs
  obtain ⟨eta, jh, hle⟩ := d6M
    (fun i => min (width i) (min (oDM i) (oDN i)))
    (fun i => lt_min (oT i) (lt_min (uDt i) (uDv i)))
  let delta := min rho eta
  have hdelta : 0 < delta := lt_min jD jh
  have hdR : delta ≤ rho := min_le_left _ _
  have hdw (i : Fin n) : delta ≤ width i :=
    (min_le_right _ _).trans ((hle i).trans (min_le_left _ _))
  have hdl (i : Fin n) : delta ≤ oDM i :=
    (min_le_right _ _).trans ((hle i).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdr (i : Fin n) : delta ≤ oDN i :=
    (min_le_right _ _).trans ((hle i).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsub : Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta ⊆ Icc (0 : ℝ) 1 ×ˢ Ioo (-rho) rho :=
    prod_mono Subset.rfl (Ioo_subset_Ioo (neg_le_neg hdR) hdR)
  refine ⟨n, c, L, G, f, hf, P, delta, hdelta, hn, hc, fO, hlast, r7,
    fun i => ⟨hdR.trans (aa9 i).1, hsub.trans (aa9 i).2.1, (aa9 i).2.2⟩,
    fun i j hij => (hdisjoint i j hij).mono (image_mono hsub) (image_mono hsub),
    fun i j hij t ht s hs z w hz hw => hadj i j hij t ht s hs z w
      (hz.trans_le hdR) (hw.trans_le hdR), ?_⟩
  intro i t ht z hz hmem
  by_cases ht0 : t = 0
  · subst t
    refine Or.inl ⟨?_, rfl⟩
    by_contra hne
    exact uDu i hne z (hz.trans_le (hdl i)) hmem
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have ht1 : t = 1 := by
      by_contra hne
      exact lcr i t ⟨htpos, lt_of_le_of_ne ht.2 hne⟩ z (hz.trans_le (hdw i)) hmem
    subst t
    refine Or.inr ⟨?_, rfl⟩
    by_contra hne
    exact uDw i hne z (hz.trans_le (hdr i)) hmem
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem uID
    (N : ajz)
    {e : d6 → d6}
    (F : Qn d6 d6)
    (hFe : EqOn F e F.source) (hFi : Qk (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {v theta : d6} {R s T : ℝ} (hs : 0 < s) (hT : 0 < T) (hR : ‖v‖ ≤ R)
    (ahG : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ F.source)
    (he0 : DifferentiableAt ℝ e 0) (hev : DifferentiableAt ℝ e v)
    {beta : ℝ → d6} (hb : Qj ℝ ∞ beta)
    (hi : InjOn beta (Icc 0 s)) (hbase : beta 0 = e 0) (j6 : beta s = e v)
    {U : Set d6}
    (cW : frontier U = (fun t : ℝ => e (t • v)) '' Icc 0 1 ∪ beta '' Icc 0 s)
    {aSF bLI : d6 → ℝ × ℝ}
    (L0 L1 : d6 ≃L[ℝ] (ℝ × ℝ))
    (aW0 : Qx aSF L0.toContinuousLinearMap (e 0)) (nUo : aSF (e 0) = 0)
    (h93 : ∀ᶠ z in 𝓝 (e 0), z ∈ closure U ↔ 0 ≤ (aSF z).1 ∧ 0 ≤ (aSF z).2)
    (leU : L0 (fderiv ℝ e 0 v) = (T, 0))
    (leV : L0 (fderiv ℝ e 0 theta) = (0, 1))
    (b9Y : Qx bLI L1.toContinuousLinearMap (e v)) (h94 : bLI (e v) = 0)
    (h95 : ∀ᶠ z in 𝓝 (e v), z ∈ closure U → 0 ≤ (bLI z).1)
    (yP : (L1 (fderiv ℝ e v v)).1 < 0)
    (afr : ∀ w : d6,
      N.metric.c7 e v v w = inner ℝ v w)
    (hangle : N.metric.agT (e v) (fderiv ℝ e v v) (deriv beta s) < Real.pi / 2) :
    ∃ b ∈ Ioo 0 s, ∃ z : d6,
      ‖z‖ ≤ R ∧ (∀ t ∈ Icc (0 : ℝ) 1, e (t • z) ∈ closure U) ∧
        e z = beta b ∧ z ≠ b • theta := by
  have h0F : (0 : d6) ∈ F.source := by
    simpa only [zero_smul] using ahG 0 ⟨le_rfl, zero_le_one⟩
  have hvF : v ∈ F.source := by
    simpa only [one_smul] using ahG 1 ⟨zero_le_one, le_rfl⟩
  let phi := aSF ∘ e
  let J := L0.toContinuousLinearMap.comp (fderiv ℝ e 0)
  have hd : Qx phi J 0 := aW0.comp 0 he0.hasFDerivAt
  have hzero : phi 0 = 0 := nUo
  have aij : ∀ᶠ z in 𝓝 (0 : d6),
      0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2 → F z ∈ closure U := by
    filter_upwards [he0.continuousAt.eventually h93,
      F.open_source.mem_nhds h0F] with z hz hzs
    intro hpos
    rw [hFe hzs]
    exact hz.mpr hpos
  let f : d6 → ℝ := fun z => (bLI (e z)).1
  let D := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (L1.toContinuousLinearMap.comp (fderiv ℝ e v))
  have hdf : Qx f D v :=
    hasFDerivAt_fst.comp v (b9Y.comp v hev.hasFDerivAt)
  have hfzero : f v = 0 := by simp only [f, h94, Prod.fst_zero]
  have gvT : ∀ᶠ z in 𝓝 v, F z ∈ closure U → 0 ≤ f z := by
    filter_upwards [hev.continuousAt.eventually h95,
      F.open_source.mem_nhds hvF] with z hz hzs
    intro hmem
    exact hz (by simpa only [hFe hzs] using hmem)
  have alQ := uAr hdf hfzero yP gvT
  have tO := uIE N F hFe hFi
    hvF hev hb.contDiffAt j6 afr hangle
  have kH : (fun t : ℝ => F (t • v)) '' Icc 0 1 =
      (fun t : ℝ => e (t • v)) '' Icc 0 1 := by
    apply image_congr
    exact fun t ht => hFe (ahG t ht)
  have arA : frontier U = (fun t : ℝ => F (t • v)) '' Icc 0 1 ∪ beta '' Icc 0 s := by
    rw [kH]
    exact cW
  have hJv : J v = (T, 0) := leU
  have oFP : J theta = (0, 1) := leV
  obtain ⟨b, hbI, z, hzF, hzR, h96, h97, hzne⟩ :=
    uAk F (theta := theta) hs hR ahG
      hb.continuous.continuousOn hi
      (hbase.trans (hFe h0F).symm) (j6.trans (hFe hvF).symm) arA hd hzero aij
      (by simpa only [hJv] using hT) (by simp only [hJv])
      (by simp only [oFP]) (by simp only [oFP, zero_lt_one]) alQ tO
  refine ⟨b, hbI, z, hzR, ?_, (hFe hzF).symm.trans h97, hzne⟩
  intro t ht
  have h := h96 t ht
  simpa only [hFe h.1] using h.2
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT
private theorem oGt (p q : d6) :
    adz p q '' Icc (0 : ℝ) 1 = affineSegment ℝ p q := by
  unfold affineSegment
  congr 1
  funext t
  simp [adz, AffineMap.lineMap_apply, add_comm]
private theorem uKF (b : AffineBasis (Fin 3) ℝ d6) :
    range b ⊆ frontier (convexHull ℝ (range b)) := by
  rintro z ⟨i, rfl⟩
  rw [dyu]
  have u6 (k : Fin 3) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      adz (b (k.succAbove 0)) (b (k.succAbove 1)) t ∈
        ⋃ j : Fin 3, affineSegment ℝ (b (j.succAbove 0)) (b (j.succAbove 1)) := by
    apply mem_iUnion.mpr
    refine ⟨k, ?_⟩
    rw [← oGt]
    exact mem_image_of_mem _ ht
  fin_cases i
  · simpa [adz] using u6 1 0 (by simp)
  · simpa [adz] using u6 0 0 (by simp)
  · simpa [adz] using u6 0 1 (by simp)
private theorem uKG
    {F : Qn d6 d6}
    {b : AffineBasis (Fin 3) ℝ d6} {S : Finset d6}
    (R : dm0 F b S) (t u : R.mesh.Triangle) (htu : t ≠ u) :
    (∃ k l : Fin 3, (R.face t).carrier ∩ (R.face u).carrier =
        ((R.face t).boundary k).map '' Icc (0 : ℝ) 1 ∧
      ((R.face t).boundary k).map '' Icc (0 : ℝ) 1 =
        ((R.face u).boundary l).map '' Icc (0 : ℝ) 1) ∨
    ∃ v : Fin 3, (R.face t).carrier ∩ (R.face u).carrier ⊆
      {F (acE R.mesh t v)} := by
  have u6 (s : R.mesh.Triangle) (k : Fin 3) :
      ((R.face s).boundary k).map '' Icc (0 : ℝ) 1 =
        F '' affineSegment ℝ (acE R.mesh s (k.succAbove 0))
          (acE R.mesh s (k.succAbove 1)) := by
    rw [R.amf, image_comp, oGt]
  rw [R.aCZ, R.aCZ, ← F.injOn.image_inter (R.ayI t) (R.ayI u)]
  rcases fbG R.mesh t u htu with ⟨k, l, hk, hl⟩ | ⟨v, hvt, hv⟩
  · exact Or.inl ⟨k, l, by rw [hk, u6], by rw [u6, u6, hl]⟩
  · obtain ⟨j, hj⟩ : v ∈ range (R.mesh.akA t) := by
      rw [R.mesh.b0h]
      exact hvt
    refine Or.inr ⟨j, ?_⟩
    rintro q ⟨z, hz, rfl⟩
    rw [mem_singleton_iff.mp (hv hz), ← hj]
    exact mem_singleton _
theorem lfl
    {I : Type*} [Finite I]
    (F : I → Qn d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, Qk (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qk (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (aXV : ∀ i j, i ≠ j → aqX (F i) (F j) (b i) (b j)) :
    ∃ (S : I → Finset d6)
      (R : ∀ i, jxJ (F i) (b i) (S i)),
      (∀ (a d : (i : I) × (R i).mesh.Triangle), a ≠ d →
        (((∃ k l : Fin 3, ((R a.1).face a.2).carrier ∩ ((R d.1).face d.2).carrier =
              (((R a.1).face a.2).boundary k).map '' Icc (0 : ℝ) 1 ∧
            (((R a.1).face a.2).boundary k).map '' Icc (0 : ℝ) 1 =
              (((R d.1).face d.2).boundary l).map '' Icc (0 : ℝ) 1) ∨
          ∃ v : Fin 3, ((R a.1).face a.2).carrier ∩ ((R d.1).face d.2).carrier ⊆
            {F a.1 (acE (R a.1).mesh a.2 v)}) ∧
        ((R a.1).face a.2).carrier ∩ ((R d.1).face d.2).carrier ⊆
          frontier ((R a.1).face a.2).carrier)) ∧
      (⋃ a : (i : I) × (R i).mesh.Triangle, ((R a.1).face a.2).carrier) =
        ⋃ i, F i '' convexHull ℝ (range (b i)) := by
  classical
  let J := {ij : I × I // ij.1 ≠ ij.2}
  choose P hP using fun ij : J => (aXV ij.1.1 ij.1.2 ij.2).oGu
  let V : Set d6 :=
    (⋃ i, F i '' range (b i)) ∪ ⋃ ij : J, (P ij : Set d6)
  have hV : V.Finite :=
    (finite_iUnion (fun i => (finite_range (b i)).image (F i))).union
      (finite_iUnion (fun ij => (P ij).finite_toSet))
  let iaq := hV.toFinset
  let S (i : I) := iaq.filter
    (fun q => q ∈ F i '' frontier (convexHull ℝ (range (b i))))
  have hS (i : I) : (S i : Set d6) ⊆
      F i '' frontier (convexHull ℝ (range (b i))) :=
    fun _ hq => (Finset.mem_filter.mp hq).2
  have aeu (i : I) : F i '' range (b i) ⊆ (S i : Set d6) := by
    intro q hq
    refine Finset.mem_filter.mpr ⟨?_, image_mono (uKF (b i)) hq⟩
    exact (Set.Finite.mem_toFinset hV).mpr (Or.inl (mem_iUnion.mpr ⟨i, hq⟩))
  have iar (ij : J) : (P ij : Set d6) ⊆ S ij.1.1 ∧
      (P ij : Set d6) ⊆ S ij.1.2 := by
    have ahv {q : d6} (hq : q ∈ (P ij : Set d6)) :
        q ∈ iaq := (Set.Finite.mem_toFinset hV).mpr (Or.inr (mem_iUnion.mpr ⟨ij, hq⟩))
    exact ⟨fun _ hq => Finset.mem_filter.mpr ⟨ahv hq, ((hP ij).1 hq).1⟩,
      fun _ hq => Finset.mem_filter.mpr ⟨ahv hq, ((hP ij).1 hq).2⟩⟩
  have cQO (i : I) : F i '' frontier (convexHull ℝ (range (b i))) ⊆
      F i '' convexHull ℝ (range (b i)) :=
    image_mono ((finite_range (b i)).isCompact_convexHull ℝ).isClosed.frontier_subset
  have caH (i j : I) (hij : i ≠ j) :
      (S i : Set d6) ∩ (F j '' convexHull ℝ (range (b j))) =
        (S j : Set d6) ∩ (F i '' convexHull ℝ (range (b i))) := by
    ext q
    constructor
    · rintro ⟨hqi, hqj⟩
      have eN1 := cQO i (hS i hqi)
      exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqi).1,
        ((aXV i j hij).iat ⟨eN1, hqj⟩).2⟩, eN1⟩
    · rintro ⟨hqj, hqi⟩
      have fLK := cQO j (hS j hqj)
      exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqj).1,
        ((aXV i j hij).iat ⟨hqi, fLK⟩).1⟩, fLK⟩
  choose R _ using fun i => oGv
    (F i) (hF i) (hFi i) (b i) (hsource i) (S i) (hS i) (aeu i)
    (0 : d6) (by simp)
  refine ⟨S, R, ?_, ?_⟩
  · rintro ⟨i, t⟩ ⟨j, u⟩ had
    by_cases hij : i = j
    · subst j
      have htu : t ≠ u := fun h => had (h ▸ rfl)
      exact ⟨uKG (R i).todm0 t u htu,
        (R i).bmb t u htu⟩
    · let ij : J := ⟨(i, j), hij⟩
      have h := (hP ij).2 (S i) (S j) (iar ij).1 (iar ij).2
        (R i).todm0 (R j).todm0
        (caH i j hij) t u
      exact ⟨h.1, h.2.trans inter_subset_left⟩
  · ext q
    constructor
    · intro hq
      obtain ⟨a, ha⟩ := mem_iUnion.mp hq
      apply mem_iUnion.mpr
      refine ⟨a.1, ?_⟩
      rw [← (R a.1).cover]
      exact mem_iUnion.mpr ⟨a.2, ha⟩
    · intro hq
      obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      rw [← (R i).cover] at hi
      obtain ⟨t, ht⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i, t⟩, ht⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Matrix
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem uKV
    {alpha beta sigma : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta) (hs : ContDiff ℝ ∞ sigma)
    {A B T : ℝ} (hA : 0 < A) (hB : 0 < B) (hT : 0 < T)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hsi : InjOn sigma (Icc 0 T))
    (hstart : sigma 0 = alpha 0) (j6 : sigma T = beta B)
    (hab : ∀ x ∈ Icc 0 A, ∀ y ∈ Icc 0 B,
      alpha x = beta y → x = A ∧ y = 0)
    (bAl : LinearIndependent ℝ
      (![deriv alpha 0, deriv sigma 0] : Fin 2 → d6))
    (bAk : LinearIndependent ℝ
      (![-deriv beta B, -deriv sigma T] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V)
    (cW : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B ∪ sigma '' Icc 0 T)
    (hfV : frontier V = frontier U) :
    ∃ (H : Bool → OpenPartialHomeomorph (ℝ × ℝ) d6) (r : Bool → ℝ)
      (F : Bool → Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
      (W : Bool → Set d6) (positive : Bool → Bool),
      let C (e : Bool) (i : Bool × Bool) :=
        F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
      let D (e : Bool) := ⋃ i,
        ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)), C e i
      (∀ e : Bool,
        0 < r e ∧ r e ≤ min (if e then B else A) T / 3 ∧
        (0 : ℝ × ℝ) ∈ (H e).source ∧ H e 0 = (if e then beta B else alpha 0) ∧
        ContDiffOn ℝ ∞ (H e) (H e).source ∧ ContDiffOn ℝ ∞ (H e).symm (H e).target ∧
        (∀ s : ℝ, H e (s, 0) = if e then beta (B - s) else alpha s) ∧
        (∀ s : ℝ, H e (0, s) = sigma (if e then T - s else s)) ∧
        (∀ i : Bool × Bool, ∀ s ∈ Icc (0 : ℝ) (r e),
          aey 0 i (s, 0) ∈ (H e).source ∧
          aey 0 i (0, s) ∈ (H e).source) ∧
        (∀ q ∈ (H e).source, H e q ∈ frontier U ↔
          (q.1 = 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.2 = 0)) ∧
        (∀ q ∈ (H e).source, H e q ∈ closure U ↔
          if positive e then 0 ≤ q.1 ∧ 0 ≤ q.2 else q.1 ≤ 0 ∨ q.2 ≤ 0) ∧
        (∀ i,
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆ (F e i).source ∧
          (F e i).target ⊆ (H e).target ∧
          ContDiffOn ℝ ∞ (F e i) (F e i).source ∧
          ContDiffOn ℝ ∞ (F e i).symm (F e i).target ∧
          (∀ s ∈ Icc (0 : ℝ) (r e), F e i (s, 0) = H e (aey 0 i (s, 0))) ∧
          (∀ s ∈ Icc (0 : ℝ) (r e), F e i (0, s) = H e (aey 0 i (0, s))) ∧
          (∀ t : ℝ, F e i ((1 - t) * r e, t * r e) =
            (1 - t) • F e i (r e, 0) + t • F e i (0, r e)) ∧
          C e i ⊆ H e '' ((H e).source ∩ (aey 0 i) ''
            {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ∧
          C e i ∩ H e '' ((H e).source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
            H e '' ((aey 0 i) ''
              ((Icc (0 : ℝ) (r e) ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) (r e))))) ∧
        IsOpen (W e) ∧ (if e then beta B else alpha 0) ∈ W e ∧
        IsCompact (D e) ∧ D e ⊆ closure U ∧ W e ∩ closure U ⊆ D e ∧
        D e ∩ frontier U =
          (fun s => if e then beta (B - s) else alpha s) '' Icc 0 (r e) ∪
          (fun s => sigma (if e then T - s else s)) '' Icc 0 (r e)) ∧
      Disjoint (D false) (D true) := by
  classical
  let left : Bool → ℝ → d6 := fun e s =>
    if e then beta (B - s) else alpha s
  let right : Bool → ℝ → d6 := fun e s => sigma (if e then T - s else s)
  let len : Bool → ℝ := fun e => if e then B else A
  let K : Bool → Set d6 := fun e =>
    if e then alpha '' Icc 0 A else beta '' Icc 0 B
  have hleft (e : Bool) : ContDiff ℝ ∞ (left e) := by
    cases e
    · exact ha
    · exact hb.comp (contDiff_const.sub contDiff_id)
  have hright (e : Bool) : ContDiff ℝ ∞ (right e) := by
    cases e
    · exact hs
    · exact hs.comp (contDiff_const.sub contDiff_id)
  have hlen (e : Bool) : 0 < len e := by cases e <;> assumption
  have hli (e : Bool) : InjOn (left e) (Icc 0 (len e)) := by
    cases e
    · exact hai
    · intro s hs t ht heq
      change s ∈ Icc (0 : ℝ) B at hs
      change t ∈ Icc (0 : ℝ) B at ht
      change beta (B - s) = beta (B - t) at heq
      have he := hbi ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ heq
      linarith
  have hri (e : Bool) : InjOn (right e) (Icc 0 T) := by
    cases e
    · exact hsi
    · intro s hs t ht heq
      change sigma (T - s) = sigma (T - t) at heq
      have he := hsi ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ heq
      linarith
  have hbase (e : Bool) : right e 0 = left e 0 := by
    cases e
    · exact hstart
    · simpa only [left, right, if_true, sub_zero] using j6
  have hind (e : Bool) : LinearIndependent ℝ
      (![deriv (left e) 0, deriv (right e) 0] : Fin 2 → d6) := by
    cases e
    · exact bAl
    · simpa only [left, right, if_true, deriv_comp_const_sub, sub_zero] using bAk
  have hK (e : Bool) : IsCompact (K e) := by
    cases e
    · exact isCompact_Icc.image hb.continuous
    · exact isCompact_Icc.image ha.continuous
  have hpK (e : Bool) : left e 0 ∉ K e := by
    cases e
    · rintro ⟨t, ht, he⟩
      exact hA.ne' (hab 0 ⟨le_rfl, hA.le⟩ t ht he.symm).1.symm
    · rintro ⟨t, ht, he⟩
      have he' : alpha t = beta B := by simpa only [left, if_true, sub_zero] using he
      exact hB.ne' (hab t ht B ⟨hB.le, le_rfl⟩ he').2
  have hneq : alpha 0 ≠ beta B := by
    intro he
    exact hA.ne' (hab 0 ⟨le_rfl, hA.le⟩ B ⟨hB.le, le_rfl⟩ he).1.symm
  have aDj : Function.Injective (fun e => left e 0) := by
    intro e f he
    cases e <;> cases f
    · rfl
    · exact (hneq (by simpa only [left, Bool.false_eq_true, if_false, if_true, sub_zero]
        using he)).elim
    · exact (hneq (by simpa only [left, Bool.false_eq_true, if_false, if_true, sub_zero]
        using he.symm)).elim
    · rfl
  have uK3 (e : Bool) : left e '' Icc 0 (len e) =
      if e then beta '' Icc 0 B else alpha '' Icc 0 A := by
    cases e
    · rfl
    · change (beta ∘ fun s => B - s) '' Icc 0 B = _
      rw [image_comp, image_const_sub_Icc]
      simp only [sub_self, sub_zero, if_true]
  have uK4 (e : Bool) : right e '' Icc 0 T = sigma '' Icc 0 T := by
    cases e
    · rfl
    · change (sigma ∘ fun s => T - s) '' Icc 0 T = _
      rw [image_comp, image_const_sub_Icc]
      simp only [sub_self, sub_zero]
  have hf (e : Bool) : frontier U = left e '' Icc 0 (len e) ∪ right e '' Icc 0 T ∪ K e := by
    rw [uK3, uK4, cW]
    cases e <;> simp only [K, Bool.false_eq_true, if_false, if_true] <;> ac_rfl
  obtain ⟨H, r, F, W, positive, z4, hsep⟩ :=
    oGG left right len (fun _ => T) K
      hleft hright hlen (fun _ => hT) hli hri hbase hind hK hpK aDj hU hV hUV hf hfV
  refine ⟨H, r, F, W, positive, ?_, hsep Bool.false_ne_true⟩
  intro e
  simpa only [left, right, len, sub_zero] using z4 e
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
theorem uIk
    {gamma : ℝ → d6} {T r : ℝ} (hr : 0 < r) (hrT : r < T)
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (hsource : ∀ i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (F i).source)
    (hFi : ∀ i, ContDiffOn ℝ ∞ (F i).symm (F i).target)
    (fO : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (s, 0) = H (aey 0 i (s, 0)))
    (kJ : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (0, s) = H (aey 0 i (0, s)))
    (aus : ∀ i,
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
        H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (positive terminal vertical : Bool)
    (mJ : ∀ s : ℝ, H (if vertical then (0, s) else (s, 0)) =
      gamma (if terminal then T - s else s))
    (leQ : (if vertical then ((0 : ℝ), r) else (r, 0)) ∈ H.source) :
    let selected := if vertical then (positive, true) else (true, positive)
    let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
    let caps (i : Bool × Bool) :=
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
    let C := ⋃ i, ⋃ (_ : occupied i), caps i
    ∃ N : Set d6,
      IsOpen N ∧ gamma (if terminal then T - r else r) ∈ N ∧
      N ∩ C ⊆ caps selected ∧
      N ∩ frontier (caps selected) ⊆ gamma '' Icc 0 T ∪
        (fun t : ℝ => F selected ((1 - t) * r, t * r)) '' Icc (0 : ℝ) 1 ∧
      F selected (if vertical then (r, 0) else (0, r)) ∉ N := by
  classical
  dsimp only
  let selected := if vertical then (positive, true) else (true, positive)
  let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
  let caps (i : Bool × Bool) :=
    F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
  obtain ⟨face, hc, hz, ho, ht, _⟩ :=
    d61 (F selected) hr
      (hsource selected) (hF selected) (hFi selected)
  let other : Fin 3 := if vertical then 2 else 1
  let foreign := ⋃ i : Bool × Bool, ⋃ (_ : occupied i ∧ i ≠ selected), caps i
  let K := foreign ∪ (face.boundary other).map '' Icc (0 : ℝ) 1
  have lf7 : IsCompact foreign := isCompact_iUnion (fun i =>
    isCompact_iUnion (fun _ => d6Y (F i) (hsource i)))
  have hK : IsCompact K := lf7.union
    (isCompact_Icc.image_of_continuousOn (face.boundary other).smooth.continuousOn)
  have dQz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r) :
      F selected (if vertical then (0, s) else (s, 0)) =
        gamma (if terminal then T - s else s) := by
    cases vertical
    · calc
        F selected (s, 0) = H (s, 0) := by
          simpa [selected, awP] using fO (true, positive) s hs
        _ = gamma (if terminal then T - s else s) := mJ s
    · calc
        F selected (0, s) = H (0, s) := by
          simpa [selected, awP] using kJ (positive, true) s hs
        _ = gamma (if terminal then T - s else s) := mJ s
  have htip := dQz r ⟨hr.le, le_rfl⟩
  have hpK : gamma (if terminal then T - r else r) ∉ K := by
    rintro (lf8 | iaO)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp lf8
      obtain ⟨⟨hio, hineq⟩, hi⟩ := mem_iUnion.mp hi
      apply hineq
      apply oG5 H hr positive vertical leQ F aus i hio
      rwa [mJ]
    · obtain ⟨t, htr, htp⟩ := iaO
      have htr' : t * r ∈ Icc (0 : ℝ) r :=
        ⟨mul_nonneg htr.1 hr.le, by nlinarith [htr.2]⟩
      rw [← htip] at htp
      cases vertical
      · change (face.boundary 1).map t = F selected (r, 0) at htp
        rw [ho] at htp
        have hs0 : (0, t * r) ∈ (F selected).source :=
          hsource selected ⟨le_rfl, htr'.1, by simpa using htr'.2⟩
        have hs1 : (r, 0) ∈ (F selected).source :=
          hsource selected ⟨hr.le, le_rfl, by simp⟩
        have h := congrArg Prod.fst ((F selected).injOn hs0 hs1 htp)
        exact hr.ne h
      · change (face.boundary 2).map t = F selected (0, r) at htp
        rw [ht] at htp
        have hs0 : (t * r, 0) ∈ (F selected).source :=
          hsource selected ⟨htr'.1, le_rfl, by simpa using htr'.2⟩
        have hs1 : (0, r) ∈ (F selected).source :=
          hsource selected ⟨le_rfl, hr.le, by simp⟩
        have h := congrArg Prod.snd ((F selected).injOn hs0 hs1 htp)
        exact hr.ne h
  refine ⟨Kᶜ, hK.isClosed.isOpen_compl, hpK, ?_, ?_, ?_⟩
  · rintro z ⟨hzK, hzC⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzC
    obtain ⟨hio, hi⟩ := mem_iUnion.mp hi
    by_cases his : i = selected
    · subst i
      exact hi
    · exact False.elim (hzK (Or.inl (mem_iUnion.mpr
        ⟨i, mem_iUnion.mpr ⟨⟨hio, his⟩, hi⟩⟩)))
  · rintro z ⟨hzK, avH⟩
    rw [← hc, face.bLg] at avH
    obtain ⟨k, t, htr, rfl⟩ := mem_iUnion.mp avH
    by_cases hko : k = other
    · exact False.elim (hzK (Or.inr ⟨t, htr, by rw [hko]⟩))
    by_cases hk0 : k = 0
    · exact Or.inr ⟨t, htr, by rw [hk0, hz]⟩
    left
    have htr' : t * r ∈ Icc (0 : ℝ) r :=
      ⟨mul_nonneg htr.1 hr.le, by nlinarith [htr.2]⟩
    have heq : (face.boundary k).map t = gamma (if terminal then T - t * r else t * r) := by
      cases vertical
      · have hk : k = 2 := by fin_cases k <;> simp_all [other]
        rw [hk, ht]
        exact dQz _ htr'
      · have hk : k = 1 := by fin_cases k <;> simp_all [other]
        rw [hk, ho]
        exact dQz _ htr'
    rw [heq]
    refine ⟨if terminal then T - t * r else t * r, ?_, rfl⟩
    cases terminal
    · exact ⟨htr'.1, htr'.2.trans hrT.le⟩
    · change T - t * r ∈ Icc (0 : ℝ) T
      exact ⟨by linarith [htr'.2], by linarith [htr'.1]⟩
  · intro hzK
    apply hzK
    right
    refine ⟨1, by norm_num, ?_⟩
    cases vertical
    · change (face.boundary 1).map 1 = F selected (0, r)
      simpa only [one_mul] using ho 1
    · change (face.boundary 2).map 1 = F selected (r, 0)
      simpa only [one_mul] using ht 1
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem uLG
    {alpha beta : ℝ → d6} (ha : ContDiff ℝ ∞ alpha)
    (hb : ContDiff ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (bAl : LinearIndependent ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    (bAk : LinearIndependent ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U) :
    ∃ (H : Bool → OpenPartialHomeomorph (ℝ × ℝ) d6) (r : Bool → ℝ)
      (F : Bool → Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
      (W : Bool → Set d6) (positive : Bool → Bool),
      let C (e : Bool) (i : Bool × Bool) :=
        F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
      let D (e : Bool) := ⋃ i,
        ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)), C e i
      (∀ e : Bool,
        0 < r e ∧ r e ≤ min A B / 3 ∧ (0 : ℝ × ℝ) ∈ (H e).source ∧
        H e 0 = alpha (if e then A else 0) ∧
        ContDiffOn ℝ ∞ (H e) (H e).source ∧ ContDiffOn ℝ ∞ (H e).symm (H e).target ∧
        (∀ s : ℝ, H e (s, 0) = alpha (if e then A - s else s)) ∧
        (∀ s : ℝ, H e (0, s) = beta (if e then B - s else s)) ∧
        (∀ i : Bool × Bool, ∀ s ∈ Icc (0 : ℝ) (r e),
          aey 0 i (s, 0) ∈ (H e).source ∧
          aey 0 i (0, s) ∈ (H e).source) ∧
        (∀ q ∈ (H e).source, H e q ∈ frontier U ↔
          (q.1 = 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.2 = 0)) ∧
        (∀ q ∈ (H e).source, H e q ∈ closure U ↔
          if positive e then 0 ≤ q.1 ∧ 0 ≤ q.2 else q.1 ≤ 0 ∨ q.2 ≤ 0) ∧
        (∀ i,
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆ (F e i).source ∧
          (F e i).target ⊆ (H e).target ∧
          ContDiffOn ℝ ∞ (F e i) (F e i).source ∧
          ContDiffOn ℝ ∞ (F e i).symm (F e i).target ∧
          (∀ s ∈ Icc (0 : ℝ) (r e), F e i (s, 0) = H e (aey 0 i (s, 0))) ∧
          (∀ s ∈ Icc (0 : ℝ) (r e), F e i (0, s) = H e (aey 0 i (0, s))) ∧
          (∀ t : ℝ, F e i ((1 - t) * r e, t * r e) =
            (1 - t) • F e i (r e, 0) + t • F e i (0, r e)) ∧
          C e i ⊆ H e '' ((H e).source ∩ (aey 0 i) ''
            {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ∧
          C e i ∩ H e '' ((H e).source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
            H e '' ((aey 0 i) ''
              ((Icc (0 : ℝ) (r e) ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) (r e))))) ∧
        IsOpen (W e) ∧ alpha (if e then A else 0) ∈ W e ∧
        IsCompact (D e) ∧ D e ⊆ closure U ∧ W e ∩ closure U ⊆ D e ∧
        D e ∩ frontier U =
          (fun s => alpha (if e then A - s else s)) '' Icc 0 (r e) ∪
          (fun s => beta (if e then B - s else s)) '' Icc 0 (r e)) ∧
      Disjoint (D false) (D true) := by
  classical
  have hneq : alpha 0 ≠ alpha A := by
    intro heq
    exact hA.ne' (hai ⟨le_rfl, hA.le⟩ ⟨hA.le, le_rfl⟩ heq).symm
  obtain ⟨O0, O1, hO0, hO1, hp0, hp1, hOO⟩ := t2_separation hneq
  let O : Bool → Set d6 := fun e => if e then O1 else O0
  let a : Bool → ℝ → d6 := fun e s => alpha (if e then A - s else s)
  let b : Bool → ℝ → d6 := fun e s => beta (if e then B - s else s)
  have ha' (e : Bool) : ContDiff ℝ ∞ (a e) := by
    cases e
    · exact ha
    · exact ha.comp (contDiff_const.sub contDiff_id)
  have hb' (e : Bool) : ContDiff ℝ ∞ (b e) := by
    cases e
    · exact hb
    · exact hb.comp (contDiff_const.sub contDiff_id)
  have hai' (e : Bool) : InjOn (a e) (Icc 0 A) := by
    cases e
    · exact hai
    · intro s hs t ht heq
      change alpha (A - s) = alpha (A - t) at heq
      have he := hai ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ heq
      linarith
  have hbi' (e : Bool) : InjOn (b e) (Icc 0 B) := by
    cases e
    · exact hbi
    · intro s hs t ht heq
      change beta (B - s) = beta (B - t) at heq
      have he := hbi ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ heq
      linarith
  have aYT (e : Bool) : b e 0 = a e 0 := by
    cases e
    · exact hbase
    · simpa only [a, b, if_true, sub_zero] using j6
  have iaf (e : Bool) : LinearIndependent ℝ
      (![deriv (a e) 0, deriv (b e) 0] : Fin 2 → d6) := by
    cases e
    · exact bAl
    · simpa only [a, b, if_true, deriv_comp_const_sub, sub_zero] using bAk
  have aM5 (e : Bool) : a e '' Icc 0 A = alpha '' Icc 0 A := by
    cases e
    · rfl
    · change (alpha ∘ fun s => A - s) '' Icc 0 A = _
      rw [image_comp, image_const_sub_Icc]
      simp only [sub_self, sub_zero]
  have daC (e : Bool) : b e '' Icc 0 B = beta '' Icc 0 B := by
    cases e
    · rfl
    · change (beta ∘ fun s => B - s) '' Icc 0 B = _
      rw [image_comp, image_const_sub_Icc]
      simp only [sub_self, sub_zero]
  have cW (e : Bool) : frontier U = a e '' Icc 0 A ∪ b e '' Icc 0 B ∪ ∅ := by
    rw [aM5, daC, union_empty]
    exact hfU
  have hopen (e : Bool) : IsOpen (O e) := by cases e <;> assumption
  have hpoint (e : Bool) : a e 0 ∈ O e := by
    cases e
    · exact hp0
    · simpa only [a, O, if_true, sub_zero] using hp1
  have aij (e : Bool) := oG3
    (ha' e) (hb' e) hA hB (hai' e) (hbi' e) (aYT e) (iaf e)
    isCompact_empty (notMem_empty _) hU hV hdisj (cW e) hfV (hopen e) (hpoint e)
  choose H r F W positive z4 using aij
  let C (e : Bool) (i : Bool × Bool) :=
    F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
  let D (e : Bool) := ⋃ i, ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)), C e i
  have hDO (e : Bool) : D e ⊆ O e := (z4 e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨H, r, F, W, positive, ?_, hOO.mono (hDO false) (hDO true)⟩
  intro e
  obtain ⟨hr, aSD, hzero, bfD, _, hH, hHi, mJ, aEv, cQ,
    afW, kH, hF, hW, hpW, _, hsub, hcover, kS⟩ := z4 e
  have hcompact : IsCompact (D e) := by
    apply isCompact_iUnion
    intro i
    apply isCompact_iUnion
    intro _
    exact d6Y (F e i) (hF i).1
  have jxY : a e 0 = alpha (if e then A else 0) := by cases e <;> simp [a]
  exact ⟨hr, aSD, hzero, bfD.trans jxY, hH, hHi, mJ, aEv,
    cQ, afW, kH, hF, hW, jxY ▸ hpW, hcompact, hsub, hcover, kS⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped Manifold ContDiff Topology
namespace PoincareMT.M64.aES
open amO atB
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin (n + 1))) M] [Qd (𝓡 (n + 1)) ∞ M]
  {g : RiemannianMetric (n + 1) M} {c0 c1 : ℝ → M}
theorem oB6 (A : agw g c0 c1)
    {r : ℝ} (hr : 0 < r) (x : ℝ) (upper : Bool)
    (ai4 : A.area = aMt g c0 c1)
    (hAc : ContMDiffOn (𝓡 2) (𝓡 (n + 1)) 1 A.map
      {p : aW | p 1 ∈ Icc (0 : ℝ) 1})
    (hAi : ContMDiffOn (𝓡 2) (𝓡 (n + 1)) ∞ A.map aHP)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 (n + 1)) A.map pJ p))
    {c : ℝ → M} {sigma : ℝ → ℝ}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ c)
    (hcv : ∀ s, jV (n := n + 1) c s ≠ 0) (oO : ContDiff ℝ 1 sigma)
    (htrace : ∀ s, A.map (g8 s (if upper then 1 else 0)) = c (sigma s)) :
    let a := g8 x (if upper then 1 else 0)
    let q := chartAt (EuclideanSpace ℝ (Fin (n + 1))) (A.map a)
    let P := bSH r hr.ne' upper x
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧
      MapsTo (A.map ∘ P) (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) q.source ∧
      ContDiffOn ℝ 2 (q ∘ A.map ∘ P) (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) := by
  let a := g8 x (if upper then 1 else 0)
  let q := chartAt (EuclideanSpace ℝ (Fin (n + 1))) (A.map a)
  let P := bSH r hr.ne' upper x
  let H := q ∘ A.map ∘ P
  obtain ⟨gE, DE, R, hR, hR1, hsrc, hH, hHs, _, abP, heq, c98⟩ :=
    oBq A hr x upper ai4 hAc hAi aD2 hinj
  have eMk : c (sigma x) ∈ q.source := by
    rw [← htrace x]
    exact mem_chart_source _ _
  obtain ⟨hJ, hsJ, hcq, h8r⟩ := jv6 hc (A.map a) eMk (hcv (sigma x))
  let label := fun s : ℝ => sigma (x + r * s)
  have agN : ContDiff ℝ 1 label :=
    oO.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have clw : label 0 = sigma x := by simp [label]
  have jwA (s : ℝ) : H (s : ℂ) = (q ∘ c) (label s) := by
    simp only [H, P, Function.comp_apply, jv8, htrace, label]
  have h0K : (0 : ℂ) ∈ closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im} := by simp [hR.le]
  have hzero : fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) 0 ≠ 0 := by
    intro hz
    have he : (1 : ℂ) = 0 := (c98 0 h0K) (by rw [hz]; rfl)
    exact one_ne_zero he
  obtain ⟨d, hd, hdR, _, hG1, hGI, _⟩ :=
    oBa DE hR hJ hcq agN
      (clw.symm ▸ hsJ) (clw.symm ▸ h8r) hH hHs
      (fun s _ => jwA s) abP heq hzero
  have hKsub : closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im} ⊆
      closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im} :=
    fun _ hz => ⟨closedBall_subset_closedBall hdR.le hz.1, hz.2⟩
  have hWsub : ball (0 : ℂ) d ∩ {z | 0 < z.im} ⊆
      ball (0 : ℂ) R ∩ {z | 0 < z.im} :=
    fun _ hz => ⟨ball_subset_ball hdR.le hz.1, hz.2⟩
  have hder (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}) :
      fderivWithin ℝ H (closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}) z =
        fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) z :=
    fderivWithin_subset hKsub ((bsY hd).2.2.1 z hz)
      ((hH z (hKsub hz)).differentiableWithinAt one_ne_zero)
  have hdiam (s : ℝ) (hs : |s| ≤ d) :
      (s : ℂ) ∈ closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im} := by
    exact ⟨mem_closedBall_zero_iff.mpr (by simpa only [norm_real, Real.norm_eq_abs] using hs),
      by simp⟩
  have uzu (t : ℝ) (ht : t ∈ c ⁻¹' q.source) : deriv (q ∘ c) t ≠ 0 :=
    (jv6 hc (A.map a) ht (hcv t)).2.2.2
  obtain ⟨e, he, hed, hC2⟩ := uy3 DE hd
    (hH.mono hKsub) (hHs.mono hWsub) hG1 hGI (fun z hz => heq z (hWsub hz))
    hJ hcq uzu agN (clw.symm ▸ hsJ) (fun s _ => jwA s)
    (fun s hs => by rw [hder _ (hdiam s hs)]; exact c98 _ (hKsub (hdiam s hs)))
    (fun s hs => by rw [hder _ (hdiam s hs)]; exact (abP _ (hKsub (hdiam s hs))).2)
  refine ⟨e, he, hed.trans (hdR.trans hR1), ?_, hC2⟩
  intro z hz
  exact hsrc ⟨closedBall_subset_closedBall (hed.trans hdR).le hz.1, hz.2⟩
end PoincareMT.M64.aES
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology SchwartzMap ENNReal LineDeriv
namespace PoincareMT.avb
def akb : aW ≃ₗᵢ[ℝ] aW :=
  Complex.orthonormalBasisOneI.repr.symm.trans
    (Complex.conjLIE.trans Complex.orthonormalBasisOneI.repr)
theorem b5t (z : aW) :
    akb z 0 = z 0 ∧ akb z 1 = -z 1 := by
  simp [akb, Complex.orthonormalBasisOneI_repr_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply]
theorem d6e (z : aW) :
    akb (akb z) = z := by
  ext i
  fin_cases i
  · change akb (akb z) 0 = z 0
    rw [(b5t _).1, (b5t _).1]
  · change akb (akb z) 1 = z 1
    rw [(b5t _).2, (b5t _).2, neg_neg]
private theorem oqL : volume {z : aW | z 1 = 0} = 0 := by
  let L : aW →L[ℝ] ℝ := EuclideanSpace.proj 1
  change volume (LinearMap.ker L.toLinearMap : Set aW) = 0
  apply Measure.addHaar_submodule
  intro htop
  have hm : EuclideanSpace.basisFun (Fin 2) ℝ 1 ∈
      LinearMap.ker L.toLinearMap := by rw [htop]; trivial
  norm_num [L, LinearMap.mem_ker, EuclideanSpace.basisFun_apply] at hm
private theorem k5m (r : ℝ) :
    akb ⁻¹' (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) =
      closedBall (0 : aW) r ∩ {z | z 1 ≤ 0} := by
  ext z
  simp only [mem_preimage, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq,
    LinearIsometryEquiv.norm_map, (b5t _).2, neg_nonneg]
theorem jtD {E : Type*} [Qh E]
    {f : aW → E} {r : ℝ}
    (hf : MemLp f 2 (volume.restrict
      (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}))) :
    MemLp (fun z => if 0 ≤ z 1 then f z else f (akb z)) 2
      (volume.restrict (closedBall (0 : aW) r)) := by
  classical
  let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  let H : Set aW := {z | 0 ≤ z 1}
  have hH : MeasurableSet H :=
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have j4 : MemLp f 2 ((volume.restrict (closedBall (0 : aW) r)).restrict H) := by
    simpa only [Measure.restrict_restrict hH, inter_comm, H] using hf
  have k5n := hf.comp_measurePreserving
    (akb.measurePreserving.restrict_preimage_emb
      akb.toHomeomorph.measurableEmbedding S)
  have jG : MemLp (fun z => f (akb z)) 2
      ((volume.restrict (closedBall (0 : aW) r)).restrict Hᶜ) := by
    rw [Measure.restrict_restrict hH.compl]
    apply k5n.mono_measure
    apply Measure.restrict_mono_set volume
    rw [k5m]
    exact fun z hz => ⟨hz.2, (lt_of_not_ge (show ¬0 ≤ z 1 from hz.1)).le⟩
  exact MemLp.piecewise hH j4 jG
private theorem t5t {r : ℝ} {f : aW → ℝ}
    (hf : IntegrableOn f (closedBall (0 : aW) r)) :
    (∫ z in closedBall (0 : aW) r, f z) =
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}, f z) +
      ∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        f (akb z) := by
  let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  let T := akb ⁻¹' S
  have hS : MeasurableSet S := measurableSet_closedBall.inter
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hT : MeasurableSet T := hS.preimage akb.continuous.measurable
  have hunion : S ∪ T = closedBall (0 : aW) r := by
    dsimp only [T, S]
    rw [k5m]
    ext z
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hz
      rcases le_total 0 (z 1) with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
  have aag : volume (S ∩ T) = 0 := by
    apply measure_mono_null _ oqL
    intro z hz
    have hzT : z ∈ closedBall (0 : aW) r ∩ {z | z 1 ≤ 0} := by
      simpa only [T, S, k5m] using hz.2
    have ht : z 1 ≤ 0 := hzT.2
    exact le_antisymm ht hz.1.2
  have hST : AEDisjoint volume S T := aag
  have hsum := setIntegral_union₀ hST hT.nullMeasurableSet
    (hf.mono_set (by rw [← hunion]; exact subset_union_left))
    (hf.mono_set (by rw [← hunion]; exact subset_union_right))
  rw [hunion] at hsum
  rw [hsum]
  congr 1
  have apo := akb.measurePreserving.setIntegral_preimage_emb
    akb.toHomeomorph.measurableEmbedding
    (fun z => f (akb z)) S
  simpa only [Function.comp_def, d6e] using apo
private theorem oqM (i : Fin 2) :
    akb (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      (if i = 0 then (1 : ℝ) else -1) • EuclideanSpace.basisFun (Fin 2) ℝ i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [akb, Complex.orthonormalBasisOneI_repr_apply,
      EuclideanSpace.basisFun_apply]
set_option maxHeartbeats 1800000 in
theorem t5u {M : Type*} {N : ℕ}
    (e : M → Qa ℝ (Fin N)) (value : aW → M)
    (D : Fin 2 → aW → Qa ℝ (Fin N)) {r : ℝ} (hr : 0 < r)
    (hu : MemLp (fun z => e (value z)) 2
      (volume.restrict (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})))
    (hd : ∀ i, MemLp (D i) 2
      (volume.restrict (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})))
    (v b : ℝ → Qa ℝ (Fin N))
    (alh : ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N),
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        D i z j * test z + e (value z) j *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        r * (∫ θ in (0 : ℝ)..Real.pi,
          v θ j * test (r • Proofs.lT.lO θ) * Proofs.lT.lO θ i) -
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
          ∫ s in (-r)..r, b s j * test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0)) :
    ∃ X : atO e (ball (0 : aW) r),
      (∀ z, X.value z = if 0 ≤ z 1 then value z else value (akb z)) ∧
      ∀ i z, X.derivative i z = if 0 ≤ z 1 then D i z else
        (if i = 0 then (1 : ℝ) else -1) • D i (akb z) := by
  classical
  let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
  let B := closedBall (0 : aW) r
  let U := ball (0 : aW) r
  let H : Set aW := {z | 0 ≤ z 1}
  let q := fun z => if 0 ≤ z 1 then value z else value (akb z)
  let sig := fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1
  let d := fun i z => if 0 ≤ z 1 then D i z else sig i • D i (akb z)
  let basis := EuclideanSpace.basisFun (Fin 2) ℝ
  have hH : MeasurableSet H :=
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hS : MeasurableSet S := measurableSet_closedBall.inter hH
  have hq : MemLp (fun z => e (q z)) 2 (volume.restrict B) := by
    apply (jtD hu).ae_eq
    filter_upwards with z
    by_cases hz : 0 ≤ z 1 <;> simp [q, hz]
  have hD (i : Fin 2) : MemLp (d i) 2 (volume.restrict B) := by
    have hev := jtD (hd i)
    have hp := MemLp.piecewise hH (hev.restrict H) ((hev.const_smul (sig i)).restrict Hᶜ)
    apply hp.ae_eq
    filter_upwards with z
    by_cases hz : 0 ≤ z 1 <;> simp [d, H, hz]
  have aaj (test : 𝓢(aW, ℝ)) (hs : tsupport test ⊆ U) (i : Fin 2) (j : Fin N) :
      (∫ z in U, test z * d i z j) =
        -(∫ z in U, fderiv ℝ test z (basis i) * e (q z) j) := by
    let psi : 𝓢(aW, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      akb.toContinuousLinearEquiv test
    have aad (z : aW) : psi z = test (akb z) := rfl
    have c9d (z : aW) : fderiv ℝ psi z (basis i) =
        sig i * fderiv ℝ test (akb z) (basis i) := by
      have hh := congrArg (fun L : aW →L[ℝ] ℝ => L (basis i))
        ((test.differentiableAt.hasFDerivAt.comp z
          akb.toContinuousLinearEquiv.hasFDerivAt).fderiv)
      change fderiv ℝ psi z (basis i) =
        fderiv ℝ test (akb z) (akb (basis i)) at hh
      rw [show akb (basis i) = sig i • basis i from oqM i,
        map_smul, smul_eq_mul] at hh
      exact hh
    have agL (z : aW) (hz : ‖z‖ = r) : test z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hlt := mem_ball_zero_iff.mp (hs hm)
      rw [hz] at hlt
      exact (lt_irrefl r) hlt
    have hnorm (θ : ℝ) : ‖r • Proofs.lT.lO θ‖ = r := by
      rw [norm_smul, Proofs.lT.amC, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    have t5v (θ : ℝ) : test (r • Proofs.lT.lO θ) = 0 :=
      agL _ (hnorm θ)
    have t5w (θ : ℝ) : psi (r • Proofs.lT.lO θ) = 0 :=
      agL _ ((akb.norm_map _).trans (hnorm θ))
    have bs4 (s : ℝ) : psi (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) =
        test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
      rw [aad, map_smul]
      rw [show akb (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
          EuclideanSpace.basisFun (Fin 2) ℝ 0 from by
        simpa only [ite_true, one_smul] using oqM 0]
    have hDI : IntegrableOn (fun z => d i z j * test z) B := by
      simpa +instances only [Pi.mul_apply, IntegrableOn, B] using!
        (hD i).eval_piLp j |>.integrable_mul ((test.memLp 2 volume).restrict B)
    have hVI : IntegrableOn (fun z => e (q z) j * fderiv ℝ test z (basis i)) B := by
      simpa +instances only [Pi.mul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        IntegrableOn, B] using!
        (hq.eval_piLp j).integrable_mul (((∂_{basis i} test).memLp 2 volume).restrict B)
    let f := fun z => d i z j * test z + e (q z) j * fderiv ℝ test z (basis i)
    have hsplit := t5t (hDI.add hVI)
    change (∫ z in B, f z) = (∫ z in S, f z) +
      ∫ z in S, f (akb z) at hsplit
    have j4 : (∫ z in S, f z) =
        ∫ z in S, D i z j * test z + e (value z) j * fderiv ℝ test z (basis i) := by
      apply setIntegral_congr_fun hS
      intro z hz
      have hzp : 0 ≤ z 1 := hz.2
      simp only [f, d, q, hzp, if_true]
    have jG : (∫ z in S, f (akb z)) =
        sig i * ∫ z in S, D i z j * psi z + e (value z) j * fderiv ℝ psi z (basis i) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      have hne : ∀ᵐ z : aW, z 1 ≠ 0 := by
        rw [ae_iff]
        simpa only [not_not] using oqL
      filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hne] with z hz hn
      have hzpos : 0 < z 1 := lt_of_le_of_ne hz.2 (Ne.symm hn)
      have hneg : ¬0 ≤ akb z 1 := by
        rw [(b5t z).2]
        linarith
      dsimp only [f, d, q]
      rw [if_neg hneg, if_neg hneg, d6e, PiLp.smul_apply,
        smul_eq_mul, aad, c9d]
      fin_cases i <;> norm_num [sig]
      ring
    have hg0 := alh test i j
    have hg1 := alh psi i j
    change (∫ z in S, D i z j * test z + e (value z) j * fderiv ℝ test z (basis i)) = _ at hg0
    change (∫ z in S, D i z j * psi z + e (value z) j * fderiv ℝ psi z (basis i)) = _ at hg1
    simp only [t5v, t5w, mul_zero, zero_mul, intervalIntegral.integral_zero,
      zero_sub, bs4] at hg0 hg1
    have hzero : (∫ z in B, f z) = 0 := by
      rw [hsplit, j4, jG, hg0, hg1]
      fin_cases i <;> norm_num [sig, EuclideanSpace.basisFun_apply]
    change (∫ z in B, d i z j * test z + e (q z) j *
      fderiv ℝ test z (basis i)) = 0 at hzero
    rw [integral_add hDI hVI] at hzero
    have hL (T : Set aW) (hT : tsupport test ⊆ T) :
        (∫ z in T, d i z j * test z) = ∫ z, d i z j * test z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hT hm)), mul_zero]
    have hV (T : Set aW) (hT : tsupport test ⊆ T) :
        (∫ z in T, e (q z) j * fderiv ℝ test z (basis i)) =
          ∫ z, e (q z) j * fderiv ℝ test z (basis i) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ (fun hm => hz (hT hm)), zero_apply, mul_zero]
    rw [hL B (hs.trans ball_subset_closedBall), hV B (hs.trans ball_subset_closedBall)] at hzero
    simp_rw [mul_comm (test _) _, mul_comm (fderiv ℝ test _ _) _]
    rw [hL U hs, hV U hs]
    linarith only [hzero]
  exact ⟨{
    value := q
    derivative := d
    bmw := fun K _hK hKU => hq.mono_measure
      (Measure.restrict_mono_set volume (hKU.trans ball_subset_closedBall))
    a0B := fun i K _hK hKU => (hD i).mono_measure
      (Measure.restrict_mono_set volume (hKU.trans ball_subset_closedBall))
    aUg := fun test _hc hs i j => aaj test hs i j
  }, fun _ => rfl, fun _ _ => rfl⟩
open scoped ContDiff Manifold in
theorem t4d
    {M : Type*} [Qb M] [Qc lQ M]
    [Qd (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → Qa ℝ (Fin N)}
    (he : Qr (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e x))
    (hemb : Topology.IsEmbedding e) (compact : Qi (univ : Set M))
    {γ : q9 → M} (hγ : Qq γ)
    (F : awE e γ) (hmin : F.cQj g)
    {p : ℂ} (hp : ‖p‖ = 1) {aZH : ℝ} (fJN : 0 < aZH) :
    ∃ R : ℝ, 0 < R ∧ R ≤ aZH ∧
      ∃ (X : atO e (ball (0 : aW) R))
        (Y : atO e (ball (0 : aW) R ∩ {z | 0 < z 1})),
        (∀ z, X.value z = if 0 ≤ z 1 then F.value (aoX p z)
          else F.value (aoX p (akb z))) ∧
        (∀ i z, X.derivative i z = if 0 ≤ z 1 then aW7 F p i z else
          (if i = 0 then (1 : ℝ) else -1) •
            aW7 F p i (akb z)) ∧
        Y.value = (fun z => F.value (aoX p z)) ∧
        Y.derivative = aW7 F p ∧ czI g Y := by
  have hclosed : IsClosed (range e) := by
    simpa only [image_univ] using (compact.image he.continuous).isClosed
  obtain ⟨R0, hR0, k5h⟩ := op4 F he.continuous hγ hclosed hp
  obtain ⟨R1, hR1, hvalue, aaL⟩ := t4U F hp
  obtain ⟨R2, hR2, hlocal⟩ :=
    t42 g he hinj hemb compact hγ F hmin
  let A := min R0 (min R1 (min R2 aZH))
  have hA : 0 < A := lt_min hR0 (lt_min hR1 (lt_min hR2 fJN))
  have hA0 : A ≤ R0 := min_le_left _ _
  have hA1 : A ≤ R1 := (min_le_right _ _).trans (min_le_left _ _)
  have hA2 : A ≤ R2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hAM : A ≤ aZH := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hAE := ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc le_rfl hA0) (k5h (A / 2) (half_pos hA))
  have hvol : volume (Icc (A / 2) A) ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨R, hRI, hRG⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol hAE
  have hR : 0 < R := (half_pos hA).trans_le hRI.1
  obtain ⟨_hW, V, _hV, _hVAE, _hTarget, _hV0, _hVπ, _hinc, alh⟩ := hRG
  have hsub : closedBall (0 : aW) R ∩ {z | 0 ≤ z 1} ⊆
      closedBall (0 : aW) R1 ∩ {z | 0 ≤ z 1} :=
    inter_subset_inter_left _ (closedBall_subset_closedBall (hRI.2.trans hA1))
  have hu := hvalue.mono_measure (Measure.restrict_mono_set volume hsub)
  have hd (i : Fin 2) := (aaL i).mono_measure (Measure.restrict_mono_set volume hsub)
  obtain ⟨X, hXv, hXd⟩ := t5u e
    (fun z => F.value (aoX p z)) (aW7 F p) hR hu hd
    V (fun s => e (γ (F.parameter (aNK hp s)))) alh
  obtain ⟨Y, hYv, hYd⟩ := t5y e
    (fun z => F.value (aoX p z)) (aW7 F p) hR hu hd
    V (fun s => e (γ (F.parameter (aNK hp s)))) alh
  refine ⟨R, hR, hRI.2.trans hAM, X, Y, hXv, hXd, hYv, hYd,
    hlocal hp R hR (hRI.2.trans hA2) Y hYv hYd ?_ ?_⟩
  · simpa only [hYv] using hu
  · simpa only [hYd] using hd
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology intervalIntegral
namespace PoincareMT
variable {M : Type*} [Qb M] [Qc lQ M]
  [Qd (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {a b circumference : ℝ}
theorem t7U
    (F : bY 3 M (Icc a b)) (P : oY.ac5 F circumference)
    (disks : ∀ q ∈ Ioo a b, d51 P q)
    (embedded : jr0 F) :
    h6p F := by
  intro J hJ hJF C eMz s t hst hI
  obtain ⟨ell, r, Cn, exceptions, L, hell, htr, hKJ, _, hinj, hres, uj,
    _, _, afe, abE⟩ :=
    t7V F P hJ hJF
      (fun q hq => disks q (hJF hq)) C eMz hst hI
  have hOJ : Ioo ell r ⊆ J := Ioo_subset_Icc_self.trans hKJ
  have hIO : Icc s t ⊆ Ioo ell r := fun q hq =>
    ⟨hell.trans_le hq.1, hq.2.trans_lt htr⟩
  let A : ℕ → ℝ → ℝ := fun n q => als (F.metric q) ((Cn n).loops q)
  let A0 : ℝ → ℝ := fun q => als (F.metric q) (C.loops q)
  let eta : ℕ → ℝ := fun n => (1 / ((n : ℝ) + 1)) * L
  have j4 (n : ℕ) : ∀ q ∈ Ioo s t, q ∉ exceptions n → ∀ delta : ℝ,
      0 < delta → ∀ᶠ h in 𝓝[>] (0 : ℝ), (A n (q + h) - A n q) / h ≤
        -2 * Real.pi - aSJ F q * A n q / 2 + eta n + delta := by
    intro q hq hnot delta hdelta
    have hqK : q ∈ Icc s t := Ioo_subset_Icc_self hq
    have hepsilon : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    have hh := embedded (Ioo ell r) isOpen_Ioo (hOJ.trans hJF) (Cn n) q (hIO hqK)
      (hinj n q hqK hnot) (1 / ((n : ℝ) + 1)) hepsilon (hres n q hqK) delta hdelta
    have zL := mul_le_mul_of_nonneg_left (uj n q hqK) hepsilon
    filter_upwards [hh] with h hh
    dsimp only [A, eta]
    linarith
  have mK (n : ℕ) :
      bFm F (A n) t - eta n * (∫ q in a..t, aNI F q) ≤
        bFm F (A n) s - eta n * (∫ q in a..s, aNI F q) :=
    aKP.t7W F isCompact_univ (A n) (eta n)
      (exceptions n) hst (hI.trans hJF) ((afe n).mono hIO) (j4 n)
  have jh : Tendsto eta atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const L
  have orV (q : ℝ) (hq : q ∈ Ioo ell r) :
      Tendsto (fun n => bFm F (A n) q -
        eta n * (∫ v in a..q, aNI F v)) atTop
          (𝓝 (bFm F A0 q)) := by
    have hh := (((abE q hq).const_mul (aNI F q)).add_const
      (2 * Real.pi * ∫ v in a..q, aNI F v)).sub
        (jh.mul_const (∫ v in a..q, aNI F v))
    simpa only [bFm, A, A0, zero_mul, sub_zero] using hh
  have aqO : bFm F A0 t ≤ bFm F A0 s :=
    le_of_tendsto_of_tendsto (orV t (hIO ⟨hst, le_rfl⟩))
      (orV s (hIO ⟨le_rfl, hst⟩)) (Eventually.of_forall mK)
  have hdiff : aNI F t *
      (A0 t - cQh F s (A0 s) t) ≤ 0 := by
    rw [← aKP.t7X F A0 s t]
    exact sub_nonpos.mpr aqO
  have atw : A0 t - cQh F s (A0 s) t ≤ 0 := by
    nlinarith [h5h F t]
  exact sub_nonpos.mp atw
theorem t7Y
    (F : bY 3 M (Icc a b)) (V : cln F)
    (embedded : jr0 F) :
    h6p F :=
  t7U F
    (V.flow.geometry.product 1 zero_lt_one)
    (fun q hq => V.disks 1 zero_lt_one q (Ioo_subset_Icc_self hq)) embedded
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
theorem wWE
    (n : ℕ)
    (M : Type u) [Qb M]
    [Qc (Qa ℝ (Fin n)) M]
    [Qd (𝓡 n) ∞ M] [Qe M] [Qg M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M]
    (K : oz n M) (S : afq K)
    (P : agf K) :
    mcx S := by
  obtain ⟨G, l, hl, hl0, hlim, hcompact, hlip, al5⟩ :=
    S.yz0 P
  have hs := G.jZQ P hl hl0 hlim
  have adR := G.yz1 P hl hl0 hlim
  have hzero := G.yz2 P hl hl0 hlim
  exact ⟨{
    convergence := G
    fS6 := G.yz3 P hs hlim adR hzero
    dFW := G.dFW
    dFX := G.eWz P
    potential := fun z => l (z.1, -z.2)
    dVB := bY.p3L hs
    bMT := adR }⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bY
variable {M : Type} [Qb M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M] [Qe M] [Qg M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
theorem yEP
    (P : auG)
    {κ : ℝ} (F : bY 3 M (Iic 0)) (hκ : 0 < κ)
    (hc : ∀ t ≤ 0, mC (F.metric t))
    (hop : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (hmono : ∀ s t, s ≤ t → t ≤ 0 → ∀ x,
      (F.connection s).aF x ≤ (F.connection t).aF x)
    (hnc : ∀ t ≤ 0, ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (F.metric t).ball p r,
        |(F.connection s).iQ x| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ 3) ≤ m7 (F.metric t)
        ((F.metric t).ball p r))
    (p : M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : M, (F.connection 0).aF x ≤ B := by
  classical
  by_cases hcompact : CompactSpace M
  · let _ := hcompact
    exact F.yHA P
  let _ : NoncompactSpace M := ⟨fun h => hcompact ⟨h⟩⟩
  by_contra hbound
  have aFo : ¬ BddAbove (range (F.connection 0).aF) := by
    rintro ⟨B, hB⟩
    exact hbound ⟨max B 0, le_max_right _ _, fun x =>
      (hB (mem_range_self x)).trans (le_max_left _ _)⟩
  obtain ⟨S, _⟩ := F.yHy P hκ hc hop hmono hnc p aFo
  have hsec : (F.connection 0).ahW :=
    fun x v w => (F.connection 0).aLF
      x (hop 0 le_rfl x) v w
  obtain ⟨εs, hεs, j0p⟩ := S.yGU (hc 0 le_rfl) hsec
  obtain ⟨εp, hεp, bLX⟩ := S.yHB (hc 0 le_rfl) hsec
  let ε := min εs (min εp (1 / 4))
  have hε : 0 < ε := lt_min hεs (lt_min hεp (by norm_num))
  have yHC : ε ≤ εs := min_le_left _ _
  have yHD : ε ≤ εp := (min_le_right _ _).trans (min_le_left _ _)
  have aHu : ε < 1 / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨δ, _, _, B, ayf⟩ := S.yHE
    P hκ (hc 0 le_rfl) (hop 0 le_rfl) hmono hε aHu
  rcases ayf with ⟨Φ, q, _, aHH⟩ | ⟨Φ, q, _, _, _, _, aHH⟩
  · apply j0p ε hε yHC B.convergence.subsequence B.convergence.ahP
    filter_upwards [aHH] with i hi
    obtain ⟨N, hNe, hNs, hNc, _⟩ := hi
    exact ⟨N, hNe, hNs, hNc⟩
  · apply bLX ε hε yHD B.convergence.subsequence B.convergence.ahP
      (fun i => B.convergence.embedding i ∘ Φ) q
    filter_upwards [aHH] with i hi
    exact ⟨hi.1, hi.2.1, hi.2.2.2.1, hi.2.2.1⟩
end PoincareMT.bY
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
structure mfg : Prop where
  slab : ∃ gLr : ℝ, 0 < gLr ∧
    ∀ (S : aew.{u})
      (epsilon C kappa r₀ mu : ℝ) (T₀ : ℝ≥0∞),
      epsilon ≤ gLr →
      cS5 S epsilon C kappa r₀ mu T₀ →
      bDu S →
      ∃ phi : ℕ → ℕ, ∃ jw : Qu phi,
        ed0 (bGt S phi jw) kappa r₀ T₀
  certificates : ∀ (S : aew.{u})
    (kappa r₀ : ℝ) (T₀ : ℝ≥0∞),
    0 < r₀ →
    bDu S →
    ed0 S kappa r₀ T₀ →
    (∀ L : ab9 S (acV T₀),
      gLq L.limit kappa r₀) ∧
    (∀ (L : ab9 S (acV T₀))
      (h : T₀ = ⊤), cCy (h ▸ L.limit) kappa)
theorem yLk
    (P : b6R.{u})
    (bPi : deh.{0, 0})
    (bJI : cTX.{0})
    (bFE : c3z.{0, 0, 0, 0, 0})
    (p9A : mfg.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      eTw.{u} l8 := by
  obtain ⟨fnW, iDB, mgU, hbound⟩ :=
    p9B P
  obtain ⟨gLr, yQK, abC⟩ := p9A.slab
  refine ⟨min fnW gLr, lt_min iDB yQK,
    (min_le_left _ _).trans mgU, ?_⟩
  intro S epsilon C kappa r₀ mu T₀ hepsilon H
  have iDD := hbound S epsilon C kappa r₀ mu
    (hepsilon.trans (min_le_left _ _)) H.tobf6
  obtain ⟨phi, jw, gLP⟩ := abC S epsilon C kappa r₀ mu T₀
    (hepsilon.trans (min_le_right _ _)) H iDD
  have p9C := j0Q iDD phi jw
  obtain ⟨aUG, hall⟩ := p9A.certificates
    (bGt S phi jw) kappa r₀ T₀ H.radius_pos
    p9C gLP
  obtain ⟨L⟩ := yQL P bPi bJI bFE
    (bGt S phi jw) (p79 H phi jw)
    p9C gLP aUG hall
  exact ⟨yM7 L⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
theorem ySF :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (D : aO g), N.epsilon ≤ oB →
      ∀ z ∈ N.acG, ∀ v : aiK z,
        D.e4 (N.cO z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v) = 0 →
        (49 / 50 : ℝ) * ada 0 z v v ≤ v.2 ^ 2 := by
  obtain ⟨oB, aQs, cQ, adh⟩ :=
    d9.eQi.{u}
  refine ⟨oB, aQs, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N D hN z hz v aag
  have h := (abs_le.mp (adh N D hN z hz v)).1
  rw [aag] at h
  linarith
theorem ySm :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (D : aO g), N.epsilon ≤ oB →
      let i : aZ → M := fun q => N.cO (q, 0)
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ i ∧
        IsCompact N.lK ∧
        ∀ (q : aZ) (w : TangentSpace (𝓡 3) (i q)),
          w ≠ 0 → D.e4 (i q) w w = 0 →
          ¬ ∃ v : TangentSpace (𝓡 2) q,
            mfderiv (𝓡 2) (𝓡 3) i q v = w := by
  obtain ⟨oB, aQs, cQ, hbound⟩ :=
    ySF.{u}
  refine ⟨oB, aQs, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N D hN
  dsimp only
  refine ⟨N.gCT, N.ctY, ?_⟩
  intro q w hw aag
  rintro ⟨v, hv⟩
  have hz : (q, (0 : ℝ)) ∈ N.acG :=
    ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos),
      inv_pos.mpr N.epsilon_pos⟩
  have hv0 : (v, (0 : ℝ)) ≠ (0 : aiK (q, 0)) := by
    intro heq
    have aom : v = 0 := congrArg Prod.fst heq
    apply hw
    rw [aom] at hv
    simpa only [map_zero] using hv.symm
  have d7D : D.e4 (N.cO (q, 0))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, 0) (v, 0))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, 0) (v, 0)) = 0 := by
    rw [← N.whB q v, hv]
    exact aag
  have aIm := hbound N D hN (q, 0) hz (v, 0) d7D
  have hpos : 0 < ada 0 (q, 0) (v, 0) (v, 0) := by
    rw [← b6z (q, 0) (v, 0) (v, 0)]
    exact a6J.pos (q, 0) (v, 0) hv0
  simp only [zero_pow (by decide : 2 ≠ 0)] at aIm
  linarith
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [T3Space M] [Qo M]
theorem weB (g : RiemannianMetric 3 M)
    (D : aO g) (hc : mC g)
    (hpos : ∀ x : M, 0 < D.aF x) (p : M) :
    D.aF p ≤ (bF4 g D hc hpos p)⁻¹ ^ 2 := by
  let r := bF4 g D hc hpos p
  have hr := c10 g D hc hpos p
  have hbdd : BddAbove (range (fun x : g.ball p r => D.aF x)) := by
    apply (((g.aLd hc p r).image
      D.ayr).bddAbove).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨x, subset_closure x.property, rfl⟩
  have hp : p ∈ g.ball p r := by
    change g.edist p p < ENNReal.ofReal r
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr hr.1
  rw [← hr.2]
  exact le_csSup hbdd ⟨⟨p, hp⟩, rfl⟩
theorem nJ.weC :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] [Qo M] {g : RiemannianMetric 3 M},
        ∀ (A : nJ g) (hc : mC g)
          (hpos : ∀ x : M, 0 < A.connection.aF x),
          A.epsilon ≤ l8 → ∀ x ∈ A.vQ,
            closure (g.ball x (bF4 g A.connection hc hpos x)) ⊆ A.carrier := by
  obtain ⟨l8, aIk, cQ, adr⟩ :=
    d9.paX.{u}
  refine ⟨l8, aIk, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ g A hc hpos hepsilon x hx
  by_cases aj8 : x ∈ A.core
  · have heq := lFb g A.connection hc hpos x
      (A.aOC x aj8) (A.a28 x aj8)
    rw [← heq]
    exact A.aZP x aj8
  · have eJ3 : x ∈ A.aa4 := by
      rw [← A.aFw, frontier,
        A.aCB.isClosed.closure_eq]
      exact ⟨hx, fun hi => aj8 (A.ar6.symm ▸ hi)⟩
    have ach : A.tZ.epsilon ≤ l8 :=
      A.aA0 ▸ hepsilon
    have hr := c10 g A.connection hc hpos x
    have aor := (adr A.tZ A.connection ach x
      (A.ar5 ▸ eJ3) _ hr.1
      (weB g A.connection hc hpos x)).2
    apply (closure_mono ?_).trans (aor.trans A.aEz)
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith [hr.1]))
theorem nJ.weD :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] [Qo M] {g : RiemannianMetric 3 M},
        ∀ (A : nJ g) (hc : mC g)
          (hpos : ∀ x : M, 0 < A.connection.aF x),
          A.epsilon ≤ l8 → ∃ delta : ℝ, 0 < delta ∧ ∀ x ∈ A.vQ,
            closure (g.ball x ((1 + delta) * bF4 g A.connection hc hpos x)) ⊆
              A.carrier := by
  obtain ⟨l8, aIk, cQ, lU⟩ :=
    nJ.weC.{u}
  refine ⟨l8, aIk, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ g A hc hpos hepsilon
  let : Qy M := g.toMetricSpace
  let : ProperSpace M := g.a0j hc
  let rho := bF4 g A.connection hc hpos
  have hclosure (x : M) (r : ℝ) (hr : 0 < r) :
      closure (g.ball x r) = Metric.closedBall x r := by
    rw [← g.toMetricSpace_ball]
    exact dph.jK6
      (fun x y _ _ hr hε => g.hN5 x y hr hε) x hr
  have hball (x : M) (hx : x ∈ A.vQ) :
      Metric.closedBall x (rho x) ⊆ A.carrier := by
    rw [← hclosure x (rho x) (c10 g A.connection hc hpos x).1]
    exact lU A hc hpos hepsilon x hx
  obtain ⟨delta, hdelta, adr⟩ :=
    dph.weE
      A.aCB A.rO
      (lFc g A.connection hc hpos).continuousOn hball
  refine ⟨delta, hdelta, fun x hx => ?_⟩
  rw [hclosure x _ (mul_pos (by linarith) (c10 g A.connection hc hpos x).1)]
  exact adr x hx
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB.Positive
theorem paV
    (P : a6Q.{u}) :
    ∃ C kappa : ℝ, 0 < C ∧ 0 < kappa ∧ C⁻¹ < kappa ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M],
        ∀ (K : oz 3 M), ¬ Qi (univ : Set M) →
          ∀ (t : ℝ), t ≤ 0 → ∀ (p : M) (r : ℝ), 0 < r →
            aem (K.flow.metric t) (K.flow.connection t)
              ((K.flow.metric t).ball p r) = r⁻¹ ^ 2 →
            ENNReal.ofReal (kappa * r ^ 3) ≤
              m7 (K.flow.metric t) ((K.flow.metric t).ball p r) := by
  obtain ⟨kappa, aaS, ark⟩ := P.boU
  refine ⟨2 / kappa, kappa, div_pos (by norm_num) aaS, aaS, ?_, ?_⟩
  · have heq : (2 / kappa)⁻¹ = kappa / 2 := by simp
    rw [heq]
    linarith
  · intro M _ _ _ _ _ _ _ _ _ K amp t ht p r hr hscalar
    apply (ark K (K.dDh amp)) r hr t ht p r hr le_rfl
    intro s hs q hq
    rw [abs_of_nonneg (show 0 ≤ (K.flow.connection s).iQ q from
      Real.sqrt_nonneg _)]
    apply (P.bmQ M K s t hs.2 ht q).trans
    apply le_trans ?_ hscalar.le
    exact le_csSup (K.lCV ht p r) ⟨⟨q, hq⟩, rfl⟩
theorem paW :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] [Qo M]
        (g : RiemannianMetric 3 M) (D : aO g),
        mC g → ∀ (N : d9 g), N.epsilon ≤ l8 →
          ∀ (A : Set M), IsOpen A → frontier A = N.lK →
            ∀ p ∈ A, ∀ r : ℝ, 0 < r →
              aem g D (g.ball p r) = r⁻¹ ^ 2 →
              closure (g.ball p r) ⊆ A ∪ N.carrier ∧
                Qi (closure (g.ball p r)) := by
  obtain ⟨l8, aIk, cQ, adr⟩ :=
    d9.paX.{u}
  refine ⟨l8, aIk, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ g D hc N hN A hA afW p hp r hr hscalar
  refine ⟨?_, g.aLd hc p r⟩
  classical
  by_cases hdisjoint : Disjoint (g.ball p r) (frontier A)
  · have a5s : p ∈ g.ball p r := by
      change g.edist p p < ENNReal.ofReal r
      simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
        ENNReal.ofReal_pos.mpr hr
    have hsubset := Poincare.Topology.beV
      (g.isPreconnected_ball p r) hdisjoint ⟨p, a5s, hA.interior_eq.symm ▸ hp⟩
    apply (closure_mono (hsubset.trans interior_subset)).trans
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · exact Or.inr (N.abQ (afW ▸
        (show x ∈ frontier A from ⟨hx, fun hi => hxA (interior_subset hi)⟩)))
  · obtain ⟨x, apn, v7S⟩ := Set.not_disjoint_iff.mp hdisjoint
    have hbounded : BddAbove (range (fun y : g.ball p r => D.aF y)) := by
      apply (((g.aLd hc p r).image
        D.ayr).bddAbove).mono
      rintro _ ⟨y, rfl⟩
      exact ⟨y, subset_closure y.property, rfl⟩
    have bIW : D.aF x ≤ r⁻¹ ^ 2 := by
      rw [← hscalar]
      exact le_csSup hbounded ⟨⟨x, apn⟩, rfl⟩
    have lCW := (adr N D hN x (afW ▸ v7S) r hr bIW).2
    let : Qy M := g.toMetricSpace
    have hxpr : dist x p < r := by
      simpa only [← g.toMetricSpace_ball, Metric.mem_ball] using apn
    intro y hy
    have hypr : dist y p ≤ r := by
      apply Metric.closure_ball_subset_closedBall
      simpa only [← g.toMetricSpace_ball] using hy
    have hyx : y ∈ g.ball x (2 * r) := by
      rw [← g.toMetricSpace_ball, Metric.mem_ball]
      have adp := dist_triangle y p x
      rw [dist_comm p x] at adp
      linarith
    exact Or.inr (lCW (subset_closure hyx))
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aFB.Positive
private theorem v7M {epsilon : ℝ} (he : 0 < epsilon)
    {c : ℝ → ℝ}
    (bH6 : Qm c (Icc ((4 / 5) * epsilon⁻¹) ((6 / 5) * epsilon⁻¹)))
    (hc : ∀ s ∈ Icc ((4 / 5) * epsilon⁻¹) ((6 / 5) * epsilon⁻¹),
      4 / 5 ≤ c s ∧ c s ≤ 6 / 5) :
    ∃ a : ℝ, a ∈ Icc (4 / 5) (6 / 5) ∧ c (a * epsilon⁻¹) * a ^ 2 = 1 := by
  let lo := (4 / 5 : ℝ) * epsilon⁻¹
  let hi := (6 / 5 : ℝ) * epsilon⁻¹
  have hL : 0 < epsilon⁻¹ := inv_pos.mpr he
  have hlohi : lo ≤ hi := by dsimp [lo, hi]; linarith
  let f : ℝ → ℝ := fun s => c s * (epsilon * s) ^ 2 - 1
  have hf : Qm f (Icc lo hi) :=
    (bH6.mul ((continuousOn_const.mul continuousOn_id).pow 2)).sub continuousOn_const
  have hlo : epsilon * lo = (4 / 5 : ℝ) := by dsimp [lo]; field_simp
  have hhi : epsilon * hi = (6 / 5 : ℝ) := by dsimp [hi]; field_simp
  have hfl : f lo ≤ 0 := by
    dsimp only [f]
    rw [hlo]
    nlinarith [(hc lo (left_mem_Icc.mpr hlohi)).2]
  have hfh : 0 ≤ f hi := by
    dsimp only [f]
    rw [hhi]
    nlinarith [(hc hi (right_mem_Icc.mpr hlohi)).1]
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc hlohi hf ⟨hfl, hfh⟩
  have hsc : (epsilon * s) * epsilon⁻¹ = s := by field_simp
  refine ⟨epsilon * s, ?_, ?_⟩
  · constructor
    · exact hlo ▸ mul_le_mul_of_nonneg_left hs.1 he.le
    · exact hhi ▸ mul_le_mul_of_nonneg_left hs.2 he.le
  · rw [hsc]
    change c s * (epsilon * s) ^ 2 - 1 = 0 at hz
    linarith
theorem v7N {epsilon : ℝ}
    (he : 0 < epsilon) (aZV : epsilon ≤ 1 / 200) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon / 4 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g), N.epsilon ≤ delta → ∀ q : aZ,
        ∃ (a b : ℝ) (B E : d9 g),
          a ∈ Icc (4 / 5) (6 / 5) ∧ b ∈ Icc (4 / 5) (6 / 5) ∧
          B.epsilon = epsilon ∧ E.epsilon = epsilon ∧
          B.connection = N.connection ∧ E.connection = N.connection ∧
          B.center = N.cO (q, 0) ∧
          E.center = N.cO (q, a * epsilon⁻¹) ∧
          B.carrier = N.region (-b * epsilon⁻¹) (b * epsilon⁻¹) ∧
          E.carrier = N.region 0 (2 * a * epsilon⁻¹) ∧
          B.lK = N.lK ∧
          E.cO = N.cO ∘
            bF2.space a (a * epsilon⁻¹) ∧
          E.dD = bF2.dDk a (a * epsilon⁻¹) ∘
            N.dD := by
  obtain ⟨jKd, hd₁, paQ, ach⟩ := v7O.{u} he aZV
  obtain ⟨jKe, hd₂, _, kq⟩ :=
    d9.eac.{u} (by norm_num : (0 : ℝ) < 1 / 5)
  refine ⟨min jKd jKe, lt_min hd₁ hd₂, (min_le_left _ _).trans paQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N hN q
  have hNe := (hN.trans (min_le_left _ _)).trans paQ
  have hL : 0 < epsilon⁻¹ := inv_pos.mpr he
  have emR : 4 * epsilon⁻¹ ≤ N.epsilon⁻¹ := by
    have hi : (epsilon / 4)⁻¹ = 4 * epsilon⁻¹ := by field_simp
    rw [← hi]
    exact (inv_le_inv₀ (by positivity) N.epsilon_pos).mpr hNe
  let c : ℝ → ℝ := fun s =>
    N.scale ^ 2 * N.connection.aF (N.cO (q, s))
  have hsub : Icc ((4 / 5 : ℝ) * epsilon⁻¹) ((6 / 5 : ℝ) * epsilon⁻¹) ⊆
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hc (s : ℝ) (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
      4 / 5 < c s ∧ c s < 6 / 5 := by
    have hh := (kq N N.connection (hN.trans (min_le_right _ _)) q hs).1
    obtain ⟨hl, hu⟩ := abs_lt.mp hh
    constructor <;> dsimp only [c] <;> linarith
  have bH6 : Qm c
      (Icc ((4 / 5) * epsilon⁻¹) ((6 / 5) * epsilon⁻¹)) := by
    apply continuousOn_const.mul
    apply N.connection.ayr.comp_continuousOn
    exact N.acz.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨mem_univ _, hsub hs⟩)
  obtain ⟨a, ha, lCU⟩ := v7M he bH6
    (fun s hs => ⟨(hc s (hsub hs)).1.le, (hc s (hsub hs)).2.le⟩)
  have hap : 0 < a := by linarith [ha.1]
  have fSA : |a * epsilon⁻¹| ≤ (3 / 2) * epsilon⁻¹ := by
    rw [abs_of_pos (mul_pos hap hL)]
    exact mul_le_mul_of_nonneg_right (by linarith [ha.2]) hL.le
  obtain ⟨E, hEe, hEc, imY, bXv, c1Y, feJ, fjU⟩ :=
    ach N (hN.trans (min_le_left _ _)) q (a * epsilon⁻¹) a fSA hap lCU
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have hc0 : 0 < c 0 := by linarith [(hc 0 hzero).1]
  let b := (Real.sqrt (c 0))⁻¹
  have hbp : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hc0)
  have v7P : c 0 * b ^ 2 = 1 := bF2.v7Q hc0
  have hb : b ∈ Icc (4 / 5) (6 / 5) := by
    have hh := hc 0 hzero
    constructor <;> nlinarith [sq_nonneg (b - 4 / 5), sq_nonneg (b - 6 / 5)]
  obtain ⟨B, hBe, hBc, dbd, dmW, cBq, _, _⟩ :=
    ach N (hN.trans (min_le_left _ _)) q 0 b (by simp; positivity) hbp v7P
  refine ⟨a, b, B, E, ha, hb, hBe, hEe, hBc, hEc, dbd, imY,
    ?_, ?_, ?_, feJ, fjU⟩
  · simpa only [zero_sub, zero_add, neg_mul] using dmW
  · convert bXv using 1
    congr 1 <;> ring
  · exact cBq.trans N.bkT
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open scoped InnerProductSpace
namespace PoincareMT
private theorem pfl (v : Qa ℝ (Fin 3)) :
    ‖Poincare.EuclideanSpace.aYw v‖ ≤ ‖v‖ := by
  have h : ‖Poincare.EuclideanSpace.aYw v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero, Poincare.EuclideanSpace.ieD]
    nlinarith [sq_nonneg (v 0)]
  nlinarith [norm_nonneg v, norm_nonneg (Poincare.EuclideanSpace.aYw v)]
theorem wg9 :
    ‖aYb 0‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num)
  intro v w
  have heq : aYb 0 v w =
      ⟪v, w⟫_ℝ + ⟪Poincare.EuclideanSpace.aYw v,
        Poincare.EuclideanSpace.aYw w⟫_ℝ := by
    change bFQ
      ((RiemannianMetric.alu 2).symm 0)
      ((RiemannianMetric.alu 2).symm v)
      ((RiemannianMetric.alu 2).symm w) = _
    simp only [map_zero, ctI, Prod.fst_zero,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
    change 2 * (16 / (4 : ℝ) ^ 2) *
      ⟪Poincare.EuclideanSpace.aYw v,
        Poincare.EuclideanSpace.aYw w⟫_ℝ + v 0 * w 0 = _
    norm_num
    simp only [PiLp.inner_apply, Fin.sum_univ_succ,
      Poincare.EuclideanSpace.ieD, RCLike.inner_apply, conj_trivial]
    ring
  rw [heq]
  calc
    _ ≤ ‖⟪v, w⟫_ℝ‖ + ‖⟪Poincare.EuclideanSpace.aYw v,
        Poincare.EuclideanSpace.aYw w⟫_ℝ‖ := norm_add_le _ _
    _ ≤ ‖v‖ * ‖w‖ + ‖v‖ * ‖w‖ := by
      exact add_le_add (norm_inner_le_norm v w)
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul (pfl v) (pfl w)
            (norm_nonneg _) (norm_nonneg _)))
    _ = _ := by ring
theorem pfk :
    ‖(aYb 0).inverse‖ ≤ 1 := by
  simpa using abq.kOL
    (B := aYb 0) (a := 1) zero_lt_one
    (fun v => by simpa using gDo v)
theorem pfm
    {B : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ}
    (hB : ‖B - aYb 0‖ ≤ 1 / 2)
    (v : Qa ℝ (Fin 3)) : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B v v := by
  have zL := (B - aYb 0).le_opNorm₂ v v
  have hnorm := mul_le_mul_of_nonneg_right hB (sq_nonneg ‖v‖)
  have oq := gDo v
  change ‖v‖ ^ 2 ≤ aYb 0 v v at oq
  simp only [sub_apply, Real.norm_eq_abs] at zL
  have nW := neg_abs_le (B v v - aYb 0 v v)
  nlinarith
theorem pfj
    {B : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ}
    (hB : ‖B - aYb 0‖ ≤ 1 / 2) :
    ‖B.inverse‖ ≤ 2 := by
  simpa using abq.kOL
    (a := (1 / 2 : ℝ)) (by norm_num)
    (pfm hB)
theorem wha
    {B : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ}
    (hB : ‖B - aYb 0‖ ≤ 1 / 2) :
    ‖B.inverse - (aYb 0).inverse‖ ≤
      2 * ‖B - aYb 0‖ := by
  let C := aYb 0
  have hiB := aF4.bu6
    (a := (1 / 2 : ℝ)) (by norm_num)
    (pfm hB)
  have hiC : C.IsInvertible := aF4.bu6
    (a := (1 : ℝ)) zero_lt_one
    (fun v => by simpa [C] using gDo v)
  have hnB := pfj hB
  have hnC : ‖C.inverse‖ ≤ 1 := pfk
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro ξ
  change ‖B.inverse ξ - C.inverse ξ‖ ≤ _
  rw [abq.nZu hiB hiC]
  calc
    _ ≤ ‖B.inverse‖ * ‖(C - B) (C.inverse ξ)‖ := B.inverse.le_opNorm _
    _ ≤ 2 * (‖C - B‖ * (1 * ‖ξ‖)) := by
      apply mul_le_mul hnB _ (norm_nonneg _) (by norm_num)
      exact ((C - B).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left
          ((C.inverse.le_opNorm ξ).trans
            (mul_le_mul_of_nonneg_right hnC (norm_nonneg ξ))) (norm_nonneg _))
    _ = _ := by rw [norm_sub_rev C B]; dsimp only [C]; ring
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
private theorem lr8
    {s t X Z G R Q a b : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : a ≤ 1 / 200) (hb : b ≤ 1 / 200)
    (hscalar : |s * Q - 1| ≤ 1 / 100) (bFM : |t * Q - 1| ≤ 1 / 100)
    (hZ : Z ^ 2 ≤ X)
    (hlo : (1 - a) * s * X ≤ G) (hhi : G ≤ (1 + a) * s * X)
    (hlo' : (1 - b) * t ≤ G) (bZX : G ≤ (1 + b) * t)
    (b59 : (49 / 100 : ℝ) * X - (1 / 2 : ℝ) * Z ^ 2 ≤ R)
    (b1x : R ≤ 1 / 100) :
    (0.9 : ℝ) ≤ |Z| ∧ |Z| ≤ (1.1 : ℝ) := by
  have hX : 0 ≤ X := (sq_nonneg Z).trans hZ
  have hsq := abs_le.mp hscalar
  have htq := abs_le.mp bFM
  have hQ : 0 < Q := by
    by_contra h
    have atw := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt h)
    linarith
  have hst : (0.95 : ℝ) * s ≤ t := by
    apply (mul_le_mul_iff_left₀ hQ).mp
    nlinarith
  have hts : t ≤ (1.05 : ℝ) * s := by
    apply (mul_le_mul_iff_left₀ hQ).mp
    nlinarith
  have nW : (0.995 : ℝ) * s * X ≤ G := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hs.le hX)]
  have tW : G ≤ (1.005 : ℝ) * s * X := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hs.le hX)]
  have bRW : (0.995 : ℝ) * t ≤ G := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht.le]
  have b8Y : G ≤ (1.005 : ℝ) * t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht.le]
  have oWi : (0.9 : ℝ) ≤ X := by
    by_contra h
    have hp := mul_pos hs (sub_pos.mpr (lt_of_not_ge h))
    nlinarith
  have oWj : X ≤ (1.1 : ℝ) := by
    by_contra h
    have hp := mul_pos hs (sub_pos.mpr (lt_of_not_ge h))
    nlinarith
  constructor
  · by_contra h
    have habs : |Z| < (0.9 : ℝ) := lt_of_not_ge h
    have bZG : Z ^ 2 < (0.9 : ℝ) ^ 2 := by nlinarith [sq_abs Z, abs_nonneg Z]
    nlinarith
  · by_contra h
    have habs : (1.1 : ℝ) < |Z| := lt_of_not_ge h
    nlinarith [sq_abs Z, abs_nonneg Z]
theorem pft :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        ∀ x ∈ N.carrier ∩ N'.carrier,
          let w := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
            N'.cO (N'.dD x) (0, 1)
          let u := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x w
          (0.9 : ℝ) ≤ |u.2| ∧ |u.2| ≤ (1.1 : ℝ) := by
  obtain ⟨ε₁, hε₁, cQ, hscalar⟩ :=
    jLo.{u} (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨ε₂, hε₂, _, asQ⟩ := eQi.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hN' x hx
  let D := N.connection
  let z := N.dD x
  let z' := N'.dD x
  let w := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO z' (0, 1)
  let u := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x w
  let X := ada 0 z u u
  have hz : z ∈ N.acG := N.aa3 x hx.1
  have hz' : z' ∈ N'.acG := N'.aa3 x hx.2
  have hmap : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u = w :=
    N.c1h hx.1 w
  have cmk : N.cO z = x := N.aif hx.1
  have fhO : N'.cO z' = x := N'.aif hx.2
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
  have aMg := N'.bAA hz'.2 (0, 1)
  rw [hunit, mul_one, mul_one] at aMg
  change (1 - N'.epsilon) * N'.scale ^ 2 ≤ g.inner (N'.cO z') w w ∧
    g.inner (N'.cO z') w w ≤ (1 + N'.epsilon) * N'.scale ^ 2 at aMg
  rw [fhO] at aMg
  have cIy := asQ N D (hN.trans (min_le_right _ _)) z hz u
  rw [hmap, cmk] at cIy
  have d8L := asQ N' D (hN'.trans (min_le_right _ _)) z' hz' (0, 1)
  rw [hunit, fhO] at d8L
  have b59 : (49 / 100 : ℝ) * X - (1 / 2 : ℝ) * u.2 ^ 2 ≤ D.e4 x w w := by
    have h := (abs_le.mp cIy).1
    change -(1 / 100 * X) ≤ D.e4 x w w - 1 / 2 * (X - u.2 ^ 2) at h
    linarith
  have b1x : D.e4 x w w ≤ 1 / 100 := by
    have h := (abs_le.mp d8L).2
    change D.e4 x w w - 1 / 2 * (1 - (1 : ℝ) ^ 2) ≤ 1 / 100 * 1 at h
    norm_num at h
    exact h
  exact lr8 (sq_pos_of_pos N.iO)
    (sq_pos_of_pos N'.iO)
    ((hN.trans (min_le_left _ _)).trans cQ)
    ((hN'.trans (min_le_left _ _)).trans cQ)
    (hscalar N D (hN.trans (min_le_left _ _)) x (subset_closure hx.1))
    (hscalar N' D (hN'.trans (min_le_left _ _)) x (subset_closure hx.2))
    hZ d7.1 d7.2 aMg.1 aMg.2 b59 b1x
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem pfu (N N' : d9 g) (q : aZ)
    {s : ℝ} (hs : s ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (hx : N'.cO (q, s) ∈ N.carrier) :
    HasDerivAt (fun t : ℝ => (N.dD (N'.cO (q, t))).2)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD
        (N'.cO (q, s))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO (q, s) (0, 1))).2 s := by
  have hmap := (N'.acz.contMDiffAt
    (N'.aJf.mem_nhds
      (show (q, s) ∈ N'.acG from ⟨mem_univ _, hs⟩))).mdifferentiableAt (by simp)
  have hinv := (N.afX.contMDiffAt
    (N.rO.mem_nhds hx)).mdifferentiableAt (by simp)
  have hpair := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) q s).prodMk
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s)
  have hcomp := hinv.hasMFDerivAt.comp s (hmap.hasMFDerivAt.comp s hpair)
  have hsnd := (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))
    (N.dD (N'.cO (q, s)))).comp s hcomp
  exact hsnd.hasFDerivAt.hasDerivAt
theorem pfq :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qg M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        ∀ (q : aZ) {s : ℝ}, s ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ →
        N'.cO (q, s) ∈ N.carrier →
          (0.9 : ℝ) ≤ |deriv
            (fun t : ℝ => (N.dD (N'.cO (q, t))).2) s| ∧
          |deriv (fun t : ℝ => (N.dD (N'.cO (q, t))).2) s| ≤
            (1.1 : ℝ) := by
  obtain ⟨ε₀, hε₀, cQ, hbounds⟩ := pft.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hN' q s hs hx
  have hz : (q, s) ∈ N'.acG := ⟨mem_univ _, hs⟩
  have h := hbounds N N' hN hN' (N'.cO (q, s))
    ⟨hx, N'.acj hz⟩
  rw [N'.aib hz] at h
  rw [(N.pfu N' q hs hx).deriv]
  exact h
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem ePq (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) :
    N.scale * mvfderiv (𝓡 3) (fun y => (N.dD y).2) x
      (N.aMA x) = 1 := by
  have h := N.jB0 (N.aa3 x hx) (0, 1)
  let L : M → Qa ℝ (Fin 3) →L[ℝ] ℝ :=
    fun y => mvfderiv (𝓡 3) (fun z => (N.dD z).2) y
  let a : Qa ℝ (Fin 3) := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    N.cO (N.dD x) (0, 1)
  change L (N.cO (N.dD x)) a = 1 at h
  rw [N.aif hx] at h
  change N.scale * L x (N.scale⁻¹ • a) = 1
  rw [map_smul, smul_eq_mul, h, mul_one, mul_inv_cancel₀ N.iO.ne']
theorem ieC {η : ℝ} (hη : 0 < η) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qe M] [Qg M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB →
      ∀ x : M, x ∈ N.carrier → x ∈ N'.carrier →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        |1 - σ * N'.scale * mvfderiv (𝓡 3)
          (fun y => (N'.dD y).2) x (N.aMA x)| < η := by
  obtain ⟨oB, hpos, hcap, adh⟩ :=
    lmB.{u} (half_pos hη)
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' x hx hx'
  obtain ⟨σ, hσ, lZ⟩ := adh N N' hN hN' x hx hx'
  refine ⟨σ, hσ, ?_⟩
  let L := mvfderiv (𝓡 3) (fun y => (N'.dD y).2) x
  let w := N'.aMA x - σ • N.aMA x
  have hbound := (N'.es4 hx' w).trans_lt lZ
  have heq : N'.scale * L w = 1 - σ * N'.scale * L (N.aMA x) := by
    dsimp only [w]
    rw [map_sub, map_smul, smul_eq_mul, mul_sub]
    rw [show N'.scale * L (N'.aMA x) = 1 from
      N'.ePq hx']
    ring
  have habs : N'.scale * |L w| =
      |1 - σ * N'.scale * L (N.aMA x)| := by
    calc
      _ = |N'.scale * L w| := by rw [abs_mul, abs_of_pos N'.iO]
      _ = _ := congrArg abs heq
  have abK : Real.sqrt (1 - N'.epsilon) *
      |1 - σ * N'.scale * L (N.aMA x)| < η / 2 := by
    calc
      _ = N'.scale * Real.sqrt (1 - N'.epsilon) * |L w| := by rw [← habs]; ring
      _ < η / 2 := hbound
  have kF : (1 : ℝ) / 2 < Real.sqrt (1 - N'.epsilon) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith [N'.aiJ])
  have hmul := mul_le_mul_of_nonneg_right kF.le
    (abs_nonneg (1 - σ * N'.scale * L (N.aMA x)))
  change |1 - σ * N'.scale * L (N.aMA x)| < η
  linarith
theorem oQg :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qe M] [Qg M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB →
      ∀ x : M, x ∈ N.carrier → x ∈ N'.carrier →
        mvfderiv (𝓡 3) (fun y => (N'.dD y).2) x
          (N.aMA x) ≠ 0 ∧
        mvfderiv (𝓡 3) (fun y => (N.dD y).2) x
          (N'.aMA x) ≠ 0 := by
  obtain ⟨oB, hpos, hcap, adh⟩ :=
    ieC.{u} (η := 1 / 2) (by norm_num)
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' x hx hx'
  constructor
  · obtain ⟨σ, _, h⟩ := adh N N' hN hN' x hx hx'
    intro hz
    norm_num [hz] at h
  · obtain ⟨σ, _, h⟩ := adh N' N hN' hN x hx' hx
    intro hz
    norm_num [hz] at h
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
variable {F : uO.{u}} {t epsilon : ℝ}
  (S : zS F t epsilon)
  (H : btv (C := F.slice t)
    (U := ak9 S) (J := bfO)
    (a7Y S) (zS.bqX S))
theorem zS.jCQ :
    S.scale⁻¹ ^ 2 * S.scale ^ 2 = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ S.iO.ne', one_pow]
theorem zS.fOG :
    (1 / 8 : ℝ) ≤ (S.scale⁻¹ ^ 2 * S.scale ^ 2) / 4 := by
  rw [zS.jCQ S]
  norm_num
theorem zS.oS6
    (Q : ℝ) (hQ : 0 < Q) (hunit : Q * S.scale ^ 2 = 1)
    (tau : ℝ) (kB : 0 < tau) (ko : tau ≤ Q * S.scale ^ 2 / 4) (s : ℝ) :
    (zS.bye S H Q hQ tau kB ko).metric s =
      (zS.aRk S H).metric s := by
  have hinner : ∀ (x : ak9 S) (v w : Qf (𝓡 3) x),
      ((zS.bye S H Q hQ tau kB ko).metric s).inner
        x v w = ((zS.aRk S H).metric s).inner x v w := by
    intro x v w
    simpa only [hunit, div_one, one_mul] using
      zS.loJ S H Q hQ tau kB ko s x v w
  cases h₁ : (zS.bye S H Q hQ tau kB ko).metric s
  cases h₂ : (zS.aRk S H).metric s
  rw [h₁, h₂] at hinner
  simp only [Bundle.ContMDiffRiemannianMetric.mk.injEq]
  funext x
  exact ContinuousLinearMap.ext (fun v => ContinuousLinearMap.ext (hinner x v))
theorem zS.oS7
    (Q : ℝ) (hQ : 0 < Q) (hunit : Q * S.scale ^ 2 = 1)
    (tau : ℝ) (kB : 0 < tau) (ko : tau ≤ Q * S.scale ^ 2 / 4)
    (s : ℝ) (x : ak9 S) :
    (∀ v w y z : Qf (𝓡 3) x,
      ((zS.bye S H Q hQ tau kB ko).connection s).jW
        x v w y z =
      ((zS.aRk S H).connection s).jW x v w y z) ∧
    ((zS.bye S H Q hQ tau kB ko).connection s).iQ
      x =
      ((zS.aRk S H).connection s).iQ x := by
  have heq := zS.oS6
    S H Q hQ hunit tau kB ko s
  have d7 : ∀ y ∈ (univ : Set (ak9 S)),
      ∀ v w : Qf (𝓡 3) y,
      ((zS.bye S H Q hQ tau kB ko).metric s).inner y v w =
        ((zS.aRk S H).metric s).inner (id y)
          (mfderiv (𝓡 3) (𝓡 3) id y v) (mfderiv (𝓡 3) (𝓡 3) id y w) := by
    intro y _ v w
    simpa only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq] using
      congrArg (fun g : RiemannianMetric 3 (ak9 S) => g.inner y v w) heq
  constructor
  · intro v w y z
    simpa only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq] using
      ((zS.bye
        S H Q hQ tau kB ko).connection s).bdj
          ((zS.aRk S H).connection s)
          isOpen_univ contMDiff_id.contMDiffOn d7 (mem_univ x) v w y z
  · exact ((zS.bye
      S H Q hQ tau kB ko).connection s).bj7
        ((zS.aRk S H).connection s)
        isOpen_univ contMDiff_id.contMDiffOn d7 (mem_univ x)
@[simp] theorem zS.ae2R (s : ℝ) :
    (zS.cgt S H).metric s =
      (zS.aRk S H).metric s := rfl
@[simp] theorem zS.ae2S (s : ℝ) :
    (zS.cgt S H).connection s =
      (zS.aRk S H).connection s := rfl
def zS.jCR
    (s : ℝ) (hs : s ∈ Icc (-(1 / 8 : ℝ)) 0) (x : ak9 S) : F.point :=
  zS.fhf S (S.scale⁻¹ ^ 2) S.alC.iO
    (1 / 8) (zS.fOG S) s hs x
theorem zS.vgU
    (s : ℝ) (hs : s ∈ Icc (-(1 / 8 : ℝ)) 0) (x : ak9 S) :
    (zS.jCR S s hs x).1 ∈ F.interval :=
  zS.oSM S (S.scale⁻¹ ^ 2)
    S.alC.iO (1 / 8) (zS.fOG S)
    s hs x
def zS.fhg
    (s : ℝ) (hs : s ∈ Icc (-(1 / 8 : ℝ)) 0) (x : ak9 S) : ℝ :=
  let p := zS.jCR S s hs x
  (F.connection p.1).agn p.2 / (S.scale⁻¹ ^ 2)
theorem zS.vgV
    (s : ℝ) (hs : s ∈ Icc (-(1 / 8 : ℝ)) 0) (x : ak9 S) :
    0 ≤ zS.fhg S s hs x :=
  div_nonneg (le_max_right _ _) S.alC.iO.le
theorem zS.vgW
    (P : kD.{u})
    (s : ℝ) (hs : s ∈ Icc (-(1 / 8 : ℝ)) 0) (x : ak9 S)
    (v w : Qf (𝓡 3) x) :
    -zS.fhg S s hs x *
        M04.aj1 ((zS.aRk S H).metric s) x v w ≤
      ((zS.aRk S H).connection s).jW x v w v w := by
  have d7 := zS.oS6
    S H (S.scale⁻¹ ^ 2) S.alC.iO
    (zS.jCQ S) (1 / 8) (by norm_num)
    (zS.fOG S) s
  have acN := congrArg
    (fun g : RiemannianMetric 3 (ak9 S) => M04.aj1 g x v w) d7
  have bb3 := (zS.oS7
    S H (S.scale⁻¹ ^ 2) S.alC.iO
    (zS.jCQ S) (1 / 8) (by norm_num)
    (zS.fOG S) s x).1 v w v w
  have h := zS.oSO
    S H (S.scale⁻¹ ^ 2) S.alC.iO P (1 / 8) (by norm_num)
    (zS.fOG S) s hs x v w
  rw [acN, bb3] at h
  exact h
theorem zS.vgw
    (P : kD.{u})
    (s : ℝ) (hs : s ∈ Icc (-(1 / 8 : ℝ)) 0) (x : ak9 S)
    (v w : Qf (𝓡 3) x) :
    -zS.fhg S s hs x *
        M04.aj1 ((zS.cgt S H).metric s) x v w ≤
      ((zS.cgt S H).connection s).jW x v w v w :=
  zS.vgW S H P s hs x v w
theorem zS.vgX
    (P : kD.{u})
    (s : ℝ) (hs : s ∈ Icc (-(1 / 8 : ℝ)) 0) (x : ak9 S) {K : ℝ}
    (kq : ((zS.cgt S H).connection s).iQ
      x ≤ K) :
    F.scalar (zS.jCR S s hs x) ≤
      (9 * K) * (S.scale⁻¹ ^ 2) := by
  have hnorm := (zS.oS7
    S H (S.scale⁻¹ ^ 2) S.alC.iO
    (zS.jCQ S) (1 / 8) (by norm_num)
    (zS.fOG S) s x).2
  exact zS.oSP
    S H (S.scale⁻¹ ^ 2) S.alC.iO P (1 / 8) (by norm_num)
    (zS.fOG S) s hs x (hnorm.trans_le kq)
theorem zS.vgY
    (P : kD.{u}) (ab5 : dnj F)
    {K eta : ℝ} (hK : 0 ≤ K) (jh : 0 < eta)
    (abo : Real.exp (3 + (9 * K + 1) / (2 * eta)) / eta ≤ S.scale⁻¹ ^ 2)
    (s : ℝ) (hs : s ∈ Icc (-(1 / 8 : ℝ)) 0) (x : ak9 S)
    (kq : ((zS.cgt S H).connection s).iQ
      x ≤ K) :
    zS.fhg S s hs x < eta := by
  let p := zS.jCR S s hs x
  change (F.connection p.1).agn p.2 / (S.scale⁻¹ ^ 2) < eta
  apply (div_lt_iff₀ S.alC.iO).mpr
  exact ab5.vfM jh (by positivity) abo
    (zS.vgU S s hs x) p.2
    (zS.vgX
      S H P s hs x kq)
theorem vgZ
    (P : kD.{u}) {epsilon : ℝ}
    (F : ℕ → uO.{u}) (t : ℕ → ℝ)
    (S : ∀ i, zS (F i) (t i) epsilon)
    (H : ∀ i, btv (C := (F i).slice (t i))
      (U := ak9 (S i)) (J := bfO)
      (a7Y (S i)) (zS.bqX (S i)))
    (ab5 : ∀ i, dnj (F i))
    {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ i s, s ∈ Icc (-(1 / 8 : ℝ)) 0 → ∀ x : ak9 (S i),
      ((zS.cgt (S i) (H i)).connection s).iQ
        x ≤ K)
    (hQ : Tendsto (fun i => (S i).scale⁻¹ ^ 2) atTop atTop)
    {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ i in atTop, ∀ s (hs : s ∈ Icc (-(1 / 8 : ℝ)) 0),
      ∀ x : ak9 (S i),
        zS.fhg (S i) s hs x < eta := by
  filter_upwards [hQ.eventually_ge_atTop
    (Real.exp (3 + (9 * K + 1) / (2 * eta)) / eta)] with i hi
  intro s hs x
  exact zS.vgY
    (S i) (H i) P (ab5 i) hK jh hi s hs x (kq i s hs x)
theorem vgv
    (P : kD.{u}) {epsilon : ℝ}
    (F : ℕ → uO.{u}) (t : ℕ → ℝ)
    (S : ∀ i, zS (F i) (t i) epsilon)
    (H : ∀ i, btv (C := (F i).slice (t i))
      (U := ak9 (S i)) (J := bfO)
      (a7Y (S i)) (zS.bqX (S i)))
    (ab5 : ∀ i, dnj (F i))
    {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ i s, s ∈ Icc (-(1 / 8 : ℝ)) 0 → ∀ x : ak9 (S i),
      ((zS.cgt (S i) (H i)).connection s).iQ
        x ≤ K)
    (hQ : Tendsto (fun i => (S i).scale⁻¹ ^ 2) atTop atTop)
    (s : ℕ → ℝ) (hs : ∀ i, s i ∈ Icc (-(1 / 8 : ℝ)) 0)
    (x : ∀ i, ak9 (S i)) :
    Tendsto (fun i => zS.fhg
      (S i) (s i) (hs i) (x i)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans_le
      (zS.vgV (S i) (s i) (hs i) (x i))
  · intro eta jh
    exact (vgZ
      P F t S H ab5 hK kq hQ jh).mono fun i hi => hi (s i) (hs i) (x i)
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem oWa :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qg M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (N N' : d9 g),
        N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        ∀ {a : ℝ}, a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ →
        (∀ q : aZ, N'.cO (q, a) ∈ N.carrier) →
        ∃ e : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞,
          ∀ q : aZ,
            e q = (N.dD (N'.cO (q, a))).1 := by
  obtain ⟨ε₁, hε₁, cQ, hscalar⟩ :=
    lr9.{u} (α := 1 / 2) (by norm_num)
  obtain ⟨ε₂, hε₂, _, asQ⟩ := eQi.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hε hε' a ha hmem
  let f : aZ → aZ :=
    fun q => (N.dD (N'.cO (q, a))).1
  have jg : N'.scale ≤ 2 * N.scale := by
    let q : aZ := Classical.choice inferInstance
    let x := N'.cO (q, a)
    have hx : x ∈ N.carrier := hmem q
    have hx' : x ∈ N'.carrier := N'.acj ⟨mem_univ _, ha⟩
    have hl := (abs_le.mp (hscalar N N.connection
      (hε.trans (min_le_left _ _)) x (subset_closure hx))).1
    have hu := (abs_le.mp (hscalar N' N.connection
      (hε'.trans (min_le_left _ _)) x (subset_closure hx'))).2
    have hl' : (1 / 2 : ℝ) ≤ N.scale ^ 2 * N.connection.aF x := by
      linarith
    have hu' : N'.scale ^ 2 * N.connection.aF x ≤ (3 / 2 : ℝ) := by
      linarith
    have hcomp : N'.scale ^ 2 ≤ 3 * N.scale ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_left hl' (sq_nonneg N'.scale)
      have h₂ := mul_le_mul_of_nonneg_left hu' (sq_nonneg N.scale)
      nlinarith
    apply (sq_le_sq₀ N'.iO.le (mul_nonneg zero_le_two N.iO.le)).mp
    nlinarith [sq_nonneg N.scale]
  have hf : Qr (𝓡 2) (𝓡 2) ∞ f := by
    have hc : Qr (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : aZ => N.dD (N'.cO (q, a))) := by
      intro q
      exact (N.afX.contMDiffAt
        (N.rO.mem_nhds (hmem q))).comp q (N'.dRR ha q)
    exact contMDiff_fst.comp hc
  have hlocal : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f := by
    apply Poincare.cd8 hf
    intro q
    exact N.igP N.connection N' ha q
      (hmem q) jg
      (asQ N N.connection (hε.trans (min_le_right _ _)))
      (asQ N' N.connection (hε'.trans (min_le_right _ _)))
  let : SimplyConnectedSpace aZ := Poincare.Topology.dbA 0
  let : LocallyPathConnectedSpace aZ :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 2)) aZ
  have hcover := isLocalHomeomorph_iff_isCoveringMap.mp hlocal.isLocalHomeomorph
  have hbij := Poincare.Topology.d2q hcover
  exact ⟨hlocal.diffeomorphOfBijective hbij, fun _ => rfl⟩
end PoincareMT.d9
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
theorem fh2 (E : acB G T x)
    {Z : G.Horizontal x} {b : ℝ} (hb : 0 < b) (hZ : (Z, b) ∈ E.domain)
    (ajQ : caV G T (b ^ 2) x E Z) :
    ajV (E.path Z b hZ hb) := by
  unfold caV at ajQ
  rw [Real.sqrt_sq hb.le] at ajQ
  obtain ⟨_, q, aak, hmin, _⟩ := ajQ
  apply (lwQ (E.path Z b hZ hb) q ?_).mpr hmin
  intro t ht
  exact (E.cH8 Z b hZ hb t (Ioo_subset_Icc_self ht)).trans
    (aak (Ioo_subset_Icc_self ht)).symm
theorem lwN
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {τ₀ τ : ℝ} {Z : G.Horizontal x}
    (hτ : 0 < τ) (hlt : τ < τ₀) (aBd : c1m G T τ₀ x E Z) :
    c1m G T τ x E Z := by
  obtain ⟨hZ₀, _, U, hU, hZU, ajQ⟩ := aBd
  have hτ₀ : 0 < τ₀ := hτ.trans hlt
  have hZ : (Z, Real.sqrt τ) ∈ E.domain :=
    (E.bIZ Z).out (E.bkW Z) hZ₀
      ⟨Real.sqrt_nonneg τ, Real.sqrt_le_sqrt hlt.le⟩
  have hc : Real.sqrt τ ∈ Ioo 0 (Real.sqrt τ₀) :=
    ⟨Real.sqrt_pos.mpr hτ, Real.sqrt_lt_sqrt hτ.le hlt⟩
  have kL : caV G T ((Real.sqrt τ₀) ^ 2) x E Z := by
    simpa only [Real.sq_sqrt hτ₀.le] using ajQ Z hZU
  have hmin := fh2 E (Real.sqrt_pos.mpr hτ₀) hZ₀ kL
  refine ⟨hZ, vGx v8 jo j5 E Z hZ₀ hc hmin hZ,
    U, hU, hZU, ?_⟩
  intro W hW
  exact oXS jo v8 j5 E hτ hlt (ajQ W hW)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vxg
    (j5 : aaM.{u} n) (q : G.Point)
    (B : LinearMap.BilinForm ℝ (G.Horizontal q)) (c : ℝ)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal q))
    (heq : ∀ i j, arB G.wC q (b i) (b j) + B (b i) (b j) =
      G.e9.q8.inner q (b i) (b j) / c)
    (v w : G.Horizontal q) :
    arB G.wC q v w + B v w =
      G.e9.q8.inner q v w / c := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  obtain ⟨A, hA⟩ := H.e4_tensor.1 q
  let C := fck A ![]
  have hC (u z : G.Horizontal q) : C u z = arB G.wC q u z := by
    change A (Fin.cons u (Fin.cons z ![])) = _
    rw [show Fin.cons u (Fin.cons z ![]) = ![u, z] by
      funext i
      fin_cases i <;> rfl]
    exact (hA ![u, z]).symm
  let M : LinearMap.BilinForm ℝ (G.Horizontal q) :=
    (ContinuousLinearMap.coeLM ℝ).comp (G.e9.q8.inner q).toLinearMap
  have hM (u z : G.Horizontal q) : M u z = G.e9.q8.inner q u z := rfl
  have cmr : C + B = c⁻¹ • M := by
    apply LinearMap.BilinForm.ext_basis b
    intro i j
    change C (b i) (b j) + B (b i) (b j) = c⁻¹ * M (b i) (b j)
    rw [hC]
    exact (heq i j).trans (by rw [hM]; ring)
  have hvalue := congrArg (fun F : LinearMap.BilinForm ℝ (G.Horizontal q) => F v w) cmr
  change C v w + B v w = c⁻¹ * M v w at hvalue
  rw [hC] at hvalue
  exact hvalue.trans (by rw [hM]; ring)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
  (v8 : ao8.{0} n)
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
include v8 in
theorem vIo {T τ : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (Z : G.Horizontal x) :
    c1m G T τ x E Z ↔
      c1m (atR j5 acC G Q hQ a)
        (afw Q a T) (Q * τ) x E'
          (aX8 G.e9 Q hQ a x Z) := by
  let A := aX8 G.e9 Q hQ a x
  have hdom : (Z, Real.sqrt τ) ∈ E.domain ↔ (A Z, Real.sqrt (Q * τ)) ∈ E'.domain := by
    simpa only [Real.sqrt_mul hQ.le] using
      lxb v8 j5 acC G Q hQ a E E' Z (Real.sqrt τ)
  have hbij (hs : (Z, Real.sqrt τ) ∈ E.domain)
      (hs' : (A Z, Real.sqrt (Q * τ)) ∈ E'.domain) :
      Function.Bijective (E'.differential (A Z) (Real.sqrt (Q * τ)) hs') ↔
        Function.Bijective (E.differential Z (Real.sqrt τ) hs) := by
    revert hs'
    rw [Real.sqrt_mul hQ.le]
    intro hs'
    exact vIb v8 j5 acC G Q hQ a E E'
      Z (Real.sqrt τ) hs hs'
  constructor
  · rintro ⟨hs, hb, U, hU, hZ, ajQ⟩
    refine ⟨hdom.mp hs, (hbij hs (hdom.mp hs)).mpr hb,
      A.symm ⁻¹' U, hU.preimage A.symm.continuous, ?_, ?_⟩
    · simpa only [mem_preimage, A, ContinuousLinearEquiv.symm_apply_apply] using hZ
    · intro W hW
      have h := (o1m v8 j5 acC G Q hQ a E E'
        (A.symm W)).mp (ajQ _ hW)
      simpa only [A, ContinuousLinearEquiv.apply_symm_apply] using h
  · rintro ⟨hs', hb, U, hU, hZ, ajQ⟩
    refine ⟨hdom.mpr hs', (hbij (hdom.mpr hs') hs').mp hb,
      A ⁻¹' U, hU.preimage A.continuous, hZ, ?_⟩
    intro W hW
    exact (o1m v8 j5 acC G Q hQ a E E' W).mpr
      (ajQ _ hW)
noncomputable def o1h {T τ : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (H : alT G T τ x E) :
    alT (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ) x E' := by
  let q₀ := H.ahe 0
  let q₀' : ((atR j5 acC G Q hQ a).slices
      (afw Q a T - Q * τ)).Point := ⟨q₀.val, by
    change afw Q a (G.e9.rW q₀.val) = afw Q a T - Q * τ
    rw [q₀.property]
    unfold afw
    ring⟩
  exact jF7 E' (mul_pos hQ H.ai5) q₀'
include v8 in
theorem gAA {T τ : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (H : alT G T τ x E)
    (H' : alT (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ) x E') (Z : G.Horizontal x) :
    Z ∈ H.carrier ↔ aX8 G.e9 Q hQ a x Z ∈ H'.carrier := by
  rw [H.bAB, H'.bAB]
  exact vIo v8 j5 acC G Q hQ a E E' Z
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter PoincareMT
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace Poincare.air.alU.ar7
variable {X : Type*} [Qy X] {p : X} {mK : ap7 p} {n : ℕ}
def dcD (d : ar7 mK n) (c : ℝ)
    (z : ℝ × avh n) : avh n :=
  d.bAS z.2 (z.1 / c - 1)
theorem lH5 (d : ar7 mK n)
    {c : ℝ} (hc : 0 < c) {x : avh n} (hx : x ∈ d.ajB.source) :
    d.dcD c (c, x) = x := by
  simp only [dcD, div_self hc.ne', sub_self, d.io9 hx]
theorem pjx (d : ar7 mK n)
    {c : ℝ} (hc : 0 < c) {x : avh n} (hx : x ∈ d.ajB.source) :
    ContDiffAt ℝ ∞ (d.dcD c) (c, x) := by
  have h := d.lId hx
  have hh : ContDiffAt ℝ ∞ (fun z : ℝ × avh n => d.bAS z.2 z.1)
      (c / c - 1, x) := by simpa only [div_self hc.ne', sub_self] using h
  exact ContDiffAt.comp (f := fun z : ℝ × avh n => (z.1 / c - 1, z.2))
    (g := fun z : ℝ × avh n => d.bAS z.2 z.1) (c, x) hh
    ((contDiffAt_fst.div_const c).sub contDiffAt_const |>.prodMk contDiffAt_snd)
theorem pjy (d : ar7 mK n)
    {c : ℝ} (hc : 0 < c) {x : avh n} (hx : x ∈ d.ajB.source)
    (a : ℝ) (v : avh n) :
    let V : avh n := d.connection.gradient d.potential x
    fderiv ℝ (d.dcD c) (c, x) (a, v) = (a / c) • V + v := by
  dsimp only
  let A := fun z : ℝ × avh n => (z.1 / c - 1, z.2)
  have hA : HasFDerivAt A
      ((c⁻¹ • ContinuousLinearMap.fst ℝ ℝ (avh n)).prod
        (ContinuousLinearMap.snd ℝ ℝ (avh n))) (c, x) := by
    have hfst : HasFDerivAt (fun z : ℝ × avh n => c⁻¹ * z.1 - 1)
        (c⁻¹ • ContinuousLinearMap.fst ℝ ℝ (avh n)) (c, x) :=
      (hasFDerivAt_fst.const_mul c⁻¹).sub_const 1
    have hsnd : HasFDerivAt (Prod.snd : ℝ × avh n → avh n)
        (ContinuousLinearMap.snd ℝ ℝ (avh n)) (c, x) := hasFDerivAt_snd
    convert! hfst.prodMk hsnd using 1
    ext z <;> simp only [A, div_eq_mul_inv, mul_comm]
  have hO := ((d.lId hx).differentiableAt (by simp)).hasFDerivAt
  have czs : A (c, x) = (0, x) := by simp only [A, div_self hc.ne', sub_self]
  have hO' : HasFDerivAt (fun z : ℝ × avh n => d.bAS z.2 z.1)
      (fderiv ℝ (fun z : ℝ × avh n => d.bAS z.2 z.1) (0, x)) (A (c, x)) := by
    rw [czs]
    exact hO
  have hh := congrArg (fun B : (ℝ × avh n) →L[ℝ] avh n => B (a, v))
    (hO'.comp (c, x) hA).fderiv
  change fderiv ℝ (d.dcD c) (c, x) (a, v) = _ at hh
  rw [hh]
  change fderiv ℝ (fun z : ℝ × avh n => d.bAS z.2 z.1) (0, x)
    (c⁻¹ * a, v) = _
  rw [mul_comm, ← div_eq_mul_inv]
  exact d.wr7 hx (a / c) v
theorem wr8
    (d : ar7 mK n) (c : ℝ≥0) (hc : 0 < c)
    {x : avh n} (hx : x ∈ d.ajB.source) (oW : d.potential x = 1 / 2)
    (a b : ℝ) (v w : avh n)
    (hv : fderiv ℝ d.potential x v = 0) (hw : fderiv ℝ d.potential x w = 0) :
    (d.dilate c hc).metric.inner x
      (fderiv ℝ (d.dcD c) ((c : ℝ), x) (a, v))
      (fderiv ℝ (d.dcD c) ((c : ℝ), x) (b, w)) =
        a * b + (c : ℝ) ^ 2 * d.metric.inner x v w := by
  have hc' : 0 < (c : ℝ) := hc
  have oR : d.metric.inner x (d.connection.gradient d.potential x)
      (d.connection.gradient d.potential x) = 1 := by
    have hh := d.fTK x hx
    rw [oW] at hh
    norm_num only [mul_one_div_cancel] at hh
    exact hh
  have horth (u : avh n) (hu : fderiv ℝ d.potential x u = 0) :
      d.metric.inner x (d.connection.gradient d.potential x) u = 0 := by
    rw [d.connection.aha]
    simp only [mvfderiv, mfderiv_eq_fderiv]
    exact hu
  rw [d.lH9, d.pjy hc' hx, d.pjy hc' hx]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  rw [oR, horth w hw, d.metric.symm x v (d.connection.gradient d.potential x), horth v hv]
  field_simp
  ring
theorem wr9
    (d : ar7 mK n) (c : ℝ≥0) (hc : 0 < c)
    (z : d.Level) (a b : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    letI : Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
    let ι := aai d.potential d.source (1 / 2)
    (d.dilate c hc).metric.inner (ι z)
      (fderiv ℝ (d.dcD c) ((c : ℝ), ι z) (a, mfderiv (𝓡 n) (𝓡 (n + 1)) ι z v))
      (fderiv ℝ (d.dcD c) ((c : ℝ), ι z) (b, mfderiv (𝓡 n) (𝓡 (n + 1)) ι z w)) =
        a * b + (c : ℝ) ^ 2 *
          (RiemannianMetric.arI d.smooth d.source d.regular (1 / 2) d.metric).inner z v w := by
  let : Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  dsimp only
  have hker (u : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ d.potential (aai d.potential d.source (1 / 2) z)
        (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai d.potential d.source (1 / 2)) z u) = 0 := by
    have hmem := LinearMap.mem_range_self
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai d.potential d.source (1 / 2)) z).toLinearMap u
    rw [e8w d.smooth d.source d.regular n (1 / 2) z] at hmem
    change mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) d.potential
      (aai d.potential d.source (1 / 2) z)
        (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai d.potential d.source (1 / 2)) z u) = 0 at hmem
    rw [mfderiv_eq_fderiv] at hmem
    exact hmem
  exact d.wr8 c hc z.1.2 z.2 a b _ _ (hker v) (hker w)
def bv4 (d : ar7 mK n) (c : ℝ)
    (q : ℝ × d.Level) : avh n :=
  d.dcD c (q.1, aai d.potential d.source (1 / 2) q.2)
theorem pjp (d : ar7 mK n)
    {c : ℝ} (hc : 0 < c) (z : d.Level) :
    Qz (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ (d.bv4 c) (c, z) := by
  let : Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hι : Qr (𝓡 n) (𝓡 (n + 1)) ∞ (aai d.potential d.source (1 / 2)) :=
    aTb d.smooth d.source d.regular n (1 / 2)
  have aae : Qz (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, ℝ × avh n) ∞
      (fun q : ℝ × d.Level => (q.1, aai d.potential d.source (1 / 2) q.2)) (c, z) :=
    contMDiffAt_fst.prodMk_space (ContMDiffAt.comp
      (f := (Prod.snd : ℝ × d.Level → d.Level))
      (g := aai d.potential d.source (1 / 2)) (c, z) (hι z) contMDiffAt_snd)
  have ads := contMDiffAt_iff_contDiffAt.mpr (d.pjx hc z.1.2)
  exact ads.comp (c, z) aae
theorem pjz (d : ar7 mK n)
    {c : ℝ} (hc : 0 < c) (z : d.Level) (a : ℝ) (v : Qa ℝ (Fin n)) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (d.bv4 c) (c, z) (a, v) =
      fderiv ℝ (d.dcD c) (c, aai d.potential d.source (1 / 2) z)
        (a, mfderiv (𝓡 n) (𝓡 (n + 1)) (aai d.potential d.source (1 / 2)) z v) := by
  let : Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let ι := aai d.potential d.source (1 / 2)
  have hι : Qw (𝓡 n) (𝓡 (n + 1)) ι z :=
    (aTb d.smooth d.source d.regular n (1 / 2) z).mdifferentiableAt (by simp)
  have aae : Qw (𝓘(ℝ, ℝ).prod (𝓡 n))
      (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (Prod.map id ι) (c, z) :=
    mdifferentiableAt_id.prodMap hι
  have hr : Qw (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1))
      (d.dcD c) (c, ι z) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contMDiffAt_iff_contDiffAt.mpr
      (d.pjx hc z.1.2)).mdifferentiableAt (by simp)
  have hderiv := mfderiv_comp (c, z) hr aae
  rw [mfderiv_prodMap mdifferentiableAt_id hι, mfderiv_id] at hderiv
  have hh := congrArg (fun A => A (a, v)) hderiv
  change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (d.bv4 c) (c, z) (a, v) =
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) (d.dcD c) (c, ι z)
      (a, mfderiv (𝓡 n) (𝓡 (n + 1)) ι z v) at hh
  have wsa : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1))
      (d.dcD c) (c, ι z) = fderiv ℝ (d.dcD c) (c, ι z) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  erw [wsa] at hh
  exact hh
theorem pjq (d : ar7 mK n)
    (c : ℝ≥0) (hc : 0 < c) (z : d.Level) (a b : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    letI : Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
    (d.dilate c hc).metric.inner (d.bv4 c ((c : ℝ), z))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (d.bv4 c) ((c : ℝ), z) (a, v))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (d.bv4 c) ((c : ℝ), z) (b, w)) =
        a * b + (c : ℝ) ^ 2 *
          (RiemannianMetric.arI d.smooth d.source d.regular (1 / 2) d.metric).inner z v w := by
  let : Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcenter : d.bv4 c ((c : ℝ), z) = aai d.potential d.source (1 / 2) z :=
    d.lH5 hc z.1.2
  erw [d.pjz hc, d.pjz hc]
  erw [hcenter]
  exact d.wr9 c hc z a b v w
theorem wr3 (d : ar7 mK n)
    (c : ℝ≥0) (hc : 0 < c) (z : d.Level) :
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (d.bv4 c) ((c : ℝ), z)).IsInvertible := by
  let : Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let g := RiemannianMetric.arI d.smooth d.source d.regular (1 / 2) d.metric
  let A : (ℝ × Qa ℝ (Fin n)) →L[ℝ] avh n :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (d.bv4 c) ((c : ℝ), z)
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a, v⟩ hav
    have hnorm := d.pjq c hc z a a v v
    change (d.dilate c hc).metric.inner (d.bv4 c ((c : ℝ), z))
      (A (a, v)) (A (a, v)) = a * a + (c : ℝ) ^ 2 * g.inner z v v at hnorm
    erw [hav] at hnorm
    simp only [map_zero] at hnorm
    have hnonneg : 0 ≤ g.inner z v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (g.pos z v hv).le
    have hv : v = 0 := by
      by_contra hne
      have hp := mul_pos (show 0 < (c : ℝ) ^ 2 by positivity) (g.pos z v hne)
      nlinarith [sq_nonneg a]
    have ha : a = 0 := by
      rw [hv] at hnorm
      simp only [map_zero, mul_zero, add_zero] at hnorm
      nlinarith [sq_nonneg a]
    simp [ha, hv]
  have hdim : Module.finrank ℝ (ℝ × Qa ℝ (Fin n)) =
      Module.finrank ℝ (avh n) := by
    simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, Nat.add_comm]
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩
end Poincare.air.alU.ar7
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory TopologicalSpace PoincareMT Manifold IsManifold
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace Poincare.air.alU
variable {X : Type*} [Qy X] {p : X} {hc : ap7 p} {n : ℕ}
variable (hne : Nonempty (aLt p hc))
  (hcover : ∀ z : at4 p hc,
    ∃ (d : ar7 hc n) (x : d.Level), (d.aRo x).1 = z)
theorem ar7.ws4
    (d : ar7 hc n) :
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ∀ x ∈ (d.a74 hne).target, ∀ v w,
      d.metric.inner x v w = (bXD hne hcover).inner
        ((d.a74 hne).symm x)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (d.a74 hne).symm x v)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (d.a74 hne).symm x w) := by
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  intro x hx v w
  let y : d.source := ⟨x, by
    change x ∈ d.ajB.source
    rwa [d.eSP hne] at hx⟩
  have hmax : d.a74 hne ∈ maximalAtlas (𝓡 (n + 1)) ∞
      (aLt p hc) := subset_maximalAtlas ⟨d, rfl⟩
  have hdiff := ((contMDiffOn_symm_of_mem_maximalAtlas hmax).contMDiffAt
    ((d.a74 hne).open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hfun : (fun z : d.source => (d.a74 hne).symm z) = d.bmY := by
    funext z
    exact (d.ipb hne z).symm
  have hderiv := djr d.source (d.a74 hne).symm
    (x := y) hdiff
  rw [hfun] at hderiv
  have hm := jMg hne hcover d y v w
  rw [d.ipb hne y, hderiv] at hm
  exact hm
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
open Poincare.air.alU
end PoincareMT.RiemannianMetric
universe u
namespace PoincareMT.bY
open Poincare.air.alU
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter PoincareMT Manifold IsManifold VectorField
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology Bundle
namespace Poincare.air.alU
variable {X : Type*} [Qy X] {p : X} (hc : ap7 p)
def c2h (a : aLt p hc) : ℝ :=
  (alk hc a.1 : ℝ) ^ 2 / 2
variable {hc} {n : ℕ}
@[simp] theorem ar7.lIt
    (d : ar7 hc n) (x : d.source) :
    c2h hc (d.bmY x) = d.potential x :=
  d.radial x x.property
theorem ar7.ws7
    (d : ar7 hc n) (x : d.source)
    (v w : Qf (𝓡 (n + 1)) x) :
    d.c0Z.abj.k8 (fun y : d.source => d.potential y) x v w =
      d.c0Z.inner x v w := by
  have he := Poincare.auM (𝓡 (n + 1)) d.source
  have hid (y : d.source) : mfderiv (𝓡 (n + 1)) (𝓡 (n + 1))
      (Subtype.val : d.source → avh n) y =
        ContinuousLinearMap.id ℝ (avh n) := a6g d.source y
  have hh := d.c0Z.abj.cx3 d.connection
    (he.contMDiff x)
    (Eventually.of_forall (fun y => by
      rw [hid y]
      exact ⟨ContinuousLinearEquiv.refl ℝ (avh n), rfl⟩))
    (Eventually.of_forall (fun y a b => by
      simp only [d.fTO, bVA]))
    (d.smooth x) v w
  simpa only [Function.comp_def, bVA,
    d.k8 x x.property, d.fTO] using hh
theorem ar7.ws8
    (d : ar7 hc n) (x : d.source) :
    d.c0Z.abj.aiZ (fun y : d.source => d.potential y) x =
      2 * d.potential x := by
  have he := Poincare.auM (𝓡 (n + 1)) d.source
  have hid : mfderiv (𝓡 (n + 1)) (𝓡 (n + 1))
      (Subtype.val : d.source → avh n) x =
        ContinuousLinearMap.id ℝ (avh n) := a6g d.source x
  have hinv : (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1))
      (Subtype.val : d.source → avh n) x).IsInvertible := by
    rw [hid]
    exact ⟨ContinuousLinearEquiv.refl ℝ (avh n), rfl⟩
  have hg := d.c0Z.abj.cX1 d.connection
    (he.mdifferentiable (by simp) x) (d.smooth.mdifferentiable (by simp) x) hinv
    (fun a b => by simp only [d.fTO, bVA])
  have oR : d.c0Z.abj.gradient (fun y : d.source => d.potential y) x =
      d.connection.gradient d.potential x := by
    have hpush := congrArg (fun v => mfderiv (𝓡 (n + 1)) (𝓡 (n + 1))
      (Subtype.val : d.source → avh n) x v) hg
    simpa only [Function.comp_def, mpullback, hinv.self_apply_inverse,
      bVA] using hpush
  simpa only [aO.aiZ, oR, d.fTO] using d.fTK x x.property
variable (hne : Nonempty (aLt p hc))
  (hcover : ∀ z : at4 p hc,
    ∃ (d : ar7 hc n) (x : d.Level), (d.aRo x).1 = z)
theorem lIu :
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (c2h hc) := by
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  intro a
  obtain ⟨d, ha⟩ := iph hc n hne hcover a
  have hmax : d.a74 hne ∈ maximalAtlas (𝓡 (n + 1)) ∞
      (aLt p hc) := subset_maximalAtlas ⟨d, rfl⟩
  have hs := (d.smooth (d.a74 hne a)).comp a
    (contMDiffAt_of_mem_maximalAtlas hmax ha)
  apply hs.congr_of_eventuallyEq
  filter_upwards [(d.a74 hne).open_source.mem_nhds ha] with b hb
  change (alk hc b.1 : ℝ) ^ 2 / 2 =
    d.potential (d.ajB.symm b.1)
  have hb' : b.1 ∈ d.ajB.target := by
    simpa only [d.pjY, mem_ofPred_eq] using hb
  have hr := d.radial _ (d.ajB.map_target hb')
  rwa [d.ajB.right_inv hb'] at hr
include hcover in
private theorem pj1 (a : aLt p hc) :
    ∃ (d : ar7 hc n) (x : d.source), d.bmY x = a := by
  obtain ⟨d, x, hx, hvalue, _⟩ := lIi hc hcover a
  exact ⟨d.dilate (alk hc a.1) a.property, ⟨x, hx⟩, Subtype.ext hvalue⟩
theorem ws9 :
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ∀ (a : aLt p hc) (v w : TangentSpace (𝓡 (n + 1)) a),
      (bXD hne hcover).abj.k8
        (c2h hc) a v w = (bXD hne hcover).inner a v w := by
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  intro a
  obtain ⟨d, x, rfl⟩ := pj1 hcover a
  intro v w
  have he := d.lIs hne hcover
  have hinv (y : d.source) :
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY y).IsInvertible :=
    ⟨(he y).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have d7 (y : d.source) (b c : TangentSpace (𝓡 (n + 1)) y) :
      d.c0Z.inner y b c = (bXD hne hcover).inner (d.bmY y)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY y b)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY y c) := by
    rw [d.fTO]
    exact jMg hne hcover d y b c
  have hcomp : c2h hc ∘ d.bmY =
      (fun y : d.source => d.potential y) := funext (fun y => d.lIt y)
  have hh := d.c0Z.abj.cx3
    (bXD hne hcover).abj (he.contMDiff x)
    (Eventually.of_forall hinv) (Eventually.of_forall d7)
    (lIu hne hcover (d.bmY x))
    ((mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY x).inverse v)
    ((mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY x).inverse w)
  rw [hcomp, d.ws7, d7] at hh
  simpa only [(hinv x).self_apply_inverse] using hh.symm
theorem wta :
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ∀ a : aLt p hc,
      (bXD hne hcover).abj.aiZ (c2h hc) a =
        2 * c2h hc a := by
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  intro a
  obtain ⟨d, x, rfl⟩ := pj1 hcover a
  have he := d.lIs hne hcover
  have hinv : (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY x).IsInvertible :=
    ⟨(he x).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have d7 (b c : TangentSpace (𝓡 (n + 1)) x) :
      d.c0Z.inner x b c = (bXD hne hcover).inner (d.bmY x)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY x b)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY x c) := by
    rw [d.fTO]
    exact jMg hne hcover d x b c
  have hcomp : c2h hc ∘ d.bmY =
      (fun y : d.source => d.potential y) := funext (fun y => d.lIt y)
  have hg := d.c0Z.abj.cX1
    (bXD hne hcover).abj (he.mdifferentiable (by simp) x)
    ((lIu hne hcover).mdifferentiable (by simp) (d.bmY x))
    hinv d7
  have hq := d.ws8 x
  rw [← hcomp] at hq
  simp only [aO.aiZ, hg, d7, mpullback, hinv.self_apply_inverse] at hq
  rw [d.lIt]
  exact hq
end Poincare.air.alU
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.abd d5.t3Space
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M]
  {S : akq 3 M} (G : apL S) {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
theorem zfi
    (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (hcomplete : mC (L.m4.metric 0)) :
    ∃ σ : ℕ → ℕ, Qu σ ∧ ∃ b : L.f9.carrier → ℝ,
      Qr (𝓡 3) 𝓘(ℝ, ℝ) ∞ b ∧ b L.base = 0 ∧
      (∀ x, Tendsto (fun k => G.bDD L (σ k) x) atTop (𝓝 (b x))) ∧
      ∀ (z : L.f9.carrier) (m : ℕ) (K : Set (Qa ℝ (Fin 3))),
        Qi K → K ⊆ (extChartAt (𝓡 3) z).target →
        Qp
          (fun k => iteratedFDeriv ℝ m
            (G.bDD L (σ k) ∘ (extChartAt (𝓡 3) z).symm))
          (iteratedFDeriv ℝ m (b ∘ (extChartAt (𝓡 3) z).symm)) atTop K := by
  obtain ⟨σ, hσ, b, hb, hp, hj⟩ :=
    Poincare.Manifold.sns
      (G.bDD L)
      (G.qix L)
      (G.zfD L hD p alQ hcomplete)
  refine ⟨σ, hσ, b, hb, ?_, hp, hj⟩
  apply tendsto_nhds_unique (hp L.base)
  simpa only [G.mmL L] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem qiq (D : aO g)
    {e : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (he : Qw (𝓡 n) (𝓡 n) e x)
    (hi : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible)
    {f : M → ℝ} (hf : Qw (𝓡 n) 𝓘(ℝ, ℝ) f (e x)) :
    g.inner (e x) (D.gradient f (e x)) (D.gradient f (e x)) =
      fderiv ℝ (f ∘ e) x ((g.c7 e x).inverse (fderiv ℝ (f ∘ e) x)) := by
  let A := mfderiv (𝓡 n) (𝓡 n) e x
  let B := g.c7 e x
  let d := fderiv ℝ (f ∘ e) x
  have hB : B.IsInvertible := g.aVi hi.injective
  have hd : d = (mvfderiv (𝓡 n) f (e x)).comp A := by
    have h := mfderiv_comp x hf he
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hBA : B (A.inverse (D.gradient f (e x))) = d := by
    ext v
    change g.inner (e x) (A (A.inverse (D.gradient f (e x)))) (A v) = d v
    rw [hi.self_apply_inverse, D.aha, hd]
    rfl
  change g.inner (e x) (D.gradient f (e x)) (D.gradient f (e x)) = d (B.inverse d)
  rw [hB.inverse_apply_eq.mpr hBA.symm, hd]
  simp only [ContinuousLinearMap.comp_apply, D.aha]
  exact congrArg (mvfderiv (𝓡 n) f (e x)) (hi.self_apply_inverse (D.gradient f (e x))).symm
end PoincareMT.aO
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M]
  {S : akq 3 M} (G : apL S) {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
local notation "E" => EuclideanSpace ℝ (Fin 3)
private theorem dFy
    {ι V W : Type*} [Qh V] [Ql ℝ V]
    [Qh W] [Ql ℝ W]
    {l : Filter ι} {A : ι → V →L[ℝ] W} {a : V →L[ℝ] W}
    {v : ι → V} {w : V} (hA : Tendsto A l (𝓝 a)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => A i (v i)) l (𝓝 (a w)) :=
  (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (hA.prodMk_nhds hv)
private theorem j3O
    {V W : Type*} [Qh V] [Ql ℝ V]
    [Qh W] [Ql ℝ W]
    {f : ℕ → V → W} {b : V → W} {x : V}
    (h : Tendsto (fun k => iteratedFDeriv ℝ 1 (f k) x) atTop
      (𝓝 (iteratedFDeriv ℝ 1 b x))) :
    Tendsto (fun k => fderiv ℝ (f k) x) atTop (𝓝 (fderiv ℝ b x)) := by
  have hh := (continuousMultilinearCurryFin1 ℝ V W).continuous.continuousAt.tendsto.comp h
  have heq (a : V → W) : (continuousMultilinearCurryFin1 ℝ V W)
      (iteratedFDeriv ℝ 1 a x) = fderiv ℝ a x := by
    ext v
    simp only [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    simp
  simpa only [Function.comp_def, heq] using hh
private theorem qir
    {V W : Type*} [Qh V] [Ql ℝ V]
    [Qh W] [Ql ℝ W]
    {f : ℕ → V → W} {b : V → W} {x : V}
    (h : Tendsto (fun k => iteratedFDeriv ℝ 0 (f k) x) atTop
      (𝓝 (iteratedFDeriv ℝ 0 b x))) :
    Tendsto (fun k => f k x) atTop (𝓝 (b x)) := by
  have hc : Continuous (fun A : V [×0]→L[ℝ] W => A (fun i => Fin.elim0 i)) := by fun_prop
  simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
    hc.continuousAt.tendsto.comp h
variable {σ : ℕ → ℕ} {b : L.f9.carrier → ℝ}
  (qO : ∀ z : L.f9.carrier, ∀ m K,
    Qi K → K ⊆ (extChartAt (𝓡 3) z).target →
    Qp
      (fun k => iteratedFDeriv ℝ m
        (G.bDD L (σ k) ∘ (extChartAt (𝓡 3) z).symm))
      (iteratedFDeriv ℝ m (b ∘ (extChartAt (𝓡 3) z).symm)) atTop K)
include qO
theorem zfs : b L.base = 0 := by
  have h := (qO L.base 0 {(extChartAt (𝓡 3) L.base) L.base}
    isCompact_singleton (singleton_subset_iff.mpr (mem_extChartAt_target L.base))).tendsto_at
      (mem_singleton _)
  have hc : Continuous (fun A : E [×0]→L[ℝ] ℝ => A (fun i => Fin.elim0 i)) := by fun_prop
  have hh := hc.continuousAt.tendsto.comp h
  simp only [Function.comp_def, iteratedFDeriv_zero_apply, extChartAt_to_inv,
    G.mmL] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds
theorem zft
    (hσ : Qu σ) (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (z : L.f9.carrier) (x : E) (hx : x ∈ (extChartAt (𝓡 3) z).target)
    (v w : E) :
    fderiv ℝ (fderiv ℝ (b ∘ (extChartAt (𝓡 3) z).symm)) x v w =
      fderiv ℝ (b ∘ (extChartAt (𝓡 3) z).symm) x
        (abq.aaZ
          ((L.m4.metric 0).c7 (extChartAt (𝓡 3) z).symm) x v w) := by
  let c := (extChartAt (𝓡 3) z).symm
  let f := fun k => G.bDD L (σ k) ∘ c
  let B := fun k y => G.ccv L z (σ k) (0, y)
  let B₀ := (L.m4.metric 0).c7 c
  have hJ (m : ℕ) := (qO z m {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
    (mem_singleton x)
  have hd : Tendsto (fun k => fderiv ℝ (f k) x) atTop (𝓝 (fderiv ℝ (b ∘ c) x)) :=
    j3O (hJ 1)
  have heval : Continuous (fun A : E [×2]→L[ℝ] ℝ => A ![v, w]) := by fun_prop
  have hdd := heval.continuousAt.tendsto.comp (hJ 2)
  simp only [Function.comp_def, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hdd
  have hBJ (m : ℕ) := ((G.j3P L z).2
    m {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at (mem_singleton x)
  have hB : Tendsto (fun k => B k x) atTop (𝓝 (B₀ x)) :=
    (qir (hBJ 0)).comp hσ.tendsto_atTop
  have hdB : Tendsto (fun k => fderiv ℝ (B k) x) atTop (𝓝 (fderiv ℝ B₀ x)) :=
    (j3O (hBJ 1)).comp hσ.tendsto_atTop
  have hi := ((L.m4.metric 0).aDh z hx).contDiffAt_map_inverse
    (n := ∞) |>.continuousAt.tendsto.comp hB
  have euG : Qq (fun A : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ =>
      asL A v w) := by
    have aCw : Qq (fun A : E →L[ℝ] E →L[ℝ] ℝ => A.flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous
    have gn0 : Qq (fun A : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ => A.flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).continuous
    unfold asL
    fun_prop
  have hΓ := dFy hi (euG.continuousAt.tendsto.comp hdB)
  change Tendsto (fun k => abq.aaZ (B k) x v w) atTop
    (𝓝 (abq.aaZ B₀ x v w)) at hΓ
  have hmain := dFy hd hΓ
  let H₀ := fun a : ℝ × E => (L.m4.metric a.1).c7 c a.2
  have hH := (G.mmM L z 1
    (K := {(0, x)}) isCompact_singleton
    (singleton_subset_iff.mpr ⟨by norm_num, hx⟩)).tendsto_at (mem_singleton (0, x))
  have htime := dFy
    ((j3O hH).comp hσ.tendsto_atTop)
    (tendsto_const_nhds (x := (1, (0 : E))))
  have hnum := (dFy (dFy (hB.add htime)
    (tendsto_const_nhds (x := v))) (tendsto_const_nhds (x := w)))
  have jg := (G.iFZ L hD p alQ).comp
    hσ.tendsto_atTop
  have ayH := hnum.div_atTop (jg.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hdom := (G.j3Q L z {x} isCompact_singleton
    (singleton_subset_iff.mpr hx)).filter_mono hσ.tendsto_atTop
  have hsum := hmain.add ayH
  simp only [add_zero] at hsum
  apply tendsto_nhds_unique hdd
  apply hsum.congr'
  filter_upwards [hdom] with k hk
  have hh := G.qit L z (σ k) x hx (hk x (mem_singleton x)) v w
  dsimp only at hh
  rw [G.qiu L z (σ k) x hx
    (hk x (mem_singleton x))] at hh
  exact hh.symm
theorem qiv
    (hσ : Qu σ) (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (hb : Qr (𝓡 3) 𝓘(ℝ, ℝ) ∞ b) :
    RiemannianMetric.aIC (L.m4.connection 0) b := by
  intro z v w
  let c := extChartAt (𝓡 3) z
  have hc : Qk (𝓡 3) (𝓡 3) ∞ c.symm c.target :=
    contMDiffOn_extChartAt_symm z
  have hi (y : E) (hy : y ∈ c.target) :
      (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
    simpa only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) hy)
  let A : E →L[ℝ] E := mfderiv (𝓡 3) (𝓡 3) c.symm (c z)
  have hA : A.IsInvertible := hi (c z) (mem_extChartAt_target z)
  have hh := (L.m4.connection 0).qiw
    (isOpen_extChartAt_target z) hc hi (mem_extChartAt_target z)
    (hb (c.symm (c z))) (A.inverse v) (A.inverse w)
  rw [G.zft L qO hσ hD p alQ z (c z)
    (mem_extChartAt_target z) (A.inverse v) (A.inverse w), sub_self] at hh
  have hcz : c.symm (c z) = z := c.left_inv (mem_extChartAt_source z)
  change (L.m4.connection 0).k8 b (c.symm (c z))
    (A (A.inverse v)) (A (A.inverse w)) = 0 at hh
  have hv : A (A.inverse v) = v := hA.self_apply_inverse v
  have hw : A (A.inverse w) = w := hA.self_apply_inverse w
  rw [hcz, hv, hw] at hh
  exact hh
omit qO in
private theorem zfu (z : L.f9.carrier)
    (k : ℕ) (x : E) (hx : x ∈ (extChartAt (𝓡 3) z).target)
    (hxk : (extChartAt (𝓡 3) z).symm x ∈ L.exhaustion k) :
    let f := G.bDD L k ∘ (extChartAt (𝓡 3) z).symm
    let B := G.ccv L z k (0, x)
    S.metric.inner (G.bwy L k ((extChartAt (𝓡 3) z).symm x))
      (S.connection.gradient (S.bYa (q (L.subsequence k)))
        (G.bwy L k ((extChartAt (𝓡 3) z).symm x)))
      (S.connection.gradient (S.bYa (q (L.subsequence k)))
        (G.bwy L k ((extChartAt (𝓡 3) z).symm x))) =
      fderiv ℝ f x (B.inverse (fderiv ℝ f x)) := by
  let c := (extChartAt (𝓡 3) z).symm
  let e := G.bwy L k ∘ c
  let eS := L.embedding k ∘ c
  let d := (Poincare.Manifold.buK (𝓡 3) M).symm
  have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c x :=
    (contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds hx)
  have hiE : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (G.bwy L k) (c x) :=
    (L.aRj k ⟨c x, hxk⟩).comp (𝓡 3) M (d.isLocalDiffeomorph _)
  have hiC : (mfderiv (𝓡 3) (𝓡 3) c x).IsInvertible := by
    simpa only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) hx)
  have he := hiE.contMDiffAt.comp x hc
  have hi : (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible := by
    dsimp only [e]
    rw [mfderiv_comp x (hiE.contMDiffAt.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
    exact (show (mfderiv (𝓡 3) (𝓡 3) (G.bwy L k) (c x)).IsInvertible
      from ⟨hiE.mfderivToContinuousLinearEquiv (by simp), rfl⟩).comp hiC
  have d7 : S.metric.c7 e x =
      G.ccv L z k (0, x) := by
    ext v w
    have cQ : MDifferentiableAt (𝓡 3) (𝓡 3) eS x :=
      (((L.aRj k ⟨c x, hxk⟩).contMDiffAt.comp x hc).mdifferentiableAt (by simp))
    change S.metric.inner (d (eS x))
      (mfderiv (𝓡 3) (𝓡 3) (d ∘ eS) x v)
      (mfderiv (𝓡 3) (𝓡 3) (d ∘ eS) x w) = _
    rw [mfderiv_comp x (d.contMDiff.mdifferentiable (by simp) _) cQ]
    change S.metric.inner _ _ _ = (G.aED.metric 0).inner _ _ _
    rw [G.iFV]
    rfl
  have hh := S.connection.qiq
    (he.mdifferentiableAt (by simp)) hi
    ((S.j3R (q (L.subsequence k)) (e x)).mdifferentiableAt (by simp))
  rw [d7] at hh
  exact hh
theorem zfv
    (hσ : Qu σ) (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (hb : Qr (𝓡 3) 𝓘(ℝ, ℝ) ∞ b) :
    (L.m4.metric 0).inner L.base
      ((L.m4.connection 0).gradient b L.base)
      ((L.m4.connection 0).gradient b L.base) = 1 := by
  let c := extChartAt (𝓡 3) L.base
  let x := c L.base
  let B := fun k => G.ccv L L.base (σ k) (0, x)
  let B₀ := (L.m4.metric 0).c7 c.symm x
  let f := fun k => G.bDD L (σ k) ∘ c.symm
  have hx : x ∈ c.target := mem_extChartAt_target L.base
  have hcx : c.symm x = L.base := c.left_inv (mem_extChartAt_source L.base)
  have hB := (qir
    (((G.j3P L L.base).2 0 {x}
      isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at (mem_singleton x))).comp
      hσ.tendsto_atTop
  have hd : Tendsto (fun k => fderiv ℝ (f k) x) atTop (𝓝 (fderiv ℝ (b ∘ c.symm) x)) :=
    j3O ((qO L.base 1 {x} isCompact_singleton
      (singleton_subset_iff.mpr hx)).tendsto_at (mem_singleton x))
  have hi := ((L.m4.metric 0).aDh L.base hx).contDiffAt_map_inverse
    (n := ∞) |>.continuousAt.tendsto.comp hB
  have zQ := dFy hd (dFy hi hd)
  have hdom := (G.j3Q L L.base {x}
    isCompact_singleton (singleton_subset_iff.mpr hx)).filter_mono hσ.tendsto_atTop
  have jg := (G.iFZ L hD p alQ).comp
    hσ.tendsto_atTop
  have hone : ∀ᶠ k in atTop, fderiv ℝ (f k) x ((B k).inverse (fderiv ℝ (f k) x)) = 1 := by
    filter_upwards [hdom, jg.eventually_gt_atTop 0] with k hk hpos
    have hh := G.zfu L L.base (σ k) x hx
      (hk x (mem_singleton x))
    dsimp only at hh
    change S.metric.inner (G.bwy L (σ k) (c.symm x))
      (S.connection.gradient (S.bYa (q (L.subsequence (σ k))))
        (G.bwy L (σ k) (c.symm x)))
      (S.connection.gradient (S.bYa (q (L.subsequence (σ k))))
        (G.bwy L (σ k) (c.symm x))) = _ at hh
    rw [hcx, G.j3S] at hh
    rw [S.zfw hpos] at hh
    exact hh.symm
  have hc : Qz (𝓡 3) (𝓡 3) ∞ c.symm x :=
    (contMDiffOn_extChartAt_symm (n := ∞) L.base).contMDiffAt
      ((isOpen_extChartAt_target L.base).mem_nhds hx)
  have hiC : (mfderiv (𝓡 3) (𝓡 3) c.symm x).IsInvertible := by
    simpa only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) hx)
  have abE := (L.m4.connection 0).qiq
    (hc.mdifferentiableAt (by simp)) hiC ((hb (c.symm x)).mdifferentiableAt (by simp))
  rw [hcx] at abE
  rw [abE]
  exact tendsto_nhds_unique zQ (tendsto_const_nhds.congr' (hone.mono fun _ h => h.symm))
theorem zfx
    (hσ : Qu σ) (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (hb : Qr (𝓡 3) 𝓘(ℝ, ℝ) ∞ b) :
    RiemannianMetric.aJ6 (L.m4.connection 0) b := by
  let : PreconnectedSpace L.f9.carrier := ⟨L.f9.connected.isPreconnected⟩
  have hz := G.qiv L qO hσ hD p alQ hb
  let D := L.m4.connection 0
  let g := L.m4.metric 0
  have he : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ)
      (fun x => g.inner x (D.gradient b x) (D.gradient b x)) := by
    intro x
    have oR := D.aH7 (hb x)
    have h := ((g.contMDiff x).clm_bundle_apply oR).clm_bundle_apply oR
    exact ((Bundle.contMDiffAt_totalSpace.mp h).2).mdifferentiableAt (by simp)
  intro x
  calc
    g.inner x (D.gradient b x) (D.gradient b x) =
        g.inner L.base (D.gradient b L.base) (D.gradient b L.base) := by
      apply Poincare.Manifold.nMd he
      intro y v
      rw [D.emE (hb y), hz y v, mul_zero]
    _ = 1 := G.zfv L qO hσ hD p alQ hb
theorem zfj
    (hσ : Qu σ) (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (hb : Qr (𝓡 3) 𝓘(ℝ, ℝ) ∞ b) :
    b L.base = 0 ∧ RiemannianMetric.aJ6 (L.m4.connection 0) b ∧
      RiemannianMetric.aIC (L.m4.connection 0) b :=
  ⟨G.zfs L qO,
    G.zfx L qO hσ hD p alQ hb,
    G.qiv L qO hσ hD p alQ hb⟩
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.je
theorem xDF
    (S : afB.{u}) {v : ℝ}
    (hv : v ∈ Ico 0 S.apM.agW.flow.base.lifetime)
    {z : cZ}
    (N : bm4 S.apM.agW.atlas
      S.apM.agW.flow v
      (S.aiz.beta * S.setup.epsilon / 3) S.aiz.ddy z) :
    ∃ H : nJ (S.apM.agW.flow.metric v),
      H.epsilon = S.setup.epsilon ∧ H.aan ≤ S.setup.C ∧
      H.connection = S.apM.agW.flow.connection v ∧ z ∈ H.core := by
  obtain ⟨refined⟩ := S.aiz.lXf v z N
  have he := S.setup.epsilon_pos
  have cQ : S.setup.epsilon ≤ 1 / 200 :=
    S.setup.a3g.trans (min_le_left _ _)
  have aam := S.aiz.c2q
  have kN : refined.cap.epsilon ≤ 1 / 1200 := by
    rw [refined.aaX]
    have h := mul_le_mul aam.le cQ he.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith only [h]
  have aHs : 6 * refined.cap.epsilon ≤ S.setup.epsilon := by
    rw [refined.aaX]
    have h := mul_le_mul_of_nonneg_right aam.le he.le
    nlinarith only [h]
  obtain ⟨H, hHe, hHC, _hcarrier, hHD, lP⟩ :=
    Proofs.je.pG7 refined.cap
      (Proofs.je.pHa S.apM.agW hv)
      kN he cQ aHs
  refine ⟨H, hHe, ?_, hHD.trans refined.a9U, lP refined.contains⟩
  rw [hHC, refined.pHe, S.aiz.ivI]
  exact le_max_right _ _
theorem pKm
    (S : afB.{u}) {theta v : ℝ}
    (lX : theta < 1) (hv : v ∈ Icc 0 theta) {z : cZ}
    (N : bm4 S.apM.agW.atlas
      S.apM.agW.flow v
      (S.aiz.beta * S.setup.epsilon / 3) S.aiz.ddy z) :
    ∃ A0 adu delta : ℝ, ∃ V : Set cZ,
      0 < A0 ∧ 0 < adu ∧ 0 < delta ∧ IsOpen V ∧ z ∈ V ∧
      ∀ A : ℝ, A0 ≤ A →
      ∀ (F : kW.{u}), F.n5 = S.n5 →
      ∀ model : anL F.n5,
        HEq model S.apM.agW.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      ∀ (_comparison : atT F model A eta e initial.chart)
        (_hh : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J),
        s ≤ theta → |s - v| < delta → ∀ z' ∈ V,
          ajR F (t + s / ((F.parameters.h t)⁻¹ ^ 2))
            (e.forward s hs (initial.chart z')) S.setup.epsilon S.setup.C := by
  have chM : v ∈ Ico 0 S.apM.agW.flow.base.lifetime := by
    rw [S.apM.agW.aNY]
    exact ⟨hv.1, hv.2.trans_lt lX⟩
  obtain ⟨H, hHe, hHC, hHD, hz⟩ := xDF S chM N
  let R := (S.n5.metric.edist 0 z).toReal + 1
  have hR : 0 ≤ R := by
    dsimp only [R]
    positivity
  have hzR : S.n5.metric.edist 0 z ≤ ENNReal.ofReal R := by
    calc
      _ = ENNReal.ofReal (S.n5.metric.edist 0 z).toReal :=
        (ENNReal.ofReal_toReal (S.n5.metric.edist_ne_top 0 z)).symm
      _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (by dsimp only [R]; linarith)
  obtain ⟨A0, hA0, _hRA, adr⟩ :=
    Proofs.je.pHc S.apM
      (hv.1.trans hv.2) lX S.setup.C_pos hR
  have hsource : H.carrier ⊆ S.n5.metric.ball 0 A0 :=
    subset_closure.trans (adr v hv H hHD hHC z hz hzR).2
  obtain ⟨adu, delta, aqQ, hdelta, transfer⟩ :=
    Proofs.je.pHm
      S.apM.agW lX hA0 hv H hHD hsource
  have exj : IsOpen H.core := by
    rw [H.ar6]
    exact isOpen_interior
  refine ⟨A0, adu, delta, H.core, hA0, aqQ, hdelta, exj, hz, ?_⟩
  intro A hA F awR model oq t hT hn i J U e initial eta jh auU
    comparison hh s hs hst iJ z' hz'
  obtain ⟨small, _esmall, _comparisonSmall, lC, _hinverse⟩ :=
    pKn i e initial comparison hA0 hA
  have hball : F.n5.metric.ball 0 A0 ⊆
      F.n5.metric.ball 0 A := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal hA)
  have himage : initial.chart '' F.n5.metric.ball 0 A0 ⊆ U := by
    rw [← comparison.choose_spec.2.2.2.1]
    exact image_mono hball
  let c2U := e.restrict Subset.rfl e.aJd himage
  have jUg : atT F model A0 eta c2U small.chart := by
    obtain ⟨bound, hbound, bMt, ahM, _himage, qO⟩ := comparison
    refine ⟨bound, hbound, bMt, ahM, ?_, ?_⟩
    · rw [lC]
    · intro u hu x hx
      rw [lC]
      exact qO u hu x (hball hx)
  obtain ⟨target, hTe, hTC, hTD, lZn, _hTcarrier⟩ :=
    transfer F awR model oq t hT hn i J
      (initial.chart '' F.n5.metric.ball 0 A0)
      c2U small eta jh auU jUg hh s hs hst iJ
  have hpoint : aXu c2U small jUg s hs z' ∈ target.core := by
    rw [lZn]
    exact mem_image_of_mem _ hz'
  have ckH : e.forward s hs (initial.chart z') ∈ target.core := by
    simpa only [iwp, lC, c2U,
      rJ.pKo] using hpoint
  exact ajR.cap target (hTe.trans hHe) (hTC.trans_le hHC) hTD ckH
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.je
open Proofs.je
theorem xFD
    (g0 : k5) {x : cZ}
    (hx : ENNReal.ofReal g0.s9.radius < g0.metric.edist 0 x) :
    g0.connection.aF x = 1 := by
  have hrad : g0.s9.radius < M36.acJ g0 ‖x‖ := by
    by_contra hn
    apply (not_le_of_gt hx)
    rw [M36.cht]
    exact ENNReal.ofReal_le_ofReal (le_of_not_gt hn)
  have hmem : x ∈ g0.s9.carrier := by
    rw [M36.ewT]
    exact hrad.le
  have ju := g0.s9.inverse_domain x hmem
  have mo : 0 < (g0.s9.inverse x).2 := by
    by_contra hn
    have hzero : (g0.s9.inverse x).2 = 0 :=
      le_antisymm (le_of_not_gt hn) ju
    have heq : g0.s9.coordinate
        ((g0.s9.inverse x).1, 0) = x := by
      simpa only [← hzero] using g0.s9.aZ2 hmem
    have fq := M36.jSG g0 (g0.s9.inverse x).1
    rw [heq] at fq
    exact hrad.ne fq.symm
  have hscalar := (lN.Uniqueness.w4l g0.s9
    g0.connection (g0.s9.inverse x).1 mo).1
  change g0.connection.aF
    (g0.s9.coordinate (g0.s9.inverse x)) = 1 at hscalar
  rwa [g0.s9.aZ2 hmem] at hscalar
theorem pIJ
    {g0 : k5} {G : anL g0}
    {atlas : a4w} {v gamma : ℝ} {z : cZ}
    (N : a6W atlas G v gamma z
      (Icc (-v * (G.connection v).aF z) 0))
    (cQ : gamma ≤ 1 / 200)
    (hdisjoint : Disjoint N.patch.carrier
      {y | g0.metric.edist 0 y ≤ ENNReal.ofReal (g0.s9.radius + 4)})
    (tO : v * (G.connection v).aF z < 1 + gamma) :
    |1 / (G.connection v).aF z -
        1 / (1 + v * (G.connection v).aF z)| ≤ (16 / 5 : ℝ) * gamma ∧
      (G.connection v).aF z < 4 := by
  let q := (G.connection v).aF z
  have hq : 0 < q := N.ahx
  have hv : 0 ≤ v := N.agF.1
  have hu : -v * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hq.le
  have hzero : (0 : ℝ) ∈ Icc (-v * q) 0 := ⟨hu, le_rfl⟩
  let K := (N.gHS hzero).tod9
  have hz : z ∈ K.carrier := K.abQ K.aay
  have acH : ENNReal.ofReal (g0.s9.radius + 4) < g0.metric.edist 0 z := by
    apply lt_of_not_ge
    intro h
    exact Set.disjoint_left.mp hdisjoint hz h
  have dEj : g0.connection.aF z = 1 :=
    xFD g0
      ((ENNReal.ofReal_le_ofReal (by linarith :
        g0.s9.radius ≤ g0.s9.radius + 4)).trans_lt acH)
  have ahL : -v * q ∈ Icc (-v * q) 0 := ⟨le_rfl, hu⟩
  have htime : v + (-v * q) / q = 0 := by
    field_simp [hq.ne']
    ring
  have z5 : G.metric 0 = g0.metric := G.base.aPW
  have lZ : acF gamma (-v * q)
      (fun p a b => q * oP g0.metric K.cO p a b) := by
    obtain ⟨hsmooth, B, hB, qO⟩ := N.close
    have h : acF gamma (-v * q)
        (fun p a b => q * oP (G.metric (v + (-v * q) / q))
          K.cO p a b) :=
      ⟨hsmooth (-v * q) ahL, B, hB, qO (-v * q) ahL⟩
    simpa only [htime, z5] using h
  have yJ := jTH K cQ
    g0.metric g0.connection hq hu lZ z hz
  rw [dEj] at yJ
  change |1 / q - 1 / (1 - (-v * q))| ≤ (16 / 5 : ℝ) * gamma at yJ
  have es6 : |1 / q - 1 / (1 + v * q)| ≤ (16 / 5 : ℝ) * gamma := by
    simpa only [neg_mul, sub_neg_eq_add] using yJ
  refine ⟨es6, ?_⟩
  have hden : 0 < 1 + v * q := by nlinarith [mul_nonneg hv hq.le]
  have lYi : 1 + v * q < 5 / 2 := by linarith only [tO, cQ]
  have eVg : (2 / 5 : ℝ) < 1 / (1 + v * q) := by
    apply (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) hden).mpr
    linarith only [lYi]
  have lYj : (16 / 5 : ℝ) * gamma ≤ 2 / 125 := by
    linarith only [cQ]
  have yQ : (1 / 4 : ℝ) < 1 / q := by
    have h := (abs_le.mp es6).1
    linarith only [h, eVg, lYj]
  have ad7 := (lt_div_iff₀ hq).mp yQ
  change q < 4
  linarith only [ad7]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open M45
theorem xDQ
    {F : kW.{u}} {C : l5.{u}}
    {g : RiemannianMetric 3 C.carrier} (N : d9 g)
    {origin scale : ℝ} {I : Set ℝ}
    (e : rJ F C origin scale I N.carrier)
    (cQ : N.epsilon ≤ 1 / 2) (s : ℝ) (hs : s ∈ I) (hs0 : s ≤ 0)
    (lZ : acF N.epsilon s (azP e N.cO s))
    {K D h R : ℝ} (hK : 0 < K) (hD : 0 < D) (_hh : 0 < h) (hR : 0 ≤ R)
    (jg : scale * h ^ 2 ≤ 4 * K)
    (aHs : N.epsilon ≤ 1 / (R + 2 + 4 * D * Real.sqrt K))
    (gamma : ℝ → (F.slice (origin + s / scale)).carrier)
    (kN : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc 0 1))
    {x : C.carrier} (hx : x ∈ N.region (-R) R)
    (hstart : gamma 0 = e.forward s hs x)
    (uj : (F.metric (origin + s / scale)).pathELength gamma 0 1 <
      ENNReal.ofReal (D * h)) :
    MapsTo gamma (Icc (0 : ℝ) 1) (e.forward s hs '' N.carrier) := by
  have yT : Real.sqrt scale * h ≤ 2 * Real.sqrt K := by
    have hsq : (Real.sqrt scale * h) ^ 2 ≤ (2 * Real.sqrt K) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt e.iO.le, mul_pow, Real.sq_sqrt hK.le]
      norm_num
      exact jg
    nlinarith only [hsq, Real.sqrt_nonneg K]
  have hden : 0 < R + 2 + 4 * D * Real.sqrt K := by positivity
  have hsize : R + 2 + 4 * D * Real.sqrt K ≤ N.epsilon⁻¹ := by
    simpa only [one_div] using (le_one_div N.epsilon_pos hden).mp aHs
  let a := N.epsilon⁻¹ - 1
  have ha : a < N.epsilon⁻¹ := by dsimp only [a]; linarith
  have hRa : R < a := by
    have hnonneg : 0 ≤ 4 * D * Real.sqrt K := by positivity
    dsimp only [a]
    linarith only [hsize, hnonneg]
  have aed : (2 * Real.sqrt scale) * (D * h) ≤ a - R := by
    calc
      _ = (2 * D) * (Real.sqrt scale * h) := by ring
      _ ≤ (2 * D) * (2 * Real.sqrt K) :=
        mul_le_mul_of_nonneg_left yT (by positivity)
      _ ≤ a - R := by dsimp only [a]; nlinarith only [hsize]
  have w7 := xAE N e cQ s hs hs0 lZ
    ha hRa aed gamma kN hx hstart uj
  exact fun r hr => image_mono (fun _ hy => hy.1) (w7 hr)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.Proofs.je
theorem xlT
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    (cover : ∀ s ∈ Ico 0 S.apM.agW.flow.base.lifetime,
      ∀ x : cZ,
        ((S.apM.agW.flow.metric s).edist 0 x).toReal *
          Real.sqrt ((S.apM.agW.flow.connection s).aF x) ≤
            (57 / 10 : ℝ) * S.setup.epsilon⁻¹ →
        ∃ N : nJ (S.apM.agW.flow.metric s),
          N.epsilon = S.setup.epsilon ∧ N.aan ≤ S.setup.C ∧
          N.connection = S.apM.agW.flow.connection s ∧ x ∈ N.core)
    (r : ℝ) (hr : 0 < r) (hle : r ≤ p.r (Fin.last p.i)) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ p.Delta (Fin.last p.i) ∧
      ∀ (F : kW.{u}) (O : adG F),
        bMw p O → apF p F O →
        ayj F → ai7 F →
        aIo F (abg O) →
        aJk p F O r delta →
        (∀ t ∈ abg O ∩
          Ico (wO (p.i - 1)) O.H, F.parameters.delta t ≤ delta) →
        ¬ apl F (abg O) r →
        ∃ t ∈ Ico (wO p.i) O.H,
          t = sInf (cCi F O r) ∧
          apl F (Ico 0 t) r ∧
          ∃ x : (F.slice t).carrier,
            r⁻¹ ^ 2 ≤ (F.connection t).aF x ∧
            ¬ ajR F t x F.parameters.epsilon F.parameters.C := by
  obtain ⟨delta, hdelta, hlast, physical⟩ :=
    xlV P S p hp
      (zero_lt_one.trans_le S.setup.eca) cover r hr hle
  refine ⟨delta, hdelta, hlast, ?_⟩
  intro F O hnext old admissible amQ _policy scales overlap aKA
  have hT0 : 0 ≤ wO p.i := by unfold wO; positivity
  have hold : apl F (Ico 0 (wO p.i)) r :=
    (old.jSP hr hle).restrict
      (fun _ ht => ⟨⟨ht.1, ht.2.trans hnext.1⟩, ht⟩)
  obtain ⟨t, ht, aya, b, htb, hJ, hfree, hbH, x, hscalar,
    times, points, _hanti, avE, aAW, hbad⟩ :=
    xlK P.m04 hT0 hold aKA
  let slab := F.am3 t b htb hJ hfree
  let t0 : Icc t b := ⟨t, le_rfl, htb.le⟩
  have htF : t ∈ F.vO := hJ ⟨le_rfl, htb.le⟩
  have bad := fun n => (hbad n).2
  have pEm (N : nJ (F.metric t))
      (he : N.epsilon = F.parameters.epsilon) (hC : N.aan ≤ F.parameters.C) :
      x ∉ N.core := by
    have h := xlW P.m04 slab htF t0 times points x
      avE aAW bad N he hC
    simpa only [t0, slab.bqI] using h
  have hnot : ¬ ajR F t x F.parameters.epsilon F.parameters.C := by
    intro ae8
    cases ae8 with
    | cap N he hC _hconnection hx => exact pEm N he hC hx
    | component N hx =>
        have h := xlX P.m04 slab htF t0 times points x
          avE aAW bad N
        have h' : x ∉ N.carrier := by
          simpa only [t0, slab.bqI] using h
        exact h' hx
    | round N hx =>
        have h := xlY slab t0 times points x avE aAW bad N
        have h' : x ∉ N.carrier := by
          simpa only [t0, slab.bqI] using h
        exact h' hx
    | b9 N hcenter =>
        have tW : r⁻¹ ^ 2 ≤ (F.connection t).aF N.b9.center := by
          simpa only [hcenter] using hscalar
        have hQ : r⁻¹ ^ 2 ≤ N.b9.scale⁻¹ ^ 2 := by
          rw [iuQ N.b9, N.a9U]
          exact tW
        have acR := lVA p hr hle ht.1 hQ
        have cho : Ico (wO (p.i - 1)) O.H ⊆ F.vO := by
          intro s hs
          apply O.adn
          exact ⟨(show 0 ≤ wO (p.i - 1) by
            unfold wO; positivity).trans hs.1, hs.2⟩
        have xlZ : Tendsto points atTop (𝓝 N.b9.center) := by
          simpa only [hcenter] using aAW
        obtain ⟨E, hagree, agZ, cnz, contact⟩ :=
          xl0 P N acR ht.2 cho
            htb hJ hfree times points avE xlZ bad
        let U : TopologicalSpace.Opens (F.slice t).carrier :=
          ⟨N.b9.carrier, N.b9.rO⟩
        let a := -(N.b9.scale⁻¹ ^ 2)⁻¹
        have ha : a ∈ Icc a 0 :=
          ⟨le_rfl, neg_nonpos.mpr (inv_pos.mpr N.cylinder.iO).le⟩
        let : Nonempty (F.slice (t + a / 1)).carrier := ⟨E.forward a ha N.b9.center⟩
        obtain ⟨i, z, lVB, xl1⟩ := contact
        obtain ⟨y, hy, hyz⟩ := lVB
        have fWS : E.forward a ha y ∈ ((F.event (t + a / 1) cnz).caps i).carrier :=
          hyz.symm ▸ xl1
        obtain ⟨H, hHe, hHC, _hHD, lP⟩ := physical F O hnext.2 old admissible amQ
          scales (fun s hs => overlap s ⟨hs.1, hs.2.1, hs.1.2⟩) t ht aya N tW
            U rfl E agZ hagree cnz i ⟨y, hy⟩ fWS
        have hepsilon : H.epsilon = F.parameters.epsilon := by
          rw [old.aaX, hp.ayk]
          exact hHe
        have hconstant : H.aan ≤ F.parameters.C := by
          rw [old.C_eq, hp.ayk]
          exact hHC
        exact pEm H hepsilon hconstant (by simpa only [hcenter] using lP)
  have dPe : t ∈ cCi F O r :=
    ⟨⟨hT0.trans ht.1, ht.2⟩, x, hscalar, hnot⟩
  have hbound : ∀ s ∈ cCi F O r, t ≤ s :=
    pEj aya
  have hinf : t = sInf (cCi F O r) :=
    le_antisymm (le_csInf ⟨t, dPe⟩ hbound) (csInf_le ⟨t, hbound⟩ dPe)
  exact ⟨t, ht, hinf, aya, x, hscalar, hnot⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}}
private local instance (G : ab9 V (acV ⊤)) :
    Qb G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance (G : ab9 V (acV ⊤)) :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance (G : ab9 V (acV ⊤)) :
    Qd (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQt
    (P : alX.{u}) (S : afB.{u})
    (G : ab9 V (acV ⊤))
    (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    {kappa C : ℝ} (aaS : 0 < kappa)
    (hnc : cCy G.limit kappa) (hC : C ≤ S.setup.C) :
    letI : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
    let K : oz 3 G.limit.rS.carrier :=
      (exB P.m04 G.limit kappa aaS hnc).certificate.solution
    ∀ _N : d94 K 0 C,
      ∀ᶠ k in atTop,
        ∃ ht : (V.base (G.subsequence k)).1 ∈ (V.flow (G.subsequence k)).interval,
          ajR (F (G.subsequence k))
            (V.base (G.subsequence k)).1
            ((R (G.subsequence k)).forward _ ht (V.base (G.subsequence k)).2)
            S.setup.epsilon S.setup.C := by
  let : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
  dsimp only
  intro N
  filter_upwards [xQu G P F R aaS hnc N]
    with k hk
  obtain ⟨fnL, _hcarrier, hx⟩ := hk
  let f := bll G F R k
  let l2r := xQv
    ((F (G.subsequence k)).connection
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
    (V.scale (G.subsequence k)) (V.aez (G.subsequence k)) fnL
  have c2S : ajR (F (G.subsequence k))
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k))
      (f G.limit.base) S.setup.epsilon S.setup.C :=
    ajR.component (pIC l2r hC) hx
  have hzero : 0 ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  have ht : (V.base (G.subsequence k)).1 ∈ (V.flow (G.subsequence k)).interval := by
    simpa only [zero_div, add_zero] using dU0 G k
  have hbase : (G.embedding k).aaF 0 hzero G.limit.base = V.base (G.subsequence k) := by
    simpa only [abI.aaF, zero_div, add_zero] using
      G.ay7 k hzero
  have hpoint := gIG (G.embedding k)
    (G.exhaustion.ak0 k) (R (G.subsequence k)) 0 hzero
    (dU0 G k) G.limit.base
    (V.base (G.subsequence k)) ht hbase
  have a85 := congrArg
    (fun p : (t : ℝ) × ((F (G.subsequence k)).slice t).carrier =>
      ajR (F (G.subsequence k)) p.1 p.2 S.setup.epsilon S.setup.C) hpoint
  exact ⟨ht, a85.mp c2S⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
local notation "V" => aDa F W history zG ajo
  ajD al4 alf
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance affR : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance affS : Qc
    (Qa ℝ (Fin 3)) G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance affT : Qd (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
theorem xNT
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : ℕ → afC S.constants) (O : ∀ k, adG (F k))
    (hH : 0 < H) (hfinite : H ≠ ⊤)
    (awR : ∀ k, (F k).n5 = S.setup.n5)
    (aPY : ∀ k, (F k).aj5 = S.constants)
    (bli : ∀ k, (F k).parameters.epsilon = S.setup.epsilon ∧
      (F k).parameters.C = S.setup.C)
    (hBase : ∀ k, zG k ∈ Ico (wO (p k).i) (O k).H)
    (awX : ∀ k, ai7 (F k))
    (nO : ℕ → ℝ) (aCi : ∀ k, (nO k)⁻¹ ^ 2 ≤ (V).scale k)
    (auz : ∀ k, apl (F k) (Ico 0 (zG k)) (nO k))
    (aGp : ∀ k, ∀ t ∈ abg (O k) ∩
        Ico (wO ((p k).i - 1)) (O k).H,
      (F k).parameters.delta t ≤ B.delta S.setup.n5 S.constants)
    {B0 : ℝ} (yP : ∀ x : G.limit.carrier.carrier,
      (G.limit.flow.connection 0).iQ x ≤ B0)
    (R : ℝ) (hR : 0 < R) :
    let U := (G.limit.flow.metric 0).ball G.limit.base R
    ∃ d L D : ℝ, 0 < d ∧ d ≤ 1 / 4 ∧ 1 ≤ L ∧ 0 < D ∧
      let c := -H.toReal + d / 4
      ∃ hc : c ∈ acV H, c < 0 ∧
      ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
        ∃ hI : Icc c 0 ⊆ Icc (-G.exhaustion.time k) 0,
          U ⊆ G.exhaustion.space k ∧
          ∃ (b : ℝ) (hb : b ∈ Icc (c - 2 * d) c),
            ∃ E : rJ (F (G.subsequence k)) G.limit.rS
                (zG (G.subsequence k)) ((V).scale (G.subsequence k))
                (Icc b 0) (U),
              (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0),
                ∀ x ∈ U,
                  E.forward s hs' x = (history (G.subsequence k)).history.forward
                    (zG (G.subsequence k) + s / (V).scale (G.subsequence k))
                    (bei G k s (hI hs))
                    ((G.embedding k).forward s (hI hs) x)) ∧
              (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0),
                ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 3) x,
                  E.abL s hs' x v w =
                    (G.embedding k).abL s (hI hs) x v w) ∧
              (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U,
                ((F (G.subsequence k)).connection
                  (zG (G.subsequence k) + s / (V).scale (G.subsequence k))).aF
                    (E.forward s hs x) ≤ 4 * L * (V).scale (G.subsequence k) ∧
                |((F (G.subsequence k)).connection
                  (zG (G.subsequence k) +
                    s / (V).scale (G.subsequence k))).iQ
                    (E.forward s hs x)| ≤ (13 * max (4 * L) 1) * (V).scale (G.subsequence k) ∧
                ((F (G.subsequence k)).connection
                  (zG (G.subsequence k) +
                    s / (V).scale (G.subsequence k))).agn
                    (E.forward s hs x) ≤ eta * (V).scale (G.subsequence k)) ∧
              (∀ contact ∈ U, ∀ x ∈ U,
                ((F (G.subsequence k)).metric
                  (zG (G.subsequence k) + b / (V).scale (G.subsequence k))).edist
                  (E.forward b ⟨le_rfl, hb.2.trans hc.1⟩ contact)
                  (E.forward b ⟨le_rfl, hb.2.trans hc.1⟩ x) ≤
                    ENNReal.ofReal (D / Real.sqrt ((V).scale (G.subsequence k)))) ∧
              (b < -H.toReal - d / 2 ∨ b ∈ Icc (c - d) c ∧
                ∃ aAm : zG (G.subsequence k) + b / (V).scale (G.subsequence k) ∈
                    (F (G.subsequence k)).lG,
                  ∀ [Nonempty ((F (G.subsequence k)).slice
                      (zG (G.subsequence k) + b / (V).scale (G.subsequence k))).carrier],
                    ∃ i : Fin ((F (G.subsequence k)).event
                      (zG (G.subsequence k) +
                        b / (V).scale (G.subsequence k)) aAm).w6,
                      Set.Nonempty (E.forward b ⟨le_rfl, hb.2.trans (by
                        exact hc.1)⟩ ''
                          U ∩
                        (((F (G.subsequence k)).event
                          (zG (G.subsequence k) + b / (V).scale (G.subsequence k))
                            aAm).caps i).carrier)) := by
  intro U
  let : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
  let : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
  let : ConnectedSpace G.limit.carrier.carrier := G.limit.connectedSpace
  let g := G.limit.flow.metric 0
  have hU : IsOpen U := M04.bcl g G.limit.base R
  have eVt : IsCompact (closure U) :=
    Proofs.M09.bri g (G.limit.complete 0 G.limit.zero_mem)
      G.limit.base R
  have ddI : G.limit.base ∈ U := by
    change g.edist G.limit.base G.limit.base < ENNReal.ofReal R
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hR
  obtain ⟨d, L, hd, aZL, hL, hc, a9Y, search⟩ :=
    xNU F W history zG ajo
      ajD al4 alf G P S B p O hH hfinite awR aPY bli
      hBase awX nO aCi auz aGp yP U hU eVt
        ⟨G.limit.base, ddI⟩
  let c := -H.toReal + d / 4
  let K := 13 * max (4 * L) 1
  let T := H.toReal + 1
  let D := 2 * Real.sqrt (2 * Real.exp (6 * K * T)) * R
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨d, L, D, hd, aZL, hL, hD, hc, a9Y, ?_⟩
  intro eta jh
  filter_upwards [search eta jh, pNU G eVt]
    with k hk hzero
  obtain ⟨hI, oD, b, hb, E, hmap, d7, hbounds, hstop⟩ := hk
  refine ⟨hI, oD, b, hb, E, hmap, d7, hbounds, ?_, hstop⟩
  have aoM : b ∈ Icc (-T) 0 := by
    refine ⟨?_, hb.2.trans hc.1⟩
    change -(H.toReal + 1) ≤ b
    have hlo : -H.toReal + d / 4 - 2 * d ≤ b := hb.1
    linarith only [hlo, aZL]
  have hRm (s : ℝ) (hs : s ∈ Icc b 0) (x : G.limit.carrier.carrier) (hx : x ∈ U) :
      ((F (G.subsequence k)).connection
        (zG (G.subsequence k) + s / (V).scale (G.subsequence k))).iQ
          (E.forward s hs x) ≤ K * (V).scale (G.subsequence k) :=
    (le_abs_self _).trans (hbounds s hs x hx).2.1
  have xNV (x : G.limit.carrier.carrier) (hx : x ∈ U)
      (v : TangentSpace (𝓡 3) x) :
      E.abL 0 ⟨aoM.2, le_rfl⟩ x v v ≤ 2 * g.inner x v v := by
    rw [d7 0 ⟨a9Y.le, le_rfl⟩ ⟨aoM.2, le_rfl⟩ x hx v v]
    exact (hzero.2 x (subset_closure hx) v).2
  exact pN2 (F := F (G.subsequence k))
    (C := G.limit.rS) ⟨P.m04, P.m13.a4h⟩
    (awX (G.subsequence k)) g G.limit.base hR hK aoM E hRm xNV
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
private noncomputable local instance afhU :
    Qh (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afhV :
    Ql ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afhW :
    Qh V := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afhX :
    Ql ℝ V := ContinuousLinearMap.toNormedSpace
variable {S : aew.{u}} {H : ℝ≥0∞}
  (G : ab9 S (acV H))
private local instance afhY :
    Qb G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance afhZ :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afh0 :
    Qd (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xPk (P : alX.{u})
    {d K : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hc : -H.toReal + d / 4 ∈ acV H) (j : ℕ)
    (q : G.limit.rS.carrier) (hq : q ∈ G.exhaustion.space j) :
    let U : TopologicalSpace.Opens G.limit.rS.carrier :=
      ⟨G.exhaustion.space j, G.exhaustion.ak0 j⟩;
    -d / 4 ∈ Ioo (-((3 * d / 4) / 2)) 0 ∧
      -d / 4 + (-H.toReal + d / 4) = -H.toReal ∧
      ∃ R ρ : ℝ, 0 < ρ ∧ 2 * ρ < R ∧
        ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E U ∞,
          Φ.source = Metric.ball 0 R ∧ Φ 0 = ⟨q, hq⟩ ∧
          (∀ z ∈ Metric.ball 0 R,
            (Φ z).val = (extChartAt (𝓡 3) q).symm ((extChartAt (𝓡 3) q) q + z)) ∧
          ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
            ∀ ht : -H.toReal + d / 4 ∈ Icc (-G.exhaustion.time k) 0,
              ∀ A : bY 3 U (Icc (-(H.toReal + d / 2)) 0),
                (∀ s ∈ Icc (-(H.toReal + d / 2)) 0, ∀ x : U,
                  |(A.connection s).iQ x| ≤ K) →
                (∀ (x : U) (v w : TangentSpace (𝓡 3) x),
                  (A.metric (-H.toReal + d / 4)).inner x v w =
                    (G.embedding k).abL (-H.toReal + d / 4) ht x.val
                      (mfderiv (𝓡 3) (𝓡 3)
                        (Subtype.val : U → G.limit.rS.carrier) x v)
                      (mfderiv (𝓡 3) (𝓡 3)
                        (Subtype.val : U → G.limit.rS.carrier) x w)) →
                ∀ s ∈ Ioo (-((3 * d / 4) / 2)) 0, ∀ z ∈ Metric.closedBall 0 ρ,
                  ‖iteratedFDeriv ℝ m (fun p : ℝ × E =>
                    (A.metric (p.1 + (-H.toReal + d / 4))).c7
                      Φ p.2) (s, z)‖ ≤ B := by
  classical
  let U : TopologicalSpace.Opens G.limit.rS.carrier :=
    ⟨G.exhaustion.space j, G.exhaustion.ak0 j⟩
  let c := -H.toReal + d / 4
  let : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
  let : SecondCountableTopology G.limit.carrier.carrier :=
    G.limit.carrier.abd
  obtain ⟨R, ρ, hρ, hρR, Φ, hsource, hzero, hmap, a0, b0, ha0, hb0, axB⟩ :=
    xNW G P c hc j q hq
  let Candidates := {a : ℕ × bY 3 U (Icc (-(H.toReal + d / 2)) 0) //
    (∀ s ∈ Icc (-(H.toReal + d / 2)) 0, ∀ x : U,
      |(a.2.connection s).iQ x| ≤ K) ∧
    ∃ ht : c ∈ Icc (-G.exhaustion.time a.1) 0,
      ∀ (x : U) (v w : TangentSpace (𝓡 3) x),
        (a.2.metric c).inner x v w = (G.embedding a.1).abL c ht x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) x w)}
  let l : Filter Candidates := Filter.comap (fun a : Candidates => a.val.1) atTop
  have is0 : ∀ a : Candidates, ∃ A : bY 3 U (Icc (-(3 * d / 4)) 0),
      (∀ s, A.metric s = a.val.2.metric (s + c)) ∧
      (∀ s ∈ Icc (-(3 * d / 4)) 0, ∀ x : U,
        |(A.connection s).iQ x| ≤ K) ∧
      A.metric 0 = a.val.2.metric c := by
    intro a
    obtain ⟨A, d7, _hnorm, kq, yP, _hmem, _hclock⟩ :=
      pN8 hd hc.1 a.val.2 a.property.1
    exact ⟨A, d7, kq, yP⟩
  choose A d7 kq pOo using is0
  have z8 : ∀ᶠ a in l, ∀ s ∈ Icc (-(3 * d / 4)) 0,
      ∀ x ∈ Φ '' Metric.ball 0 R, ((A a).connection s).iQ x ≤ K :=
    Filter.Eventually.of_forall fun a s hs x _ =>
      (le_abs_self _).trans (kq a s hs x)
  obtain ⟨_Z0, _hZ0, xPl⟩ := axB 0
  have afR : ∀ᶠ a in l, ∀ z ∈ Metric.closedBall 0 (2 * ρ), ∀ v : E,
      a0 * ‖v‖ ^ 2 ≤ ((A a).metric 0).c7 Φ z v v ∧
        ((A a).metric 0).c7 Φ z v v ≤ b0 * ‖v‖ ^ 2 := by
    apply Filter.eventually_comap.mpr
    filter_upwards [xPl] with k hk a hak
    subst k
    obtain ⟨_ht, _hspace, hb⟩ := hk
    obtain ⟨ht, yA⟩ := a.property.2
    rw [pOo a]
    exact (hb _ yA).1
  have yP : ∀ m : ℕ, ∃ Z : ℝ, 1 ≤ Z ∧ ∀ᶠ a in l,
      ∀ z ∈ Metric.closedBall 0 ρ, ∀ n ≤ m,
        ‖iteratedFDeriv ℝ n (((A a).metric 0).c7 Φ) z‖ ≤ Z := by
    intro m
    obtain ⟨Z, hZ, htail⟩ := axB m
    refine ⟨Z, hZ, Filter.eventually_comap.mpr ?_⟩
    filter_upwards [htail] with k hk a hak
    subst k
    obtain ⟨_ht, _hspace, hb⟩ := hk
    obtain ⟨ht, yA⟩ := a.property.2
    rw [pOo a]
    exact (hb _ yA).2
  let f := fun a : Candidates => fun p : ℝ × E =>
    (a.val.2.metric (p.1 + c)).c7 Φ p.2
  have adD : ∀ᶠ a in l, EqOn (f a)
      (fun p : ℝ × E => ((A a).metric p.1).c7 Φ p.2)
      (Ioo (-(3 * d / 4)) 0 ×ˢ Metric.ball 0 R) := by
    apply Filter.Eventually.of_forall
    intro a p _hp
    dsimp only [f]
    rw [d7 a p.1]
  refine ⟨⟨by linarith, by linarith⟩, by ring, R, ρ, hρ, hρR, Φ,
    hsource, hzero, hmap, ?_⟩
  intro m
  obtain ⟨B, hB, hbound⟩ := xPm l (fun _ => U) P.m04
    (by linarith : 0 < 3 * d / 4) hK hρ hρR ha0 hb0 A (fun _ => Φ)
    (fun _ => hsource) z8 afR yP f adD m
  refine ⟨B, hB, ?_⟩
  filter_upwards [Filter.eventually_comap.mp hbound] with k hk ht F hF yA
  let a : Candidates := ⟨(k, F), hF, ht, yA⟩
  exact hk a rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xKQ
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ A V : ℝ, 1 ≤ A ∧ 0 < V ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          wO p.i < O.H → O.H ≤ wO (p.i + 1) →
          apF p F O → ayj F → ai7 F →
          aIo F (abg O) →
          aJk p F O nO cutoff →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
        ∀ b T : ℝ, b < T → T - b ≤ (p.r (Fin.last p.i)) ^ 2 / (32 * A) →
          T ∈ Icc (wO p.i - 1 / 128) (wO p.i) →
          Icc b T ⊆ abg O →
        ∀ U : TopologicalSpace.Opens (F.slice T).carrier,
          Qi (U : Set (F.slice T).carrier) →
          IsConnected (U : Set (F.slice T).carrier) →
        ∀ (e : rJ F (F.slice T) T 1 (Icc (b - T) 0) U)
          (G : bY 3 U (Icc b T)),
          (∀ s (hs : s ∈ Icc (b - T) 0) (y : U) (v w : Qf (𝓡 3) y),
            (F.metric (T + s / 1)).inner (e.forward s hs y.val)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) =
                (G.metric (T + s / 1)).inner y v w) →
          (∀ s (hs : s ∈ Icc (b - T) 0) (y : U),
            (G.connection (T + s / 1)).aF y =
              (F.connection (T + s / 1)).aF (e.forward s hs y.val)) →
          (∀ t ∈ Icc b T, ∀ y : U, ∀ v w : Qf (𝓡 3) y,
            0 ≤ (G.connection t).jW y v w v w) →
          ∀ hs : b - T ∈ Icc (b - T) 0,
            (∀ q : U,
              ¬ auT F (T + (b - T) / 1) (e.forward (b - T) hs q.val) ∨
                ∃ hT : T + (b - T) / 1 ∈ F.lG,
                  ∀ [Nonempty (F.slice (T + (b - T) / 1)).carrier],
                    ∃ i : Fin (F.event (T + (b - T) / 1) hT).w6,
                      (connectedComponent (e.forward (b - T) hs q.val) ∩
                        ((F.event (T + (b - T) / 1) hT).caps i).carrier).Nonempty) →
          ∀ x : U, ∃ tau : ℝ, 3 * (T - b) / 4 ≤ tau ∧ tau < T - b ∧
            ∃ E : Set U, IsOpen E ∧
              (∀ y ∈ E, aat G T x y tau ≤ 2) ∧
              ENNReal.ofReal (V * Real.sqrt (T - b) ^ 3) ≤
                m7 (G.metric (T - tau)) E := by
  obtain ⟨A, alpha, B, hA, aal, _halphaHalf, hB, joint⟩ :=
    pM6 P S p hp
  obtain ⟨ixN, ixO, birth⟩ :=
    xKR P S p hp hA aal hB
  let V := Real.exp (-6 * B) * ixN
  refine ⟨A, V, hA, mul_pos (Real.exp_pos _) ixO, ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, bT6, ixP⟩ := birth nO aqL akr
  refine ⟨cutoff, aix, bT6, ?_⟩
  intro F O aFL dFh old admissible amQ policy scales overlap
    b T hbT aRM hT auN U hcompact hconnected e G metric scalar hsec bME ahL x
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  obtain ⟨v, q, hv, dqO, dqP, access, aoM, ixQ⟩ :=
    joint F O old b T hbT aRM hT.2 auN U hcompact hconnected e G metric scalar hsec x
  have hd : 0 < T - b := sub_pos.mpr hbT
  have alA : 0 < v := (mul_pos aal hd).trans_le hv.1
  have agt : 0 < A := zero_lt_one.trans_le hA
  let R := Real.sqrt (alpha * (T - b)) / (4 * A)
  have hR : 0 < R := by dsimp only [R]; positivity
  have lB : T + (b - T) / 1 = b := by simp
  have d7 (y : U) (v w : Qf (𝓡 3) y) :
      (G.metric b).inner y v w =
        (F.metric (T + (b - T) / 1)).inner (e.forward (b - T) bME y.val)
          (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward (b - T) bME z.val) y v)
          (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward (b - T) bME z.val) y w) :=
    ((metric (b - T) bME y v w).trans
      (congrArg (fun t => (G.metric t).inner y v w) lB)).symm
  have hscalar (y : U) : (G.connection b).aF y =
      (F.connection (T + (b - T) / 1)).aF
        (e.forward (b - T) bME y.val) :=
    (congrArg (fun t => (G.connection t).aF y) lB).symm.trans
      (scalar (b - T) bME y)
  have aMu : T + (b - T) / 1 + (T - b) ∈
      Icc (wO p.i - 1 / 128) (wO p.i) := by
    simpa only [lB, add_sub_cancel] using hT
  have ixR := ixP F O aFL dFh old admissible amQ policy scales overlap
    (F.slice T) T 1 (Icc (b - T) 0) U hcompact e (b - T) bME
    (T - b) hd aRM aMu (G.metric b) (G.connection b) d7 hscalar q
    (fun y hy => dqO y (subset_closure hy)) (ahL q)
  have hJ : Icc b (b + v) ⊆ Icc b T := by
    apply Icc_subset_Icc le_rfl
    linarith only [hv.2, hbT]
  have hmid := l1y G q hd (zero_le_one.trans hB) hR
    alA.le hv.2 hJ (fun t ht => hsec t (hJ ht)) dqP ixR
  let E := (G.metric (b + v / 2)).ball q (R / 2)
  have hE : IsOpen E := isOpen_Iio.preimage
    ((M36.cnk (G.metric (b + v / 2))).comp
      (continuous_const.prodMk continuous_id))
  refine ⟨T - b - v / 2, aoM, ixQ, E, hE, access, ?_⟩
  have ixS : T - (T - b - v / 2) = b + v / 2 := by ring
  simpa only [ixS, V, mul_assoc] using hmid
theorem xKS
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ A kappa : ℝ, 1 ≤ A ∧ 0 < kappa ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          wO p.i < O.H → O.H ≤ wO (p.i + 1) →
          apF p F O → ayj F → ai7 F →
          aIo F (abg O) →
          aJk p F O nO cutoff →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
        ∀ T a : ℝ, a < 0 → -a ≤ (p.r (Fin.last p.i)) ^ 2 / (32 * A) →
          T ∈ Icc (wO p.i - 1 / 128) (wO p.i) →
          Icc (T + a) T ⊆ abg O →
        ∀ U : TopologicalSpace.Opens (F.slice T).carrier,
          Qi (U : Set (F.slice T).carrier) →
          IsConnected (U : Set (F.slice T).carrier) →
        ∀ (e : rJ F (F.slice T) T 1 (Icc a 0) U),
          (∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y) →
        ∀ G : bY 3 U (Icc (T + a) T),
          (∀ s (hs : s ∈ Icc a 0) (y : U) (v w : Qf (𝓡 3) y),
            (F.metric (T + s / 1)).inner (e.forward s hs y.val)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) =
                (G.metric (T + s / 1)).inner y v w) →
          (∀ s (hs : s ∈ Icc a 0) (y : U),
            (G.connection (T + s / 1)).aF y =
              (F.connection (T + s / 1)).aF (e.forward s hs y.val)) →
          (∀ s (hs : s ∈ Icc a 0) (y : U),
            (G.connection (T + s / 1)).iQ y =
              (F.connection (T + s / 1)).iQ (e.forward s hs y.val)) →
          (∀ t ∈ Icc (T + a) T, ∀ y : U, ∀ v w : Qf (𝓡 3) y,
            0 ≤ (G.connection t).jW y v w v w) →
          ∀ hs : a ∈ Icc a 0,
            (∀ q : U,
              ¬ auT F (T + a / 1) (e.forward a hs q.val) ∨
                ∃ hT : T + a / 1 ∈ F.lG,
                  ∀ [Nonempty (F.slice (T + a / 1)).carrier],
                    ∃ i : Fin (F.event (T + a / 1) hT).w6,
                      (connectedComponent (e.forward a hs q.val) ∩
                        ((F.event (T + a / 1) hT).caps i).carrier).Nonempty) →
          ∀ (x : U) (r : ℝ), 0 < r → r ^ 2 ≤ 8 * (-a) →
          ∀ test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
            ((F.metric T).ball x.val r),
            (∀ hs y, y ∈ (F.metric T).ball x.val r → HEq (test.forward 0 hs y) y) →
            (∀ s (hs : s ∈ Icc (-r ^ 2) 0), ∀ y ∈ (F.metric T).ball x.val r,
              (F.connection (T + s / 1)).iQ (test.forward s hs y) ≤ r⁻¹ ^ 2) →
            ENNReal.ofReal (kappa * r ^ 3) ≤
              m7 (F.metric T) ((F.metric T).ball x.val r) := by
  obtain ⟨A, V, hA, hV, accessible⟩ := xKQ P S p hp
  obtain ⟨Q⟩ := P.m15.uniform 1 2 V (by norm_num) (by norm_num) hV
  refine ⟨A, Q.kappa / 64, hA, div_pos Q.aqS (by norm_num), ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, bT6, seeds⟩ := accessible nO aqL akr
  refine ⟨cutoff, aix, bT6, ?_⟩
  intro F O aFL dFh old admissible amQ policy scales overlap
    T a ha aRM hT auN U hcompact hconnected e he G
    d7 hscalar hnorm hsec bME ahL x r hr hsize test agZ kq
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  let : Qo U := isConnected_iff_connectedSpace.mp hconnected
  have lB : T + a - T = a := by ring
  have aoM : T - (T + a) = -a := by ring
  have hsub : Icc (T + a - T) 0 ⊆ Icc a 0 := by rw [lB]
  let e' := e.restrict hsub ordConnected_Icc (Subset.refl (U : Set (F.slice T).carrier))
  have ixT (s : ℝ) (hs : s ∈ Icc a 0) (hsa : s = a) : ∀ q : U,
      ¬ auT F (T + s / 1) (e.forward s hs q.val) ∨
      ∃ hT : T + s / 1 ∈ F.lG,
        ∀ [Nonempty (F.slice (T + s / 1)).carrier],
          ∃ i : Fin (F.event (T + s / 1) hT).w6,
            (connectedComponent (e.forward s hs q.val) ∩
                ((F.event (T + s / 1) hT).caps i).carrier).Nonempty := by
    subst s
    exact ahL
  obtain ⟨tau, hlo, kB, E, hE, cb4, z9⟩ :=
    seeds F O aFL dFh old admissible amQ policy scales overlap
      (T + a) T (by linarith) (by rwa [aoM]) hT auN U hcompact hconnected
      e' G (fun s hs => d7 s (hsub hs)) (fun s hs => hscalar s (hsub hs)) hsec
      (by rw [lB]; exact bME)
      (ixT (T + a - T) (by rwa [lB]) lB) x
  exact l0O P.m12 P.m13 P.m14 P.ordinary Q
    ha U e he G d7 hnorm x (by rwa [aoM] at kB) (by rwa [aoM] at hlo)
    E hE cb4 (by rwa [aoM] at z9) hr hsize test agZ kq
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je wI
theorem xIc
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          bMw p O →
          apF p F O → ayj F → ai7 F →
          aIo F (abg O) →
          aJk p F O nO cutoff →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
          ∀ T : ℝ, T = wO p.i →
            ∀ x : (F.slice T).carrier, ∀ r : ℝ, 0 < r → r ≤ p.setup.epsilon →
              ∀ test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
                ((F.metric T).ball x r),
                (∀ hs y, y ∈ (F.metric T).ball x r → HEq (test.forward 0 hs y) y) →
                (∀ s hs y, y ∈ (F.metric T).ball x r →
                  (F.connection (T + s / 1)).iQ
                    (test.forward s hs y) ≤ r⁻¹ ^ 2) →
                ENNReal.ofReal (k * r ^ 3) ≤
                  m7 (F.metric T) ((F.metric T).ball x r) := by
  classical
  obtain ⟨A, fnB, hA, ixB, ixC⟩ := xKP P S p hp
  let rho := p.r (Fin.last p.i)
  let g := rho ^ 2 / (32 * A)
  have jD : 0 < rho := p.r_pos _
  have agt : 0 < A := zero_lt_one.trans_le hA
  have hg : 0 < g := by dsimp only [g]; positivity
  obtain ⟨cnM, dFc, older⟩ := l1w P S p hp hg
  let k := min (p.kappa (Fin.last p.i) / 512) (min fnB cnM)
  refine ⟨k, lt_min (div_pos (p.aqS _) (by norm_num)) (lt_min ixB dFc), ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, bT6, ixD⟩ := ixC nO aqL akr
  refine ⟨cutoff, aix, bT6, ?_⟩
  intro F O cJ0 old admissible amQ policy scales overlap T dbj x r hr b61
    test agZ kq
  have hTO : T ∈ Ico (wO p.i) O.H := by
    rw [dbj]
    exact ⟨le_rfl, cJ0.1⟩
  have hT : 0 < T := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 32)
    (bro p.i)).trans_le hTO.1
  have fYv : T ∈ abg O := ⟨hT.le, hTO.2⟩
  have hTF := O.adn fYv
  have hmono (k' : ℝ) (hle : k ≤ k')
      (hv : ENNReal.ofReal (k' * r ^ 3) ≤
        m7 (F.metric T) ((F.metric T).ball x r)) :
      ENNReal.ofReal (k * r ^ 3) ≤
        m7 (F.metric T) ((F.metric T).ball x r) :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (pow_nonneg hr.le 3))).trans hv
  have apn : x ∈ (F.metric T).ball x r := by
    change (F.metric T).edist x x < ENNReal.ofReal r
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hr
  have hs0 : -r ^ 2 / 8 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hr)) (by norm_num)
  have hsub : Icc (-r ^ 2 / 8) 0 ⊆ Icc (-r ^ 2) 0 :=
    Icc_subset_Icc (by nlinarith [sq_nonneg r]) le_rfl
  have ko : Icc (T + (-r ^ 2 / 8)) T ⊆ abg O := by
    intro t ht
    have u7 : t - T ∈ Icc (-r ^ 2 / 8) 0 :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htF : t ∈ F.vO := by
      simpa only [div_one, add_sub_cancel] using
        test.afN (mem_image_of_mem _ (hsub u7))
    exact ⟨F.ao7 htF, ht.2.trans_lt hTO.2⟩
  have ecI : -r ^ 2 / 8 ∈ Icc (-r ^ 2) 0 := hsub ⟨le_rfl, hs0.le⟩
  by_cases dUV : auT F (T + (-r ^ 2 / 8) / 1)
      (test.forward (-r ^ 2 / 8) ecI x)
  · have gIp : auT F T x := by
      have hzero : (0 : ℝ) ∈ Icc (-r ^ 2) 0 := ⟨by nlinarith [sq_nonneg r], le_rfl⟩
      have h := iuZ test apn ecI hzero hs0.le dUV
      have hpoint : (⟨T + 0 / 1, test.forward 0 hzero x⟩ :
          (t : ℝ) × (F.slice t).carrier) = ⟨T, x⟩ :=
        Sigma.ext (by simp) (agZ hzero x apn)
      exact (congrArg (fun q : (t : ℝ) × (F.slice t).carrier =>
        auT F q.1 q.2) hpoint).mp h
    obtain ⟨U, _hU, hcompact, hconnected, hxU, b, hb, e, dFg, birth⟩ :=
      jUR F hTF x
    have fnC := l0T P.m04 policy
      hsub ko test agZ x apn hs0.le dUV U hcompact hconnected hxU
      e hb.2 dFg birth
    obtain ⟨a, ha, G, d, agree, fnD, cnP, nonnegative, before, dUU⟩ :=
      jUV P (fnC.trans_lt hs0) U hcompact hconnected
        ⟨x, hxU⟩ e dFg gIp
    have ixE := l0V hsub test agZ x apn
      hs0.le dUV U hxU e dFg fnC before
    have eVp := jUW U hcompact hconnected e d hb.2
      agree dUU birth
    by_cases aRM : -a ≤ g
    · have auN : Icc (T + a) T ⊆ abg O := by
        intro t ht
        exact ⟨by linarith [hb.1, ha.1, ht.1], ht.2.trans_lt hTO.2⟩
      have hbound : -a ≤ rho ^ 2 / 32 := aRM.trans
        (div_le_div_of_nonneg_left (sq_nonneg rho) (by norm_num) (by linarith only [hA]))
      have azm : rho ≤ 1 / 200 :=
        (p.bd5 _).trans (p.setup.a3g.trans (min_le_left _ _))
      have ixF : 0 < T + a / 1 := by
        have hTi := bro p.i
        simp only [div_one]
        nlinarith only [hbound, azm, jD, hTi, hTO.1]
      have ahL := fun y : U => (eVp ⟨le_rfl, ha.2.le⟩ y).resolve_left
        (ne_of_gt ixF)
      exact hmono fnB ((min_le_right _ _).trans (min_le_left _ _))
        (ixD F O cJ0.1 cJ0.2 old admissible amQ policy scales overlap
          T a ha.2 aRM dbj auN U hcompact hconnected d fnD G
          (fun s hs y => (cnP s hs y).1) (fun s hs y => (cnP s hs y).2.1)
          (fun s hs y => (cnP s hs y).2.2) nonnegative ⟨le_rfl, ha.2.le⟩ ahL
          ⟨x, hxU⟩ r hr (by linarith only [ixE]) test agZ kq)
    · have aoM : g ≤ -a := (lt_of_not_ge aRM).le
      have l1x : T + a ≤ wO p.i - g := by
        rw [dbj]
        linarith only [aoM]
      exact hmono cnM ((min_le_right _ _).trans (min_le_right _ _))
        (older F O old amQ policy T a hTO.2.le (hTO.2.le.trans cJ0.2)
          aoM l1x U hcompact hconnected d fnD G
          (fun s hs y => (cnP s hs y).1) (fun s hs y => (cnP s hs y).2.1)
          (fun s hs y => (cnP s hs y).2.2) nonnegative eVp
          ⟨x, hxU⟩ r hr b61 test agZ kq)
  · have aFd : T + (-r ^ 2 / 8) / 1 ∈
        abg O ∩ cu7 p := by
      have auN : T + (-r ^ 2 / 8) / 1 ∈ abg O := by
        apply ko
        simp only [div_one]
        exact ⟨le_rfl, by linarith only [hs0]⟩
      refine ⟨auN, auN.1, ?_⟩
      simp only [div_one]
      linarith only [hs0, dbj]
    have hre : r ≤ F.parameters.epsilon := by rwa [old.aaX]
    exact hmono (p.kappa (Fin.last p.i) / 512) (min_le_left _ _)
      (ixx P (ixv old le_rfl)
        x hr hre test agZ kq ecI le_rfl aFd dUV)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xJZ
    (P : alX.{u}) (S : afB.{u})
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p) :
    ∃ A kappa : ℝ, 1 ≤ A ∧ 0 < kappa ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          wI.a4C p nO cutoff F O →
        ∀ T a : ℝ, a < 0 → -a ≤ nO ^ 2 / (32 * A) →
          T ∈ Ico (wO p.i) O.H →
          Icc (T + a) T ⊆ abg O →
        ∀ U : TopologicalSpace.Opens (F.slice T).carrier,
          Qi (U : Set (F.slice T).carrier) →
          IsConnected (U : Set (F.slice T).carrier) →
        ∀ (e : rJ F (F.slice T) T 1 (Icc a 0) U),
          (∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y) →
        ∀ G : bY 3 U (Icc (T + a) T),
          (∀ s (hs : s ∈ Icc a 0) (y : U) (v w : Qf (𝓡 3) y),
            (F.metric (T + s / 1)).inner (e.forward s hs y.val)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) =
                (G.metric (T + s / 1)).inner y v w) →
          (∀ s (hs : s ∈ Icc a 0) (y : U),
            (G.connection (T + s / 1)).aF y =
              (F.connection (T + s / 1)).aF (e.forward s hs y.val)) →
          (∀ s (hs : s ∈ Icc a 0) (y : U),
            (G.connection (T + s / 1)).iQ y =
              (F.connection (T + s / 1)).iQ (e.forward s hs y.val)) →
          (∀ t ∈ Icc (T + a) T, ∀ y : U, ∀ v w : Qf (𝓡 3) y,
            0 ≤ (G.connection t).jW y v w v w) →
          ∀ hs : a ∈ Icc a 0,
            (∀ q : U,
              ¬ auT F (T + a / 1) (e.forward a hs q.val) ∨
                ∃ hT : T + a / 1 ∈ F.lG,
                  ∀ [Nonempty (F.slice (T + a / 1)).carrier],
                    ∃ i : Fin (F.event (T + a / 1) hT).w6,
                      (connectedComponent (e.forward a hs q.val) ∩
                        ((F.event (T + a / 1) hT).caps i).carrier).Nonempty) →
          ∀ (x : U) (r : ℝ), 0 < r → r ^ 2 ≤ 8 * (-a) →
          ∀ test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
            ((F.metric T).ball x.val r),
            (∀ hs y, y ∈ (F.metric T).ball x.val r → HEq (test.forward 0 hs y) y) →
            (∀ s (hs : s ∈ Icc (-r ^ 2) 0), ∀ y ∈ (F.metric T).ball x.val r,
              (F.connection (T + s / 1)).iQ (test.forward s hs y) ≤ r⁻¹ ^ 2) →
            ENNReal.ofReal (kappa * r ^ 3) ≤
              m7 (F.metric T) ((F.metric T).ball x.val r) := by
  obtain ⟨A, V, hA, hV, accessible⟩ := xLq P S N p hp
  obtain ⟨Q⟩ := P.m15.uniform 1 2 V (by norm_num) (by norm_num) hV
  refine ⟨A, Q.kappa / 64, hA, div_pos Q.aqS (by norm_num), ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, bT6, seeds⟩ := accessible nO aqL akr
  refine ⟨cutoff, aix, bT6, ?_⟩
  intro F O inputs T a ha aRM hT auN U hcompact hconnected e he G
    d7 hscalar hnorm hsec bME ahL x r hr hsize test agZ kq
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  let : Qo U := isConnected_iff_connectedSpace.mp hconnected
  have lB : T + a - T = a := by ring
  have aoM : T - (T + a) = -a := by ring
  have hsub : Icc (T + a - T) 0 ⊆ Icc a 0 := by rw [lB]
  let e' := e.restrict hsub ordConnected_Icc (Subset.refl (U : Set (F.slice T).carrier))
  have ixT (s : ℝ) (hs : s ∈ Icc a 0) (hsa : s = a) : ∀ q : U,
      ¬ auT F (T + s / 1) (e.forward s hs q.val) ∨
      ∃ hT : T + s / 1 ∈ F.lG,
        ∀ [Nonempty (F.slice (T + s / 1)).carrier],
          ∃ i : Fin (F.event (T + s / 1) hT).w6,
            (connectedComponent (e.forward s hs q.val) ∩
                ((F.event (T + s / 1) hT).caps i).carrier).Nonempty := by
    subst s
    exact ahL
  obtain ⟨tau, hlo, kB, E, hE, cb4, z9⟩ :=
    seeds F O inputs (T + a) T (by linarith) (by rwa [aoM]) hT auN U hcompact hconnected
      e' G (fun s hs => d7 s (hsub hs)) (fun s hs => hscalar s (hsub hs)) hsec
      (by rw [lB]; exact bME)
      (ixT (T + a - T) (by rwa [lB]) lB) x
  exact l0O P.m12 P.m13 P.m14 P.ordinary Q
    ha U e he G d7 hnorm x (by rwa [aoM] at kB) (by rwa [aoM] at hlo)
    E hE cb4 (by rwa [aoM] at z9) hr hsize test agZ kq
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter TopologicalSpace Poincare.Gluing
open scoped Manifold ContDiff Topology NNReal
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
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
  (jD : ∀ j, 0 < rho j)
local notation "M" => (fun k : ℕ => Poincare.atD E (center k))
local notation "gPhysical" => (fun k : ℕ =>
  M13.ado (kW.metric (F k) (base k)) (Q k)
    (rJ.iO (bGn.original (data k 0 (Nat.zero_le k)))))
local notation "g" => (fun k : ℕ =>
  RiemannianMetric.aFF (gPhysical k) (center k))
local notation "e" => (fun (k j : ℕ) (hjk : j ≤ k) => bGn.maps (data k j hjk))
local notation "point" => (fun k : ℕ => (Subtype.mk (center k) mem_connectedComponent : M k))
local notation "src" => (fun (j : ℕ) (a : {k : ℕ // j ≤ k}) =>
  bJz (F (Subtype.val a)) (base (Subtype.val a)) (Q (Subtype.val a))
    (A j) (center (Subtype.val a)))
local notation "flow" => (fun (j : ℕ) (a : {k : ℕ // j ≤ k}) =>
  bGn.flow (data (Subtype.val a) j (Subtype.property a)))
local notation "chart" => (fun (j : ℕ) (a : {k : ℕ // j ≤ k}) =>
  ewZ.chart
    (bGn.cover (data (Subtype.val a) j (Subtype.property a))))
private def xqA : Prop :=
  letI : ∀ k, Qy (M k) :=
    fun k => bT2 (gPhysical k) (center k)
  let label := b2o N
  let U := fun n => aYc (rho (label n).1)
  letI : ∀ n, Nonempty (U n) := fun n => ⟨bDq (jD (label n).1)⟩
  let total := fun k n => btV jD e k (label n).1 (label n).2
  let f0 := fun n k => (g k).c7
    (adN.aeT (fun n => (U n : Set E)) (fun n => (U n).isOpen)
      (total k n))
  let b2p := fun n => brn (label n).1
    (fun a => (src (label n).1 a : Type u)) (flow (label n).1)
    (fun a => chart (label n).1 a (label n).2) (f0 n)
  ∃ sigma : ℕ → ℕ, Qu sigma ∧
    (∀ n, ∀ᶠ k in atTop, ∃ hjk : (label n).1 ≤ sigma k,
      total (sigma k) n = e (sigma k) (label n).1 hjk (label n).2 ∧
      b2p n (sigma k) = fun z : ℝ × E =>
        ((flow (label n).1 ⟨sigma k, hjk⟩).metric z.1).c7
          (chart (label n).1 ⟨sigma k, hjk⟩ (label n).2).chart z.2) ∧
    ∃ B0 : ℕ → E → Bilin,
      (∀ n, ContDiffOn ℝ ∞ (B0 n) (U n)) ∧
      (∀ n m C, Qi C → C ⊆ U n → Qp
        (fun k => iteratedFDeriv ℝ m (f0 n (sigma k)))
        (iteratedFDeriv ℝ m (B0 n)) atTop C) ∧
      ∃ aG6 : ℕ → ℝ × E → Bilin,
        (∀ n, ContDiffOn ℝ ∞ (aG6 n)
          (Ioo (-(tau (label n).1 / 2)) 0 ×ˢ (U n : Set E))) ∧
        (∀ n m C, Qi C →
          C ⊆ Ioo (-(tau (label n).1 / 2)) 0 ×ˢ (U n : Set E) → Qp
          (fun k => iteratedFDeriv ℝ m (b2p n (sigma k)))
          (iteratedFDeriv ℝ m (aG6 n)) atTop C) ∧
        ∃ D : ∀ n n', C(U n × U n', ℝ),
        ∃ hD : ∀ n n', TendstoLocallyUniformly
          (fun k z => dist (total (sigma k) n z.1) (total (sigma k) n' z.2)) (D n n') atTop,
        let selected := fun k n => total (sigma k) n
        let c := fun n => cCl (rho 0) (rho (label n).1) / 2
        ∃ he : ∀ k n, LipschitzWith (3 / 2 : ℝ≥0) (selected k n),
        ∃ hc : ∀ n, 0 < c n,
        ∃ jG : ∀ k n x y, c n * dist x y ≤ dist (selected k n x) (selected k n y),
        ∃ ho : ∀ k n, Topology.IsOpenEmbedding (selected k n),
        ∃ hconn : ∀ k (x : M (sigma k)) s, IsPreconnected (Metric.ball x s),
          (∀ k, selected k 0 (bDq (jD (label 0).1)) = point (sigma k)) ∧
          pFT (fun n => (U n : Set E)) (fun n => (U n).isOpen)
            (fun k => g (sigma k)) selected D hD (fun _ => (3 / 2 : ℝ≥0))
            he c hc jG ho hconn B0 (bDq (jD (label 0).1))
theorem xqB
    (P : aBn.{u}) (kB : ∀ j, 0 < tau j)
    (atx : ∀ j, 2 * rho j < R j)
    (cQ : ∀ j s, |s| ≤ 2 * rho j →
      ((13 * max (4 * L j / 3) 1) * s ^ 2) *
        Real.exp (max 1 ((13 * max (4 * L j / 3) 1) * s ^ 2)) ≤ 3) :
    xqA S B p F O W H base Q r A aGF tau K L R rho N center data jD := by
  classical
  let : ∀ k, Qy (M k) :=
    fun k => bT2 (gPhysical k) (center k)
  let cyl := fun (j : ℕ) (a : {k : ℕ // j ≤ k}) => (data a.val j a.property).cylinder
  have aMv (j : ℕ) (i : Fin (N j + 1)) :
      ∀ᶠ a in Filter.comap (Subtype.val : {k : ℕ // j ≤ k} → ℕ) atTop,
        cCj S B p (O a.val) (H a.val) (src j a) (cyl j a) (flow j a)
          (nO := r a.val) (L := L j) (eta := 1) (chart j a i) :=
    Filter.Eventually.of_forall (fun a => (data a.val j a.property).good i)
  have hopen := fun k j hjk i => ((data k j hjk).geometry i).1
  have hsmooth := fun k j hjk i => ((data k j hjk).geometry i).2
  have hdist := fun k j hjk => (data k j hjk).distances
  have hzero (k : ℕ) : e k 0 (Nat.zero_le k) 0 (bDq (jD 0)) = point k :=
    (data k 0 (Nat.zero_le k)).zero
  have hbase := fun k j hjk => (data k j hjk).lWu
  have d7 := fun k j hjk => (data k j hjk).jTd
  obtain ⟨sigma, oO, aIB, B0, hB0, bfJ, aG6, gHp, jTe, D, hD⟩ :=
    xqC S B p P g rho tau R L (fun _ => 1) N
      jD kB atx cQ
      (fun _ a => F a.val) (fun _ a => O a.val) (fun _ a => W a.val) (fun _ a => H a.val)
      (fun _ a => (F a.val).slice (base a.val))
      (fun _ a => base a.val) (fun _ a => Q a.val) (fun _ a => r a.val)
      src cyl flow chart aMv e hopen hsmooth hdist point (fun j => (j : ℝ) + 1 + R j)
      hzero hbase d7
  have adD (k : ℕ) (x y : M k) : edist x y = (g k).edist x y := rfl
  have hconn (k : ℕ) (x : M k) (s : ℝ) : IsPreconnected (Metric.ball x s) :=
    (fXc (gPhysical k) (center k) x s).2.2
  have aV7 (s : ℝ) (_hs : 0 < s) : ∃ j : ℕ, s ≤ (j : ℝ) + 1 := by
    obtain ⟨j, hj⟩ := exists_nat_gt s
    exact ⟨j, by linarith⟩
  have hcover (k j : ℕ) (hjk : j ≤ k) :
      Metric.ball (point k) ((j : ℝ) + 1) ⊆
        ⋃ i, e k j hjk i '' ew0 (rho j) := by
    obtain ⟨core, _hcore, gHq, hcover⟩ := (data k j hjk).cores
    have lP : core = ew0 (rho j) := Set.ext gHq
    rwa [lP] at hcover
  obtain ⟨he, hc, jG, ho, hpoint, bIQ⟩ :=
    xqD S B p P g adD hconn rho tau R L (fun _ => 1) N
      jD kB atx cQ
      (fun _ a => F a.val) (fun _ a => O a.val) (fun _ a => W a.val) (fun _ a => H a.val)
      (fun _ a => (F a.val).slice (base a.val))
      (fun _ a => base a.val) (fun _ a => Q a.val) (fun _ a => r a.val)
      src cyl flow chart aMv e hopen hsmooth hdist point hzero
      (fun j => (j : ℝ) + 1) aV7 hcover d7 oO B0 hB0 bfJ D hD
  exact ⟨sigma, oO, aIB, B0, hB0, bfJ, aG6, gHp, jTe, D, hD,
    he, hc, jG, ho, (fun k => hconn (sigma k)), hpoint, bIQ⟩
end Family
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter TopologicalSpace Poincare.Gluing
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
theorem xrp
    (U : ℕ → Opens E) [∀ i, Nonempty (U i)] (i j : ℕ)
    (M : {k : ℕ // j ≤ k} → Type u)
    [∀ a, TopologicalSpace (M a)] [∀ a, ChartedSpace E (M a)]
    [∀ a, IsManifold (𝓡 3) ∞ (M a)]
    {tau R : ℝ} (kB : 0 < tau) (hUR : (U i : Set E) ⊆ Metric.ball 0 R)
    (F : ∀ a, bY 3 (M a) (Icc (-tau) 0))
    (C : ∀ a, bm7 ((F a).metric 0) R)
    (f0 : ℕ → E → V) {sigma : ℕ → ℕ} (oO : StrictMono sigma)
    (B : ℝ × E → V)
    (hB : ContDiffOn ℝ ∞ B (Icc (-(tau / 4)) 0 ×ˢ (U i : Set E)))
    (hconv : ∀ t ∈ Icc (-(tau / 4)) 0, ∀ x ∈ U i,
      Tendsto (fun k => brn j M F C f0 (sigma k) (t, x))
        atTop (𝓝 (B (t, x))))
    (jG : ∀ t ∈ Icc (-(tau / 4)) 0, ∀ x ∈ U i, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, ∀ v,
        c * ‖v‖ ^ 2 ≤ brn j M F C f0 (sigma k) (t, x) v v)
    (nQ : ∀ m K, IsCompact K → K ⊆ Ioo (-(tau / 4)) 0 ×ˢ (U i : Set E) →
      TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m (brn j M F C f0 (sigma k)))
        (iteratedFDeriv ℝ m B) atTop K)
    (g0 : a7w (fun n => (U n : Set E)) (fun n => (U n).isOpen) i)
    (yP :
      letI := (U i).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (U i).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
      ∀ (x : U i) v w, g0.inner x v w = B (0, x) v w) :
    letI := (U i).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (U i).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∃ G : bY 3 (U i) (Icc (-(tau / 4)) 0), G.metric 0 = g0 ∧
      ∀ t ∈ Icc (-(tau / 4)) 0, ∀ (x : U i) v w,
        (G.metric t).inner x v w = B (t, x) v w := by
  let source := fun k => dUI j (sigma k)
  let patch := fun k => jTo j M kB F (sigma k)
  let e := fun (k : ℕ) (x : U i) => (C (source k)).chart x.val
  have he (k : ℕ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e k) := by
    intro x
    exact (Poincare.auM (𝓡 3) (U i) x).comp (𝓡 3) _
      ((C (source k)).chart.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        ((C (source k)).source.symm ▸ hUR x.property))
  let seq := fun (k : ℕ) (z : ℝ × E) => ((patch k).metric z.1).c7
    (adN.aeT (fun n => (U n : Set E))
      (fun n => (U n).isOpen) (e k)) z.2
  have yA (k : ℕ) (t : ℝ) : EqOn (fun x => seq k (t, x))
      (((patch k).metric t).c7 (C (source k)).chart) (U i) := by
    exact gHu U ((patch k).metric t)
      ((patch k).metric t) (he k).contMDiff (C (source k)).chart
      ((C (source k)).smooth.mono hUR) (fun _ _ _ => rfl)
  have heq : ∀ᶠ k in atTop, EqOn (seq k)
      (brn j M F C f0 (sigma k)) (univ ×ˢ (U i : Set E)) := by
    filter_upwards [pGw
      j M kB F C f0 oO] with k hk
    intro z hz
    exact (yA k z.1 hz.2).trans (congrFun hk z)
  have xsL (t : ℝ) (ht : t ∈ Icc (-(tau / 4)) 0) (x : E) (hx : x ∈ U i) :
      Tendsto (fun k => seq k (t, x)) atTop (𝓝 (B (t, x))) := by
    apply (hconv t ht x hx).congr'
    exact heq.mono fun k hk => (hk ⟨mem_univ t, hx⟩).symm
  have lWO : ∀ m K, IsCompact K → K ⊆ Ioo (-(tau / 4)) 0 ×ˢ (U i : Set E) →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (seq k))
        (iteratedFDeriv ℝ m B) atTop K := by
    intro m K hK hKU
    apply (nQ m K hK hKU).congr
    filter_upwards [heq] with k hk z hz
    have acP : seq k =ᶠ[𝓝 z] brn j M F C f0 (sigma k) := by
      filter_upwards [(isOpen_univ.prod (U i).isOpen).mem_nhds
        (show z ∈ univ ×ˢ (U i : Set E) from ⟨mem_univ _, (hKU hz).2⟩)] with y hy
      exact hk hy
    exact ((acP.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds).symm
  have xsM : letI := (U i).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e k) := by
    rw [fbg]
    exact he
  let := (U i).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (U i).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  obtain ⟨g, hg, hcoeff, hg0⟩ := pGn
    (fun n => (U n : Set E)) (fun n => (U n).isOpen) i
    (show (0 : ℝ) ∈ Icc (-(tau / 4)) 0 from ⟨by linarith, le_rfl⟩)
    seq B hB (fun k _ _ _ _ _ _ => ((patch k).metric _).symm _ _ _)
    (by
      intro t ht x hx v w
      have aZA : Continuous (fun A : V => A v w) :=
        (continuous_id.clm_apply continuous_const).clm_apply continuous_const
      exact (aZA.tendsto _).comp (xsL t ht x hx)) (by
        intro t ht x hx
        obtain ⟨c, hc, hbound⟩ := jG t ht x hx
        refine ⟨c, hc, ?_⟩
        filter_upwards [hbound, heq] with k hk heqk v
        rw [heqk ⟨mem_univ t, hx⟩]
        exact hk v) g0 yP
  obtain ⟨G, hG⟩ := xrQ
    (fun n => (U n : Set E)) (fun n => (U n).isOpen)
    (show -(tau / 4) < 0 by linarith) patch i e xsM g hg B hcoeff lWO
  exact ⟨G, by rw [hG]; exact hg0, by rw [hG]; exact hcoeff⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
theorem xsA
    {tau : ℝ} (kB : 0 < tau) {U : Set E} (hU : IsOpen U)
    (f : ℕ → ℝ × E → V) (B0 : E → V) (aG6 : ℝ × E → V)
    (hzero : Qs (fun k x => f k (0, x)) B0 atTop U)
    (aec : ∀ K, Qi K → K ⊆ Ioo (-(tau / 2)) 0 ×ˢ U →
      Qp (fun k => iteratedFDeriv ℝ 0 (f k))
        (iteratedFDeriv ℝ 0 aG6) atTop K)
    {t : ℝ} (ht : t ∈ Icc (-(tau / 4)) 0) :
    Qs (fun k x => f k (t, x))
      (fun x => if t < 0 then aG6 (t, x) else B0 x) atTop U := by
  by_cases ht0 : t < 0
  · simp only [if_pos ht0]
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
    intro K hKU hK
    have hprod : ({t} : Set ℝ) ×ˢ K ⊆ Ioo (-(tau / 2)) 0 ×ˢ U := by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      have hst : s = t := mem_singleton_iff.mp hs
      subst s
      exact ⟨⟨by linarith only [kB, ht.1], ht0⟩, hKU hx⟩
    have heval := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (𝕜 := ℝ) (0 : Fin 0 → ℝ × E)).comp_tendstoUniformlyOn
        (aec _ (isCompact_singleton.prod hK) hprod)
    have hvalue : Qp (fun k => f k) aG6 atTop ({t} ×ˢ K) := by
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using heval
    simpa only [Function.comp_def] using
      (hvalue.comp (fun x : E => (t, x))).mono (fun _ hx => ⟨rfl, hx⟩)
  · have aBR : t = 0 := le_antisymm ht.2 (le_of_not_gt ht0)
    subst t
    simpa only [lt_self_iff_false, if_false] using hzero
theorem xsB
    (j : ℕ) (M : {k : ℕ // j ≤ k} → Type u)
    [∀ a, Qb (M a)] [∀ a, Qc E (M a)]
    [∀ a, Qd (𝓡 3) ∞ (M a)]
    {tau R : ℝ} (kB : 0 < tau)
    (F : ∀ a, bY 3 (M a) (Icc (-tau) 0))
    (C : ∀ a, bm7 ((F a).metric 0) R)
    (U : Opens E) (f0 : ℕ → E → V)
    (yA : ∀ a, EqOn (f0 a.val)
      (((F a).metric 0).c7 (C a).chart) U)
    (sigma : ℕ → ℕ) (B0 : E → V) (aG6 : ℝ × E → V)
    (hzero : ∀ K, Qi K → K ⊆ U →
      Qp (fun k => iteratedFDeriv ℝ 0 (f0 (sigma k)))
        (iteratedFDeriv ℝ 0 B0) atTop K)
    (aec : ∀ K, Qi K → K ⊆ Ioo (-(tau / 2)) 0 ×ˢ (U : Set E) →
      Qp (fun k => iteratedFDeriv ℝ 0
        (brn j M F C f0 (sigma k)))
        (iteratedFDeriv ℝ 0 aG6) atTop K)
    {t : ℝ} (ht : t ∈ Icc (-(tau / 4)) 0) :
    Qs
      (fun k x => brn j M F C f0 (sigma k) (t, x))
      (fun x => if t < 0 then aG6 (t, x) else B0 x) atTop U := by
  apply xsA kB U.isOpen
    (fun k => brn j M F C f0 (sigma k)) B0 aG6
    ?_ aec ht
  have yP : Qs (fun k => f0 (sigma k)) B0 atTop U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact U.isOpen).mpr
    intro K hKU hK
    have heval := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (𝕜 := ℝ) (0 : Fin 0 → E)).comp_tendstoUniformlyOn (hzero K hK hKU)
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using heval
  apply yP.congr
  exact fun k x hx =>
    (jTn j M F C U f0 yA (sigma k) hx).symm
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem pWZ
    (N : d9 g) (hε : N.epsilon ≤ 1 / 200) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (h : RiemannianMetric 3 (Qa ℝ (Fin 3))) (D : aO h)
    (heq : h.jd =ᶠ[𝓝 0] N.bv2 q s) :
    |D.aF 0 - 1| < 1 / 3 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    h.inner 0 (afE i) (afE j)
  let B := A⁻¹
  have hdet : A.det ≠ 0 := by
    let : Bundle.RiemannianBundle
        (Qf (𝓡 3) : Qa ℝ (Fin 3) → Type _) := ⟨h.toRiemannianMetric⟩
    change (Matrix.gram ℝ (show Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3)
      (0 : Qa ℝ (Fin 3))) from afE)).det ≠ 0
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr afE.linearIndependent
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  have d7 (i j : Fin 3) : |A i j - bJD.a6L i j| ≤ 1 / 100 := by
    have nQ := N.jXJ q hs h heq 0 (by decide)
      i j (fun k => k.elim0)
    simp only [iteratedFDeriv_zero_apply, ite_true] at nQ
    have hm := congrFun (congrFun l74 i) j
    change aPd.inner 0 (afE i)
      (afE j) = bJD.a6L i j at hm
    change |h.inner 0 (afE i) (afE j) -
      aPd.inner 0 (afE i)
        (afE j)| ≤ _ at nQ
    rw [hm] at nQ
    exact nQ.trans (by linarith)
  have yQ : (∑ i, ∑ j, |h.aJA 0 i j|) ≤ 41 / 20 := by
    rw [h.pWQ]
    exact bJD.jXK A B hAB d7
  have hbasis (i : Fin 3) : afE ((finRotate 3).symm i) =
      EuclideanSpace.basisFun (Fin 3) ℝ i := by
    simp only [afE, Module.Basis.reindex_apply,
      OrthonormalBasis.coe_toBasis, Equiv.symm_symm, Equiv.apply_symm_apply]
  have fO (i j k : Fin 3) : |fderiv ℝ h.jd 0
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
      (EuclideanSpace.basisFun (Fin 3) ℝ k)| ≤ 3 / 200 := by
    rw [← hbasis i, ← hbasis j, ← hbasis k]
    exact (N.pWR q hs h heq
      iAI _ _ _).trans (by linarith)
  have kJ (i j k l : Fin 3) :
      |fderiv ℝ (fderiv ℝ h.jd) 0
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
          (EuclideanSpace.basisFun (Fin 3) ℝ k) (EuclideanSpace.basisFun (Fin 3) ℝ l) -
        fderiv ℝ (fderiv ℝ aPd.jd) 0
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
          (EuclideanSpace.basisFun (Fin 3) ℝ k) (EuclideanSpace.basisFun (Fin 3) ℝ l)| ≤ 3 / 100 := by
    rw [← hbasis i, ← hbasis j, ← hbasis k, ← hbasis l]
    exact (N.pWS q hs h heq _ _ _ _).trans (by linarith)
  let D₀ := aPd.a6k
  have kq (i j k l : Fin 3) :
      |D.jW 0 (afE i) (afE j)
          (afE k) (afE l) -
        bJD.cca i j k l| ≤ 63 / 1000 := by
    rw [← pWT D₀]
    have hb (a : Fin 3) : afE a =
        EuclideanSpace.basisFun (Fin 3) ℝ ((finRotate 3) a) := by
      simp only [afE, Module.Basis.reindex_apply,
        OrthonormalBasis.coe_toBasis, Equiv.symm_symm]
    simp only [hb]
    exact (D₀.pWU D 0 (by norm_num)
      iAI fO kJ yQ _ _ _ _).trans
        (by norm_num)
  rw [D.ydD 0 afE]
  exact bJD.ydS A B hAB d7 _ kq
theorem ydJ
    (N : d9 g) (hε : N.epsilon ≤ 1 / 200) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (h : RiemannianMetric 3 (Qa ℝ (Fin 3))) (D : aO h)
    (heq : h.jd =ᶠ[𝓝 0] N.bv2 q s) :
    |D.aF 0 - 1| < 1 / 2 :=
  (N.pWZ hε q hs h D heq).trans (by norm_num)
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
theorem yec (Q : arM H) (rho : ℝ)
    {ι : Type u} [Finite ι] {C : agd}
    (J : ι → aPV C (Q.extension.extended.metric T))
    (cuts : ∀ i, bk1 (J i).b9)
    (hcover : ∀ K : aRs Q.extension,
      (K.component ∩ {x | Q.arD x ≤ rho⁻¹ ^ 2}).Nonempty →
      ∀ e : av6 K, ∃ i n, Subtype.val '' e.tail n ⊆ (cuts i).tail) :
    Qi (closure (alE.Terminal.Gluing.dVl
      (Q.extension.extended.connection T) rho J cuts :
        Set (Q.extension.extended.slice T).carrier)) := by
  exact (Q.yeb rho (fun i => (J i).b9) cuts hcover).of_isClosed_subset
      isClosed_closure
      (alE.Terminal.Gluing.l8c
        (Q.extension.extended.connection T) rho J cuts)
end PoincareMT.arM
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aGO
open alE.Terminal.Gluing a11
private theorem yg3 {s t : bln.{u}} (h : s = t)
    (Q : l5.{u}) (V : Set s.1.carrier) (W : Set Q.carrier)
    (e : ak4 s.1 Q V W) (x : Q.carrier) :
    (dD3 h Q V W e).inverse x = identify _ _ h (e.inverse x) := by
  subst t
  rfl
private theorem yg4 {s t : bln.{u}} (h : s = t)
    (Q : l5.{u}) (V : Set s.1.carrier) (W : Set Q.carrier)
    (e : ak4 s.1 Q V W) (A : Set s.1.carrier) :
    (dD3 h Q V W e).map '' relabel (C := fun p => Set p.1.carrier) h A =
      e.map '' A := by
  subst t
  rfl
private theorem yg5 {s t : bln.{u}} (h : s = t)
    {J : Set ℝ} (Q : bY 3 s.1.carrier J) (r : ℝ)
    (x : s.1.carrier) (v w : Qf (𝓡 3) x) :
    ((flow h Q).metric r).inner (identify _ _ h x)
      (mfderiv (𝓡 3) (𝓡 3) (identify _ _ h) x v)
      (mfderiv (𝓡 3) (𝓡 3) (identify _ _ h) x w) = (Q.metric r).inner x v w := by
  subst t
  simp [flow, identify]
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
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
  (hcompact : Qi (closure (U : Set (N.limit.extension.extended.slice T).carrier)))
  (lP : {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2} ⊆ U)
  (htime : ∀ i, (J i).time = T)
  (hdelta : ∀ i, (J i).b9.epsilon = F.parameters.delta T)
  (jg : ∀ i, (J i).b9.scale = F.parameters.h T)
  (future : ℝ → bln.{u})
  (axr : ∀ t, t < T → (⟨F.slice t, F.metric t⟩ : bln.{u}) = future t)
  (bX0 : (⟨vY J R U hU hd hc, bUi J R U hU hd hc⟩ : bln.{u}) =
    future T)
local notation "E" => B.iAW σ lZ J R U hU hd hc ach hUn cW
  hcompact lP htime hdelta jg future axr bX0
def jYj : Diffeomorph (𝓡 3) (𝓡 3)
    (F.slice I.akS.start).carrier (future σ.1).1.carrier ∞ :=
  (I.akS.identify (B.brs σ)).trans
    (identify _ _ (axr σ.1 σ.2.2))
theorem yg6 (x : (F.slice σ.1).carrier) :
    (E).aaA.map (identify _ _ (axr σ.1 σ.2.2) x) =
      (letI : Nonempty (N.limit.extension.extended.slice T).carrier := hU.map Subtype.val
       (B.edo N.limit σ).map x) := by
  let : Nonempty (N.limit.extension.extended.slice T).carrier := hU.map Subtype.val
  exact jNb (axr σ.1 σ.2.2) _ _ _ (B.edo N.limit σ) x
theorem yg7
    (x : (N.limit.extension.extended.slice T).carrier) :
    (E).aaA.inverse x = identify _ _ (axr σ.1 σ.2.2)
      ((B.aL3 σ).symm (N.limit.bek x)) := by
  let : Nonempty (N.limit.extension.extended.slice T).carrier := hU.map Subtype.val
  exact yg3 (axr σ.1 σ.2.2) _ _ _
    (B.edo N.limit σ) x
theorem l8T (t : Ico σ.1 T) (x : (F.slice σ.1).carrier) :
    (E).abr t (identify _ _ (axr σ.1 σ.2.2) x) =
      identify _ _ (axr t.1 t.2.2)
        (I.akS.bX2 (B.brs σ) t x) :=
  cJw (axr σ.1 σ.2.2) (axr t.1 t.2.2)
    (I.akS.bX2 (B.brs σ) t) x
theorem yg8 (t : Ico σ.1 T)
    (x : (N.limit.extension.extended.slice T).carrier) :
    (E).abr t ((E).aaA.inverse x) =
      identify _ _ (axr t.1 t.2.2)
        (I.akS.bX2 (B.brs σ) t
          ((B.aL3 σ).symm (N.limit.bek x))) := by
  rw [yg7, l8T]
theorem yg9 :
    (E).aaA.map '' (E).acu =
      closure (U : Set (N.limit.extension.extended.slice T).carrier) := by
  let : Nonempty (N.limit.extension.extended.slice T).carrier := hU.map Subtype.val
  exact (yg4 (axr σ.1 σ.2.2) _ _ _
    (B.edo N.limit σ) _).trans
      (iAV U (B.edo N.limit σ))
theorem ygP (x : (F.slice I.akS.start).carrier) :
    (E).aaA.map (B.jYj σ future axr x) =
      (letI : Nonempty (N.limit.extension.extended.slice T).carrier := hU.map Subtype.val
       N.limit.dFH (B.bhE x)) := by
  let : Nonempty (N.limit.extension.extended.slice T).carrier := hU.map Subtype.val
  change (E).aaA.map (identify _ _ (axr σ.1 σ.2.2)
    (I.akS.identify (B.brs σ) x)) = _
  rw [yg6]
  change N.limit.dFH
    (B.aL3 σ (I.akS.identify (B.brs σ) x)) = _
  exact congrArg N.limit.dFH (B.edl σ x).symm
theorem ygR (t : ℝ)
    (x : (F.slice I.akS.start).carrier) (v w : Qf (𝓡 3) x) :
    ((E).aiO.metric t).inner (B.jYj σ future axr x)
      (mfderiv (𝓡 3) (𝓡 3) (B.jYj σ future axr) x v)
      (mfderiv (𝓡 3) (𝓡 3) (B.jYj σ future axr) x w) =
        (I.akS.flow.metric t).inner x v w := by
  let e := I.akS.identify (B.brs σ)
  let d := identify _ _ (axr σ.1 σ.2.2)
  change ((flow (axr σ.1 σ.2.2) (I.akS.brr (B.brs σ))).metric t).inner
    (d (e x)) (mfderiv (𝓡 3) (𝓡 3) (d ∘ e) x v)
    (mfderiv (𝓡 3) (𝓡 3) (d ∘ e) x w) = _
  rw [mfderiv_comp x (d.contMDiff.mdifferentiable (by simp) _)
    (e.contMDiff.mdifferentiable (by simp) _)]
  exact (yg5 (axr σ.1 σ.2.2)
    (I.akS.brr (B.brs σ)) t (e x)
    (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w)).trans
      (I.akS.pXg (B.brs σ) t x v w)
end PoincareMT.aGO
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M51
variable (S : afB.{u})
  (N : aKm S)
  (C : a0R S N)
  (A : bfZ S) (P : btn.{u})
  (F50 : d7H.{u})
  (d : ℝ) (hd : (auj.schedule S N C).Delta 0 ≤ d)
  (chk : ∀ (F : kW.{u}) (V : cBK F),
    F.n5 = S.n5 → F.aj5 = S.constants →
    (∀ t ∈ F.lG, F.parameters.delta t ≤ d) →
    Nonempty (cbQ F V))
  (count : ∀ (B : ℝ) (V₀ : ℝ≥0∞) (hMin : ℝ),
    0 < B → V₀ ≠ (⊤ : ℝ≥0∞) → 0 < hMin →
    ∃ bound : ℕ, ∀ (G : kW.{u}) (O : adG G),
      G.n5 = S.n5 →
      G.aj5 = S.constants → O.H ≤ B →
      ea4 G O →
      m7 (G.metric 0) univ ≤ V₀ →
      (∀ t ∈ G.lG ∩ abg O,
        G.parameters.delta t ≤ d ∧ hMin ≤ G.parameters.h t) →
      ∀ U : Finset ℝ,
        (↑U : Set ℝ) ⊆ G.lG ∩ abg O →
          U.card ≤ bound)
include A P F50 d hd chk count
theorem wBf
    (delta : ℝ → ℝ)
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (auj.schedule S N C).Delta j)
    (F : kW.{u}) (H : ℝ)
    (pref : dpE (auj.schedule S N C) delta F H) :
    Nonempty (fT8 (auj.schedule S N C) F) := by
  rcases wCe P.m13 F50 d hd
      (by simpa only [S.brb] using chk) pref j8 with
      finished | ⟨k, X, _hX, _hH⟩
  · exact finished
  · obtain ⟨Q⟩ := pni A P d hd
      (by simpa only [S.brb] using count) delta k X
      pref.eTk pref.cBH j8
    exact ⟨Q.jM8 P.m13 F50 d hd chk delta
      pref.eTk pref.cBH j8⟩
theorem wBg
    {M : Type u} [Qb M] [Qe M] [Qg M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [CompactSpace M] [Nonempty M]
    (I : aPs (M := M))
    (hRP : dnf (M := M))
    (delta : ℝ → ℝ) (hmono : AntitoneOn delta (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < delta t)
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (auj.schedule S N C).Delta j) :
    ∃ G : gEn I,
      G.flow.aj5 = S.constants ∧
      HEq G.schedule (auj.schedule S N C) ∧ G.cH1 = delta := by
  obtain ⟨F, hstd, hK, biy, ⟨e, he⟩, X, _hX⟩ :=
    dpH.wC2 S N C I hRP delta hmono hpos j8
  have hdelta : ∀ t, 0 ≤ t → F.parameters.delta t = delta t := by
    intro t _
    rw [biy]
    rfl
  have bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F.parameters.r t = (auj.schedule S N C).r j ∧
      F.parameters.kappa t = (auj.schedule S N C).kappa j ∧
      F.parameters.h t = S.setup.selector.h (delta t * F.parameters.r t) (delta t) := by
    intro j t ht _
    rw [biy]
    exact ⟨byd.lJ5 _ _ _ _ ht,
      byd.lJ6 _ _ _ _ ht, rfl⟩
  obtain ⟨Q⟩ := pni A P d hd
    (by simpa only [S.brb] using count) delta 0 X
    hdelta bk3 j8
  let R := Q.jM8 P.m13 F50 d hd chk delta hdelta bk3 j8
  have hepsilon : F.parameters.epsilon = S.setup.epsilon := by rw [biy]; rfl
  have hC : F.parameters.C = S.setup.C := by rw [biy]; rfl
  obtain ⟨G, _hflow, bsQ, lKc, adh⟩ :=
    wCD S N C P.m13 F50 d hd chk I R hstd hK hepsilon hC
      e he delta hmono hpos hdelta
  exact ⟨G, bsQ, lKc, adh⟩
end PoincareMT.M51
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T start : ℝ} {x : G.Point}
theorem yoL
    (v8 : ao8.{0} 3)
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G)
    (E : acB G T x) (C : blj G T start x)
    (aa9 : Icc start T ⊆ I.domain)
    {b c : ℝ} (hb : 0 < b) (hbc : b < c) (hc : c ^ 2 ≤ T - start) :
    ∃ phi : ℝ → ℝ, ∃ d : ℝ, HasDerivAt phi d b ∧
      phi b = ba6 G T x C.barrier b / (2 * b) ∧
      (∀ᶠ s in 𝓝[>] b, ba6 G T x C.barrier s / (2 * s) ≤ phi s) ∧
      d ≤ max ((3 - 2 * (ba6 G T x C.barrier b / (2 * b))) / b)
        (-(ba6 G T x C.barrier b / (2 * b)) / b) := by
  by_cases aaD : ba6 G T x C.barrier b < C.barrier
  · obtain ⟨phi, d, jw, heq, iJ, hd⟩ :=
      yod v8 jo j5 LG E C aa9 hb hbc hc aaD
    exact ⟨phi, d, jw, heq, iJ, hd.trans (le_max_left _ _)⟩
  have hcpos := hb.trans hbc
  have bwl := ((sq_le_sq₀ hb.le hcpos.le).mpr hbc.le).trans hc
  have heq : ba6 G T x C.barrier b = C.barrier :=
    le_antisymm (drf jo j5 LG E C hb bwl).1
      (le_of_not_gt aaD)
  have hder : HasDerivAt (fun s : ℝ => C.barrier / (2 * s))
      (-(C.barrier / (2 * b)) / b) b := by
    convert (hasDerivAt_const b C.barrier).div ((hasDerivAt_id b).const_mul 2)
      (by positivity : 2 * b ≠ 0) using 1 <;> try rfl
    dsimp only [id_eq]
    field_simp [hb.ne']
    ring
  refine ⟨fun s => C.barrier / (2 * s), -(C.barrier / (2 * b)) / b,
    hder, by dsimp; rw [heq], ?_, ?_⟩
  · have iJ : ∀ᶠ s in 𝓝[>] b, s ∈ Ioo 0 c :=
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hb hbc)
    filter_upwards [iJ] with s hs
    have maf := ((sq_le_sq₀ hs.1.le hcpos.le).mpr hs.2.le).trans hc
    exact div_le_div_of_nonneg_right
      (drf jo j5 LG E C hs.1 maf).1
      (mul_nonneg (by norm_num) hs.1.le)
  · rw [heq]
    exact le_max_right _ _
theorem pMj
    (v8 : ao8.{0} 3)
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G)
    (E : acB G T x) (C : blj G T start x)
    (aa9 : Icc start T ⊆ I.domain)
    {b : ℝ} (hb : 0 < b) (bwl : b ^ 2 ≤ T - start) :
    ba6 G T x C.barrier b ≤ 3 * b := by
  obtain ⟨a, ha, hab, hstart⟩ :=
    yom jo j5 LG E C aa9 hb bwl
  let f (s : ℝ) := ba6 G T x C.barrier s / (2 * s)
  have hf : Qm f (Icc a b) :=
    (l0E jo j5 LG E C aa9 ha bwl).div
      (continuous_const.mul continuous_id).continuousOn
      (fun s hs => ne_of_gt (mul_pos (by norm_num) (ha.trans_le hs.1)))
  have kS : ∀ t ∈ Ico a b, ∃ phi : ℝ → ℝ, ∃ d : ℝ,
      HasDerivAt phi d t ∧ phi t = f t ∧
      (∀ᶠ s in 𝓝[>] t, f s ≤ phi s) ∧
      d ≤ max ((3 - 2 * f t) / t) (-f t / t) := by
    intro t ht
    exact yoL v8 jo j5 LG E C aa9
      (ha.trans_le ht.1) ht.2 bwl
  have hbound := yof ha hf hstart kS b ⟨hab, le_rfl⟩
  have hmul := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hb)).mp hbound
  nlinarith
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T start : ℝ} {x : G.Point}
theorem pMi
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G) (E : acB G T x)
    (C : blj G T start x) (aa9 : Icc start T ⊆ I.domain)
    (afe : ∀ a c : ℝ, 0 < a → c ^ 2 ≤ T - start →
      Qm (ba6 G T x C.barrier) (Icc a c))
    (hbound : ∀ b : ℝ, 0 < b → b ^ 2 ≤ T - start →
      ba6 G T x C.barrier b ≤ 3 * b) :
    Nonempty (dUS G T start x C) := by
  obtain ⟨U, hU, wD⟩ := yka j5 LG E C aa9
  refine ⟨{
    region := dd6 C
    l0k := fun _ => Iff.rfl
    agF := fun _ hy => hy.1
    bi9 := ⟨U, hU, wD⟩
    minimizing := ?_
    pYW := ?_
    ykb := ykc jo j5 LG E C aa9 afe hbound }⟩
  · rintro y ⟨hyt, p0, hp0⟩
    exact iA6 j5 C (sub_pos.mpr hyt.2)
      (sub_le_sub_left hyt.1 T) p0 hp0
  · intro t ht
    let b := Real.sqrt (T - t)
    have hb : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
    have exr : b ^ 2 = T - t := Real.sq_sqrt (sub_nonneg.mpr ht.2.le)
    have bwl : b ^ 2 ≤ T - start := by rw [exr]; exact sub_le_sub_left ht.1 T
    have f0c : b ≤ Real.sqrt (T - start) := Real.sqrt_le_sqrt (sub_le_sub_left ht.1 T)
    have hvalue : ba6 G T x C.barrier b < C.barrier :=
      (hbound b hb bwl).trans_lt
        ((mul_le_mul_of_nonneg_left f0c (by norm_num : (0 : ℝ) ≤ 3)).trans_lt C.gKc)
    obtain ⟨y, hy, hyt, erd, ai4⟩ :=
      pYX jo j5 LG E C hb bwl hvalue
    have hbt : T - b ^ 2 = t := by rw [exr]; ring
    refine ⟨y, hy, hyt.trans hbt, ?_, ?_⟩
    · rw [← exr, erd]
      simpa only [Real.sqrt_sq hb.le] using hbound b hb bwl
    · intro z hz hzt
      rw [← exr]
      exact ai4 z hz (hzt.trans hbt.symm)
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M32
private theorem xUm {Q m R : ℝ}
    (hQ : 0 < Q) (hm : 0 < m) (hR : m * Q ≤ R) :
    Real.sqrt Q * R ^ (-1 / 2 : ℝ) ≤ m ^ (-1 / 2 : ℝ) := by
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hm hQ) hR
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  calc
    Real.sqrt Q * R ^ (-1 / 2 : ℝ) ≤
        Real.sqrt Q * (m * Q) ^ (-1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg Q)
    _ = m ^ (-1 / 2 : ℝ) * (Q ^ (1 / 2 : ℝ) * Q ^ (-1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hm.le hQ.le]
      ring
    _ = m ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hQ]
      norm_num
theorem xUn
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    [Qe M] [Qg M] [T2Space M] [T3Space M]
    {gM : RiemannianMetric 3 M} (C : nJ gM)
    {Q m : ℝ} (hQ : 0 < Q) (hm : 0 < m)
    {B : ℝ} (hB : C.aan ≤ B) {o : M} (ho : o ∈ C.carrier)
    (hscalar : m ≤ C.connection.aF o / Q) :
    C.carrier ⊆ (ac3 gM Q hQ).ball o (B * m ^ (-1 / 2 : ℝ)) ∧
      Q * C.tZ.scale ^ 2 ≤ B / m := by
  have am1 := C.axN.trans_le hB
  have aja := C.ahx o ho
  have hmQ : m * Q ≤ C.connection.aF o := (le_div_iff₀ hQ).mp hscalar
  obtain ⟨b, hb, hratio⟩ := C.aKj
  have hbdd : BddAbove (range (fun y : C.carrier => C.connection.aF y.val)) := by
    refine ⟨b * C.connection.aF o, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hratio o ho y y.property
  have hsup : C.connection.aF o ≤ aem gM C.connection C.carrier :=
    le_csSup hbdd ⟨⟨o, ho⟩, rfl⟩
  have hdiam : aog gM C.carrier <
      ENNReal.ofReal (B * C.connection.aF o ^ (-1 / 2 : ℝ)) := by
    apply C.aPT.trans_le
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos aja hsup (by norm_num)) C.axN.le).trans
      (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg aja.le _))
  constructor
  · intro y hy
    have cHh : adk gM C.carrier o y ≤ aog gM C.carrier :=
      le_sSup ⟨(⟨o, ho⟩, ⟨y, hy⟩), rfl⟩
    have hdist : gM.edist o y <
        ENNReal.ofReal (B * C.connection.aF o ^ (-1 / 2 : ℝ)) :=
      ((gM.bqQ C.carrier o y).trans cHh).trans_lt hdiam
    change (ac3 gM Q hQ).edist o y < ENNReal.ofReal _
    rw [beT]
    have hmul := ENNReal.mul_lt_mul_right
      (show ENNReal.ofReal (Real.sqrt Q) ≠ 0 by
        exact (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne')
      ENNReal.ofReal_ne_top hdist
    apply hmul.trans_le
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left (xUm hQ hm hmQ) am1.le
    nlinarith only [h]
  · let N := C.tZ
    have hcenter : N.center ∈ C.carrier :=
      C.aEz (N.abQ N.aay)
    have fnI : C.connection.aF o ≤ B * C.connection.aF N.center :=
      (hratio N.center hcenter o ho).trans
        (mul_le_mul_of_nonneg_right (hb.le.trans hB) (C.ahx _ hcenter).le)
    have jg := jVT N
    rw [C.bq1] at jg
    have h := mul_le_mul_of_nonneg_right (hmQ.trans fnI) (sq_nonneg N.scale)
    apply (le_div_iff₀ hm).mpr
    change Q * N.scale ^ 2 * m ≤ B
    calc
      Q * N.scale ^ 2 * m = m * Q * N.scale ^ 2 := by ring
      _ ≤ B * C.connection.aF N.center * N.scale ^ 2 := h
      _ = B * (N.scale ^ 2 * C.connection.aF N.center) := by ring
      _ = B := by rw [jg, mul_one]
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
universe u
namespace PoincareMT.M32
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem xUW
    {M : Type u} [Qb M] [Qc E3 M]
    [Qd (𝓡 3) ∞ M] (g : RiemannianMetric 3 M)
    (dQ : e8 → M) {Q epsilon tau : ℝ}
    (hepsilon : 0 < epsilon) (kB : tau ∈ Icc (-1) 0)
    (lZ : acF epsilon tau
      (fun z v w => Q * oP g dQ z v w))
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (w : aiK (q, s)) :
    |Q * oP g dQ (q, s) w w -
        ada tau (q, s) w w| ≤
      36 * epsilon * ada 0 (q, s) w w := by
  let D := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) dQ (q, s)
  let P : aiK (q, s) →ₗ[ℝ] Qf (𝓡 2) q :=
    LinearMap.fst ℝ E2 ℝ
  let A : aiK (q, s) →ₗ[ℝ]
      aiK (q, s) →ₗ[ℝ] ℝ :=
    Q • (g.inner (dQ (q, s))).toBilinForm.comp D.toLinearMap D.toLinearMap -
      (a6J.inner (q, s)).toBilinForm +
      (2 * tau) • ((ady 2).inner q).toBilinForm.comp P P
  have hA (v v' : aiK (q, s)) :
      A v v' = Q * oP g dQ (q, s) v v' -
        ada tau (q, s) v v' := by
    change Q * oP g dQ (q, s) v v' -
      a6J.inner (q, s) v v' +
        (2 * tau) * (ady 2).inner q v.1 v'.1 = _
    rw [b6z]
    simp only [ada, buU,
      RiemannianMetric.a8E]
    ring
  let L0 := mfderiv (𝓡 2) (𝓡 2) (chartAt E2 q).symm 0
  let T := (RiemannianMetric.alu 2).symm
  let L : E3 →ₗ[ℝ] aiK (q, s) :=
    ((L0.toLinearMap.comp (LinearMap.fst ℝ E2 ℝ)).prod
      (LinearMap.snd ℝ E2 ℝ)).comp T.toLinearMap
  have hL (v : E3) : L v = (L0 (T v).1, (T v).2) := rfl
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).reindex ((finRotate 3).symm)
  have hb (i : Fin 3) : b i = afE i := by
    rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_toBasis]
    rfl
  have hcoeff (i j : Fin 3) : |(A.compl₁₂ L L) (b i) (b j)| ≤ 4 * epsilon := by
    have h := pPW hepsilon kB lZ q hs
      (k := 0) (Nat.zero_le _) ![i, j]
    norm_num only [abt, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.add_zero, pow_succ, pow_zero] at h
    simp only [ab6, vh] at h
    erw [a9O] at h
    change |A (L (b i)) (L (b j))| ≤ _
    rw [hA, hb, hb, hL, hL]
    simp only [T, fkl, L0]
    convert! h using 1
  have baf (v : E3) : |A (L v) (L v)| ≤
      36 * epsilon * aPd.inner 0 v v := by
    have h := pe1 b (A.compl₁₂ L L) hcoeff v
    have oq := mul_le_mul_of_nonneg_left
      (gDo v)
      (show 0 ≤ 36 * epsilon by positivity)
    exact (by simpa only [LinearMap.compl₁₂_apply] using h :
      |A (L v) (L v)| ≤ 9 * (4 * epsilon) * ‖v‖ ^ 2).trans
        (by convert oq using 1; ring)
  have hsurj : Function.Surjective L0 := by
    apply LinearMap.surjective_of_injective (f := L0.toLinearMap)
    apply (injective_iff_map_eq_zero L0).mpr
    intro v hv
    have h := cOo q 0 v v
    rw [a9O] at h
    change (ady 2).inner q (L0 v) (L0 v) = _ at h
    rw [hv] at h
    norm_num [real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
  obtain ⟨v, hv⟩ := hsurj w.1
  let v' := RiemannianMetric.alu 2 (v, w.2)
  have hv' : T v' = (v, w.2) :=
    (RiemannianMetric.alu 2).symm_apply_apply _
  have hLw : L v' = w := by rw [hL, hv', hv, Prod.mk.eta]
  have aaW : (ady 2).inner q w.1 w.1 = ⟪v, v⟫_ℝ := by
    have h := cOo q 0 v v
    rw [a9O] at h
    change (ady 2).inner q (L0 v) (L0 v) = _ at h
    rw [hv] at h
    norm_num only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, one_mul] at h
    exact h
  have oq : aPd.inner 0 v' v' =
      ada 0 (q, s) w w := by
    change bFQ
      ((RiemannianMetric.alu 2).symm 0) (T v') (T v') = _
    rw [map_zero, hv', ctI]
    change _ = 2 * (1 - 0) * (ady 2).inner q w.1 w.1 + w.2 * w.2
    rw [aaW]
    norm_num only [Prod.fst_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_add, sub_zero, mul_one]
  have h := baf v'
  rw [hLw, hA, oq] at h
  exact h
private theorem xUX
    {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon) {z : e8}
    (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    N.cO z ∈ N.carrier := by
  let w : axX epsilon := (z.1, ⟨z.2, hz⟩)
  have h := (N.coordinate w).property
  simpa only [N.cO_eq w, w] using h
theorem l3z
    {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    {z : e8} (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (w : aiK z) :
    |N.scale⁻¹ ^ 2 * oP (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
        (fun y => N.alC.forward tau kB (N.cO y)) z w w -
      ada tau z w w| ≤
        36 * epsilon * ada 0 z w w := by
  let dQ : e8 → (F.slice (t + tau / (N.scale⁻¹ ^ 2))).carrier :=
    fun y => N.alC.forward tau kB (N.cO y)
  have lZ : acF epsilon tau (fun y v v' => N.scale⁻¹ ^ 2 *
      oP (F.metric (t + tau / (N.scale⁻¹ ^ 2))) dQ y v v') := by
    obtain ⟨hsmooth, bound, hbound, nQ⟩ := N.aj0
    have k07 : acF epsilon tau
        (avJ N.alC N.cO tau) :=
      ⟨hsmooth tau kB, bound, hbound, nQ tau kB⟩
    apply fYT (lZ := k07)
    intro y hy v v'
    have jU := (N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hy⟩)).mdifferentiableAt
        (by simp)
    have yI := ((N.alC.aa6 tau kB).contMDiffAt
      (N.rO.mem_nhds (xUX N hy))).mdifferentiableAt
        (by simp)
    simp only [avJ, dif_pos kB, abI.abL,
      oP, dQ]
    erw [mfderiv_comp_apply y yI jU v, mfderiv_comp_apply y yI jU v']
  exact xUW (F.metric _) dQ N.epsilon_pos
    ⟨kB.1.le, kB.2⟩ lZ z.1 hz w
end PoincareMT.M32
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
variable {F : uO.{u}} {t epsilon : ℝ}
private noncomputable def dFu
    {tau : ℝ} (kB : tau ∈ Ioc (-1) 0) : E3 ≃L[ℝ] V :=
  (RiemannianMetric.alu 2).symm.trans
    (exG tau (lt_of_le_of_lt kB.2 zero_lt_one))
private noncomputable def l3p
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (q : aZ) (z : ℝ) : E3 → (F.slice (t + tau / (N.scale⁻¹ ^ 2))).carrier :=
  fun y => N.alC.forward tau kB
    (N.cO ((chartAt E2 q).symm ((0, z) + dFu kB y).1,
      ((0, z) + dFu kB y).2))
private theorem pP1
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (q : aZ) (z : ℝ) {x : E3}
    (hx : ((0, z) + dFu kB x).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    Qz (𝓡 3) (𝓡 3) ∞ (l3p N kB q z) x := by
  let p : V := (0, z) + dFu kB x
  let w : e8 := ((chartAt E2 q).symm p.1, p.2)
  have hmem : N.cO w ∈ N.carrier := by
    let a : axX epsilon := (w.1, ⟨w.2, hx⟩)
    simpa only [N.cO_eq a, a] using (N.coordinate a).property
  have hc := N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ w.1, hx⟩)
  have hf := (N.alC.aa6 tau kB).contMDiffAt
    (N.rO.mem_nhds hmem)
  have ha : Qz (𝓡 3) 𝓘(ℝ, V) ∞
      (fun y => (0, z) + dFu kB y) x :=
    (contDiffAt_const.add (dFu kB).contDiff.contDiffAt).contMDiffAt
  have lC : Qz (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun y => ((chartAt E2 q).symm ((0, z) + dFu kB y).1,
        ((0, z) + dFu kB y).2)) x :=
    (byl q p).comp x ha
  have jU : Qz (𝓡 3) (𝓡 3) ∞
      (fun y => N.cO
        ((chartAt E2 q).symm ((0, z) + dFu kB y).1,
          ((0, z) + dFu kB y).2)) x := hc.comp x lC
  exact hf.comp x jU
set_option maxHeartbeats 800000 in
private theorem xTG
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (q : aZ) (z : ℝ) {x : E3}
    (hx : ((0, z) + dFu kB x).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ContDiffAt ℝ ∞ (ddN N kB q z) x := by
  have hcoeff := (F.metric (t + tau / (N.scale⁻¹ ^ 2))).b4O
    (pP1 N kB q z hx)
  unfold ddN
  exact hcoeff.const_smul (N.scale⁻¹ ^ 2 / (1 - tau))
private theorem xTH
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (q : aZ) (z : ℝ) (x v w : E3) :
    ddN N kB q z x v w =
      ddN N kB q z x w v := by
  change (N.scale⁻¹ ^ 2 / (1 - tau)) * (F.metric _).inner _ _ _ =
    (N.scale⁻¹ ^ 2 / (1 - tau)) * (F.metric _).inner _ _ _
  rw [(F.metric _).symm]
theorem pP2 {delta : ℝ} (hdelta : 0 < delta) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {t epsilon : ℝ},
        ∀ N : zS F t epsilon, epsilon ≤ l8 →
          ∀ {tau : ℝ} (kB : tau ∈ Ioc (-1) 0) (q : aZ) {z : ℝ},
            z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
              ∃ (h : RiemannianMetric 3 E3) (_Dh : aO h),
                (h.jd =ᶠ[𝓝 0] ddN N kB q z) ∧
                ∀ r : ℕ, r ≤ 4 →
                  ‖iteratedFDeriv ℝ r h.jd 0 -
                    iteratedFDeriv ℝ r aPd.jd 0‖ <
                      delta := by
  obtain ⟨C, hC, hbound⟩ := xTI.{u}
  let eta := min delta (1 / 2 : ℝ)
  have jh : 0 < eta := lt_min hdelta (by norm_num)
  refine ⟨min (1 / 200) (eta / (2 * C)), lt_min (by norm_num) (by positivity),
    min_le_left _ _, ?_⟩
  intro F t epsilon N cQ tau kB q z hz
  have aiw : epsilon ≤ 1 / 4 :=
    (cQ.trans (min_le_left _ _)).trans (by norm_num)
  have yJ : C * epsilon < eta := by
    have h := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp
      (cQ.trans (min_le_right _ _))
    nlinarith
  let B := ddN N kB q z
  let L := dFu kB
  let U : Set E3 := {x | ((0, z) + L x).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹}
  have hU : IsOpen U := isOpen_Ioo.preimage
    (continuous_snd.comp (continuous_const.add L.continuous))
  have h0U : 0 ∈ U := by simpa only [U, mem_ofPred_eq, map_zero, add_zero] using hz
  have hB : ContDiffOn ℝ ∞ B U := fun x hx =>
    (xTG N kB q z hx).contDiffWithinAt
  have xTJ : ‖B 0 - aYb 0‖ ≤ C * epsilon := by
    simpa only [norm_iteratedFDeriv_zero] using hbound N aiw kB q hz 0 (by omega)
  have hzero : ‖B 0 - aYb 0‖ < (1 / 2 : ℝ) :=
    xTJ.trans_lt (yJ.trans_le (min_le_right _ _))
  have nW (v : E3) : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B 0 v v := by
    have he := ((B 0 - aYb 0) v).le_opNorm v
    have he' := (B 0 - aYb 0).le_opNorm v
    have habs : |B 0 v v - aYb 0 v v| ≤
        ‖B 0 - aYb 0‖ * ‖v‖ ^ 2 := by
      simpa only [sub_apply, Real.norm_eq_abs, mul_assoc, ← sq] using
        he.trans (mul_le_mul_of_nonneg_right he' (norm_nonneg v))
    have oq := gDo v
    change ‖v‖ ^ 2 ≤ aYb 0 v v at oq
    have cQ := mul_le_mul_of_nonneg_right hzero.le (sq_nonneg ‖v‖)
    nlinarith [(abs_le.mp habs).1]
  have lZ : ∀ᶠ x in 𝓝 (0 : E3), ‖B x - B 0‖ < (1 / 4 : ℝ) := by
    have hc := ((hB.contDiffAt (hU.mem_nhds h0U)).continuousAt.sub
      (continuousAt_const (y := B 0))).norm
    exact hc.eventually (Iio_mem_nhds (by simp only [Pi.sub_apply, sub_self, norm_zero]; norm_num))
  obtain ⟨W, hW, hWo, h0W⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds h0U) lZ)
  have hWU : W ⊆ U := fun x hx => (hW hx).1
  have hpos : ∀ x ∈ W, ∀ v : E3, v ≠ 0 → 0 < B x v v := by
    intro x hx v hv
    have he := ((B x - B 0) v).le_opNorm v
    have he' := (B x - B 0).le_opNorm v
    have habs : |B x v v - B 0 v v| ≤ ‖B x - B 0‖ * ‖v‖ ^ 2 := by
      simpa only [sub_apply, Real.norm_eq_abs, mul_assoc, ← sq] using
        he.trans (mul_le_mul_of_nonneg_right he' (norm_nonneg v))
    have hsq := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have cQ := mul_lt_mul_of_pos_right (hW hx).2 hsq
    nlinarith [nW v, (abs_le.mp habs).1]
  obtain ⟨h, Dh, U', hVo, h0V, _, dkm⟩ := RiemannianMetric.aIZ
    hWo h0W B (hB.mono hWU) (fun x _ => xTH N kB q z x) hpos
  have heq : h.jd =ᶠ[𝓝 0] B :=
    Filter.Eventually.mono (hVo.mem_nhds h0V) dkm
  refine ⟨h, Dh, heq, ?_⟩
  intro r hr
  have oq : aPd.jd =
      aYb := by funext x; ext v w; rfl
  have zL : (fun x => h.jd x -
      aPd.jd x) =ᶠ[𝓝 0]
      (fun x => B x - aYb x) := by
    filter_upwards [heq] with x hx
    rw [hx, oq]
  rw [← iteratedFDeriv_sub_apply
    ((h.afL 0).of_le (by exact_mod_cast le_top))
    ((aPd.afL 0).of_le
      (by exact_mod_cast le_top))]
  simp only [Pi.sub_def]
  rw [(zL.iteratedFDeriv ℝ r).self_of_nhds]
  exact (hbound N aiw kB q hz r hr).trans_lt (yJ.trans_le (min_le_left _ _))
theorem xTK
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (q : aZ) {z : ℝ} (hz : z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    {h : RiemannianMetric 3 E3} (Dh : aO h)
    (heq : h.jd =ᶠ[𝓝 0] ddN N kB q z) :
    let Q := N.scale⁻¹ ^ 2
    let p := N.alC.aaF tau kB (N.cO (q, z))
    Dh.aF 0 = (1 - tau) * F.scalar p / Q ∧
      Dh.laplacian Dh.aF 0 =
        (1 - tau) ^ 2 *
          (F.connection p.1).laplacian (F.connection p.1).aF p.2 / Q ^ 2 := by
  let Q := N.scale⁻¹ ^ 2
  let a := 1 - tau
  let f := l3p N kB q z
  let L := dFu kB
  let U : Set E3 := {x | ((0, z) + L x).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹}
  have hU : IsOpen U := isOpen_Ioo.preimage
    (continuous_snd.comp (continuous_const.add L.continuous))
  have h0U : 0 ∈ U := by simpa only [U, mem_ofPred_eq, map_zero, add_zero] using hz
  obtain ⟨W, hW, hWo, h0W⟩ := mem_nhds_iff.mp (heq.and (hU.mem_nhds h0U))
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f W := fun x hx =>
    (pP1 N kB q z (hW hx).2).contMDiffWithinAt
  have d7 : ∀ x ∈ W, ∀ v w : TangentSpace (𝓡 3) x,
      h.inner x v w = (Q / a) * (F.metric (t + tau / Q)).inner (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) := by
    intro x hx v w
    change h.jd x v w = _
    rw [(hW hx).1]
    rfl
  have hQ : 0 < Q := sq_pos_of_pos (inv_pos.mpr N.iO)
  have ha : 0 < a := by dsimp only [a]; linarith [kB.2]
  have hzero : f 0 = N.alC.forward tau kB (N.cO (q, z)) := by
    simp only [f, l3p, map_zero, add_zero,
      Poincare.Geometry.Riemannian.akh.a9O]
  have hscalar := dEn Dh (F.connection (t + tau / Q))
    (div_pos hQ ha) hWo hf d7 h0W
  have ab7 := pP3 Dh (F.connection (t + tau / Q))
    (div_pos hQ ha) hWo hf d7 h0W
  rw [hzero] at hscalar ab7
  constructor
  · change Dh.aF 0 = a * (F.connection (t + tau / Q)).aF
      (N.alC.forward tau kB (N.cO (q, z))) / Q
    rw [hscalar]
    field_simp
  · change Dh.laplacian Dh.aF 0 = a ^ 2 *
      (F.connection (t + tau / Q)).laplacian (F.connection (t + tau / Q)).aF
        (N.alC.forward tau kB (N.cO (q, z))) / Q ^ 2
    rw [ab7]
    field_simp
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
theorem xUA (F : uO.{u})
    (b : F.alS) (t : ℝ) (ht : t ∈ (F.box b).interval)
    (x : (F.box b).carrier.carrier) :
    ((F.box b).flow.connection t).laplacian ((F.box b).flow.connection t).aF x =
      (F.connection t).laplacian (F.connection t).aF
        ((F.box b).forward t ht x) := by
  simpa only [one_pow, div_one] using pP3
    ((F.box b).flow.connection t) (F.connection t) (by norm_num : (0 : ℝ) < 1)
    isOpen_univ ((F.box b).aa6 t ht).contMDiffOn
    (fun y _ v w => by simpa only [one_mul] using ((F.box b).amg t ht y v w).symm)
    (mem_univ x)
theorem xUB (F : uO.{u})
    (b : F.alS) (t : ℝ) (ht : t ∈ (F.box b).interval)
    (x : (F.box b).carrier.carrier) :
    ((F.box b).flow.connection t).laplacian ((F.box b).flow.connection t).aF x +
        2 * ((F.box b).flow.connection t).z6 x =
      (F.connection t).laplacian (F.connection t).aF
          ((F.box b).forward t ht x) +
        2 * (F.connection t).z6 ((F.box b).forward t ht x) := by
  have awc := k6.eQn
    ((F.box b).flow.connection t) (F.connection t) isOpen_univ
    ((F.box b).aa6 t ht).contMDiffOn
    (fun y _ v w => ((F.box b).amg t ht y v w).symm) (mem_univ x)
  rw [xUA F b t ht x, awc]
noncomputable def bee
    {F : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI F C origin scale I U) (x : C.carrier) (s : ℝ) : ℝ := by
  classical
  exact if hs : s ∈ I then F.scalar (e.aaF s hs x) / scale else 0
variable {F : uO.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem jT7
    (jo : kD.{u})
    (e : abI F C origin scale I U)
    {s : ℝ} (hs : s ∈ I) {x : C.carrier} (hx : x ∈ U) :
    let p := e.aaF s hs x
    HasDerivWithinAt (bee e x)
      (((F.connection p.1).laplacian (F.connection p.1).aF p.2 +
        2 * (F.connection p.1).z6 p.2) / scale ^ 2) I s := by
  obtain ⟨b, y, eta, jh, lV⟩ := e.aAZ s hs x hx
  let K := I ∩ Metric.ball s eta
  have hsK : s ∈ K := ⟨hs, Metric.mem_ball_self jh⟩
  obtain ⟨hb, hy⟩ := lV s hs (by simpa only [sub_self, abs_zero] using jh)
  have hmap : MapsTo (fun r : ℝ => origin + r / scale) K (F.box b).interval := by
    intro r hr
    obtain ⟨hrb, _⟩ := lV r hr.1
      (by simpa only [Metric.mem_ball, Real.dist_eq] using hr.2)
    exact hrb
  have lB : HasDerivAt (fun r : ℝ => origin + r / scale) (1 / scale) s :=
    ((hasDerivAt_id s).div_const scale).const_add origin
  have hd := ((jo.ay4 3 _ _ (F.box b).flow
    (origin + s / scale) hb y).comp s lB.hasDerivWithinAt hmap).div_const scale
  have aap : ∀ r ∈ K, bee e x r =
      ((F.box b).flow.connection (origin + r / scale)).aF y / scale := by
    intro r hr
    obtain ⟨hrb, dAz⟩ := lV r hr.1
      (by simpa only [Metric.mem_ball, Real.dist_eq] using hr.2)
    simp only [bee, dif_pos hr.1, uO.scalar,
      abI.aaF, dAz]
    rw [cTA F b (origin + r / scale) hrb y]
  have hdK := hd.congr_of_mem aap hsK
  have hdI := (hasDerivWithinAt_inter (Metric.ball_mem_nhds s jh)).mp hdK
  apply hdI.congr_deriv
  rw [xUB F b (origin + s / scale) hb y, ← hy]
  dsimp only [abI.aaF]
  simp only [div_eq_mul_inv, one_mul]
  ring
theorem pQa
    (jo : kD.{u})
    (e : abI F C origin scale I U)
    {s : ℝ} (hs : s ∈ I) {x : C.carrier} (hx : x ∈ U)
    (cQ : |(F.connection (origin + s / scale)).laplacian
        (F.connection (origin + s / scale)).aF (e.forward s hs x)| ≤
      ((F.connection (origin + s / scale)).aF (e.forward s hs x)) ^ 2 / 6) :
    let p := e.aaF s hs x
    let d := ((F.connection p.1).laplacian (F.connection p.1).aF p.2 +
      2 * (F.connection p.1).z6 p.2) / scale ^ 2
    HasDerivWithinAt (bee e x) d I s ∧
      (bee e x s) ^ 2 / 2 ≤ d := by
  refine ⟨jT7 jo e hs hx, ?_⟩
  have hsign := xUC
    (F.connection (origin + s / scale)) (e.forward s hs x) cQ
  have hdiv := div_le_div_of_nonneg_right hsign (sq_nonneg scale)
  simpa only [bee, dif_pos hs, uO.scalar,
    abI.aaF, div_pow, div_right_comm] using hdiv
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v w
namespace PoincareMT.M32
private theorem xTj
    {M : Type u} {L : Type v} [Qb M] [Qb L]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qc (Qa ℝ (Fin 3)) L]
    (E : Qn L M)
    (hE : Qk (𝓡 3) (𝓡 3) ∞ E E.source)
    (hEi : Qk (𝓡 3) (𝓡 3) ∞ E.symm E.target)
    {y : M} (hy : y ∈ E.target) (v : Qf (𝓡 3) y) :
    mfderiv (𝓡 3) (𝓡 3) E (E.symm y)
      (mfderiv (𝓡 3) (𝓡 3) E.symm y v) = v := by
  have hh := mfderiv_comp y
    ((hE.contMDiffAt (E.open_source.mem_nhds (E.map_target hy))).mdifferentiableAt
      (by simp))
    ((hEi.contMDiffAt (E.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
  have heq : E ∘ E.symm =ᶠ[𝓝 y] id := by
    filter_upwards [E.open_target.mem_nhds hy] with z hz
    exact E.right_inv hz
  rw [heq.mfderiv_eq, mfderiv_id] at hh
  exact (congrArg (fun A => A v) hh).symm
variable {M : Type u} {L : Type v} {C : Type w}
  [Qb M] [Qb L] [Qb C]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qc (Qa ℝ (Fin 3)) L] [Qd (𝓡 3) ∞ L]
  [Qc (Qa ℝ (Fin 2)) C] [Qd (𝓡 2) ∞ C]
  {gM : RiemannianMetric 3 M}
omit [Qd (𝓡 3) ∞ L] [Qd (𝓡 2) ∞ C] in
private theorem xTk
    (N : d9 gM) (E : Qn L M)
    (hEi : Qk (𝓡 3) (𝓡 3) ∞ E.symm E.target)
    (dQ : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L)
    {a : ℝ} (ha : a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (q : aZ) (hy : N.cO (q, a) ∈ E.target)
    (v : Qf (𝓡 2) q) :
    mfderiv (𝓡 2) (𝓡 2)
      (fun p : aZ => (dQ.symm (E.symm (N.cO (p, a)))).1) q v =
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) dQ.symm
        (E.symm (N.cO (q, a)))
        (mfderiv (𝓡 3) (𝓡 3) E.symm (N.cO (q, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, a) (v, 0)))).1 := by
  have hi := (hEi.contMDiffAt (E.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hs := (N.dRR ha).mdifferentiableAt (by simp) (x := q)
  have hp := dQ.symm.contMDiff.mdifferentiable (by simp)
    (E.symm (N.cO (q, a)))
  change mfderiv (𝓡 2) (𝓡 2)
    (Prod.fst ∘ (dQ.symm ∘ (E.symm ∘ (fun p : aZ =>
      N.cO (p, a))))) q v = _
  erw [mfderiv_comp q mdifferentiableAt_fst (hp.comp q (hi.comp q hs)),
    mfderiv_comp q hp (hi.comp q hs), mfderiv_comp q hi hs, mfderiv_fst]
  change (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) dQ.symm _
    (mfderiv (𝓡 3) (𝓡 3) E.symm _
      (mfderiv (𝓡 2) (𝓡 3) (fun p : aZ => N.cO (p, a)) q v))).1 = _
  rw [N.lFG ha]
variable [Qe M] [Qg M] [T2Space M] [T3Space M]
theorem xTe
    (gC : RiemannianMetric 2 C) (gL : RiemannianMetric 3 L)
    (DL : aO gL) (DM : aO gM)
    (dQ : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L)
    (ad7 : ∀ (z : C × ℝ) (v w : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      gL.inner (dQ z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) dQ z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) dQ z w) =
        gC.inner z.1 v.1 w.1 + v.2 * w.2)
    (E : Qn L M)
    (hE : Qk (𝓡 3) (𝓡 3) ∞ E E.source)
    (hEi : Qk (𝓡 3) (𝓡 3) ∞ E.symm E.target)
    (N : d9 gM) {a : ℝ} (ha : a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (q : aZ) (hy : N.cO (q, a) ∈ E.target)
    {Q Lambda delta : ℝ} (hQ : 0 < Q) (_hLambda : 0 < Lambda) (hdelta : 0 ≤ delta)
    (jg : Q * N.scale ^ 2 ≤ Lambda) (cQ : delta * Lambda ≤ 1 / 100)
    (d7 : ∀ v : Qf (𝓡 3) (E.symm (N.cO (q, a))),
      gL.inner (E.symm (N.cO (q, a))) v v ≤
        2 * Q * gM.inner (E (E.symm (N.cO (q, a))))
          (mfderiv (𝓡 3) (𝓡 3) E (E.symm (N.cO (q, a))) v)
          (mfderiv (𝓡 3) (𝓡 3) E (E.symm (N.cO (q, a))) v))
    (asQ : ∀ v : Qf (𝓡 3) (E.symm (N.cO (q, a))),
      |DM.e4 (E (E.symm (N.cO (q, a))))
          (mfderiv (𝓡 3) (𝓡 3) E (E.symm (N.cO (q, a))) v)
          (mfderiv (𝓡 3) (𝓡 3) E (E.symm (N.cO (q, a))) v) -
        DL.e4 (E.symm (N.cO (q, a))) v v| ≤
          delta * gL.inner (E.symm (N.cO (q, a))) v v)
    (ach : ∀ z ∈ N.acG, ∀ v : aiK z,
      |DM.e4 (N.cO z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v) -
        (1 / 2 : ℝ) * (ada 0 z v v - v.2 ^ 2)| ≤
          (1 / 100 : ℝ) * ada 0 z v v) :
    Function.Bijective (mfderiv (𝓡 2) (𝓡 2)
      (fun p : aZ => (dQ.symm (E.symm (N.cO (p, a)))).1) q) := by
  let A := mfderiv (𝓡 2) (𝓡 2)
    (fun p : aZ => (dQ.symm (E.symm (N.cO (p, a)))).1) q
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    let y := N.cO (q, a)
    let x := E.symm y
    let w : Qf (𝓡 3) y :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, a) (v, 0)
    let u : Qf (𝓡 3) x := mfderiv (𝓡 3) (𝓡 3) E.symm y w
    let Y := ada 0 (q, a) (v, 0) (v, 0)
    have aIm : (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) dQ.symm x u).1 = 0 := by
      have hp := xTk N E hEi dQ ha q hy v
      change A v = (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) dQ.symm x u).1 at hp
      exact hp.symm.trans hv
    have aFu : DL.e4 x u u = 0 :=
      xS2 gC gL DL dQ ad7 x u aIm
    have hmap : mfderiv (𝓡 3) (𝓡 3) E x u = w :=
      xTj E hE hEi hy w
    have hxy : E x = y := E.right_inv hy
    have hY : 0 ≤ Y := by
      change 0 ≤ ada 0 (q, a) (v, 0) (v, 0)
      rw [← b6z (q, a) (v, 0) (v, 0)]
      by_cases hz : (v, (0 : ℝ)) = (0 : aiK (q, a))
      · simp [hz]
      · exact (a6J.pos (q, a) (v, 0) hz).le
    have xTl := (N.bAA (z := (q, a)) ha (v, 0)).2
    change gM.inner y w w ≤ (1 + N.epsilon) * N.scale ^ 2 * Y at xTl
    have hhi : gM.inner y w w ≤ (3 / 2 : ℝ) * N.scale ^ 2 * Y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr N.aiJ.le)
        (mul_nonneg (sq_nonneg N.scale) hY)]
    have pPI := ach (q, a) ⟨mem_univ _, ha⟩ (v, 0)
    change |DM.e4 y w w - (1 / 2 : ℝ) * (Y - (0 : ℝ) ^ 2)| ≤
      (1 / 100 : ℝ) * Y at pPI
    have b59 : (49 / 100 : ℝ) * Y ≤ DM.e4 y w w := by
      have hh := (abs_le.mp pPI).1
      norm_num at hh
      linarith
    have l3c := d7 u
    change gL.inner x u u ≤ 2 * Q * gM.inner (E x)
      (mfderiv (𝓡 3) (𝓡 3) E x u) (mfderiv (𝓡 3) (𝓡 3) E x u) at l3c
    rw [hmap, hxy] at l3c
    have hcomp : gL.inner x u u ≤ 3 * Q * N.scale ^ 2 * Y := by
      calc
        _ ≤ 2 * Q * gM.inner y w w := l3c
        _ ≤ 2 * Q * ((3 / 2 : ℝ) * N.scale ^ 2 * Y) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
        _ = _ := by ring
    have l3d := asQ u
    change |DM.e4 (E x) (mfderiv (𝓡 3) (𝓡 3) E x u)
      (mfderiv (𝓡 3) (𝓡 3) E x u) - DL.e4 x u u| ≤
      delta * gL.inner x u u at l3d
    rw [hmap, hxy, aFu, sub_zero] at l3d
    have b1x : DM.e4 y w w ≤ (3 / 100 : ℝ) * Y := by
      calc
        _ ≤ delta * gL.inner x u u := (le_abs_self _).trans l3d
        _ ≤ delta * (3 * Q * N.scale ^ 2 * Y) :=
          mul_le_mul_of_nonneg_left hcomp hdelta
        _ = (3 * delta * Y) * (Q * N.scale ^ 2) := by ring
        _ ≤ (3 * delta * Y) * Lambda :=
          mul_le_mul_of_nonneg_left jg (by positivity)
        _ = (3 * (delta * Lambda)) * Y := by ring
        _ ≤ (3 * (1 / 100 : ℝ)) * Y := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left cQ (by norm_num : (0 : ℝ) ≤ 3)) hY
        _ = _ := by ring
    have d6g : Y = 0 := by linarith
    by_contra aZy
    have ioh : (v, (0 : ℝ)) ≠ (0 : aiK (q, a)) := by
      intro hh
      exact aZy (congrArg Prod.fst hh)
    have hp := a6J.pos (q, a) (v, 0) ioh
    exact hp.ne' ((b6z (q, a) (v, 0) (v, 0)).trans d6g)
  let : FiniteDimensional ℝ (Qf (𝓡 2) q) := by
    unfold TangentSpace
    infer_instance
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj⟩
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M32
section Scale
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem pRt (N : d9 g)
    (D : aO g) : N.scale ^ 2 * D.aF N.center = 1 := by
  have hscalar : D.aF N.center = N.connection.aF N.center := by
    unfold aO.aF aO.e4
    simp_rw [D.bHY N.connection N.center]
  rw [hscalar]
  exact jVT N
theorem xY8 (N N' : d9 g)
    (hscalar : (1 / 2 : ℝ) ≤ N.scale ^ 2 * N.connection.aF N'.center) :
    N'.scale ≤ 2 * N.scale := by
  have hnormal := pRt N' N.connection
  have hmul := mul_le_mul_of_nonneg_left hscalar (sq_nonneg N'.scale)
  have hprod : N'.scale ^ 2 * (N.scale ^ 2 * N.connection.aF N'.center) =
      N.scale ^ 2 := by
    calc
      _ = N.scale ^ 2 * (N'.scale ^ 2 * N.connection.aF N'.center) := by ring
      _ = N.scale ^ 2 := by rw [hnormal, mul_one]
  rw [hprod] at hmul
  nlinarith [N.iO, N'.iO]
theorem xY9 (N N' : d9 g)
    (hscalar : |N.scale ^ 2 * N.connection.aF N'.center - 1| < 1 / 2) :
    N'.scale ≤ 2 * N.scale :=
  xY8 N N'
    (by linarith [(abs_lt.mp hscalar).1])
end Scale
theorem xZa :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qg M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (N N' : d9 g),
        N.epsilon ≤ l8 →
        N'.center ∈ N.region (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2) →
        N'.scale ≤ 2 * N.scale ∧ N'.lK ⊆ N.carrier := by
  obtain ⟨aLZ, hpos₁, bXb, hscalar⟩ :=
    l4k.{u} (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨a9d, hpos₂, _, aor⟩ :=
    d9.whn.{u}
  refine ⟨min aLZ a9d, lt_min hpos₁ hpos₂,
    (min_le_left _ _).trans bXb, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' he hcenter
  have jg := xY9 N N'
    (hscalar N (he.trans (min_le_left _ _)) N'.center hcenter.1)
  exact ⟨jg, aor N N' (he.trans (min_le_right _ _)) jg hcenter⟩
theorem xZb :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qg M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {epsilon : ℝ},
        0 < epsilon → epsilon ≤ l8 → ∀ N N' : d9 g,
        N.epsilon = epsilon → N'.epsilon = epsilon →
        N'.center ∈ N.region (-epsilon⁻¹ / 2) (epsilon⁻¹ / 2) →
        ∃ h : aZ → ℝ, Qq h ∧
          (∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∧
          N'.lK = range (fun q => N.cO (q, h q)) := by
  obtain ⟨aLZ, hpos₁, bXb, aor⟩ := xZa.{u}
  obtain ⟨a9d, hpos₂, _, asQ⟩ := d9.eQi.{u}
  refine ⟨min aLZ a9d, lt_min hpos₁ hpos₂,
    (min_le_left _ _).trans bXb, ?_⟩
  intro M _ _ _ _ _ _ _ g epsilon _ he N N' hN hN' hcenter
  obtain ⟨jg, hsubset⟩ := aor N N'
    (hN ▸ he.trans (min_le_left _ _)) (by simpa only [hN] using hcenter)
  apply N.pRu N' hsubset
  apply N.pRv N' hsubset
  intro q
  exact N.pfA N.connection N' q
    (hsubset (N'.bkT ▸ mem_range_self q)) jg
    (asQ N N.connection (hN ▸ he.trans (min_le_right _ _)))
    (asQ N' N.connection (hN' ▸ he.trans (min_le_right _ _)))
theorem pQ3 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qg M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {epsilon : ℝ},
        0 < epsilon → epsilon ≤ l8 → ∀ N N' : d9 g,
        N.epsilon = epsilon → N'.epsilon = epsilon →
        N'.center ∈ N.region (-epsilon⁻¹ / 2) (epsilon⁻¹ / 2) →
        ∃ (e : M ≃ₜ M) (K : Set M), Qi K ∧ K ⊆ N.carrier ∧
          (∀ x, x ∉ K → e x = x) ∧
          e '' connectedComponent N.center = connectedComponent N'.center ∧
          e '' N.lK = N'.lK := by
  obtain ⟨l8, hpos, cQ, r7⟩ := xZb.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g epsilon aqp he N N' hN hN' hcenter
  obtain ⟨h, hh, hdom, aaW⟩ := r7 aqp he N N' hN hN' hcenter
  obtain ⟨r, hr, hrN, hbound⟩ := N.bPw h hh hdom
  refine ⟨N.bv1 hr hrN h hh hbound, N.bTF r,
    N.dDv hrN, N.bAR hrN,
    fun x hx => N.bXx hr hrN h hh hbound hx, ?_, ?_⟩
  · rw [N.jWf]
    exact connectedComponent_eq (N.bhJ hcenter.1)
  · exact (N.b1S hr hrN h hh hbound).trans aaW.symm
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped PoincareMT.dFs
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
variable {F : uO.{u}} {t epsilon : ℝ}
private theorem xXD (N : zS F t epsilon) :
    N.scale = (Real.sqrt (F.scalar ⟨t, N.center⟩))⁻¹ := by
  rw [N.bII, neg_div, Real.rpow_neg N.aiy.le, Real.sqrt_eq_rpow]
  rfl
theorem xXE
    (N : zS F t epsilon) (hepsilon : epsilon < 1 / 2)
    {r : ℝ} (hr : 0 < r)
    (kq : |F.aPX ⟨t, N.center⟩| ≤ r⁻¹ ^ 2) :
    r ≤ 2 * N.scale := by
  have hscalar := (F.connection t).b82 N.center
  have hR : (F.connection t).aF N.center ≤ 3 * r⁻¹ ^ 2 := by
    exact hscalar.trans (by
      norm_num only [Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans kq) (by norm_num))
  have hnorm := jVT (atU N hepsilon)
  change N.scale ^ 2 * (F.connection t).aF N.center = 1 at hnorm
  have hm := mul_le_mul_of_nonneg_left hR (sq_nonneg r)
  have hcancel : r ^ 2 * (3 * r⁻¹ ^ 2) = 3 := by field_simp [hr.ne']
  rw [hcancel] at hm
  have hm' := mul_le_mul_of_nonneg_left hm (sq_nonneg N.scale)
  have hprod : N.scale ^ 2 * (r ^ 2 * (F.connection t).aF N.center) = r ^ 2 := by
    calc
      _ = r ^ 2 * (N.scale ^ 2 * (F.connection t).aF N.center) := by ring
      _ = r ^ 2 := by rw [hnorm, mul_one]
  rw [hprod] at hm'
  nlinarith [N.iO]
theorem xXy (N : zS F t epsilon)
    (hepsilon : epsilon < 1 / 2) (r₀ : ℝ) :
    chx F ⟨t, N.center⟩ bMH r₀ := by
  intro r hr _ _ e aro kq
  have hzero : (0 : ℝ) ∈ Ioc (-r ^ 2) 0 := ⟨by nlinarith [sq_pos_of_pos hr], le_rfl⟩
  have hcenter : N.center ∈ (F.metric t).ball N.center r := by
    change (F.metric t).edist N.center N.center < ENNReal.ofReal r
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr hr
  have htop := kq 0 hzero N.center hcenter
  rw [aro hzero N.center hcenter] at htop
  have bn5 := xXE N hepsilon hr htop
  have hv := pRb (atU N hepsilon) hr bn5
  rw [PoincareMT.Proofs.M15.gxw]
  exact hv
theorem xXF
    (N : zS F t epsilon) (hepsilon : epsilon < 1 / 2) :
    ENNReal.ofReal (bMH /
        (Real.sqrt (F.scalar ⟨t, N.center⟩)) ^ 3) ≤
      m7 (F.metric t)
        ((F.metric t).ball N.center (1 / Real.sqrt (F.scalar ⟨t, N.center⟩))) := by
  have hv := pRb
    (atU N hepsilon) N.iO
    (show N.scale ≤ 2 * N.scale by linarith [N.iO])
  change ENNReal.ofReal (bMH * N.scale ^ 3) ≤
    (F.metric t).e6 ((F.metric t).ball N.center N.scale) at hv
  rw [xXD, inv_pow, ← div_eq_mul_inv] at hv
  rw [PoincareMT.Proofs.M15.gxw, one_div]
  exact hv
theorem xVS (S : aew.{u})
    (ach : ∀ᶠ k : ℕ in Filter.atTop,
      ∃ epsilon : ℝ, epsilon < 1 / 2 ∧
        ∃ N : zS (S.flow k) (S.base k).1 epsilon,
          N.center = (S.base k).2) :
    ∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ENNReal.ofReal (v / (Real.sqrt (S.scale k)) ^ 3) ≤
        m7 ((S.flow k).metric (S.base k).1) (S.aj2 k rho) := by
  refine ⟨1, bMH, zero_lt_one, pQ9, ?_⟩
  filter_upwards [ach] with k hk
  obtain ⟨epsilon, hepsilon, N, hcenter⟩ := hk
  simpa only [aew.aj2, aew.scale,
    hcenter, Sigma.eta] using xXF N hepsilon
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
noncomputable def pRE (horn : apt E epsilon)
    (A : aKf.{u}) (hepsilon : 0 < epsilon)
    (cQ : epsilon ≤ A.l8) : axp (E.extended.metric T) where
  epsilon := epsilon
  epsilon_pos := hepsilon
  bIU := A.l8
  cgC := A.dn2
  ca8 := A.b2j
  aBZ := cQ
  X := horn.carrier
  bho := ⟨by
    let q : aZ := Classical.choice (inferInstance : Nonempty aZ)
    exact ⟨horn.coordinate (q, ⟨0, le_rfl, by norm_num⟩), Subtype.property _⟩,
    horn.c06⟩
  vP := {N | N.epsilon = epsilon ∧ N.center ∈ horn.carrier}
  bCK := by
    intro x hx
    obtain ⟨N, hN⟩ := horn.cKc x hx
    let kF : epsilon < 1 / 2 :=
      (cQ.trans A.b2j).trans_lt (by norm_num)
    refine ⟨N.atU kF, ⟨rfl, ?_⟩, hN⟩
    change N.center ∈ horn.carrier
    rw [hN]
    exact hx
  aR8 := fun _ hN => hN.1
end PoincareMT.apt
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aEd
theorem xZs
    (jo : kD.{u}) (F : uO.{u})
    (b : F.alS) (t : ℝ) (ht : t ∈ (F.box b).interval)
    (z : (F.box b).carrier.carrier) :
    ((F.box b).flow.connection t).laplacian
        ((F.box b).flow.connection t).aF z +
        2 * ((F.box b).flow.connection t).z6 z =
      (F.connection t).laplacian (F.connection t).aF ((F.box b).forward t ht z) +
        2 * (F.connection t).z6 ((F.box b).forward t ht z) := by
  have d7 (y : (F.box b).carrier.carrier) (_ : y ∈ Set.univ)
      (v w : Qf (𝓡 3) y) := ((F.box b).amg t ht y v w).symm
  rw [l4p ((F.box b).flow.connection t) (F.connection t)
    isOpen_univ ((F.box b).aa6 t ht).contMDiffOn d7 (mem_univ z),
    aO.eQn ((F.box b).flow.connection t)
      (F.connection t) (jo.acO 3 _ (F.metric t) (F.connection t))
      isOpen_univ ((F.box b).aa6 t ht).contMDiffOn d7 (mem_univ z)]
end PoincareMT.aEd
namespace PoincareMT.zS
theorem xZt
    (jo : kD.{u}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {t ε : ℝ}
        (N : zS F t ε), ε ≤ ε₀ →
      ∀ (b : F.alS) (ht : t ∈ (F.box b).interval)
        (z : (F.box b).carrier.carrier), (F.box b).forward t ht z = N.center →
        ∃ d : ℝ,
          HasDerivWithinAt (fun s => ((F.box b).flow.connection s).aF z) d
            (F.box b).interval t ∧
          (1 / 2 : ℝ) * (F.connection t).aF N.center ^ 2 ≤ d := by
  obtain ⟨ε₀, hε₀, cQ, aby⟩ := d9.xZk.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro F t ε N hε b ht z hcenter
  have kF : ε < 1 / 2 := lt_of_le_of_lt (hε.trans cQ) (by norm_num)
  have hbound := aby (N.atU kF) (F.connection t) hε
  refine ⟨_, jo.ay4 3 _ _ (F.box b).flow t ht z, ?_⟩
  rw [aEd.xZs jo F b t ht z, hcenter]
  exact hbound
end PoincareMT.zS
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x3z
    (H : zX F T M) (g9 : kD.{u})
    (x₀ : H.aej g9)
    (hx₀ : 0 < (H.agV g9).aF x₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
        ∀ N : nJ (F.metric t),
          N.epsilon ≤ nJ.fZk.{u} →
          N.aan ≤ H.constant → N.connection = F.connection t →
          H.reference.forward t ht x₀ ∈ N.core →
          ∀ p ∈ N.core, ∀ y ∉ N.carrier,
            ENNReal.ofReal (N.ajj p + δ) ≤ (F.metric t).edist p y := by
  let B := (H.agV g9).aF x₀ + 1
  have hB : 0 < B := by dsimp [B]; linarith
  let δ := (H.constant * B) ^ (-1 / 2 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (mul_pos H.an2 hB) _
  refine ⟨δ, hδ, ?_⟩
  have aIB : ∀ᶠ t in 𝓝[<] T, H.reference.scalar t x₀ < B :=
    (H.cTE g9 x₀).eventually (Iio_mem_nhds (lt_add_one _))
  filter_upwards [aIB] with t aIB
  intro ht N hε hconstant aeS cb8 p hp y hy
  have izC := N.aWy cb8
  have hpos := N.ahx _ izC
  have jg := (N.l5s hconstant izC).2
  rw [aeS, H.reference.aBH] at hpos jg
  have hpow : δ ≤ (H.constant * H.reference.scalar t x₀) ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos H.an2 hpos)
      (mul_le_mul_of_nonneg_left aIB.le H.an2.le) (by norm_num)
  have bvy : δ ≤ N.tZ.scale := hpow.trans jg.le
  have hinv : 200 ≤ N.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ N.epsilon_pos).mpr
    linarith [N.aBZ]
  have adr : δ ≤ (0.8 : ℝ) * N.tZ.scale * N.epsilon⁻¹ := by
    have hm := mul_le_mul_of_nonneg_left hinv N.tZ.iO.le
    nlinarith [N.tZ.iO]
  exact (ENNReal.ofReal_le_ofReal (add_le_add (le_refl (N.ajj p)) adr)).trans
    (N.x3H hε hp hy)
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace zX
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem l43
    (H : zX F T M) (g9 : kD.{u}) (B : ℝ) :
    ∃ A : Set M, Qi A ∧ A ⊆ H.reference.anV ∧
      ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
        ∀ t ∈ Ico s T, {x | H.reference.scalar t x ≤ B} ⊆ A := by
  let K := max (H.r₀⁻¹ ^ 2) B + 1
  have jD : 0 < H.r₀⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr H.cnQ)
  have bS6 : H.r₀⁻¹ ^ 2 ≤ K := by
    dsimp [K]
    linarith [le_max_left (H.r₀⁻¹ ^ 2) B]
  have hBK : B < K := by
    dsimp [K]
    linarith [le_max_right (H.r₀⁻¹ ^ 2) B]
  have hK : 0 < K := jD.trans_le bS6
  obtain ⟨A, hA, b0A, w7⟩ := H.pRX g9 (2 * K)
  let delta := 1 / (4 * (H.awW + 1) * K)
  have hdelta : 0 < delta := by dsimp [delta]; positivity [H.bGd]
  obtain ⟨s, hs, hsT⟩ := exists_between
    (max_lt H.reference.ag9 (sub_lt_self T hdelta))
  have bcL : H.reference.kQ < s := (le_max_left _ _).trans_lt hs
  refine ⟨A, hA, b0A, s, bcL, hsT, ?_⟩
  intro t ht x hx
  have fZa : H.reference.kQ < t := bcL.trans_le ht.1
  have tO : T - t < 1 / (4 * (H.awW + 1) * K) := by
    have := (le_max_right H.reference.kQ (T - delta)).trans_lt hs
    change T - t < delta
    linarith [ht.1]
  have hbound : ∀ z ∈ Ico t T, H.reference.scalar z x ≤ 2 * K := by
    intro z hz
    exact (aho.l4A H.bGd.le
      jD bS6 ((H.iy9 g9 x).mono
        (Ico_subset_Ico_left fZa.le)) (hx.trans_lt hBK)
      (fun w hw => H.izc x w ⟨fZa.trans hw.1, hw.2⟩)
      tO z hz).le
  apply w7 x
  intro a ha
  obtain ⟨z, hz, hzT⟩ := exists_between (max_lt ha ht.2)
  have htz : t < z := (le_max_right a t).trans_lt hz
  exact ⟨z, (le_max_left a t).trans_lt hz, ⟨fZa.le.trans htz.le, hzT⟩,
    hbound z ⟨htz.le, hzT⟩⟩
end zX
namespace aho
theorem pSH :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ}
        (H : zX F T M) (_P04 : kD.{u}),
        H.epsilon ≤ l8 → ∀ x ∈ H.reference.anV,
          ∃ A : Set M, Qi A ∧ A ⊆ H.reference.anV ∧
            ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
              ∀ t (ht : t ∈ Ico H.reference.kQ T), s ≤ t →
                (∀ N : zS F t H.epsilon,
                  N.center = H.reference.forward t ht x →
                  closure (H.reference.inverse t ht '' N.carrier) ⊆ A) ∧
                (∀ N : nJ (F.metric t), N.aan ≤ H.constant →
                  N.connection = F.connection t →
                  H.reference.forward t ht x ∈ N.core →
                  closure (H.reference.inverse t ht '' N.carrier) ⊆ A) := by
  obtain ⟨l8, hpos, cQ, ach⟩ := zS.pRw.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H g9 hepsilon x hx
  obtain ⟨a, B, U, ha, haT, hB, _, hxU, _, hbound⟩ :=
    H.gI5 g9 hx
  obtain ⟨A, hA, b0A, b, hb, hbT, w7⟩ :=
    H.l43 g9 (max 2 H.constant * B)
  refine ⟨A, hA, b0A, max a b, ha.trans_le (le_max_left _ _), max_lt haT hbT, ?_⟩
  intro t ht hst
  have hat : a ≤ t := (le_max_left a b).trans hst
  have hbt : b ≤ t := (le_max_right a b).trans hst
  have hcenter : (F.connection t).aF (H.reference.forward t ht x) ≤ B := by
    rw [H.reference.aBH t ht x]
    exact hbound t ⟨hat, ht.2⟩ x hxU
  have hscalar (y : (F.slice t).carrier) :
      H.reference.scalar t (H.reference.inverse t ht y) =
        (F.connection t).aF y := by
    dsimp only [a5T.scalar]
    rw [← H.reference.aBH t ht (H.reference.inverse t ht y),
      H.reference.z7 t ht y]
  constructor
  · intro N hc
    apply closure_minimal _ hA.isClosed
    rintro y ⟨z, hz, rfl⟩
    apply w7 t ⟨hbt, ht.2⟩
    change H.reference.scalar t (H.reference.inverse t ht z) ≤ max 2 H.constant * B
    rw [hscalar]
    have hn := (ach N hepsilon z hz).2
    rw [hc] at hn
    exact hn.le.trans ((mul_le_mul_of_nonneg_left hcenter (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (le_max_left 2 H.constant) hB.le))
  · intro N hconstant aeS aj8
    apply closure_minimal _ hA.isClosed
    rintro y ⟨z, hz, rfl⟩
    apply w7 t ⟨hbt, ht.2⟩
    change H.reference.scalar t (H.reference.inverse t ht z) ≤ max 2 H.constant * B
    rw [hscalar]
    have bDp := N.aWy aj8
    have hn := N.cSp bDp hz
    have aja := N.ahx _ bDp
    rw [aeS] at hn aja
    exact hn.le.trans ((mul_le_mul_of_nonneg_right hconstant aja.le).trans
      ((mul_le_mul_of_nonneg_left hcenter H.an2.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right 2 H.constant) hB.le)))
end aho
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E}
theorem xZ4 (e : av6 K)
    (A : aKf.{u})
    {epsilon C B : ℝ} (hepsilon : 0 < epsilon) (hC : 0 < C)
    (hle : epsilon ≤ A.l8)
    (jG : ∃ L : ℝ, ∀ x, L ≤ (E.extended.connection T).aF x)
    (kZ : ∀ D : Set ℝ, Qi D →
      Qi ((E.extended.connection T).aF ⁻¹' D))
    (ae8 : ∀ x : (E.extended.slice T).carrier,
      B < (E.extended.connection T).aF x →
        aRg (F := E.extended) T x epsilon C)
    (D : ℝ) :
    ∃ n : ℕ, ∃ Y : Set (E.extended.slice T).carrier,
      IsClosed Y ∧ Qi (frontier Y) ∧ Subtype.val '' e.tail n ⊆ Y ∧
      Y ⊆ K.component ∧
      (∀ x ∈ Y, D ≤ (E.extended.connection T).aF x) ∧
      ∃ iG : auu (E.extended.metric T) Y,
        iG.epsilon = epsilon := by
  let : LocallyCompactSpace (E.extended.slice T).carrier :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 3)) _
  obtain ⟨n, X, jWo, dbt, htail, hXK, hscalar, _, cW⟩ :=
    e.xZ5 jG kZ (max (B + 1) D)
  have adh : ∀ x ∈ X,
      aRg (F := E.extended) T x epsilon C := by
    intro x hx
    apply ae8 x
    have := (le_max_left (B + 1) D).trans (hscalar x hx)
    linarith
  let H := e.pRY X dbt hXK hepsilon hC A.dn2
    A.b2j hle adh
  obtain ⟨region⟩ := A.a21 (E.extended.metric T) H hle
  obtain ⟨R, hR⟩ := region
  cases R with
  | cRN kind as9 azi component union_eq aCA =>
      exact (e.ec3 n component.compact
        (htail.trans aCA)).elim
  | cRO certificate kind component aCA =>
      exact (e.ec3 n certificate.compact
        (htail.trans aCA)).elim
  | dCc cap aCA =>
      exact (e.ec3 n
        (cap.fZb (E.extended.connection T) kZ)
        ((htail.trans aCA).trans subset_closure)).elim
  | fibration fibration =>
      exact (e.ec3 n fibration.compact
        (htail.trans fibration.aCA)).elim
  | iG iG =>
      exact ⟨n, X, jWo, cW, htail, hXK,
        fun x hx => (le_max_right (B + 1) D).trans (hscalar x hx), iG, hR⟩
  | dRQ certificate aCA =>
      have hcap := certificate.cap.fZb
        (E.extended.connection T) kZ
      obtain ⟨V, hV, dqX, _, cze⟩ :=
        exists_open_between_and_isCompact_closure hcap isOpen_univ (subset_univ _)
      obtain ⟨k, hk⟩ := e.izg cze
      let m := max n k
      let Y := X \ V
      have izh : IsClosed Y := jWo.sdiff hV
      have xZ6 : Qi (frontier Y) := by
        apply (cW.union cze).of_isClosed_subset isClosed_frontier
        intro x hx
        have := frontier_inter_subset X Vᶜ hx
        rcases this with hxX | hxV
        · exact Or.inl hxX.1
        · exact Or.inr (frontier_subset_closure (by simpa using hxV.2))
      have xZ7 : Subtype.val '' e.tail m ⊆ Y := by
        intro x hx
        refine ⟨htail (Set.image_mono (e.nested (le_max_left n k)) hx), ?_⟩
        exact fun hxV => Set.disjoint_left.mp (hk m (le_max_right n k)) hx
          (subset_closure hxV)
      have xZ8 : Y ⊆ certificate.iG.carrier := by
        rintro x ⟨hxX, hxV⟩
        have hx := aCA hxX
        rw [certificate.aCZ_union] at hx
        exact hx.resolve_left (fun aLX => hxV (dqX (subset_closure aLX)))
      refine ⟨m, Y, izh, xZ6, xZ7, sdiff_subset.trans hXK,
        fun x hx => (le_max_right (B + 1) D).trans (hscalar x hx.1),
        { certificate.iG with aCA := xZ8 }, ?_⟩
      exact hR.2.1
end PoincareMT.av6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.av6
theorem xZ9 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {T : ℝ}
        (E : awo F T) (K : aRs E)
        (e : av6 K) {epsilon : ℝ}, epsilon ≤ ε₀ →
        (∃ L : ℝ, ∀ x, L ≤ (E.extended.connection T).aF x) →
        (∀ D : Set ℝ, Qi D →
          Qi ((E.extended.connection T).aF ⁻¹' D)) →
        ∀ k : ℕ, ∀ L : Set (E.extended.slice T).carrier, Qi L →
          ∃ n : ℕ, k ≤ n ∧ ∀ m : ℕ, n ≤ m → ∀ x ∈ e.tail m,
            ∀ N : aIR E epsilon, N.center = x.val →
              N.carrier ⊆ Subtype.val '' e.tail k ∧ Disjoint N.carrier L := by
  obtain ⟨ε₀, hε₀, cQ, hscalar⟩ := zS.pRw.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro F T E K e epsilon hε jG kZ k L hL
  let D := E.extended.connection T
  let J := L ∪ Subtype.val '' (e.exhaustion k : Set K.component)
  have hJ : Qi J :=
    hL.union ((e.exhaustion.isCompact k).image continuous_subtype_val)
  obtain ⟨B, hB⟩ := hJ.bddAbove_image D.ayr.continuousOn
  obtain ⟨n, hn⟩ := e.izd jG kZ (2 * max B 0)
  refine ⟨max k n, le_max_left _ _, fun m hnm x hx N hcenter => ?_⟩
  have tW : 2 * max B 0 < D.aF x :=
    hn m ((le_max_right _ _).trans hnm) x hx
  have kO : Disjoint N.carrier J := by
    rw [Set.disjoint_left]
    intro y hyN hyJ
    have acM := (hscalar N hε y hyN).1
    rw [hcenter] at acM
    have j4 := (hB ⟨y, hyJ, rfl⟩).trans (le_max_left B 0)
    change D.aF x / 2 < D.aF y at acM
    linarith
  refine ⟨?_, kO.mono_right subset_union_left⟩
  apply e.l4E k N.c06
    (kO.mono_right subset_union_right) (e.nested ((le_max_left _ _).trans hnm) hx)
  rw [← hcenter]
  exact N.abQ N.aay
end PoincareMT.av6
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
namespace ae2
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] {U : Set M}
theorem l4G (Q : ae2 U)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    Qi (Q.coordinate '' (univ ×ˢ ({a} : Set ℝ))) := by
  simpa only [Icc_self] using Q.aOz ha.1 ha.2
theorem l4H (Q : ae2 U) {S : Set M}
    (hS : IsConnected S) (hSU : S ⊆ U) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (kO : Disjoint S (Q.coordinate '' (univ ×ˢ ({a} : Set ℝ)))) :
    ∃ side : Bool, S ⊆ Q.tail side a := by
  have hne : ∀ x ∈ S, (Q.inverse x).2 ≠ a := by
    intro x hx heq
    apply Set.disjoint_left.mp kO hx
    exact ⟨Q.inverse x, ⟨mem_univ _, heq⟩, Q.z7 (hSU hx)⟩
  have hf : Qm (fun x => (Q.inverse x).2) S :=
    (Q.yF.continuousOn.mono hSU).snd
  obtain ⟨x, hx⟩ := hS.nonempty
  rcases lt_or_gt_of_ne (hne x hx) with hxa | hax
  · refine ⟨false, fun y hy => (Q.a3d false ha).mpr ⟨hSU hy, ?_⟩⟩
    change (Q.inverse y).2 < a
    by_contra h
    obtain ⟨z, hz, hza⟩ := hS.isPreconnected.intermediate_value hx hy hf
      ⟨hxa.le, le_of_not_gt h⟩
    exact hne z hz hza
  · refine ⟨true, fun y hy => (Q.a3d true ha).mpr ⟨hSU hy, ?_⟩⟩
    change a < (Q.inverse y).2
    by_contra h
    obtain ⟨z, hz, hza⟩ := hS.isPreconnected.intermediate_value hy hx hf
      ⟨le_of_not_gt h, hax.le⟩
    exact hne z hz hza
end ae2
namespace av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E}
theorem izf (e : av6 K) (n : ℕ)
    (iG : auu (E.extended.metric T) (Subtype.val '' e.tail n)) :
    ∃ side : Bool, ∀ a ∈ Ioo (0 : ℝ) 1, ∃ k : ℕ, n ≤ k ∧
      ∀ m : ℕ, k ≤ m → Subtype.val '' e.tail m ⊆ iG.cylinder.tail side a := by
  let Q := iG.cylinder
  have kF : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨k₀, hk₀⟩ := e.izg (Q.l4G kF)
  let k := max n k₀
  have hU : Subtype.val '' e.tail k ⊆ iG.carrier :=
    (Set.image_mono (e.nested (le_max_left n k₀))).trans iG.aCA
  obtain ⟨side, kH⟩ := Q.l4H (e.ec2 k) hU
    kF (hk₀ k (le_max_right n k₀))
  refine ⟨side, fun a ha => ?_⟩
  obtain ⟨l, hl⟩ := e.izg
    (Q.aOz (lt_min ha.1 kF.1) (max_lt ha.2 kF.2))
  refine ⟨max k l, (le_max_left n k₀).trans (le_max_left k l), fun m hm x hx => ?_⟩
  have hmk : k ≤ m := (le_max_left k l).trans hm
  have hml : l ≤ m := (le_max_right k l).trans hm
  have hxk : x ∈ Subtype.val '' e.tail k := Set.image_mono (e.nested hmk) hx
  have hxU := hU hxk
  have oC := ((Q.a3d side kF).mp (kH hxk)).2
  apply (Q.a3d side ha).mpr
  refine ⟨hxU, ?_⟩
  have kO := Set.disjoint_left.mp (hl m hml) hx
  cases side
  · change (Q.inverse x).2 < a
    change (Q.inverse x).2 < 1 / 2 at oC
    by_contra h
    apply kO
    exact ⟨Q.inverse x, ⟨mem_univ _,
      (min_le_left a (1 / 2)).trans (le_of_not_gt h),
      oC.le.trans (le_max_right a (1 / 2))⟩, Q.z7 hxU⟩
  · change a < (Q.inverse x).2
    change 1 / 2 < (Q.inverse x).2 at oC
    by_contra h
    apply kO
    exact ⟨Q.inverse x, ⟨mem_univ _,
      (min_le_right a (1 / 2)).trans oC.le,
      (le_of_not_gt h).trans (le_max_left a (1 / 2))⟩, Q.z7 hxU⟩
end av6
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem aduq (N : d9 g)
    (hε : N.epsilon ≤ 1 / 1000) {x y : M}
    (hx : x ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)
    (hy : y ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) :
    g.edist x y ≤ ENNReal.ofReal ((0.51 : ℝ) * N.scale * N.epsilon⁻¹) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let z := N.dD x
  let w := N.dD y
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx.1).2
  have hw : w.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 y hy.1).2
  have hxy : g.edist x y ≤ ENNReal.ofReal
      (N.scale * Real.sqrt (1 + N.epsilon) * Real.sqrt 2 * Real.pi) +
      ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * |w.2 - z.2|) := by
    calc
      _ = g.edist (N.cO (z.1, z.2))
          (N.cO (w.1, w.2)) := by
        rw [Prod.eta, Prod.eta, N.aif hx.1,
          N.aif hy.1]
      _ ≤ g.edist (N.cO (z.1, z.2)) (N.cO (w.1, z.2)) +
          g.edist (N.cO (w.1, z.2)) (N.cO (w.1, w.2)) :=
        Manifold.riemannianEDist_triangle
      _ ≤ _ := add_le_add (N.eQk z.1 w.1 hz)
        (N.dCf w.1 hz hw)
  have mJ : |w.2 - z.2| ≤ N.epsilon⁻¹ / 2 := by
    apply abs_le.mpr
    dsimp [z, w]
    constructor <;> linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2]
  have hinv : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hε (inv_pos.mpr N.epsilon_pos).le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith
  have hroot : Real.sqrt (1 + N.epsilon) ≤ (1.001 : ℝ) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon)]
  have aaW : Real.sqrt (1 + N.epsilon) * Real.sqrt 2 ≤ 2 := by
    have hsq : (Real.sqrt (1 + N.epsilon) * Real.sqrt 2) ^ 2 =
        (1 + N.epsilon) * 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [N.epsilon_pos]),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [N.aiJ, mul_nonneg (Real.sqrt_nonneg (1 + N.epsilon))
      (Real.sqrt_nonneg 2)]
  have hnum : Real.sqrt (1 + N.epsilon) * Real.sqrt 2 * Real.pi +
      Real.sqrt (1 + N.epsilon) * |w.2 - z.2| ≤ (0.51 : ℝ) * N.epsilon⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_right aaW Real.pi_pos.le
    have h2 := mul_le_mul hroot mJ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1.001)
    nlinarith [Real.pi_le_four]
  apply hxy.trans
  have dlq := N.iO
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left hnum N.iO.le]
theorem pfv (N : d9 g)
    (hε : N.epsilon ≤ 1 / 1000) {x y : M}
    (hx : x ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)
    (hy : y ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) :
    g.edist x y ≤ ENNReal.ofReal ((0.51 : ℝ) * N.scale * N.epsilon⁻¹) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qf (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  exact closure_minimal (fun z hz => N.aduq hε hx hz)
    (isClosed_le (continuous_const.edist continuous_id) continuous_const) hy
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem rTZ (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) (v : Qf (𝓡 3) x) :
    |g.inner x v (N.aMA x) -
      N.scale * mvfderiv (𝓡 3) (fun y => (N.dD y).2) x v| ≤
      2 * N.epsilon * g.cV x v := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let L : Qf (𝓡 3) x →ₗ[ℝ] ℝ :=
    (g.inner x).toBilinForm.flip (N.aMA x) -
      N.scale • (mvfderiv (𝓡 3) (fun y => (N.dD y).2) x).toLinearMap
  have hunit (w : Qf (𝓡 3) x) (hw : w ∈ Metric.sphere 0 1) :
      ‖L w‖ ≤ 2 * N.epsilon := by
    have hn : g.cV x w = 1 := mem_sphere_zero_iff_norm.mp hw
    exact N.pgu hx w hn
  have h := LinearMap.bound_of_sphere_bound (𝕜 := ℝ) (E := Qf (𝓡 3) x)
    (r := 1) (by norm_num) (2 * N.epsilon) L hunit v
  change |g.inner x v (N.aMA x) -
    N.scale * mvfderiv (𝓡 3) (fun y => (N.dD y).2) x v| ≤
    (2 * N.epsilon) / 1 * g.cV x v at h
  simpa only [div_one] using h
theorem adji {η : ℝ} (hη : 0 < η) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qe M] [Qg M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB →
      ∀ x : M, x ∈ N.carrier → x ∈ N'.carrier →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ v : Qf (𝓡 3) x,
        |N'.scale * mvfderiv (𝓡 3) (fun y => (N'.dD y).2) x v -
          σ * (N.scale * mvfderiv (𝓡 3) (fun y => (N.dD y).2) x v)| ≤
          η * g.cV x v := by
  obtain ⟨εa, hapos, adjj, mJ⟩ := lmB.{u} (half_pos hη)
  refine ⟨min εa (η / 8), lt_min hapos (by positivity),
    (min_le_left _ _).trans adjj, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' x hx hx'
  obtain ⟨σ, hσ, lZ⟩ := mJ N N'
    (hN.trans (min_le_left _ _)) (hN'.trans (min_le_left _ _)) x hx hx'
  refine ⟨σ, hσ, ?_⟩
  intro v
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let a := N.aMA x
  let a' := N'.aMA x
  let l := N.scale * mvfderiv (𝓡 3) (fun y => (N.dD y).2) x v
  let l' := N'.scale * mvfderiv (𝓡 3) (fun y => (N'.dD y).2) x v
  have nrD : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hpair := N.rTZ hx v
  have aT8 := N'.rTZ hx' v
  have hcs : |g.inner x v (a' - σ • a)| ≤ g.cV x v * (η / 2) := by
    exact (abs_real_inner_le_norm v (a' - σ • a)).trans
      (mul_le_mul_of_nonneg_left lZ.le (Real.sqrt_nonneg _))
  have heq : l' - σ * l = -(g.inner x v a' - l') +
      g.inner x v (a' - σ • a) + σ * (g.inner x v a - l) := by
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  have aed : 2 * N'.epsilon + η / 2 + 2 * N.epsilon ≤ η := by
    have hn := hN.trans (min_le_right _ _)
    have hn' := hN'.trans (min_le_right _ _)
    linarith
  change |l' - σ * l| ≤ η * g.cV x v
  calc
    _ ≤ |g.inner x v a' - l'| + |g.inner x v (a' - σ • a)| +
        |g.inner x v a - l| := by
      rw [heq]
      simpa only [abs_neg, abs_mul, nrD, one_mul] using
        (abs_add_le (-(g.inner x v a' - l') + g.inner x v (a' - σ • a))
          (σ * (g.inner x v a - l))).trans
            (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2 * N'.epsilon * g.cV x v + g.cV x v * (η / 2) +
        2 * N.epsilon * g.cV x v := add_le_add (add_le_add aT8 hcs) hpair
    _ = (2 * N'.epsilon + η / 2 + 2 * N.epsilon) * g.cV x v := by ring
    _ ≤ η * g.cV x v :=
      mul_le_mul_of_nonneg_right aed (Real.sqrt_nonneg _)
theorem adjk {η : ℝ} (hη : 0 < η) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qe M] [Qg M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB →
      ∀ x : M, x ∈ N.carrier → x ∈ N'.carrier →
      ∀ v : Qf (𝓡 3) x,
      mvfderiv (𝓡 3) (fun y => (N.dD y).2) x v = 0 →
        |N'.scale * mvfderiv (𝓡 3) (fun y => (N'.dD y).2) x v| ≤
          η * g.cV x v := by
  obtain ⟨ε, hpos, hcap, adh⟩ := adji.{u} hη
  refine ⟨ε, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' x hx hx' v hv
  obtain ⟨σ, _, h⟩ := adh N N' hN hN' x hx hx'
  simpa only [hv, mul_zero, sub_zero] using h v
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem rRR
    (hS : ca5)
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : bnP g)
    (P : PoincareMT.ata
      M C.puncture C.carrier)
    (c h : ℝ) (hh : 0 < h)
    (hleft : -C.epsilon⁻¹ < c - h)
    (hright : c + h < C.epsilon⁻¹) :
    let H := C.epsilon⁻¹
    let Omega : Set e8 := univ ×ˢ Ioo (-H) H
    ∃ (p0 : vG) (F : e8 → vG),
      (Quotient.mk' p0 : akp) = C.puncture ∧
      MapsTo F Omega (aAL C.puncture) ∧
      EqOn (P.cover ∘ F) C.cO Omega ∧
      IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F Omega ∧
      InjOn F Omega ∧
      Disjoint (F '' Omega) ((fun z => -F z) '' Omega) ∧
      (∀ s ∈ Ioo (-H) H,
        let T : Set vG := F '' (univ ×ˢ Ioo s H)
        let Sigma : Set vG := F '' (univ ×ˢ ({s} : Set ℝ))
        let B : Set vG := T ∪ {p0}
        IsOpen B ∧ IsConnected B ∧ IsCompact (closure B) ∧
        closure B = B ∪ Sigma ∧ interior (closure B) = B ∧
        frontier (closure B) = Sigma ∧
        Disjoint (closure B)
          ((fun x : vG => -x) '' closure B) ∧
        aAL C.puncture ∩
            P.cover ⁻¹' (C.carrier \ C.region s H) =
          (B ∪ (fun x : vG => -x) '' B)ᶜ) ∧
      let theta := aK0 (-p0)
      let B : ℝ → Set vG :=
        fun s => F '' (univ ×ˢ Ioo s H) ∪ {p0}
      let a := c - h * (3 / 4)
      let b := c - h * (1 / 2)
      let psi := fun z : aZ × ℝ =>
        theta (F (z.1, c + h * z.2))
      bIR psi ∧
      ∃ (S : aY1 psi (1 / 4))
        (J : OpenPartialHomeomorph vG E3),
        S.side = -1 ∧
        (∀ s ∈ Ioo (-H) H, closure (B s) ⊆ theta.source) ∧
        (∀ t ∈ Ico (1 / 4 : ℝ) 1,
          theta '' closure (B (c - h * t)) =
              S.chart '' closedBall 0 (S.radial t) ∧
          theta '' B (c - h * t) = S.chart '' ball 0 (S.radial t)) ∧
        J.source = B a ∧ J.target = ball 0 (S.radial (3 / 4)) ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ J J.source ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ J.symm J.target ∧
        (J.symm : E3 → vG) =
          (fun z => theta.symm (S.chart z)) ∧
        (∀ x ∈ J.source, S.chart (J x) = theta x) ∧
        J.source \ closure (B b) = F '' (univ ×ˢ Ioo a b) ∧
        J '' (F '' (univ ×ˢ Ioo a b)) =
          {z : E3 | S.radial (1 / 2) < ‖z‖ ∧ ‖z‖ < S.radial (3 / 4)} ∧
        J.symm '' {z : E3 |
          S.radial (1 / 2) < ‖z‖ ∧ ‖z‖ < S.radial (3 / 4)} =
          F '' (univ ×ˢ Ioo a b) ∧
        (∀ (q : aZ) (t : ℝ), t ∈ Ico (1 / 4) (3 / 4) →
          F (q, c - h * t) ∈ J.source ∧
          J (F (q, c - h * t)) = S.radial t • (S.amf q).val) ∧
        (∀ (q : aZ) (t : ℝ), t ∈ Icc (1 / 2) (3 / 4) →
          J.symm (S.radial t • (S.amf q).val) = F (q, c - h * t)) := by
  classical
  obtain ⟨p0, F, hp0, hFD, hFc, cDt, awv, bt9, rP⟩ :=
    ade7 C P
  let H := C.epsilon⁻¹
  let Omega : Set e8 := univ ×ˢ Ioo (-H) H
  let theta := aK0 (-p0)
  let B : ℝ → Set vG := fun s => F '' (univ ×ˢ Ioo s H) ∪ {p0}
  let Sigma : ℝ → Set vG := fun s => F '' (univ ×ˢ ({s} : Set ℝ))
  let a := c - h * (3 / 4)
  let b := c - h * (1 / 2)
  let psi := fun z : aZ × ℝ => theta (F (z.1, c + h * z.2))
  have bdt : (Quotient.mk' (-p0) : akp) = C.puncture :=
    (nqa p0).trans hp0
  have nqj : MapsTo F Omega theta.source :=
    (rR4 (-p0) bdt hFD cDt awv).1
  have aad : bIR psi :=
    (adfj (-p0) bdt hFD cDt awv
      c h hh hleft hright).1
  have fW4 {s : ℝ} (hs : s ∈ Icc (c - h) (c + h)) : s ∈ Ioo (-H) H :=
    ⟨lt_of_lt_of_le hleft hs.1, lt_of_le_of_lt hs.2 hright⟩
  have ha : a ∈ Ioo (-H) H := fW4 ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hb : b ∈ Ioo (-H) H := fW4 ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have hpB (s : ℝ) : p0 ∈ B s := Or.inr rfl
  have hsource (s : ℝ) (hs : s ∈ Ioo (-H) H) : closure (B s) ⊆ theta.source := by
    obtain ⟨_, _, _, _, _, _, hdis, _⟩ := rP s hs
    intro x hx
    rw [cUG]
    change x ≠ -p0
    intro heq
    exact (disjoint_left.mp hdis) hx ⟨p0, subset_closure (hpB s), heq.symm⟩
  have hFne {z : e8} (hz : z ∈ Omega) : F z ≠ p0 := by
    intro heq
    have hd := hFD hz
    change (Quotient.mk' (F z) : akp) ≠ C.puncture at hd
    exact hd ((congrArg (fun x : vG => (Quotient.mk' x : akp))
      heq).trans hp0)
  have fnz (s : ℝ) (hs : s ∈ Ioo (-H) H)
      (z : e8) (hz : z ∈ Omega) : F z ∈ B s ↔ s < z.2 := by
    constructor
    · rintro (hx | hx)
      · obtain ⟨w, hw, heq⟩ := hx
        have hwO : w ∈ Omega := ⟨mem_univ _, hs.1.trans hw.2.1, hw.2.2⟩
        have hwz := awv hwO hz heq
        simpa only [hwz] using hw.2.1
      · exact (hFne hz (mem_singleton_iff.mp hx)).elim
    · intro hsz
      exact Or.inl ⟨z, ⟨mem_univ _, hsz, hz.2.2⟩, rfl⟩
  have nqk (s : ℝ) (hs : s ∈ Ioo (-H) H)
      (z : e8) (hz : z ∈ Omega) :
      F z ∈ closure (B s) ↔ s ≤ z.2 := by
    obtain ⟨_, _, _, hcl, _, _, _, _⟩ := rP s hs
    rw [hcl]
    constructor
    · rintro (hx | hx)
      · exact ((fnz s hs z hz).mp hx).le
      · obtain ⟨w, hw, heq⟩ := hx
        have hws : w.2 = s := mem_singleton_iff.mp hw.2
        have hwO : w ∈ Omega := ⟨mem_univ _, hws.symm ▸ hs⟩
        have hwz := awv hwO hz heq
        exact le_of_eq ((congrArg Prod.snd hwz).symm.trans hws).symm
    · intro hsz
      rcases lt_or_eq_of_le hsz with hlt | heq
      · exact Or.inl ((fnz s hs z hz).mpr hlt)
      · exact Or.inr ⟨z, ⟨mem_univ _, mem_singleton_iff.mpr heq.symm⟩, rfl⟩
  have htop (s : ℝ) (hs : s ∈ Ioo (-H) H) :
      interior (theta '' closure (B s)) = theta '' B s ∧
      frontier (theta '' closure (B s)) = theta '' Sigma s := by
    obtain ⟨_, _, _, _, hi, hf, _, _⟩ := rP s hs
    have him : theta.IsImage (closure (B s)) (theta '' closure (B s)) := by
      intro x hx
      constructor
      · rintro ⟨y, hy, heq⟩
        exact theta.injOn (hsource s hs hy) hx heq ▸ hy
      · intro hxQ
        exact mem_image_of_mem theta hxQ
    have f2m : interior (closure (B s)) ⊆ theta.source :=
      interior_subset.trans (hsource s hs)
    have npA : frontier (closure (B s)) ⊆ theta.source := by
      exact (frontier_subset_closure.trans (by rw [closure_closure]; exact hsource s hs))
    have dVK := him.interior.image_eq
    have c9G := him.frontier.image_eq
    rw [inter_eq_right.mpr f2m, c36, univ_inter, hi] at dVK
    rw [inter_eq_right.mpr npA, c36, univ_inter, hf] at c9G
    exact ⟨dVK.symm, c9G.symm⟩
  obtain ⟨S⟩ := hS psi aad (1 / 4) (by norm_num) (by norm_num)
  have ju (t : ℝ) (ht : t ∈ Ico (1 / 4 : ℝ) 1) :
      c + h * (S.side * t) ∈ Ioo (-H) H := by
    apply fW4
    rcases mul_self_eq_one_iff.mp S.dBP with hs | hs
    · rw [hs, one_mul]
      constructor <;> nlinarith [ht.1, ht.2]
    · rw [hs, neg_one_mul]
      constructor <;> nlinarith [ht.1, ht.2]
  have ahJ (t : ℝ) (ht : t ∈ Ico (1 / 4 : ℝ) 1) :
      theta '' closure (B (c + h * (S.side * t))) =
        S.chart '' closedBall 0 (S.radial t) := by
    let s := c + h * (S.side * t)
    have hs := ju t ht
    have hK : IsCompact (theta '' closure (B s)) :=
      (rP s hs).2.2.1.image_of_continuousOn (theta.continuousOn.mono (hsource s hs))
    have hBi : IsPreconnected (interior (S.chart '' closedBall 0 (S.radial t))) := by
      rw [S.i6m ht]
      exact isPreconnected_ball.image S.chart
        (S.a4n.continuousOn.mono (ball_subset_ball (S.cIm t ht).le))
    have hne : (interior (theta '' closure (B s))).Nonempty := by
      rw [(htop s hs).1]
      exact ⟨theta p0, mem_image_of_mem theta (hpB s)⟩
    have hf : frontier (theta '' closure (B s)) =
        frontier (S.chart '' closedBall 0 (S.radial t)) := by
      rw [(htop s hs).2, S.npH ht, S.kw1 ht]
      ext x
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        have hzs : z.2 = s := mem_singleton_iff.mp hz.2
        refine ⟨z.1, mem_univ _, ?_⟩
        change theta (F (z.1, s)) = theta (F z)
        rw [← hzs]
      · rintro ⟨q, _, rfl⟩
        exact ⟨F (q, s), ⟨(q, s), ⟨mem_univ _, mem_singleton s⟩, rfl⟩, rfl⟩
    exact IsCompact.rQ0
      (NormedSpace.unbounded_univ ℝ E3) hK (S.e6u ht) hBi
      (S.npI ht).isPreconnected hne hf
  have htm : (3 / 4 : ℝ) ∈ Ico (1 / 4 : ℝ) 1 := by norm_num
  have htl : (1 / 2 : ℝ) ∈ Ico (1 / 4 : ℝ) 1 := by norm_num
  have kH : S.side = -1 := by
    rcases mul_self_eq_one_iff.mp S.dBP with hs | hs
    · let q := (C.dD C.bYY).1
      have hz : (q, c + h * (1 / 2)) ∈ Omega := by
        refine ⟨mem_univ _, ?_⟩
        simpa only [hs, one_mul] using ju (1 / 2) htl
      have hxB : theta (F (q, c + h * (1 / 2))) ∈
          S.chart '' closedBall 0 (S.radial (3 / 4)) := by
        refine ⟨S.radial (1 / 2) • (S.amf q).val, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            mem_sphere_zero_iff_norm.mp (S.amf q).property,
            mul_one, abs_of_pos (S.bqT _ htl)]
          exact (S.bjd htl htm (by norm_num)).le
        · simpa only [hs, one_mul] using S.cRC q (1 / 2) htl
      have heq := ahJ (3 / 4) htm
      have hh1 := ju (3 / 4) htm
      rw [hs, one_mul] at heq hh1
      obtain ⟨y, hy, hyx⟩ := heq.symm ▸ hxB
      have hyx' := theta.injOn (hsource _ hh1 hy) (nqj hz) hyx
      have hxQ : F (q, c + h * (1 / 2)) ∈ closure (B (c + h * (3 / 4))) := hyx' ▸ hy
      have hle := (nqk _ hh1 _ hz).mp hxQ
      exfalso
      dsimp only at hle
      linarith
    · exact hs
  have aec (t : ℝ) (ht : t ∈ Ico (1 / 4 : ℝ) 1) :
      c - h * t ∈ Ioo (-H) H := by
    simpa only [kH, neg_one_mul, mul_neg, ← sub_eq_add_neg] using ju t ht
  have a6E (t : ℝ) (ht : t ∈ Ico (1 / 4 : ℝ) 1) :
      theta '' closure (B (c - h * t)) = S.chart '' closedBall 0 (S.radial t) ∧
      theta '' B (c - h * t) = S.chart '' ball 0 (S.radial t) := by
    have hclosed := ahJ t ht
    simp only [kH, neg_one_mul, mul_neg, ← sub_eq_add_neg] at hclosed
    refine ⟨hclosed, ?_⟩
    have hi := congrArg interior hclosed
    rw [(htop _ (aec t ht)).1, S.i6m ht] at hi
    exact hi
  let rm := S.radial (3 / 4)
  let rl := S.radial (1 / 2)
  have hrlt : rm < S.radius := S.cIm _ htm
  have nql : rl < rm := S.bjd htl htm (by norm_num)
  obtain ⟨D, hDs, _, hDf, _, hDi⟩ := S.e6s
  let Dm := D.restrOpen (ball 0 rm) isOpen_ball
  have nqm : ball (0 : E3) rm ⊆ D.source := by
    rw [hDs]
    exact ball_subset_ball hrlt.le
  have g1g : Dm.source = ball 0 rm := inter_eq_right.mpr nqm
  have g1h : (Dm : E3 → E3) = S.chart := hDf
  have rSa : Dm.target = S.chart '' ball 0 rm := by
    rw [← Dm.image_source_eq_target, g1g, g1h]
  let J := (Dm.trans theta.symm).symm
  have hJt : J.target = ball 0 rm := by
    change Dm.source ∩ Dm ⁻¹' theta.target = ball 0 rm
    rw [c36, preimage_univ, inter_univ, g1g]
  have hJi : (J.symm : E3 → vG) = fun z => theta.symm (S.chart z) := by
    funext z
    change theta.symm (Dm z) = theta.symm (S.chart z)
    rw [g1h]
  have hJs : J.source = B a := by
    have heq : J.symm '' J.target = B a := by
      rw [hJi, hJt]
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have him : S.chart z ∈ theta '' B a :=
          (a6E (3 / 4) htm).2.symm ▸ mem_image_of_mem S.chart hz
        obtain ⟨y, hy, heq⟩ := him
        have hh := congrArg theta.symm heq
        rw [theta.left_inv (hsource a ha (subset_closure hy))] at hh
        change theta.symm (S.chart z) ∈ B a
        exact hh ▸ hy
      · intro hx
        have him : theta x ∈ S.chart '' ball 0 rm :=
          (a6E (3 / 4) htm).2 ▸ mem_image_of_mem theta hx
        obtain ⟨z, hz, heq⟩ := him
        refine ⟨z, hz, ?_⟩
        change theta.symm (S.chart z) = x
        rw [heq, theta.left_inv (hsource a ha (subset_closure hx))]
    exact J.symm.image_source_eq_target.symm.trans heq
  have hJsub : J.source ⊆ theta.source := by
    rw [hJs]
    exact subset_closure.trans (hsource a ha)
  have hJf (x : vG) (hx : x ∈ J.source) : S.chart (J x) = theta x := by
    have hi := congrArg theta (J.left_inv hx)
    rw [hJi, theta.right_inv (by rw [c36]; trivial)] at hi
    exact hi
  have lX := c37 (-p0)
  have ikE : ContMDiffOn (𝓡 3) (𝓡 3) ∞ J J.source := by
    have nqn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Dm.symm Dm.target :=
      hDi.contMDiffOn.mono (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := Dm.image_source_eq_target.symm ▸ hz
        exact D.map_source hw.1)
    apply nqn.comp ((contMDiffOn_of_mem_maximalAtlas lX).mono hJsub)
    intro x hx
    change theta x ∈ Dm.target
    rw [rSa, ← hJf x hx]
    exact mem_image_of_mem S.chart (hJt ▸ J.map_source hx)
  have nqo : ContMDiffOn (𝓡 3) (𝓡 3) ∞ J.symm J.target := by
    rw [hJi, hJt]
    apply (contMDiffOn_symm_of_mem_maximalAtlas lX).comp
      (S.a4n.mono (ball_subset_ball hrlt.le)).contMDiffOn
    intro z _
    rw [c36]
    exact mem_univ _
  have hdiff : J.source \ closure (B b) = F '' (univ ×ˢ Ioo a b) := by
    rw [hJs]
    ext x
    constructor
    · rintro ⟨hx, hnot⟩
      rcases hx with hx | hx
      · obtain ⟨z, hz, rfl⟩ := hx
        have hzO : z ∈ Omega := ⟨mem_univ _, ha.1.trans hz.2.1, hz.2.2⟩
        exact ⟨z, ⟨mem_univ _, hz.2.1,
          lt_of_not_ge (fun hle => hnot ((nqk b hb z hzO).mpr hle))⟩, rfl⟩
      · exact (hnot ((mem_singleton_iff.mp hx).symm ▸ subset_closure (hpB b))).elim
    · rintro ⟨z, hz, rfl⟩
      have hzO : z ∈ Omega := ⟨mem_univ _, ha.1.trans hz.2.1, hz.2.2.trans hb.2⟩
      exact ⟨(fnz a ha z hzO).mpr hz.2.1,
        fun hq => (not_le_of_gt hz.2.2) ((nqk b hb z hzO).mp hq)⟩
  have hQb (x : vG) (hx : x ∈ J.source) :
      x ∈ closure (B b) ↔ J x ∈ closedBall 0 rl := by
    constructor
    · intro hxb
      have him := (a6E (1 / 2) htl).1 ▸ mem_image_of_mem theta hxb
      obtain ⟨z, hz, heq⟩ := him
      have hzS : z ∈ ball (0 : E3) S.radius :=
        closedBall_subset_ball (nql.trans hrlt) hz
      have hxS : J x ∈ ball (0 : E3) S.radius :=
        ball_subset_ball hrlt.le (hJt ▸ J.map_source hx)
      have he := S.jCj hxS hzS ((hJf x hx).trans heq.symm)
      exact he.symm ▸ hz
    · intro hxr
      have him : theta x ∈ S.chart '' closedBall 0 rl := ⟨J x, hxr, hJf x hx⟩
      obtain ⟨y, hy, heq⟩ := (a6E (1 / 2) htl).1.symm ▸ him
      exact theta.injOn (hsource b hb hy) (hJsub hx) heq ▸ hy
  have aYz : J '' (F '' (univ ×ˢ Ioo a b)) =
      {z : E3 | rl < ‖z‖ ∧ ‖z‖ < rm} := by
    rw [← hdiff]
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩
      refine ⟨?_, mem_ball_zero_iff.mp (hJt ▸ J.map_source hx)⟩
      exact lt_of_not_ge (fun hle => hnot ((hQb x hx).mpr (mem_closedBall_zero_iff.mpr hle)))
    · intro hz
      have hzJ : z ∈ J.target := hJt.symm ▸ mem_ball_zero_iff.mpr hz.2
      have hxJ := J.map_target hzJ
      refine ⟨J.symm z, ⟨hxJ, ?_⟩, J.right_inv hzJ⟩
      intro hxQ
      have hnorm := (hQb (J.symm z) hxJ).mp hxQ
      rw [J.right_inv hzJ] at hnorm
      exact (not_le_of_gt hz.1) (mem_closedBall_zero_iff.mp hnorm)
  have adfy : J.symm '' {z : E3 | rl < ‖z‖ ∧ ‖z‖ < rm} =
      F '' (univ ×ˢ Ioo a b) := by
    rw [← aYz]
    ext x
    constructor
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      rw [J.left_inv ((hdiff.symm ▸ hy).1)]
      exact hy
    · intro hx
      exact ⟨J x, mem_image_of_mem J hx, J.left_inv ((hdiff.symm ▸ hx).1)⟩
  refine ⟨p0, F, hp0, hFD, hFc, cDt, awv, bt9, rP, aad,
    S, J, kH, hsource, a6E, hJs, hJt, ikE, nqo,
    hJi, hJf, hdiff, aYz, adfy, ?_, ?_⟩
  · intro q t ht
    have ht1 : t ∈ Ico (1 / 4 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    have hr : S.radial t • (S.amf q).val ∈ J.target := by
      rw [hJt, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
        mem_sphere_zero_iff_norm.mp (S.amf q).property,
        mul_one, abs_of_pos (S.bqT t ht1)]
      exact S.bjd ht1 htm ht.2
    have hi : J.symm (S.radial t • (S.amf q).val) = F (q, c - h * t) := by
      rw [hJi]
      dsimp only
      rw [S.cRC q t ht1]
      change theta.symm (theta (F (q, c + h * (S.side * t)))) = _
      rw [theta.left_inv (nqj ⟨mem_univ _, ju t ht1⟩)]
      simp only [kH, neg_one_mul, mul_neg, ← sub_eq_add_neg]
    refine ⟨hi ▸ J.map_target hr, ?_⟩
    rw [← hi, J.right_inv hr]
  · intro q t ht
    have ht1 : t ∈ Ico (1 / 4 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hJi]
    dsimp only
    rw [S.cRC q t ht1]
    change theta.symm (theta (F (q, c + h * (S.side * t)))) = _
    rw [theta.left_inv (nqj ⟨mem_univ _, ju t ht1⟩)]
    simp only [kH, neg_one_mul, mul_neg, ← sub_eq_add_neg]
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem ac6T :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qg M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ},
        0 < ε → ε ≤ ε₀ → ∀ (N N' : d9 g),
        N.epsilon = ε → N'.epsilon = ε →
        N'.lK ⊆ N.carrier →
        ∃ h : aZ → ℝ, Qq h ∧
          (∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∧
          N'.lK = range (fun q => N.cO (q, h q)) := by
  obtain ⟨ε₁, hε₁, ac6U, kq⟩ :=
    eac.{u} (α := 1 / 2) (by norm_num)
  obtain ⟨ε₂, hε₂, _, asQ⟩ := eQi.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans ac6U, ?_⟩
  intro M _ _ _ _ _ _ _ g ε _ hε N N' hN hN' hsubset
  have hcenter : N'.center ∈ N.carrier := hsubset N'.aay
  have hs := (N.aa3 N'.center hcenter).2
  have hscalar : |N.scale ^ 2 * N.connection.aF N'.center - 1| < 1 / 2 := by
    simpa only [Prod.eta, N.aif hcenter] using
      (kq N N.connection (hN ▸ hε.trans (min_le_left _ _))
        (N.dD N'.center).1 hs).1
  have jg := N.whh N' hscalar
  apply N.pRu N' hsubset
  apply N.pRv N' hsubset
  intro q
  exact N.pfA N.connection N' q
    (hsubset (N'.bkT ▸ mem_range_self q)) jg
    (asQ N N.connection (hN ▸ hε.trans (min_le_right _ _)))
    (asQ N' N.connection (hN' ▸ hε.trans (min_le_right _ _)))
theorem peh :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qg M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ},
        0 < ε → ε ≤ ε₀ → ∀ (N N' : d9 g),
        N.epsilon = ε → N'.epsilon = ε →
        N'.lK ⊆ N.carrier →
        ∃ (e : M ≃ₜ M) (K : Set M), Qi K ∧ K ⊆ N.carrier ∧
          (∀ x, x ∉ K → e x = x) ∧
          e '' connectedComponent N.center = connectedComponent N'.center ∧
          e '' N.lK = N'.lK := by
  obtain ⟨ε₀, hε₀, bvP, r7⟩ := ac6T.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g ε hεpos hε N N' hN hN' hsubset
  obtain ⟨h, hh, hdom, aaW⟩ := r7 hεpos hε N N' hN hN' hsubset
  obtain ⟨r, hr, hrN, hbound⟩ := N.bPw h hh hdom
  refine ⟨N.bv1 hr hrN h hh hbound, N.bTF r,
    N.dDv hrN, N.bAR hrN,
    fun x hx => N.bXx hr hrN h hh hbound hx, ?_, ?_⟩
  · rw [N.jWf]
    exact connectedComponent_eq
      (N.bhJ (hsubset N'.aay))
  · exact (N.b1S hr hrN h hh hbound).trans aaW.symm
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem rWU :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qg M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (N N' : d9 g),
        N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        ∀ {a : ℝ}, a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ →
        (∀ q : aZ, N'.cO (q, a) ∈ N.carrier) →
        ∃ e : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞,
          ∀ q : aZ,
            e q = (N.dD (N'.cO (q, a))).1 := by
  obtain ⟨ε₁, hε₁, cQ, hscalar⟩ :=
    jLo.{u} (α := 1 / 2) (by norm_num)
  obtain ⟨ε₂, hε₂, _, asQ⟩ := eQi.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hε hε' a ha hmem
  let f : aZ → aZ :=
    fun q => (N.dD (N'.cO (q, a))).1
  have jg : N'.scale ≤ 2 * N.scale := by
    let q : aZ := Classical.choice inferInstance
    let x := N'.cO (q, a)
    have hx : x ∈ N.carrier := hmem q
    have hx' : x ∈ N'.carrier := N'.acj ⟨mem_univ _, ha⟩
    have hl := (abs_le.mp (hscalar N N.connection
      (hε.trans (min_le_left _ _)) x (subset_closure hx))).1
    have hu := (abs_le.mp (hscalar N' N.connection
      (hε'.trans (min_le_left _ _)) x (subset_closure hx'))).2
    have hl' : (1 / 2 : ℝ) ≤ N.scale ^ 2 * N.connection.aF x := by
      linarith
    have hu' : N'.scale ^ 2 * N.connection.aF x ≤ (3 / 2 : ℝ) := by
      linarith
    have hcomp : N'.scale ^ 2 ≤ 3 * N.scale ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_left hl' (sq_nonneg N'.scale)
      have h₂ := mul_le_mul_of_nonneg_left hu' (sq_nonneg N.scale)
      nlinarith
    apply (sq_le_sq₀ N'.iO.le (mul_nonneg zero_le_two N.iO.le)).mp
    nlinarith [sq_nonneg N.scale]
  have hf : Qr (𝓡 2) (𝓡 2) ∞ f := by
    have hc : Qr (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : aZ => N.dD (N'.cO (q, a))) := by
      intro q
      exact (N.afX.contMDiffAt
        (N.rO.mem_nhds (hmem q))).comp q (N'.dRR ha q)
    exact contMDiff_fst.comp hc
  have hlocal : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f := by
    apply Poincare.cd8 hf
    intro q
    exact N.igP N.connection N' ha q
      (hmem q) jg
      (asQ N N.connection (hε.trans (min_le_right _ _)))
      (asQ N' N.connection (hε'.trans (min_le_right _ _)))
  let : SimplyConnectedSpace aZ := Poincare.Topology.dbA 0
  let : LocallyPathConnectedSpace aZ :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 2)) aZ
  have hcover := isLocalHomeomorph_iff_isCoveringMap.mp hlocal.isLocalHomeomorph
  have hbij := Poincare.Topology.d2q hcover
  exact ⟨hlocal.diffeomorphOfBijective hbij, fun _ => rfl⟩
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace Poincare.Manifold.auB
theorem jKr
    {Omega : Set (Qa Real (Fin 3))}
    (D : Poincare.Manifold.auB 3 Omega)
    (f : Metric.sphere (0 : Qa Real (Fin 3)) 1 ->
      Qa Real (Fin 3))
    (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (cW : Set.range f = frontier Omega) :
    ∃ e : Qn (Qa Real (Fin 3))
        (Qa Real (Fin 3)),
      Metric.closedBall 0 1 ⊆ e.source ∧
      closure Omega ⊆ e.target ∧
      Qk (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qk (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      e '' Metric.closedBall 0 1 = closure Omega := by
  exact kG.ahp.a8d.jKr D f hf cW
end Poincare.Manifold.auB
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY
theorem keZ
    {E F X : Type*} [Qb E] [Qb F]
    (a : E ≃ₜ F) (A : Set E) (f : E → X) (S : Set X) :
    Nat.card (ConnectedComponents ((a '' A) ∩ (f ∘ a.symm) ⁻¹' S : Set F)) =
      Nat.card (ConnectedComponents (A ∩ f ⁻¹' S : Set E)) := by
  have hset : a '' (A ∩ f ⁻¹' S) = (a '' A) ∩ (f ∘ a.symm) ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mem_image_of_mem a hx.1,by simpa using hx.2⟩
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,⟨hx,by simpa using hy⟩,rfl⟩
  let H := (a.image (A ∩ f ⁻¹' S)).trans (Homeomorph.setCongr hset)
  let C := H.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => by
    have aiS : H ⁻¹' {y} = {H.symm y} := by
      ext x
      exact H.toEquiv.eq_symm_apply.symm
    rw [aiS]
    exact isConnected_singleton
  exact (Nat.card_congr C.toEquiv).symm
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "V3" => (Fin 3 → ℝ)
theorem aaUt
    {E : Type*} [Qh E] [Ql ℝ E] [FiniteDimensional ℝ E]
    {B R : Set E} (hB : c8 V3 B R) :
    c8 ((ℝ × ℝ) × ℝ) B R := by
  have hi := aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  have hs := (hi.prod hi).prod hi
  have hs3 : c8 V3 ((I ×ˢ I) ×ˢ I)
      ((({0,1} ×ˢ I) ∪ (I ×ˢ {0,1})) ×ˢ I ∪ (I ×ˢ I) ×ˢ {0,1}) := by
    let c : ((ℝ × ℝ) × ℝ) ≃L[ℝ] V3 :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
    obtain ⟨e,he,heb⟩ := hs.aXz c
    exact ⟨hs.1,closedBall (0 : V3) 1,isCompact_closedBall _ _,convex_closedBall _ _,
      ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩,e,he,heb⟩
  obtain ⟨H,hH,hHr⟩ := hB.buh hs3
  exact hs.bnm hB.1 H hH hHr
end PoincareMT.aY.aeQ
end
