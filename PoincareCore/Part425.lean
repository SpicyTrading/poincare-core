/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Connected.Clopen
import PoincareCore.Part423
import PoincareCore.Part424
import PoincareCore.Part422
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => MeasurableSpace
local notation:max "Qf" => BorelSpace
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => TangentSpace
local notation:max "Qi" => IsCompact
local notation:max "Qj" => Continuous
local notation:max "Qk" => ContMDiffOn
local notation:max "Ql" => ContMDiff
local notation:max "Qm" => ConnectedSpace
local notation:max "Qn" => ContMDiffAt
local notation:max "Qo" => HasCompactSupport
local notation:max "Qp" => ContDiff
local notation:max "Qq" => ContDiffOn
local notation:max "Qr" => MeasurableSet
local notation:max "Qs" => PartialDiffeomorph
local notation:max "Qt" => ContinuousOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric Complex MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
open amO atB ak2
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
set_option maxHeartbeats 1400000 in
theorem uwL (D : aO g) (A : agw g c0 c1)
    {r : ℝ} (hr : 0 < r) (x : ℝ) (upper : Bool)
    (ai4 : A.area = aMt g c0 c1)
    (hAc : ContMDiffOn (𝓡 2) (𝓡 n) 1 A.map S)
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
    let kappa := fun s => (g.cV (c s) (jV (n := n) c s))⁻¹ •
      adf D c
        (fun y => (g.cV (c y) (jV (n := n) c y))⁻¹ •
          jV (n := n) c y) s
    let B := fun theta =>
      let p := g8 theta (if upper then 1 else 0)
      g.inner (A.map p) (kappa (sigma theta))
        (mfderivWithin (𝓡 2) (𝓡 n) A.map S p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    ∃ (gE : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (DE : aO gE)
      (d e C : ℝ) (V : ℂ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      0 < d ∧ d < 1 ∧ 0 < e ∧ 2 * e < d ∧ 0 ≤ C ∧
      let K := closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}
      let W := ball (0 : ℂ) d ∩ {z | 0 < z.im}
      ContDiffOn ℝ 1 H K ∧ ContinuousOn V K ∧ ContDiffOn ℝ 1 V W ∧
      MemLp (fun z => fderiv ℝ V z 1) 2 (volume.restrict W) ∧
      (∀ z ∈ K, ∀ w ∈ K, ‖V z - V w‖ ≤ C * Real.sqrt ‖z - w‖) ∧
      (∀ z ∈ W,
        gE.inner (H z) (awK DE H (fun w => (V w).1) z 1) (V z).2 =
          (if upper then 1 else -1) *
            fderiv ℝ (fun p => Real.log (xZ g A.map p 0 0)) (P z)
              (EuclideanSpace.basisFun (Fin 2) ℝ 1) / 2) ∧
      ∀ t ∈ Icc (-e) e, ContDiffAt ℝ 1 (fun s : ℝ => (V (s : ℂ)).1) t ∧
        gE.inner (H (t : ℂ))
          (deriv (fun s : ℝ => (V (s : ℂ)).1) t +
            ajw DE (H (t : ℂ))
              (fderivWithin ℝ H K (t : ℂ) 1) (V (t : ℂ)).1) (V (t : ℂ)).2 =
          (if upper then -1 else 1) * B (x + r * t) := by
  let a := g8 x (if upper then 1 else 0)
  let q := chartAt (EuclideanSpace ℝ (Fin n)) (A.map a)
  let P := bSH r hr.ne' upper x
  let H := q ∘ A.map ∘ P
  let kappa := fun s => (g.cV (c s) (jV (n := n) c s))⁻¹ •
    adf D c
      (fun y => (g.cV (c y) (jV (n := n) c y))⁻¹ •
        jV (n := n) c y) s
  let B := fun theta =>
    let p := g8 theta (if upper then 1 else 0)
    g.inner (A.map p) (kappa (sigma theta))
      (mfderivWithin (𝓡 2) (𝓡 n) A.map S p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  obtain ⟨gE, DE, R, d, hR, hR1, hd, hdR, hsrc, hH, hHi, d7, abP, _heq,
      hV, hVi, hunit, hDF, _hDFI, ⟨C, hC, aru⟩, _hT⟩ :=
    uwy A hr x upper ai4 hAc hAi aD2 hinj
      hc hcv oO hmono htrace
  let Q := aEQ H R
  let V := fun z => bdK (gE.jd (H z)) (Q z)
  let K := closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}
  let W := ball (0 : ℂ) d ∩ {z | 0 < z.im}
  have hsub : K ⊆ closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im} :=
    inter_subset_inter (closedBall_subset_closedBall hdR.le) Subset.rfl
  let label := fun t : ℝ => sigma (x + r * t)
  have agN : ContDiff ℝ 1 label :=
    oO.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have laK : Monotone label := fun s t hst =>
    hmono (add_le_add le_rfl (mul_le_mul_of_nonneg_left hst hr.le))
  have htr (t : ℝ) : A.map (P (t : ℂ)) = c (label t) := by
    dsimp only [P]
    rw [jv8]
    exact htrace (x + r * t)
  have fq := uv5 D hAc (A.map a)
    (dP8 r hr.ne' upper) a gE DE hd Q hc hcv agN (Or.inl laK) htr
    (oBv r x hr.ne' (hdR.trans hR1) upper)
    (fun _ hz => hsrc (hsub hz)) (hH.mono hsub) (fun z hz => d7 z (hsub hz))
    (fun _ hz => laF hd hdR.le hH hz) hV (fun z hz => (hunit z hz).1)
  have bFu : ∀ᶠ t : ℝ in 𝓝 0,
      ContDiffAt ℝ 1 (fun s : ℝ => (V (s : ℂ)).1) t ∧
      gE.inner (H (t : ℂ))
        (deriv (fun s : ℝ => (V (s : ℂ)).1) t +
          ajw DE (H (t : ℂ))
            (fderivWithin ℝ H K (t : ℂ) 1) (V (t : ℂ)).1) (V (t : ℂ)).2 =
        (if upper then -1 else 1) * B (x + r * t) := by
    filter_upwards [fq] with t ht
    refine ⟨ht.1, ht.2.trans ?_⟩
    change g.inner (A.map (P (t : ℂ))) (kappa (label t))
      (mfderivWithin (𝓡 2) (𝓡 n) A.map S (P (t : ℂ))
        (dP8 r hr.ne' upper I)) = _
    rw [h8s]
    have hPt := jv8 r hr.ne' upper x t
    change P (t : ℂ) = _ at hPt
    rw [hPt]
    cases upper <;> simp only [B, label,
      Bool.false_eq_true, if_false, if_true, map_neg, one_mul, neg_one_mul]
  obtain ⟨eta, jh, fI1⟩ := nhds_basis_closedBall.mem_iff.mp bFu
  let e := min (d / 4) (eta / 2)
  have he : 0 < e := lt_min (by positivity) (half_pos jh)
  have heD : 2 * e < d := by
    have hh := min_le_left (d / 4) (eta / 2)
    dsimp only [e]
    linarith
  refine ⟨gE, DE, d, e, C, V, hd, hdR.trans hR1, he, heD, hC,
    hH.mono hsub, hV, hVi, hDF, aru, ?_, ?_⟩
  · intro z hz
    exact (uwM A hr x upper hAi gE DE hR1 hsrc hHi d7 abP z
      ⟨ball_subset_ball hdR.le hz.1, hz.2⟩ (hunit z
        ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩).1).2
  · intro t ht
    apply fI1
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans ((min_le_right _ _).trans (by linarith))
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
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
theorem uwz
    (D : aO g) (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt g c0 c1)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hAc : Qk (𝓡 2) (𝓡 n) 1 A.map S)
    (hAi : Qk (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    {lo hi K : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi < 1) (hK : 0 ≤ K)
    (hsec : ∀ p ∈ ay3, D.oH (A.map p)
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (0 : Fin 2) 1))
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (1 : Fin 2) 1)) ≤ K) :
    -(1 / 2 : ℝ) * r⁻¹ *
      ((∫ x in (0 : ℝ)..c9,
        fderiv ℝ (fun q => Real.log (xZ g A.map q 0 0))
          (g8 x hi) (EuclideanSpace.single (1 : Fin 2) 1)) -
        ∫ x in (0 : ℝ)..c9,
          fderiv ℝ (fun q => Real.log (xZ g A.map q 0 0))
            (g8 x lo) (EuclideanSpace.single (1 : Fin 2) 1)) ≤ K * A.area := by
  have hpos (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
      0 < aE9 g r A.map (g8 x s) := by
    rw [oBr A r hAc hAi aD2 hs]
    exact mul_pos hr (laL A hAc hinj hs)
  have hbound := uwA D A hr ai4 aD2 hAi
    hlo hlh hhi hK hsec (fun x _ => hpos lo ⟨hlo, hlh.trans_lt hhi⟩ x)
      (fun x _ => hpos hi ⟨hlo.trans_le hlh, hhi⟩ x)
  have heq (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      (∫ x in (0 : ℝ)..c9,
        fderiv ℝ (fun q => Real.log (aE9 g r A.map q))
          (g8 x s) (EuclideanSpace.single (1 : Fin 2) 1)) =
      ∫ x in (0 : ℝ)..c9,
        fderiv ℝ (fun q => Real.log (xZ g A.map q 0 0))
          (g8 x s) (EuclideanSpace.single (1 : Fin 2) 1) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact uwB A hr hAc hAi aD2 hinj hs _
  rwa [heq hi ⟨hlo.trans_le hlh, hhi⟩, heq lo ⟨hlo, hlh.trans_lt hhi⟩] at hbound
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
theorem uu0
    (F : bY n M (Icc a b)) {c0 c1 : ℝ → ℝ → M}
    (hc0 : akG F c0 (Icc a b))
    (hc1 : akG F c1 (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b)
    (aie ajd : aZI)
    (bb1 : ContDiff ℝ 1 aie.map) (bCk : ContDiff ℝ 1 ajd.map)
    (A : agw (F.metric t)
      ((fun x => c0 x t) ∘ aie.map) ((fun x => c1 x t) ∘ ajd.map))
    (hA : ContMDiffOn (𝓡 2) (𝓡 n) 1 A.map pJ)
    (aa9 : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map
      {p : aW | p 1 ∈ Ioo (0 : ℝ) 1})
    {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt (F.metric t) (fun x => c0 x t) (fun x => c1 x t))
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ (F.metric t) A.map p 0 0 =
        r⁻¹ * xZ (F.metric t) A.map p 1 1 ∧
      xZ (F.metric t) A.map p 0 1 = 0) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      (∀ s ∈ Ioo (-epsilon) epsilon, t + s ∈ Ioo a b) ∧
      ∃ v : ℝ → aW → M,
        (∀ p, v 0 p = A.map p) ∧
        (∀ s x y, v s (g8 (x + c9) y) = v s (g8 x y)) ∧
        (∀ s ∈ Ioo (-epsilon) epsilon, ∀ x,
          v s (g8 x 0) = c0 (aie.map x) (t + s)) ∧
        (∀ s ∈ Ioo (-epsilon) epsilon, ∀ x,
          v s (g8 x 1) = c1 (ajd.map x) (t + s)) ∧
        (∀ x, jV (n := n) (fun s => v s (g8 x 0)) 0 =
          adK F c0 t (aie.map x)) ∧
        (∀ x, jV (n := n) (fun s => v s (g8 x 1)) 0 =
          adK F c1 t (ajd.map x)) ∧
        (∀ s ∈ Ioo (-epsilon) epsilon, ∀ g' : RiemannianMetric n M,
          ∃ B : agw g' ((fun x => c0 x (t + s)) ∘ aie.map)
              ((fun x => c1 x (t + s)) ∘ ajd.map),
            EqOn B.map (v s) pJ ∧ B.area = cfH g' (v s)) ∧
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
  obtain ⟨epsilon, hepsilon, htime, v, hbase, p8, jG, j4,
      lay, laz, acg, -, d, h, hh, O, hO, hmap, dQ, aaV, hv⟩ :=
    uu2 F hc0 hc1 ht aie ajd bb1 bCk A hA
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hmin : A.area = aMt (F.metric t)
      ((fun x => c0 x t) ∘ aie.map) ((fun x => c1 x t) ∘ ajd.map) := by
    rw [M64.juN
      ((hc0.wA_regular t ht').of_le (by norm_num)) (hc0.periodic t ht')
      ((hc1.wA_regular t ht').of_le (by norm_num)) (hc1.periodic t ht') aie ajd]
    exact ai4
  refine ⟨epsilon, hepsilon, htime, v, hbase, p8, jG, j4,
    lay, laz, acg, ?_⟩
  rw [hv] at hbase p8 ⊢
  exact uve F ht A hr hmin aD2 aa9
    hepsilon htime hO aaV hh hmap hbase p8
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT.bs8
open Proofs.lT
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
theorem uud {n m N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (e : M → EuclideanSpace ℝ (Fin m)) (he : ContMDiff (𝓡 n) (𝓡 m) 1 e)
    (R : EuclideanSpace ℝ (Fin m) →L[ℝ] aW)
    {P : EuclideanSpace ℝ (Fin N) → M} {beta : EuclideanSpace ℝ (Fin N) → ℝ}
    {v d : ℝ → EuclideanSpace ℝ (Fin N)} {gamma trace : ℝ → M}
    {L c97 : ℝ → ℝ} {r rho k K : ℝ}
    (hr : 0 < r) (jD : 0 < rho) (hk : k ≠ 0) (hK : 0 ≤ K)
    (hP : ContMDiffOn (𝓡 N) (𝓡 n) 1 P (ball 0 (2 * rho)))
    (aam : ContDiffOn ℝ 1 beta (ball 0 (2 * rho)))
    (d6r : ∀ y ∈ closedBall 0 rho, R (e (P y)) = lO (k * beta y))
    (hD : ∀ y ∈ closedBall 0 rho, ‖fderiv ℝ (e ∘ P) y‖ ≤ K)
    (hv : AbsolutelyContinuousOnInterval v 0 Real.pi)
    (hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 rho))
    (hd : MemLp d 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      v t - v s = ∫ theta in s..t, d theta)
    (kN : ∀ theta ∈ Icc (0 : ℝ) Real.pi, P (v theta) = gamma theta)
    (hL : ContinuousOn L (Icc (0 : ℝ) Real.pi))
    (auN : ∀ theta ∈ Icc (0 : ℝ) Real.pi,
      R (e (gamma theta)) = lO (k * L theta))
    (hdiam : ∀ s ∈ Icc (-r) r,
      P (bmy r (v 0) (v Real.pi) s) = trace s)
    (hb : ContinuousOn c97 (Icc (-r) r)) (hbr : c97 r = L 0)
    (uuo : ∀ s ∈ Icc (-r) r, R (e (trace s)) = lO (k * c97 s)) :
    let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
    ∃ (f : aW → M) (V : Fin 2 → aW → EuclideanSpace ℝ (Fin m))
      (u : aW → ℝ) (W : Fin 2 → aW → ℝ),
      MemLp (e ∘ f) 2 (volume.restrict S) ∧
      (∀ i, MemLp (V i) 2 (volume.restrict S)) ∧
      MemLp u 2 (volume.restrict S) ∧ (∀ i, MemLp (W i) 2 (volume.restrict S)) ∧
      (∀ i, ∀ z ∈ S, V i z ∈ range (mfderiv (𝓡 n) (𝓡 m) e (f z))) ∧
      (∀ z ∈ S, R (e (f z)) = lO (k * u z)) ∧
      (∀ (test : aW → ℝ), ContDiff ℝ 1 test → ∀ (i : Fin 2) (j : Fin m),
        (∫ z in S, V i z j * test z + e (f z) j * fderiv ℝ test z (basis i)) =
          r * (∫ theta in (0 : ℝ)..Real.pi,
            e (gamma theta) j * test (r • lO theta) * lO theta i) -
          (basis 1) i * ∫ s in (-r)..r, e (trace s) j * test (s • basis 0)) ∧
      (∀ (test : aW → ℝ), ContDiff ℝ 1 test → ∀ i : Fin 2,
        (∫ z in S, W i z * test z + u z * fderiv ℝ test z (basis i)) =
          r * (∫ theta in (0 : ℝ)..Real.pi,
            L theta * test (r • lO theta) * lO theta i) -
          (basis 1) i * ∫ s in (-r)..r, c97 s * test (s • basis 0)) ∧
      (∫ z in S, ∑ i : Fin 2, ‖V i z‖ ^ 2) ≤
        (K ^ 2 / 2) * (1 + 4 * Real.pi ^ 2) *
          ∫ theta in Icc (0 : ℝ) Real.pi, ‖d theta‖ ^ 2 := by
  let center := (1 / 2 : ℝ) • (v 0 + v Real.pi)
  let f := aYN P r center v 0
  let V := aTu (e ∘ P) r center v d 0
  let B := guR beta v L
  let u := aYN B r center v 0
  let W := aTu B r center v d 0
  have hvc : ContinuousOn v (Icc (0 : ℝ) Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using hv.continuousOn
  have h0 : center ∈ closedBall 0 rho := fJB
    (hvb ⟨le_rfl, Real.pi_pos.le⟩) (hvb ⟨Real.pi_pos.le, le_rfl⟩)
  have hg : ContDiffOn ℝ 1 (e ∘ P) (ball 0 (2 * rho)) :=
    contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn hP)
  obtain ⟨hf, hV⟩ := eMj hr jD hK hvc hg h0 hvb hd hD (0 : aW)
  have afn (theta : ℝ) (lX : theta ∈ Icc (0 : ℝ) Real.pi) :
      lO (k * L theta) = lO (k * beta (v theta)) := by
    rw [← d6r _ (hvb lX), kN theta lX]
    exact (auN theta lX).symm
  have uup (s : ℝ) (hs : s ∈ Icc (-r) r) :
      lO (k * beta (bmy r (v 0) (v Real.pi) s)) =
        lO (k * c97 s) := by
    have hm : bmy r (v 0) (v Real.pi) s ∈ closedBall 0 rho := by
      apply (convex_closedBall (0 : EuclideanSpace ℝ (Fin N)) rho).mapsTo_lineMap
        (hvb ⟨Real.pi_pos.le, le_rfl⟩) (hvb ⟨le_rfl, Real.pi_pos.le⟩)
      exact ⟨div_nonneg (by linarith [hs.1]) (by positivity),
        (div_le_one (by positivity : 0 < 2 * r)).mpr (by linarith [hs.2])⟩
    rw [← d6r _ hm, hdiam s hs]
    exact uuo s hs
  obtain ⟨hu, hW, uuq, uur⟩ := utW
    hr jD hk aam hv hvb hd hinc hL afn c97 hb hbr uup
  refine ⟨f, V, u, W, hf, hV, hu, hW, ?_, ?_, ?_, uur, ?_⟩
  · intro i z hz
    exact utj hr jD he hP h0 hvb hz i
  · intro z hz
    exact (uti hr h0 hvb d6r hz).trans (uuq z).symm
  · intro test af3 i j
    calc
      _ = r * (∫ theta in (0 : ℝ)..Real.pi,
          e (P (v theta)) j * test (r • lO theta) * lO theta i) -
          (basis 1) i * ∫ s in (-r)..r,
            e (P (bmy r (v 0) (v Real.pi) s)) j * test (s • basis 0) :=
        k4V hr jD hK hv hg hvb hd hinc hD test af3 i j
      _ = _ := by
        congr 1
        · congr 1
          apply intervalIntegral.integral_congr
          intro theta lX
          dsimp only
          rw [kN theta (by simpa only [uIcc_of_le Real.pi_pos.le] using lX)]
        · congr 1
          apply intervalIntegral.integral_congr
          intro s hs
          dsimp only
          rw [hdiam s (by simpa only [uIcc_of_le (by linarith : -r ≤ r)] using hs)]
  · exact (utP hr jD hK hvc hg hvb hd hinc hD).2
end PoincareMT.bs8
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Metric
open scoped Topology
namespace PoincareMT.bs8
theorem utQ {N : ℕ} (r a b p s : ℝ) :
    bmy r (EuclideanSpace.single (0 : Fin (N + 1)) (a - p))
      (EuclideanSpace.single 0 (b - p)) s =
      EuclideanSpace.single 0 (AffineMap.lineMap b a ((s + r) / (2 * r)) - p) := by
  simp only [bmy, AffineMap.lineMap_apply_module]
  ext j
  by_cases hj : j = 0
  · subst j
    simp
    ring
  · simp [hj]
theorem utR {N : ℕ} {M : Type*}
    {P : Qa ℝ (Fin (N + 1)) → M} {c : ℝ → M}
    {r eta p a b : ℝ} (hr : 0 < r)
    (mJ : ∀ t ∈ Ioo (-eta) eta, P (EuclideanSpace.single 0 t) = c (t + p))
    (ha : a - p ∈ Ioo (-eta) eta) (hb : b - p ∈ Ioo (-eta) eta)
    {v : ℝ → Qa ℝ (Fin (N + 1))}
    (h0 : v 0 = EuclideanSpace.single 0 (a - p))
    (hpi : v Real.pi = EuclideanSpace.single 0 (b - p))
    {s : ℝ} (hs : s ∈ Icc (-r) r) :
    P (bmy r (v 0) (v Real.pi) s) =
      c (AffineMap.lineMap b a ((s + r) / (2 * r))) := by
  let t := (s + r) / (2 * r)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hs.1]) (by positivity),
      (div_le_one (by positivity : 0 < 2 * r)).mpr (by linarith [hs.2])⟩
  have heq : AffineMap.lineMap b a t - p =
      AffineMap.lineMap (b - p) (a - p) t := by
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
    ring
  have hmem : AffineMap.lineMap b a t - p ∈ Ioo (-eta) eta := by
    rw [heq]
    exact (convex_Ioo (-eta) eta).mapsTo_lineMap hb ha ht
  rw [h0, hpi, utQ]
  simpa only [sub_add_cancel] using mJ (AffineMap.lineMap b a t - p) hmem
end PoincareMT.bs8
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "I" => Icc (0 : ℝ) c9
local notation "a" => c9 / 2
local notation "v" => g8 (c9 / 2) 0
local notation "ei" i => EuclideanSpace.single (i : Fin 2) (1 : ℝ)
theorem ozW {phi : aW → ℝ} (hp : Qp ℝ 1 phi)
    (p : aW) (i : Fin 2) (w : aW) :
    fderiv ℝ (fun q => phi (q + w)) p (ei i) = fderiv ℝ phi (p + w) (ei i) := by
  have h := (hp.differentiable (by simp) _).hasFDerivAt.comp p
    ((hasFDerivAt_id p).add_const w)
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
    congrArg (fun L : aW →L[ℝ] ℝ => L (ei i)) h.fderiv
theorem jvM (phi : aW → ℝ) (p : aW) :
    cQD (fun q => phi (q + v)) (fun q => phi (q + -v)) p =
      phi (a6B p) := by
  simp only [cQD, a6B, sub_eq_add_neg]
  split_ifs <;> rfl
theorem oyz
    {u V : aW → E} (hu : Integrable u mu) (hV : Integrable V mu)
    {c0 c1 : ℝ → E} (hc0 : Qj c0) (hc1 : Qj c1)
    (alh : ∀ phi : aW → ℝ, Qp ℝ 1 phi →
      (∫ p in S, phi p • V p) + (∫ p in S, fderiv ℝ phi p (ei 1) • u p) =
        ∫ x in I, phi (g8 x 1) • c1 x - phi (g8 x 0) • c0 x)
    {phi : aW → ℝ} (hp : Qp ℝ 1 phi) :
    (∫ p in S, phi p • V (a6B p)) +
      (∫ p in S, fderiv ℝ phi p (ei 1) • u (a6B p)) =
      ∫ x in I, phi (g8 x 1) • c1 (bfA x) -
        phi (g8 x 0) • c0 (bfA x) := by
  let f := fun p : aW => phi (p + v)
  let g := fun p : aW => phi (p + -v)
  have hf : Qp ℝ 1 f := hp.comp (contDiff_id.add contDiff_const)
  have hg : Qp ℝ 1 g := hp.comp (contDiff_id.add contDiff_const)
  have h := usy hu hV
    (hc0.integrableOn_Icc) (hc1.integrableOn_Icc) alh hf hg
  have hder (p : aW) : cQD
      (fun q => fderiv ℝ f q (ei 1)) (fun q => fderiv ℝ g q (ei 1)) p =
        fderiv ℝ phi (a6B p) (ei 1) := by
    simp_rw [f, g, ozW hp]
    exact jvM (fun q => fderiv ℝ phi q (ei 1)) p
  simp_rw [hder, show ∀ p, cQD f g p = phi (a6B p)
    from jvM phi] at h
  rw [jvL hp.continuous.aestronglyMeasurable
    hV.aestronglyMeasurable,
    jvL
      ((hp.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
      hu.aestronglyMeasurable, h]
  have hint (c : ℝ → E) (hc : Qj c) (s : ℝ) :
      IntegrableOn (fun x => phi (g8 x s) • c (bfA x)) I volume := by
    have hci : Integrable c (volume.restrict I) := hc.integrableOn_Icc
    have hcm := fKs.integrable_comp_of_integrable hci
    have hpC := hp.continuous.comp (dP1 s).continuous
    obtain ⟨C, hC⟩ := (isCompact_Icc : Qi I).exists_bound_of_continuousOn hpC.continuousOn
    exact hcm.bdd_smul C hpC.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hC x hx)
  have hint' (c : ℝ → E) (hc : Qj c) (s : ℝ) :
      IntegrableOn (fun x => phi (g8 (bfA x) s) • c x) I volume := by
    have hpC := hp.continuous.comp (dP1 s).continuous
    obtain ⟨C, hC⟩ := (isCompact_Icc : Qi I).exists_bound_of_continuousOn hpC.continuousOn
    apply hc.integrableOn_Icc.bdd_smul C
      (hpC.aestronglyMeasurable.comp_quasiMeasurePreserving
        fKs.quasiMeasurePreserving)
    filter_upwards [fKs.quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Icc)] with x hx
    exact hC _ hx
  simp_rw [ozP]
  rw [integral_sub (hint' c1 hc1 1) (hint' c0 hc0 0),
    integral_sub (hint c1 hc1 1) (hint c0 hc0 0)]
  congr 1 <;> symm
  · exact ozQ
      (hp.continuous.comp (dP1 1).continuous).aestronglyMeasurable
      (hc1.integrableOn_Icc : IntegrableOn c1 I volume).aestronglyMeasurable
  · exact ozQ
      (hp.continuous.comp (dP1 0).continuous).aestronglyMeasurable
      (hc0.integrableOn_Icc : IntegrableOn c0 I volume).aestronglyMeasurable
theorem oyU
    {u V : aW → E} (hu : Integrable u mu) (hV : Integrable V mu)
    (alh : ∀ phi : aW → ℝ, Qp ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p • V p) + (∫ p in S, fderiv ℝ phi p (ei 0) • u p) = 0)
    {phi : aW → ℝ} (hp : Qp ℝ 1 phi)
    (p8 : ∀ s ∈ Icc (0 : ℝ) 1,
      phi (g8 c9 s) = phi (g8 0 s)) :
    (∫ p in S, phi p • V (a6B p)) +
      (∫ p in S, fderiv ℝ phi p (ei 0) • u (a6B p)) = 0 := by
  have hadd (s : ℝ) : g8 a s + v = g8 c9 s := by
    ext i; fin_cases i <;> simp [g8]
  have hsub (s : ℝ) : g8 a s + -v = g8 0 s := by
    ext i; fin_cases i <;> simp [g8]
  have j6 (s : ℝ) : g8 c9 s + -v = g8 0 s + v := by
    ext i
    fin_cases i
    · simp [g8]
      ring
    · simp [g8]
  have h := usz hu hV (0 : E)
    (fun psi aad ajN => by simpa only [smul_zero] using alh psi aad ajN)
    (f := fun q => phi (q + v)) (g := fun q => phi (q + -v))
    (hp.comp (contDiff_id.add contDiff_const)) (hp.comp (contDiff_id.add contDiff_const))
    (fun s hs => by rw [hadd, hsub]; exact p8 s hs)
    (fun s _ => congrArg phi (j6 s))
  simp_rw [ozW hp, jvM (fun q => fderiv ℝ phi q (ei 0)),
    jvM phi, smul_zero] at h
  rw [jvL hp.continuous.aestronglyMeasurable
    hV.aestronglyMeasurable,
    jvL
      ((hp.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
      hu.aestronglyMeasurable]
  exact h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology ContDiff intervalIntegral
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
def bSF (theta : ℝ → ℝ) (u : aW → ℝ) (s : ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) c9, theta x * u (g8 x s)
theorem dPP
    {f c : aW → ℝ} (hf : Integrable f mu) (hc : Qj c) :
    Integrable (fun p => c p * f p) mu := by
  obtain ⟨C, hC⟩ := aR3.exists_bound_of_continuousOn hc.continuousOn
  exact hf.bdd_mul hc.aestronglyMeasurable (show ∀ᵐ p ∂mu, ‖c p‖ ≤ C from by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    exact hC p (interior_subset hp))
theorem jvT
    {theta : ℝ → ℝ} {u : aW → ℝ} (lX : Qj theta)
    (hu : Integrable u mu) :
    IntegrableOn (bSF theta u) (Icc (0 : ℝ) 1) volume := by
  have hc : Qj (fun p : aW => theta (p 0)) :=
    lX.comp (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).continuous
  have hi := bO0.integrable_comp_of_integrable
    (dPP hu hc)
  exact hi.integral_prod_right
theorem h8g
    {theta rho : ℝ → ℝ} {u : aW → ℝ}
    (lX : Qj theta) (jD : Qj rho) (hu : Integrable u mu) :
    (∫ s in Icc (0 : ℝ) 1, rho s * bSF theta u s) =
      ∫ p in S, theta (p 0) * rho (p 1) * u p := by
  have hc : Qj (fun p : aW => theta (p 0) * rho (p 1)) :=
    (lX.comp (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).continuous).mul
      (jD.comp (EuclideanSpace.proj (1 : Fin 2) : aW →L[ℝ] ℝ).continuous)
  rw [fKa _
    (dPP hu hc)]
  apply integral_congr_ae
  filter_upwards [] with s
  change rho s * (∫ x in Icc (0 : ℝ) c9, theta x * u (g8 x s)) =
    ∫ x in Icc (0 : ℝ) c9, theta x * rho s * u (g8 x s)
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring
theorem uty
    {U V : aW → ℝ} (hU : Integrable U mu) (hV : Integrable V mu)
    {eta : ℝ → ℝ} (jh : Qp ℝ ∞ eta)
    (hst : ∀ rho : ℝ → ℝ, Qp ℝ ∞ rho → Qo rho →
      (∫ p in S, deriv eta (p 0) * rho (p 1) * U p +
        eta (p 0) * deriv rho (p 1) * V p) = 0) :
    Qt
      (fun s => ∫ y in (0 : ℝ)..s, bSF (deriv eta) U y) (Icc (0 : ℝ) 1) ∧
      (∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
        bSF eta V s =
          ∫ y in (0 : ℝ)..s, bSF (deriv eta) U y) ∧
      (∫ y in (0 : ℝ)..1, bSF (deriv eta) U y) = 0 := by
  apply ut0
    (jvT jh.continuous hV)
    (jvT (jh.continuous_deriv (by simp)) hU)
  intro rho jD hcompact
  rw [h8g jh.continuous (jD.continuous_deriv (by simp)) hV,
    h8g (jh.continuous_deriv (by simp)) jD.continuous hU,
    add_comm]
  have hcU : Qj (fun p : aW => deriv eta (p 0) * rho (p 1)) :=
    ((jh.continuous_deriv (by simp)).comp
      (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).continuous).mul
      (jD.continuous.comp (EuclideanSpace.proj (1 : Fin 2) : aW →L[ℝ] ℝ).continuous)
  have hcV : Qj (fun p : aW => eta (p 0) * deriv rho (p 1)) :=
    (jh.continuous.comp (EuclideanSpace.proj (0 : Fin 2) : aW →L[ℝ] ℝ).continuous).mul
      ((jD.continuous_deriv (by simp)).comp
        (EuclideanSpace.proj (1 : Fin 2) : aW →L[ℝ] ℝ).continuous)
  rw [← integral_add (dPP hU hcU)
    (dPP hV hcV)]
  exact hst rho jD hcompact
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold
namespace PoincareMT.amP
open Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem k9i
    (A : amP (n := n) e c0 c1)
    (hc0 : Qj (e ∘ c0)) (hc1 : Qj (e ∘ c1))
    (T : aW ≃ₜ aW) (hT : Qp ℝ ∞ T) (hi : Qp ℝ ∞ T.symm)
    (kJ : ∀ p, T p 1 = p 1) (hpos : ∀ p, 0 < fderiv ℝ T p e0 0)
    (hpre : T ⁻¹' S = S)
    (hzero : ∀ s, T (g8 0 s) = g8 0 s)
    (p8 : ∀ s, T (g8 c9 s) = g8 c9 s) :
    ∃ B : amP (n := n) e
        (fun x => c0 (T (g8 x 0) 0)) (fun x => c1 (T (g8 x 1) 0)),
      B.map = A.map ∘ T ∧ ∀ i, ∀ᵐ p ∂mu, B.column i p =
        if i = 0 then fderiv ℝ T p e0 0 • A.column 0 (T p)
        else fderiv ℝ T p e1 0 • A.column 0 (T p) + A.column 1 (T p) := by
  let V := fun (i : Fin 2) (p : aW) =>
    if i = 0 then fderiv ℝ T p e0 0 • A.column 0 (T p)
    else fderiv ℝ T p e1 0 • A.column 0 (T p) + A.column 1 (T p)
  have hW (i : Fin 2) : MemLp (V i) 2 mu := by
    fin_cases i
    · exact jvA T (hT.of_le (by simp))
        (hi.of_le (by simp)) kJ hpos hpre (Lp.memLp (A.column 0)) 0
    · exact (jvA T (hT.of_le (by simp))
        (hi.of_le (by simp)) kJ hpos hpre (Lp.memLp (A.column 0)) 1).add
        (h7P T (hT.of_le (by simp)) (hi.of_le (by simp))
          kJ hpos hpre (Lp.memLp (A.column 1)))
  let column := fun i => (hW i).toLp (V i)
  have hc (i : Fin 2) : (column i : aW → E) =ᵐ[mu] V i := (hW i).coeFn_toLp
  have auN : MemLp (e ∘ (A.map ∘ T)) 2 mu :=
    h7P T (hT.of_le (by simp)) (hi.of_le (by simp))
      kJ hpos hpre A.a5r
  have hq := k9k T (hi.differentiable (by simp)) hpre
  have hint (i : Fin 2) (phi : aW → ℝ) :
      (∫ p in S, phi p • column i p) = ∫ p in S, phi p • V i p :=
    integral_congr_ae ((hc i).mono fun p hp => congrArg (phi p • ·) hp)
  have hw (i : Fin 2) (b : Fin m) :
      aaK i (fun p => V i p b) (fun p => e (A.map (T p)) b) S := by
    have h := oza T hT hi kJ hpos hpre
      ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' A.a5r)
      ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (Lp.memLp (A.column 0)))
      ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (Lp.memLp (A.column 1)))
      (A.bIp 0 b) (A.bIp 1 b)
    fin_cases i
    · simpa [V, Function.comp_def] using h.1
    · simpa [V, Function.comp_def] using h.2
  have ajN : ∀ psi : aW → ℝ, Qp ℝ 1 psi →
      (∀ s ∈ Icc (0 : ℝ) 1,
        psi (g8 c9 s) = psi (g8 0 s)) →
      (∫ p in S, psi p • A.column 0 p) +
        (∫ p in S, fderiv ℝ psi p e0 • e (A.map p)) =
      (∫ s in Icc (0 : ℝ) 1, psi (g8 c9 s)) • (0 : E) := by
    intro psi aad p8
    simpa only [smul_zero] using A.aAh psi aad p8
  let B : amP (n := n) e
      (fun x => c0 (T (g8 x 0) 0)) (fun x => c1 (T (g8 x 1) 0)) := {
    map := A.map ∘ T
    a5r := auN
    column := column
    tangent := fun i => by
      filter_upwards [hc i, hq.ae (A.tangent 0), hq.ae (A.tangent 1)] with p hp fGt lak
      obtain ⟨v0, hv0⟩ := fGt
      obtain ⟨v1, hv1⟩ := lak
      let L := mfderiv (𝓡 n) (𝓡 m) e (A.map (T p))
      fin_cases i
      · refine ⟨fderiv ℝ T p e0 0 • v0, ?_⟩
        change L (fderiv ℝ T p e0 0 • v0) = column 0 p
        calc
          _ = fderiv ℝ T p e0 0 • A.column 0 (T p) := by rw [map_smul, hv0]
          _ = _ := hp.symm
      · refine ⟨fderiv ℝ T p e1 0 • v0 + v1, ?_⟩
        change L (fderiv ℝ T p e1 0 • v0 + v1) = column 1 p
        calc
          _ = fderiv ℝ T p e1 0 • A.column 0 (T p) + A.column 1 (T p) := by
            rw [map_add, map_smul, hv0, hv1]
          _ = _ := hp.symm
    bIp := fun i b =>
      bWv EventuallyEq.rfl
        ((hc i).symm.mono fun p hp => congrArg (fun v : E => v b) hp) (hw i b)
    boundary := fun phi hp => by
      rw [hint]
      simpa only [V, show (1 : Fin 2) ≠ 0 from by decide, ite_false,
        Function.comp_apply] using
        ozb T hT hi kJ hpos hpre hzero p8
          A.a5r (Lp.memLp (A.column 0)) (Lp.memLp (A.column 1)) hc0 hc1 0
          A.boundary ajN phi hp
    aAh := fun phi hp hs => by
      rw [hint]
      simpa only [V, ite_true, Function.comp_apply, smul_zero] using
        ozc T hT hi kJ hpos hpre hzero p8
          (e ∘ A.map) (A.column 0) 0 ajN phi hp hs }
  exact ⟨B, rfl, hc⟩
end PoincareMT.amP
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
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "S" => interior pJ
local notation "I" => Icc (0 : ℝ) c9
theorem upD {n m : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M]
    {e : M → Qa ℝ (Fin m)}
    {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
    {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (Q : M → Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin m) →L[ℝ] ℝ)
    (hQ : Qj Q) (hei : IsEmbedding e) {bound : ℝ}
    (hb : ∀ q, ‖Q q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ Q q v v)
    {modulus : ℝ} (hmod : 0 < modulus)
    (ai4 : ∀ C : ah9 (n := n) e R c0 c1 H0 H1 k D,
      A.annulus.anI Q modulus ≤ C.annulus.anI Q modulus)
    (hc0 : Qj (e ∘ c0)) (hc1 : Qj (e ∘ c1))
    (hH0 : ∀ y, H0 (y + c9) = H0 y + D)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + D)
    {x r : ℝ} (hr0 : 0 ≤ r) (hx : r < x) (hP : x + r < c9) (hr : r < 1)
    (sigma : ℝ → ℝ) (hsc : Qj sigma) (hsm : Monotone sigma)
    (hsp : ∀ y, sigma (y + c9) = sigma y + c9) (hsn : sigma 0 ∈ I)
    (eri : EqOn sigma A.arz (I \ Icc (x - r) (x + r)))
    (f : aW → M) (V : Fin 2 → aW → Qa ℝ (Fin m))
    (u : aW → ℝ) (W : Fin 2 → aW → ℝ)
    (hf : MemLp (e ∘ f) 2 (volume.restrict (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})))
    (hV : ∀ i, MemLp (V i) 2
      (volume.restrict (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})))
    (hu : MemLp u 2 (volume.restrict (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})))
    (hW : ∀ i, MemLp (W i) 2
      (volume.restrict (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1})))
    (ht : ∀ i, ∀ z ∈ closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
      V i z ∈ range (mfderiv (𝓡 n) (𝓡 m) e (f z)))
    (auN : ∀ z ∈ closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
      R (e (f z)) = lO (k * u z))
    (alh : ∀ (test : aW → ℝ), Qp ℝ 1 test → ∀ (i : Fin 2) (j : Fin m),
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        V i z j * test z + e (f z) j * fderiv ℝ test z (basis i)) =
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        A.annulus.column i (z + g8 x 0) j * test z +
          e (A.annulus.map (z + g8 x 0)) j * fderiv ℝ test z (basis i)) +
      (basis 1) i *
        ((∫ s in (-r)..r, e (c0 (A.arz (s + x))) j * test (s • basis 0)) -
          ∫ s in (-r)..r, e (c0 (sigma (s + x))) j * test (s • basis 0)))
    (zW : ∀ (test : aW → ℝ), Qp ℝ 1 test → ∀ i : Fin 2,
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        W i z * test z + u z * fderiv ℝ test z (basis i)) =
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        A.azH i (z + g8 x 0) * test z +
          A.phase (z + g8 x 0) * fderiv ℝ test z (basis i)) +
      (basis 1) i *
        ((∫ s in (-r)..r, H0 (A.arz (s + x)) * test (s • basis 0)) -
          ∫ s in (-r)..r, H0 (sigma (s + x)) * test (s • basis 0))) :
    (∫ p in closedBall (g8 x 0) r ∩ S,
      (Q (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) +
        Q (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)) / 2) ≤
      (max modulus modulus⁻¹) ^ 2 *
        ∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
          (Q (f z) (V 0 z) (V 0 z) + Q (f z) (V 1 z) (V 1 z)) / 2 := by
  classical
  let K := closedBall (g8 x 0) r ∩ S
  let F := fun p => f (p - g8 x 0)
  let Z := fun i p => V i (p - g8 x 0)
  have hK : Qr K := measurableSet_closedBall.inter isOpen_interior.measurableSet
  have hKS : K ⊆ S := inter_subset_right
  have hF : MemLp (e ∘ F) 2 (volume.restrict K) := feB hf
  have hZ (i : Fin 2) : MemLp (Z i) 2 (volume.restrict K) :=
    feB (hV i)
  obtain ⟨hl0, hl1⟩ := A.cQq hH0 hH1
  have acM : (∫ p in K,
      (Q (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) +
        Q (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)) / 2) ≤
      (max modulus modulus⁻¹) ^ 2 *
        ∫ p in K, (Q (F p) (Z 0 p) (Z 0 p) + Q (F p) (Z 1 p) (Z 1 p)) / 2 := by
    apply A.upK Q hQ hei hb hpos hmod ai4
      hsm A.c9Y hsp A.cQs hsn A.d6q
      hK hKS F Z hF hZ
    · intro i
      exact ae_restrict_of_forall_mem hK (fun p hp =>
        ht i _ (jvw hp))
    · intro phi jw i
      have k9v := A.annulus.a5r.mono_measure (Measure.restrict_mono hKS le_rfl)
      have k9w := (Lp.memLp (A.annulus.column i)).mono_measure
        (Measure.restrict_mono hKS le_rfl)
      have hg := uq1 hr0 hx hP hr (e ∘ f) (V i)
        (e ∘ A.annulus.map) (A.annulus.column i) (e ∘ c0 ∘ A.arz) (e ∘ c0 ∘ sigma) i
        hf (hV i) k9v k9w (hc0.comp hl0).continuousOn (hc0.comp hsc).continuousOn
        (fun y hy => congrArg (fun t => e (c0 t)) (eri hy).symm)
        (fun test af3 j => alh test af3 i j) phi jw
      have hc (s : ℝ) := jw.continuous.comp (dP1 s).continuous
      have htop : IntegrableOn (fun y => phi (g8 y 1) • e (c1 (A.aBB y))) I :=
        ((hc 1).smul (hc1.comp hl1)).continuousOn.integrableOn_compact isCompact_Icc
      have hold : IntegrableOn (fun y => phi (g8 y 0) • e (c0 (A.arz y))) I :=
        ((hc 0).smul (hc0.comp hl0)).continuousOn.integrableOn_compact isCompact_Icc
      have hnew : IntegrableOn (fun y => phi (g8 y 0) • e (c0 (sigma y))) I :=
        ((hc 0).smul (hc0.comp hsc)).continuousOn.integrableOn_compact isCompact_Icc
      have aqc : (∫ y in I, phi (g8 y 1) • e (c1 (A.aBB y)) -
          phi (g8 y 0) • e (c0 (sigma y))) -
          (∫ y in I, phi (g8 y 1) • e (c1 (A.aBB y)) -
            phi (g8 y 0) • e (c0 (A.arz y))) =
          (∫ y in I, phi (g8 y 0) • e (c0 (A.arz y))) -
            ∫ y in I, phi (g8 y 0) • e (c0 (sigma y)) := by
        rw [integral_sub htop hnew, integral_sub htop hold]
        abel
      rw [aqc]
      simpa only [EuclideanSpace.basisFun_apply, Function.comp_apply, K, F, Z] using hg
    · exact feB hu
    · intro i
      exact feB (hW i)
    · intro phi jw i
      have k9v := (Lp.memLp A.phase).mono_measure (Measure.restrict_mono hKS le_rfl)
      have k9w := (Lp.memLp (A.azH i)).mono_measure (Measure.restrict_mono hKS le_rfl)
      have hg := uq2 hr0 hx hP hr u (W i) A.phase (A.azH i)
        (H0 ∘ A.arz) (H0 ∘ sigma) i hu (hW i) k9v k9w
        (H0.continuous.comp hl0).continuousOn (H0.continuous.comp hsc).continuousOn
        (fun y hy => congrArg H0 (eri hy).symm)
        (fun test af3 => zW test af3 i) phi jw
      have hc (s : ℝ) := jw.continuous.comp (dP1 s).continuous
      have htop : IntegrableOn (fun y => phi (g8 y 1) *
          (H1 (A.aBB y) + A.offset)) I :=
        ((hc 1).mul ((H1.continuous.comp hl1).add continuous_const)).continuousOn
          |>.integrableOn_compact isCompact_Icc
      have hold : IntegrableOn (fun y => phi (g8 y 0) * H0 (A.arz y)) I :=
        ((hc 0).mul (H0.continuous.comp hl0)).continuousOn.integrableOn_compact isCompact_Icc
      have hnew : IntegrableOn (fun y => phi (g8 y 0) * H0 (sigma y)) I :=
        ((hc 0).mul (H0.continuous.comp hsc)).continuousOn.integrableOn_compact isCompact_Icc
      have aqc : (∫ y in I, phi (g8 y 1) * (H1 (A.aBB y) + A.offset) -
          phi (g8 y 0) * H0 (sigma y)) -
          (∫ y in I, phi (g8 y 1) * (H1 (A.aBB y) + A.offset) -
            phi (g8 y 0) * H0 (A.arz y)) =
          (∫ y in I, phi (g8 y 0) * H0 (A.arz y)) -
            ∫ y in I, phi (g8 y 0) * H0 (sigma y) := by
        rw [integral_sub htop hnew, integral_sub htop hold]
        ring
      rw [aqc]
      simpa only [EuclideanSpace.basisFun_apply, Function.comp_apply, K] using hg
    · filter_upwards [A.cay] with p hp
      by_cases hmem : p ∈ K
      · simp only [piecewise, if_pos hmem]
        exact auN _ (jvw hmem)
      · simpa only [piecewise, if_neg hmem] using hp
  apply acM.trans_eq
  congr 1
  rw [k86 hx hP hr]
  simp only [F, Z, add_sub_cancel_right]
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M] [CompactSpace M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
omit [T2Space M] in
theorem ovw
    (g : RiemannianMetric n M) (e : M → E) (he : Ql (𝓡 n) (𝓡 m) 1 e)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hdiag : ∀ (q : M) (w : Qh (𝓡 n) q),
      B q (mfderiv (𝓡 n) (𝓡 m) e q w) (mfderiv (𝓡 n) (𝓡 m) e q w) = g.inner q w w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v := by
  let : Bundle.RiemannianBundle (Qh (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨D, hD, hbound⟩ := q6.jiq g e he
  refine ⟨D ^ 2, sq_nonneg D, ?_⟩
  rintro q v ⟨w, rfl⟩
  have hnorm : ‖(show E from mfderiv (𝓡 n) (𝓡 m) e q w)‖ ≤ D * ‖w‖ := by
    rw [← norm_tangentSpace_vectorSpace (x := e q)]
    exact ((mfderiv (𝓡 n) (𝓡 m) e q).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hbound q) (norm_nonneg w))
  have dz0 : ‖w‖ ^ 2 = g.inner q w w := (real_inner_self_eq_norm_sq w).symm
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg w))).mpr hnorm
  simpa only [mul_pow, dz0, hdiag q w] using hs
namespace M64
variable {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem k7P
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    {e : Q.charts.Point → E}
    (he : Ql (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e)
    (hei : IsClosedEmbedding e) (yA : q6.aKE (n := (n + 1) + 1) e)
    {R : E →L[ℝ] aW} (hR : ∀ q, R (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {D : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) D)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point)
    (B : Q.charts.Point → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qj B)
    (hpos : ∀ q v, 0 ≤ B q v v)
    (hdiag : ∀ (q : Q.charts.Point) (w : Qh (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q w)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q w) = g.inner q w w)
    {modulus : ℝ} (aYI : 0 < modulus)
    (ai4 : ∀ s : ℝ, 0 < s →
      ∀ W : ah9 (n := (n + 1) + 1)
          e R c0 c1 H0 H1 (c9 / circumference) D,
        A.annulus.anI B modulus ≤ W.annulus.anI B s) :
    ∃ W : ah9 (n := (n + 1) + 1)
        e R c0 c1 H0 H1 (c9 / circumference) D,
      W.arz = A.arz ∧ W.aBB = A.aBB ∧ Qt W.annulus.map S ∧
      W.annulus.map =ᵐ[mu] A.annulus.map ∧ W.annulus.column = A.annulus.column ∧
      W.phase = A.phase ∧ W.azH = A.azH ∧
      (∀ (G : Q.charts.Point → E →L[ℝ] E →L[ℝ] ℝ) (s : ℝ),
        W.annulus.anI G s = A.annulus.anI G s) ∧
      ∀ s : ℝ, 0 < s →
        ∀ V : ah9 (n := (n + 1) + 1)
            e R c0 c1 H0 H1 (c9 / circumference) D,
          W.annulus.anI B modulus ≤ V.annulus.anI B s := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  obtain ⟨C, hC, atg⟩ := ovw g e he B hdiag
  have hgrowth (a : aW) (ha : a ∈ S) :=
    up2 P Q he hei yA hR A g B hB hpos
      hC atg aYI (ai4 modulus aYI) a ha
  obtain ⟨U, hU, bKY⟩ := uok A.annulus.a5r
    (fun i => Lp.memLp (A.annulus.column i)) A.annulus.bIp (by
      intro a ha
      obtain ⟨rho, jD, hsub, K, hK, beta, aam, hg⟩ := hgrowth a ha
      exact ⟨rho, jD, hsub, K, hK, beta, aam, fun i b hb r hr => hg b hb r hr i⟩)
  obtain ⟨f, hf, dAp, -⟩ :=
    um7 hei isOpen_interior A.annulus.map U hU bKY
  obtain ⟨V, hmap, aPw, -⟩ := A.annulus.h7D f dAp
  have dxw : V.map =ᵐ[mu] A.annulus.map := hmap ▸ dAp
  have auN : (fun p => R (e (V.map p))) =ᵐ[mu]
      fun p => lO ((c9 / circumference) * A.phase p) := by
    filter_upwards [dxw, A.cay] with p hp zW
    simpa only [hp] using zW
  let W : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) D :=
    { A with annulus := V, cay := auN }
  have zQ := A.annulus.k7h V dxw aPw
  refine ⟨W, rfl, rfl, hmap ▸ hf, dxw, aPw, rfl, rfl, zQ, ?_⟩
  intro s hs Z
  change V.anI B modulus ≤ _
  rw [zQ]
  exact ai4 s hs Z
end M64
end PoincareMT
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
theorem uqY
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → Qa ℝ (Fin m))
    (he : Ql (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e) (hei : IsEmbedding e)
    (axK : Qa ℝ (Fin m) →L[ℝ] aW)
    (bb9 : ∀ q, axK (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e axK c0 c1 H0 H1 (c9 / circumference) degree)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point)
    (B : Q.charts.Point → Qa ℝ (Fin m) →L[ℝ]
      Qa ℝ (Fin m) →L[ℝ] ℝ) (hB : Qj B)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hdiag : ∀ (q : Q.charts.Point) (v : Qh (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {modulus : ℝ} (aYI : 0 < modulus)
    (ai4 : ∀ C : ah9 (n := (n + 1) + 1)
        e axK c0 c1 H0 H1 (c9 / circumference) degree,
      A.annulus.anI B modulus ≤ C.annulus.anI B modulus)
    (q : Q.charts.Point) {u : aW → E} {W : Fin 2 → aW → E}
    {p0 : aW} {R : ℝ} (hR : 0 < R) (hRS : closedBall p0 R ⊆ S)
    (hu : Qj u)
    (huT : MapsTo u (closedBall p0 R) (extChartAt (𝓡 ((n + 1) + 1)) q).target)
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (ball p0 R)))
    (hw : ∀ i j, aaK i (fun p => W i p j) (fun p => u p j) (ball p0 R))
    (hmap : EqOn ((extChartAt (𝓡 ((n + 1) + 1)) q).symm ∘ u)
      A.annulus.map (closedBall p0 R)) : ContDiffAt ℝ ∞ u p0 := by
  let s := Real.sqrt modulus
  let D := aIg s (Real.sqrt_pos.mpr aYI).ne'
  obtain ⟨radius, aFj⟩ := oy7
    P Q e he hei axK bb9 A g B hB hb hdiag aYI ai4 q hR hRS hu huT hW hw hmap
  have hsm := q6.g8R g q (u ∘ D)
    (fun i p => aWo s i • W i (D p)) (D.symm p0) radius aFj
  have hcomp : (u ∘ D) ∘ D.symm = u := by funext p; simp
  have hsm' := hsm.comp p0 D.symm.contDiff.contDiffAt
  rwa [hcomp] at hsm'
theorem fKf
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → Qa ℝ (Fin m))
    (he : Ql (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e) (hei : IsEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    (axK : Qa ℝ (Fin m) →L[ℝ] aW)
    (bb9 : ∀ q, axK (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e axK c0 c1 H0 H1 (c9 / circumference) degree)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point)
    (B : Q.charts.Point → Qa ℝ (Fin m) →L[ℝ]
      Qa ℝ (Fin m) →L[ℝ] ℝ) (hB : Qj B)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hdiag : ∀ (q : Q.charts.Point) (v : Qh (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {modulus : ℝ} (aYI : 0 < modulus)
    (ai4 : ∀ C : ah9 (n := (n + 1) + 1)
        e axK c0 c1 H0 H1 (c9 / circumference) degree,
      A.annulus.anI B modulus ≤ C.annulus.anI B modulus)
    (hA : Qt A.annulus.map S) :
    Qk (𝓡 2) (𝓡 ((n + 1) + 1)) ∞ A.annulus.map S := by
  intro a ha
  obtain ⟨q, L, R, hR, hRS, lC, hu0, -, hW, hw⟩ :=
    A.annulus.oyM he.continuous yA hA ha
  obtain ⟨u, hu, heq⟩ := k87 isClosed_closedBall hu0
  have jU (p : aW) (hp : p ∈ closedBall a R) :
      u p = extChartAt (𝓡 ((n + 1) + 1)) q (A.annulus.map p) :=
    (heq hp).trans (lC p hp).2
  have huT : MapsTo u (closedBall a R) (extChartAt (𝓡 ((n + 1) + 1)) q).target := by
    intro p hp
    rw [jU p hp]
    exact (extChartAt (𝓡 ((n + 1) + 1)) q).map_source (lC p hp).1
  have hmap : EqOn ((extChartAt (𝓡 ((n + 1) + 1)) q).symm ∘ u)
      A.annulus.map (closedBall a R) := by
    intro p hp
    change (extChartAt (𝓡 ((n + 1) + 1)) q).symm (u p) = A.annulus.map p
    rw [jU p hp, (extChartAt (𝓡 ((n + 1) + 1)) q).left_inv (lC p hp).1]
  have hwu (i : Fin 2) (j : Fin ((n + 1) + 1)) : aaK i
      (fun p => L (A.annulus.column i p) j) (fun p => u p j) (ball a R) := by
    apply bWv ?_ (Eventually.of_forall fun _ => rfl) (hw i j)
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with p hp
    exact congrArg (fun v : E => v j) (heq (ball_subset_closedBall hp)).symm
  have hsm := uqY P Q e he hei
    axK bb9 A g B hB hb hdiag aYI ai4 q hR hRS hu huT hW hwu hmap
  have haR : a ∈ closedBall a R := mem_closedBall_self hR.le
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) q _ (huT haR)).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds (huT haR))
  have hlocal : Qn (𝓡 2) (𝓡 ((n + 1) + 1)) ∞ A.annulus.map a := by
    apply (hi.comp a (contMDiffAt_iff_contDiffAt.mpr hsm)).congr_of_eventuallyEq
    filter_upwards [closedBall_mem_nhds a hR] with p hp
    exact (hmap hp).symm
  exact hlocal.contMDiffWithinAt
end PoincareMT.M64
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
theorem ujv {H : Plane → ℝ} {V : Cover → ℝ}
    (hHs : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    {P : ℝ} (hP : 0 < P) {z : Cover} (hz : z ∈ ajY)
    (oR : D.gradient H (afM z) ≠ 0) :
    0 < (fderiv ℝ (a1C H V P) z).det := by
  rw [owu D hHs hdV P hz,
    k8a D hHs hz]
  have jD : 0 < g.zR id (afM z) :=
    (g.aFq (f := id) contMDiffAt_id
      (by simpa using Function.injective_id)).2
  exact div_pos (mul_pos (mul_pos
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (zero_lt_one.trans hz.1)) jD)
      (g.pos _ _ oR)) hP
theorem ujw {H : Plane → ℝ} {V : Cover → ℝ}
    (hHs : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    {P : ℝ} (hP : 0 < P) {z : Cover} (hz : z ∈ ajY)
    (oR : D.gradient H (afM z) ≠ 0) :
    (fderiv ℝ (a1C H V P) z).IsInvertible := by
  let A := fderiv ℝ (a1C H V P) z
  have hdet : A.toLinearMap.det ≠ 0 :=
    (ujv D hHs hdV hP hz oR).ne'
  have hker : LinearMap.ker A.toLinearMap = ⊥ := by
    by_contra h
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hinj : Function.Injective A := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩
theorem ujx {H : Plane → ℝ} {V : Cover → ℝ}
    (hHs : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hVs : Qq ℝ ∞ V ajY) (P : ℝ) :
    Qq ℝ ∞ (a1C H V P) ajY := by
  have hVn : Qq ℝ ∞ (fun z => V z / P) ajY := by
    have hconst : Qq ℝ ∞ (fun _ : Cover => P⁻¹) ajY := contDiffOn_const
    convert! (hconst.mul hVs) using 1
    ext z
    exact div_eq_inv_mul (V z) P
  exact (eq9 hHs).prodMk hVn
theorem ujy :
    ∃ (H : Plane → ℝ) (V : Cover → ℝ) (P : ℝ)
      (e : Qg Cover Cover),
      Qj H ∧ Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP ∧
      (∀ x ∈ aaP, D.laplacian H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 1 → H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 2 → H x = 1) ∧
      0 < P ∧ P = bmD D H (3 / 2) ∧
      Qq ℝ ∞ V ajY ∧
      (∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z) ∧
      e.source = ajY ∧ e.target = bSA ∧
      (e : Cover → Cover) = a1C H V P ∧
      Qq ℝ ∞ e e.source ∧ Qq ℝ ∞ e.symm e.target ∧
      ∀ z ∈ e.source, e (z + (0, 1)) = e z + (0, 1) := by
  obtain ⟨H, V, P, hHc, hHs, ab7, hinner, o9, oR, hP, aQg,
    hVs, hdV, av3, hrange, hhomeo⟩ := ujz D
  let F := a1C H V P
  have hinj : InjOn F ajY := by
    intro x hx y hy hxy
    have h := hhomeo.injective (show dmy H V P hrange ⟨x, hx⟩ =
        dmy H V P hrange ⟨y, hy⟩ from Subtype.ext hxy)
    exact congrArg Subtype.val h
  have hopen : IsOpenMap (ajY.domRestrict F) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro z
    have h := k8d D hHc hHs ab7 hinner o9 hdV hP.ne'
      z.property
    rw [← bO2.nhdsWithin_eq z.property, ← map_nhds_subtype_val,
      map_map] at h
    exact h
  have hFs : Qq ℝ ∞ F ajY := ujx hHs hVs P
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hinj.toPartialEquiv F ajY) hFs.continuousOn hopen bO2
  have htarget : e.target = bSA := by
    change F '' ajY = bSA
    apply subset_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hrange _ (bWw hz)
    · intro z hz
      obtain ⟨x, hx⟩ := hhomeo.surjective ⟨z, hz⟩
      exact ⟨x, x.property, congrArg Subtype.val hx⟩
  have hEs : Qq ℝ ∞ e e.source := hFs
  have hEi : Qq ℝ ∞ e.symm e.target := by
    intro y hy
    have hx : e.symm y ∈ ajY := e.map_target hy
    have hs := hEs.contDiffAt (e.open_source.mem_nhds hx)
    obtain ⟨L, hL⟩ := ujw D hHs hdV hP hx
      (oR _ (bWw hx))
    have hD : HasFDerivAt e (L : Cover →L[ℝ] Cover) (e.symm y) := by
      rw [hL]
      exact (hs.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hy hD hs).contDiffWithinAt
  exact ⟨H, V, P, e, hHc, hHs, ab7, hinner, o9, hP, aQg, hVs, hdV, rfl, htarget,
    rfl, hEs, hEi, fun z hz => owv (H := H) hP.ne' av3 hz⟩
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
theorem leb
    {gamma : ℝ → d6} {T r t : ℝ}
    (hinj : InjOn gamma (Icc 0 T)) (hrT : r ≤ T)
    {K U C : Set d6}
    (cW : frontier U = gamma '' Icc 0 T ∪ K)
    (ht : t ∈ Ioo (0 : ℝ) T) (kO : gamma t ∉ K) (terminal : Bool)
    (kS : C ∩ frontier U ⊆
      (fun s => gamma (if terminal then T - s else s)) '' Icc 0 r ∪ K)
    (hmem : gamma t ∈ C) :
    if terminal then T - r ≤ t else t ≤ r := by
  have htf : gamma t ∈ frontier U := by
    rw [cW]
    exact Or.inl ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  obtain ⟨s, hs, heq⟩ := (kS ⟨hmem, htf⟩).resolve_right kO
  cases terminal
  · have he : s = t := hinj ⟨hs.1, hs.2.trans hrT⟩ ⟨ht.1.le, ht.2.le⟩ heq
    change t ≤ r
    simpa only [he] using hs.2
  · change gamma (T - s) = gamma t at heq
    have he : T - s = t := hinj ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨ht.1.le, ht.2.le⟩ heq
    change T - r ≤ t
    linarith [hs.2]
theorem uHZ
    {gamma : ℝ → d6} {T : ℝ}
    (hinj : InjOn gamma (Icc 0 T)) (r : Bool → ℝ)
    (hr : ∀ e, 0 < r e) (hrT : ∀ e, r e ≤ T)
    {K U : Set d6} (C : Bool → Set d6)
    (cW : frontier U = gamma '' Icc 0 T ∪ K)
    (kO : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (kS : ∀ e : Bool, C e ∩ frontier U ⊆
      (fun s => gamma (if e then T - s else s)) '' Icc 0 (r e) ∪ K) :
    ∀ t ∈ Ioo (r false) (T - r true), gamma t ∉ C false ∪ C true := by
  intro t ht hmem
  have ht' : t ∈ Ioo (0 : ℝ) T :=
    ⟨(hr false).trans ht.1, ht.2.trans (sub_lt_self T (hr true))⟩
  rcases hmem with hmem | hmem
  · exact (not_le_of_gt ht.1) (leb
      hinj (hrT false) cW ht' (kO t ht') false (kS false) hmem)
  · exact (not_le_of_gt ht.2) (leb
      hinj (hrT true) cW ht' (kO t ht') true (kS true) hmem)
theorem jxq
    {C D W : Set d6} (hD : IsClosed D) (hCD : Disjoint C D)
    {p : d6} (hp : p ∈ C) (hW : IsOpen W) (hpW : p ∈ W)
    (ell : d6 →L[ℝ] ℝ)
    (hsep : ∀ z ∈ W ∩ C, ell (z - p) ≤ 0) :
    ∃ O : Set d6, IsOpen O ∧ p ∈ O ∧
      ∀ z ∈ O ∩ (C ∪ D), ell (z - p) ≤ 0 := by
  refine ⟨W ∩ Dᶜ, hW.inter hD.isOpen_compl,
    ⟨hpW, fun hpd => Set.disjoint_left.mp hCD hp hpd⟩, ?_⟩
  rintro z ⟨⟨hzW, hzD⟩, hzC | uH0⟩
  · exact hsep z ⟨hzW, hzC⟩
  · exact (hzD uH0).elim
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
private theorem oIs {r : ℝ} (hr : 0 < r) :
    (fun t : ℝ => (t * r, (0 : ℝ))) '' Icc 0 1 = Icc 0 r ×ˢ {0} ∧
      (fun t : ℝ => ((0 : ℝ), t * r)) '' Icc 0 1 = {0} ×ˢ Icc 0 r := by
  constructor
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨mul_nonneg ht.1 hr.le, by nlinarith [ht.2]⟩, rfl⟩
    · rintro ⟨hz, hz0⟩
      refine ⟨z.1 / r, ⟨div_nonneg hz.1 hr.le, (div_le_one hr).mpr hz.2⟩, ?_⟩
      exact Prod.ext (div_mul_cancel₀ z.1 hr.ne') (mem_singleton_iff.mp hz0).symm
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨rfl, ⟨mul_nonneg ht.1 hr.le, by nlinarith [ht.2]⟩⟩
    · rintro ⟨hz0, hz⟩
      refine ⟨z.2 / r, ⟨div_nonneg hz.1 hr.le, (div_le_one hr).mpr hz.2⟩, ?_⟩
      exact Prod.ext (mem_singleton_iff.mp hz0).symm (div_mul_cancel₀ z.2 hr.ne')
private theorem oIt
    (f g : auq d6)
    (C D : Qg d6 d6)
    (b c : AffineBasis (Fin 3) ℝ d6)
    (hC : f.carrier = C '' convexHull ℝ (range b))
    (hD : g.carrier = D '' convexHull ℝ (range c))
    (k l : Fin 3)
    (hk : (f.boundary k).map = C ∘ adz (b (k.succAbove 0)) (b (k.succAbove 1)))
    (hl : (g.boundary l).map = D ∘ adz (c (l.succAbove 0)) (c (l.succAbove 1)))
    (hinter : f.carrier ∩ g.carrier = (f.boundary k).map '' Icc (0 : ℝ) 1)
    (aLO : (f.boundary k).map '' Icc (0 : ℝ) 1 = (g.boundary l).map '' Icc (0 : ℝ) 1) :
    aqX C D b c := by
  apply aqX.dAT k l 0 1 0 1
    (by simp) (by simp) (by simp) (by simp)
  · simpa only [uIcc_of_le zero_le_one, ← hC, ← hD, ← hk] using hinter
  · simpa only [uIcc_of_le zero_le_one, ← hC, ← hD, ← hl] using hinter.trans aLO
theorem jxN
    (H : Qg (ℝ × ℝ) d6) {r : ℝ} (hr : 0 < r)
    (face : Bool × Bool → auq d6)
    (C : Bool × Bool → Qg d6 d6)
    (b : Bool × Bool → AffineBasis (Fin 3) ℝ d6)
    (o7 : ∀ i, (face i).carrier = C i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = C i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (aus : ∀ i, (face i).carrier ⊆ H '' (H.source ∩ (aey 0 i) ''
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (aQm : ∀ i, (face i).carrier ∩
      H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
        H '' ((aey 0 i) ''
          ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r))))
    (cQ : ∀ i : Bool × Bool, ∀ s ∈ Icc (0 : ℝ) r,
      aey 0 i (s, 0) ∈ H.source ∧
      aey 0 i (0, s) ∈ H.source)
    (kJ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((face i).boundary 1).map t =
      H (aey 0 i (0, t * r)))
    (fO : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((face i).boundary 2).map t =
      H (aey 0 i (t * r, 0))) :
    ∀ i j, i ≠ j → aqX (C i) (C j) (b i) (b j) := by
  have uPs (i : Bool × Bool) : ((face i).boundary 2).map '' Icc (0 : ℝ) 1 =
      H '' ((aey 0 i) '' (Icc (0 : ℝ) r ×ˢ {0})) := by
    calc
      _ = (H ∘ (aey 0 i) ∘ (fun t : ℝ => (t * r, 0))) '' Icc 0 1 :=
        image_congr (fun t ht => fO i t ht)
      _ = _ := by rw [image_comp, image_comp, (oIs hr).1]
  have uPt (i : Bool × Bool) : ((face i).boundary 1).map '' Icc (0 : ℝ) 1 =
      H '' ((aey 0 i) '' ({0} ×ˢ Icc (0 : ℝ) r)) := by
    calc
      _ = (H ∘ (aey 0 i) ∘ (fun t : ℝ => (0, t * r))) '' Icc 0 1 :=
        image_congr (fun t ht => kJ i t ht)
      _ = _ := by rw [image_comp, image_comp, (oIs hr).2]
  have aPC (i : Bool) :
      aqX (C (i, false)) (C (i, true))
        (b (i, false)) (b (i, true)) := by
    apply oIt (face _) (face _) _ _ _ _
      (o7 _) (o7 _) 2 2 (fq _ _) (fq _ _)
    · exact (uPm H hr.le (fun i => (face i).carrier)
        aus aQm cQ i).trans (uPs _).symm
    · apply image_congr
      intro t ht
      rw [fO _ t ht, fO _ t ht]
      simp [awP]
  have aJ1 (j : Bool) :
      aqX (C (false, j)) (C (true, j))
        (b (false, j)) (b (true, j)) := by
    apply oIt (face _) (face _) _ _ _ _
      (o7 _) (o7 _) 1 1 (fq _ _) (fq _ _)
    · exact (uPo H hr.le (fun i => (face i).carrier)
        aus aQm cQ j).trans (uPt _).symm
    · apply image_congr
      intro t ht
      rw [kJ _ t ht, kJ _ t ht]
      simp [awP]
  have aij (i : Bool × Bool) : H 0 ∈ C i '' frontier (convexHull ℝ (range (b i))) := by
    have hzero := fO i 0 (by simp)
    have heq : C i (b i 0) = H 0 := by
      change C i (b i 0) = H (0, 0)
      simpa [fq, adz, awP] using hzero
    rw [← heq]
    exact mem_image_of_mem _ (Euler.uPu _ (mem_range_self 0))
  have atY (i : Bool × Bool) :
      aqX (C i) (C (!i.1, !i.2)) (b i) (b (!i.1, !i.2)) := by
    apply aqX.point (H 0) (aij i) (aij (!i.1, !i.2))
    rw [← o7, ← o7,
      uPq H hr.le (fun i => (face i).carrier) aus aQm i]
  rintro ⟨i, i'⟩ ⟨j, j'⟩ hij
  cases i <;> cases i' <;> cases j <;> cases j'
  all_goals first
    | exact (hij rfl).elim
    | exact aPC false
    | exact (aPC false).symm
    | exact aPC true
    | exact (aPC true).symm
    | exact aJ1 false
    | exact (aJ1 false).symm
    | exact aJ1 true
    | exact (aJ1 true).symm
    | exact atY (false, false)
    | exact atY (false, true)
    | exact atY (true, false)
    | exact atY (true, true)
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
private theorem d6S (F : ℝ × ℝ → d6) (h : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    F '' ({q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ h q.1} ∩
      {q | q.1 = t}) = (fun z => F (t, z)) '' Icc (0 : ℝ) (h t) := by
  ext p
  constructor
  · rintro ⟨⟨s, z⟩, ⟨⟨hs, hz⟩, hst⟩, heq⟩
    change s = t at hst
    subst s
    exact ⟨z, hz, heq⟩
  · rintro ⟨z, hz, heq⟩
    exact ⟨(t, z), ⟨⟨ht, hz⟩, rfl⟩, heq⟩
theorem uDn
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T a b : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (ha : 0 < a) (hb : b < T)
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {U : Set d6} (hU : IsOpen U)
    (cW : frontier U = gamma '' Icc 0 T)
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma t + z • ajJ (deriv gamma t) ∈ U)
    (d : ℝ → d6)
    (hd : ∀ t ∈ Icc a b, 0 < inner ℝ (ajJ (deriv gamma t)) (d t))
    {C : Set d6}
    (arf : ∀ z ∈ Icc (0 : ℝ) 1,
      gamma a + z • d a ∈ C ∧ gamma b + z • d b ∈ C)
    {n : ℕ} (c : Fin (n + 1) → ℝ)
    (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
    (G : Fin n → OpenPartialHomeomorph ℝ ℝ) (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (G i).target)
    (P : ∀ i, aF9 (f i) (G i (c i.castSucc)) (G i (c i.succ))
      (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
      (L i (d (c i.succ))).1 (L i (d (c i.succ))).2)
    (hc : StrictMono c) (fO : c 0 = a) (hlast : c (Fin.last n) = b)
    (r7 : ∀ i, Icc (c i.castSucc) (c i.succ) ⊆ (G i).source ∧
      StrictMonoOn (G i) (G i).source ∧ ContDiffOn ℝ ∞ (G i) (G i).source ∧
      (∀ t ∈ (G i).source, L i (gamma t) = (G i t, f i (G i t))) ∧
      G i '' Icc (c i.castSucc) (c i.succ) =
        Icc (G i (c i.castSucc)) (G i (c i.succ)) ∧
      Icc (G i (c i.castSucc)) (G i (c i.succ)) ⊆ (G i).target)
    {rho : ℝ} (jD : 0 < rho) :
    let S (i : Fin n) := (P i).aIh (L i).symm (G i).open_target (hf i)
    (∀ i, (fun t => S i (t, 0)) '' Icc (0 : ℝ) 1 =
      gamma '' Icc (c i.castSucc) (c i.succ)) →
    (∀ i j : Fin n, i.succ < j.castSucc →
      Disjoint (S i '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-rho) rho))
        (S j '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-rho) rho))) →
    (∀ i j : Fin n, i.succ = j.castSucc →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < rho → |w| < rho →
        S i (t, z) = S j (s, w) → t = 1 ∧ s = 0) →
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < rho → S i (t, z) ∈ C →
      (c i.castSucc = a ∧ t = 0) ∨ (c i.succ = b ∧ t = 1)) →
    ∃ epsilon > 0, epsilon ≤ 1 ∧
      ∀ r : Fin (n + 1) → ℝ, (∀ k, r k ∈ Ioo (0 : ℝ) epsilon) →
        ∃ B : ∀ i : Fin n,
          ajc
            (m8.trans (L i).symm).toHomeomorph.toOpenPartialHomeomorph
            (f i) (G i (c i.castSucc)) (G i (c i.succ))
            (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
            (L i (d (c i.succ))).1 (L i (d (c i.succ))).2
            (r i.castSucc) (r i.succ),
          (∀ i, (B i).akz = gamma '' Icc (c i.castSucc) (c i.succ) ∧
            (B i).akV = segment ℝ (gamma (c i.castSucc))
              (gamma (c i.castSucc) + r i.castSucc • d (c i.castSucc)) ∧
            (B i).ajW = segment ℝ (gamma (c i.succ))
              (gamma (c i.succ) + r i.succ • d (c i.succ)) ∧
            (B i).carrier ⊆ closure U ∧ (B i).carrier \ (B i).akz ⊆ U) ∧
          (∀ i j : Fin n, i.succ < j.castSucc → Disjoint (B i).carrier (B j).carrier) ∧
          (∀ i j : Fin n, i.succ = j.castSucc →
            (B i).carrier ∩ (B j).carrier = segment ℝ (gamma (c i.succ))
              (gamma (c i.succ) + r i.succ • d (c i.succ))) ∧
          ∀ i, C ∩ (B i).carrier =
            (if c i.castSucc = a then (B i).akV else ∅) ∪
              (if c i.succ = b then (B i).ajW else ∅) := by
  classical
  intro S mJ hdisjoint hadj eNw
  have hstep (i : Fin n) := hc (Fin.castSucc_lt_succ (i := i))
  have j8 (k : Fin (n + 1)) : c k ∈ Icc a b := by
    constructor
    · simpa only [fO] using hc.monotone (Fin.zero_le k)
    · simpa only [hlast] using hc.monotone (Fin.le_last k)
  have hleft (i : Fin n) := (r7 i).1 (left_mem_Icc.mpr (hstep i).le)
  have hright (i : Fin n) := (r7 i).1 (right_mem_Icc.mpr (hstep i).le)
  have as2 (i : Fin n) : ∃ s > 0,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) s,
        (t, z) ∈ (S i).source ∧ S i (t, z) ∈ closure U ∧
          (0 < z → S i (t, z) ∈ U) := by
    apply uDo hg.continuous j6 hinj (hstep i)
      (ha.trans_le (j8 i.castSucc).1) ((j8 i.succ).2.trans_lt hb) hU cW
      (L i) (G i) (hf i) (r7 i).1 (r7 i).2.1 (r7 i).2.2.2.1
      (r7 i).2.2.2.2.1 (r7 i).2.2.2.2.2 (P i)
    simpa only [Prod.eta, (L i).symm_apply_apply] using
      uCM hg j6 hinj l7 hU cW acX
        ⟨ha.trans_le (j8 i.castSucc).1, (j8 i.castSucc).2.trans_lt hb⟩
        (hd _ (j8 i.castSucc))
  choose width oT wD using as2
  obtain ⟨eta, jh, fK7⟩ := d6M width oT
  let delta := min rho eta
  have hdelta : 0 < delta := lt_min jD jh
  have hdr : delta ≤ rho := min_le_left _ _
  have hdw (i : Fin n) : delta ≤ width i := (min_le_right _ _).trans (fK7 i)
  have mo (i : Fin n) := (r7 i).2.1 (hleft i) (hright i) (hstep i)
  have aQl (i : Fin n) := h9c
    (L i).symm (G i).open_target (hf i) (mo i)
    (r7 i).2.2.2.2.2 (P i) hdelta
  choose cutoff aix aQl using aQl
  obtain ⟨epsilon, hepsilon, hle⟩ := d6M cutoff aix
  refine ⟨min epsilon 1, lt_min hepsilon zero_lt_one, min_le_right _ _, ?_⟩
  intro r hr
  have bxh (k : Fin (n + 1)) : r k ≤ 1 :=
    ((hr k).2.trans_le (min_le_right _ _)).le
  choose B hB using fun i => aQl i (r i.castSucc)
    ⟨(hr i.castSucc).1, (hr i.castSucc).2.trans_le ((min_le_left _ _).trans (hle i))⟩
    (r i.succ)
    ⟨(hr i.succ).1, (hr i.succ).2.trans_le ((min_le_left _ _).trans (hle i))⟩
  have aM4 (i : Fin n) (q : d6) :
      (B i).coordinates q = S i (m8 q) := (hB i).2.2.1 q
  have ju (i : Fin n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (B i).height t < delta := (hB i).2.2.2.1 t ht
  have o7 (i : Fin n) : (B i).carrier = S i ''
      {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ (B i).height q.1} :=
    (hB i).2.2.2.2.1
  have acR (i : Fin n) : (B i).akz = gamma '' Icc (c i.castSucc) (c i.succ) := by
    change (fun x => (L i).symm
      (m8 (m8.symm (x, f i x)))) ''
        Icc (G i (c i.castSucc)) (G i (c i.succ)) = _
    simp only [m8.apply_symm_apply]
    rw [← (r7 i).2.2.2.2.1, image_image]
    exact image_congr (fun t ht => by
      rw [← (r7 i).2.2.2.1 t ((r7 i).1 ht), (L i).symm_apply_apply])
  have ahw (i : Fin n) :
      (B i).akV = segment ℝ (gamma (c i.castSucc))
        (gamma (c i.castSucc) + r i.castSucc • d (c i.castSucc)) ∧
      (B i).ajW = segment ℝ (gamma (c i.succ))
        (gamma (c i.succ) + r i.succ • d (c i.succ)) := by
    constructor
    · rw [(hB i).2.2.2.2.2.1, ← (r7 i).2.2.2.1 _ (hleft i)]
      simp only [Prod.eta, (L i).symm_apply_apply]
    · rw [(hB i).2.2.2.2.2.2, ← (r7 i).2.2.2.1 _ (hright i)]
      simp only [Prod.eta, (L i).symm_apply_apply]
  have dAC (i : Fin n) :
      (fun z => S i (0, z)) '' Icc (0 : ℝ) ((B i).height 0) = (B i).akV ∧
      (fun z => S i (1, z)) '' Icc (0 : ℝ) ((B i).height 1) = (B i).ajW := by
    constructor
    · rw [← (B i).cGN]
      exact image_congr (fun z _ => by
        rw [aM4, m8.apply_symm_apply])
    · rw [← (B i).cyZ]
      exact image_congr (fun z _ => by
        rw [aM4, m8.apply_symm_apply])
  have fK8 (i : Fin n) :
      (B i).akV ⊆ (B i).carrier ∧ (B i).ajW ⊆ (B i).carrier := by
    rw [← (dAC i).1, ← (dAC i).2, o7]
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(0, z), ⟨by simp, hz⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(1, z), ⟨by simp, hz⟩, rfl⟩
  have hsub (i : Fin n) : (B i).carrier ⊆ S i '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-rho) rho) := by
    rw [o7]
    apply image_mono
    intro q hq
    exact ⟨hq.1, ⟨by linarith [hq.2.1], (hq.2.2.trans_lt (ju i q.1 hq.1)).trans_le hdr⟩⟩
  refine ⟨B, ?_, fun i j hij => (hdisjoint i j hij).mono (hsub i) (hsub j), ?_, ?_⟩
  · intro i
    refine ⟨acR i, (ahw i).1, (ahw i).2, ?_, ?_⟩
    · rw [o7]
      rintro _ ⟨q, hq, rfl⟩
      exact (wD i q.1 hq.1 q.2
        ⟨hq.2.1, (hq.2.2.trans_lt (ju i q.1 hq.1)).le.trans (hdw i)⟩).2.1
    · rintro p ⟨hp, aSL⟩
      rw [o7] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hqpos : 0 < q.2 := by
        by_contra hn
        have hz : q.2 = 0 := le_antisymm (le_of_not_gt hn) hq.2.1
        apply aSL
        rw [acR, ← mJ]
        exact ⟨q.1, hq.1, by rw [← hz]⟩
      exact (wD i q.1 hq.1 q.2
        ⟨hq.2.1, (hq.2.2.trans_lt (ju i q.1 hq.1)).le.trans (hdw i)⟩).2.2 hqpos
  · intro i j hij
    rw [o7, o7]
    apply jwU
    · intro q hq u hu heq
      exact hadj i j hij q.1 hq.1 u.1 hu.1 q.2 u.2
        (by rw [abs_of_nonneg hq.2.1]
            exact (hq.2.2.trans_lt (ju i q.1 hq.1)).trans_le hdr)
        (by rw [abs_of_nonneg hu.2.1]
            exact (hu.2.2.trans_lt (ju j u.1 hu.1)).trans_le hdr) heq
    · rw [d6S _ _ (by simp), (dAC i).2, (ahw i).2]
    · rw [d6S _ _ (by simp), (dAC j).1, (ahw j).1, hij]
  · intro i
    ext p
    constructor
    · rintro ⟨hpC, hp⟩
      rw [o7] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have h9d : |q.2| < rho := by
        rw [abs_of_nonneg hq.2.1]
        exact (hq.2.2.trans_lt (ju i q.1 hq.1)).trans_le hdr
      rcases eNw i q.1 hq.1 q.2 h9d hpC with ⟨hi, ht⟩ | ⟨hi, ht⟩
      · apply Or.inl
        rw [if_pos hi, ← (dAC i).1]
        exact ⟨q.2, by simpa only [mem_Icc, ht] using hq.2, by rw [← ht]⟩
      · apply Or.inr
        rw [if_pos hi, ← (dAC i).2]
        exact ⟨q.2, by simpa only [mem_Icc, ht] using hq.2, by rw [← ht]⟩
    · intro hp
      rcases hp with hp | hp
      · split_ifs at hp with hi
        · refine ⟨?_, (fK8 i).1 hp⟩
          rw [(ahw i).1, hi, segment_eq_image] at hp
          obtain ⟨z, hz, rfl⟩ := hp
          have hz' : z * r i.castSucc ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hz.1 (hr i.castSucc).1.le,
              (mul_le_mul_of_nonneg_right hz.2 (hr i.castSucc).1.le).trans
                (by simpa only [one_mul] using bxh i.castSucc)⟩
          convert (arf _ hz').1 using 1
          module
        · exact hp.elim
      · split_ifs at hp with hi
        · refine ⟨?_, (fK8 i).2 hp⟩
          rw [(ahw i).2, hi, segment_eq_image] at hp
          obtain ⟨z, hz, rfl⟩ := hp
          have hz' : z * r i.succ ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hz.1 (hr i.succ).1.le,
              (mul_le_mul_of_nonneg_right hz.2 (hr i.succ).1.le).trans
                (by simpa only [one_mul] using bxh i.succ)⟩
          convert (arf _ hz').2 using 1
          module
        · exact hp.elim
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
open PoincareMT.Topology.Surface.Euler
namespace PoincareMT
theorem lfd
    {I : Type*} [Finite I]
    (F : I → Qg d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    {S : I → Finset d6}
    (R : ∀ i, jxJ (F i) (b i) (S i))
    (i : I) (k : Fin 3) :
    ∃ q : Euler.ali
        (fun a : (i : I) × (R i).mesh.Triangle => F a.1)
        (fun a => acE (R a.1).mesh a.2),
      q.1 = F i (b i k) := by
  let M := vE.single (b i) (b i).ind
  let t : M.Triangle := ⟨Finset.univ, Finset.mem_singleton_self _⟩
  have ht : k ∈ t.1 := by simp [t]
  have aTk : ∃ (u : (R i).mesh.Triangle) (w : (R i).mesh.Vertex),
      w ∈ u.1 ∧ (R i).mesh.position w = M.position k := by
    rw [(R i).bxF]
    exact n5v M (R i).a9W t k ht
  obtain ⟨u, w, hw, hpos⟩ := aTk
  have ian : w ∈ Set.range ((R i).mesh.akA u) := by
    rw [(R i).mesh.b0h]
    exact hw
  obtain ⟨j, hj⟩ := ian
  have hpos' : (R i).mesh.position ((R i).mesh.akA u j) = b i k := by
    rw [hj, hpos]
    rfl
  refine ⟨⟨F i ((R i).mesh.position ((R i).mesh.akA u j)), ?_⟩, ?_⟩
  · exact ⟨⟨⟨i, u⟩, j⟩, rfl⟩
  · exact congrArg (F i) hpos'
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
private theorem uKp
    {A : Type*} [Fintype A] [Nontrivial A] (term : A → ℝ)
    (hpair : ∀ a b, a ≠ b → term a + term b = 0) : ∑ a, term a = 0 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  by_cases hex : ∃ c : A, c ≠ a ∧ c ≠ b
  · obtain ⟨c, hca, hcb⟩ := hex
    have ha : term a = 0 := by
      have h₁ := hpair a b hab
      have h₂ := hpair c a hca
      have h₃ := hpair c b hcb
      linarith
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x = a
    · simpa only [hx] using ha
    · have h := hpair x a hx
      linarith
  · have huniv : (Finset.univ : Finset A) = {a, b} := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_contra hc
      exact hex ⟨c, not_or.mp hc⟩
    rw [huniv, Finset.sum_pair hab]
    exact hpair a b hab
open Classical in
private theorem uKq
    {A E : Type*} [Fintype A] [Finite E] (slot : A → E) (term : A → ℝ)
    (hpair : ∀ a b, a ≠ b → slot a = slot b → term a + term b = 0) :
    (∑ a, term a) = ∑ a, if ∀ b, slot b = slot a → b = a then term a else 0 := by
  classical
  let _ := Fintype.ofFinite E
  let cut (a : A) := if ∀ b, slot b = slot a → b = a then term a else 0
  have hsum (f : A → ℝ) : (∑ a, f a) = ∑ e, ∑ a : {a // slot a = e}, f a.1 := by
    have h := (Equiv.sigmaFiberEquiv slot).sum_comp f
    change (∑ a : (e : E) × {a // slot a = e}, f a.2.1) = ∑ a, f a at h
    simpa only [Fintype.sum_sigma] using h.symm
  change (∑ a, term a) = ∑ a, cut a
  rw [hsum term, hsum cut]
  apply Finset.sum_congr rfl
  intro e _
  rcases subsingleton_or_nontrivial {a // slot a = e} with hs | hn
  · let _ := hs
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [cut]
    rw [if_pos]
    intro b hb
    exact congrArg Subtype.val (Subsingleton.elim (⟨b, hb.trans a.2⟩ : {a // slot a = e}) a)
  · let _ := hn
    have hzero : (∑ a : {a // slot a = e}, term a.1) = 0 := by
      apply uKp
      intro a b hab
      exact hpair a.1 b.1 (fun h => hab (Subtype.ext h)) (a.2.trans b.2.symm)
    rw [hzero]
    symm
    apply Finset.sum_eq_zero
    intro a _
    dsimp only [cut]
    apply if_neg
    intro ha
    obtain ⟨b, hb⟩ := exists_ne a
    exact hb (Subtype.ext (ha b.1 (b.2.trans a.2.symm)))
open Classical in
theorem uKr
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → Qg d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, Qk (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qk (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (cW : ∀ i j, i ≠ j → (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    {g : RiemannianMetric 2 d6} (D : aO g)
    (Q : ∀ i, RiemannianMetric.a5j g (awf (F i) (b i))) :
    (∑ i, ∑ k : Fin 3, a31 D (F i) (b i) (Q i) k (k + 1)) =
      ∑ p : I × Fin 3, if ∀ q : I × Fin 3,
          au9 face q.1 q.2 = au9 face p.1 p.2 → q = p then
        a31 D (F p.1) (b p.1) (Q p.1) (p.2 + 1) ((p.2 + 1) + 1)
      else 0 := by
  classical
  let _ := Fintype.ofFinite (aSA face)
  let slot (p : I × Fin 3) := au9 face p.1 p.2
  let term (p : I × Fin 3) :=
    a31 D (F p.1) (b p.1) (Q p.1) (p.2 + 1) ((p.2 + 1) + 1)
  have himage (i : I) (k : Fin 3) :
      (fun t : ℝ => F i (AffineMap.lineMap (b i (k + 1)) (b i ((k + 1) + 1)) t)) '' Icc (0 : ℝ) 1 =
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 := by
    rw [go5, fq, image_comp]
    congr 1
    unfold affineSegment
    apply image_congr
    intro t _
    simp only [adz, AffineMap.lineMap_apply_module]
    module
  have hpair (p q : I × Fin 3) (hpq : p ≠ q) (he : slot p = slot q) :
      term p + term q = 0 := by
    have hij : p.1 ≠ q.1 := by
      intro h
      apply hpq
      apply Prod.ext h
      apply Euler.gpo face F b hsource fq q.1
      simpa only [slot, h] using he
    apply n3x D (F p.1) (F q.1) (b p.1) (b q.1)
      (hF p.1) (hFi p.1) (hF q.1) (hFi q.1) (hsource p.1) (hsource q.1)
      (Q p.1) (Q q.1) (p.2 + 1) (q.2 + 1)
    · rw [himage, himage]
      exact (dkW face p.1 q.1 p.2 q.2).mp he
    · rw [← o7, ← o7]
      apply disjoint_left.mpr
      intro x hx hy
      exact (cW _ _ hij ⟨interior_subset hx, interior_subset hy⟩).2 hx
  have h := uKq slot term hpair
  have eoQ (i : I) : (∑ k : Fin 3, term (i, k)) =
      ∑ k : Fin 3, a31 D (F i) (b i) (Q i) k (k + 1) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 3))
      (fun k => a31 D (F i) (b i) (Q i) k (k + 1))
  simpa only [Fintype.sum_prod_type, eoQ, slot, term] using h
open Classical in
theorem uJu
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → Qg d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, Qk (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qk (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (cW : ∀ i j, i ≠ j → (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    {g : RiemannianMetric 2 d6} (D : aO g)
    (Q : ∀ i, RiemannianMetric.a5j g (awf (F i) (b i))) :
    (∫ x in ⋃ i, (face i).carrier, D.aF x ∂g.e6) +
      2 * (∑ p : I × Fin 3, if ∀ q : I × Fin 3,
          au9 face q.1 q.2 = au9 face p.1 p.2 → q = p then
        a31 D (F p.1) (b p.1) (Q p.1) (p.2 + 1) ((p.2 + 1) + 1)
        else 0) +
      2 * (∑ i, ∑ k : Fin 3, (Real.pi - au8 g (F i) (b i) k)) =
      4 * Real.pi * Fintype.card I := by
  classical
  have hcompact : Qi (⋃ i, (face i).carrier) :=
    isCompact_iUnion (fun i => (face i).fF9)
  have hdisjoint : Pairwise (fun i j => AEDisjoint g.e6
      (face i).carrier (face j).carrier) := fun i j hij =>
    measure_mono_null (cW i j hij) ((face i).kRc g)
  have hint : (∑ i, ∫ x in F i '' convexHull ℝ (range (b i)),
      D.aF x ∂g.e6) =
      ∫ x in ⋃ i, (face i).carrier, D.aF x ∂g.e6 := by
    have h := integral_iUnion_ae
      (fun i => (face i).fF9.measurableSet.nullMeasurableSet)
      hdisjoint (D.ayr.continuousOn.integrableOn_compact hcompact)
    simpa only [tsum_fintype, o7] using h.symm
  have hsum : (∑ i,
      ((∫ x in F i '' convexHull ℝ (range (b i)), D.aF x ∂g.e6) +
        2 * (∑ k : Fin 3, a31 D (F i) (b i) (Q i) k (k + 1)) +
        2 * (∑ k : Fin 3, (Real.pi - au8 g (F i) (b i) k)))) =
      ∑ _i : I, 4 * Real.pi :=
    Finset.sum_congr rfl (fun i _ =>
      n2G D (F i) (b i) (hF i) (hFi i) (hsource i) (Q i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  rw [hint, uKr face F b hF hFi hsource
    o7 fq cW D Q] at hsum
  nlinarith
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
theorem oGw
    {alpha beta sigma : ℝ → d6} (hs : Qj sigma)
    {A B T r0 r1 : ℝ} (hA : 0 < A) (hB : 0 < B) (hT : 0 < T)
    (hr0 : r0 ≤ min A T / 3) (hr1 : r1 ≤ min B T / 3)
    (j6 : alpha A = beta 0)
    (hab : ∀ x ∈ Icc 0 A, ∀ y ∈ Icc 0 B,
      alpha x = beta y → x = A ∧ y = 0)
    (has : ∀ x ∈ Icc 0 A, ∀ y ∈ Icc 0 T,
      alpha x = sigma y → x = 0 ∧ y = 0)
    (hbs : ∀ x ∈ Icc 0 B, ∀ y ∈ Icc 0 T,
      beta x = sigma y → x = B ∧ y = T)
    {U D0 D1 : Set d6}
    (cW : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B ∪ sigma '' Icc 0 T)
    (hD0 : Qi D0) (hD1 : Qi D1)
    (cQX : D0 ∩ frontier U ⊆ alpha '' Icc 0 r0 ∪ sigma '' Icc 0 r0)
    (cQY : D1 ∩ frontier U ⊆
      (fun s => beta (B - s)) '' Icc 0 r1 ∪
      (fun s => sigma (T - s)) '' Icc 0 r1) :
    Disjoint D0 (beta '' Icc 0 B) ∧ Disjoint D1 (alpha '' Icc 0 A) ∧
      IsOpen (D0 ∪ D1 ∪ sigma '' Icc 0 T)ᶜ ∧
      alpha A ∈ (D0 ∪ D1 ∪ sigma '' Icc 0 T)ᶜ := by
  have gv2 : r0 < A := by
    have := hr0.trans (div_le_div_of_nonneg_right (min_le_left A T) (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  have uKW : r0 < T := by
    have := hr0.trans (div_le_div_of_nonneg_right (min_le_right A T) (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  have oGC : r1 < B := by
    have := hr1.trans (div_le_div_of_nonneg_right (min_le_left B T) (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  have hr1T : r1 < T := by
    have := hr1.trans (div_le_div_of_nonneg_right (min_le_right B T) (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  have cHy : Disjoint D0 (beta '' Icc 0 B) := by
    apply disjoint_left.mpr
    rintro _ hp ⟨y, hy, rfl⟩
    have hyf : beta y ∈ frontier U := cW ▸ Or.inl (Or.inr ⟨y, hy, rfl⟩)
    rcases cQX ⟨hp, hyf⟩ with h | h
    · obtain ⟨x, hx, he⟩ := h
      have := (hab x ⟨hx.1, hx.2.trans gv2.le⟩ y hy he).1
      linarith [hx.2]
    · obtain ⟨x, hx, he⟩ := h
      have := (hbs y hy x ⟨hx.1, hx.2.trans uKW.le⟩ he.symm).2
      linarith [hx.2]
  have czM : Disjoint D1 (alpha '' Icc 0 A) := by
    apply disjoint_left.mpr
    rintro _ hp ⟨x, hx, rfl⟩
    have hxf : alpha x ∈ frontier U := cW ▸ Or.inl (Or.inl ⟨x, hx, rfl⟩)
    rcases cQY ⟨hp, hxf⟩ with h | h
    · obtain ⟨s, hs, he⟩ := h
      have hBs : B - s ∈ Icc (0 : ℝ) B := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have := (hab x hx (B - s) hBs he.symm).2
      linarith [hs.2]
    · obtain ⟨s, hs, he⟩ := h
      have hTs : T - s ∈ Icc (0 : ℝ) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have := (has x hx (T - s) hTs he.symm).2
      linarith [hs.2]
  refine ⟨cHy, czM,
    ((hD0.union hD1).union (isCompact_Icc.image hs)).isClosed.isOpen_compl, ?_⟩
  rintro ((hp | hp) | hp)
  · exact disjoint_left.mp cHy hp ⟨0, ⟨le_rfl, hB.le⟩, j6.symm⟩
  · exact disjoint_left.mp czM hp ⟨A, ⟨hA.le, le_rfl⟩, rfl⟩
  · obtain ⟨s, hs, he⟩ := hp
    exact hA.ne' (has A ⟨hA.le, le_rfl⟩ s hs he.symm).1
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
abbrev dm2
    (F : Bool × Bool → Qg (ℝ × ℝ) d6)
    (r : ℝ) (positive : Bool) : Set d6 :=
  ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
    F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
structure bFA (gamma : Bool → ℝ → d6)
    (sigma : ℝ → d6) (T : Bool → ℝ) (S : ℝ)
    (U : Set d6) where
  chart : Bool → Qg (ℝ × ℝ) d6
  radius : Bool → ℝ
  cap : Bool → Bool × Bool → Qg (ℝ × ℝ) d6
  neighborhood : Bool → Set d6
  positive : Bool → Bool
  radius_pos : ∀ e, 0 < radius e
  cHP : ∀ e, radius e ≤ min (T e) S / 3
  lfA : ∀ e, (0 : ℝ × ℝ) ∈ (chart e).source
  base : ∀ e : Bool, chart e 0 = gamma e (if e then T e else 0)
  smooth : ∀ e, Qq ℝ ∞ (chart e) (chart e).source
  yF : ∀ e, Qq ℝ ∞ (chart e).symm (chart e).target
  c0e : ∀ (e : Bool) (s : ℝ), chart e (s, 0) = gamma e (if e then T e - s else s)
  c0f : ∀ (e : Bool) (s : ℝ), chart e (0, s) = sigma (if e then S - s else s)
  d7g : ∀ (e : Bool) (i : Bool × Bool), ∀ s ∈ Icc (0 : ℝ) (radius e),
    aey 0 i (s, 0) ∈ (chart e).source ∧
      aey 0 i (0, s) ∈ (chart e).source
  iau : ∀ e, ∀ q ∈ (chart e).source, chart e q ∈ frontier U ↔
    (q.1 = 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.2 = 0)
  lfB : ∀ e, ∀ q ∈ (chart e).source, chart e q ∈ closure U ↔
    if positive e then 0 ≤ q.1 ∧ 0 ≤ q.2 else q.1 ≤ 0 ∨ q.2 ≤ 0
  erR : ∀ e i,
    {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ radius e} ⊆ (cap e i).source
  lfC : ∀ e i, (cap e i).target ⊆ (chart e).target
  erS : ∀ e i, Qq ℝ ∞ (cap e i) (cap e i).source
  cHO : ∀ e i, Qq ℝ ∞ (cap e i).symm (cap e i).target
  dQv : ∀ e i, ∀ s ∈ Icc (0 : ℝ) (radius e),
    cap e i (s, 0) = chart e (aey 0 i (s, 0))
  dQw : ∀ e i, ∀ s ∈ Icc (0 : ℝ) (radius e),
    cap e i (0, s) = chart e (aey 0 i (0, s))
  erT : ∀ e i (t : ℝ), cap e i ((1 - t) * radius e, t * radius e) =
    (1 - t) • cap e i (radius e, 0) + t • cap e i (0, radius e)
  erU : ∀ e i,
    cap e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ radius e} ⊆
      chart e '' ((chart e).source ∩ (aey 0 i) ''
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2})
  iaH : ∀ e i,
    (cap e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ radius e}) ∩
      chart e '' ((chart e).source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
        chart e '' ((aey 0 i) ''
          ((Icc (0 : ℝ) (radius e) ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) (radius e))))
  a5x : ∀ e, IsOpen (neighborhood e)
  aKG : ∀ e : Bool, gamma e (if e then T e else 0) ∈ neighborhood e
  compact : ∀ e, Qi (dm2 (cap e) (radius e) (positive e))
  occupied : ∀ e, dm2 (cap e) (radius e) (positive e) ⊆ closure U
  gv1 : ∀ e, neighborhood e ∩ closure U ⊆
    dm2 (cap e) (radius e) (positive e)
  b5F : ∀ e : Bool,
    dm2 (cap e) (radius e) (positive e) ∩ frontier U =
      (fun s => gamma e (if e then T e - s else s)) '' Icc 0 (radius e) ∪
        (fun s => sigma (if e then S - s else s)) '' Icc 0 (radius e)
  separated : Disjoint
    (dm2 (cap false) (radius false) (positive false))
    (dm2 (cap true) (radius true) (positive true))
namespace bFA
abbrev carrier {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
    {T : Bool → ℝ} {S : ℝ} {U : Set d6}
    (C : bFA gamma sigma T S U) (e : Bool) : Set d6 :=
  dm2 (C.cap e) (C.radius e) (C.positive e)
end bFA
theorem uKU
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T : Bool → ℝ) {S : ℝ} (hg : ∀ e, Qp ℝ ∞ (gamma e))
    (hs : Qp ℝ ∞ sigma) (hT : ∀ e, 0 < T e) (hS : 0 < S)
    (hinj : ∀ e, InjOn (gamma e) (Icc 0 (T e))) (hsi : InjOn sigma (Icc 0 S))
    (hstart : sigma 0 = gamma false 0) (j6 : sigma S = gamma true (T true))
    (hab : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 (T true),
      gamma false x = gamma true y → x = T false ∧ y = 0)
    (bAl : LinearIndependent ℝ
      (![deriv (gamma false) 0, deriv sigma 0] : Fin 2 → d6))
    (bAk : LinearIndependent ℝ
      (![-deriv (gamma true) (T true), -deriv sigma S] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U) : Nonempty (bFA gamma sigma T S U) := by
  classical
  obtain ⟨H, r, F, W, positive, z4, hsep⟩ := uKV
    (hg false) (hg true) hs (hT false) (hT true) hS (hinj false) (hinj true) hsi
    hstart j6 hab bAl bAk hU hV hUV cW hfV
  choose hr aSD hzero hbase hH hHi mJ aEv cQ hf hc bhc
    hW hpW hcompact hsub hcover kS using z4
  refine ⟨{
    chart := H
    radius := r
    cap := F
    neighborhood := W
    positive := positive
    radius_pos := hr
    cHP := ?_
    lfA := hzero
    base := ?_
    smooth := hH
    yF := hHi
    c0e := ?_
    c0f := aEv
    d7g := cQ
    iau := hf
    lfB := hc
    erR := fun e i => (bhc e i).1
    lfC := fun e i => (bhc e i).2.1
    erS := fun e i => (bhc e i).2.2.1
    cHO := fun e i => (bhc e i).2.2.2.1
    dQv := fun e i => (bhc e i).2.2.2.2.1
    dQw := fun e i => (bhc e i).2.2.2.2.2.1
    erT := fun e i => (bhc e i).2.2.2.2.2.2.1
    erU := fun e i => (bhc e i).2.2.2.2.2.2.2.1
    iaH := fun e i => (bhc e i).2.2.2.2.2.2.2.2
    a5x := hW
    aKG := ?_
    compact := hcompact
    occupied := hsub
    gv1 := hcover
    b5F := ?_
    separated := hsep }⟩
  · intro e
    cases e <;> exact aSD _
  · intro e
    cases e <;> exact hbase _
  · intro e s
    cases e <;> exact mJ _ s
  · intro e
    cases e <;> exact hpW _
  · intro e
    cases e <;> exact kS _
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.avb
open aqW
theorem t3Y
    {M : Type*} [Qb M] [Qc lQ M]
    [Qd (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : Ql (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e x))
    (hemb : Topology.IsEmbedding e) (compact : Qi (univ : Set M))
    (E0 : ℝ) (hE0 : 0 ≤ E0) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      ∀ (U : Set aW) (X : atO e U), IsOpen U →
        czI g X → ∀ (x : aW) (r R : ℝ),
          0 < r → r ≤ R → closedBall x R ⊆ U →
          (∫ z in closedBall x R, axJ g e X.value X.derivative z) ≤ E0 →
          (∫ z in closedBall x r, axJ g e X.value X.derivative z) ≤
            (∫ z in closedBall x R, axJ g e X.value X.derivative z) *
              (r / R) ^ a := by
  obtain ⟨K, hK, hbound⟩ :=
    oog g e he hinj hemb compact E0 hE0
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨K⁻¹, inv_pos.mpr hKpos, (inv_le_one₀ hKpos).mpr hK, ?_⟩
  intro U X hU hmin x r R hr hrR hRU ajC
  have hR : 0 < R := hr.trans_le hrR
  rcases hrR.eq_or_lt with rfl | hrR
  · simp only [div_self hr.ne', Real.one_rpow, mul_one, le_refl]
  let E := fun s => ∫ z in closedBall x s, axJ g e X.value X.derivative z
  have hE : AbsolutelyContinuousOnInterval E r R :=
    (X.k3P g he hinj hemb compact x hR hRU).1.mono (by
      rw [uIcc_of_le hrR.le, uIcc_of_le hR.le]
      exact Icc_subset_Icc hr.le le_rfl)
  exact k3X hr hrR.le hKpos hE
    (hbound U X hU hmin x r R hr hrR hRU ajC)
theorem k4S (p : ℂ) (s : ℝ) (z : aW) :
    aoX p (s • EuclideanSpace.basisFun (Fin 2) ℝ 0 + z) =
      aoX (p * Complex.exp (Complex.I * s)) z := by
  unfold aoX atB.awh
  congr 1
  rw [map_add, map_smul]
  have hb : Complex.orthonormalBasisOneI.repr.symm
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  rw [hb, Complex.real_smul, mul_one, mul_add, Complex.exp_add]
  ring
theorem t3Z {M : Type*} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (F : awE e γ) (p : ℂ) (s : ℝ) (z : aW) (i : Fin 2) :
    aW7 F p i (s • EuclideanSpace.basisFun (Fin 2) ℝ 0 + z) =
      aW7 F (p * Complex.exp (Complex.I * s)) i z := by
  have d6f : (fun w => aoX p
      (s • EuclideanSpace.basisFun (Fin 2) ℝ 0 + w)) =
        aoX (p * Complex.exp (Complex.I * s)) :=
    funext (k4S p s)
  have aYO : fderiv ℝ (aoX p)
      (s • EuclideanSpace.basisFun (Fin 2) ℝ 0 + z) =
        fderiv ℝ (aoX (p * Complex.exp (Complex.I * s))) z := by
    have hd := ((bWn p).differentiable (by simp)
      (s • EuclideanSpace.basisFun (Fin 2) ℝ 0 + z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_add (s • EuclideanSpace.basisFun (Fin 2) ℝ 0))
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, d6f] using hd.fderiv.symm
  ext j
  simp only [aW7, k4S, aYO]
theorem t30 {M : Type*} [Qb M]
    [Qc lQ M] [Qd (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → Qa ℝ (Fin N)}
    (he : Ql (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ q, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e q))
    (hemb : Topology.IsEmbedding e) (compact : Qi (univ : Set M))
    {γ : q9 → M} (hγ : Qj γ)
    (hsmooth : Ql (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (γ ∘ al7))
    (l7 : ∀ t, jV (n := 3) (γ ∘ al7) t ≠ 0)
    (F : awE e γ) (hmin : F.cQj g) {p0 : ℂ} (hp0 : ‖p0‖ = 1) :
    ∃ R a η B : ℝ, 0 < R ∧ 0 < a ∧ a ≤ 1 ∧ 0 < η ∧ 0 ≤ B ∧
      ∀ {p : ℂ}, ‖p‖ = 1 → dist p p0 < η → ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        axJ g e (fun z => F.value (aoX p z))
          (aW7 F p) z) ≤ B * r ^ a := by
  obtain ⟨R0, K, η, hR0, hK, hη, hrad⟩ :=
    t31 g he hinj hemb compact hγ hsmooth
      l7 F hmin hp0
  obtain ⟨R1, hR1, yQ⟩ := fJG
  let R := min R0 R1
  have hR : 0 < R := lt_min hR0 hR1
  have cHt : R ≤ R0 := min_le_left _ _
  have fJH : R ≤ R1 := min_le_right _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hE0 : 0 ≤ F.energy g := integral_nonneg fun z =>
    fdO g e F.value (fun i z => F.derivative i z) z
  refine ⟨R, K⁻¹, η, F.energy g / R ^ K⁻¹, hR, inv_pos.mpr hKpos,
    (inv_le_one₀ hKpos).mpr hK, hη, div_nonneg hE0 (Real.rpow_nonneg hR.le _), ?_⟩
  intro p hp iJ r hr hrR
  let E := fun s => ∫ z in closedBall (0 : aW) s ∩ {z | 0 ≤ z 1},
    axJ g e (fun z => F.value (aoX p z))
      (aW7 F p) z
  obtain ⟨_hEi, hAC, hineq⟩ := hrad hp iJ
  have avF : E r ≤ E R * (r / R) ^ K⁻¹ := by
    rcases hrR.eq_or_lt with rfl | hrR
    · simp only [div_self hr.ne', Real.one_rpow, mul_one, le_refl]
    apply k3X hr hrR.le hKpos
    · exact hAC.mono (by
        rw [uIcc_of_le hrR.le, uIcc_of_le hR0.le]
        exact Icc_subset_Icc hr.le cHt)
    · exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl cHt)
        (hineq r hr (hrR.trans_le cHt))
  obtain ⟨hleft, hcap, _⟩ := yQ p hp
  have ajC : E R ≤ F.energy g :=
    k4T g he hinj hemb compact F hp
      ((isCompact_closedBall (0 : aW) R).inter_right
        (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous))
      (fun z hz => hleft z (closedBall_subset_closedBall fJH hz.1))
      (by
        rintro _ ⟨z, hz, rfl⟩
        exact hcap ⟨closedBall_subset_closedBall fJH hz.1, hz.2⟩)
  calc
    E r ≤ E R * (r / R) ^ K⁻¹ := avF
    _ ≤ F.energy g * (r / R) ^ K⁻¹ :=
      mul_le_mul_of_nonneg_right ajC (Real.rpow_nonneg (div_nonneg hr.le hR.le) _)
    _ = F.energy g / R ^ K⁻¹ * r ^ K⁻¹ := by
      rw [Real.div_rpow hr.le hR.le]
      ring
theorem t32 {M : Type*} [Qb M]
    [Qc lQ M] [Qd (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → Qa ℝ (Fin N)}
    {γ : q9 → M} (F : awE e γ) (p : ℂ) (s r : ℝ) :
    (∫ z in closedBall (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) r ∩ {z | 0 ≤ z 1},
      axJ g e (fun z => F.value (aoX p z))
        (aW7 F p) z) =
      ∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
        axJ g e
          (fun z => F.value (aoX (p * Complex.exp (Complex.I * s)) z))
          (aW7 F (p * Complex.exp (Complex.I * s))) z := by
  let x := s • EuclideanSpace.basisFun (Fin 2) ℝ 0
  let en := axJ g e
    (fun z => F.value (aoX p z)) (aW7 F p)
  have hpre : (fun z : aW => x + z) ⁻¹'
      (closedBall x r ∩ {z | 0 ≤ z 1}) =
        closedBall (0 : aW) r ∩ {z | 0 ≤ z 1} := by
    ext z
    simp [x, dist_eq_norm, EuclideanSpace.basisFun_apply]
  have apo := (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (Homeomorph.addLeft x).measurableEmbedding en
    (closedBall x r ∩ {z | 0 ≤ z 1})
  rw [hpre] at apo
  rw [← apo]
  apply setIntegral_congr_fun
    (measurableSet_closedBall.inter
      (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet)
  intro z _
  simp only [en, x, axJ, k4S,
    t3Z]
theorem t33 {M : Type*} [Qb M]
    [Qc lQ M] [Qd (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (q : aW → M) (D : Fin 2 → aW → Qa ℝ (Fin N))
    (z : aW) :
    axJ g e
      (fun w => if 0 ≤ w 1 then q w else q (akb w))
      (fun i w => if 0 ≤ w 1 then D i w else
        (if i = 0 then (1 : ℝ) else -1) • D i (akb w)) z =
      if 0 ≤ z 1 then axJ g e q D z
      else axJ g e q D (akb z) := by
  by_cases hz : 0 ≤ z 1
  · simp only [axJ, hz, if_true]
  · simp [axJ, hz, Fin.sum_univ_two]
private theorem t34 (f : aW → ℝ) (z : aW) :
    (if 0 ≤ (akb z) 1 then f (akb z)
      else f (akb (akb z))) =
        if 0 ≤ z 1 then f z else f (akb z) := by
  rw [(b5t _).2, d6e]
  rcases lt_trichotomy (z 1) 0 with hz | hz | hz
  · simp [hz.le, hz.not_ge]
  · have heq : akb z = z := by
      ext i
      fin_cases i
      · exact (b5t z).1
      · change akb z 1 = z 1
        rw [(b5t z).2, hz, neg_zero]
    simp [hz, heq]
  · simp [hz.le, not_le_of_gt hz]
private theorem t35 {f : aW → ℝ} {r : ℝ}
    (hf : IntegrableOn f (closedBall (0 : aW) r))
    (hnonneg : ∀ z, 0 ≤ f z)
    (heven : ∀ z, f (akb z) = f z) :
    (∫ z in closedBall (0 : aW) r, f z) ≤
      2 * ∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}, f z := by
  let H : Set aW := {z | 0 ≤ z 1}
  let u := H.indicator f
  have hH : Qr H :=
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hu : IntegrableOn u (closedBall (0 : aW) r) := hf.indicator hH
  have hpre : akb ⁻¹' closedBall (0 : aW) r =
      closedBall (0 : aW) r := by
    ext z
    simp only [mem_preimage, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
  have hmu := akb.measurePreserving.restrict_preimage_emb
    akb.toHomeomorph.measurableEmbedding (closedBall (0 : aW) r)
  rw [hpre] at hmu
  have hv := hmu.integrable_comp_of_integrable hu
  have hbound : ∀ z, f z ≤ u z + u (akb z) := by
    intro z
    change f z ≤ H.indicator f z + H.indicator f (akb z)
    by_cases hz : 0 ≤ z 1
    · rw [indicator_of_mem (show z ∈ H from hz)]
      exact le_add_of_nonneg_right (indicator_nonneg (fun w _ => hnonneg w) _)
    · have href : akb z ∈ H := by
        change 0 ≤ (akb z) 1
        rw [(b5t _).2]
        exact neg_nonneg.mpr (le_of_not_ge hz)
      rw [indicator_of_notMem (show z ∉ H from hz), indicator_of_mem href, heven, zero_add]
  have hi := integral_mono_ae hf (hu.add hv) (ae_of_all _ hbound)
  have aap := hmu.integral_comp akb.toHomeomorph.measurableEmbedding u
  change (∫ z in closedBall (0 : aW) r, f z) ≤
    ∫ z in closedBall (0 : aW) r, u z + (u ∘ akb) z at hi
  rw [integral_add hu hv] at hi
  simp only [Function.comp_def] at hi
  rw [aap] at hi
  simpa only [u, integral_indicator hH, Measure.restrict_restrict hH,
    inter_comm H, two_mul] using hi
private theorem t36 (s : ℝ) :
    ‖s • EuclideanSpace.basisFun (Fin 2) ℝ 0‖ = |s| := by
  rw [norm_smul, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one, Real.norm_eq_abs]
private theorem t37 (x : aW) :
    dist x (x 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0) = |x 1| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, EuclideanSpace.basisFun_apply, Real.sqrt_sq_eq_abs]
private theorem t38 (s : ℝ) :
    akb (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      s • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  ext i
  fin_cases i
  · exact (b5t _).1
  · change akb (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 = _
    simp [(b5t _).2, EuclideanSpace.basisFun_apply]
private theorem t39 {f : aW → ℝ} {s r : ℝ}
    (hf : IntegrableOn f (closedBall (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) r))
    (hnonneg : ∀ z, 0 ≤ f z)
    (heven : ∀ z, f (akb z) = f z) :
    (∫ z in closedBall (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) r, f z) ≤
      2 * ∫ z in closedBall (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) r ∩ {z | 0 ≤ z 1},
        f z := by
  let x := s • EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hpre : (fun z : aW => x + z) ⁻¹' closedBall x r =
      closedBall (0 : aW) r := by ext z; simp [dist_eq_norm]
  have t4a : (fun z : aW => x + z) ⁻¹'
      (closedBall x r ∩ {z | 0 ≤ z 1}) =
        closedBall (0 : aW) r ∩ {z | 0 ≤ z 1} := by
    ext z
    simp [x, dist_eq_norm, EuclideanSpace.basisFun_apply]
  have hmu := (measurePreserving_add_left volume x).restrict_preimage_emb
    (Homeomorph.addLeft x).measurableEmbedding (closedBall x r)
  rw [hpre] at hmu
  have hb := t35 (hmu.integrable_comp_of_integrable hf)
    (fun z => hnonneg (x + z)) (fun z => by
      change f (x + akb z) = f (x + z)
      calc
        _ = f (akb (x + z)) := by rw [map_add, t38]
        _ = _ := heven _)
  have apo := hmu.integral_comp (Homeomorph.addLeft x).measurableEmbedding f
  have oqh := (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (Homeomorph.addLeft x).measurableEmbedding f (closedBall x r ∩ {z | 0 ≤ z 1})
  rw [t4a] at oqh
  simpa only [Function.comp_def, apo, oqh] using hb
private theorem t4b {f : aW → ℝ}
    (heven : ∀ z, f (akb z) = f z) (x : aW) (r : ℝ) :
    (∫ z in closedBall (akb x) r, f z) =
      ∫ z in closedBall x r, f z := by
  have hpre : akb ⁻¹' closedBall x r =
      closedBall (akb x) r := by
    ext z
    simp only [mem_preimage, mem_closedBall]
    have hd := akb.dist_map z (akb x)
    rw [d6e] at hd
    exact iff_of_eq (congrArg (fun d => d ≤ r) hd)
  have h := akb.measurePreserving.setIntegral_preimage_emb
    akb.toHomeomorph.measurableEmbedding f (closedBall x r)
  simpa only [hpre, heven] using h
theorem t4c
    {f : aW → ℝ} {R a b B : ℝ} (_hR : 0 < R) (hR1 : R ≤ 1)
    (hb1 : b ≤ 1) (hB : 0 ≤ B)
    (hf : IntegrableOn f (closedBall (0 : aW) (4 * R)))
    (hnonneg : ∀ z, 0 ≤ f z)
    (heven : ∀ z, f (akb z) = f z)
    (fq : ∀ s : ℝ, |s| ≤ R / 2 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 3 * R →
      (∫ z in closedBall (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) ρ ∩ {z | 0 ≤ z 1},
        f z) ≤ B * ρ ^ b)
    (hlocal : ∀ x ∈ closedBall (0 : aW) (R / 2), 0 < x 1 →
      ∀ r T : ℝ, 0 < r → r ≤ T → T < x 1 →
      (∫ z in closedBall x r, f z) ≤
        (∫ z in closedBall x T, f z) * (r / T) ^ a) :
    ∀ x ∈ closedBall (0 : aW) (R / 2), ∀ r : ℝ, 0 < r → r ≤ R / 2 →
      (∫ z in closedBall x r, f z) ≤ (6 * B) * r ^ min a b := by
  have h3 : (3 : ℝ) ^ b ≤ 3 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hb1
  have j4 : ∀ x ∈ closedBall (0 : aW) (R / 2), 0 ≤ x 1 →
      ∀ r : ℝ, 0 < r → r ≤ R / 2 →
      (∫ z in closedBall x r, f z) ≤ (6 * B) * r ^ min a b := by
    intro x hx hxpos r hr hrR
    have hxnorm : ‖x‖ ≤ R / 2 := mem_closedBall_zero_iff.mp hx
    have jU (i : Fin 2) : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hx0 : |x 0| ≤ R / 2 := (jU 0).trans hxnorm
    have hx1 : x 1 ≤ R / 2 :=
      (le_abs_self _).trans ((jU 1).trans hxnorm)
    let q := x 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0
    have hdist : dist x q = x 1 := by rw [t37, abs_of_nonneg hxpos]
    have aPA (t : ℝ) (ht : t ≤ 3 * R) : closedBall q t ⊆ closedBall 0 (4 * R) :=
      closedBall_subset_closedBall' (by
        rw [dist_zero_right, t36]
        linarith)
    have hfi (t : ℝ) (ht : t ≤ 3 * R) : IntegrableOn f (closedBall q t) :=
      hf.mono_set (aPA t ht)
    have hr1 : r ≤ 1 := by linarith
    by_cases iJ : x 1 ≤ 2 * r
    · have hcover : closedBall x r ⊆ closedBall q (3 * r) :=
        closedBall_subset_closedBall' (by rw [hdist]; linarith)
      have h3r : 3 * r ≤ 3 * R := by linarith
      have hpow : r ^ b ≤ r ^ min a b :=
        Real.rpow_le_rpow_of_exponent_ge hr hr1 (min_le_right _ _)
      calc
        _ ≤ ∫ z in closedBall q (3 * r), f z :=
          setIntegral_mono_set (hfi _ h3r) (ae_of_all _ hnonneg)
            (ae_of_all _ fun _ hz => hcover hz)
        _ ≤ 2 * ∫ z in closedBall q (3 * r) ∩ {z | 0 ≤ z 1}, f z :=
          t39 (hfi _ h3r) hnonneg heven
        _ ≤ 2 * (B * (3 * r) ^ b) :=
          mul_le_mul_of_nonneg_left (fq _ hx0 _ (by positivity) h3r) (by norm_num)
        _ ≤ (6 * B) * r ^ min a b := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le]
          have hp := mul_le_mul h3 hpow (Real.rpow_nonneg hr.le _) (by norm_num)
          have hb := mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB)
          nlinarith only [hb]
    · have acH : 2 * r < x 1 := lt_of_not_ge iJ
      let T := x 1 / 2
      have hT : 0 < T := by dsimp only [T]; linarith
      have hrT : r ≤ T := by dsimp only [T]; linarith
      have hT1 : T ≤ 1 := by dsimp only [T]; linarith
      have aFN : T < x 1 := by dsimp only [T]; linarith
      have h3T : 3 * T ≤ 3 * R := by dsimp only [T]; linarith
      have hcover : closedBall x T ⊆ closedBall q (3 * T) ∩ {z | 0 ≤ z 1} := by
        intro z hz
        refine ⟨closedBall_subset_closedBall'
          (show T + dist x q ≤ 3 * T by rw [hdist]; dsimp only [T]; linarith) hz, ?_⟩
        have hd : |z 1 - x 1| ≤ T := by
          have hc : |z 1 - x 1| ≤ ‖z - x‖ := by
            simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) 1
          exact hc.trans (mem_closedBall.mp hz)
        have hl := (abs_le.mp hd).1
        change 0 ≤ z 1
        dsimp only [T] at hl
        linarith
      have o9 : (∫ z in closedBall x T, f z) ≤ (3 * B) * T ^ min a b := by
        calc
          _ ≤ ∫ z in closedBall q (3 * T) ∩ {z | 0 ≤ z 1}, f z :=
            setIntegral_mono_set ((hfi _ h3T).mono_set inter_subset_left)
              (ae_of_all _ hnonneg) (ae_of_all _ fun _ hz => hcover hz)
          _ ≤ B * (3 * T) ^ b := fq _ hx0 _ (by positivity) h3T
          _ ≤ _ := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hT.le]
            have hp := mul_le_mul h3
              (Real.rpow_le_rpow_of_exponent_ge hT hT1 (min_le_right a b))
              (Real.rpow_nonneg hT.le _) (by norm_num)
            have hb := mul_le_mul_of_nonneg_left hp hB
            nlinarith only [hb]
      have hratio : (r / T) ^ a ≤ (r / T) ^ min a b :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hr hT)
          ((div_le_one hT).mpr hrT) (min_le_left _ _)
      calc
        _ ≤ (∫ z in closedBall x T, f z) * (r / T) ^ a :=
          hlocal x hx (by linarith) r T hr hrT aFN
        _ ≤ (∫ z in closedBall x T, f z) * (r / T) ^ min a b :=
          mul_le_mul_of_nonneg_left hratio (integral_nonneg hnonneg)
        _ ≤ ((3 * B) * T ^ min a b) * (r / T) ^ min a b :=
          mul_le_mul_of_nonneg_right o9 (Real.rpow_nonneg (div_nonneg hr.le hT.le) _)
        _ = (3 * B) * r ^ min a b := by
          rw [Real.div_rpow hr.le hT.le]
          have hp : T ^ min a b ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
          field_simp
        _ ≤ (6 * B) * r ^ min a b :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hB]) (Real.rpow_nonneg hr.le _)
  intro x hx r hr hrR
  by_cases hxpos : 0 ≤ x 1
  · exact j4 x hx hxpos r hr hrR
  · rw [← t4b heven x r]
    apply j4 (akb x)
    · simpa only [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map] using hx
    · rw [(b5t _).2]
      exact neg_nonneg.mpr (le_of_not_ge hxpos)
    · exact hr
    · exact hrR
theorem op3
    {M : Type*} [Qb M] [Qc lQ M]
    [Qd (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → Qa ℝ (Fin N)}
    (he : Ql (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e x))
    (hemb : Topology.IsEmbedding e) (compact : Qi (univ : Set M))
    {γ : q9 → M} (hγ : Qj γ)
    (hsmooth : Ql (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (γ ∘ al7))
    (l7 : ∀ t, jV (n := 3) (γ ∘ al7) t ≠ 0)
    (F : awE e γ) (hmin : F.cQj g) {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ Q R α B : ℝ, 0 < R ∧ R < Q ∧ 0 < α ∧ α ≤ 1 ∧ 0 ≤ B ∧
      ∃ X : atO e (ball (0 : aW) Q),
        (∀ z, X.value z = if 0 ≤ z 1 then F.value (aoX p z)
          else F.value (aoX p (akb z))) ∧
        (∀ i z, X.derivative i z = if 0 ≤ z 1 then aW7 F p i z else
          (if i = 0 then (1 : ℝ) else -1) •
            aW7 F p i (akb z)) ∧
        ∀ x ∈ closedBall (0 : aW) (R / 2), ∀ r : ℝ, 0 < r → r ≤ R / 2 →
          (∫ z in closedBall x r, axJ g e X.value X.derivative z) ≤
            B * r ^ α := by
  obtain ⟨R0, b, η, B, hR0, hb, hb1, hη, hB, fq⟩ :=
    t30 g he hinj hemb compact hγ hsmooth l7 F hmin hp
  obtain ⟨Rinv, bOY, apj⟩ := fJG
  obtain ⟨Q, hQ, bs3, X, Y, hXv, hXd, hYv, hYd, jtx⟩ :=
    t4d g he hinj hemb compact hγ F hmin hp bOY
  have hE0 : 0 ≤ F.energy g := integral_nonneg fun z =>
    fdO g e F.value (fun i z => F.derivative i z) z
  obtain ⟨a, ha, ha1, hinterior⟩ :=
    t3Y g e he hinj hemb compact (F.energy g) hE0
  have hc : Continuous (fun s : ℝ => p * Complex.exp (Complex.I * s)) := by fun_prop
  obtain ⟨δ, hδ, lZ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) η hη
  let R := min 1 (min (Q / 8) (min (R0 / 4) δ))
  have hR : 0 < R := lt_min zero_lt_one
    (lt_min (by positivity) (lt_min (by positivity) hδ))
  have hR1 : R ≤ 1 := min_le_left _ _
  have hRQ : R ≤ Q / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have cHt : R ≤ R0 / 4 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hRδ : R ≤ δ := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hcompact : closedBall (0 : aW) (4 * R) ⊆ ball 0 Q :=
    closedBall_subset_ball (by linarith)
  let f := axJ g e X.value X.derivative
  let original := axJ g e
    (fun z => F.value (aoX p z)) (aW7 F p)
  have hfeq (z : aW) : f z =
      if 0 ≤ z 1 then original z else original (akb z) := by
    have hv := funext hXv
    have hd := funext fun i => funext (hXd i)
    simpa only [f, hv, hd, original] using t33 g e
      (fun z => F.value (aoX p z)) (aW7 F p) z
  have h5Z (z : aW) : f (akb z) = f z := by
    rw [hfeq, hfeq]
    exact t34 original z
  have bZQ (z : aW) : 0 ≤ f z :=
    fdO g e X.value X.derivative z
  have hfi := X.boa g he hinj hemb compact
    (closedBall (0 : aW) (4 * R)) (isCompact_closedBall _ _) hcompact
  have hbound : ∀ s : ℝ, |s| ≤ R / 2 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 3 * R →
      (∫ z in closedBall (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) ρ ∩ {z | 0 ≤ z 1},
        f z) ≤ B * ρ ^ b := by
    intro s hs ρ hρ hρR
    have hunit : ‖p * Complex.exp (Complex.I * s)‖ = 1 := by
      rw [norm_mul, hp, one_mul, Complex.norm_exp]
      simp [Complex.mul_re]
    have iJ : dist (p * Complex.exp (Complex.I * s)) p < η := by
      have hsδ : dist s 0 < δ := by rw [dist_zero_right, Real.norm_eq_abs]; linarith
      simpa using lZ hsδ
    calc
      _ = ∫ z in closedBall (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) ρ ∩ {z | 0 ≤ z 1},
          original z := by
        apply setIntegral_congr_fun (measurableSet_closedBall.inter
          (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet)
        intro z hz
        have hzp : 0 ≤ z 1 := hz.2
        rw [hfeq, if_pos hzp]
      _ = _ := t32 g F p s ρ
      _ ≤ _ := fq hunit iJ ρ hρ (by linarith)
  have hlocal : ∀ x ∈ closedBall (0 : aW) (R / 2), 0 < x 1 →
      ∀ r T : ℝ, 0 < r → r ≤ T → T < x 1 →
      (∫ z in closedBall x r, f z) ≤ (∫ z in closedBall x T, f z) * (r / T) ^ a := by
    intro x hx hxpos r T hr hrT aFN
    have hT : 0 < T := hr.trans_le hrT
    have hxnorm : ‖x‖ ≤ R / 2 := mem_closedBall_zero_iff.mp hx
    have hx1 : x 1 ≤ R / 2 := by
      have hc : |x 1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
      exact (le_abs_self _).trans (hc.trans hxnorm)
    have hball : closedBall x T ⊆ ball (0 : aW) Q := by
      apply (closedBall_subset_closedBall' (show T + dist x 0 ≤ 4 * R by
        rw [dist_zero_right]; linarith)).trans hcompact
    have mo : ∀ z ∈ closedBall x T, 0 < z 1 := by
      intro z hz
      have hc : |z 1 - x 1| ≤ ‖z - x‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) 1
      have hl := (abs_le.mp (hc.trans (mem_closedBall.mp hz))).1
      linarith
    have t4e : closedBall x T ⊆ ball (0 : aW) Q ∩ {z | 0 < z 1} :=
      fun z hz => ⟨hball hz, mo z hz⟩
    obtain ⟨hleft, hcap, _⟩ := apj p hp
    have ajC : (∫ z in closedBall x T,
        axJ g e Y.value Y.derivative z) ≤ F.energy g := by
      rw [hYv, hYd]
      exact k4T g he hinj hemb compact F hp
        (isCompact_closedBall _ _)
        (fun z hz => hleft z (closedBall_subset_closedBall bs3
          (ball_subset_closedBall (hball hz)))) (by
          rintro _ ⟨z, hz, rfl⟩
          exact hcap ⟨closedBall_subset_closedBall bs3
            (ball_subset_closedBall (hball hz)), (mo z hz).le⟩)
    have apo (s : ℝ) (hs : s ≤ T) :
        (∫ z in closedBall x s, f z) =
          ∫ z in closedBall x s, axJ g e Y.value Y.derivative z := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro z hz
      rw [hfeq, if_pos (mo z (closedBall_subset_closedBall hs hz)).le, hYv, hYd]
    rw [apo r hrT, apo T le_rfl]
    exact hinterior _ Y
      (isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous))
      jtx x r T hr hrT t4e ajC
  refine ⟨Q, R, min a b, 6 * B, hR, by linarith, lt_min ha hb,
    (min_le_left _ _).trans ha1, mul_nonneg (by norm_num) hB, X, hXv, hXd, ?_⟩
  exact t4c hR hR1 hb1 hB hfi bZQ h5Z hbound hlocal
end PoincareMT.avb
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff SchwartzMap ENNReal LineDeriv
namespace PoincareMT.avb
private theorem t5M :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ t, |deriv Real.smoothTransition t| ≤ B) ∧
      ∀ t, t ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition t = 0 := by
  have hc := (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  have hz (t : ℝ) (ht : t ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition t = 0 := by
    by_cases h : t < 0
    · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds h] with x hx
        exact Real.smoothTransition.zero_of_nonpos hx.le
      rw [he.deriv_eq, deriv_const]
    · have h' : 1 < t := lt_of_not_ge (fun hh => ht ⟨le_of_not_gt h, hh⟩)
      have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds h'] with x hx
        exact Real.smoothTransition.one_of_one_le hx.le
      rw [he.deriv_eq, deriv_const]
  refine ⟨max B 0, le_max_right _ _, ?_, hz⟩
  intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (show |deriv Real.smoothTransition t| ≤ B from hB t ht).trans (le_max_left _ _)
  · rw [hz t ht, abs_zero]; exact le_max_right _ _
private def cHv (n : ℕ) (z : aW) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * z 1 - 1)
private theorem k5p (n : ℕ) : Qp ℝ ∞ (cHv n) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub
      contDiff_const)
private def eMv (test : 𝓢(aW, ℝ)) (hc : Qo test)
    (n : ℕ) : 𝓢(aW, ℝ) :=
  (hc.mul_left (f := cHv n)).toSchwartzMap
    ((k5p n).mul (test.smooth (⊤ : ℕ∞)))
private theorem oqP (test : 𝓢(aW, ℝ))
    (hc : Qo test) {R : ℝ} (hs : tsupport test ⊆ ball (0 : aW) R) :
    (∀ n, Qo (eMv test hc n) ∧
      tsupport (eMv test hc n) ⊆ ball (0 : aW) R ∩ {z | 0 < z 1}) ∧
    (∀ n z i, fderiv ℝ (eMv test hc n) z (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      cHv n z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) +
        deriv Real.smoothTransition (((n : ℝ) + 1) * z 1 - 1) * ((n : ℝ) + 1) *
          (EuclideanSpace.basisFun (Fin 2) ℝ i) 1 * test z) ∧
    ∀ z : aW, 0 < z 1 → Tendsto (fun n => cHv n z) atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hsub : tsupport (eMv test hc n) ⊆ tsupport test := tsupport_mul_subset_right
    have ju : tsupport (eMv test hc n) ⊆ {z : aW | 1 ≤ ((n : ℝ) + 1) * z 1} := by
      apply closure_minimal
      · intro z hz
        by_contra h
        apply hz
        change cHv n z * test z = 0
        rw [show cHv n z = 0 from Real.smoothTransition.zero_of_nonpos
          (by change ¬1 ≤ ((n : ℝ) + 1) * z 1 at h; linarith [not_le.mp h]), zero_mul]
      · exact isClosed_le continuous_const
          (continuous_const.mul (EuclideanSpace.proj 1).continuous)
    refine ⟨hc.mul_left, fun z hz => ⟨hs (hsub hz), ?_⟩⟩
    have hh : 1 ≤ ((n : ℝ) + 1) * z 1 := ju hz
    have hk : 0 < (n : ℝ) + 1 := by positivity
    change 0 < z 1
    nlinarith
  · intro n z i
    have hl := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z)).const_mul
      ((n : ℝ) + 1) |>.sub_const 1
    have hh := (Real.smoothTransition.contDiffAt (x := ((n : ℝ) + 1) * z 1 - 1)
      (n := 1)).differentiableAt one_ne_zero |>.hasDerivAt
    have hp := (hh.comp_hasFDerivAt z hl).mul test.differentiableAt.hasFDerivAt
    change fderiv ℝ ((Real.smoothTransition ∘ fun w : aW =>
      ((n : ℝ) + 1) * w 1 - 1) * (test : aW → ℝ)) z _ = _
    have he := hp.fderiv
    simp only [EuclideanSpace.proj, PiLp.proj_apply] at he
    rw [he]
    simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, Function.comp_apply,
      cHv]
    ring
  · intro z hz
    apply tendsto_const_nhds.congr'
    obtain ⟨n0, hn0⟩ := exists_nat_gt (2 / z 1)
    filter_upwards [eventually_ge_atTop n0] with n hn
    have hh := (div_lt_iff₀ hz).mp hn0
    have hnn : (n0 : ℝ) ≤ n := Nat.cast_le.mpr hn
    exact (Real.smoothTransition.one_of_one_le (by nlinarith) : cHv n z = 1).symm
private theorem t5N {R a : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) :
    volume.real {z : aW | |z 0| ≤ R ∧ z 1 ∈ Icc (0 : ℝ) a} = 2 * R * a := by
  let l : Fin 2 → ℝ := ![-R, 0]
  let u : Fin 2 → ℝ := ![R, a]
  have he : {z : aW | |z 0| ≤ R ∧ z 1 ∈ Icc (0 : ℝ) a} =
      WithLp.ofLp ⁻¹' Icc l u := by
    ext z
    simp [l, u, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, abs_le, and_assoc, and_left_comm]
  rw [he, (PiLp.volume_preserving_ofLp (Fin 2)).measureReal_preimage
    measurableSet_Icc.nullMeasurableSet]
  change (volume (Icc l u)).toReal = _
  rw [Real.volume_Icc_pi_toReal (by intro i; fin_cases i <;> simp [l, u] <;> linarith)]
  simp only [l, u, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero, sub_neg_eq_add]
  ring
private theorem t5O {R beta H : ℝ} (hR : 0 < R) (hb : 0 < beta)
    (hH : 0 ≤ H) (u : aW → ℝ)
    (ju : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1},
      |u z| ≤ H * (z 1) ^ beta) (test : 𝓢(aW, ℝ)) :
    Tendsto (fun n : ℕ => ∫ z in ball (0 : aW) R ∩ {z | 0 < z 1},
      deriv Real.smoothTransition (((n : ℝ) + 1) * z 1 - 1) * ((n : ℝ) + 1) *
        test z * u z) atTop (𝓝 0) := by
  obtain ⟨B, hB, hBD, hzero⟩ := t5M
  let V := SchwartzMap.seminorm ℝ 0 0 test
  have hV : 0 ≤ V := apply_nonneg _ _
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  have hU : Qr U := measurableSet_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hbound (n : ℕ) : ‖∫ z in U,
      deriv Real.smoothTransition (((n : ℝ) + 1) * z 1 - 1) * ((n : ℝ) + 1) *
        test z * u z‖ ≤ 4 * R * B * V * H * (2 / ((n : ℝ) + 1)) ^ beta := by
    let k := (n : ℝ) + 1
    let a := 2 / k
    let S := U ∩ {z : aW | z 1 ≤ a}
    let Q := {z : aW | |z 0| ≤ R ∧ z 1 ∈ Icc (0 : ℝ) a}
    have hk : 0 < k := by dsimp only [k]; positivity
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hSQ : S ⊆ Q := by
      intro z hz
      exact ⟨(PiLp.norm_apply_le z 0).trans (mem_ball_zero_iff.mp hz.1.1).le,
        hz.1.2.le, hz.2⟩
    have hQ : Qi Q := by
      have he : Q = WithLp.ofLp ⁻¹' Icc (![-R, 0] : Fin 2 → ℝ) ![R, a] := by
        ext z
        simp [Q, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, abs_le, and_assoc, and_left_comm]
      rw [he]
      exact (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isCompact_preimage.mpr isCompact_Icc
    have hvol : volume.real S ≤ 2 * R * a := by
      rw [← t5N hR.le ha]
      exact measureReal_mono hSQ hQ.measure_lt_top.ne
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU inter_subset_left (by
      intro z hz
      have hz' : a < z 1 := lt_of_not_ge (fun hh => hz.2 ⟨hz.1, hh⟩)
      have hn : ((n : ℝ) + 1) * z 1 - 1 ∉ Icc (0 : ℝ) 1 := by
        have hh := (div_lt_iff₀ hk).mp hz'
        intro hm
        dsimp only [k] at hh
        linarith [hm.2]
      rw [hzero _ hn, zero_mul, zero_mul, zero_mul])]
    calc
      _ ≤ (B * k * V * (H * a ^ beta)) * volume.real S := by
        apply norm_setIntegral_le_of_norm_le_const
          ((measure_mono hSQ).trans_lt hQ.measure_lt_top)
        intro z hz
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hk]
        have hu : |u z| ≤ H * a ^ beta := (ju z hz.1).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1.2.le hz.2 hb.le) hH)
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hBD _) hk.le)
          (test.norm_le_seminorm ℝ z) (abs_nonneg _) (by positivity)) hu
          (abs_nonneg _) (by positivity)
      _ ≤ (B * k * V * (H * a ^ beta)) * (2 * R * a) :=
        mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = (2 * R * B * V * H * a ^ beta) * (k * a) := by ring
      _ = _ := by
        rw [show k * a = 2 by dsimp only [a]; field_simp]
        change (2 * R * B * V * H * a ^ beta) * 2 = 4 * R * B * V * H * a ^ beta
        ring
  have ht : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hp := (ht.rpow_const_nhds_zero hb).const_mul (4 * R * B * V * H)
  rw [mul_zero] at hp
  exact squeeze_zero_norm hbound hp
private theorem oqQ {R : ℝ} {g : aW → ℝ}
    (hg : IntegrableOn g (ball (0 : aW) R ∩ {z | 0 < z 1})) :
    Tendsto (fun n => ∫ z in ball (0 : aW) R ∩ {z | 0 < z 1}, cHv n z * g z)
      atTop (𝓝 (∫ z in ball (0 : aW) R ∩ {z | 0 < z 1}, g z)) := by
  have hU : Qr (ball (0 : aW) R ∩ {z | 0 < z 1}) :=
    measurableSet_ball.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  apply tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
  · exact fun n => (k5p n).continuous.aestronglyMeasurable.mul hg.1
  · exact hg.norm
  · intro n
    exact ae_of_all _ fun z => by
      rw [norm_mul, Real.norm_eq_abs, cHv,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
        (norm_nonneg _)).trans_eq (one_mul _)
  · filter_upwards [ae_restrict_mem hU] with z hz
    have ht := (oqP (0 : 𝓢(aW, ℝ))
      (by change IsCompact (tsupport (fun _ : aW => (0 : ℝ))); simp)
      (R := R) (by simp)).2.2 z hz.2
    simpa only [one_mul] using ht.mul_const (g z)
private theorem t5P {R beta H : ℝ} (hR : 0 < R) (hb : 0 < beta) (hH : 0 ≤ H)
    (u d : aW → ℝ) (i : Fin 2)
    (hu : MemLp u 2 (volume.restrict (ball (0 : aW) R ∩ {z | 0 < z 1})))
    (hd : MemLp d 2 (volume.restrict (ball (0 : aW) R ∩ {z | 0 < z 1})))
    (ju : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1}, |u z| ≤ H * (z 1) ^ beta)
    (hw : ∀ test : 𝓢(aW, ℝ), Qo test →
      tsupport test ⊆ ball (0 : aW) R ∩ {z | 0 < z 1} →
      (∫ z in ball (0 : aW) R ∩ {z | 0 < z 1}, test z * d z) =
        -(∫ z in ball (0 : aW) R ∩ {z | 0 < z 1},
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) * u z))
    (test : 𝓢(aW, ℝ)) (hc : Qo test)
    (hs : tsupport test ⊆ ball (0 : aW) R) :
    (∫ z in ball (0 : aW) R ∩ {z | 0 < z 1}, test z * d z) =
      -(∫ z in ball (0 : aW) R ∩ {z | 0 < z 1},
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) * u z) := by
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  let v := EuclideanSpace.basisFun (Fin 2) ℝ i
  let dt : 𝓢(aW, ℝ) := ∂_{v} test
  have hdt (z : aW) : dt z = fderiv ℝ test z v := rfl
  have hl := (test.memLp 2 volume).restrict U |>.integrable_mul hd
  have hr : IntegrableOn (fun z => fderiv ℝ test z v * u z) U :=
    (dt.memLp 2 volume).restrict U |>.integrable_mul hu
  obtain ⟨hts, hder, _⟩ := oqP test hc hs
  have alb (n : ℕ) (z : aW) : ‖cHv n z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, cHv, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hbase (n : ℕ) : IntegrableOn (fun z => cHv n z * (fderiv ℝ test z v * u z)) U :=
    hr.bdd_mul (k5p n).continuous.aestronglyMeasurable (ae_of_all _ (alb n))
  let err := fun (n : ℕ) (z : aW) => deriv Real.smoothTransition (((n : ℝ) + 1) * z 1 - 1) *
    ((n : ℝ) + 1) * test z * u z
  have he (n : ℕ) : IntegrableOn (fun z => (v 1) * err n z) U := by
    have ht := ((∂_{v} (eMv test hc n)).memLp 2 volume).restrict U |>.integrable_mul hu
    apply (ht.sub (hbase n)).congr
    exact ae_of_all _ fun z => by
      change fderiv ℝ (eMv test hc n) z v * u z - _ = _
      rw [hder]; dsimp only [v, err]; ring
  have heq (n : ℕ) : (∫ z in U, cHv n z * (test z * d z)) =
      -((∫ z in U, cHv n z * (fderiv ℝ test z v * u z)) + (v 1) * ∫ z in U, err n z) := by
    have hw' := hw (eMv test hc n) (hts n).1 (hts n).2
    have hl' : (∫ z in U, cHv n z * (test z * d z)) =
        ∫ z in U, eMv test hc n z * d z := integral_congr_ae (ae_of_all _ fun z => by
          change cHv n z * (test z * d z) = (cHv n z * test z) * d z
          ring)
    rw [hl', hw']
    congr 1
    rw [← integral_const_mul, ← integral_add (hbase n) (he n)]
    exact integral_congr_ae (ae_of_all _ fun z => by
      dsimp only []; rw [hder]; dsimp only [v, err]; ring)
  have ht := ((oqQ hr).add
    ((t5O hR hb hH u ju test).const_mul (v 1))).neg
  simp only [mul_zero, add_zero] at ht
  exact tendsto_nhds_unique (oqQ hl) (ht.congr (fun n => (heq n).symm))
private theorem k5q {N : ℕ} {R beta H : ℝ} (u : aW → Qa ℝ (Fin N))
    (hh : ∀ x ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1},
      ∀ y ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1},
      ‖u y - u x‖ ≤ H * dist y x ^ beta)
    (hz : ∀ z ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}, z 1 = 0 → u z = 0) :
    ∀ z ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}, ‖u z‖ ≤ H * (z 1) ^ beta := by
  intro z hm
  let y := z 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hy : y ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1} := by
    constructor
    · rw [mem_closedBall_zero_iff]
      simpa only [y, norm_smul, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one]
        using (PiLp.norm_apply_le z 0).trans (mem_closedBall_zero_iff.mp hm.1)
    · simp [y, EuclideanSpace.basisFun_apply]
  have hy0 : y 1 = 0 := by simp [y, EuclideanSpace.basisFun_apply]
  have hd : dist z y = z 1 := by
    rw [dist_eq_norm, show z - y = z 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 by
      ext i; fin_cases i <;> simp [y, EuclideanSpace.basisFun_apply], norm_smul,
      (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hm.2]
  simpa only [hz y hy hy0, sub_zero, hd] using hh y hy z hm
private theorem oqR {R : ℝ} {f : aW → ℝ}
    (hf : IntegrableOn f (ball (0 : aW) R)) :
    (∫ z in ball (0 : aW) R, f z) =
      (∫ z in ball (0 : aW) R ∩ {z | 0 < z 1}, f z) +
      ∫ z in ball (0 : aW) R ∩ {z | 0 < z 1}, f (akb z) := by
  have aag : volume {z : aW | z 1 = 0} = 0 := by
    let L : aW →L[ℝ] ℝ := EuclideanSpace.proj 1
    change volume (LinearMap.ker L.toLinearMap : Set aW) = 0
    apply Measure.addHaar_submodule
    intro htop
    have hm : EuclideanSpace.basisFun (Fin 2) ℝ 1 ∈ LinearMap.ker L.toLinearMap := by
      rw [htop]; trivial
    norm_num [L, LinearMap.mem_ker, EuclideanSpace.basisFun_apply] at hm
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  let T := akb ⁻¹' U
  have hU : Qr U := measurableSet_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hT : Qr T := hU.preimage akb.continuous.measurable
  have he (z : aW) : z ∈ T ↔ z ∈ ball (0 : aW) R ∧ z 1 < 0 := by
    simp only [T, U, mem_preimage, mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq,
      LinearIsometryEquiv.norm_map, (b5t _).2, neg_pos]
  have hdis : Disjoint U T := by
    rw [Set.disjoint_left]
    exact fun z hu ht => (not_lt_of_ge hu.2.le) (he z |>.mp ht).2
  have hball : (U ∪ T : Set aW) =ᵐ[volume] ball (0 : aW) R := by
    have hz : ∀ᵐ z : aW ∂volume, z 1 ≠ 0 := by simpa only [ae_iff, not_not] using aag
    filter_upwards [hz] with z hz
    apply propext
    change (z ∈ U ∨ z ∈ T) ↔ z ∈ ball (0 : aW) R
    constructor
    · exact fun h => h.elim And.left (fun ht => (he z |>.mp ht).1)
    · intro hb
      rcases lt_or_gt_of_ne hz with h | h
      · exact Or.inr (he z |>.mpr ⟨hb, h⟩)
      · exact Or.inl ⟨hb, h⟩
  rw [← setIntegral_congr_set hball, setIntegral_union hdis hT
    (hf.mono_set inter_subset_left) (hf.mono_set (fun z hz => (he z |>.mp hz).1))]
  congr 1
  have hc := akb.measurePreserving.setIntegral_preimage_emb
    akb.toHomeomorph.measurableEmbedding
    (fun z => f (akb z)) U
  simpa only [Function.comp_def, d6e] using hc
private theorem t5Q {N : ℕ} {R beta H : ℝ} (hb : 0 < beta) (hH : 0 ≤ H)
    (u : aW → EuclideanSpace ℝ (Fin N))
    (hh : ∀ x ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1},
      ∀ y ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1},
      ‖u y - u x‖ ≤ H * dist y x ^ beta)
    (hz : ∀ z ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}, z 1 = 0 → u z = 0) :
    let q := fun z => if 0 ≤ z 1 then u z else -u (akb z)
    ContinuousOn q (closedBall (0 : aW) R) ∧
      ∀ x ∈ closedBall (0 : aW) R, ∀ y ∈ closedBall (0 : aW) R,
        ‖q y - q x‖ ≤ (2 * H) * dist y x ^ beta := by
  classical
  dsimp only []
  let q := fun z => if 0 ≤ z 1 then u z else -u (akb z)
  have hup (z : aW) (hz : z ∈ closedBall (0 : aW) R) (hs : z 1 < 0) :
      akb z ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1} := by
    exact ⟨by simpa only [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map] using hz,
      by change 0 ≤ (akb z) 1
         rw [(b5t _).2]; linarith⟩
  have hc (x y : aW) (hx : x ∈ closedBall (0 : aW) R)
      (hy : y ∈ closedBall (0 : aW) R) (hxp : 0 ≤ x 1) (hyn : y 1 < 0) :
      ‖q y - q x‖ ≤ (2 * H) * dist y x ^ beta := by
    have hd : |y 1 - x 1| ≤ dist y x := by
      simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (y - x) 1
    have hxD : x 1 ≤ dist y x := by linarith [le_abs_self (x 1 - y 1), abs_sub_comm (x 1) (y 1)]
    have hyD : -y 1 ≤ dist y x := by linarith [le_abs_self (x 1 - y 1), abs_sub_comm (x 1) (y 1)]
    have hux := (k5q u hh hz x ⟨hx, hxp⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxp hxD hb.le) hH)
    have huy := k5q u hh hz _ (hup y hy hyn)
    rw [(b5t _).2] at huy
    have huy' := huy.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) hyD hb.le) hH)
    dsimp only [q]
    rw [if_pos hxp, if_neg (not_le.mpr hyn)]
    exact (norm_sub_le _ _).trans (by rw [norm_neg]; linarith)
  have aru (x : aW) (hx : x ∈ closedBall (0 : aW) R)
      (y : aW) (hy : y ∈ closedBall (0 : aW) R) :
      ‖q y - q x‖ ≤ (2 * H) * dist y x ^ beta := by
    have aEM : H * dist y x ^ beta ≤ (2 * H) * dist y x ^ beta := by
      nlinarith [Real.rpow_nonneg (dist_nonneg : 0 ≤ dist y x) beta]
    by_cases hxp : 0 ≤ x 1 <;> by_cases hyp : 0 ≤ y 1
    · simpa only [q, if_pos hxp, if_pos hyp] using (hh x ⟨hx, hxp⟩ y ⟨hy, hyp⟩).trans aEM
    · exact hc x y hx hy hxp (lt_of_not_ge hyp)
    · simpa only [norm_sub_rev, dist_comm] using hc y x hy hx hyp (lt_of_not_ge hxp)
    · have hu := hh _ (hup x hx (lt_of_not_ge hxp)) _ (hup y hy (lt_of_not_ge hyp))
      rw [akb.dist_map] at hu
      simpa only [q, if_neg hxp, if_neg hyp, neg_sub_neg, norm_sub_rev] using hu.trans aEM
  refine ⟨?_, aru⟩
  intro x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd : Tendsto (fun z : aW => dist z x)
      (𝓝[closedBall (0 : aW) R] x) (𝓝 0) := by
    have hc : Continuous (fun z : aW => dist z x) := continuous_id.dist continuous_const
    simpa only [dist_self] using (hc.tendsto x).mono_left nhdsWithin_le_nhds
  have ht := (hd.rpow_const_nhds_zero hb).const_mul (2 * H)
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa only [dist_eq_norm] using aru x hx y hy
set_option maxHeartbeats 1600000 in
theorem oqo {N : ℕ} {R beta H : ℝ} (hR : 0 < R)
    (X : atO (id : Qa ℝ (Fin N) → Qa ℝ (Fin N))
      (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (u : aW → Qa ℝ (Fin N))
    (hAE : u =ᵐ[volume.restrict (ball (0 : aW) R ∩ {z | 0 < z 1})] X.value)
    (hu : MemLp u 2 (volume.restrict
      (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1})))
    (hd : ∀ i, MemLp (X.derivative i) 2 (volume.restrict
      (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1})))
    (hb : 0 < beta) (hH : 0 ≤ H)
    (_huc : Qt u (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}))
    (hh : ∀ x ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1},
      ∀ y ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1},
      ‖u y - u x‖ ≤ H * dist y x ^ beta)
    (hz : ∀ z ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}, z 1 = 0 → u z = 0) :
    ∃ Y : atO (id : Qa ℝ (Fin N) → Qa ℝ (Fin N))
        (ball (0 : aW) R),
      (∀ z, Y.value z = if 0 ≤ z 1 then u z else -u (akb z)) ∧
      (∀ i z, Y.derivative i z = if 0 ≤ z 1 then X.derivative i z else
        (if i = 0 then (-1 : ℝ) else 1) • X.derivative i (akb z)) ∧
      Qt Y.value (closedBall (0 : aW) R) ∧
      ∀ x ∈ closedBall (0 : aW) R, ∀ y ∈ closedBall (0 : aW) R,
        ‖Y.value y - Y.value x‖ ≤ (2 * H) * dist y x ^ beta := by
  classical
  let U := ball (0 : aW) R ∩ {z | 0 < z 1}
  let B := ball (0 : aW) R
  let S := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
  let A : Set aW := {z | 0 ≤ z 1}
  let q := fun z => if 0 ≤ z 1 then u z else -u (akb z)
  let sig := fun i : Fin 2 => if i = 0 then (1 : ℝ) else -1
  let d := fun i z => if 0 ≤ z 1 then X.derivative i z else
    (if i = 0 then (-1 : ℝ) else 1) • X.derivative i (akb z)
  let basis := EuclideanSpace.basisFun (Fin 2) ℝ
  have hA : Qr A :=
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hU : Qr U := measurableSet_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hUS : U ⊆ S := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have hq : MemLp q 2 (volume.restrict (closedBall (0 : aW) R)) := by
    have he := jtD hu
    apply (MemLp.piecewise hA (he.restrict A) (he.neg.restrict Aᶜ)).ae_eq
    exact ae_of_all _ fun z => by by_cases h : 0 ≤ z 1 <;> simp [q, A, h]
  have hD (i : Fin 2) : MemLp (d i) 2 (volume.restrict (closedBall (0 : aW) R)) := by
    have he := jtD (hd i)
    apply (MemLp.piecewise hA (he.restrict A)
      ((he.const_smul (if i = 0 then (-1 : ℝ) else 1)).restrict Aᶜ)).ae_eq
    exact ae_of_all _ fun z => by
      fin_cases i <;> by_cases h : 0 ≤ z 1 <;> simp [d, A, h]
  have kF (test : 𝓢(aW, ℝ)) (hc : Qo test)
      (hs : tsupport test ⊆ B) (i : Fin 2) (j : Fin N) :
      (∫ z in U, test z * X.derivative i z j) =
        -(∫ z in U, fderiv ℝ test z (basis i) * u z j) := by
    apply t5P hR hb hH (fun z => u z j) (fun z => X.derivative i z j) i
      ((hu.mono_measure (Measure.restrict_mono_set volume hUS)).eval_piLp j)
      (((hd i).mono_measure (Measure.restrict_mono_set volume hUS)).eval_piLp j)
    · exact fun z hz' => (PiLp.norm_apply_le (u z) j).trans
        (k5q u hh hz z (hUS hz'))
    · intro t ht hts
      rw [X.aUg t ht hts]
      congr 1
      exact integral_congr_ae (hAE.mono (fun z he => by dsimp only []; rw [he]; rfl))
    · exact hc
    · exact hs
  have aaj (test : 𝓢(aW, ℝ)) (hc : Qo test)
      (hs : tsupport test ⊆ B) (i : Fin 2) (j : Fin N) :
      (∫ z in B, test z * d i z j) = -(∫ z in B, fderiv ℝ test z (basis i) * q z j) := by
    let psi : 𝓢(aW, ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      akb.toContinuousLinearEquiv test
    have aad (z : aW) : psi z = test (akb z) := rfl
    have hpc : Qo psi :=
      hc.comp_isClosedEmbedding akb.toHomeomorph.isClosedEmbedding
    have hps : tsupport psi ⊆ B := by
      have he := tsupport_comp_eq_preimage (test : aW → ℝ)
        akb.toHomeomorph
      change tsupport ((test : aW → ℝ) ∘ akb.toHomeomorph) ⊆ B
      rw [he]
      intro z hz'
      have hm : akb z ∈ B := hs hz'
      simpa only [B, mem_ball_zero_iff, LinearIsometryEquiv.norm_map] using hm
    have c9d (z : aW) : fderiv ℝ psi z (basis i) =
        sig i * fderiv ℝ test (akb z) (basis i) := by
      have he := congrArg (fun L : aW →L[ℝ] ℝ => L (basis i))
        ((test.differentiableAt.hasFDerivAt.comp z
          akb.toContinuousLinearEquiv.hasFDerivAt).fderiv)
      change fderiv ℝ psi z (basis i) =
        fderiv ℝ test (akb z) (akb (basis i)) at he
      rw [show akb (basis i) = sig i • basis i by
        ext k; fin_cases i <;> fin_cases k <;>
          simp [basis, sig, akb, Complex.orthonormalBasisOneI_repr_apply,
            EuclideanSpace.basisFun_apply], map_smul, smul_eq_mul] at he
      exact he
    have hl : IntegrableOn (fun z => test z * d i z j) B :=
      (test.memLp 2 volume).restrict B |>.integrable_mul
      (((hD i).mono_measure (Measure.restrict_mono_set volume ball_subset_closedBall)).eval_piLp j)
    have hr : IntegrableOn (fun z => fderiv ℝ test z (basis i) * q z j) B :=
      ((∂_{basis i} test).memLp 2 volume).restrict B |>.integrable_mul
        ((hq.mono_measure (Measure.restrict_mono_set volume ball_subset_closedBall)).eval_piLp j)
    rw [oqR hl, oqR hr]
    have hUL : (∫ z in U, test z * d i z j) = ∫ z in U, test z * X.derivative i z j := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hU] with z hz'
      simp only [d, if_pos (show 0 < z 1 from hz'.2).le]
    have hUR : (∫ z in U, fderiv ℝ test z (basis i) * q z j) =
        ∫ z in U, fderiv ℝ test z (basis i) * u z j := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hU] with z hz'
      simp only [q, if_pos (show 0 < z 1 from hz'.2).le]
    have hLL : (∫ z in U, test (akb z) * d i (akb z) j) =
        -(sig i) * ∫ z in U, psi z * X.derivative i z j := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hU] with z hz'
      have hn : ¬0 ≤ (akb z) 1 := by
        rw [(b5t _).2]; linarith [show 0 < z 1 from hz'.2]
      simp only [d, if_neg hn, d6e, PiLp.smul_apply, smul_eq_mul, aad]
      by_cases hi : i = 0 <;> simp [sig, hi]
    have hLR : (∫ z in U,
        fderiv ℝ test (akb z) (basis i) * q (akb z) j) =
        -(sig i) * ∫ z in U, fderiv ℝ psi z (basis i) * u z j := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hU] with z hz'
      have hn : ¬0 ≤ (akb z) 1 := by
        rw [(b5t _).2]; linarith [show 0 < z 1 from hz'.2]
      simp only [q, if_neg hn, d6e, PiLp.neg_apply, c9d]
      by_cases hi : i = 0 <;> simp [sig, hi]
    rw [hUL, hLL, hUR, hLR, kF test hc hs i j, kF psi hpc hps i j]
    ring
  refine ⟨⟨q, d, ?_, ?_, fun t ht hs i j => aaj t ht hs i j⟩,
    fun _ => rfl, fun _ _ => rfl, ?_⟩
  · intro K _ hK
    exact hq.mono_measure (Measure.restrict_mono_set volume (hK.trans ball_subset_closedBall))
  · intro i K _ hK
    exact (hD i).mono_measure (Measure.restrict_mono_set volume (hK.trans ball_subset_closedBall))
  · exact t5Q hb hH u hh hz
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afnV (C : d5.{0} 3) :
    Qm C.carrier := connectedSpace_iff_univ.mpr C.connected
theorem yEM
    {kappa : ℝ} (B : awl kappa) :
    p5G B := by
  let C := B.carrier
  letI : Qb C.carrier := C.topologicalSpace
  letI : Qe C.carrier := C.measurableSpace
  letI : Qf C.carrier := C.borelSpace
  letI : Qc (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
  letI : Qd (𝓡 3) ∞ C.carrier := C.isManifold
  letI : T2Space C.carrier := C.t2Space
  letI : T3Space C.carrier := C.t3Space
  letI : SecondCountableTopology C.carrier := C.abd
  letI : Qm C.carrier := B.connectedSpace
  change ∀ t : ℝ, t ≤ 0 → ∃ K : ℝ, 0 ≤ K ∧ ∀ x : C.carrier,
    |(B.flow.flow.connection t).iQ x| ≤ K
  intro t ht
  exact B.flow.a72 t ht
theorem wWA
    (N : fSj)
    (P : auG) :
    Nonempty (fjH N) := by
  classical
  have hlocal : eyL N.sequence :=
    yEN N.sequence P
  have adh := mdw N.sequence P hlocal
  obtain ⟨H, F, hF, hcomplete, yZ, hnc, aiA, hmono, aya⟩ :=
    N.sequence.yEO P hlocal
  have hbounded : ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : H.f9.carrier, (F.connection 0).aF x ≤ B := by
    exact F.yEP P N.sequence.aqS
      hcomplete yZ hmono
      (fun t ht p r hr kq => hnc r hr t ht p r hr le_rfl kq) H.base
  obtain ⟨B, hB, hbound⟩ := hbounded
  have mo : ∃ x : H.f9.carrier,
      0 < (F.connection 0).aF x :=
    ⟨H.base, by rw [aiA]; norm_num⟩
  let K := F.yEQ P N.sequence.aqS hB
    hcomplete yZ hnc mo (fun t ht x => aya t 0 ht le_rfl x) hbound
  have aZq : H.f9.aio (H.m4.metric 0) := by
    have h := hcomplete (-1) (by norm_num)
    rw [hF (-1) (by norm_num)] at h
    simpa only [neg_add_cancel] using h
  obtain ⟨G, yP⟩ :=
    N.sequence.yER
      H K rfl aiA hF P adh aZq
  exact ⟨{
    convergence := G
    lEN := hlocal
    cmZ := adh
    yES := yEM G.limit
    cmU := yP
  }⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
structure p7z : Prop where
  mixed : deh.{0, 0}
  flow : cTX.{0}
  slice : c3z.{0, 0, 0, 0, 0}
  short : mff.{u}
  long : mfg.{u}
theorem yLf
    (P : b6R.{u})
    (services : p7z.{u}) :
    isB.{u} := by
  have dTV : ∀ (S : aew.{u}) (T₀ : ℝ≥0∞),
      ddw S T₀ →
      Nonempty (ab9 S (acV T₀)) := by
    intro S T₀ H
    exact yLg P services.mixed
      services.flow services.slice S H
  obtain ⟨fpC, mfh, yLh, tO⟩ :=
    yLi P services.mixed services.flow
      services.slice services.short
  obtain ⟨gLr, yLj, afoO, atN⟩ :=
    yLk P services.mixed services.flow
      services.slice services.long
  let l8 : ℝ := min fpC gLr
  have aIk : 0 < l8 := lt_min mfh yLj
  have yLl : l8 ≤ 1 / 400 :=
    (min_le_left _ _).trans yLh
  have eKE : mfd.{u} l8 := by
    intro S epsilon C kappa r₀ mu hepsilon H
    exact tO S epsilon C kappa r₀ mu
      (hepsilon.trans (min_le_left _ _)) H
  have yLm : eTw.{u} l8 := by
    intro S epsilon C kappa r₀ mu T₀ hepsilon H
    exact atN S epsilon C kappa r₀ mu T₀
      (hepsilon.trans (min_le_right _ _)) H
  exact {
    lVl := dTV
    limits := ⟨l8, aIk, yLl, eKE, yLm⟩ }
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Manifold PoincareMT.bY.Splitting
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
theorem ySl :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (D : aO g), N.epsilon ≤ oB →
      ∀ (hc : IsCoveringMap (am7 D)),
        (∀ x : M, Nat.card (am7 D ⁻¹' {x}) = 2) →
      letI := azN D hc
      letI := aEW D hc
      ∃ j : aZ → auR D,
        ContMDiff (𝓡 2) (𝓡 3) ∞ j ∧
        am7 D ∘ j = (fun q => N.cO (q, 0)) ∧
        (∀ q, Function.Injective (mfderiv (𝓡 2) (𝓡 3) j q)) ∧
        ∀ q, ¬ ∃ v : TangentSpace (𝓡 2) q,
          mfderiv (𝓡 2) (𝓡 3) j q v = f1g D hc (j q) := by
  classical
  obtain ⟨oB, aQs, cQ, adx⟩ :=
    ySm.{u}
  refine ⟨oB, aQs, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N D hN hc hcard
  let := azN D hc
  let := aEW D hc
  let : SimplyConnectedSpace aZ :=
    Poincare.Topology.c2N (by simp)
  let : LocallyPathConnectedSpace aZ :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) aZ
  let i : aZ → M := fun q => N.cO (q, 0)
  have hi : ContMDiff (𝓡 2) (𝓡 3) ∞ i := N.iDI
  have hpi := bAQ D hc
  let q0 : aZ := (N.dD N.center).1
  have aiS : Nonempty (am7 D ⁻¹' {i q0}) :=
    (Nat.card_ne_zero.mp (by rw [hcard]; decide)).1
  obtain ⟨p0⟩ := aiS
  obtain ⟨j, hj, _, r8⟩ := yNt hc hpi hi q0 p0.1 p0.2
  have hz (q : aZ) : (q, (0 : ℝ)) ∈ N.acG :=
    ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos),
      inv_pos.mpr N.epsilon_pos⟩
  let k : M → aZ := fun x => (N.dD x).1
  have fO3 : k ∘ i = id := by
    funext q
    exact congrArg Prod.fst (N.aib (hz q))
  have hk (q : aZ) : MDifferentiableAt (𝓡 3) (𝓡 2) k (i q) :=
    (contMDiffAt_fst.comp (i q) (N.afX.contMDiffAt
      (N.rO.mem_nhds (N.acj (hz q))))).mdifferentiableAt (by simp)
  have ySn (q : aZ) : Function.Injective (mfderiv (𝓡 2) (𝓡 3) i q) := by
    have hcomp : (mfderiv (𝓡 3) (𝓡 2) k (i q)).comp (mfderiv (𝓡 2) (𝓡 3) i q) =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) q) := by
      rw [← mfderiv_comp q (hk q) (hi.mdifferentiable (by simp) q), fO3]
      exact mfderiv_id
    have hleft (v : TangentSpace (𝓡 2) q) :
        mfderiv (𝓡 3) (𝓡 2) k (i q) (mfderiv (𝓡 2) (𝓡 3) i q v) = v :=
      congrArg (fun L => L v) hcomp
    intro v w hvw
    exact (hleft v).symm.trans
      ((congrArg (mfderiv (𝓡 3) (𝓡 2) k (i q)) hvw).trans (hleft w))
  have hderiv (q : aZ) :
      (mfderiv (𝓡 3) (𝓡 3) (am7 D) (j q)).comp
        (mfderiv (𝓡 2) (𝓡 3) j q) = mfderiv (𝓡 2) (𝓡 3) i q := by
    rw [← mfderiv_comp q (hpi.contMDiff.mdifferentiable (by simp) (j q))
      (hj.mdifferentiable (by simp) q), r8]
  refine ⟨j, hj, r8, ?_, ?_⟩
  · intro q v w hvw
    apply ySn q
    have heq := congrArg (mfderiv (𝓡 3) (𝓡 3) (am7 D) (j q)) hvw
    change ((mfderiv (𝓡 3) (𝓡 3) (am7 D) (j q)).comp
      (mfderiv (𝓡 2) (𝓡 3) j q)) v =
      ((mfderiv (𝓡 3) (𝓡 3) (am7 D) (j q)).comp
        (mfderiv (𝓡 2) (𝓡 3) j q)) w at heq
    simpa only [hderiv q, TangentSpace] using heq
  · intro q
    have hp : am7 D (j q) = i q := congrFun r8 q
    have hunit : g.inner (i q) (j q).1.snd (j q).1.snd = 1 := by
      rw [← hp]
      exact (j q).2.1
    have hnonzero : (j q).1.snd ≠ 0 := by
      intro hzero
      simp only [hzero, map_zero] at hunit
      norm_num at hunit
    have aag : D.e4 (i q) (j q).1.snd (j q).1.snd = 0 := by
      rw [← hp]
      exact (j q).2.2 _
    rintro ⟨v, hv⟩
    apply (adx N D hN).2.2 q (j q).1.snd hnonzero aag
    refine ⟨v, ?_⟩
    have heq := congrArg (mfderiv (𝓡 3) (𝓡 3) (am7 D) (j q)) hv
    rw [p99 D hc] at heq
    exact (congrArg (fun L => L v) (hderiv q)).symm.trans heq
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
theorem weR
    {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    [T3Space M] [Qm M]
    (g : RiemannianMetric 3 M) (D E : aO g) (hc : mC g)
    (hD : ∀ x, 0 < D.aF x) (hE : ∀ x, 0 < E.aF x) :
    bF4 g D hc hD = bF4 g E hc hE := by
  funext p
  have hs := c10 g D hc hD p
  apply lFb g E hc hE p hs.1
  have heq : D.aF = E.aF := funext (D.aMm E)
  simpa only [aem, heq] using hs.2
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
theorem pdn :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {kappa : ℝ} {S : ami kappa}
        {G : aFe S}
        {e : ∀ j, aGJ
          (source := S.term (G.subsequence j)) (target := G.limit)
          (Iic 0 ×ˢ G.exhaustion j)},
        aqw G e →
        (∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
          ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2) →
        ∀ (_hlimit : ∀ x, 0 < (G.limit.flow.flow.connection 0).aF x)
          (hsource : ∀ k x,
            0 < ((S.term (G.subsequence k)).flow.flow.connection 0).aF x)
          (A : nJ (G.limit.flow.flow.metric 0)),
          A.epsilon ≤ l8 →
          ∀ᶠ k in atTop, ∀ p ∈ A.vQ,
            closure (((S.term (G.subsequence k)).flow.flow.metric 0).ball
              ((e k).toFun (0, p)).2
              (bF4 ((S.term (G.subsequence k)).flow.flow.metric 0)
                ((S.term (G.subsequence k)).flow.flow.connection 0)
                ((S.term (G.subsequence k)).flow.complete 0 le_rfl) (hsource k)
                ((e k).toFun (0, p)).2)) ⊆
              (fun x ↦ ((e k).toFun (0, x)).2) '' A.carrier := by
  obtain ⟨l8, aIk, cQ, adr⟩ :=
    nJ.weD.{0}
  refine ⟨l8, aIk, cQ, ?_⟩
  intro kappa S G e hconv nT abE hsource A hepsilon
  let g := G.limit.flow.flow.metric 0
  let D := G.limit.flow.flow.connection 0
  let hc := G.limit.flow.complete 0 le_rfl
  let r := bF4 g D hc abE
  have hr (p : G.limit.carrier.carrier) : 0 < r p :=
    (c10 g D hc abE p).1
  have agt (x : G.limit.carrier.carrier) : 0 < A.connection.aF x := by
    rw [A.connection.aMm D]
    exact abE x
  obtain ⟨delta, hdelta, lU⟩ := adr A hc agt hepsilon
  have hrA : bF4 g A.connection hc agt = r :=
    weR g A.connection D hc agt abE
  have c82 (p : G.limit.carrier.carrier) (hp : p ∈ A.vQ) :
      closure (g.ball p ((1 + delta) * r p)) ⊆ A.carrier := by
    rw [← hrA]
    exact lU p hp
  let C := Real.sqrt (1 + delta / 2)
  have bdI : 0 ≤ C := Real.sqrt_nonneg _
  have cSy : C ^ 2 = 1 + delta / 2 := Real.sq_sqrt (by linarith)
  have hC : 1 < C := by nlinarith
  have hCpos : 0 < C := zero_lt_one.trans hC
  have weS : C ^ 2 < 1 + delta := by rw [cSy]; linarith
  have hcompact := A.djY hc
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  filter_upwards [eventually_ge_atTop j,
    hconv.ino hcompact hC,
    hconv.weK nT abE hsource
      A.aCB hC] with k hk d7 aao p hp
  let E := (e k).baT (mem_Iic.mpr le_rfl) (G.ae9 k)
  let gk := (S.term (G.subsequence k)).flow.flow.metric 0
  let Dk := (S.term (G.subsequence k)).flow.flow.connection 0
  let rk := bF4 gk Dk
    ((S.term (G.subsequence k)).flow.complete 0 le_rfl) (hsource k) (E p)
  have hrk : 0 < rk := (c10 gk Dk
    ((S.term (G.subsequence k)).flow.complete 0 le_rfl) (hsource k) (E p)).1
  let R := (1 + delta) * r p
  have hR : 0 < R := mul_pos (by linarith) (hr p)
  have weT : C * rk < R := by
    have hmul := mul_le_mul_of_nonneg_left (aao p hp) hCpos.le
    have hlt := mul_lt_mul_of_pos_right weS (hr p)
    change C * rk ≤ C * (C * r p) at hmul
    dsimp only [R]
    nlinarith
  have obx : rk < R / C := (lt_div_iff₀ hCpos).mpr (by simpa only [mul_comm] using weT)
  let s := (rk + R / C) / 2
  have weU : rk < s := by dsimp [s]; linarith
  have hCs : C * s < R := by
    have hs : s < R / C := by dsimp [s]; linarith
    simpa only [mul_comm] using (lt_div_iff₀ hCpos).mp hs
  have cSz : closure A.carrier ⊆ E.source := hj.trans (hmono hk)
  have in6 : closure (g.ball p R) ⊆ E.source :=
    (c82 p hp).trans (subset_closure.trans cSz)
  have hE : Qk (𝓡 3) (𝓡 3) 1 E E.source :=
    ((e k).gCY (mem_Iic.mpr le_rfl)
      (G.ae9 k)).of_le (by simp)
  have hEi : Qk (𝓡 3) (𝓡 3) 1 E.symm E.target :=
    ((e k).gCZ (mem_Iic.mpr le_rfl)
      (G.ae9 k)).of_le (by simp)
  have hEd : E.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨hE.mdifferentiableOn one_ne_zero, hEi.mdifferentiableOn one_ne_zero⟩
  have yQ := g.cGW gk E hEd in6
    (fun z hz v ↦ (d7 z (subset_closure (c82 p hp hz)) v).2)
  have aR7 := g.dcr gk E p hR hCpos hCs
    (g.aLd hc p R) in6
    (fun z hz ↦ hEi.contMDiffAt (E.open_target.mem_nhds hz)) yQ
  have hclosed : closure (gk.ball (E p) rk) ⊆ gk.ball (E p) s := by
    let : MetricSpace (S.term (G.subsequence k)).carrier.carrier := gk.toMetricSpace
    rw [← gk.toMetricSpace_ball, ← gk.toMetricSpace_ball]
    exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball weU)
  apply hclosed.trans (aR7.trans (image_mono ?_))
  intro z hz
  apply c82 p hp
  exact subset_closure (hz.trans_le (ENNReal.ofReal_le_ofReal hCs.le))
end aqw
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB.Positive
theorem a9e.gCO
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M]
    {K : oz 3 M} {S : RiemannianMetric.aHG (K.flow.metric 0)}
    {epsilon D R : ℝ} (G : a9e K S epsilon D R)
    (hpos : ∀ x : M, 0 < (K.flow.connection 0).aF x) {A : ℝ}
    (hbound : ∀ x ∈ G.inside ∪ G.b9.adU.carrier,
      (K.flow.connection 0).aF x ≤ A) :
    0 < aem (K.flow.metric 0) (K.flow.connection 0)
        (G.inside ∪ G.b9.adU.carrier) ∧
      aem (K.flow.metric 0) (K.flow.connection 0)
        (G.inside ∪ G.b9.adU.carrier) ≤ A := by
  let U := G.inside ∪ G.b9.adU.carrier
  have hbounded : BddAbove (range (fun x : U => (K.flow.connection 0).aF x)) := by
    refine ⟨A, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hbound x x.property
  have hxU : G.b9.adU.center ∈ U :=
    Or.inr (G.b9.adU.abQ G.b9.adU.aay)
  refine ⟨(hpos G.b9.adU.center).trans_le
    (le_csSup hbounded ⟨⟨G.b9.adU.center, hxU⟩, rfl⟩), ?_⟩
  apply csSup_le (s := range (fun x : U => (K.flow.connection 0).aF x))
    ⟨_, ⟨⟨G.b9.adU.center, hxU⟩, rfl⟩⟩
  rintro _ ⟨x, rfl⟩
  exact hbound x x.property
theorem pa1
    (P : a6Q.{u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M]
        (K : oz 3 M),
        ∃ B : ℝ, 0 ≤ B ∧ B < C ∧ ∀ x : M,
          0 < (K.flow.connection 0).aF x ∧
          aje (K.flow.metric 0) (K.flow.connection 0) x ≤
            B * (K.flow.connection 0).aF x ^ (3 / 2 : ℝ) ∧
          |(K.flow.connection 0).laplacian (K.flow.connection 0).aF x +
              2 * (K.flow.connection 0).z6 x| ≤
            B * (K.flow.connection 0).aF x ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := pa2 P.todS5
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K
  obtain ⟨B, hB, hBC, aKL⟩ := hbound K
  refine ⟨B, hB, hBC, ?_⟩
  intro x
  obtain ⟨hpos, oR, d, hd, htime⟩ := aKL 0 le_rfl x
  refine ⟨hpos, oR, ?_⟩
  have heq := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv (Iic 0) hd
    (P.ay4 M (Iic 0) K.flow 0 (by simp) x)
  rwa [heq] at htime
theorem v7V
    (P : a6Q.{u}) :
    ∃ l8 C kappa : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      0 < C ∧ 0 < kappa ∧ C⁻¹ < kappa ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M]
        (K : oz 3 M) (S : RiemannianMetric.aHG (K.flow.metric 0))
        {epsilon D R : ℝ} (G : a9e K S epsilon D R),
        ¬ Qi (univ : Set M) → epsilon ≤ l8 →
        ∃ radius : M → ℝ, ∀ p ∈ interior (G.inside \ G.b9.adU.carrier),
          0 < radius p ∧
          aem (K.flow.metric 0) (K.flow.connection 0)
            ((K.flow.metric 0).ball p (radius p)) = (radius p)⁻¹ ^ 2 ∧
          closure ((K.flow.metric 0).ball p (radius p)) ⊆
            G.inside ∪ G.b9.adU.carrier ∧
          Qi (closure ((K.flow.metric 0).ball p (radius p))) ∧
          ENNReal.ofReal (kappa * radius p ^ 3) ≤
            m7 (K.flow.metric 0) ((K.flow.metric 0).ball p (radius p)) := by
  obtain ⟨l8, aIk, cQ, ahJ⟩ := paW.{u}
  obtain ⟨C, kappa, hC, aaS, hstrict, z9⟩ := paV P
  refine ⟨l8, C, kappa, aIk, cQ, hC, aaS, hstrict, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K S epsilon D R G amp hepsilon
  have hscalar (x : M) : 0 < (K.flow.connection 0).aF x := by
    obtain ⟨N⟩ := P.normalization M K x 0 le_rfl
    exact N.baS ▸ N.iO
  let radius := bF4 (K.flow.metric 0) (K.flow.connection 0)
    (K.complete 0 le_rfl) hscalar
  have hspec := c10 (K.flow.metric 0) (K.flow.connection 0)
    (K.complete 0 le_rfl) hscalar
  refine ⟨radius, ?_⟩
  intro p hp
  have hpA := (interior_subset hp).1
  obtain ⟨hsubset, hcompact⟩ := ahJ (K.flow.metric 0) (K.flow.connection 0)
    (K.complete 0 le_rfl) G.b9.adU
    (G.b9.aZU.trans_le hepsilon) G.inside G.cl3
    G.dDi p hpA (radius p) (hspec p).1 (hspec p).2
  exact ⟨(hspec p).1, (hspec p).2, hsubset, hcompact,
    z9 K amp 0 le_rfl p (radius p) (hspec p).1 (hspec p).2⟩
theorem pa3
    (P : a6Q.{u}) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M]
        (K : oz 3 M) (S : RiemannianMetric.aHG (K.flow.metric 0))
        {epsilon D : ℝ} (G : a9e K S epsilon D R),
        ¬ Qi (univ : Set M) →
        ∃ B : ℝ, B < C ∧
          ∀ x ∈ G.inside ∪ G.b9.adU.carrier,
          ∀ y ∈ G.inside ∪ G.b9.adU.carrier,
            (K.flow.connection 0).aF y ≤
              B * (K.flow.connection 0).aF x := by
  obtain ⟨A, hA, hbound⟩ := jKh P (show 0 < 2 * R by positivity)
  have agt : 0 < A := zero_lt_one.trans hA
  refine ⟨A ^ 2 + 1, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K S epsilon D G amp
  refine ⟨A ^ 2, by linarith, ?_⟩
  intro x hx y hy
  have nW := (hbound K S.center amp x (G.c1g_ball hx)).1
  have apz := (hbound K S.center amp y (G.c1g_ball hy)).2
  have ano : (K.flow.connection 0).aF S.center <
      A * (K.flow.connection 0).aF x := by
    have hm := mul_lt_mul_of_pos_left nW agt
    simpa only [← mul_assoc, mul_inv_cancel₀ agt.ne', one_mul] using hm
  have hm := mul_lt_mul_of_pos_left ano agt
  nlinarith
theorem pa4
    (P : a6Q.{u}) {R : ℝ} (hR : 1 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M]
        (K : oz 3 M) (S : RiemannianMetric.aHG (K.flow.metric 0))
        {epsilon D : ℝ} (G : a9e K S epsilon D R),
        ¬ Qi (univ : Set M) →
        m7 (K.flow.metric 0) (G.inside ∪ G.b9.adU.carrier) <
          ENNReal.ofReal C * ENNReal.ofReal
            (aem (K.flow.metric 0) (K.flow.connection 0)
              (G.inside ∪ G.b9.adU.carrier) ^ (-3 / 2 : ℝ)) := by
  obtain ⟨A, hA, hscalar⟩ := jKh P (show 0 < 2 * R by linarith)
  obtain ⟨v, V, _, hV, z9⟩ :=
    pa5 P (show 1 < 2 * R by linarith)
  have agt : 0 < A := zero_lt_one.trans hA
  refine ⟨V * A ^ (3 / 2 : ℝ), mul_pos hV (Real.rpow_pos_of_pos agt _), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K S epsilon D G amp
  let U := G.inside ∪ G.b9.adU.carrier
  let s := aem (K.flow.metric 0) (K.flow.connection 0) U
  have hpos (x : M) : 0 < (K.flow.connection 0).aF x := by
    obtain ⟨N⟩ := P.normalization M K x 0 le_rfl
    exact N.baS ▸ N.iO
  obtain ⟨agR, c11⟩ := G.gCO hpos (fun x hx =>
    (hscalar K S.center amp x (G.c1g_ball hx)).2.le)
  have aoK := Real.rpow_le_rpow_of_nonpos agR c11
    (show (-3 / 2 : ℝ) ≤ 0 by norm_num)
  have hcancel : A ^ (3 / 2 : ℝ) *
      (A * (K.flow.connection 0).aF S.center) ^ (-3 / 2 : ℝ) =
        (K.flow.connection 0).aF S.center ^ (-3 / 2 : ℝ) := by
    rw [Real.mul_rpow agt.le (hpos S.center).le, ← mul_assoc, ← Real.rpow_add agt]
    norm_num
  have mK : V * (K.flow.connection 0).aF S.center ^ (-3 / 2 : ℝ) ≤
      (V * A ^ (3 / 2 : ℝ)) * s ^ (-3 / 2 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left aoK (Real.rpow_pos_of_pos agt (3 / 2 : ℝ)).le
    rw [hcancel] at hm
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm hV.le
  have hvol := (z9 K S.center (K.dDh amp)).2
  apply ((MeasureTheory.measure_mono G.c1g_ball).trans_lt hvol).trans_le
  rw [← ENNReal.ofReal_mul (mul_pos hV (Real.rpow_pos_of_pos agt _)).le]
  exact ENNReal.ofReal_le_ofReal mK
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
open aaI
private theorem wg7
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
    [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
    (N : d9 g) (hε : N.epsilon ≤ 1 / 1000000)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    {h : RiemannianMetric 3 (Qa ℝ (Fin 3))} (D : aO h)
    (heq : h.jd =ᶠ[𝓝 0] N.bv2 q s) :
    |D.aF 0 - 1| ≤ 1000000000000 * N.epsilon := by
  let J := aax h.jd 0
  let J₀ := aax aYb 0
  let δ := 19044 * N.epsilon
  have hNε := N.epsilon_pos
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have aqE : δ ≤ 1 / 2 := by dsimp only [δ]; linarith
  have hscalar (r : ℕ) (hr : r ≤ 2) (i j : Fin 3) :
      ‖iteratedFDeriv ℝ r (fun x => h.jd x
          (afE i) (afE j) -
        aYb x
          (afE i) (afE j)) 0‖ ≤
        2116 * N.epsilon := by
    have he : (fun x => h.jd x
        (afE i) (afE j) -
          aYb x
            (afE i) (afE j)) =ᶠ[𝓝 0]
        (fun x => N.bv2 q s x
          (afE i) (afE j) -
            aYb x
              (afE i) (afE j)) := by
      filter_upwards [heq] with x hx
      rw [hx]
    rw [(he.iteratedFDeriv ℝ r).self_of_nhds]
    exact N.wg0 q hs r hr i j
  obtain ⟨hzero, hone, htwo⟩ := wg8
    (h.afL 0)
    ioe.contDiffAt hscalar
  have hzero' : ‖J.1 - J₀.1‖ ≤ δ := by
    exact hzero.trans_eq (by dsimp only [δ]; ring)
  have cQ : ‖J.1 - aYb 0‖ ≤ 1 / 2 := hzero'.trans aqE
  have hg : ‖J.1‖ ≤ 3 := by
    have hn := norm_add_le (J.1 - J₀.1) J₀.1
    rw [sub_add_cancel] at hn
    have hm := wg9
    change ‖J₀.1‖ ≤ 2 at hm
    linarith only [hn, hm, hzero', aqE]
  have hi := pfj cQ
  have hi₀ := pfk
  have hdi : ‖J.1.inverse - J₀.1.inverse‖ ≤ 2 * δ :=
    (wha cQ).trans
      (mul_le_mul_of_nonneg_left hzero' (by norm_num))
  have cIQ : J₀.2.1 = 0 := wg5
  have fO : ‖J.2.1‖ ≤ δ := by
    have hh : ‖J.2.1 - J₀.2.1‖ ≤ δ := by
      exact hone.trans_eq (by dsimp only [δ]; ring)
    simpa only [cIQ, sub_zero] using hh
  have kJ : ‖J.2.2 - J₀.2.2‖ ≤ δ := by
    exact htwo.trans_eq (by dsimp only [δ]; ring)
  have jLk : ‖J₀.2.2‖ ≤ 1000 :=
    wg6.trans (by norm_num)
  have hbound := whb (J := J) (J₀ := J₀) (δ := δ) (K := 1000)
    hδ (aqE.trans (by norm_num)) hg hi hi₀ hdi
    fO cIQ kJ jLk
  have hJ : nD.bJf J = D.aF 0 := nD.fTh D 0
  have hJ₀ : nD.bJf J₀ = 1 := by
    rw [show J₀ = aax aPd.jd 0 from rfl,
      nD.fTh aPd.a6k,
      jLd]
  rw [hJ, hJ₀] at hbound
  dsimp only [δ] at hbound
  nlinarith only [hbound, hNε]
theorem whc
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
    [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
    (N : d9 g) (D : aO g)
    (hε : N.epsilon ≤ 1 / 1000000) (x : M) (hx : x ∈ N.carrier) :
    |N.scale ^ 2 * D.aF x - 1| ≤ 1000000000000 * N.epsilon := by
  let z := N.dD x
  have hz := N.aa3 x hx
  obtain ⟨h, Dh, heq⟩ := N.gDp z.1 hz.2
  have hbound := wg7 N hε z.1 hz.2 Dh heq
  rw [(N.iob D z.1 hz.2 Dh heq).1] at hbound
  simpa only [z, Prod.mk.eta, N.aif hx] using hbound
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem iof (N N' : d9 g) (q : aZ)
    {s : ℝ} (hs : s ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (hx : N'.cO (q, s) ∈ N.carrier) :
    ContDiffAt ℝ ∞ (fun t : ℝ => (N.dD (N'.cO (q, t))).2) s := by
  have hmap := (N'.acz.contMDiffAt
    (N'.aJf.mem_nhds
      (show (q, s) ∈ N'.acG from ⟨mem_univ _, hs⟩))).comp s
    (contMDiffAt_const.prodMk contMDiffAt_id)
  have hinv := (N.afX.contMDiffAt
    (N.rO.mem_nhds hx)).comp s hmap
  exact (contMDiffAt_snd.comp s hinv).contDiffAt
theorem pfn :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        ∀ (q : aZ) (S : Set ℝ), IsPreconnected S →
        S ⊆ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ →
        (∀ s ∈ S, N'.cO (q, s) ∈ N.carrier) →
          let f := fun t : ℝ => (N.dD (N'.cO (q, t))).2
          (StrictMonoOn f S ∨ StrictAntiOn f S) ∧
          ∀ a ∈ S, ∀ b ∈ S, a ≤ b →
            (0.9 : ℝ) * (b - a) ≤ |f b - f a| ∧
              |f b - f a| ≤ (1.1 : ℝ) * (b - a) := by
  obtain ⟨ε₀, hε₀, cQ, hbounds⟩ := pfq.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hN' q S hS hdom o7
  let f := fun t : ℝ => (N.dD (N'.cO (q, t))).2
  have hsmooth (s : ℝ) (hs : s ∈ S) : ContDiffAt ℝ ∞ f s :=
    N.iof N' q (hdom hs) (o7 s hs)
  have hcont : ContinuousOn f S :=
    fun s hs => (hsmooth s hs).continuousAt.continuousWithinAt
  have hcont' : ContinuousOn (deriv f) S := by
    intro s hs
    exact ((hsmooth s hs).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hderiv (s : ℝ) (hs : s ∈ S) :
      (0.9 : ℝ) ≤ |deriv f s| ∧ |deriv f s| ≤ (1.1 : ℝ) :=
    hbounds N N' hN hN' q (hdom hs) (o7 s hs)
  have hne (s : ℝ) (hs : s ∈ S) : deriv f s ≠ 0 := by
    intro heq
    have h := (hderiv s hs).1
    rw [heq, abs_zero] at h
    norm_num at h
  refine ⟨?_, ?_⟩
  · rcases hS.mapsTo_Ioi_or_Iio hcont' hne with hpos | hneg
    · exact Or.inl (strictMonoOn_of_deriv_pos hS.ordConnected.convex hcont
        (fun s hs => hpos (interior_subset hs)))
    · exact Or.inr (strictAntiOn_of_deriv_neg hS.ordConnected.convex hcont
        (fun s hs => hneg (interior_subset hs)))
  · intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hab
    · simp
    have hI : Icc a b ⊆ S := hS.ordConnected.out ha hb
    obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope f hab (hcont.mono hI)
      (fun s hs => ((hsmooth s (hI (Ioo_subset_Icc_self hs))).differentiableAt
        (by simp)).differentiableWithinAt)
    have hd := hderiv c (hI (Ioo_subset_Icc_self hc))
    have hdiff : 0 < b - a := sub_pos.mpr hab
    have hmul : |f b - f a| = |deriv f c| * (b - a) := by
      rw [heq, abs_div, abs_of_pos hdiff]
      exact (div_mul_cancel₀ _ hdiff.ne').symm
    rw [hmul]
    exact ⟨mul_le_mul_of_nonneg_right hd.1 hdiff.le,
      mul_le_mul_of_nonneg_right hd.2 hdiff.le⟩
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem lCT (N : d9 g)
    {z : e8} (hz : z ∈ N.acG) (v : aiK z) :
    mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD (N.cO z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v) = v := by
  have hh := mfderiv_comp z
    ((N.afX.contMDiffAt
      (N.rO.mem_nhds (N.acj hz))).mdifferentiableAt (by simp))
    ((N.acz.contMDiffAt
      (N.aJf.mem_nhds hz)).mdifferentiableAt (by simp))
  have heq : N.dD ∘ N.cO =ᶠ[𝓝 z] id := by
    filter_upwards [N.aJf.mem_nhds hz] with y hy
    exact N.aib hy
  rw [heq.mfderiv_eq, mfderiv_id] at hh
  exact (congrArg (fun L => L v) hh).symm
theorem jLm (N : d9 g) {a : ℝ}
    (ha : a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Ql (𝓡 2) (𝓡 3) ∞ (fun q : aZ => N.cO (q, a)) := by
  intro q
  exact (N.acz.contMDiffAt
    (N.aJf.mem_nhds ⟨mem_univ q, ha⟩)).comp q
    (contMDiffAt_id.prodMk contMDiffAt_const)
private theorem whx (N N' : d9 g)
    (q : aZ) {a : ℝ} (ha : a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (hx : N'.cO (q, a) ∈ N.carrier) (v : Qh (𝓡 2) q) :
    mfderiv (𝓡 2) (𝓡 2)
      (fun p : aZ => (N.dD (N'.cO (p, a))).1) q v =
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD
        (N'.cO (q, a))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO (q, a) (v, 0))).1 := by
  have hmap := (N'.acz.contMDiffAt
    (N'.aJf.mem_nhds
      (show (q, a) ∈ N'.acG from ⟨mem_univ _, ha⟩))).mdifferentiableAt (by simp)
  have hinv := (N.afX.contMDiffAt
    (N.rO.mem_nhds hx)).mdifferentiableAt (by simp)
  have hpair := (hasMFDerivAt_id (I := 𝓡 2) q).prodMk
    (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) a q)
  have hcomp := hinv.hasMFDerivAt.comp q (hmap.hasMFDerivAt.comp q hpair)
  have hfst := (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))
    (N.dD (N'.cO (q, a)))).comp q hcomp
  exact congrArg (fun L => L v) hfst.mfderiv
theorem lFE :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        ∀ {a : ℝ}, a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ →
        (∀ q : aZ, N'.cO (q, a) ∈ N.carrier) →
          ∃ h : aZ → ℝ, Qj h ∧
            (∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∧
            range (fun q : aZ => N'.cO (q, a)) =
              range (fun q => N.cO (q, h q)) := by
  obtain ⟨ε₀, hε₀, cQ, hbounds⟩ := pft.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hN' a ha hmem
  apply N.lFF
    (fun q : aZ => N'.cO (q, a))
    (N'.jLm ha).continuous hmem
  apply IsLocalDiffeomorph.isLocalHomeomorph (I := 𝓡 2) (J := 𝓡 2) (n := ∞)
  apply Poincare.cd8
  · have hinv : Ql (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : aZ => N.dD (N'.cO (q, a))) := by
      intro q
      exact (N.afX.contMDiffAt
        (N.rO.mem_nhds (hmem q))).comp q (N'.jLm ha q)
    exact contMDiff_fst.comp hinv
  · intro q
    let A := mfderiv (𝓡 2) (𝓡 2)
      (fun p : aZ => (N.dD (N'.cO (p, a))).1) q
    have hinj : Function.Injective A := by
      apply (injective_iff_map_eq_zero A).mpr
      intro v hv
      let x := N'.cO (q, a)
      let z := N.dD x
      let w := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO (q, a) (v, 0)
      let u := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x w
      let B := (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N'.dD x).comp
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z)
      have hx : x ∈ N.carrier := hmem q
      have hz' : (q, a) ∈ N'.acG := ⟨mem_univ _, ha⟩
      have hu : u.1 = 0 := by
        have h := N.whx N' q ha hx v
        exact h.symm.trans hv
      have wL : B u = (v, 0) := by
        change mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N'.dD x
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u) = _
        rw [N.c1h hx w]
        exact N'.lCT hz' (v, 0)
      have hB : (B (0, 1)).2 ≠ 0 := by
        have h := (hbounds N' N hN' hN x ⟨N'.acj hz', hx⟩).1
        change (0.9 : ℝ) ≤ |(B (0, 1)).2| at h
        intro heq
        rw [heq, abs_zero] at h
        norm_num at h
      have hueq : u = u.2 • (0, 1) := by
        change u = (u.2 • (0 : EuclideanSpace ℝ (Fin 2)), u.2 * (1 : ℝ))
        simp only [smul_zero, mul_one]
        apply Prod.ext
        · exact hu
        · rfl
      have hprod : u.2 * (B (0, 1)).2 = 0 := by
        have h := congrArg Prod.snd wL
        rw [hueq, map_smul] at h
        exact h
      have hu2 : u.2 = 0 := (mul_eq_zero.mp hprod).resolve_right hB
      have iog : u = 0 := Prod.ext hu hu2
      rw [iog, map_zero] at wL
      exact (congrArg Prod.fst wL).symm
    let : FiniteDimensional ℝ (Qh (𝓡 2) q) := by
      unfold TangentSpace
      infer_instance
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj⟩
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
theorem fS9 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        (closure N.carrier ∩ closure N'.carrier).Nonempty →
          (0.99 : ℝ) * N.scale ≤ N'.scale ∧ N'.scale ≤ (1.01 : ℝ) * N.scale := by
  obtain ⟨ε₀, hε₀, cQ, adh⟩ := jLo.{u}
    (show (0 : ℝ) < 1 / 1000 by norm_num)
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hN' ⟨x, hx, hx'⟩
  have hs := abs_le.mp (adh N N.connection hN x hx)
  have ht := abs_le.mp (adh N' N.connection hN' x hx')
  have hQ : 0 < N.connection.aF x := by
    by_contra h
    have hmul := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N.scale) (le_of_not_gt h)
    linarith
  constructor
  · apply (sq_le_sq₀ (mul_nonneg (by norm_num) N.iO.le) N'.iO.le).mp
    apply (mul_le_mul_iff_left₀ hQ).mp
    nlinarith
  · apply (sq_le_sq₀ N'.iO.le (mul_nonneg (by norm_num) N.iO.le)).mp
    apply (mul_le_mul_iff_left₀ hQ).mp
    nlinarith
theorem lFD
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    [Qe M] [Qf M] [T2Space M] [T3Space M]
    {g : RiemannianMetric 3 M} (N : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    {x y : M} (hx : x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹))
    (hy : y ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) :
    g.edist x y ≤ ENNReal.ofReal ((0.51 : ℝ) * N.scale * N.epsilon⁻¹) := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qh (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  exact closure_minimal (fun z hz => N.pfv hε hz hy)
    (isClosed_le (continuous_id.edist continuous_const) continuous_const) hx
theorem gDq :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon = N.epsilon →
        (closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ∩ N'.lK).Nonempty →
          closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ⊆ N'.carrier := by
  obtain ⟨ε₁, hε₁, _, jg⟩ := fS9.{u}
  refine ⟨min ε₁ (1 / 1000), lt_min hε₁ (by norm_num), min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hε heq ⟨x, hx, hx'⟩ y hy
  have cQ : N.epsilon ≤ 1 / 1000 := hε.trans (min_le_right _ _)
  have hN : N.epsilon ≤ ε₁ := hε.trans (min_le_left _ _)
  have hs := (jg N N' hN (heq ▸ hN)
    ⟨x, closure_mono (N.bW9 _ _) hx,
      subset_closure (N'.abQ hx')⟩).1
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have j4 : g.edist N'.center y ≤
      ENNReal.ofReal ((2 * Real.pi) * N'.scale) +
        ENNReal.ofReal ((0.51 : ℝ) * N.scale * N.epsilon⁻¹) := by
    have hcomm : g.edist x y = g.edist y x := Manifold.riemannianEDist_comm
    calc
      _ ≤ g.edist N'.center x + g.edist x y := Manifold.riemannianEDist_triangle
      _ ≤ _ := add_le_add
        (N'.bR1 N'.aay hx')
        (hcomm ▸ lFD N cQ hy hx)
  by_contra hout
  have jG := N'.dbv (heq ▸ cQ) hout
  rw [heq] at jG
  have dlq := N.iO
  have igE := N'.iO
  have hepsilon := N.epsilon_pos
  have hinv : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hepsilon).mpr
    linarith
  have hnum : (2 * Real.pi) * N'.scale + (0.51 : ℝ) * N.scale * N.epsilon⁻¹ <
      (0.99 : ℝ) * N'.scale * N.epsilon⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_right hs (inv_pos.mpr hepsilon).le
    have h2 := mul_le_mul_of_nonneg_right Real.pi_le_four igE.le
    have h3 := mul_le_mul_of_nonneg_left hinv igE.le
    nlinarith [mul_pos dlq (inv_pos.mpr hepsilon)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at j4
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hnum
  exact (not_lt_of_ge (jG.trans j4)) hlt
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem fOb (N : d9 g)
    {z : e8} (hz : z ∈ N.acG) :
    Function.Injective
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z) := by
  let Φ : Qs ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 M ∞ := {
    toPartialEquiv := N.aMz.toPartialEquiv
    open_source := N.aJf
    open_target := N.rO
    contMDiffOn_toFun := N.acz
    contMDiffOn_invFun := N.afX }
  have hΦ := Φ.isLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ hz
  exact (hΦ.mfderivToContinuousLinearEquiv (by simp)).injective
theorem vbJ (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) (v : Qh (𝓡 3) x) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (N.dD x)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v) = v := by
  have hm := (N.acz.contMDiffAt
    (N.aJf.mem_nhds (N.aa3 x hx))).mdifferentiableAt
      (by simp)
  have hi := (N.afX.contMDiffAt
    (N.rO.mem_nhds hx)).mdifferentiableAt (by simp)
  have heq : N.cO ∘ N.dD =ᶠ[𝓝 x] id := by
    filter_upwards [N.rO.mem_nhds hx] with y hy
    exact N.aif hy
  have hcomp := mfderiv_comp x hm hi
  rw [heq.mfderiv_eq, mfderiv_id] at hcomp
  exact (congrArg (fun L => L v) hcomp).symm
theorem oQh
    (N N' : d9 g) {t : ℝ} (ht : t ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (hsub : ∀ q : aZ, N'.cO (q, t) ∈ N.carrier)
    (adx : ∀ q : aZ,
      mvfderiv (𝓡 3) (fun y => (N'.dD y).2)
        (N'.cO (q, t))
        (N.aMA (N'.cO (q, t))) ≠ 0) :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞
      (fun q : aZ => (N.dD (N'.cO (q, t))).1) := by
  have hj := (N'.lmA ht).contMDiff
  have hc := N.afX.comp_contMDiff hj hsub
  apply Poincare.cd8
    (contMDiff_fst.comp hc)
  intro q
  let x := N'.cO (q, t)
  let B : (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO (q, t)
  let C : Qa ℝ (Fin 3) →L[ℝ] (Qa ℝ (Fin 2) × ℝ) :=
    mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x
  let A : (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (N.dD x)
  let D := mfderiv (𝓡 2) (𝓡 2)
    (fun p : aZ => (N.dD (N'.cO (p, t))).1) q
  have hinj : Function.Injective D := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hm := (N'.acz.contMDiffAt
      (N'.aJf.mem_nhds
        (show (q, t) ∈ N'.acG from ⟨mem_univ q, ht⟩))).mdifferentiableAt (by simp)
    have hi := (N.afX.contMDiffAt
      (N.rO.mem_nhds (hsub q))).mdifferentiableAt (by simp)
    have hpair : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun p : aZ => (p, t)) q :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have fO : (C (B (v, 0))).1 = 0 := by
      have hd : D v = (C (B (v, 0))).1 := by
        change (mfderiv (𝓡 2) (𝓡 2)
          (Prod.fst ∘ (N.dD ∘
            (N'.cO ∘ (fun p : aZ => (p, t))))) q) v = _
        rw [mfderiv_comp q mdifferentiableAt_fst (hi.comp q (hm.comp q hpair)),
          mfderiv_comp q hi (hm.comp q hpair), mfderiv_comp q hm hpair,
          mfderiv_prod_left, mfderiv_fst]
        rfl
      exact hd.symm.trans hv
    let c : ℝ := (C (B (v, 0))).2
    have hCu : C (B (v, 0)) = (0, c) := Prod.ext fO rfl
    have hu : B (v, 0) = (c * N.scale) • N.aMA x := by
      calc
        B (v, 0) = A (C (B (v, 0))) :=
          (N.vbJ (hsub q) (B (v, 0))).symm
        _ = A (0, c) := congrArg A hCu
        _ = c • A (0, 1) := by rw [← map_smul]; simp
        _ = (c * N.scale) • N.aMA x := by
          change c • A (0, 1) = (c * N.scale) • (N.scale⁻¹ • A (0, 1))
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ N.iO.ne', mul_one]
    have hz := N'.jB0 (z := (q, t)) ⟨mem_univ q, ht⟩ (v, 0)
    change mvfderiv (𝓡 3) (fun y => (N'.dD y).2) x (B (v, 0)) = 0 at hz
    rw [hu, map_smul, smul_eq_mul] at hz
    have hc0 : c = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
      (adx q))).resolve_right N.iO.ne'
    have hu0 : B (v, 0) = 0 := by rw [hu, hc0, zero_mul, zero_smul]
    have hv0 : (v, (0 : ℝ)) = 0 :=
      N'.fOb ⟨mem_univ q, ht⟩ (hu0.trans B.map_zero.symm)
    exact congrArg Prod.fst hv0
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hinj⟩
theorem dRi :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qe M] [Qf M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB →
      ∀ t ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹,
      (∀ q : aZ, N'.cO (q, t) ∈ N.carrier) →
      (∃ h : aZ → ℝ, Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
        (∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∧
        range (fun q => N.cO (q, h q)) =
          range (fun q => N'.cO (q, t))) ∧
      at2 N.carrier N.lK
        (range (fun q => N'.cO (q, t))) := by
  obtain ⟨oB, hpos, hcap, adx⟩ := oQg.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' t ht hsub
  have hlocal := N.oQh N' ht hsub
    (fun q => (adx N N' hN hN' (N'.cO (q, t)) (hsub q)
      (N'.acj ⟨mem_univ q, ht⟩)).1)
  exact ⟨N.oQx N' ht hsub hlocal,
    N.vbj N' ht hsub hlocal⟩
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter PoincareMT.adN PoincareMT.aaI
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {epsilon : ℝ}
  (F : ℕ → uO.{u}) (t : ℕ → ℝ)
  (S : ∀ i, zS (F i) (t i) epsilon)
  (H : ∀ i, btv (C := (F i).slice (t i))
    (U := ak9 (S i)) (J := bfO)
    (a7Y (S i)) (zS.bqX (S i)))
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2400000 in
theorem vgu
    (P : kD.{u}) (V : Set E) (hV : IsOpen V) [Nonempty V]
    (e : ∀ i, V → ak9 (S i))
    (L : cge
      (fun i => zS.cgt (S i) (H i)) V hV e)
    (he : letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e i))
    (ab5 : ∀ i, dnj (F i))
    {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ i s, s ∈ Icc (-(1 / 8 : ℝ)) 0 → ∀ x : ak9 (S i),
      ((zS.cgt (S i) (H i)).connection s).iQ
        x ≤ K)
    (hQ : Tendsto (fun i => (S i).scale⁻¹ ^ 2) atTop atTop) :
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ s ∈ Icc (-(1 / 8 : ℝ)) 0, ∀ x : V,
      (L.flow.connection s).aaO x := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  intro s hs x
  apply (L.flow.connection s).lol
    (L.flow.connection s).dBG x
  intro v w
  let f (k : ℕ) := aeT (fun _ : Unit => V) (fun _ => hV)
    (i := ()) (e (L.subsequence k))
  let g (k : ℕ) :=
    (zS.cgt
      (S (L.subsequence k)) (H (L.subsequence k))).metric s
  let loA (k : ℕ) := mfderiv (𝓡 3) (𝓡 3) (f k) x v
  let loB (k : ℕ) := mfderiv (𝓡 3) (𝓡 3) (f k) x w
  have a1B : Tendsto (fun k => (S (L.subsequence k)).scale⁻¹ ^ 2) atTop atTop :=
    hQ.comp L.ahP.tendsto_atTop
  have zL : Tendsto (fun k => zS.fhg
      (S (L.subsequence k)) s hs (f k x)) atTop (𝓝 0) :=
    vgv P
      (fun k => F (L.subsequence k)) (fun k => t (L.subsequence k))
      (fun k => S (L.subsequence k)) (fun k => H (L.subsequence k))
      (fun k => ab5 (L.subsequence k)) hK
      (fun k a ha y => kq (L.subsequence k) a ha y) a1B
      (fun _ => s) (fun _ => hs) (fun k => f k x)
  have hcoeff : Tendsto (fun k => (g k).c7 (f k) x) atTop
      (𝓝 (L.coefficients (s, x))) := by
    simpa only [aax] using
      (L.fNP (by norm_num) he s hs x.property).fst_nhds
  have heval (a b : E) : Tendsto (fun k => (g k).c7 (f k) x a b)
      atTop (𝓝 (L.coefficients (s, x) a b)) :=
    ((ContinuousLinearMap.apply ℝ ℝ b).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (_ →L[ℝ] ℝ) a).continuous.tendsto _).comp hcoeff)
  have acN : Tendsto (fun k => M04.aj1 (g k) (f k x) (loA k) (loB k))
      atTop (𝓝 (L.coefficients (s, x) v v * L.coefficients (s, x) w w -
        L.coefficients (s, x) v w ^ 2)) :=
    ((heval v v).mul (heval w w)).sub ((heval v w).pow 2)
  have jG : Tendsto
      (fun k => -zS.fhg
        (S (L.subsequence k)) s hs (f k x) *
          M04.aj1 (g k) (f k x) (loA k) (loB k)) atTop (𝓝 0) := by
    simpa only [neg_zero, zero_mul] using zL.neg.mul acN
  exact le_of_tendsto_of_tendsto jG
    (L.jA5 (by norm_num) he s hs x v w v w)
    (Eventually.of_forall fun k => zS.vgw
      (S (L.subsequence k)) (H (L.subsequence k)) P s hs (f k x) (loA k) (loB k))
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2400000 in
theorem vgx
    (P : kD.{u}) {R rho : ℝ} (jD : 0 < rho) (atx : 2 * rho < R)
    (dQ : ∀ i, PartialDiffeomorph (𝓡 3) (𝓡 3) E (ak9 (S i)) ∞)
    (hsource : ∀ i, (dQ i).source = Metric.ball 0 R)
    (hzero : ∀ i, dQ i 0 = baF (S i))
    (horth : ∀ i v w, ((zS.aRk
      (S i) (H i)).metric 0).c7
      (dQ i) 0 v w = inner ℝ v w)
    (ab5 : ∀ i, dnj (F i))
    {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ i s, s ∈ Icc (-(1 / 8 : ℝ)) 0 → ∀ x : ak9 (S i),
      ((zS.cgt (S i) (H i)).connection s).iQ
        x ≤ K)
    (hQ : Tendsto (fun i => (S i).scale⁻¹ ^ 2) atTop atTop)
    (L : letI : Nonempty (Metric.ball (0 : E) rho) := ⟨⟨0, Metric.mem_ball_self jD⟩⟩
      cge
        (fun i => zS.cgt (S i) (H i))
        (Metric.ball 0 rho) Metric.isOpen_ball (fun i x => dQ i x)) :
    letI : Nonempty (Metric.ball (0 : E) rho) := ⟨⟨0, Metric.mem_ball_self jD⟩⟩
    letI := (Metric.isOpen_ball : IsOpen (Metric.ball (0 : E) rho)).isOpenEmbedding_subtypeVal
      |>.singletonChartedSpace
    letI := (Metric.isOpen_ball : IsOpen (Metric.ball (0 : E) rho)).isOpenEmbedding_subtypeVal
      |>.isManifold_singleton (I := 𝓡 3) (n := ∞)
    (∀ s ∈ Icc (-(1 / 8 : ℝ)) 0, ∀ x : Metric.ball (0 : E) rho,
      (L.flow.connection s).aaO x) ∧
    (L.flow.connection 0).aF ⟨0, Metric.mem_ball_self jD⟩ = 1 ∧
    ∀ v w : E, (L.flow.metric 0).inner ⟨0, Metric.mem_ball_self jD⟩ v w = inner ℝ v w := by
  classical
  let V : Set E := Metric.ball 0 rho
  let hV : IsOpen V := Metric.isOpen_ball
  let : Nonempty V := ⟨⟨0, Metric.mem_ball_self jD⟩⟩
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  let e : ∀ i, V → ak9 (S i) := fun i x => dQ i x
  let x0 : V := ⟨0, Metric.mem_ball_self jD⟩
  have hVU : V ⊆ Metric.ball 0 R := Metric.ball_subset_ball (by linarith)
  have he : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e i) := by
    intro i x
    exact (Poincare.bHw (𝓡 3) V hV ∞ x).comp
      (𝓡 3) (ak9 (S i))
      ((dQ i).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ((hsource i).symm ▸ hVU x.property))
  have htime : (0 : ℝ) ∈ Icc (-(1 / 8 : ℝ)) 0 := by norm_num
  refine ⟨vgu
    F t S H P V hV e L he ab5 hK kq hQ, ?_, ?_⟩
  · have loC (i : ℕ) :
        ((zS.cgt (S i) (H i)).connection 0).aF
          (dQ i 0) = 1 := by
      change ((zS.aRk (S i) (H i)).connection 0).aF
        (dQ i 0) = 1
      rw [hzero i]
      exact zS.oSY (S i) (H i)
    have hconv := L.u7D (by norm_num) he 0 htime x0
    have hconst : Tendsto
        (fun k => ((zS.cgt
          (S (L.subsequence k)) (H (L.subsequence k))).connection 0).aF
            (dQ (L.subsequence k) 0)) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun k => (loC (L.subsequence k)).symm
    exact tendsto_nhds_unique hconv hconst
  · intro v w
    have u7 (i : ℕ) :
        aeT (fun _ : Unit => V) (fun _ => hV) (i := ()) (e i) =ᶠ[𝓝 (0 : E)]
          (dQ i) :=
      Filter.mem_of_superset (hV.mem_nhds (Metric.mem_ball_self jD))
        (fun y hy => a6H (fun _ : Unit => V) (fun _ => hV)
          (e i) ⟨y, hy⟩)
    have ifx (i : ℕ) :
        ((zS.cgt (S i) (H i)).metric 0).c7
            (aeT (fun _ : Unit => V) (fun _ => hV) (i := ()) (e i))
            0 v w = inner ℝ v w := by
      change ((zS.aRk (S i) (H i)).metric 0).c7
        _ 0 v w = _
      rw [((zS.aRk
        (S i) (H i)).metric 0).esS₉₉
        (u7 i)]
      exact horth i v w
    have hconv := L.fgz (by norm_num) he 0 htime x0 v w
    have hconst : Tendsto
        (fun k => ((zS.cgt
          (S (L.subsequence k)) (H (L.subsequence k))).metric 0).c7
            (aeT (fun _ : Unit => V) (fun _ => hV)
              (i := ()) (e (L.subsequence k))) 0 v w) atTop (𝓝 (inner ℝ v w)) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun k => (ifx (L.subsequence k)).symm
    exact tendsto_nhds_unique hconv hconst
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem vrT :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        ∀ s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹,
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∃ (r : ℝ) (D : Diffeomorph CylModel CylModel
            e8 e8 ∞),
          0 < r ∧ (∀ p : e8, (D p).2 = p.2) ∧
          ∀ t : ℝ, |t| < r →
            s + t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ ∧
            (∀ q : aZ, B.cO (q, s + t) ∈ A.carrier) ∧
            ∀ q : aZ,
              (D (q, t)).1 = (A.dD (B.cO (q, s + t))).1 := by
  obtain ⟨ε₀, hε₀, bvP, aAx⟩ := oWa.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc
  obtain ⟨R, hR, ad6⟩ := A.lr7 B hs hc
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : 2 * r < R := by dsimp [r]; linarith
  let b : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  let σ : ℝ → ℝ := fun t => s + t * b t
  have hσ : Qp ℝ ∞ σ := contDiff_const.add (contDiff_id.mul b.contDiff)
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
  choose f hf using fun t => aAx A B hA hB (hbound t) (aor t)
  have bMa : Ql CylModel (𝓡 2) ∞
      (fun p : e8 => f p.2 p.1) := by
    have heq : (fun p : e8 => f p.2 p.1) =
        fun p => (A.dD (B.cO (p.1, σ p.2))).1 :=
      funext fun p => hf p.2 p.1
    rw [heq]
    have jU : Ql CylModel CylModel ∞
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
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem lr3 (N N' : d9 g) (q : aZ)
    {s : ℝ} (hs : s ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (hx : N'.cO (q, s) ∈ N.carrier) :
    ContDiffAt ℝ ∞ (fun t : ℝ => (N.dD (N'.cO (q, t))).2) s := by
  have hmap := (N'.acz.contMDiffAt
    (N'.aJf.mem_nhds
      (show (q, s) ∈ N'.acG from ⟨mem_univ _, hs⟩))).comp s
    (contMDiffAt_const.prodMk contMDiffAt_id)
  have hinv := (N.afX.contMDiffAt
    (N.rO.mem_nhds hx)).comp s hmap
  exact (contMDiffAt_snd.comp s hinv).contDiffAt
theorem oWh :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        ∀ (q : aZ) (S : Set ℝ), IsPreconnected S →
        S ⊆ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ →
        (∀ s ∈ S, N'.cO (q, s) ∈ N.carrier) →
          let f := fun t : ℝ => (N.dD (N'.cO (q, t))).2
          (StrictMonoOn f S ∨ StrictAntiOn f S) ∧
          ∀ a ∈ S, ∀ b ∈ S, a ≤ b →
            (0.9 : ℝ) * (b - a) ≤ |f b - f a| ∧
              |f b - f a| ≤ (1.1 : ℝ) * (b - a) := by
  obtain ⟨ε₀, hε₀, cQ, hbounds⟩ := oWe.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hN' q S hS hdom o7
  let f := fun t : ℝ => (N.dD (N'.cO (q, t))).2
  have hsmooth (s : ℝ) (hs : s ∈ S) : ContDiffAt ℝ ∞ f s :=
    N.lr3 N' q (hdom hs) (o7 s hs)
  have hcont : ContinuousOn f S :=
    fun s hs => (hsmooth s hs).continuousAt.continuousWithinAt
  have hcont' : ContinuousOn (deriv f) S := by
    intro s hs
    exact ((hsmooth s hs).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hderiv (s : ℝ) (hs : s ∈ S) :
      (0.9 : ℝ) ≤ |deriv f s| ∧ |deriv f s| ≤ (1.1 : ℝ) :=
    hbounds N N' hN hN' q (hdom hs) (o7 s hs)
  have hne (s : ℝ) (hs : s ∈ S) : deriv f s ≠ 0 := by
    intro heq
    have h := (hderiv s hs).1
    rw [heq, abs_zero] at h
    norm_num at h
  refine ⟨?_, ?_⟩
  · rcases hS.mapsTo_Ioi_or_Iio hcont' hne with hpos | hneg
    · exact Or.inl (strictMonoOn_of_deriv_pos hS.ordConnected.convex hcont
        (fun s hs => hpos (interior_subset hs)))
    · exact Or.inr (strictAntiOn_of_deriv_neg hS.ordConnected.convex hcont
        (fun s hs => hneg (interior_subset hs)))
  · intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hab
    · simp
    have hI : Icc a b ⊆ S := hS.ordConnected.out ha hb
    obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope f hab (hcont.mono hI)
      (fun s hs => ((hsmooth s (hI (Ioo_subset_Icc_self hs))).differentiableAt
        (by simp)).differentiableWithinAt)
    have hd := hderiv c (hI (Ioo_subset_Icc_self hc))
    have hdiff : 0 < b - a := sub_pos.mpr hab
    have hmul : |f b - f a| = |deriv f c| * (b - a) := by
      rw [heq, abs_div, abs_of_pos hdiff]
      exact (div_mul_cancel₀ _ hdiff.ne').symm
    rw [hmul]
    exact ⟨mul_le_mul_of_nonneg_right hd.1 hdiff.le,
      mul_le_mul_of_nonneg_right hd.2 hdiff.le⟩
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem lr2 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        ∀ {s : ℝ}, s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ →
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∃ h : aZ → ℝ,
          Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
          (∀ q, h q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹) ∧
          range (fun q : aZ => B.cO (q, s)) =
            range (fun q : aZ => A.cO (q, h q)) ∧
          at2 A.carrier A.lK
            (range (fun q : aZ => B.cO (q, s))) := by
  obtain ⟨ε₀, hε₀, cQ, aAx⟩ := oWa.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc
  obtain ⟨e, he⟩ := aAx A B hA hB hs hc
  let h : aZ → ℝ :=
    fun q => (A.dD (B.cO (e.symm q, s))).2
  have hh : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ h := by
    have jU : Ql (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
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
end PoincareMT.d9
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
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
theorem o0J (H : alT G T τ x E)
    {Z : G.Horizontal x} (hZ : Z ∈ H.carrier) :
    aQx G T 0 τ x (H.ahe Z).val =
      E.action Z (Real.sqrt τ) / (2 * Real.sqrt τ) := by
  have hs := Real.sqrt_pos.mpr H.ai5
  have ajQ : caV G T ((Real.sqrt τ) ^ 2) x E Z := by
    simpa only [Real.sq_sqrt H.ai5.le] using
      eQy E ((H.bAB Z).mp hZ)
  have hmin := fh2 E hs (H.awG Z hZ) ajQ
  have ahv := E.fNx Z (Real.sqrt τ) (H.awG Z hZ) hs hmin
  rw [Real.sq_sqrt H.ai5.le] at ahv
  rw [H.bPn Z hZ, H.cgc Z hZ, ← ahv]
  exact E.c0M Z (Real.sqrt τ) (H.awG Z hZ) hs
theorem vGD
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (H : alT G T τ x E) :
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    ContMDiffOn (𝓘(ℝ, G.Horizontal x)) (𝓘(ℝ, ℝ)) ∞
      (fun Z => E.action Z (Real.sqrt τ) / (2 * Real.sqrt τ)) H.carrier := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have ha := (ih8 jo j5 E).comp
    (contMDiff_id.prodMk (contMDiff_const (c := Real.sqrt τ))).contMDiffOn
    (fun Z hZ => ⟨H.awG Z hZ, Real.sqrt_pos.mpr H.ai5⟩)
  exact ha.div₀ (contMDiffOn_const (c := 2 * Real.sqrt τ))
    (fun _ _ => (mul_pos zero_lt_two (Real.sqrt_pos.mpr H.ai5)).ne')
theorem o0K
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (H : alT G T τ x E) :
    Qk (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun q : (G.slices (T - τ)).Point => aQx G T 0 τ x q.val)
      (H.ahe '' H.carrier) := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  let e := d9f H
  have h := (vGD jo j5 H).comp
    (o0L H) (fun q hq => e.map_target hq)
  apply h.congr
  intro q hq
  have heq : H.ahe (e.symm q) = q := e.right_inv hq
  exact (congrArg (fun r : (G.slices (T - τ)).Point =>
    aQx G T 0 τ x r.val) heq).symm.trans
      (o0J H (e.map_target hq))
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₀ τ : ℝ} {x : G.Point}
theorem lul
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (H₀ : alT G T τ₀ x E)
    {Z : G.Horizontal x} (hZ : Z ∈ H₀.carrier) {c : ℝ} (hc : c ∈ Ioo 0 (Real.sqrt τ₀)) :
    (Z, c) ∈ aFx G E := by
  let U := H₀.carrier ×ˢ Ioo 0 (Real.sqrt τ₀)
  have hU : IsOpen U := H₀.rO.prod isOpen_Ioo
  have r7 : U ⊆ fPL G E := by
    rintro ⟨W, s⟩ ⟨hW, hs⟩
    have hτs : 0 < s ^ 2 := sq_pos_of_pos hs.1
    have hlt : s ^ 2 < τ₀ := by
      have h := (sq_lt_sq₀ hs.1.le (Real.sqrt_nonneg τ₀)).mpr hs.2
      simpa only [Real.sq_sqrt H₀.ai5.le] using h
    have aBd := lwN v8 jo j5 E hτs hlt
      ((H₀.bAB W).mp hW)
    obtain ⟨H⟩ := lwO E hτs ⟨W, aBd.choose⟩
    exact ⟨s ^ 2, H, hτs, (H.bAB W).mpr aBd, (Real.sqrt_sq hs.1.le).symm⟩
  exact ⟨r7 ⟨hZ, hc⟩, U, hU, ⟨hZ, hc⟩, fun _ hz => r7 hz.1⟩
theorem vGt
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (H₀ : alT G T τ₀ x E)
    (hτ : 0 < τ) (hlt : τ < τ₀) (_hallowed : T - τ ∈ I.domain)
    (Z : G.Horizontal x) (hZ : Z ∈ H₀.carrier) :
    ∃ H : alT G T τ x E,
      Z ∈ H.carrier ∧ (Z, Real.sqrt τ) ∈ aFx G E := by
  have aBd := lwN v8 jo j5 E hτ hlt
    ((H₀.bAB Z).mp hZ)
  obtain ⟨H⟩ := lwO E hτ ⟨Z, aBd.choose⟩
  exact ⟨H, (H.bAB Z).mpr aBd,
    lul v8 jo j5 E H₀ hZ
      ⟨Real.sqrt_pos.mpr hτ, Real.sqrt_lt_sqrt hτ.le hlt⟩⟩
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem oYa (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
    (hmin : ajV (E.path Z s hs hpos)) :
    azw G T 0 x (E.gamma Z s) = E.action Z s / (2 * s) := by
  unfold azw
  rw [E.clock Z s hs, sub_sub_cancel, ← E.fNx Z s hs hpos hmin,
    E.c0M Z s hs hpos]
set_option backward.isDefEq.respectTransparency false in
theorem jEI
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) (hz : (Z, s) ∈ aFx G E)
    (hpoint : (E.adZ Z s hs hpos).curve s = E.gamma Z s)
    (V : G.Horizontal (E.gamma Z s)) :
    mvfderiv (gI n) (azw G T 0 x) (E.gamma Z s) V.val =
      G.e9.q8.inner (E.gamma Z s)
        (hpoint ▸ (E.adZ Z s hs hpos).zP s) V / (2 * s) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  obtain ⟨H, hZH⟩ := eQx E hz
  have hbij : Function.Bijective (E.differential Z s hs) := by
    have aBd := (H.bAB Z).mp hZH
    unfold c1m at aBd
    rw [Real.sqrt_sq hpos.le] at aBd
    exact aBd.choose_spec.1
  obtain ⟨W, hWV⟩ := hbij.2 V
  have w8 : HasDerivAt (fun r : ℝ => Z + r • W) W 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add Z
  have hzero : Z + (0 : ℝ) • W = Z := by simp only [zero_smul, add_zero]
  have iJ : (fun r : ℝ => azw G T 0 x (E.gamma (Z + r • W) s))
      =ᶠ[𝓝 0] (fun r => E.action (Z + r • W) s / (2 * s)) := by
    have hU : H.carrier ∈ 𝓝 (Z + (0 : ℝ) • W) := hzero.symm ▸ H.rO.mem_nhds hZH
    filter_upwards [w8.continuousAt.preimage_mem_nhds hU] with r hr
    have akt : (Z + r • W, s) ∈ E.domain := by
      simpa only [Real.sqrt_sq hpos.le] using H.awG _ hr
    have ajQ := eQy E ((H.bAB _).mp hr)
    exact oYa E akt hpos
      (fh2 E hpos akt ajQ)
  have hq : E.gamma Z s ∈ range (fun z : aFx G E => E.gamma z.1.1 z.1.2) :=
    ⟨⟨(Z, s), hz⟩, rfl⟩
  have hl := ((fPO jo j5 E) _ hq).contMDiffAt
    ((eQw E).mem_nhds hq)
  have kN := (iil E hs).mdifferentiableAt (by simp)
  have hcomp := ((hl.mdifferentiableAt (by simp)).hasMFDerivAt.comp Z kN.hasMFDerivAt)
  have adD := hcomp.hasFDerivAt.comp_hasDerivAt_of_eq 0 w8 hzero.symm
  change HasDerivAt (fun r : ℝ => azw G T 0 x (E.gamma (Z + r • W) s))
    (mvfderiv (gI n) (azw G T 0 x) (E.gamma Z s)
      (dof G E.gamma s Z W)) 0 at adD
  rw [← E.d8Y Z s hs W, hWV] at adD
  have ha := oYb v8 jo j5 E Z s hs hpos
  have afT := ha.1.hasMFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 w8 hzero.symm
  have heq := adD.unique ((afT.div_const (2 * s)).congr_of_eventuallyEq iJ)
  obtain ⟨_, hpair⟩ := ha.2 W
  have hp := hpair.trans (congrArg (G.e9.q8.inner (E.gamma Z s)
    (hpoint ▸ (E.adZ Z s hs hpos).zP s)) hWV)
  exact heq.trans (congrArg (fun r : ℝ => r / (2 * s)) hp)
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
  {T b τ : ℝ} {x y : G.Point}
private theorem lt3 {c : ℝ} {Z : G.Horizontal x}
    (h : b = c) (P : aIj G T b x y Z) :
    (h ▸ P : aIj G T c x y Z).path.curve = P.path.curve := by
  cases h
  rfl
theorem vxE (E : acB G T x)
    {p : zH G T 0 b x y} (R : agU G p)
    (ER : ahK G R.curve (nU 0 b)
      R.zP)
    (aCz : ∀ s ∈ nU 0 b, ∀ W,
      aCy G R ER s W = 0) :
    ∃ Z : G.Horizontal x, (Z, Real.sqrt b) ∈ E.domain ∧
      EqOn p.curve (fun t => E.gamma Z (Real.sqrt t)) (Icc 0 b) := by
  have hb : 0 < b := p.ad4
  have hzero : (0 : ℝ) ∈ nU 0 b := by
    exact ⟨by simp, Real.sqrt_nonneg b⟩
  have h0 : R.curve 0 = x := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (R.agrees               0 hzero).trans (by simpa using p.aTy)
  let Z : G.Horizontal x := (1 / 2 : ℝ) • (h0 ▸ R.zP 0)
  let P : aIj G T b x y Z := {
    path := p
    adZ := R
    extension := ER
    euler := aCz
    bSZ := ⟨h0, by
      dsimp only [Z]
      rw [smul_smul]
      norm_num⟩ }
  let P' : aIj G T ((Real.sqrt b) ^ 2) x y Z :=
    (Real.sq_sqrt hb.le).symm ▸ P
  have vxF : P'.path.curve = p.curve :=
    lt3 (Real.sq_sqrt hb.le).symm P
  refine ⟨Z, (E.dnr Z (Real.sqrt b) (Real.sqrt_pos.mpr hb)).mpr
    ⟨y, ⟨P'⟩⟩, ?_⟩
  simpa only [vxF, Real.sq_sqrt hb.le] using
    E.gzA Z (Real.sqrt b) (Real.sqrt_pos.mpr hb) y P'
private theorem lt4 {z w : G.Point}
    (p : zH G T 0 τ x z) (q : zH G T 0 τ x w)
    (h : z = w)
    (hunique : ∀ r : zH G T 0 τ x z,
      ajV r → EqOn r.curve p.curve (Icc 0 τ))
    (hq : ajV q) : EqOn q.curve p.curve (Icc 0 τ) := by
  cases h
  exact hunique q hq
theorem vxG
    (j5 : aaM.{u} n) (E : acB G T x)
    (H : alT G T τ x E) {Z W : G.Horizontal x} (hZ : Z ∈ H.carrier)
    (p : zH G T 0 b x y) (hp : ajV p)
    (hW : (W, Real.sqrt b) ∈ E.domain) (hτb : τ < b)
    (aak : EqOn p.curve (fun t => E.gamma W (Real.sqrt t)) (Icc 0 b))
    (hpoint : p.curve τ = H.av4 Z) : W = Z := by
  obtain ⟨q, ih9, _, eQB⟩ := H.c0L Z hZ
  have hprefix := jER j5 p hp ⟨H.ai5, hτb⟩
  have heq := lt4 q
    (cmv p τ H.ai5 hτb.le) hpoint.symm eQB hprefix
  have hWτ : (W, Real.sqrt τ) ∈ E.domain :=
    (E.bIZ W).out (E.bkW W) hW
      ⟨Real.sqrt_nonneg τ, Real.sqrt_le_sqrt hτb.le⟩
  apply lt5 E hWτ
    (H.awG Z hZ) (Real.sqrt_pos.mpr H.ai5)
  rw [Real.sq_sqrt H.ai5.le]
  intro t ht
  exact (aak ⟨ht.1, ht.2.trans hτb.le⟩).symm.trans
    ((heq ht).trans (ih9 ht))
theorem vxI
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (H : alT G T τ x E)
    {Z : G.Horizontal x} (hZ : Z ∈ H.carrier) {s : ℝ}
    (hs : 0 < s) (hst : s ^ 2 ≤ τ) (hD : (Z, s) ∈ E.domain) :
    ajV (E.path Z s hD hs) := by
  obtain ⟨_, _, U, _, hZU, ajQ⟩ := (H.bAB Z).mp hZ
  apply fh2 E hs hD
  rcases lt_or_eq_of_le hst with hlt | heq
  · exact oXS jo v8 j5 E
      (sq_pos_of_pos hs) hlt (ajQ Z hZU)
  · simpa only [heq] using ajQ Z hZU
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
noncomputable def lxh (x : G.Point) :
    G.Horizontal x × ℝ ≃ₜ (atR j5 acC G Q hQ a).Horizontal x × ℝ :=
  (aX8 G.e9 Q hQ a x).toHomeomorph.prodCongr
    (Homeomorph.mulLeft₀ (Real.sqrt Q) (Real.sqrt_pos.mpr hQ).ne')
theorem vHZ (T : ℝ) (x : G.Point) (z : G.Horizontal x × ℝ) :
    z ∈ b1B G T x ↔
      lxh j5 acC G Q hQ a x z ∈
        b1B (atR j5 acC G Q hQ a)
          (afw Q a T) x := by
  change (0 ≤ z.2 ∧ T - z.2 ^ 2 ∈ I.domain) ↔
    (0 ≤ Real.sqrt Q * z.2 ∧ afw Q a T - (Real.sqrt Q * z.2) ^ 2 ∈
      (alD Q hQ a I).domain)
  have he : afw Q a T - (Real.sqrt Q * z.2) ^ 2 =
      afw Q a (T - z.2 ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hQ.le]
    unfold afw
    ring
  rw [he, cmD]
  exact and_congr (mul_nonneg_iff_of_pos_left (Real.sqrt_pos.mpr hQ)).symm Iff.rfl
noncomputable def vH0 {T τ : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x)
    (H' : alT (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ) x E') : alT G T τ x E := by
  have hτ : 0 < τ := (mul_pos_iff_of_pos_left hQ).mp H'.ai5
  let q₀' := H'.ahe 0
  let q₀ : (G.slices (T - τ)).Point := ⟨q₀'.val, by
    have ht := q₀'.property
    change afw Q a (G.e9.rW q₀'.val) =
      afw Q a T - Q * τ at ht
    apply (mul_left_cancel₀ hQ.ne')
    unfold afw at ht
    linear_combination ht⟩
  exact jF7 E hτ q₀
include v8 in
theorem vH1 {T : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (z : G.Horizontal x × ℝ) :
    z ∈ fPL G E ↔
      lxh j5 acC G Q hQ a x z ∈
        fPL (atR j5 acC G Q hQ a) E' := by
  let A := aX8 G.e9 Q hQ a x
  change (∃ τ, ∃ H : alT G T τ x E, 0 < τ ∧ z.1 ∈ H.carrier ∧ z.2 = Real.sqrt τ) ↔
    ∃ τ', ∃ H' : alT (atR j5 acC G Q hQ a)
      (afw Q a T) τ' x E',
      0 < τ' ∧ A z.1 ∈ H'.carrier ∧ Real.sqrt Q * z.2 = Real.sqrt τ'
  constructor
  · rintro ⟨τ, H, hτ, hZ, hs⟩
    let H' := o1h j5 acC G Q hQ a E E' H
    refine ⟨Q * τ, H', mul_pos hQ hτ,
      (gAA v8 j5 acC G Q hQ a E E' H H' z.1).mp hZ, ?_⟩
    rw [hs, Real.sqrt_mul hQ.le]
  · rintro ⟨τ', H', hτ', hZ, hs⟩
    have hex : Nonempty (alT (atR j5 acC G Q hQ a)
        (afw Q a T) (Q * (τ' / Q)) x E') := by
      rw [mul_div_cancel₀ _ hQ.ne']
      exact ⟨H'⟩
    obtain ⟨H''⟩ := hex
    let H := vH0 j5 acC G Q hQ a E E' H''
    have hZ' : A z.1 ∈ H''.carrier := by
      rw [H''.bAB, mul_div_cancel₀ _ hQ.ne']
      exact (H'.bAB _).mp hZ
    refine ⟨τ' / Q, H, div_pos hτ' hQ,
      (gAA v8 j5 acC G Q hQ a E E' H H'' z.1).mpr hZ', ?_⟩
    apply (mul_left_cancel₀ (Real.sqrt_pos.mpr hQ).ne')
    rw [← Real.sqrt_mul hQ.le, mul_div_cancel₀ _ hQ.ne']
    exact hs
private theorem vH2 {α β : Type*}
    [Qb α] [Qb β] (e : α ≃ₜ β)
    (A S : Set α) (A' S' : Set β)
    (hA : ∀ z, z ∈ A ↔ e z ∈ A') (hS : ∀ z, z ∈ S ↔ e z ∈ S') (z : α) :
    z ∈ gzw A S ↔ e z ∈ gzw A' S' := by
  constructor
  · rintro ⟨hz, U, hU, hzu, hUS⟩
    refine ⟨(hS z).mp hz, e.symm ⁻¹' U, hU.preimage e.symm.continuous, ?_, ?_⟩
    · simpa only [mem_preimage, e.symm_apply_apply] using hzu
    · rintro w ⟨hw, hwA⟩
      have hwa : e.symm w ∈ A := (hA _).mpr (by simpa only [e.apply_symm_apply] using hwA)
      simpa only [e.apply_symm_apply] using (hS _).mp (hUS ⟨hw, hwa⟩)
  · rintro ⟨hz, U, hU, hzu, hUS⟩
    refine ⟨(hS z).mpr hz, e ⁻¹' U, hU.preimage e.continuous, hzu, ?_⟩
    rintro w ⟨hw, hwA⟩
    exact (hS w).mpr (hUS ⟨hw, (hA w).mp hwA⟩)
include v8 in
theorem vHT {T : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (Z : G.Horizontal x) (s : ℝ) :
    (Z, s) ∈ aFx G E ↔
      (aX8 G.e9 Q hQ a x Z, Real.sqrt Q * s) ∈
        aFx (atR j5 acC G Q hQ a) E' :=
  vH2 (lxh j5 acC G Q hQ a x)
    _ _ _ _ (vHZ j5 acC G Q hQ a T x)
    (vH1 v8 j5 acC G Q hQ a E E') (Z, s)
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
private theorem o1s {S : wN n X time I}
    {x p q : S.Point} (h : p = q) (L : S.Horizontal x →L[ℝ] S.Horizontal p)
    (v w : S.Horizontal x) :
    S.e9.q8.inner q ((h ▸ L) v) ((h ▸ L) w) =
      S.e9.q8.inner p (L v) (L w) := by
  cases h
  rfl
private theorem vIk (S : ald n X time I)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) (p q : S.Point) (hp : q = p)
    (v w : S.Horizontal p)
    (v' w' : (M13.aLp S Q hQ a).Horizontal q)
    (hv : (show ahC n from v'.val) = v.val)
    (hw : (show ahC n from w'.val) = w.val) :
    (M13.aLp S Q hQ a).q8.inner q v' w' =
      Q * S.q8.inner p v w := by
  subst q
  have hv' : v' = M13.aB1 S Q hQ a p v := Subtype.ext hv
  have hw' : w' = M13.aB1 S Q hQ a p w := Subtype.ext hw
  rw [hv', hw']
  exact M13.dCC S Q hQ a p v w
theorem lxq {T τ : ℝ} {x : G.Point}
    {E : acB G T x} (H : alT G T τ x E)
    (Z : G.Horizontal x) (hZ : Z ∈ H.carrier) (v w : G.Horizontal x) :
    (G.slices (T - τ)).abN.inner (H.ahe Z)
      (cIO G Z hZ v) (cIO G Z hZ w) =
      G.e9.q8.inner (E.gamma Z (Real.sqrt τ))
        (E.differential Z (Real.sqrt τ) (H.awG Z hZ) v)
        (E.differential Z (Real.sqrt τ) (H.awG Z hZ) w) := by
  unfold cIO
  rw [(G.slices (T - τ)).ahN]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [o1s (H.bPn Z hZ).symm]
  have h := o1s (H.cgc Z hZ) (H.eQt Z hZ) v w
  rw [H.ltv] at h
  exact h.symm
include v8 in
theorem vIl {T : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (Z v w : G.Horizontal x) (s s' : ℝ)
    (ht : s' = Real.sqrt Q * s)
    (hs : (Z, s) ∈ E.domain)
    (hs' : (aX8 G.e9 Q hQ a x Z, s') ∈ E'.domain) :
    (atR j5 acC G Q hQ a).e9.q8.inner
      (E'.gamma (aX8 G.e9 Q hQ a x Z) s')
      (E'.differential (aX8 G.e9 Q hQ a x Z) s'
        hs' (aX8 G.e9 Q hQ a x v))
      (E'.differential (aX8 G.e9 Q hQ a x Z) s'
        hs' (aX8 G.e9 Q hQ a x w)) =
      Q * G.e9.q8.inner (E.gamma Z s)
        (E.differential Z s hs v) (E.differential Z s hs w) := by
  subst s'
  exact vIk G.e9 Q hQ a _ _
    (eQ1 v8 j5 acC G Q hQ a E E' Z s hs) _ _ _ _
    (lxl v8 j5 acC G Q hQ a E E' Z v s hs hs')
    (lxl v8 j5 acC G Q hQ a E E' Z w s hs hs')
include v8 in
theorem vIm {T τ : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (H : alT G T τ x E)
    (H' : alT (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ) x E') (Z v w : G.Horizontal x)
    (hZ : Z ∈ H.carrier)
    (hZ' : aX8 G.e9 Q hQ a x Z ∈ H'.carrier) :
    ((atR j5 acC G Q hQ a).slices
        (afw Q a T - Q * τ)).abN.inner
          (H'.ahe (aX8 G.e9 Q hQ a x Z))
          (cIO _ _ hZ'
            (aX8 G.e9 Q hQ a x v))
          (cIO _ _ hZ'
            (aX8 G.e9 Q hQ a x w)) =
      Q * (G.slices (T - τ)).abN.inner (H.ahe Z)
        (cIO G Z hZ v) (cIO G Z hZ w) := by
  have htarget := lxq (atR j5 acC G Q hQ a)
    H' _ hZ' (aX8 G.e9 Q hQ a x v)
      (aX8 G.e9 Q hQ a x w)
  have hsource := lxq G H Z hZ v w
  exact htarget.trans
    ((vIl v8 j5 acC G Q hQ a E E' Z v w
      (Real.sqrt τ) (Real.sqrt (Q * τ)) (Real.sqrt_mul hQ.le τ)
        (H.awG Z hZ) (H'.awG _ hZ')).trans (congrArg (Q * ·) hsource.symm))
include v8 in
theorem vIn {T τ : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (H : alT G T τ x E)
    (H' : alT (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ) x E')
    (D : cmE G T τ x E H)
    (D' : cmE (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ) x E' H')
    (hb : D'.bcm = D.bcm.map
      (aX8 G.e9 Q hQ a x).toLinearEquiv)
    (Z : G.Horizontal x) (hZ : Z ∈ H.carrier)
    (hZ' : aX8 G.e9 Q hQ a x Z ∈ H'.carrier) :
    D'.jacobian (aX8 G.e9 Q hQ a x Z) =
      Real.rpow Q ((n : ℝ) / 2) * D.jacobian Z := by
  rw [D'.gAB _ hZ', D.gAB _ hZ, hb]
  unfold eQ3
  let M : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    (G.slices (T - τ)).abN.inner (H.ahe Z)
      (cIO G Z hZ (D.bcm i))
      (cIO G Z hZ (D.bcm j))
  have a7E : (fun i j : Fin n =>
      ((atR j5 acC G Q hQ a).slices
        (afw Q a T - Q * τ)).abN.inner
        (H'.ahe (aX8 G.e9 Q hQ a x Z))
        (cIO _ _ hZ'
          ((D.bcm.map (aX8 G.e9 Q hQ a x).toLinearEquiv) i))
        (cIO _ _ hZ'
          ((D.bcm.map (aX8 G.e9 Q hQ a x).toLinearEquiv) j))) =
      Q • M := by
    funext i j
    exact vIm v8 j5 acC G Q hQ a E E' H H'
      Z (D.bcm i) (D.bcm j) hZ hZ'
  refine (congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => Real.sqrt (max 0 N.det)) a7E).trans ?_
  change Real.sqrt (max 0 (Q • M).det) = Real.rpow Q ((n : ℝ) / 2) * Real.sqrt (max 0 M.det)
  rw [Matrix.det_smul, Fintype.card_fin]
  have hmax : max 0 (Q ^ n * M.det) = Q ^ n * max 0 M.det := by
    rw [mul_max_of_nonneg _ _ (pow_nonneg hQ.le n), mul_zero]
  rw [hmax, Real.sqrt_mul (pow_nonneg hQ.le n)]
  have xg : Real.sqrt (Q ^ n) = Real.rpow Q ((n : ℝ) / 2) := by
    change Real.sqrt (Q ^ n) = Q ^ ((n : ℝ) / 2)
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hQ.le]
    congr 1
    ring
  rw [xg]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
  (v8 : ao8.{0} n)
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
theorem ijM (T τ : ℝ) :
    afw Q a T - Q * τ = afw Q a (T - τ) := by
  unfold afw
  ring
include v8 in
theorem o1y {T τ : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (H : alT G T τ x E)
    (H' : alT (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ) x E') (Z : G.Horizontal x) (hZ : Z ∈ H.carrier) :
    eun j5 acC G Q hQ a (T - τ) (afw Q a T - Q * τ)
        (ijM Q a T τ) (H.ahe Z) =
      H'.ahe (aX8 G.e9 Q hQ a x Z) := by
  have hZ' := (gAA v8 j5 acC G Q hQ a E E' H H' Z).mp hZ
  apply Subtype.ext
  rw [lxw, H.bPn Z hZ, H.cgc Z hZ,
    H'.bPn _ hZ', H'.cgc _ hZ']
  simpa only [Real.sqrt_mul hQ.le] using
    (eQ1 v8 j5 acC G Q hQ a E E'
      Z (Real.sqrt τ) (H.awG Z hZ)).symm
include v8 in
theorem o1z {T τ : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (H : alT G T τ x E)
    (H' : alT (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ) x E') :
    (eun j5 acC G Q hQ a (T - τ) (afw Q a T - Q * τ)
      (ijM Q a T τ)) '' (H.ahe '' H.carrier) =
        H'.ahe '' H'.carrier := by
  let A := aX8 G.e9 Q hQ a x
  ext q
  constructor
  · rintro ⟨p, ⟨Z, hZ, rfl⟩, rfl⟩
    refine ⟨A Z,
      (gAA v8 j5 acC G Q hQ a E E' H H' Z).mp hZ, ?_⟩
    exact (o1y v8 j5 acC G Q hQ a E E' H H' Z hZ).symm
  · rintro ⟨W, hW, rfl⟩
    have hZ : A.symm W ∈ H.carrier :=
      (gAA v8 j5 acC G Q hQ a E E' H H' _).mpr
        (by simpa only [A, ContinuousLinearEquiv.apply_symm_apply] using hW)
    refine ⟨H.ahe (A.symm W), ⟨A.symm W, hZ, rfl⟩, ?_⟩
    simpa only [A, ContinuousLinearEquiv.apply_symm_apply] using
      o1y v8 j5 acC G Q hQ a E E' H H' (A.symm W) hZ
include v8 in
theorem vIs {T τ : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (H : alT G T τ x E)
    (H' : alT (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ) x E') :
    (fun q => q.val) '' (H.ahe '' H.carrier) =
      (fun q => q.val) '' (H'.ahe '' H'.carrier) := by
  rw [← o1z v8 j5 acC G Q hQ a E E' H H']
  simp only [image_image]
  exact image_congr (fun Z _ => (lxw j5 acC G Q hQ a
    (T - τ) (afw Q a T - Q * τ) (ijM Q a T τ)
      (H.ahe Z)).symm)
include v8 in
theorem vIt {T τ : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (H : alT G T τ x E)
    (H' : alT (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * τ) x E') :
    (∫ q in H.ahe '' H.carrier, d9i G T τ x q.val
      ∂m7 (G.slices (T - τ)).abN) =
      ∫ q in H'.ahe '' H'.carrier,
        d9i (atR j5 acC G Q hQ a)
          (afw Q a T) (Q * τ) x q.val
          ∂m7
            ((atR j5 acC G Q hQ a).slices
              (afw Q a T - Q * τ)).abN := by
  let f := eun j5 acC G Q hQ a (T - τ) (afw Q a T - Q * τ)
    (ijM Q a T τ)
  rw [← o1z v8 j5 acC G Q hQ a E E' H H',
    vIr j5 acC G Q hQ a]
  have heq : EqOn (fun p : (G.slices (T - τ)).Point =>
      d9i (atR j5 acC G Q hQ a)
        (afw Q a T) (Q * τ) x (f p).val)
      (fun p => Real.rpow Q (-(n : ℝ) / 2) * d9i G T τ x p.val)
      (H.ahe '' H.carrier) := by
    rintro q ⟨Z, hZ, rfl⟩
    have aeh := lxw j5 acC G Q hQ a _ _
      (ijM Q a T τ) (H.ahe Z)
    change (f (H.ahe Z)).val = (H.ahe Z).val at aeh
    dsimp only
    rw [aeh]
    obtain ⟨p, _, hp, _⟩ := H.c0L Z hZ
    have hfinite := gzB p hp
    rw [H.bPn Z hZ]
    exact o1c j5 acC G Q hQ a H.ai5 hfinite
  rw [setIntegral_congr_fun (by
    obtain ⟨D⟩ := jGm H
    exact D.idd) heq]
  rw [integral_const_mul, ← mul_assoc]
  have hcancel : Real.rpow Q ((n : ℝ) / 2) * Real.rpow Q (-(n : ℝ) / 2) = 1 := by
    change Q ^ ((n : ℝ) / 2) * Q ^ (-(n : ℝ) / 2) = 1
    rw [← Real.rpow_add hQ]
    have hsum : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [hsum, Real.rpow_zero]
  rw [hcancel, one_mul]
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
open Set Filter TopologicalSpace PoincareMT
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace Poincare.air.alU.ar7
variable {X : Type*} [MetricSpace X] {p : X} {mK : ap7 p} {n : ℕ}
theorem wr2 (d : ar7 mK n) (c : ℝ) :
    Qj (fun q : ℝ × d.Level => aGL mK
      (Real.toNNReal (q.1 / c)) (d.ajB (aai d.potential d.source (1 / 2) q.2))) := by
  have oW : Qj (fun z : d.Level =>
      d.ajB (aai d.potential d.source (1 / 2) z)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp d.aRo.continuous)
  exact (gDQ mK).comp
    ((continuous_real_toNNReal.comp (continuous_fst.div_const c)).prodMk
      (oW.comp continuous_snd))
theorem lH6
    (d : ar7 mK n) (c : ℝ≥0) (hc : 0 < c) (z : d.Level) :
    ∃ Q : Qg (ℝ × d.Level) (avh n),
      ((c : ℝ), z) ∈ Q.source ∧
      Q ((c : ℝ), z) = aai d.potential d.source (1 / 2) z ∧
      Q.target ⊆ d.ajB.source ∧
      (∀ q ∈ Q.source, 0 < q.1 ∧ Q q = d.bv4 c q ∧
        aGL mK (Real.toNNReal (q.1 / c))
          (d.ajB (aai d.potential d.source (1 / 2) q.2)) ∈ d.ajB.target) ∧
      Qn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ Q ((c : ℝ), z) ∧
      Qn (𝓡 (n + 1)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ Q.symm
        (aai d.potential d.source (1 / 2) z) ∧
      (∀ y ∈ Q.target,
        (Q.symm y).1 = (c : ℝ) * (alk mK (d.ajB y) : ℝ)) ∧
      (∀ y ∈ Q.target,
        d.ajB (aai d.potential d.source (1 / 2) (Q.symm y).2) =
          aGL mK (alk mK (d.ajB y))⁻¹
            (d.ajB y)) := by
  classical
  have hc' : 0 < (c : ℝ) := hc
  let I := 𝓘(ℝ, ℝ).prod (𝓡 n)
  let o : ℝ × d.Level := ((c : ℝ), z)
  let C : Qg (ℝ × d.Level) (ℝ × Qa ℝ (Fin n)) :=
    { toPartialEquiv := extChartAt I o
      open_source := isOpen_extChartAt_source o
      open_target := isOpen_extChartAt_target o
      continuousOn_toFun := continuousOn_extChartAt o
      continuousOn_invFun := continuousOn_extChartAt_symm o }
  let f := d.bv4 (c : ℝ)
  let F := writtenInExtChartAt I (𝓡 (n + 1)) o f
  have hf : Qn I (𝓡 (n + 1)) ∞ f o := d.pjp hc z
  have hF : ContDiffAt ℝ ∞ F (C o) := by
    simpa [F, C, I, contDiffWithinAt_univ] using (contMDiffAt_iff.mp hf).2
  have hderiv : mfderiv I (𝓡 (n + 1)) f o = fderiv ℝ F (C o) := by
    rw [mfderiv, if_pos (hf.mdifferentiableAt (by simp))]
    simp [F, C, I]
  have auc : (fderiv ℝ F (C o)).IsInvertible := by
    rw [← hderiv]
    exact d.wr3 c hc z
  obtain ⟨A, hA⟩ := auc
  have hdF : HasFDerivAt F A.toContinuousLinearMap (C o) := by
    rw [hA]
    exact (hF.differentiableAt (by simp)).hasFDerivAt
  let R := hF.toOpenPartialHomeomorph F hdF (by simp)
  have hoR : C o ∈ R.source := hF.mem_toOpenPartialHomeomorph_source hdF (by simp)
  let S : Set (ℝ × d.Level) := {q | 0 < q.1 ∧
    aGL mK (Real.toNNReal (q.1 / c))
      (d.ajB (aai d.potential d.source (1 / 2) q.2)) ∈ d.ajB.target}
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_fst).inter
    (d.ajB.open_target.preimage (d.wr2 c))
  have hoS : o ∈ S := by
    refine ⟨hc, ?_⟩
    change aGL mK (Real.toNNReal ((c : ℝ) / c))
      (d.ajB (aai d.potential d.source (1 / 2) z)) ∈ d.ajB.target
    rw [div_self hc'.ne', Real.toNNReal_one, c2g]
    exact d.ajB.map_source z.1.2
  let Q := (C.trans R).restrOpen S hS
  have hoQ : o ∈ Q.source := ⟨⟨mem_extChartAt_source o, hoR⟩, hoS⟩
  have hQf : EqOn Q f Q.source := by
    intro q hq
    change F (C q) = f q
    simp only [F, writtenInExtChartAt, Function.comp_apply]
    change f (C.symm (C q)) = f q
    rw [C.left_inv hq.1.1]
  have pjv (q : ℝ × d.Level) (hq : q ∈ Q.source) :
      d.ajB (Q q) = aGL mK (Real.toNNReal (q.1 / c))
        (d.ajB (aai d.potential d.source (1 / 2) q.2)) := by
    rw [hQf hq]
    change d.ajB (d.ajB.symm (aGL mK
      (Real.toNNReal (1 + (q.1 / c - 1))) _)) = _
    rw [show 1 + (q.1 / c - 1) = q.1 / c by ring]
    exact d.ajB.right_inv hq.2.2
  have b1h (q : ℝ × d.Level) (hq : q ∈ Q.source) : Q q ∈ d.ajB.source := by
    rw [hQf hq]
    change d.ajB.symm (aGL mK
      (Real.toNNReal (1 + (q.1 / c - 1))) _) ∈ _
    rw [show 1 + (q.1 / c - 1) = q.1 / c by ring]
    exact d.ajB.map_target hq.2.2
  have hQo : Q o = aai d.potential d.source (1 / 2) z :=
    (hQf hoQ).trans (d.lH5 hc z.1.2)
  have yI : Qn I (𝓡 (n + 1)) ∞ Q o := by
    apply hf.congr_of_eventuallyEq
    filter_upwards [Q.open_source.mem_nhds hoQ] with q hq
    exact hQf hq
  have bOY : ContDiffAt ℝ ∞ R.symm (F (C o)) := hF.to_localInverse hdF (by simp)
  have hRC : R.symm (F (C o)) = C o := R.left_inv hoR
  have wr4 : Qn 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) I ∞ C.symm (C o) := by
    exact (contMDiffOn_extChartAt_symm o).contMDiffAt (extChartAt_target_mem_nhds o)
  have hFo : F (C o) = aai d.potential d.source (1 / 2) z := by
    exact (show F (C o) = Q o from rfl).trans hQo
  have yQ : Qn (𝓡 (n + 1)) I ∞ Q.symm
      (aai d.potential d.source (1 / 2) z) := by
    rw [← hFo]
    have hC' : Qn 𝓘(ℝ, ℝ × Qa ℝ (Fin n)) I ∞ C.symm (R.symm (F (C o))) := by
      rw [hRC]
      exact wr4
    exact hC'.comp (F (C o)) (contMDiffAt_iff_contDiffAt.mpr bOY)
  refine ⟨Q, hoQ, hQo, ?_, (fun q hq => ⟨hq.2.1, hQf hq, hq.2.2⟩), yI, yQ, ?_, ?_⟩
  · intro y hy
    have hh := b1h (Q.symm y) (Q.map_target hy)
    rwa [Q.right_inv hy] at hh
  · intro y hy
    have hq := Q.map_target hy
    have hh := congrArg (alk mK) (pjv (Q.symm y) hq)
    rw [Q.right_inv hy, eaC] at hh
    have hunit : alk mK
        (d.ajB (aai d.potential d.source (1 / 2) (Q.symm y).2)) = 1 :=
      (d.aRo (Q.symm y).2).1.property
    rw [hunit, mul_one] at hh
    have hr := congrArg (fun a : ℝ≥0 => (a : ℝ)) hh
    rw [Real.coe_toNNReal _ (div_nonneg hq.2.1.le c.coe_nonneg)] at hr
    exact ((div_eq_iff hc'.ne').mp hr.symm).trans (mul_comm _ _)
  · intro y hy
    have hq := Q.map_target hy
    have hh := pjv (Q.symm y) hq
    rw [Q.right_inv hy] at hh
    have hunit : alk mK
        (d.ajB (aai d.potential d.source (1 / 2) (Q.symm y).2)) = 1 :=
      (d.aRo (Q.symm y).2).1.property
    have hr := congrArg (alk mK) hh
    rw [eaC, hunit, mul_one] at hr
    rw [hr, hh, dTA]
    have hnonzero : Real.toNNReal ((Q.symm y).1 / (c : ℝ)) ≠ 0 :=
      (Real.toNNReal_pos.mpr (div_pos hq.2.1 hc')).ne'
    rw [inv_mul_cancel₀ hnonzero, c2g]
theorem pjw
    (d : ar7 mK n) (c : ℝ≥0) (hc : 0 < c)
    (q : ℝ × d.Level) (hq : 0 < q.1)
    (htarget : aGL mK (Real.toNNReal (q.1 / c))
      (d.ajB (aai d.potential d.source (1 / 2) q.2)) ∈ d.ajB.target) :
    ∃ R : Qg (ℝ × d.Level) (avh n),
      q ∈ R.source ∧ EqOn R (d.bv4 c) R.source ∧
      Qn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ R q ∧
      Qn (𝓡 (n + 1)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ R.symm (R q) := by
  let r : ℝ≥0 := ⟨q.1, hq.le⟩
  have hr : 0 < r := hq
  have hc' : 0 < (c : ℝ) := hc
  let k : ℝ≥0 := r / c
  have hk : 0 < k := div_pos hr hc
  obtain ⟨P, hqP, hPq, bFN, hP, dzi, wr5, _, _⟩ :=
    d.lH6 r hr q.2
  change P q = _ at hPq
  let T := (d.dilate k hk).ajB.trans d.ajB.symm
  have hzT : aai d.potential d.source (1 / 2) q.2 ∈ T.source := by
    refine ⟨q.2.1.2, ?_⟩
    change aGL mK k
      (d.ajB (aai d.potential d.source (1 / 2) q.2)) ∈ d.ajB.target
    convert htarget using 2
    ext
    simp only [k, r, NNReal.coe_div, Real.coe_toNNReal _ (div_pos hq hc').le]
    rfl
  let R := P.trans T
  have hqR : q ∈ R.source := ⟨hqP, by change P q ∈ T.source; rwa [hPq]⟩
  have hRf : EqOn R (d.bv4 c) R.source := by
    intro w hw
    have hPw := hP w hw.1
    have hcone : d.ajB (P w) = aGL mK
        (Real.toNNReal (w.1 / r)) (d.ajB (aai d.potential d.source (1 / 2) w.2)) := by
      rw [hPw.2.1]
      change d.ajB (d.ajB.symm (aGL mK
        (Real.toNNReal (1 + (w.1 / r - 1))) _)) = _
      rw [show 1 + (w.1 / r - 1) = w.1 / r by ring]
      exact d.ajB.right_inv hPw.2.2
    change d.ajB.symm (aGL mK k (d.ajB (P w))) = _
    rw [hcone, dTA]
    have jg : k * Real.toNNReal (w.1 / r) = Real.toNNReal (w.1 / c) := by
      ext
      simp only [NNReal.coe_mul, k, NNReal.coe_div,
        Real.coe_toNNReal _ (div_pos hPw.1 (show 0 < (r : ℝ) from hr)).le,
        Real.coe_toNNReal _ (div_pos hPw.1 hc').le]
      field_simp
    rw [jg]
    change _ = d.ajB.symm (aGL mK
      (Real.toNNReal (1 + (w.1 / c - 1))) _)
    rw [show 1 + (w.1 / c - 1) = w.1 / c by ring]
  obtain ⟨hT, fFr, _⟩ := d.pjo d k hk
  have czE := hT.contMDiffAt (T.open_source.mem_nhds hzT)
  have fTL : Qn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ R q := by
    apply (show ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ T (P q) from hPq ▸ czE).comp q
    exact dzi
  have wr6 : Qn (𝓡 (n + 1)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ R.symm (R q) := by
    have hTq : T.symm (T (P q)) = P q := T.left_inv hqR.2
    have hPi : Qn (𝓡 (n + 1)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ P.symm (T.symm (R q)) := by
      change ContMDiffAt _ _ _ _ (T.symm (T (P q)))
      rw [hTq, hPq]
      exact wr5
    exact hPi.comp (R q) (fFr.contMDiffAt (T.open_target.mem_nhds (T.map_source hqR.2)))
  exact ⟨R, hqR, hRf, fTL, wr6⟩
theorem wrY
    (d : ar7 mK n) (c : ℝ≥0) (hc : 0 < c) (z : d.Level) :
    ∃ Q : Qg (ℝ × d.Level) (avh n),
      ((c : ℝ), z) ∈ Q.source ∧
      Q ((c : ℝ), z) = aai d.potential d.source (1 / 2) z ∧
      Q.target ⊆ d.ajB.source ∧
      (∀ q ∈ Q.source, 0 < q.1 ∧ Q q = d.bv4 c q) ∧
      Qk (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ Q Q.source ∧
      Qk (𝓡 (n + 1)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ Q.symm Q.target ∧
      (∀ y ∈ Q.target,
        (Q.symm y).1 = (c : ℝ) * (alk mK (d.ajB y) : ℝ)) ∧
      (∀ y ∈ Q.target,
        d.ajB (aai d.potential d.source (1 / 2) (Q.symm y).2) =
          aGL mK (alk mK (d.ajB y))⁻¹
            (d.ajB y)) := by
  obtain ⟨Q, hzQ, hQz, cJm, hQ, _, _, aao, hangle⟩ :=
    d.lH6 c hc z
  refine ⟨Q, hzQ, hQz, cJm, (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩), ?_, ?_, aao, hangle⟩
  · intro q hq
    obtain ⟨R, hqR, hR, hsmooth, _⟩ :=
      d.pjw c hc q (hQ q hq).1 (hQ q hq).2.2
    apply ContMDiffAt.contMDiffWithinAt
    apply hsmooth.congr_of_eventuallyEq
    filter_upwards [Q.open_source.mem_nhds hq, R.open_source.mem_nhds hqR] with w hwQ hwR
    exact (hQ w hwQ).2.1.trans (hR hwR).symm
  · intro y hy
    let q := Q.symm y
    have hq : q ∈ Q.source := Q.map_target hy
    obtain ⟨R, hqR, hR, _, yQ⟩ :=
      d.pjw c hc q (hQ q hq).1 (hQ q hq).2.2
    have hRq : R q = y := (hR hqR).trans ((hQ q hq).2.1.symm.trans (Q.right_inv hy))
    have hyR : y ∈ R.target := hRq ▸ R.map_source hqR
    have iJ : ∀ᶠ w in 𝓝 y, (w ∈ Q.target ∧ w ∈ R.target) ∧ R.symm w ∈ Q.source := by
      have hcont := R.symm.continuousOn.continuousAt (R.open_target.mem_nhds hyR)
      have hpoint : R.symm y ∈ Q.source := by rw [← hRq, R.left_inv hqR]; exact hq
      exact inter_mem (inter_mem (Q.open_target.mem_nhds hy) (R.open_target.mem_nhds hyR))
        (hcont.preimage_mem_nhds (Q.open_source.mem_nhds hpoint))
    have hEq : (Q.symm : avh n → ℝ × d.Level) =ᶠ[𝓝 y] R.symm := by
      filter_upwards [iJ] with w hw
      apply Q.injOn (Q.map_target hw.1.1) hw.2
      rw [Q.right_inv hw.1.1, (hQ (R.symm w) hw.2).2.1, ← hR (R.map_target hw.1.2), R.right_inv hw.1.2]
    apply ContMDiffAt.contMDiffWithinAt
    apply (show ContMDiffAt _ _ ∞ R.symm y from hRq ▸ yQ).congr_of_eventuallyEq
    exact hEq
end Poincare.air.alU.ar7
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
open Set Filter PoincareMT Poincare.Gluing Manifold IsManifold VectorField
open scoped Manifold ContDiff Topology Bundle
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X} (hc : ap7 p) {n : ℕ}
  (hne : Nonempty (aLt p hc))
  (hcover : ∀ z : at4 p hc,
    ∃ (d : ar7 hc n) (x : d.Level), (d.aRo x).1 = z)
  {ι : Type*} (U : ι → Set (Qa ℝ (Fin (n + 1))))
  (hU : ∀ i, IsOpen (U i)) [∀ i, Nonempty (Piece U i)]
  (O : avO (fun i => Piece U i))
  (g : ι → RiemannianMetric (n + 1) (Qa ℝ (Fin (n + 1))))
  (f : Quotient O.setoid → aLt p hc)
  (hf : Topology.IsOpenEmbedding f)
  (hdist : ∀ i (x y : Piece U i), dist (f (O.include i x)) (f (O.include i y)) =
    ((g i).edist x y).toReal)
def fTQ :
    letI := atE U hU O
    letI := RiemannianMetric.eaG U hU O g f hdist
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    RiemannianMetric (n + 1) (Quotient O.setoid) := by
  let := atE U hU O
  let := RiemannianMetric.eaG U hU O g f hdist
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  exact (bXD hne hcover).atF f
    (jMB hc hne hcover U hU O g f hf hdist).2
theorem wwb :
    letI := atE U hU O
    letI := RiemannianMetric.eaG U hU O g f hdist
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ∀ (x : Quotient O.setoid) (v w : TangentSpace (𝓡 (n + 1)) x),
      (fTQ hc hne hcover U hU O g f hf hdist).inner x v w =
        (bXD hne hcover).inner (f x)
          (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) f x v)
          (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) f x w) := by
  let := atE U hU O
  let := RiemannianMetric.eaG U hU O g f hdist
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  intro x v w
  rfl
theorem wwc :
    letI := atE U hU O
    letI := RiemannianMetric.eaG U hU O g f hdist
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ∀ i, EqOn
      ((fTQ hc hne hcover U hU O g f hf hdist).c7
        (adN.aeT U hU (O.include i)))
      (g i).jd (U i) := by
  let := atE U hU O
  let := RiemannianMetric.eaG U hU O g f hdist
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  have hfd := (jMB hc hne hcover U hU O g f hf hdist).2
  intro i x hx
  let ci := a9K U hU O i
  have gD1 : x ∈ ci.target := by rw [dju]; exact hx
  let : Nonempty (Quotient O.setoid) := ⟨ci.symm x⟩
  let wwd := hf.toOpenPartialHomeomorph
  obtain ⟨d, hxd⟩ := iph hc n hne hcover (f (ci.symm x))
  let cd := d.a74 hne
  let A := ci.symm.trans wwd
  let T := A.trans cd
  have hA : ∀ a ∈ A.source, ∀ b ∈ A.source,
      dist (A a) (A b) = ((g i).edist a b).toReal := by
    intro a ha b hb
    have haU : a ∈ U i := dju U hU O i ▸ ha.1
    have hbU : b ∈ U i := dju U hU O i ▸ hb.1
    change dist (f ((a9K U hU O i).symm a))
      (f ((a9K U hU O i).symm b)) = _
    rw [d2p U hU O i haU, d2p U hU O i hbU]
    exact hdist i ⟨a, haU⟩ ⟨b, hbU⟩
  have hT := (g i).ipd d.metric T
    ((g i).gDS d.metric A cd.symm hA
      (fun a ha b hb => d.jMo hne ha hb))
  have hxT : x ∈ T.source := ⟨⟨gD1, mem_univ _⟩, hxd⟩
  have jMC : ci ∈ maximalAtlas (𝓡 (n + 1)) ∞ (Quotient O.setoid) :=
    subset_maximalAtlas ⟨i, rfl⟩
  have jMD : cd ∈ maximalAtlas (𝓡 (n + 1)) ∞ (aLt p hc) :=
    subset_maximalAtlas ⟨d, rfl⟩
  have wwe : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) ci.symm x :=
    ((contMDiffOn_symm_of_mem_maximalAtlas jMC).contMDiffAt
      (ci.open_target.mem_nhds gD1)).mdifferentiableAt (by simp)
  have wwf : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) cd.symm (T x) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas jMD).contMDiffAt
      (cd.open_target.mem_nhds (cd.map_source hxT.2))).mdifferentiableAt (by simp)
  have lh7 := (hT.1.contMDiffAt (T.open_source.mem_nhds hxT)).mdifferentiableAt (by simp)
  have hcomp : f ∘ ci.symm =ᶠ[𝓝 x] cd.symm ∘ T := by
    filter_upwards [T.open_source.mem_nhds hxT] with y hy
    exact (cd.left_inv hy.2).symm
  have hleft := mfderiv_comp x (hfd.mdifferentiable (by simp) (ci.symm x)) wwe
  have hright := mfderiv_comp x wwf lh7
  have hderiv (v : EuclideanSpace ℝ (Fin (n + 1))) :
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) f (ci.symm x)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) ci.symm x v) =
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) cd.symm (T x)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) T x v) := by
    have hd := congrArg (fun L => L v)
      (hcomp.mfderiv_eq (I := 𝓡 (n + 1)) (I' := 𝓡 (n + 1)))
    erw [hleft, hright] at hd
    exact hd
  have hbase : cd.symm (T x) = f (ci.symm x) := cd.left_inv hxT.2
  have u7 : adN.aeT U hU (O.include i) = ci.symm := rfl
  rw [u7]
  ext v w
  change (bXD hne hcover).inner (f (ci.symm x))
    (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) f (ci.symm x)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) ci.symm x v))
    (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) f (ci.symm x)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) ci.symm x w)) = (g i).inner x v w
  rw [hderiv v, hderiv w]
  have hm := d.ws4 hne hcover (T x) (cd.map_source hxT.2)
    (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) T x v)
    (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) T x w)
  rw [hbase] at hm
  exact hm.symm.trans (hT.2.2 x hxT v w)
theorem wvz :
    letI := atE U hU O
    letI := RiemannianMetric.eaG U hU O g f hdist
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    let gQ := fTQ hc hne hcover U hU O g f hf hdist
    let u := c2h hc ∘ f
    ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x v w, gQ.abj.k8 u x v w = gQ.inner x v w) ∧
      ∀ x, gQ.abj.aiZ u x = 2 * u x := by
  let := atE U hU O
  let := RiemannianMetric.eaG U hU O g f hdist
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  let gQ := fTQ hc hne hcover U hU O g f hf hdist
  have hfd := (jMB hc hne hcover U hU O g f hf hdist).2
  have hinv (x : Quotient O.setoid) :
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) f x).IsInvertible :=
    ⟨(hfd x).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have d7 := wwb hc hne hcover U hU O g f hf hdist
  have aoS := lIu hne hcover
  refine ⟨aoS.comp hfd.contMDiff, ?_, ?_⟩
  · intro x v w
    have hh := gQ.abj.cx3
      (bXD hne hcover).abj (hfd.contMDiff x)
      (Eventually.of_forall hinv) (Eventually.of_forall d7) (aoS (f x)) v w
    rw [ws9 hne hcover] at hh
    exact hh.trans (d7 x v w).symm
  · intro x
    have hg := gQ.abj.cX1
      (bXD hne hcover).abj
      (hfd.mdifferentiable (by simp) x) (aoS.mdifferentiable (by simp) (f x))
      (hinv x) (d7 x)
    change gQ.inner x (gQ.abj.gradient (c2h hc ∘ f) x)
      (gQ.abj.gradient (c2h hc ∘ f) x) = _
    rw [hg, d7]
    simp only [mpullback, (hinv x).self_apply_inverse]
    exact wta hne hcover (f x)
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
  d5.isManifold d5.t3Space
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qf M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
  {S : akq 3 M} (G : apL S) {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
structure dGs where
  subsequence : ℕ → ℕ
  ahP : StrictMono subsequence
  potential : L.f9.carrier → ℝ
  a65 : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ potential
  qio : potential L.base = 0
  f2g : RiemannianMetric.aJ6 (L.m4.connection 0) potential
  qip : RiemannianMetric.aIC (L.m4.connection 0) potential
  afts : ∀ x,
    Tendsto (fun k => G.bDD L (subsequence k) x)
      atTop (𝓝 (potential x))
  zfh :
    ∀ (z : L.f9.carrier) (m : ℕ) (K : Set (Qa ℝ (Fin 3))),
      Qi K → K ⊆ (extChartAt (𝓡 3) z).target →
      TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m
          (G.bDD L (subsequence k) ∘ (extChartAt (𝓡 3) z).symm))
        (iteratedFDeriv ℝ m (potential ∘ (extChartAt (𝓡 3) z).symm)) atTop K
theorem zet
    (hD : S.connection.adt) (p : M)
    (alQ : Tendsto (fun k => (S.metric.edist p (q k)).toReal) atTop atTop)
    (hcomplete : mC (L.m4.metric 0)) :
    Nonempty (G.dGs L) := by
  obtain ⟨σ, hσ, b, hb, hbase, hp, hj⟩ :=
    G.zfi L hD p alQ hcomplete
  obtain ⟨_, hu, hz⟩ := G.zfj L hj hσ hD p alQ hb
  exact ⟨⟨σ, hσ, b, hb, hbase, hu, hz, hp, hj⟩⟩
theorem zfk
    (k : ℕ) (jg : S.bjD (q (L.subsequence k)) ≠ 0)
    (x : L.f9.carrier) :
    G.bDD L k x = 0 ↔
      S.potential (G.bwy L k x) = S.potential (q (L.subsequence k)) := by
  simp only [bDD, akq.bYa,
    div_eq_zero_iff, jg, or_false, sub_eq_zero]
end PoincareMT.apL
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.je
private theorem xyZ
    {R d gamma : ℝ} (hR : 0 < R) (hd : 0 ≤ d)
    (kN : 0 < gamma) (cQ : gamma ≤ 1 / 1200) (tO : d < 1 + gamma)
    (yJ : |1 / R - 1 / (1 + d)| ≤ (16 / 5 : ℝ) * gamma) :
    (99 / 100 : ℝ) < R ∧ R < 81 / 40 ∧
      1 / R ≤ (101 / 100 : ℝ) ∧ (1 + d) / R ≤ (101 / 100 : ℝ) := by
  have hden : 0 < 1 + d := by linarith
  have lYi : 1 + d < (2401 / 1200 : ℝ) := by linarith
  have lYj : (16 / 5 : ℝ) * gamma ≤ 1 / 375 := by linarith
  have afeq : 1 / (1 + d) ≤ (1 : ℝ) := by
    exact (div_le_iff₀ hden).mpr (by linarith)
  have afer : (1200 / 2401 : ℝ) < 1 / (1 + d) := by
    apply (lt_div_iff₀ hden).mpr
    linarith
  have j4 : 1 / R ≤ (376 / 375 : ℝ) := by
    linarith [(abs_le.mp yJ).2]
  have jG : (40 / 81 : ℝ) < 1 / R := by
    linarith [(abs_le.mp yJ).1]
  have fkC : (99 / 100 : ℝ) < R := by
    have h := (div_le_iff₀ hR).mp j4
    linarith
  have etb : R < (81 / 40 : ℝ) := by
    have h := (lt_div_iff₀ hR).mp jG
    linarith
  refine ⟨fkC, etb, j4.trans (by norm_num), ?_⟩
  have abK := mul_le_mul_of_nonneg_left (abs_le.mp yJ).2 hden.le
  have hcancel : (1 + d) * (1 / (1 + d)) = 1 := by field_simp
  rw [mul_sub, hcancel] at abK
  have ad7 : (1 + d) * ((16 / 5 : ℝ) * gamma) ≤
      (2401 / 1200 : ℝ) * (1 / 375) :=
    mul_le_mul lYi.le lYj (by positivity) (by norm_num)
  rw [div_eq_mul_inv, ← one_mul R⁻¹] at abK
  simpa only [div_eq_mul_inv] using
    (show (1 + d) * R⁻¹ ≤ (101 / 100 : ℝ) by linarith)
theorem lYk
    {g0 : k5} {G : anL g0}
    {atlas : a4w} {v gamma : ℝ} {z : cZ}
    (N : a6W atlas G v gamma z
      (Icc (-v * (G.connection v).aF z) 0))
    (cQ : gamma ≤ 1 / 1200)
    (hdisjoint : Disjoint N.patch.carrier
      {y | g0.metric.edist 0 y ≤ ENNReal.ofReal (g0.s9.radius + 4)})
    (tO : v * (G.connection v).aF z < 1 + gamma) :
    (99 / 100 : ℝ) < (G.connection v).aF z ∧
      (G.connection v).aF z < (81 / 40 : ℝ) ∧
      1 / (G.connection v).aF z ≤ (101 / 100 : ℝ) ∧
      (1 + v * (G.connection v).aF z) /
        (G.connection v).aF z ≤ (101 / 100 : ℝ) := by
  have yJ := (pIJ N
    (by linarith) hdisjoint tO).1
  exact xyZ N.ahx
    (mul_nonneg N.agF.1 N.ahx.le) N.epsilon_pos cQ tO yJ
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open M45
theorem xE1
    {F : kW.{u}} (standard : agj F.n5)
    {C : l5.{u}} {g : RiemannianMetric 3 C.carrier}
    (N : d9 g) {origin scale : ℝ} {I : Set ℝ}
    (old : rJ F C origin scale I N.carrier)
    (cQ : N.epsilon ≤ 1 / 1200)
    (u : ℝ) (hu : u ∈ I) (fX2 : u ∈ Ioo (-1 : ℝ) 0)
    (lZ : acF N.epsilon u (azP old N.cO u))
    {R mu K : ℝ} (hR : 0 ≤ R) (hmu : 0 < mu) (hK : 0 < K)
    (aHs : N.epsilon ≤
      1 / (R + 2 + 4 * (4 * (F.n5.s9.radius + 5)) * Real.sqrt K))
    (a2B : N.epsilon ≤ mu / (1024 * (K + 1)))
    {t : ℝ} {hT : t ∈ F.lG} [Nonempty (F.slice t).carrier]
    {i : Fin (F.event t hT).w6} {A eta : ℝ}
    (hA : 2 * (F.n5.s9.radius + 5) < A)
    {J : Set ℝ}
    (cap : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
      ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
    (initial : asT F t hT i A)
    (comparison : atT F standard.flow A eta cap initial.chart)
    (hzero : (0 : ℝ) ∈ J)
    (hbase : ∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
      HEq (cap.forward 0 hzero y) y)
    (hh : 0 < F.parameters.h t) (jh : 0 < eta) (auU : eta ≤ 1 / 1000)
    (sigma : ℝ) (oO : sigma ∈ J)
    {y : (F.slice t).carrier} (hy : y ∈ ((F.event t hT).caps i).carrier)
    {x : C.carrier} (hx : x ∈ N.region (-R) R)
    (kS : (⟨t + sigma / ((F.parameters.h t)⁻¹ ^ 2), cap.forward sigma oO y⟩ :
      Σ r, (F.slice r).carrier) = ⟨origin + u / scale, old.forward u hu x⟩)
    (j4 : (F.parameters.h t) ^ 2 *
      (F.connection (t + sigma / ((F.parameters.h t)⁻¹ ^ 2))).aF
        (cap.forward sigma oO y) ≤ K)
    (htip : ∀ w : Qh (𝓡 3) (cap.forward sigma oO ((F.event t hT).caps i).tip),
      (mu / (F.parameters.h t) ^ 2) *
        (F.metric (t + sigma / ((F.parameters.h t)⁻¹ ^ 2))).inner
          (cap.forward sigma oO ((F.event t hT).caps i).tip) w w ≤
        (F.connection (t + sigma / ((F.parameters.h t)⁻¹ ^ 2))).e4
          (cap.forward sigma oO ((F.event t hT).caps i).tip) w w) : False := by
  let h := F.parameters.h t
  let D := 4 * (F.n5.s9.radius + 5)
  let r := (F.connection (origin + u / scale)).aF (old.forward u hu x)
  have zL : |r / scale - 1 / (1 - u)| ≤ (16 / 5 : ℝ) * N.epsilon :=
    pK4 N old
      (show N.epsilon ≤ 1 / 200 by linarith only [cQ]) u hu fX2.2.le lZ hx.1
  have hden : 0 < 1 - u := by linarith only [fX2.2]
  have oq : (1 / 2 : ℝ) < 1 / (1 - u) :=
    (lt_div_iff₀ hden).mpr (by linarith only [fX2.1])
  have nW : (1 / 4 : ℝ) < r / scale := by
    have h := (abs_le.mp zL).1
    linarith only [h, oq, cQ]
  have aar : scale / 4 ≤ r := by
    have h := (lt_div_iff₀ old.iO).mp nW
    linarith only [h]
  have iv3 := congrArg
    (fun p : Σ r, (F.slice r).carrier => (F.connection p.1).aF p.2) kS
  have bp0 : h ^ 2 * r ≤ K := by
    change h ^ 2 * _ ≤ K at j4
    change _ = r at iv3
    rwa [iv3] at j4
  have jg : scale * h ^ 2 ≤ 4 * K := by
    have h := mul_le_mul_of_nonneg_left aar (sq_nonneg h)
    nlinarith only [h, bp0]
  obtain ⟨gamma, kN, hstart, j6, _himage, uj⟩ :=
    xz1 standard hA cap initial comparison hzero hbase
      hh jh auU sigma oO hy
  let pLl (p : Σ r, (F.slice r).carrier) : Prop :=
    ∃ path : ℝ → (F.slice p.1).carrier,
      Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 path (Icc 0 1) ∧ path 0 = p.2 ∧
      (F.metric p.1).pathELength path 0 1 < ENNReal.ofReal (D * h) ∧
      ∀ w : Qh (𝓡 3) (path 1),
        (mu / h ^ 2) * (F.metric p.1).inner (path 1) w w ≤
          (F.connection p.1).e4 (path 1) w w
  have abf : pLl
      ⟨t + sigma / ((F.parameters.h t)⁻¹ ^ 2), cap.forward sigma oO y⟩ := by
    refine ⟨gamma, kN, hstart, uj, ?_⟩
    rw [j6]
    exact htip
  have xG1 : pLl ⟨origin + u / scale, old.forward u hu x⟩ := kS ▸ abf
  obtain ⟨path, lvI, jD5, xG2, xG3⟩ := xG1
  have hD : 0 < D := by
    have hA0 := F.n5.s9.radius_pos
    dsimp only [D]
    positivity
  have w7 := xDQ N old
    (show N.epsilon ≤ 1 / 2 by linarith only [cQ]) u hu fX2.2.le lZ
    hK hD hh hR jg aHs path lvI hx jD5 xG2
  exact xG4 N old cQ u hu fX2.2.le lZ
    hmu hK hh jg a2B (w7 ⟨zero_le_one, le_rfl⟩) xG3
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.je
theorem xFz
    (g : RiemannianMetric 3 cZ) {U : Set cZ}
    {x : cZ} {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hball : g.ball x r ⊆ U)
    (hdisjoint : Disjoint U {y | g.edist 0 y ≤ ENNReal.ofReal a}) :
    ENNReal.ofReal (a + r) ≤ g.edist 0 x := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : cZ → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hxU : x ∈ U := hball (by
    change g.edist x x < ENNReal.ofReal r
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hr)
  have acH : ENNReal.ofReal a < g.edist 0 x := by
    apply lt_of_not_ge
    exact fun h => Set.disjoint_left.mp hdisjoint hxU h
  by_contra hnot
  have xGa : g.edist x 0 < ENNReal.ofReal (a + r) := by
    have hsymm : g.edist x 0 = g.edist 0 x := Manifold.riemannianEDist_comm
    rw [hsymm]
    exact lt_of_not_ge hnot
  obtain ⟨p, hp0, hp1, hp, uj, _⟩ := g.cY5 x 0 xGa
  have hcont : Qt (fun s => g.edist 0 (p s)) (Icc (0 : ℝ) 1) :=
    (M36.cnk g).comp_continuousOn
      (continuousOn_const.prodMk hp.continuousOn)
  have xGb : ENNReal.ofReal a ∈
      Icc (g.edist 0 (p 1)) (g.edist 0 (p 0)) := by
    rw [hp0, hp1, M36.baX]
    exact ⟨bot_le, acH.le⟩
  obtain ⟨s, hs, oW⟩ := intermediate_value_Icc' zero_le_one hcont xGb
  change g.edist 0 (p s) = ENNReal.ofReal a at oW
  have aoF : p s ∉ U := fun h => Set.disjoint_left.mp hdisjoint h oW.le
  have hxy : ENNReal.ofReal r ≤ g.edist x (p s) := by
    apply le_of_not_gt
    exact fun h => aoF (hball h)
  have hprefix : ENNReal.ofReal r ≤ g.pathELength p 0 s := by
    have h := M36.fmL g hs.1
      (hp.mono (Icc_subset_Icc_right hs.2))
    rw [hp0] at h
    exact hxy.trans h
  have dbs : ENNReal.ofReal a ≤ g.pathELength p s 1 := by
    have h := M36.fmL g hs.2
      (hp.mono (Icc_subset_Icc_left hs.1))
    rw [hp1] at h
    have hsymm : g.edist (p s) 0 = g.edist 0 (p s) := Manifold.riemannianEDist_comm
    rwa [hsymm, oW] at h
  have ajC : ENNReal.ofReal (a + r) ≤ g.pathELength p 0 1 := by
    rw [ENNReal.ofReal_add ha.le hr.le, add_comm]
    exact (add_le_add hprefix dbs).trans_eq (M36.iuE g p hs.1 hs.2)
  exact not_lt_of_ge ajC uj
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.je
theorem pKM (S : afB.{u})
    {theta s : ℝ} (lX : theta < 1) (hs : s ∈ Icc 0 theta) (z : cZ) :
    Nonempty (bm4 S.apM.agW.atlas
      S.apM.agW.flow s (S.aiz.beta * S.setup.epsilon / 3)
      S.aiz.ddy z) ∨
    Nonempty (a6W S.apM.agW.atlas
      S.apM.agW.flow s (S.aiz.beta * S.setup.epsilon / 3) z
      (Ioc (-(1 + S.aiz.beta * S.setup.epsilon / 3)) 0)) ∨
    ∃ N : a6W S.apM.agW.atlas
        S.apM.agW.flow s (S.aiz.beta * S.setup.epsilon / 3) z
        (Icc (-s * (S.apM.agW.flow.connection s).aF z) 0),
      Disjoint N.patch.carrier {y | S.n5.metric.edist 0 y ≤
        ENNReal.ofReal (S.n5.s9.radius + 4)} ∧
      s * (S.apM.agW.flow.connection s).aF z <
        1 + S.aiz.beta * S.setup.epsilon / 3 ∧
      (S.apM.agW.flow.connection s).aF z < 4 := by
  have bcr : s ∈ Ico 0 S.apM.agW.flow.base.lifetime := by
    rw [S.apM.agW.aNY]
    exact ⟨hs.1, hs.2.trans_lt lX⟩
  have cQ : S.setup.epsilon ≤ 1 / 200 := S.setup.a3g.trans (min_le_left _ _)
  have kN : S.aiz.beta * S.setup.epsilon / 3 ≤ 1 / 200 := by
    have h := mul_le_mul S.aiz.c2q.le cQ S.setup.epsilon_pos.le
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [h]
  rcases S.aiz.jTy s bcr z with N | ⟨N, hdisjoint⟩ | N
  · exact Or.inl ⟨N⟩
  · by_cases atN : 1 + S.aiz.beta * S.setup.epsilon / 3 ≤
        s * (S.apM.agW.flow.connection s).aF z
    · exact Or.inr (Or.inl ⟨xzp N atN⟩)
    · have tO := lt_of_not_ge atN
      exact Or.inr (Or.inr ⟨N, hdisjoint, tO,
        (pIJ N kN hdisjoint tO).2⟩)
  · exact Or.inr (Or.inl ⟨N⟩)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xlS
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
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
  exact xlT P S p hp
    (fun _ hs _ azo => xlU S hs azo) r hr hle
end PoincareMT.Proofs.je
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
variable (G : ab9
  (aDa F W history zG ajo
    ajD al4 alf) (acV ⊤))
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qc (Qa ℝ (Fin 3)) G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance : Qd (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
private local instance : Qe G.limit.carrier.carrier := G.limit.carrier.measurableSpace
private local instance : Qf G.limit.carrier.carrier := G.limit.carrier.borelSpace
private local instance : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
private local instance : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
private local instance : SecondCountableTopology G.limit.carrier.carrier :=
  G.limit.carrier.abd
private local instance : Qm G.limit.carrier.carrier := G.limit.connectedSpace
theorem xx2
    (P : alX.{u}) (S : afB.{u})
    {kappa : ℝ} (aaS : 0 < kappa) (hnc : cCy G.limit kappa) :
    ∀ᶠ k in atTop,
      ajR (F (G.subsequence k)) (zG (G.subsequence k))
        ((history (G.subsequence k)).history.forward (zG (G.subsequence k))
          (ajo (G.subsequence k)) (ajD (G.subsequence k)))
        S.setup.epsilon S.setup.C := by
  let R : ∀ i, aG8 ((V).flow i) (F i) :=
    fun i => (history i).history
  obtain ⟨ae8, hC⟩ :=
    xQR P.m04 S G F R aaS hnc
  rcases ae8 with ⟨N, hcenter⟩ | N | N | N
  · exact xQS F W history zG ajo
      ajD al4 alf G P
      (exB P.m04 G.limit kappa aaS hnc) N hcenter
  · filter_upwards [xQT P S G F R aaS hnc hC N]
      with k hk
    exact hk.choose_spec
  · filter_upwards [xQt P S G F R aaS hnc hC N]
      with k hk
    exact hk.choose_spec
  · filter_upwards [xQf P S G F R aaS hnc N]
      with k hk
    exact hk.choose_spec
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xOh
    {M : Type u} [Qb M] [Qc E M] [Qd (𝓡 3) ∞ M]
    (U : TopologicalSpace.Opens M) {K : Set M} (hK : Qi K) (hne : K.Nonempty)
    (P : K → ℝ → ℝ → Qs (𝓡 3) (𝓡 3) E U ∞ → Prop)
    (abp : ∀ q : K, ∃ R ρ : ℝ, 0 < ρ ∧ 2 * ρ < R ∧
      ∃ Φ : Qs (𝓡 3) (𝓡 3) E U ∞,
        Φ.source = Metric.ball 0 R ∧ (Φ 0).val = q.val ∧ P q R ρ Φ) :
    ∃ N : ℕ, ∃ q : Fin (N + 1) → K, ∃ R ρ : Fin (N + 1) → ℝ,
      ∃ Φ : Fin (N + 1) → Qs (𝓡 3) (𝓡 3) E U ∞,
        (∀ i, 0 < ρ i ∧ 2 * ρ i < R i ∧
          (Φ i).source = Metric.ball 0 (R i) ∧ (Φ i 0).val = (q i).val ∧
            P (q i) (R i) (ρ i) (Φ i)) ∧
        K ⊆ ⋃ i, (fun z : E => (Φ i z).val) '' Metric.ball 0 (ρ i) := by
  classical
  choose R ρ hρ hρR Φ hsource hzero hP using abp
  let image := fun q : K => (fun z : E => (Φ q z).val) '' Metric.ball 0 (ρ q)
  have hopen (q : K) : IsOpen (image q) := by
    have hsubset : Metric.ball (0 : E) (ρ q) ⊆ (Φ q).source := by
      rw [hsource q]
      exact Metric.ball_subset_ball (by linarith [hρ q, hρR q])
    have h := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      ((Φ q).toOpenPartialHomeomorph.isOpen_image_of_subset_source
        Metric.isOpen_ball hsubset)
    change IsOpen (Subtype.val '' ((Φ q) '' Metric.ball 0 (ρ q))) at h
    simpa only [image, image_image, Function.comp_def] using h
  have hpoint (q : K) : q.val ∈ image q :=
    ⟨0, Metric.mem_ball_self (hρ q), hzero q⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover image hopen (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hpoint ⟨x, hx⟩⟩)
  have hsne : s.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hqs, _⟩ := mem_iUnion.mp hq
    exact ⟨q, hqs⟩
  obtain ⟨q0, hq0⟩ := hsne
  let label : Fin (Fintype.card s + 1) → s :=
    Fin.cases ⟨q0, hq0⟩ (Fintype.equivFin s).symm
  have agN : Function.Surjective label := by
    intro q
    refine ⟨(Fintype.equivFin s q).succ, ?_⟩
    exact (Fintype.equivFin s).symm_apply_apply q
  refine ⟨Fintype.card s, fun i => (label i).val, fun i => R (label i).val,
    fun i => ρ (label i).val, fun i => Φ (label i).val, ?_, ?_⟩
  · intro i
    exact ⟨hρ _, hρR _, hsource _, hzero _, hP _⟩
  · intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hqs, hxq⟩ := mem_iUnion.mp hq
    obtain ⟨i, hi⟩ := agN ⟨q, hqs⟩
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change x ∈ image (label i).val
    rw [hi]
    exact hxq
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
private noncomputable local instance afis :
    NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afit :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afiu :
    NormedAddCommGroup V := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afiv :
    NormedSpace ℝ V := ContinuousLinearMap.toNormedSpace
private theorem gIH
    {M : Type u} [Qb M] [Qc E M] [Qd (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (Φ : Qs (𝓡 3) (𝓡 3) E M ∞)
    {z : E} (hz : z ∈ Φ.source) {v : E} (hv : v ≠ 0) :
    0 < g.c7 Φ z v v := by
  have hi : (mfderiv (𝓡 3) (𝓡 3) Φ z).IsInvertible :=
    ⟨(Φ.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hz).mfderivToContinuousLinearEquiv
      (by simp), rfl⟩
  have hv' : mfderiv (𝓡 3) (𝓡 3) Φ z v ≠ 0 := by
    intro heq
    apply hv
    apply hi.injective
    simpa only [map_zero] using heq
  exact g.pos (Φ z) _ hv'
variable {S : aew.{u}} {H : ℝ≥0∞}
  (G : ab9 S (acV H))
private local instance afiw :
    Qb G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance afix :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afiy :
    Qd (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xN8
    {d K R ρ : ℝ} (hd : 0 < d) (hK : 0 < K) (_hρ : 0 < ρ) (hρR : 2 * ρ < R)
    (hc : -H.toReal + d / 4 ∈ acV H) (j : ℕ)
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E
      (⟨G.exhaustion.space j, G.exhaustion.ak0 j⟩ :
        TopologicalSpace.Opens G.limit.rS.carrier) ∞)
    (hsource : Φ.source = Metric.ball 0 R) :
    let U : TopologicalSpace.Opens G.limit.rS.carrier :=
      ⟨G.exhaustion.space j, G.exhaustion.ak0 j⟩
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ᶠ k : ℕ in atTop,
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
          ∀ s ∈ Icc (-(3 * d / 4)) 0, ∀ z ∈ Metric.closedBall 0 (2 * ρ), ∀ v : E,
            a * ‖v‖ ^ 2 ≤ (A.metric (s + (-H.toReal + d / 4))).c7
                Φ z v v ∧
              (A.metric (s + (-H.toReal + d / 4))).c7 Φ z v v ≤
                b * ‖v‖ ^ 2 := by
  let U : TopologicalSpace.Opens G.limit.rS.carrier :=
    ⟨G.exhaustion.space j, G.exhaustion.ak0 j⟩
  let c := -H.toReal + d / 4
  let : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
  let gU := (G.limit.flow.metric c).atF
    (Subtype.val : U → G.limit.rS.carrier)
    (Poincare.auM (𝓡 3) U)
  let B0 : E → V := gU.c7 Φ
  have aaV : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ (Metric.ball 0 R) := by
    simpa only [hsource] using Φ.contMDiffOn
  have hB0 : ContDiffOn ℝ ∞ B0 (Metric.ball 0 R) := by
    intro z hz
    exact (gU.aii
      ((aaV z hz).contMDiffAt (Metric.isOpen_ball.mem_nhds hz))).contDiffWithinAt
  have hclosed : Metric.closedBall (0 : E) (2 * ρ) ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hρR
  have hpos : ∀ z ∈ Metric.closedBall 0 (2 * ρ), ∀ v : E, v ≠ 0 →
      0 < B0 z v v := by
    intro z hz v hv
    exact gIH gU Φ (hsource.symm ▸ hclosed hz) hv
  obtain ⟨a0, ha0, C, hC, hbase⟩ := pE4
    Metric.isOpen_ball (isCompact_closedBall (0 : E) (2 * ρ)) hclosed hB0 hpos 0
  have j4 (z : E) (hz : z ∈ Metric.closedBall 0 (2 * ρ)) (v : E) :
      B0 z v v ≤ C * ‖v‖ ^ 2 := by
    have hn : ‖B0 z‖ ≤ C := by
      have h := (hbase z hz).2.1 0 le_rfl
      rw [norm_iteratedFDeriv_zero] at h
      exact h
    calc
      B0 z v v ≤ ‖B0 z v v‖ := le_abs_self _
      _ ≤ ‖B0 z v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B0 z‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (C * ‖v‖) * ‖v‖ := by gcongr
      _ = C * ‖v‖ ^ 2 := by ring
  let image := (fun z : E => (Φ z).val) '' Metric.closedBall 0 (2 * ρ)
  have himage : IsCompact image :=
    (isCompact_closedBall (0 : E) (2 * ρ)).image_of_continuousOn
      (continuous_subtype_val.comp_continuousOn (aaV.continuousOn.mono hclosed))
  have acM := l1V G himage c hc
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨(a0 / 2) * Real.exp (-54 * K * (3 * d / 4)),
    (3 * C / 2) * Real.exp (54 * K * (3 * d / 4)), by positivity, by positivity, ?_⟩
  filter_upwards [acM] with k hk ht A kq yA
  obtain ⟨A', d7, _hnorm, z8, hzero, _hmem, _hclock⟩ :=
    pN8 hd hc.1 A kq
  have axB : ∀ z ∈ Metric.closedBall 0 (2 * ρ), ∀ v : E,
      (a0 / 2) * ‖v‖ ^ 2 ≤ (A'.metric 0).c7 Φ z v v ∧
        (A'.metric 0).c7 Φ z v v ≤ (3 * C / 2) * ‖v‖ ^ 2 := by
    intro z hz v
    have hcmp := hk.2.2 (Φ z).val (mem_image_of_mem _ hz)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) (Φ z)
        (mfderiv (𝓡 3) (𝓡 3) Φ z v)) ht
    rw [← yA (Φ z) (mfderiv (𝓡 3) (𝓡 3) Φ z v)
      (mfderiv (𝓡 3) (𝓡 3) Φ z v)] at hcmp
    change (1 - 1 / 2 : ℝ) * B0 z v v ≤ (A.metric c).c7 Φ z v v ∧
      (A.metric c).c7 Φ z v v ≤ (1 + 1 / 2 : ℝ) * B0 z v v at hcmp
    rw [hzero]
    constructor
    · nlinarith [(hbase z hz).2.2 v, hcmp.1]
    · nlinarith [j4 z hz v, hcmp.2]
  intro s hs z hz v
  have h := gIB (by linarith : 0 < 3 * d / 4) hK.le hρR
    A' Φ (fun t ht x _ => (le_abs_self _).trans (z8 t ht x)) axB hs hz v
  rw [d7 s] at h
  exact h
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xIk
    (j5 : aaM.{u} 3)
    (bPo : cAx.{u} 3)
    {X : Type u} [Qb X] {time : X → ℝ} {I : mO}
    (G : wN 3 X time I)
    {T start : ℝ} (x : (G.slices T).Point)
    (C : blj G T start x.val)
    (aa9 : Icc start T ⊆ I.domain) :
    Nonempty (dUS G T start x.val C) := by
  let v8 : ao8.{0} 3 := {
    jAA := fun _ _ _ _ _ _ g => c7v g
    oNP := fun _ _ _ _ _g D _ hU Y hY =>
      D.kJA hU Y hY
    gxk := fun _ _ _ _ _g D => D.dBG }
  obtain ⟨LG⟩ := bPo.conclusion X time I G
  obtain ⟨E⟩ := LG.exponential.family T x.val x.property
  apply pMi aXQ.{0}
    j5 LG E C aa9
  · intro a c ha hc
    exact l0E aXQ.{0}
      j5 LG E C aa9 ha hc
  · intro b hb bwl
    exact pMj v8 aXQ.{0}
      j5 LG E C aa9 hb bwl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je wI
theorem xKU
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
          ∀ T : ℝ, T ∈
            Icc (wO p.i - 1 / 128) (wO p.i) →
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
  obtain ⟨A, fnB, hA, ixB, ixC⟩ := xKS P S p hp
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
  have hTH : T < O.H := dbj.2.trans_lt cJ0.1
  have hT : 0 < T := by
    have awR := bro p.i
    linarith only [awR, dbj.1]
  have fYv : T ∈ abg O := ⟨hT.le, hTH⟩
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
    exact ⟨F.ao7 htF, ht.2.trans_lt hTH⟩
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
        exact ⟨by linarith [hb.1, ha.1, ht.1], ht.2.trans_lt hTH⟩
      have hbound : -a ≤ rho ^ 2 / 32 := aRM.trans
        (div_le_div_of_nonneg_left (sq_nonneg rho) (by norm_num) (by linarith only [hA]))
      have azm : rho ≤ 1 / 200 :=
        (p.bd5 _).trans (p.setup.a3g.trans (min_le_left _ _))
      have ixF : 0 < T + a / 1 := by
        have hTi := bro p.i
        simp only [div_one]
        nlinarith only [hbound, azm, jD, hTi, dbj.1]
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
        linarith only [aoM, dbj.2]
      exact hmono cnM ((min_le_right _ _).trans (min_le_right _ _))
        (older F O old amQ policy T a hTH.le (hTH.le.trans cJ0.2)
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
      linarith only [hs0, dbj.2]
    have hre : r ≤ F.parameters.epsilon := by rwa [old.aaX]
    exact hmono (p.kappa (Fin.last p.i) / 512) (min_le_left _ _)
      (ixx P (ixv old le_rfl)
        x hr hre test agZ kq ecI le_rfl aFd dUV)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter TopologicalSpace Poincare.Gluing IsManifold
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
theorem xq3
    (U : ℕ → Set E) (hU : ∀ i, IsOpen (U i)) [∀ i, Nonempty (Piece U i)]
    (O : avO (fun i => Piece U i)) (hO : buN U hU O) :
    letI := atE U hU O
    letI := aQU U hU O hO
    ∀ (g : RiemannianMetric 3 (Quotient O.setoid)) (B0 : ℕ → E → Bilin),
    (letI : ∀ i, ChartedSpace E (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
     ∀ i (x : Piece U i) v w, B0 i x v w = g.inner (O.include i x)
       (mfderiv (𝓡 3) (𝓡 3) (O.include i) x v)
       (mfderiv (𝓡 3) (𝓡 3) (O.include i) x w)) →
    ∃ c : ℕ → PartialDiffeomorph (𝓡 3) (𝓡 3) (Quotient O.setoid) E ∞,
      (∀ i, ((c i).symm : E → Quotient O.setoid) =
        adN.aeT U hU (O.include i)) ∧
      (∀ i, (c i).source = range (O.include i)) ∧
      (∀ i, (c i).target = U i) ∧
      (∀ x : Quotient O.setoid, ∃ i, x ∈ (c i).source) ∧
      (∀ i, EqOn (g.c7 (c i).symm) (B0 i) (U i)) ∧
      ∀ i m y, y ∈ U i →
        iteratedFDeriv ℝ m (g.c7 (c i).symm) y =
          iteratedFDeriv ℝ m (B0 i) y := by
  let := atE U hU O
  let := aQU U hU O hO
  intro g B0 d7
  let : ∀ i, ChartedSpace E (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  have hci (i : ℕ) : a9K U hU O i ∈ maximalAtlas (𝓡 3) ∞ (Quotient O.setoid) :=
    subset_maximalAtlas ⟨i, rfl⟩
  let c (i : ℕ) : PartialDiffeomorph (𝓡 3) (𝓡 3) (Quotient O.setoid) E ∞ := {
    toPartialEquiv := (a9K U hU O i).toPartialEquiv
    open_source := (a9K U hU O i).open_source
    open_target := (a9K U hU O i).open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (hci i)
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (hci i) }
  have yQ (i : ℕ) : ((c i).symm : E → Quotient O.setoid) =
      adN.aeT U hU (O.include i) := rfl
  have hcoeff (i : ℕ) : EqOn (g.c7 (c i).symm) (B0 i) (U i) := by
    intro y hy
    let x : Piece U i := ⟨y, hy⟩
    have hd := adN.cRn U hU x
      ((cxX U hU O hO i).contMDiff x)
    rw [yQ i]
    ext v w
    change g.inner (adN.aeT U hU (O.include i) x.val)
      (mfderiv (𝓡 3) (𝓡 3) (adN.aeT U hU (O.include i)) x.val v)
      (mfderiv (𝓡 3) (𝓡 3) (adN.aeT U hU (O.include i)) x.val w) = _
    rw [adN.a6H, hd]
    exact (d7 i x v w).symm
  refine ⟨c, yQ, ?_, ?_, ?_, hcoeff, ?_⟩
  · intro i
    exact (g56 U hU O i).trans (image_univ)
  · intro i
    exact dju U hU O i
  · intro x
    have hx : x ∈ ⋃ i, (a9K U hU O i).source := by
      rw [nLW U hU O]
      trivial
    exact mem_iUnion.mp hx
  · intro i m y hy
    have acP : g.c7 (c i).symm =ᶠ[𝓝 y] B0 i :=
      Filter.Eventually.mono ((hU i).mem_nhds hy) (fun _ hz => hcoeff i hz)
    exact (acP.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds
theorem xq5
    (U : ℕ → Set E) (hU : ∀ i, IsOpen (U i)) [∀ i, Nonempty (Piece U i)]
    {X : Type*} (q : ∀ i, Piece U i → X)
    (M : ℕ → Type u) [∀ k, PseudoMetricSpace (M k)]
    (f : ∀ k, X → M k) (e : ∀ k i, Piece U i → M k)
    (akM : ∀ i K, Qi K → TendstoUniformlyOn
      (fun k (x : Piece U i) => dist (f k (q i x)) (e k i x))
        (fun _ => 0) atTop K) :
    ∀ i K, Qi K → K ⊆ U i → TendstoUniformlyOn
      (fun k y => dist
        (f k (adN.aeT U hU (q i) y))
        (adN.aeT U hU (e k i) y)) (fun _ => 0) atTop K := by
  intro i K hK hKU
  let K' : Set (Piece U i) := Subtype.val ⁻¹' K
  have hK' : Qi K' :=
    (hU i).isOpenEmbedding_subtypeVal.isEmbedding.isInducing.isCompact_preimage'
      hK (by intro y hy; exact ⟨⟨y, hKU hy⟩, rfl⟩)
  rw [Metric.tendstoUniformlyOn_iff]
  intro delta hdelta
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (akM i K' hK') delta hdelta]
    with k hk y hy
  have h := hk (⟨y, hKU hy⟩ : Piece U i) hy
  rw [adN.a6H U hU (q i) (⟨y, hKU hy⟩ : Piece U i),
    adN.a6H U hU (e k i) (⟨y, hKU hy⟩ : Piece U i)]
  exact h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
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
local notation "label" => b2o N
local notation "U" => (fun n => aYc (rho (Sigma.fst (label n))))
local notation "Uset" => (fun n => (U n : Set E))
local notation "hU" => (fun n => TopologicalSpace.Opens.isOpen (U n))
local notation "g" => (fun k : ℕ => RiemannianMetric.aFF
  (M13.ado (kW.metric (F k) (base k)) (Q k)
    (rJ.iO (bGn.original (data k 0 (Nat.zero_le k)))))
  (center k))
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
theorem xq0
    (P : aBn.{u}) (kB : ∀ j, 0 < tau j)
    (atx : ∀ j, 2 * rho j < R j)
    (cQ : ∀ j s, |s| ≤ 2 * rho j →
      ((13 * max (4 * L j / 3) 1) * s ^ 2) *
        Real.exp (max 1 ((13 * max (4 * L j / 3) 1) * s ^ 2)) ≤ 3)
    {sigma : ℕ → ℕ} (oO : StrictMono sigma)
    (B0 : ℕ → E → Bilin) (aG6 : ℕ → ℝ × E → Bilin)
    (hB0 : ∀ n, ContDiffOn ℝ ∞ (B0 n) (U n))
    (aec : ∀ n, ContDiffOn ℝ ∞ (aG6 n)
      (Ioo (-(tau (label n).1 / 2)) 0 ×ˢ (U n : Set E))) :
    letI : ∀ n, Nonempty (U n) := fun n => ⟨bDq (jD (label n).1)⟩
    letI : ∀ n, ChartedSpace E (U n) :=
      fun n => (U n).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ n, IsManifold (𝓡 3) ∞ (U n) :=
      fun n => (U n).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton
    ∀
    (_hzero : ∀ n C, IsCompact C → C ⊆ U n → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ 0 (f0 n (sigma k)))
      (iteratedFDeriv ℝ 0 (B0 n)) atTop C)
    (_hnegative : ∀ n m C, IsCompact C →
      C ⊆ Ioo (-(tau (label n).1 / 2)) 0 ×ˢ (U n : Set E) → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (brn (label n).1
        (fun a => (src (label n).1 a : Type u)) (flow (label n).1)
        (fun a => chart (label n).1 a (label n).2) (f0 n) (sigma k)))
      (iteratedFDeriv ℝ m (aG6 n)) atTop C)
    (g0 : ∀ n, a7w Uset hU n)
    (_hterminal : ∀ n (x : U n) v w, (g0 n).inner x v w = B0 n x v w),
    ∃ G : ∀ n, bY 3 (U n) (Icc (-(tau (label n).1 / 4)) 0),
      (∀ n, (G n).metric 0 = g0 n) ∧
      ∀ n t, t ∈ Icc (-(tau (label n).1 / 4)) 0 → ∀ (x : U n) v w,
        ((G n).metric t).inner x v w =
          (if t < 0 then aG6 n (t, x) else B0 n x) v w := by
  classical
  let : ∀ n, Nonempty (U n) := fun n => ⟨bDq (jD (label n).1)⟩
  let : ∀ n, ChartedSpace E (U n) :=
    fun n => (U n).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ n, IsManifold (𝓡 3) ∞ (U n) :=
    fun n => (U n).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton
  dsimp only
  intro hzero abH g0 yP
  let cyl := fun (j : ℕ) (a : {k : ℕ // j ≤ k}) => (data a.val j a.property).cylinder
  have aMv (j : ℕ) (i : Fin (N j + 1)) :
      ∀ᶠ a in Filter.comap (Subtype.val : {k : ℕ // j ≤ k} → ℕ) atTop,
        cCj S B p (O a.val) (H a.val) (src j a) (cyl j a) (flow j a)
          (nO := r a.val) (L := L j) (eta := 1) (chart j a i) :=
    Filter.Eventually.of_forall (fun a => (data a.val j a.property).good i)
  have hUR (n : ℕ) : (U n : Set E) ⊆ Metric.ball 0 (R (label n).1) :=
    Metric.ball_subset_ball (by linarith [jD (label n).1, atx (label n).1])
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
  have hz (n : ℕ) (x : E) (hx : x ∈ U n) :
      Tendsto (fun k => f0 n (sigma k) x) atTop (𝓝 (B0 n x)) := by
    have h := (hzero n {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
      (mem_singleton x)
    have heval := ((ContinuousMultilinearMap.uniformContinuous_eval_const
      (𝕜 := ℝ) (0 : Fin 0 → E)).continuous.tendsto _).comp h
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using heval
  have an1 (n : ℕ) : ∃ G : bY 3 (U n) (Icc (-(tau (label n).1 / 4)) 0),
      G.metric 0 = g0 n ∧ ∀ t ∈ Icc (-(tau (label n).1 / 4)) 0, ∀ (x : U n) v w,
        (G.metric t).inner x v w =
          (if t < 0 then aG6 n (t, x) else B0 n x) v w := by
    let j := (label n).1
    let i := (label n).2
    let coeff := fun z : ℝ × E => if z.1 < 0 then aG6 n z else B0 n z.2
    have hclosed := pF7 j S B p P
      (kB j) (jD j) (atx j) (cQ j)
      (fun a => F a.val) (fun a => O a.val) (fun a => W a.val) (fun a => H a.val)
      (fun a => (F a.val).slice (base a.val))
      (fun a => base a.val) (fun a => Q a.val) (fun a => r a.val)
      (src j) (cyl j) (flow j) (fun a => chart j a i) (aMv j i)
      (f0 n) (yA n) oO (B0 n) (aG6 n) (hB0 n) (aec n) (hz n) (abH n)
    have hbound := (jTi j S B p P
      (kB j) (jD j) (atx j) (cQ j)
      (fun a => F a.val) (fun a => O a.val) (fun a => W a.val) (fun a => H a.val)
      (fun a => (F a.val).slice (base a.val))
      (fun a => base a.val) (fun a => Q a.val) (fun a => r a.val)
      (src j) (cyl j) (flow j) (fun a => chart j a i) (aMv j i)
      (f0 n) (yA n)).1
    apply xrp U n j (fun a => (src j a : Type u))
      (kB j) (hUR n) (flow j) (fun a => chart j a i) (f0 n) oO
      coeff hclosed.1 hclosed.2.1 ?_ hclosed.2.2 (g0 n) ?_
    · intro t ht x hx
      refine ⟨eci (13 * max (4 * L j / 3) 1) (tau j),
        gHv _ _, ?_⟩
      filter_upwards [oO.tendsto_atTop.eventually hbound] with k hk v
      exact hk t ⟨by linarith [kB j, ht.1], ht.2⟩ x hx v
    · intro x v w
      simpa only [coeff, lt_self_iff_false, if_false] using yP n x v w
  choose G hG hcoeff using an1
  exact ⟨G, hG, hcoeff⟩
end Family
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter Metric TopologicalSpace Poincare.Gluing Poincare.Analysis.Calculus
open scoped Manifold ContDiff Topology NNReal
universe u
namespace PoincareMT.je
open adN
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
section Charts
variable (U : ℕ → Opens E) [∀ n, Nonempty (U n)]
local notation "Uset" => (fun n => (U n : Set E))
local notation "hU" => (fun n => TopologicalSpace.Opens.isOpen (U n))
noncomputable local instance afd2 (n : ℕ) : Qc E (U n) :=
  (U n).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
noncomputable local instance afd3 (n : ℕ) : Qd (𝓡 3) ∞ (U n) :=
  (U n).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton
local instance afd4 : ∀ n, LocallyCompactSpace (Piece Uset n) :=
  fun n => (U n).isOpen.locallyCompactSpace
local instance afd5 : ∀ n, LocallyCompactSpace (U n) :=
  fun n => (U n).isOpen.locallyCompactSpace
theorem xsW
    {M : ℕ → Type u} [∀ k, MetricSpace (M k)] [∀ k, ChartedSpace E (M k)]
    [∀ k, IsManifold (𝓡 3) ∞ (M k)]
    (maps : ∀ k n, U n → M k)
    (D : ∀ n n', C(U n × U n', ℝ))
    (hD : ∀ n n' x y, Tendsto (fun k => dist (maps k n x) (maps k n' y)) atTop
      (𝓝 (D n n' (x, y))))
    (L : ℕ → ℝ≥0) (he : ∀ k n, LipschitzWith (L n) (maps k n))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (jG : ∀ k n x y, c n * dist x y ≤ dist (maps k n x) (maps k n y))
    (hopen : ∀ k n, Topology.IsOpenEmbedding (maps k n))
    (hconn : ∀ k (x : M k) r, IsPreconnected (ball x r))
    (hsmooth : ∀ k n, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (maps k n))
    (g : ∀ k, RiemannianMetric 3 (M k))
    (qO : ∀ n, ax4 (U n)
      (fun k => (g k).c7 (aeT Uset hU (maps k n))))
    (aBS : ∀ n K, IsCompact K → K ⊆ U n →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤ (g k).c7
          (aeT Uset hU (maps k n)) x v v)
    (hO : buN Uset hU (a7W hD L he c hc jG hopen hconn))
    (tau : ℕ → ℝ) (G : ∀ n, bY 3 (U n) (Icc (-tau n) 0))
    (f : ℕ → ℕ → ℝ × E → V) (coeff : ℕ → ℝ × E → V)
    (hcoeff : ∀ n t, t ∈ Icc (-tau n) 0 → ∀ (x : U n) v w,
      ((G n).metric t).inner x v w = coeff n (t, x) v w)
    (hconv : ∀ n t, t ∈ Icc (-tau n) 0 →
      TendstoLocallyUniformlyOn (fun k x => f n k (t, x))
        (fun x => coeff n (t, x)) atTop (U n))
    (afe : ∀ n t, t ∈ Icc (-tau n) 0 →
      ContinuousOn (fun x => coeff n (t, x)) (U n))
    (hsource : ∀ i j t, t ∈ Icc (-tau i) 0 → t ∈ Icc (-tau j) 0 →
      ∀ x ∈ Subtype.val '' overlap (fun n n' => D n n') i j,
      ∀ᶠ k in atTop, ∀ v w,
        let T := azr Uset hU
          (fun y => Function.invFun (maps k j) (maps k i y))
        f j k (t, T x) (fderiv ℝ T x v) (fderiv ℝ T x w) = f i k (t, x) v w) :
    let O := a7W hD L he c hc jG hopen hconn
    letI := atE Uset hU O
    letI := aQU Uset hU O hO
    ∀ i j t, t ∈ Icc (-tau i) 0 → t ∈ Icc (-tau j) 0 →
      ∀ (x : U i) (y : U j), O.include i x = O.include j y →
      ∀ (a b : TangentSpace (𝓡 3) x) (c d : TangentSpace (𝓡 3) y),
        mfderiv (𝓡 3) (𝓡 3) (O.include i) x a =
          mfderiv (𝓡 3) (𝓡 3) (O.include j) y c →
        mfderiv (𝓡 3) (𝓡 3) (O.include i) x b =
          mfderiv (𝓡 3) (𝓡 3) (O.include j) y d →
        ((G i).metric t).inner x a b = ((G j).metric t).inner y c d := by
  let O := a7W hD L he c hc jG hopen hconn
  let := atE Uset hU O
  let := aQU Uset hU O hO
  have hbound := fun i j => ePb
    Uset hU hD L he c hc jG hopen hconn hsmooth g qO aBS i j
  have hq : ∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (O.include i) :=
    fun i => cxX Uset hU O hO i
  dsimp only
  intro i j t hti htj x y hxy a b v w ha hb
  apply xsl O hq i j (hO i j)
    ((G i).metric t) ((G j).metric t) ?_ x y hxy a b v w ha hb
  apply xsa Uset hU O hO i j
    ((G i).metric t) ((G j).metric t)
    (fun z => coeff i (t, z)) (fun z => coeff j (t, z))
    (hcoeff i t hti) (hcoeff j t htj)
  apply xr3 Uset hU hD L he c hc jG
    hopen hconn hsmooth i j (hbound i j)
    (fun k z => f i k (t, z)) (fun k z => f j k (t, z))
    (fun z => coeff i (t, z)) (fun z => coeff j (t, z))
    ?_ (hconv j t htj) (afe j t htj) (hsource i j t hti htj)
  intro z hz v w
  have hev : Continuous (fun A : V => A v w) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  exact (hev.tendsto _).comp ((hconv i t hti).tendsto_at hz)
end Charts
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
  [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem ydo
    (N : d9 g) (hε : N.epsilon ≤ 1 / 200) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (h : RiemannianMetric 3 (Qa ℝ (Fin 3))) (D : aO h)
    (heq : h.jd =ᶠ[𝓝 0] N.bv2 q s)
    (a b : Fin 3) :
    |D.e4 0 (afE a) (afE b) -
      bJD.eyk a b| ≤ bJD.foD a b := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    h.inner 0 (afE i) (afE j)
  let B := A⁻¹
  have hdet : A.det ≠ 0 := by
    let : Bundle.RiemannianBundle
        (Qh (𝓡 3) : Qa ℝ (Fin 3) → Type _) := ⟨h.toRiemannianMetric⟩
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
  rw [D.pWV 0 afE]
  apply bJD.ydp A B hAB d7 _ ?_ ?_ kq a b
  · intro i k l
    have ht := D.awa 0 (afE i)
      (afE i) (afE k)
      (afE l)
    linarith
  · intro i j k
    have ht := D.ayW 0 (afE i)
      (afE j) (afE k)
      (afE k)
    linarith
theorem ydk
    (N : d9 g) (D : aO g) (hε : N.epsilon ≤ 1 / 200)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (a b : Fin 3) :
    |D.e4 (N.bmV q s 0)
        (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0
          (afE a))
        (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0
          (afE b)) -
      bJD.eyk a b| ≤ bJD.foD a b := by
  obtain ⟨h, Dh, heq⟩ := N.gDp q hs
  rw [← (N.iob D q hs Dh heq).2]
  exact N.ydo hε q hs h Dh heq a b
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.av6
variable {G : uO.{u}} {T : ℝ}
  {E : awo G T} {K : aRs E} (e : av6 K)
theorem pV6
    (kZ : ∀ D : Set ℝ, Qi D →
      Qi ((E.extended.connection T).aF ⁻¹' D))
    (Y : aKh (E.extended.metric T)) (n : ℕ)
    (htail : Subtype.val '' e.tail n ⊆ Y.carrier) :
    ∀ a ∈ Ioo (0 : ℝ) 1, ∃ k : ℕ, n ≤ k ∧
      ∀ m : ℕ, k ≤ m →
        Subtype.val '' e.tail m ⊆ Y.iG.cylinder.tail (!Y.aJb_side) a := by
  obtain ⟨k, hk⟩ := e.jWp kZ Y.cap
  let m := max n k
  have hsub : Subtype.val '' e.tail m ⊆ Y.iG.carrier := by
    intro x hx
    have hxY := htail (image_mono (e.nested (le_max_left _ _)) hx)
    rw [Y.aCZ_union] at hxY
    exact hxY.resolve_left (fun h => disjoint_left.mp (hk m (le_max_right _ _)) hx h)
  let iG : auu (E.extended.metric T) (Subtype.val '' e.tail m) :=
    { Y.iG with aCA := hsub }
  obtain ⟨side, kH⟩ := e.izf m iG
  have hne : side ≠ Y.aJb_side := by
    intro heq
    obtain ⟨a, ha, hcap⟩ := Y.aJb.iG_tail
    obtain ⟨l, _, hl⟩ := kH a ha
    apply e.ec3 l
      (Y.cap.fZb (E.extended.connection T) kZ)
    apply (hl l le_rfl).trans
    exact (show iG.cylinder.tail side a ⊆ Y.cap.carrier by
      simpa only [iG, heq] using hcap).trans subset_closure
  have heq : side = !Y.aJb_side := by
    cases side <;> cases h : Y.aJb_side <;> simp_all
  intro a ha
  obtain ⟨l, hml, hl⟩ := kH a ha
  refine ⟨l, (le_max_left n k).trans hml, ?_⟩
  simpa only [iG, heq] using hl
end PoincareMT.av6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem ydI
    (N : d9 g) (D : aO g) (hε : N.epsilon ≤ 1 / 200)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    |N.scale ^ 2 * D.aF (N.cO (q, s)) - 1| < 1 / 2 := by
  obtain ⟨h, Dh, heq⟩ := N.gDp q hs
  have hscalar := N.ydJ hε q hs h Dh heq
  rw [(N.iob D q hs Dh heq).1] at hscalar
  exact hscalar
theorem iAr
    (N : d9 g) (D : aO g) (hε : N.epsilon ≤ 1 / 200)
    {x : M} (hx : x ∈ N.carrier) :
    |N.scale ^ 2 * D.aF x - 1| < 1 / 2 := by
  have hs := (N.aa3 x hx).2
  have h := N.ydI D hε (N.dD x).1 hs
  have hmap := N.cO_eq
    ((N.dD x).1, ⟨(N.dD x).2, hs⟩)
  rw [N.dD_right x hx] at hmap
  rw [← hmap] at h
  exact h
theorem pWY
    (N : d9 g) (D : aO g) (hε : N.epsilon ≤ 1 / 200)
    {x : M} (hx : x ∈ N.carrier) :
    D.aF N.center / 2 ≤ D.aF x ∧
      D.aF x ≤ 2 * D.aF N.center := by
  have hc := abs_lt.mp (N.iAr D hε hx)
  have hn := N.fkn D
  have jg := sq_pos_of_pos N.iO
  constructor
  · apply (mul_le_mul_iff_right₀ jg).mp
    nlinarith only [hc.1, hn]
  · apply (mul_le_mul_iff_right₀ jg).mp
    nlinarith only [hc.2, hn]
theorem ydK
    (N : d9 g) (D : aO g) (hε : N.epsilon ≤ 1 / 200)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    |N.scale ^ 2 * D.aF (N.cO (q, s)) - 1| < 1 / 3 := by
  obtain ⟨h, Dh, heq⟩ := N.gDp q hs
  have hscalar := N.pWZ hε q hs h Dh heq
  rw [(N.iob D q hs Dh heq).1] at hscalar
  exact hscalar
theorem iAH
    (N : d9 g) (D : aO g) (hε : N.epsilon ≤ 1 / 200)
    {x : M} (hx : x ∈ N.carrier) :
    |N.scale ^ 2 * D.aF x - 1| < 1 / 3 := by
  have hs := (N.aa3 x hx).2
  have h := N.ydK D hε (N.dD x).1 hs
  have hmap := N.cO_eq
    ((N.dD x).1, ⟨(N.dD x).2, hs⟩)
  rw [N.dD_right x hx] at hmap
  rw [← hmap] at h
  exact h
theorem gJO
    (N : d9 g) (D : aO g) (hε : N.epsilon ≤ 1 / 200)
    {x y : M} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    D.aF x < 2 * D.aF y := by
  have j4 := (abs_lt.mp (N.iAH D hε hx)).2
  have jG := (abs_lt.mp (N.iAH D hε hy)).1
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos N.iO)).mp
  nlinarith only [j4, jG]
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
open alE.Terminal.Gluing a11
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qf M] [T2Space M] [T3Space M] [SecondCountableTopology M]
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
def ygN
    (cuts : ∀ i, bk1 (J i).b9)
    (ana : closure (U : Set (N.limit.extension.extended.slice T).carrier) =
      boZ (N.limit.extension.extended.connection T) I.rho \
        ⋃ i, (cuts i).tail) : chc (E) where
  cuts i := cuts ((Fintype.equivFin ι).symm i)
  c2l := by
    rw [B.yg9]
    change closure (U : Set (N.limit.extension.extended.slice T).carrier) =
      boZ (N.limit.extension.extended.connection T)
        (F.parameters.delta T * F.parameters.r T) \
          ⋃ i : Fin (Fintype.card ι), (cuts ((Fintype.equivFin ι).symm i)).tail
    have hunion : (⋃ i : Fin (Fintype.card ι),
        (cuts ((Fintype.equivFin ι).symm i)).tail) = ⋃ i, (cuts i).tail :=
      (Fintype.equivFin ι).symm.surjective.iUnion_comp (fun i => (cuts i).tail)
    rw [hunion, ← I.fou]
    exact ana
end PoincareMT.aGO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.aGO
open alE.Terminal.Gluing a11 alE
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qf M] [T2Space M] [T3Space M] [SecondCountableTopology M]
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
local notation "C" => vY J R U hU hd hc
local instance : Nonempty (C).carrier := l8y J R U hU hd hc
variable {lifetime : ℝ≥0∞}
  (O : bY 3 (vY J R U hU hd hc).carrier
    {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < lifetime})
  (bX0 : (⟨vY J R U hU hd hc, bUi J R U hU hd hc⟩ : bln.{u}) =
    ajG.family F T (vY J R U hU hd hc) O T)
local notation "E" => B.iAW σ lZ J R U hU hd hc ach hUn cW
  hcompact lP htime hdelta jg (ajG.family F T C O)
  (fun t ht => Eq.symm (ajG.bA9 F T C O ht)) bX0
theorem l8S (a b : ℝ) (hab : a < b)
    (hJ : Icc a b ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < lifetime})
    (hfree : Disjoint (ajG.bUf F T) (Ioc a b))
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ Ico σ.1 T) (ht' : t ∈ Ico σ.1 T)
    (x : (ajG.slice F T C O σ.1).carrier) :
    (ajG.bAT F T C O I.azJ hab hJ hfree).transport
      ⟨s, hs⟩ ⟨t, ht⟩ ((E).abr ⟨s, hs'⟩ x) =
        (E).abr ⟨t, ht'⟩ x := by
  have hb : b < T := (ajG.foy F T hfree).resolve_right
    (fun ha => (not_lt_of_ge (ha.trans hs.1)) hs'.2)
  have hold : Icc a b ⊆ F.vO := by
    intro q hq
    rw [I.azJ]
    exact ⟨(hJ hq).1, hq.2.trans_lt hb⟩
  have c3h := hfree.mono_left (subset_insert T F.lG)
  obtain ⟨y, rfl⟩ := (identify _ _ (ajG.bA9 F T C O σ.2.2).symm).surjective x
  have hident (q : Ico σ.1 T) :=
    B.l8T σ lZ J R U hU hd hc ach hUn cW
      hcompact lP htime hdelta jg (ajG.family F T C O)
      (fun _ ht => (ajG.bA9 F T C O ht).symm) bX0 q y
  exact (congrArg ((ajG.bAT F T C O I.azJ hab hJ hfree).transport
    ⟨s, hs⟩ ⟨t, ht⟩) (hident ⟨s, hs'⟩)).trans
    ((ajG.fZN F T C O I.azJ hab hJ hfree
      hb hold c3h ⟨s, hs⟩ ⟨t, ht⟩
      (I.akS.bX2 (B.brs σ) ⟨s, hs'⟩ y)).trans
      ((congrArg (ajG.bel F T C O t ht'.2)
        (I.akS.pXB (B.brs σ) a b hab hold c3h
          s t hs ht hs' ht' y)).trans (hident ⟨t, ht'⟩).symm))
variable (hC : Qi (univ : Set (vY J R U hU hd hc).carrier))
  (hRP : chd (vY J R U hU hd hc))
  (hB : ENNReal.ofReal T < lifetime)
  (aBT : lifetime ≠ ⊤ → ∀ a s : ℝ, s < lifetime.toReal →
    ∃ t ∈ Ioo (max T s) lifetime.toReal, ∃ x : (vY J R U hU hd hc).carrier,
      a < (O.connection t).iQ x)
local notation "compat" => B.l8S σ lZ J R U hU hd hc
  ach hUn cW hcompact lP htime hdelta jg O bX0
local notation "K" => bpd.dFI I C O E
local notation "A" => bpd.extension I C O K hC hRP hB aBT compat
set_option maxHeartbeats 800000 in
theorem yhr
    [Nonempty ((A).extended.slice T).carrier]
    (ν : ι → aIR N.limit.extension (F.parameters.delta T))
    (iAX : ∀ i, (J i).b9 = (ν i).atU
      ((hdelta i) ▸ (J i).b9.aiJ))
    (hT : T ∈ (A).extended.lG) :
    ∀ i, Nonempty (bPS (A).extended T hT i) := by
  have heq : K = (A).extended.event T hT :=
    (bpd.jYh I C O K hT).symm
  have hcount := congrArg (fun evt => evt.w6) heq
  intro j
  let i : Fin (Fintype.card ι) := Fin.cast hcount.symm j
  let k := (Fintype.equivFin ι).symm i
  have z4 : ∃ cylinder : rJ (A).extended
      (N.limit.extension.extended.slice T) T ((J k).b9.scale⁻¹ ^ 2)
      (Ioo (-1 : ℝ) 0) (J k).b9.carrier,
      (∀ s hs, ∀ ht : T + s / (J k).b9.scale⁻¹ ^ 2 ∈ Ico σ.1 T,
        ∀ x ∈ (J k).b9.carrier,
          cylinder.forward s hs x = (E).abr
            ⟨T + s / (J k).b9.scale⁻¹ ^ 2, ht⟩ ((E).aaA.inverse x)) ∧
      aiP ((A).extended.parameters.delta T) (Ioc (-1 : ℝ) 0)
        (fun s => if s = 0 then fun z v w => (J k).b9.scale⁻¹ ^ 2 *
          oP (N.limit.extension.extended.metric T)
            (J k).b9.cO z v w
        else azP cylinder (J k).b9.cO s) := by
    rw [iAX k]
    refine ⟨B.jYk (ν k) A, ?_,
      B.yhm (ν k) A⟩
    intro s hs ht x hx
    exact (B.yhk (ν k) A σ s hs ht x hx).trans
      (B.yg8 σ lZ J R U hU hd hc
        ach hUn cW hcompact lP htime hdelta jg (ajG.family F T C O)
        (fun t ht => (ajG.bA9 F T C O ht).symm) bX0 ⟨_, ht⟩ x).symm
  obtain ⟨cylinder, href, hcomp⟩ := z4
  have hi : Nonempty (bPS (A).extended T hT (Fin.cast hcount i)) :=
    ⟨@bpd.pYk (A).extended T hT inferInstance
      K heq i cylinder href hcomp⟩
  simpa only [i, Fin.cast_cast, Fin.cast_refl, id_eq] using hi
end PoincareMT.aGO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
theorem yol
    (P : aBn.{u}) {F : kW.{u}} {O : adG F}
    (D : bcN F O) (H : ccb D) {start : ℝ} (hstart : 0 ≤ start)
    (C : blj H.e9.geometry.toacL D.time start
      ((H.e9.geometry.ag2 D.time).identification H.center).val) :
    Nonempty (dUS H.e9.geometry.toacL D.time start
      ((H.e9.geometry.ag2 D.time).identification H.center).val C) := by
  let G := H.e9.geometry.toacL
  let x : G.Point :=
    ((H.e9.geometry.ag2 D.time).identification H.center).val
  have hbase : G.e9.rW x = D.time :=
    ((H.e9.geometry.ag2 D.time).identification H.center).property
  have aa9 : Icc start D.time ⊆ H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    intro t ht
    exact ⟨hstart.trans ht.1, ht.2⟩
  obtain ⟨LG⟩ := P.m14.conclusion _ _ _ G
  obtain ⟨E⟩ := LG.exponential.family D.time x hbase
  apply pMi aXQ.{0}
    P.m12 LG E C aa9
  · intro a c ha hc
    exact l0E aXQ.{0}
      P.m12 LG E C aa9 ha hc
  · intro b hb bwl
    exact pMj (ihX.{0} 3)
      aXQ.{0} P.m12 LG E C aa9 hb bwl
theorem ykt (P : aBn.{u})
    {K : agd} (p : afC K)
    (nO cutoff rho : ℝ) : pZd.{u} p nO cutoff rho := by
  intro F O _inputs D H _htime _hr C _hbarrier
  exact yol P D H (by unfold wO; positivity) C
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem xUo
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    {K : Set G.limit.carrier.carrier} (hK : Qi K)
    (mo : ∀ x ∈ K, 0 < (G.limit.flow.connection t).aF x)
    {B : ℝ} (hB : 0 < B) :
    ∃ bkl : Set G.limit.carrier.carrier, Qi bkl ∧ K ⊆ bkl ∧
      ∃ Lambda : ℝ, 0 < Lambda ∧
        ∀ᶠ k in atTop, ∃ htk : t ∈ Icc (-G.exhaustion.time k) 0,
          bkl ⊆ (bQa G k t htk).source ∧
          ∀ x ∈ K, ∀ C : nJ ((S.flow (G.subsequence k)).metric
              ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))),
            C.aan ≤ B →
            C.connection = (S.flow (G.subsequence k)).connection
              ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k)) →
            bQa G k t htk x ∈ C.core →
            C.carrier ⊆ (bQa G k t htk).target ∧
              (bQa G k t htk).symm '' C.carrier ⊆ bkl ∧
              S.scale (G.subsequence k) * C.tZ.scale ^ 2 ≤ Lambda := by
  have hf : Qt (G.limit.flow.connection t).aF K :=
    (G.limit.flow.atH t ht).continuous.continuousOn
  obtain ⟨b, hb, hbound⟩ := hK.exists_forall_le' hf mo
  let m := b / 2
  have hm : 0 < m := by dsimp [m]; positivity
  let r := B * m ^ (-1 / 2 : ℝ)
  have hr : 0 < r := mul_pos hB (Real.rpow_pos_of_pos hm _)
  obtain ⟨bkl, aeB, hKK, hcover⟩ := pPK G ht hK hr
  refine ⟨bkl, aeB, hKK, B / m, div_pos hB hm, ?_⟩
  filter_upwards [hcover, iyD G ht hK hm] with k hc hs
  obtain ⟨htk, hsource, ahJ⟩ := hc
  obtain ⟨eVs, _, hscalar⟩ := hs
  refine ⟨htk, hsource, ?_⟩
  intro x hx C hCB aeS lP
  have o7 : bQa G k t htk x ∈ C.carrier := by
    rw [C.ar6] at lP
    have hclosed := interior_subset lP
    rw [C.al8] at hclosed
    exact hclosed.1
  have aiA : m ≤ C.connection.aF
      (bQa G k t htk x) / S.scale (G.subsequence k) := by
    rw [aeS]
    have h := hscalar x hx
    change |((S.flow (G.subsequence k)).connection
      ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))).aF
      (bQa G k t htk x) / S.scale (G.subsequence k) -
      (G.limit.flow.connection t).aF x| < m at h
    have hb' : b = 2 * m := by dsimp [m]; ring
    linarith [(abs_lt.mp h).1, hbound x hx]
  obtain ⟨fYW, jg⟩ := xUn C
    (S.aez (G.subsequence k)) hm hCB o7 aiA
  refine ⟨fun y hy => ((ahJ x hx).2 y (fYW hy)).1, ?_, jg⟩
  rintro y ⟨z, hz, rfl⟩
  exact ((ahJ x hx).2 z (fYW hz)).2
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped PoincareMT.dFs
noncomputable section
set_option maxSynthPendingDepth 12
open Set MeasureTheory Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
local notation "E2" => EuclideanSpace ℝ (Fin 2)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : uO.{u}} {t epsilon : ℝ}
  (N : zS F t epsilon) (hepsilon : epsilon ≤ 1 / 200)
  {tau : ℝ} (kB : tau ∈ Ioc (-1) 0) (kF : -(1 / 2 : ℝ) ≤ tau)
private def bQb :
    e8 → (F.slice (t + tau / (N.scale⁻¹ ^ 2))).carrier :=
  fun z => N.alC.forward tau kB (N.cO z)
include hepsilon in
private theorem iyJ :
    Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (bQb N kB) (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) := by
  let N0 := atU N (show epsilon < 1 / 2 by linarith)
  exact (N.alC.aa6 tau kB).comp N.acz
    (fun z hz => N0.acj hz)
include hepsilon in
private theorem xUG
    {z : e8} (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (v : aiK z) :
    (N.scale / 2) ^ 2 * ada 0 z v v ≤
      oP (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
        (bQb N kB) z v v := by
  have h := (abs_le.mp (l3z N kB hz v)).1
  have aaW : 0 ≤ (ady 2).inner z.1 v.1 v.1 := by
    rw [buU, RiemannianMetric.a8E]
    exact real_inner_self_nonneg
  have hzero : 0 ≤ ada 0 z v v := by
    change 0 ≤ 2 * (1 - 0) * (ady 2).inner z.1 v.1 v.1 + v.2 * v.2
    nlinarith [mul_self_nonneg v.2]
  have oq : ada 0 z v v ≤
      ada tau z v v := by
    change 2 * (1 - 0) * (ady 2).inner z.1 v.1 v.1 + v.2 * v.2 ≤
      2 * (1 - tau) * (ady 2).inner z.1 v.1 v.1 + v.2 * v.2
    nlinarith [mul_nonpos_of_nonpos_of_nonneg kB.2 aaW]
  have zL : 36 * epsilon * ada 0 z v v ≤
      (3 / 4 : ℝ) * ada 0 z v v :=
    mul_le_mul_of_nonneg_right (by linarith) hzero
  have aiA : ada 0 z v v / 4 ≤
      N.scale⁻¹ ^ 2 * oP (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
        (bQb N kB) z v v := by
    change _ ≤ N.scale⁻¹ ^ 2 * oP _
      (fun y => N.alC.forward tau kB (N.cO y)) z v v
    linarith
  calc
    _ = N.scale ^ 2 * (ada 0 z v v / 4) := by ring
    _ ≤ N.scale ^ 2 * (N.scale⁻¹ ^ 2 * oP
        (F.metric (t + tau / (N.scale⁻¹ ^ 2))) (bQb N kB) z v v) :=
      mul_le_mul_of_nonneg_left aiA (sq_nonneg _)
    _ = _ := by field_simp [N.iO.ne']
include hepsilon kF in
private theorem xUH
    (p : aZ) {z : ℝ} (hz : z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (v : Qh (𝓡 2) p) :
    oP (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
        (bQb N kB) (p, z) (v, 0) (v, 0) ≤
      (2 * N.scale) ^ 2 * (ady 2).inner p v v := by
  have h := (abs_le.mp
    (l3z N kB (z := (p, z)) hz (v, 0))).2
  have aaW : 0 ≤ (ady 2).inner p v v := by
    rw [buU, RiemannianMetric.a8E]
    exact real_inner_self_nonneg
  have hc : 2 * (1 - tau) + 72 * epsilon ≤ (4 : ℝ) := by linarith
  have hm := mul_le_mul_of_nonneg_right hc aaW
  have aiA : N.scale⁻¹ ^ 2 * oP
      (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
        (bQb N kB) (p, z) (v, 0) (v, 0) ≤
      4 * (ady 2).inner p v v := by
    change N.scale⁻¹ ^ 2 * oP _ _ (p, z) (v, 0) (v, 0) -
      (2 * (1 - tau) * (ady 2).inner p v v + 0 * 0) ≤
        36 * epsilon * (2 * (1 - 0) * (ady 2).inner p v v + 0 * 0) at h
    change N.scale⁻¹ ^ 2 * oP (F.metric _)
      (fun y => N.alC.forward tau kB (N.cO y))
        (p, z) (v, 0) (v, 0) ≤ _
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left aiA (sq_nonneg N.scale)
  have hcancel : N.scale ^ 2 * (N.scale⁻¹ ^ 2 * oP
      (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
        (bQb N kB) (p, z) (v, 0) (v, 0)) =
      oP (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
        (bQb N kB) (p, z) (v, 0) (v, 0) := by
    field_simp [N.iO.ne']
  rw [hcancel] at hmul
  nlinarith
include hepsilon in
private theorem xUI
    (p : aZ) {z : ℝ} (hz : z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    oP (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
        (bQb N kB) (p, z) (0, 1) (0, 1) ≤
      (2 * N.scale) ^ 2 := by
  have h := (abs_le.mp
    (l3z N kB (z := (p, z)) hz (0, 1))).2
  have oq (a : ℝ) : ada a (p, z) (0, 1) (0, 1) = 1 := by
    simp only [ada, map_zero, mul_one]
    change 2 * (1 - a) * inner ℝ (0 : EuclideanSpace ℝ (Fin 3)) 0 + 1 = 1
    simp
  rw [oq, oq] at h
  have aiA : N.scale⁻¹ ^ 2 * oP
      (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
        (bQb N kB) (p, z) (0, 1) (0, 1) ≤ 4 := by
    change N.scale⁻¹ ^ 2 * oP (F.metric _)
      (fun y => N.alC.forward tau kB (N.cO y))
        (p, z) (0, 1) (0, 1) ≤ _
    linarith
  have hmul := mul_le_mul_of_nonneg_left aiA (sq_nonneg N.scale)
  have hcancel : N.scale ^ 2 * (N.scale⁻¹ ^ 2 * oP
      (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
        (bQb N kB) (p, z) (0, 1) (0, 1)) =
      oP (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
        (bQb N kB) (p, z) (0, 1) (0, 1) := by
    field_simp [N.iO.ne']
  rw [hcancel] at hmul
  nlinarith
include hepsilon kF in
private theorem xUJ (q : aZ) (x : E2) :
    (F.metric (t + tau / (N.scale⁻¹ ^ 2))).edist
      (bQb N kB (q, 0))
      (bQb N kB ((chartAt E2 q).symm x, 0)) ≤
        ENNReal.ofReal (2 * N.scale * ‖x‖) := by
  let g := F.metric (t + tau / (N.scale⁻¹ ^ 2))
  let dQ := bQb N kB
  let c := chartAt E2 q
  let f : E2 → (F.slice (t + tau / (N.scale⁻¹ ^ 2))).carrier :=
    fun y => dQ (c.symm y, 0)
  have hz : (0 : ℝ) ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have jU (y : E2) : Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      dQ (c.symm y, 0) :=
    (iyJ N hepsilon kB).contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)
  have hf : Ql (𝓡 2) (𝓡 3) 1 f := by
    intro y
    have hs : Qn (𝓡 2) (𝓡 3) ∞ f y :=
      (jU y).comp y (g := dQ) (f := fun y : E2 => (c.symm y, (0 : ℝ)))
        ((cer q y).prodMk contMDiffAt_const)
    exact hs.of_le (by simp)
  have hd (y : E2) (v : Qh (𝓡 2) y) :
      mfderiv (𝓡 2) (𝓡 3) f y v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) dQ (c.symm y, 0)
          (mfderiv (𝓡 2) (𝓡 2) c.symm y v, 0) := by
    change mfderiv (𝓡 2) (𝓡 3) (dQ ∘ fun y => (c.symm y, 0)) y v = _
    rw [mfderiv_comp_apply y ((jU y).mdifferentiableAt (by simp))
      (((cer q y).mdifferentiableAt (by simp)).prodMk
        mdifferentiableAt_const)]
    rw [mfderiv_prodMk
      ((cer q y).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mfderiv_const]
    rfl
  have hbound (y : E2) (v : Qh (𝓡 2) y) :
      g.inner (f y) (mfderiv (𝓡 2) (𝓡 3) f y v)
        (mfderiv (𝓡 2) (𝓡 3) f y v) ≤
      (2 * N.scale) ^ 2 * (RiemannianMetric.aFI 2).inner y v v := by
    rw [hd]
    have h := xUH N hepsilon kB kF (c.symm y) hz
      (mfderiv (𝓡 2) (𝓡 2) c.symm y v)
    have aeV := (glA q (x := y) le_rfl v).2
    change (ady 2).inner (c.symm y)
      (mfderiv (𝓡 2) (𝓡 2) c.symm y v) (mfderiv (𝓡 2) (𝓡 2) c.symm y v) ≤ ‖v‖ ^ 2 at aeV
    exact h.trans ((mul_le_mul_of_nonneg_left aeV (sq_nonneg _)).trans_eq (by
      rw [RiemannianMetric.a8E, real_inner_self_eq_norm_sq]))
  have hdist := (RiemannianMetric.aFI 2).bSm
    g hf (mul_pos (by norm_num) N.iO) hbound 0 x
  simpa only [f, c, a9O, RiemannianMetric.epf,
    edist_dist, dist_zero_left,
    ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) N.iO.le)] using hdist
include hepsilon in
private theorem xUK (q : aZ) {a b : ℝ}
    (ha : a ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) (hb : b ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    (F.metric (t + tau / (N.scale⁻¹ ^ 2))).edist
      (bQb N kB (q, a)) (bQb N kB (q, b)) ≤
        ENNReal.ofReal (2 * N.scale * |b - a|) := by
  have jg := N.iO
  let g := F.metric (t + tau / (N.scale⁻¹ ^ 2))
  let dQ := bQb N kB
  let gamma : ℝ → (F.slice (t + tau / (N.scale⁻¹ ^ 2))).carrier := fun z => dQ (q, z)
  have kN : Qk 𝓘(ℝ, ℝ) (𝓡 3) ∞ gamma (Ioo (-epsilon⁻¹) epsilon⁻¹) :=
    (iyJ N hepsilon kB).comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hz => ⟨mem_univ _, hz⟩)
  have oM (z : ℝ) (hz : z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
      g.cV (gamma z) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma z 1) ≤ 2 * N.scale := by
    have jU : Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ dQ (q, z) :=
      (iyJ N hepsilon kB).contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ q, hz⟩)
    have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma z 1 =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) dQ (q, z) (0, 1) := by
      change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (dQ ∘ fun z : ℝ => (q, z)) z 1 = _
      rw [mfderiv_comp_apply z (jU.mdifferentiableAt (by simp))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)]
      simp only [mfderiv_prod_right]
      rfl
    have h := xUI N hepsilon kB q hz
    unfold RiemannianMetric.cV
    rw [hd]
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity))
  have aj4 {a b : ℝ} (ha : a ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
      (hb : b ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) (hab : a ≤ b) :
      g.edist (gamma a) (gamma b) ≤ ENNReal.ofReal (2 * N.scale * (b - a)) := by
    apply g.eo7 hab isOpen_Ioo
      (fun z hz => ⟨ha.1.trans_le hz.1, hz.2.trans_lt hb.2⟩) kN (by positivity)
    exact fun z hz => oM z ⟨ha.1.trans_le hz.1, hz.2.trans_lt hb.2⟩
  rcases le_total a b with hab | hba
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using aj4 ha hb hab
  · let : Bundle.RiemannianBundle (Qh (𝓡 3) :
        (F.slice (t + tau / (N.scale⁻¹ ^ 2))).carrier → Type _) := ⟨g.toRiemannianMetric⟩
    have hcomm : g.edist (gamma a) (gamma b) = g.edist (gamma b) (gamma a) :=
      Manifold.riemannianEDist_comm
    change g.edist (gamma a) (gamma b) ≤ _
    rw [hcomm, abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    exact aj4 hb ha hba
include hepsilon kF in
private theorem xUL (q : aZ) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    bQb N kB '' (exJ q a ×ˢ Ioo (-a) a) ⊆
      (F.metric (t + tau / (N.scale⁻¹ ^ 2))).ball
        (bQb N kB (q, 0)) (4 * N.scale * a) := by
  have jg := N.iO
  let g := F.metric (t + tau / (N.scale⁻¹ ^ 2))
  rintro y ⟨⟨p, z⟩, ⟨⟨x, hx, rfl⟩, hz⟩, rfl⟩
  have hxnorm : ‖x‖ < a := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  have fe4 : |z| < a := abs_lt.mpr hz
  have hinv : (1 : ℝ) < epsilon⁻¹ :=
    (one_lt_inv₀ N.epsilon_pos).mpr (by linarith)
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have hzN : z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨by linarith [hz.1], hz.2.trans_le (ha1.trans hinv.le)⟩
  have mJ := xUK N hepsilon kB
    ((chartAt E2 q).symm x) hzero hzN
  simp only [sub_zero] at mJ
  let : Bundle.RiemannianBundle (Qh (𝓡 3) :
      (F.slice (t + tau / (N.scale⁻¹ ^ 2))).carrier → Type _) := ⟨g.toRiemannianMetric⟩
  change g.edist _ _ < _
  apply (Manifold.riemannianEDist_triangle (y :=
    bQb N kB ((chartAt E2 q).symm x, 0))).trans_lt
  apply (add_le_add (xUJ N hepsilon kB kF q x) mJ).trans_lt
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 4 * N.scale * a)).mpr
  nlinarith [mul_pos N.iO (sub_pos.mpr hxnorm),
    mul_pos N.iO (sub_pos.mpr fe4)]
private def pQk :
    Qg e8 (F.slice (t + tau / (N.scale⁻¹ ^ 2))).carrier := by
  let N0 := atU N (show epsilon < 1 / 2 by linarith)
  let f := N.alC.forward tau kB
  let f' := N.alC.inverse tau kB
  have yQ : MapsTo f' (f '' N.carrier) N.carrier := by
    rintro y ⟨x, hx, rfl⟩
    simpa only [f, f', N.alC.tA tau kB hx] using hx
  exact
    { toFun := bQb N kB
      invFun := N.dD ∘ f'
      source := univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹
      target := f '' N.carrier
      map_source' := fun z hz => ⟨N.cO z, N0.acj hz, rfl⟩
      map_target' := fun y hy => ⟨mem_univ _, N.aa3 _ (yQ hy)⟩
      left_inv' := by
        intro z hz
        change N.dD (f' (f (N.cO z))) = z
        have hleft : f' (f (N.cO z)) = N.cO z :=
          N.alC.tA tau kB (N0.acj hz)
        rw [hleft]
        exact N0.aib hz
      right_inv' := by
        rintro y ⟨x, hx, rfl⟩
        change f (N.cO (N.dD (f' (f x)))) = f x
        have hleft : f' (f x) = x := N.alC.tA tau kB hx
        rw [hleft, N.dD_right x hx]
      open_source := isOpen_univ.prod isOpen_Ioo
      open_target := dU5 N.alC N.rO tau kB
      continuousOn_toFun := (iyJ N hepsilon kB).continuousOn
      continuousOn_invFun := N.afX.continuousOn.comp
        (N.alC.yF tau kB).continuousOn yQ }
private theorem xUM :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    letI := RiemannianMetric.aKB (n := 2) (M := aZ)
    let e := pQk N hepsilon kB
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let N0 := atU N (show epsilon < 1 / 2 by linarith)
  constructor
  · exact (N.alC.aa6 tau kB).comp N0.fSE
      (fun z hz => N0.acj hz)
  · apply N0.iom.comp (N.alC.yF tau kB)
    rintro y ⟨x, hx, rfl⟩
    change N.alC.inverse tau kB (N.alC.forward tau kB x) ∈ N.carrier
    rw [N.alC.tA tau kB hx]
    exact hx
include hepsilon in
private theorem xUN {A : Set e8}
    (hA : Qr A) (hAD : A ⊆ univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ENNReal.ofReal (N.scale / 2) ^ 3 * cBw A ≤
      (F.metric (t + tau / (N.scale⁻¹ ^ 2))).e6
        (bQb N kB '' A) := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let g := F.metric (t + tau / (N.scale⁻¹ ^ 2))
  let e := pQk N hepsilon kB
  have hsmooth := xUM N hepsilon kB
  have hpos : 0 < N.scale / 2 := div_pos N.iO (by norm_num)
  have azZ : ∀ z ∈ e.source, ∀ v : Qh (𝓡 3) z,
      aHr.cV z v ≤
        (N.scale / 2)⁻¹ * g.cV (e z) (mfderiv (𝓡 3) (𝓡 3) e z v) := by
    intro z hz v
    let d := aLm
    have hcomp := mfderiv_comp z
      (((iyJ N hepsilon kB).contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)).mdifferentiableAt (by simp))
      (d.symm.contMDiff.mdifferentiable (by simp) z)
    have hpull : g.inner (e z) (mfderiv (𝓡 3) (𝓡 3) e z v)
        (mfderiv (𝓡 3) (𝓡 3) e z v) =
      oP g (bQb N kB) z
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d.symm z v)
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d.symm z v) := by
      change mfderiv (𝓡 3) (𝓡 3) e z = _ at hcomp
      change g.inner _ _ _ = g.inner _ _ _
      rw [hcomp]
      rfl
    have h := xUG N hepsilon kB hz.2
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d.symm z v)
    rw [← lFP z v v, ← hpull] at h
    apply (le_inv_mul_iff₀ hpos).mpr
    unfold RiemannianMetric.cV
    simpa only [Real.sqrt_mul (sq_nonneg (N.scale / 2)), Real.sqrt_sq hpos.le] using
      Real.sqrt_le_sqrt h
  have yQ := aHr.cGW g e
    ⟨hsmooth.1.mdifferentiableOn (by simp), hsmooth.2.mdifferentiableOn (by simp)⟩
    (V := e.source) subset_rfl azZ
  rw [e.image_source_eq_target] at yQ
  have hv := aHr.joa g e
    (hsmooth.2.of_le (by simp)) (inv_pos.mpr hpos) yQ hA hAD
  change cBw A ≤
    ENNReal.ofReal (N.scale / 2)⁻¹ ^ 3 * g.e6 (bQb N kB '' A) at hv
  calc
    _ ≤ ENNReal.ofReal (N.scale / 2) ^ 3 *
        (ENNReal.ofReal (N.scale / 2)⁻¹ ^ 3 *
          g.e6 (bQb N kB '' A)) := mul_le_mul_right hv _
    _ = _ := by
      rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul hpos.le,
        mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_pow, one_mul]
include hepsilon kF in
theorem xUO {r : ℝ} (hr : 0 < r)
    (bn5 : r ≤ 4 * N.scale) :
    ENNReal.ofReal (bMH * r ^ 3) ≤
      m7 (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
        ((F.metric (t + tau / (N.scale⁻¹ ^ 2))).ball
          (N.alC.forward tau kB N.center) r) := by
  have jg := N.iO
  have aeW := jVV
  let a := r / (4 * N.scale)
  have ha : 0 < a := div_pos hr (mul_pos (by norm_num) N.iO)
  have ha1 : a ≤ 1 := (div_le_one (mul_pos (by norm_num) N.iO)).mpr bn5
  have har : 4 * N.scale * a = r := by
    dsimp only [a]
    field_simp [N.iO.ne']
  obtain ⟨⟨q, s⟩, ⟨_, hs⟩, hcenter⟩ := N.amF ▸ N.aay
  have hs0 : s = 0 := hs
  subst s
  let A := exJ q a ×ˢ Ioo (-a) a
  have hA : Qr A := (pQl q a).measurableSet.prod measurableSet_Ioo
  have hinv : (1 : ℝ) < epsilon⁻¹ :=
    (one_lt_inv₀ N.epsilon_pos).mpr (by linarith)
  have hAD : A ⊆ univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    rintro ⟨p, z⟩ ⟨_hp, hz⟩
    exact ⟨mem_univ _, by linarith [hz.1], hz.2.trans_le (ha1.trans hinv.le)⟩
  have dFm : bQb N kB '' A ⊆
      (F.metric (t + tau / (N.scale⁻¹ ^ 2))).ball
        (N.alC.forward tau kB N.center) r := by
    simpa only [bQb, hcenter, har, A] using
      xUL N hepsilon kB kF q ha ha1
  have w8 : volume (Ioo (-a) a) = ENNReal.ofReal (2 * a) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  have oq : ENNReal.ofReal (c22 * a ^ 3) ≤
      cBw A := by
    rw [ior, Measure.prod_prod, w8]
    have heq : ENNReal.ofReal (c22 * a ^ 3) =
        ENNReal.ofReal (c22 * a ^ 2 / 2) * ENNReal.ofReal (2 * a) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c22 * a ^ 2 / 2)]
      congr 1
      ring
    rw [heq]
    exact mul_le_mul' (pQm q ha ha1) le_rfl
  have heq : ENNReal.ofReal (bMH * r ^ 3) =
      ENNReal.ofReal (N.scale / 2) ^ 3 * ENNReal.ofReal (c22 * a ^ 3) := by
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ N.scale / 2),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N.scale / 2) ^ 3)]
    congr 1
    dsimp only [a, bMH]
    field_simp [N.iO.ne']
    ring
  rw [PoincareMT.Proofs.M15.gxw, heq]
  exact (mul_le_mul' le_rfl oq).trans
    ((xUN N hepsilon kB hA hAD).trans (measure_mono dFm))
end PoincareMT.M32
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.M32
theorem xTX
    (jo : kD.{u})
    {F : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI F C origin scale I U) (hI : Convex ℝ I)
    {x : C.carrier} (hx : x ∈ U)
    (cQ : ∀ s (hs : s ∈ I),
      |(F.connection (origin + s / scale)).laplacian
        (F.connection (origin + s / scale)).aF (e.forward s hs x)| ≤
      ((F.connection (origin + s / scale)).aF (e.forward s hs x)) ^ 2 / 6) :
    MonotoneOn (bee e x) I := by
  classical
  let d : ℝ → ℝ := fun s => if hs : s ∈ I then
    let p := e.aaF s hs x
    ((F.connection p.1).laplacian (F.connection p.1).aF p.2 +
      2 * (F.connection p.1).z6 p.2) / scale ^ 2 else 0
  have hd (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt (bee e x) (d s) I s ∧
        (bee e x s) ^ 2 / 2 ≤ d s := by
    simpa only [d, dif_pos hs] using
      pQa jo e hs hx (cQ s hs)
  apply monotoneOn_of_hasDerivWithinAt_nonneg hI
    (fun s hs => (hd s hs).1.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).1.mono interior_subset)
  intro s hs
  exact (div_nonneg (sq_nonneg _) (by norm_num)).trans (hd s (interior_subset hs)).2
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u v w
namespace PoincareMT.M32
private theorem pPE
    {M : Type u} {L : Type v} {C : Type w}
    [Qb M] [Qb L] [Qb C]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    [Qc (Qa ℝ (Fin 3)) L]
    [Qc (Qa ℝ (Fin 2)) C]
    {gM : RiemannianMetric 3 M} (N : d9 gM)
    (E : Qg L M)
    (hEi : Qk (𝓡 3) (𝓡 3) ∞ E.symm E.target)
    (dQ : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L)
    {a : ℝ} (ha : a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (htarget : ∀ q : aZ, N.cO (q, a) ∈ E.target) :
    Ql (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : aZ => dQ.symm (E.symm (N.cO (q, a)))) := by
  intro q
  exact (dQ.symm.contMDiff _).comp q
    ((hEi.contMDiffAt (E.open_target.mem_nhds (htarget q))).comp q
      ((N.dRR ha) q))
theorem xS3 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} {L : Type v} {C : Type w}
        [Qb M] [Qb L] [Qb C]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qc (Qa ℝ (Fin 3)) L] [Qd (𝓡 3) ∞ L]
        [Qc (Qa ℝ (Fin 2)) C] [Qd (𝓡 2) ∞ C]
        [Qe M] [Qf M] [T2Space M] [T3Space M],
      ∀ (gM : RiemannianMetric 3 M) (gC : RiemannianMetric 2 C)
        (gL : RiemannianMetric 3 L) (DL : aO gL) (DM : aO gM)
        (dQ : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L),
        (∀ (z : C × ℝ) (v w : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
          gL.inner (dQ z)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) dQ z v)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) dQ z w) =
            gC.inner z.1 v.1 w.1 + v.2 * w.2) →
      ∀ (E : Qg L M),
        Qk (𝓡 3) (𝓡 3) ∞ E E.source →
        Qk (𝓡 3) (𝓡 3) ∞ E.symm E.target →
      ∀ (N : d9 gM) {a : ℝ}, a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ {K : Set L}, Qi K → K ⊆ E.source →
      ∀ {Q Lambda delta : ℝ}, 0 < Q → 0 < Lambda → 0 ≤ delta →
        Q * N.scale ^ 2 ≤ Lambda → delta * Lambda ≤ 1 / 100 →
        N.epsilon ≤ l8 →
        (∀ q : aZ, N.cO (q, a) ∈ E.target) →
        (∀ q : aZ, E.symm (N.cO (q, a)) ∈ K) →
        (∀ x ∈ K, ∀ v : Qh (𝓡 3) x,
          gL.inner x v v ≤ 2 * Q * gM.inner (E x)
            (mfderiv (𝓡 3) (𝓡 3) E x v) (mfderiv (𝓡 3) (𝓡 3) E x v)) →
        (∀ x ∈ K, ∀ v : Qh (𝓡 3) x,
          |DM.e4 (E x) (mfderiv (𝓡 3) (𝓡 3) E x v)
              (mfderiv (𝓡 3) (𝓡 3) E x v) - DL.e4 x v v| ≤
            delta * gL.inner x v v) →
        IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞
          (fun q : aZ => (dQ.symm (E.symm (N.cO (q, a)))).1) := by
  obtain ⟨l8, hpos, cQ, adh⟩ :=
    d9.eQi.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M L C xS4 xS5 pPF xS6 xS7 xS8 xS9 pPG pPH
    xTa xTb t2M t3M gM gC gL DL DM dQ ad7 E hE hEi N a ha K _hK _hKS
    Q Lambda delta hQ aA9 hdelta jg yJ hN htarget aHl d7 asQ
  have hsmooth := pPE N E hEi dQ ha htarget
  apply Poincare.cd8
    (contMDiff_fst.comp hsmooth)
  intro q
  exact xTe gC gL DL DM dQ ad7 E hE hEi
    N ha q (htarget q) hQ aA9 hdelta jg yJ
    (d7 _ (aHl q)) (asQ _ (aHl q)) (adh N DM hN)
theorem xTf :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} {L : Type v} {C : Type w}
        [Qb M] [Qb L] [Qb C]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qc (Qa ℝ (Fin 3)) L] [Qd (𝓡 3) ∞ L]
        [Qc (Qa ℝ (Fin 2)) C] [Qd (𝓡 2) ∞ C]
        [Qe M] [Qf M] [T2Space M] [T3Space M]
        [T2Space C] [Qm C],
      ∀ (gM : RiemannianMetric 3 M) (gC : RiemannianMetric 2 C)
        (gL : RiemannianMetric 3 L) (DL : aO gL) (DM : aO gM)
        (dQ : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L),
        (∀ (z : C × ℝ) (v w : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
          gL.inner (dQ z)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) dQ z v)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) dQ z w) =
            gC.inner z.1 v.1 w.1 + v.2 * w.2) →
      ∀ (E : Qg L M),
        Qk (𝓡 3) (𝓡 3) ∞ E E.source →
        Qk (𝓡 3) (𝓡 3) ∞ E.symm E.target →
      ∀ (N : d9 gM) {a : ℝ}, a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ {K : Set L}, Qi K → K ⊆ E.source →
      ∀ {Q Lambda delta : ℝ}, 0 < Q → 0 < Lambda → 0 ≤ delta →
        Q * N.scale ^ 2 ≤ Lambda → delta * Lambda ≤ 1 / 100 →
        N.epsilon ≤ l8 →
        (∀ q : aZ, N.cO (q, a) ∈ E.target) →
        (∀ q : aZ, E.symm (N.cO (q, a)) ∈ K) →
        (∀ x ∈ K, ∀ v : Qh (𝓡 3) x,
          gL.inner x v v ≤ 2 * Q * gM.inner (E x)
            (mfderiv (𝓡 3) (𝓡 3) E x v) (mfderiv (𝓡 3) (𝓡 3) E x v)) →
        (∀ x ∈ K, ∀ v : Qh (𝓡 3) x,
          |DM.e4 (E x) (mfderiv (𝓡 3) (𝓡 3) E x v)
              (mfderiv (𝓡 3) (𝓡 3) E x v) - DL.e4 x v v| ≤
            delta * gL.inner x v v) →
        ∃ d : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ C, ∃ H : C → ℝ,
          (∀ q : aZ, d q = (dQ.symm (E.symm (N.cO (q, a)))).1) ∧
          Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ H ∧
          range (fun q : aZ => dQ.symm (E.symm (N.cO (q, a)))) =
            {z : C × ℝ | z.2 = H z.1} := by
  obtain ⟨l8, hpos, cQ, hlocal⟩ :=
    xS3.{u, v, w}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M L C xS4 xS5 pPF xS6 xS7 xS8 xS9 pPG pPH
    xTa xTb t2M t3M t2C xTh gM gC gL DL DM dQ ad7 E hE hEi N a ha K hK hKS
    Q Lambda delta hQ aA9 hdelta jg yJ hN htarget aHl d7 asQ
  let f : aZ → C × ℝ :=
    fun q => dQ.symm (E.symm (N.cO (q, a)))
  have hsmooth : Ql (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f :=
    pPE N E hEi dQ ha htarget
  have hp : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun q => (f q).1) :=
    hlocal gM gC gL DL DM dQ ad7 E hE hEi N ha hK hKS hQ aA9 hdelta
      jg yJ hN htarget aHl d7 asQ
  have hinj : Function.Injective f := by
    intro q q' heq
    have hi := dQ.symm.injective heq
    have hs := congrArg E hi
    rw [E.right_inv (htarget q), E.right_inv (htarget q')] at hs
    have hc := congrArg N.dD hs
    rw [N.aib ⟨mem_univ _, ha⟩,
      N.aib ⟨mem_univ _, ha⟩] at hc
    exact congrArg Prod.fst hc
  let : Qm aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  have hbij : Function.Bijective (fun q => (f q).1) :=
    xTi (fun q => (f q).1)
      hp.isLocalHomeomorph (fun q => (f q).2)
      (contMDiff_snd.comp hsmooth).continuous hinj
  let d : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ C := hp.diffeomorphOfBijective hbij
  have hd (q : aZ) : d q = (f q).1 := rfl
  let H : C → ℝ := fun c => (f (d.symm c)).2
  refine ⟨d, H, hd, (contMDiff_snd.comp hsmooth).comp d.symm.contMDiff, ?_⟩
  change range f = {z : C × ℝ | z.2 = H z.1}
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    change (f q).2 = (f (d.symm ((f q).1))).2
    rw [← hd q, d.symm_apply_apply]
  · intro hz
    change z.2 = (f (d.symm z.1)).2 at hz
    refine ⟨d.symm z.1, ?_⟩
    apply Prod.ext
    · exact (hd (d.symm z.1)).symm.trans (d.apply_symm_apply z.1)
    · exact hz.symm
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
theorem xSr :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {epsilon : ℝ},
        0 < epsilon → epsilon ≤ l8 → ∀ X : Set M, IsPreconnected X →
        (∀ x ∈ X, ∃ N : d9 g, N.epsilon = epsilon ∧ N.center = x) →
        ∀ N₀ N₁ : d9 g, N₀.epsilon = epsilon → N₁.epsilon = epsilon →
        N₀.center ∈ X → N₁.center ∈ X →
        ∃ (e : M ≃ₜ M) (K : Set M), Qi K ∧
          (∀ x, x ∉ K → e x = x) ∧ e '' N₀.lK = N₁.lK := by
  obtain ⟨l8, hpos, cQ, iJ⟩ := pQ3.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g epsilon aqp he X hX hcover N₀ N₁ hN₀ hN₁ hx₀ hx₁
  let R (N P : d9 g) : Prop :=
    ∃ (e : M ≃ₜ M) (K : Set M), Qi K ∧
      (∀ x, x ∉ K → e x = x) ∧ e '' N.lK = P.lK
  have hrefl (N : d9 g) : R N N :=
    ⟨Homeomorph.refl M, ∅, isCompact_empty, fun _ _ => rfl, by simp⟩
  have hsymm {N P : d9 g} (h : R N P) : R P N := by
    obtain ⟨e, K, hK, hfix, hs⟩ := h
    refine ⟨e.symm, K, hK, ?_, ?_⟩
    · intro x hx
      exact (congrArg e.symm (hfix x hx)).symm.trans (e.symm_apply_apply x)
    · rw [← hs]
      exact e.symm_image_image _
  have adx {N P Q : d9 g} (hNP : R N P) (hPQ : R P Q) : R N Q := by
    obtain ⟨e, K, hK, a4o, he⟩ := hNP
    obtain ⟨f, L, hL, byU, hf⟩ := hPQ
    refine ⟨e.trans f, K ∪ L, hK.union hL, ?_, ?_⟩
    · intro x hx
      change f (e x) = x
      rw [a4o x (fun h => hx (Or.inl h)), byU x (fun h => hx (Or.inr h))]
    · change (f ∘ e) '' N.lK = Q.lK
      exact (Set.image_image (⇑f) (⇑e) _).symm.trans (by rw [he, hf])
  have hlocal (N P : d9 g) (hN : N.epsilon = epsilon)
      (hP : P.epsilon = epsilon)
      (hcenter : P.center ∈ N.region (-epsilon⁻¹ / 2) (epsilon⁻¹ / 2)) : R N P := by
    obtain ⟨e, K, hK, _, hfix, _, hs⟩ := iJ aqp he N P hN hP hcenter
    exact ⟨e, K, hK, hfix, hs⟩
  have agG (N : d9 g) :
      N.center ∈ N.region (-epsilon⁻¹ / 2) (epsilon⁻¹ / 2) := by
    have hc := (N.aDr N.center).mp N.aay
    have hi : 0 < epsilon⁻¹ := inv_pos.mpr aqp
    refine ⟨hc.1, ?_, ?_⟩ <;> rw [hc.2]
    · linarith
    · linarith
  let good : Set X := {x | ∃ N : d9 g,
    N.epsilon = epsilon ∧ N.center = x ∧ R N₀ N}
  have adX : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨N, hN, hNx, hRN⟩
    have hxV : (x : M) ∈ N.region (-epsilon⁻¹ / 2) (epsilon⁻¹ / 2) := hNx ▸ agG N
    apply mem_of_superset (((N.a5F _ _).preimage continuous_subtype_val).mem_nhds hxV)
    intro y hy
    obtain ⟨P, hP, hPy⟩ := hcover y y.property
    exact ⟨P, hP, hPy, adx hRN (hlocal N P hN hP (hPy.symm ▸ hy))⟩
  have hbad : IsOpen goodᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨N, hN, hNx⟩ := hcover x x.property
    have hnot : ¬ R N₀ N := fun h => hx ⟨N, hN, hNx, h⟩
    have hxV : (x : M) ∈ N.region (-epsilon⁻¹ / 2) (epsilon⁻¹ / 2) := hNx ▸ agG N
    apply mem_of_superset (((N.a5F _ _).preimage continuous_subtype_val).mem_nhds hxV)
    intro y hy hgy
    obtain ⟨P, hP, hPy, hRP⟩ := hgy
    exact hnot (adx hRP (hsymm (hlocal N P hN hP (hPy.symm ▸ hy))))
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hX
  have hall : good = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hbad, adX⟩
    ⟨⟨N₀.center, hx₀⟩, N₀, hN₀, rfl, hrefl N₀⟩
  have exP : (⟨N₁.center, hx₁⟩ : X) ∈ good := hall ▸ mem_univ _
  obtain ⟨N, hN, hNx, hRN⟩ := exP
  have l4i : N.center = N₁.center := hNx
  exact adx hRN (hlocal N N₁ hN hN₁ (l4i ▸ agG N))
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
private theorem l4j (N : d9 g)
    (cQ : N.epsilon ≤ 1 / (64 * Real.pi)) :
    32 * Real.pi < N.epsilon⁻¹ := by
  have hbound : 64 * Real.pi ≤ N.epsilon⁻¹ := by
    simpa only [one_div, inv_inv] using inv_anti₀ N.epsilon_pos cQ
  linarith [Real.pi_pos]
private theorem xYR (N P : d9 g)
    (hscalar : P.scale ^ 2 * P.connection.aF N.center < 3 / 2) :
    P.scale ≤ 2 * N.scale := by
  have hnormal := pRt N P.connection
  have hmul := mul_lt_mul_of_pos_left hscalar (sq_pos_of_pos N.iO)
  have hprod : N.scale ^ 2 * (P.scale ^ 2 * P.connection.aF N.center) =
      P.scale ^ 2 := by
    calc
      _ = P.scale ^ 2 * (N.scale ^ 2 * P.connection.aF N.center) := by ring
      _ = P.scale ^ 2 := by rw [hnormal, mul_one]
  rw [hprod] at hmul
  apply (sq_le_sq₀ P.iO.le (mul_nonneg (by norm_num) N.iO.le)).mp
  nlinarith [sq_nonneg N.scale]
end Scale
section xYS
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
private theorem xYT (N P : d9 g)
    (jg : P.scale ≤ 2 * N.scale) (hcenter : N.center ∈ P.carrier)
    (q : aZ) :
    g.edist N.center (P.cO (q, (P.dD N.center).2)) ≤
      ENNReal.ofReal ((4 * Real.pi) * N.scale) := by
  have ha := (P.aa3 N.center hcenter).2
  have hmap : P.cO
      ((P.dD N.center).1, (P.dD N.center).2) =
      N.center := P.aif hcenter
  have hdist := P.eQk (P.dD N.center).1 q ha
  rw [hmap] at hdist
  apply hdist.trans
  apply ENNReal.ofReal_le_ofReal
  have hs : Real.sqrt (1 + P.epsilon) * Real.sqrt 2 ≤ 2 := by
    have hsq : (Real.sqrt (1 + P.epsilon) * Real.sqrt 2) ^ 2 =
        (1 + P.epsilon) * 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [P.epsilon_pos]),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [P.aiJ, mul_nonneg (Real.sqrt_nonneg (1 + P.epsilon))
      (Real.sqrt_nonneg 2)]
  have abK := mul_le_mul_of_nonneg_left hs P.iO.le
  have hpi := mul_le_mul_of_nonneg_right abK Real.pi_pos.le
  have acM := mul_le_mul_of_nonneg_left jg
    (by positivity : 0 ≤ 2 * Real.pi)
  nlinarith
private theorem xYU (N P : d9 g)
    (cQ : N.epsilon ≤ 1 / (64 * Real.pi))
    (jg : P.scale ≤ 2 * N.scale) (hcenter : N.center ∈ P.carrier)
    (q : aZ) :
    P.cO (q, (P.dD N.center).2) ∈
      N.bTF (16 * Real.pi) := by
  have hr : 16 * Real.pi < N.epsilon⁻¹ := by
    linarith [l4j N cQ, Real.pi_pos]
  by_contra hout
  have hlo := N.lFa
    (by positivity : 0 < 16 * Real.pi) hr hout
  have hhi := xYT N P jg hcenter q
  have hbound := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) N.iO.le)).mp (hlo.trans hhi)
  have yT : (1 / 2 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by
      linarith [N.aiJ])
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon), N.aiJ]
  have hmul := mul_le_mul_of_nonneg_left yT
    (mul_nonneg N.iO.le (by positivity : 0 ≤ 16 * Real.pi))
  nlinarith [mul_pos Real.pi_pos N.iO]
end xYS
theorem xYV :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      l8 ≤ 1 / (64 * Real.pi) ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (N P : d9 g),
        N.epsilon ≤ l8 → P.epsilon ≤ l8 → N.center ∈ P.carrier →
        ∃ h : aZ → ℝ, Qj h ∧
          (∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∧
          (∀ q, |h q| ≤ 16 * Real.pi) ∧
          range (fun q : aZ =>
            P.cO (q, (P.dD N.center).2)) =
            range (fun q => N.cO (q, h q)) := by
  obtain ⟨aLZ, hpos₁, _, hscalar⟩ :=
    l4k.{u} (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨a9d, hpos₂, _, asQ⟩ := d9.eQi.{u}
  let l8 := min (min aLZ a9d) (min (1 / 200) (1 / (64 * Real.pi)))
  have cqN : 0 < l8 :=
    lt_min (lt_min hpos₁ hpos₂) (lt_min (by norm_num) (by positivity))
  have he₁ : l8 ≤ aLZ := (min_le_left _ _).trans (min_le_left _ _)
  have he₂ : l8 ≤ a9d := (min_le_left _ _).trans (min_le_right _ _)
  have cQ : l8 ≤ 1 / 200 := (min_le_right _ _).trans (min_le_left _ _)
  have nT : l8 ≤ 1 / (64 * Real.pi) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨l8, cqN, cQ, nT, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hN hP hcenter
  have xYW := hscalar P (hP.trans he₁) N.center hcenter
  have jg : P.scale ≤ 2 * N.scale :=
    xYR N P (by linarith [(abs_lt.mp xYW).2])
  have ad6 := xYU N P (hN.trans nT)
    jg hcenter
  have hr : 16 * Real.pi < N.epsilon⁻¹ := by
    linarith [l4j N (hN.trans nT), Real.pi_pos]
  have hmem (q : aZ) :
      P.cO (q, (P.dD N.center).2) ∈ N.carrier :=
    N.bAR hr (ad6 q)
  have ha := (P.aa3 N.center hcenter).2
  have hbij (q : aZ) :=
    N.igP P.connection P ha q
      (hmem q) jg (asQ N P.connection (hN.trans he₂))
      (asQ P P.connection (hP.trans he₂))
  have aAx : IsLocalHomeomorph (fun q : aZ =>
      (N.dD (P.cO (q, (P.dD N.center).2))).1) := by
    apply IsLocalDiffeomorph.isLocalHomeomorph (I := 𝓡 2) (J := 𝓡 2) (n := ∞)
    apply Poincare.cd8 (hbij := hbij)
    have hc : Ql (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : aZ =>
          N.dD (P.cO (q, (P.dD N.center).2))) := by
      intro q
      exact (N.afX.contMDiffAt
        (N.rO.mem_nhds (hmem q))).comp q (P.dRR ha q)
    exact contMDiff_fst.comp hc
  obtain ⟨h, hh, hdom, hrange⟩ := N.lFF
    (fun q : aZ => P.cO (q, (P.dD N.center).2))
    (P.dRR ha).continuous hmem aAx
  refine ⟨h, hh, hdom, ?_, hrange⟩
  intro q
  have hpoint : N.cO (q, h q) ∈ N.bTF (16 * Real.pi) := by
    have ckH : N.cO (q, h q) ∈ range (fun p : aZ =>
        P.cO (p, (P.dD N.center).2)) := by
      rw [hrange]
      exact mem_range_self q
    obtain ⟨p, hp⟩ := ckH
    rw [← hp]
    exact ad6 p
  obtain ⟨⟨p, t⟩, ⟨_, ht⟩, heq⟩ := hpoint
  have htN : (p, t) ∈ N.acG :=
    ⟨mem_univ _, by constructor <;> linarith [ht.1, ht.2]⟩
  have yQ := congrArg N.dD heq
  rw [N.aib htN,
    N.aib ⟨mem_univ _, hdom q⟩] at yQ
  have ju : t = h q := congrArg Prod.snd yQ
  exact abs_le.mpr ⟨by simpa only [ju] using ht.1,
    by simpa only [ju] using ht.2⟩
theorem xSt :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      l8 ≤ 1 / (64 * Real.pi) ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (N P : d9 g),
        N.epsilon ≤ l8 → P.epsilon ≤ l8 → N.center ∈ P.carrier →
        ∃ (e : M ≃ₜ M) (K : Set M), Qi K ∧
          K ⊆ N.bTF (32 * Real.pi) ∪ P.carrier ∧
          (∀ x, x ∉ K → e x = x) ∧ e '' N.lK = P.lK := by
  obtain ⟨l8, hpos, cQ, nT, r7⟩ :=
    xYV.{u}
  refine ⟨l8, hpos, cQ, nT, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hN hP hcenter
  obtain ⟨h, hh, _, ju, sO⟩ := r7 N P hN hP hcenter
  have hr : 0 < 32 * Real.pi := by positivity
  have hrN : 32 * Real.pi < N.epsilon⁻¹ :=
    l4j N (hN.trans nT)
  have hbound (q : aZ) : |h q| < 32 * Real.pi := by
    linarith [ju q, Real.pi_pos]
  have ha := (P.aa3 N.center hcenter).2
  obtain ⟨s, hs, hsP, aHQ⟩ :=
    P.bPw (fun _ => (P.dD N.center).2)
      continuous_const (fun _ => ha)
  let eN := N.bv1 hr hrN h hh hbound
  let eP := P.bv1 hs hsP
    (fun _ => (P.dD N.center).2) continuous_const aHQ
  have iyG : eN '' N.lK = range (fun q : aZ =>
      P.cO (q, (P.dD N.center).2)) :=
    (N.b1S hr hrN h hh hbound).trans sO.symm
  have fn4 : eP '' P.lK = range (fun q : aZ =>
      P.cO (q, (P.dD N.center).2)) :=
    P.b1S hs hsP
      (fun _ => (P.dD N.center).2) continuous_const aHQ
  refine ⟨eN.trans eP.symm, N.bTF (32 * Real.pi) ∪ P.bTF s,
    (N.dDv hrN).union (P.dDv hsP),
    union_subset_union subset_rfl (P.bAR hsP), ?_, ?_⟩
  · intro x hx
    have hxN : x ∉ N.bTF (32 * Real.pi) := fun h => hx (Or.inl h)
    have hxP : x ∉ P.bTF s := fun h => hx (Or.inr h)
    have l4l : eN x = x := N.bXx hr hrN h hh hbound hxN
    have ec1 : eP x = x := P.bXx hs hsP
      (fun _ => (P.dD N.center).2) continuous_const aHQ hxP
    change eP.symm (eN x) = x
    rw [l4l]
    exact eP.symm_apply_eq.mpr ec1.symm
  · change (eP.symm ∘ eN) '' N.lK = P.lK
    rw [image_comp, iyG, ← fn4]
    exact eP.toEquiv.symm_image_image _
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
private theorem pQY
    {F : uO.{u}} {t alpha : ℝ}
    (N : zS F t alpha) (ha : alpha < 1 / 2) :
    N.center ∈ (atU N ha).region (-alpha⁻¹ / 2) (alpha⁻¹ / 2) := by
  have hc := ((atU N ha).aDr N.center).mp
    N.aay
  refine ⟨hc.1, ?_⟩
  rw [hc.2]
  have hi := inv_pos.mpr N.epsilon_pos
  constructor <;> linarith
theorem pQZ :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {T epsilon alpha rho q : ℝ}
        {E : awo F T} (horn : apt E epsilon),
        epsilon ≤ alpha → alpha ≤ tau → rho⁻¹ ^ 2 ≤ q / 2 →
        (∀ z ∈ horn.aa4,
          (E.extended.connection T).aF z ≤ q / 2) →
        ∀ {s : Set (E.extended.slice T).carrier}, IsPreconnected s →
          s ⊆ horn.carrier →
          (∀ z ∈ s, q < (E.extended.connection T).aF z) →
          ∀ N0 : aIR E alpha, N0.center ∈ s →
            Nonempty (bcK horn N0 rho) →
            ∀ N : aIR E alpha, N.center ∈ s →
              Nonempty (bcK horn N rho) := by
  obtain ⟨pQ0, ht₁, bXb, hscalar⟩ := pQ1.{u}
  obtain ⟨pQ2, ht₂, _, aJy⟩ := pQ3.{u}
  refine ⟨min pQ0 pQ2, lt_min ht₁ ht₂, (min_le_left _ _).trans bXb, ?_⟩
  intro F T epsilon alpha rho q E horn hea ha hl hb s hs hsH hsR N0 hN0 eNO N hN
  classical
  have ha₁ : alpha ≤ pQ0 := ha.trans (min_le_left _ _)
  have ha₂ : alpha ≤ pQ2 := ha.trans (min_le_right _ _)
  have ct3 : alpha < 1 / 2 := ha₁.trans_lt (bXb.trans_lt (by norm_num))
  choose original hcenter using fun x : s => horn.cKc x (hsH x.property)
  let chosen (x : s) : aIR E alpha :=
    cTC (original x) hea
  have aOl (x : s) : (chosen x).center = x := hcenter x
  let wA (x : s) := atU (chosen x) ct3
  have tW (x : s) (z : (E.extended.slice T).carrier) (hz : z ∈ (chosen x).carrier) :
      q / 2 < (E.extended.connection T).aF z := by
    have hh := (hscalar (chosen x) ha₁ z hz).1
    rw [aOl x] at hh
    linarith [hsR x x.property]
  have lU (x : s) : (chosen x).carrier ⊆ horn.carrier := by
    apply jV7 horn
      (wA x).aNT.isPreconnected
    · refine ⟨x, ?_, hsH x.property⟩
      rw [← aOl x]
      exact (chosen x).abQ (chosen x).aay
    · exact disjoint_left.mpr (fun z hz hzb => (tW x z hz).not_ge (hb z hzb))
  have acM (x : s) (N' : aIR E alpha)
      (hmid : N'.center ∈ (wA x).region (-alpha⁻¹ / 2) (alpha⁻¹ / 2)) :
      Nonempty (bcK horn (chosen x) rho) ↔ Nonempty (bcK horn N' rho) := by
    obtain ⟨e, K, hK, hKN, hfix, _, aaW⟩ :=
      aJy N0.epsilon_pos ha₂ (wA x) (atU N' ct3) rfl rfl hmid
    apply xW8 horn (chosen x) N' e K hK
      (hKN.trans (lU x)) _ hfix aaW
    exact disjoint_left.mpr (fun z hz hzl =>
      (hl.trans_lt (tW x z (hKN hz))).not_ge hzl)
  have aap (x : s) (N' : aIR E alpha) (hc : N'.center = x) :
      Nonempty (bcK horn (chosen x) rho) ↔ Nonempty (bcK horn N' rho) := by
    apply acM x N'
    rw [hc, ← aOl x]
    exact pQY (chosen x) ct3
  let : PreconnectedSpace s := Subtype.preconnectedSpace hs
  let P (x y : s) : Prop :=
    Nonempty (bcK horn (chosen x) rho) ↔ Nonempty (bcK horn (chosen y) rho)
  have hlocal (x : s) : ∀ᶠ y in 𝓝 x, P x y ∧ P y x := by
    have bV1 : {y : s | (y : (E.extended.slice T).carrier) ∈
        (wA x).region (-alpha⁻¹ / 2) (alpha⁻¹ / 2)} ∈ 𝓝 x := by
      apply (((wA x).a5F _ _).preimage continuous_subtype_val).mem_nhds
      change (x : (E.extended.slice T).carrier) ∈
        (wA x).region (-alpha⁻¹ / 2) (alpha⁻¹ / 2)
      rw [← aOl x]
      exact pQY (chosen x) ct3
    filter_upwards [bV1] with y hy
    have hi := acM x (chosen y) (by rwa [aOl y])
    exact ⟨hi, hi.symm⟩
  have a85 : P ⟨N0.center, hN0⟩ ⟨N.center, hN⟩ :=
    PreconnectedSpace.induction₂' P hlocal ⟨fun _ _ _ hxy hyz => hxy.trans hyz⟩ _ _
  exact (aap ⟨N.center, hN⟩ N rfl).mp
    (a85.mp ((aap ⟨N0.center, hN0⟩ N0 rfl).mpr eNO))
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped PoincareMT.dFs
open Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
variable {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qc (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qd (𝓡 3) ∞ (M k)] [∀ k, Qe (M k)]
  [∀ k, Qf (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
  {F : ℕ → uO.{u}} {T : ℕ → ℝ}
  (H : ∀ k, zX (F k) (T k) (M k))
  (Q : ∀ k, arM (H k))
  (x : ∀ k, ((Q k).extension.extended.slice (T k)).carrier)
  (hpos : ∀ k, 0 < ((Q k).extension.extended.connection (T k)).aF (x k))
  (hdiv : Tendsto (fun k =>
    ((Q k).extension.extended.connection (T k)).aF (x k)) atTop atTop)
noncomputable def pQN
    (jo : kD.{u})
    (fnZ : RepairedGeneralizedBoundedDistanceTheory.{u})
    {epsilon C K B accuracy : ℝ} (dRN : 0 < epsilon)
    (eVI : epsilon ≤ Classical.choose fnZ.constants)
    (l3W : accuracy < 1 / 2) (hC_pos : 0 < C) (hK : 0 < K) (hB : 0 < B)
    (hepsilon : ∀ k, (H k).epsilon = epsilon)
    (hC : ∀ k, (H k).constant = C)
    (hconstant : ∀ k, (H k).awW = B)
    (aix : ∀ k, (H k).r₀⁻¹ ^ 2 < K)
    (jg : ∀ k, (H k).r₀⁻¹ ^ 2 <
      4 * (a10 H Q x hpos hdiv).scale k)
    (horn : ∀ k, apt (Q k).extension accuracy)
    (hx : ∀ k, x k ∈ (horn k).carrier)
    (fq : ∀ k, ∀ y ∈ (horn k).aa4,
      ((Q k).extension.extended.connection (T k)).aF y ≤ K) :
    bf6 (a10 H Q x hpos hdiv)
      epsilon C bMH 1 (1 / 2) := by
  let S := a10 H Q x hpos hdiv
  have hh := xXt H Q x hpos hdiv
    jo hepsilon hC (fun k => (jg k).le)
  have hb := xXu H Q x hpos hdiv
    fnZ dRN eVI hC_pos hh
  have ahJ := gIW H Q x hpos hdiv
    jo hK hB aix hconstant horn hx fq
  have aHH : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      ∀ y ∈ S.aj2 k A,
        ∃ N : zS (S.flow k) (S.base k).1 accuracy, N.center = y := by
    intro A hA
    filter_upwards [ahJ A hA] with k hk
    intro y hy
    exact (horn k).cKc y (hk hy)
  refine {
    epsilon_pos := dRN
    C_pos := hC_pos
    aqS := pQ9
    radius_pos := by norm_num
    branch := hh.branch
    canonical := hh.canonical
    awW := B
    bGd := hB
    lM6_bound := ?_
    dp1 := ?_
    bXL := hb.2
    asd_at_zero := ?_
    cJD := by norm_num
    eTU := xXv S
      (by norm_num) (by norm_num) aHH }
  · intro k t ht _ y hy v hv
    exact xXw H Q x hpos hdiv
      jo hconstant jg k t ht y hy v hv
  · intro k b t ht _ y hy
    exact xXx H Q x hpos hdiv
      jo hconstant jg k b t ht y hy
  · intro A hA
    filter_upwards [aHH A hA] with k hk
    intro y hy
    obtain ⟨N, rfl⟩ := hk y hy
    exact xXy N l3W 1
theorem xWn
    (jo : kD.{u})
    (fnZ : RepairedGeneralizedBoundedDistanceTheory.{u})
    (pRa : isB.{u})
    {epsilon C K B accuracy : ℝ} (dRN : 0 < epsilon)
    (eVI : epsilon ≤ Classical.choose fnZ.constants)
    (xXz : epsilon ≤ Classical.choose pRa.limits)
    (l3W : accuracy < 1 / 2) (hC_pos : 0 < C) (hK : 0 < K) (hB : 0 < B)
    (hepsilon : ∀ k, (H k).epsilon = epsilon)
    (hC : ∀ k, (H k).constant = C)
    (hconstant : ∀ k, (H k).awW = B)
    (aix : ∀ k, (H k).r₀⁻¹ ^ 2 < K)
    (jg : ∀ k, (H k).r₀⁻¹ ^ 2 <
      4 * (a10 H Q x hpos hdiv).scale k)
    (horn : ∀ k, apt (Q k).extension accuracy)
    (hx : ∀ k, x k ∈ (horn k).carrier)
    (fq : ∀ k, ∀ y ∈ (horn k).aa4,
      ((Q k).extension.extended.connection (T k)).aF y ≤ K) :
    Nonempty (iyZ
      (a10 H Q x hpos hdiv)) := by
  exact (Classical.choose_spec pRa.limits).2.2.1 _ epsilon C
    bMH 1 (1 / 2) xXz
    (pQN H Q x hpos hdiv jo fnZ
      dRN eVI l3W hC_pos hK hB hepsilon hC hconstant
      aix jg horn hx fq)
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace aBD
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {D : aO g} {C : ℝ}
theorem x1t (N : aBD g D C)
    {x : M} (hx : x ∈ N.carrier) :
    aem g D N.carrier ≤ (C / 6) * D.aF x := by
  have htrace := jgn D x
    (C⁻¹ * aem g D N.carrier) (by
      intro v w hvw
      have h := (N.a6h x hx v w hvw).le
      simpa only [aO.oH, hvw.1, hvw.2.1, hvw.2.2,
        mul_one, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, div_one] using h)
  have hmul := mul_le_mul_of_nonneg_left htrace N.an2.le
  have heq : C * (6 * (C⁻¹ * aem g D N.carrier)) =
      6 * aem g D N.carrier := by
    field_simp [ne_of_gt N.an2]
  rw [heq] at hmul
  linarith
theorem x1u (N : aBD g D C)
    {x y : M} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    D.aF y ≤ (C / 6) * D.aF x := by
  obtain ⟨B, hB⟩ := N.compact.bddAbove_image D.ayr.continuousOn
  have hbounded : BddAbove (range (fun z : N.carrier => D.aF z.1)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hB ⟨z.1, z.2, rfl⟩
  exact (le_csSup hbounded ⟨⟨y, hy⟩, rfl⟩).trans
    (N.x1t hx)
end aBD
namespace zX
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x1v
    (H : zX F T M) (g9 : kD.{u})
    {x : M} (hx : x ∈ H.reference.anV) :
    ∃ A : Set M, Qi A ∧ A ⊆ H.reference.anV ∧
      ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
        ∀ t (ht : t ∈ Ico H.reference.kQ T), s ≤ t →
          ∀ N : aBD (F.metric t) (F.connection t) H.constant,
            H.reference.forward t ht x ∈ N.carrier →
            closure (H.reference.inverse t ht '' N.carrier) ⊆ A := by
  obtain ⟨a, B, U, ha, haT, _, _, hxU, _, hbound⟩ :=
    H.gI5 g9 hx
  obtain ⟨A, hA, b0A, b, _, hbT, w7⟩ :=
    H.l43 g9 ((H.constant / 6) * B)
  refine ⟨A, hA, b0A, max a b, ha.trans_le (le_max_left _ _), max_lt haT hbT, ?_⟩
  intro t ht hst N hxN
  have hat : a ≤ t := (le_max_left a b).trans hst
  have hbt : b ≤ t := (le_max_right a b).trans hst
  have hcenter : (F.connection t).aF (H.reference.forward t ht x) ≤ B := by
    rw [H.reference.aBH t ht x]
    exact hbound t ⟨hat, ht.2⟩ x hxU
  apply closure_minimal _ hA.isClosed
  rintro y ⟨z, hz, rfl⟩
  apply w7 t ⟨hbt, ht.2⟩
  change H.reference.scalar t (H.reference.inverse t ht z) ≤ (H.constant / 6) * B
  dsimp only [a5T.scalar]
  rw [← H.reference.aBH t ht (H.reference.inverse t ht z),
    H.reference.z7 t ht z]
  exact (N.x1u hxN hz).trans
    (mul_le_mul_of_nonneg_left hcenter (by positivity [H.an2]))
end zX
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
  {t ε : ℝ} (ht : t ∈ Ico H.reference.kQ T)
  (N : zS F t ε) (x₀ : H.aej g9)
def izR : Set (H.aYf g9 T).slice.carrier :=
  H.dq2 g9 ht x₀ '' N.lK
theorem x6p :
    H.izR g9 ht N x₀ =
      H.ddX g9 ht N x₀ '' (univ ×ˢ ({0} : Set ℝ)) := by
  rw [izR, N.amF, image_image]
  rfl
theorem x6r
    (w7 : MapsTo (H.reference.inverse t ht) N.carrier H.reference.anV) :
    H.izR g9 ht N x₀ ⊆ H.ec9 g9 ht N := by
  rintro z ⟨y, hy, rfl⟩
  have hyN := N.abQ hy
  change H.dq3 g9 ht (H.dq2 g9 ht x₀ y) ∈ N.carrier
  rw [H.izS g9 ht x₀ y (w7 hyN)]
  exact hyN
theorem x6w
    (hcenter : N.center = H.reference.forward t ht x₀) :
    H.dq2 g9 ht x₀ N.center = (H.aQH g9).symm x₀ := by
  rw [hcenter]
  change (H.aQH g9).symm
    (aho.chX (H.aej g9) x₀
      (H.reference.inverse t ht (H.reference.forward t ht x₀))) = _
  rw [H.reference.tA, aho.gJj]
theorem x6q
    (hcenter : N.center = H.reference.forward t ht x₀) :
    (H.aQH g9).symm x₀ ∈ H.izR g9 ht N x₀ :=
  ⟨N.center, N.aay, H.x6w g9 ht N x₀ hcenter⟩
end PoincareMT.zX
namespace PoincareMT.aho
end PoincareMT.aho
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aho
theorem x5w
    (g9 : kD.{u}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ}
        (H : zX F T M) {t ε : ℝ}
        (ht : t ∈ Ioo H.reference.kQ T) (N : zS F t ε),
        ε ≤ ε₀ → ∀ x : M,
          N.center = H.reference.forward t ⟨ht.1.le, ht.2⟩ x →
          ∃ d : ℝ, HasDerivAt (fun s => H.reference.scalar s x) d t ∧
            (1 / 2 : ℝ) * H.reference.scalar t x ^ 2 ≤ d := by
  obtain ⟨ε₀, hε₀, cQ, aby⟩ :=
    zS.xZt g9
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H t ε ht N hε x hcenter
  have ht' : t ∈ Ico H.reference.kQ T := ⟨ht.1.le, ht.2⟩
  obtain ⟨b, y, δ, hδ, agg⟩ := H.reference.aAZ t ht' x
  have iJ : ∀ᶠ s in 𝓝 t, s ∈ Ioo H.reference.kQ T ∧ |s - t| < δ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, Metric.ball_mem_nhds t hδ] with s hs hdist
    exact ⟨hs, by simpa only [Metric.mem_ball, Real.dist_eq] using hdist⟩
  have hmem : (F.box b).interval ∈ 𝓝 t := by
    filter_upwards [iJ] with s hs
    exact (agg s ⟨hs.1.1.le, hs.1.2⟩ hs.2).choose
  have heq : (fun s => H.reference.scalar s x) =ᶠ[𝓝 t]
      (fun s => ((F.box b).flow.connection s).aF y) := by
    filter_upwards [iJ] with s hs
    obtain ⟨hb, yI⟩ := agg s ⟨hs.1.1.le, hs.1.2⟩ hs.2
    dsimp only [a5T.scalar]
    rw [← H.reference.aBH s ⟨hs.1.1.le, hs.1.2⟩ x,
      yI, ← F.l4D b s hb y]
  obtain ⟨hb, yI⟩ := agg t ht' (by simpa only [sub_self, abs_zero] using hδ)
  obtain ⟨d, hd, hbound⟩ := aby N hε b hb y (yI.symm.trans hcenter.symm)
  refine ⟨d, (hd.hasDerivAt hmem).congr_of_eventuallyEq heq, ?_⟩
  rw [hcenter, H.reference.aBH t ht' x] at hbound
  exact hbound
end PoincareMT.aho
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.zX
open aho.byV
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x1I
    (H : zX F T M) (g9 : kD.{u})
    (hepsilon : H.epsilon ≤ c28)
    {x : M} (hx : x ∈ H.reference.anV) :
    ∃ A : Set M, Qi A ∧ A ⊆ H.reference.anV ∧
      ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
        ∀ t (ht : t ∈ Ico H.reference.kQ T), s ≤ t →
          ∀ N : amn (F.metric t) H.epsilon,
            H.reference.forward t ht x ∈ N.carrier →
            closure (H.reference.inverse t ht '' N.carrier) ⊆ A := by
  obtain ⟨a, B, U, ha, haT, _, _, hxU, _, hbound⟩ :=
    H.gI5 g9 hx
  obtain ⟨A, hA, b0A, b, _, hbT, w7⟩ :=
    H.l43 g9 (2 * B)
  refine ⟨A, hA, b0A, max a b, ha.trans_le (le_max_left _ _), max_lt haT hbT, ?_⟩
  intro t ht hst N hxN
  have hat : a ≤ t := (le_max_left a b).trans hst
  have hbt : b ≤ t := (le_max_right a b).trans hst
  have hcenter : (F.connection t).aF (H.reference.forward t ht x) ≤ B := by
    rw [H.reference.aBH t ht x]
    exact hbound t ⟨hat, ht.2⟩ x hxU
  apply closure_minimal _ hA.isClosed
  rintro y ⟨z, hz, rfl⟩
  apply w7 t ⟨hbt, ht.2⟩
  change H.reference.scalar t (H.reference.inverse t ht z) ≤ 2 * B
  dsimp only [a5T.scalar]
  rw [← H.reference.aBH t ht (H.reference.inverse t ht z),
    H.reference.z7 t ht z]
  exact (N.x2u (F.connection t) hepsilon hxN hz).trans
    (mul_le_mul_of_nonneg_left hcenter (by norm_num))
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aho
theorem xZ2 {X : Type*} [Qb X]
    {S Y : Set X} (hS : IsPreconnected S)
    (kO : Disjoint S (frontier Y)) (nZ : (S ∩ Y).Nonempty) : S ⊆ Y := by
  have hcover : S ⊆ interior Y ∪ interior Yᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun x hx => Set.disjoint_left.mp kO hx
  have hdis : Disjoint (interior Y) (interior Yᶜ) := by
    rw [Set.disjoint_left]
    exact fun x hx hy => interior_subset hy (interior_subset hx)
  rcases hS.subset_or_subset isOpen_interior isOpen_interior hdis hcover with h | h
  · exact h.trans interior_subset
  · obtain ⟨x, hxS, hxY⟩ := nZ
    exact (interior_subset (h hxS) hxY).elim
end PoincareMT.aho
namespace PoincareMT.av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E}
theorem xZ3 (e : av6 K) (n : ℕ)
    {Y : Set (E.extended.slice T).carrier} (hY : IsClosed Y)
    (cW : Qi (frontier Y)) (htail : Subtype.val '' e.tail n ⊆ Y)
    (iG : auu (E.extended.metric T) Y) :
    ∃ side : Bool, ∃ a ∈ Ioo (0 : ℝ) 1,
      closure (iG.cylinder.tail side a) ⊆ Y ∧
      ∀ b ∈ Ioo (0 : ℝ) 1, ∃ k : ℕ, n ≤ k ∧
        ∀ m : ℕ, k ≤ m → Subtype.val '' e.tail m ⊆ iG.cylinder.tail side b := by
  let Q := iG.cylinder
  have a6F : frontier Y ⊆ iG.carrier :=
    (hY.closure_eq ▸ frontier_subset_closure).trans iG.aCA
  obtain ⟨a, ha, hleft, hright, _, _⟩ := Q.cSx cW a6F
  obtain ⟨side, kH⟩ := e.izf n
    { iG with aCA := htail.trans iG.aCA }
  let b : ℝ := if side then 1 - a else a
  have hb : b ∈ Ioo (0 : ℝ) 1 := by
    cases side <;> simp only [b, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith [ha.1, ha.2]
  have kO : Disjoint (Q.tail side b) (frontier Y) := by
    cases side
    · exact hleft
    · exact hright
  obtain ⟨k, hnk, hk⟩ := kH b hb
  have nZ : (Q.tail side b ∩ Y).Nonempty := by
    obtain ⟨x, hx⟩ := (e.ec2 k).nonempty
    exact ⟨x, hk k le_rfl hx, htail (Set.image_mono (e.nested hnk) hx)⟩
  have hsub : Q.tail side b ⊆ Y :=
    aho.xZ2
      (Q.bJe side hb).isPreconnected kO nZ
  exact ⟨side, b, hb, closure_minimal hsub hY, kH⟩
end PoincareMT.av6
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ae2
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] {U : Set M}
def aN3 (Q : ae2 U) (side : Bool) (a : ℝ) : Set M :=
  Q.coordinate '' (univ ×ˢ if side then Ico a 1 else Ioc 0 a)
theorem bDv (Q : ae2 U) (side : Bool)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {x : M} :
    x ∈ Q.aN3 side a ↔ x ∈ U ∧
      if side then a ≤ (Q.inverse x).2 else (Q.inverse x).2 ≤ a := by
  cases side
  · change x ∈ Q.coordinate '' (univ ×ˢ Ioc 0 a) ↔ x ∈ U ∧ (Q.inverse x).2 ≤ a
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hdom : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
        ⟨mem_univ _, hz.2.1, hz.2.2.trans_lt ha.2⟩
      refine ⟨Q.dpf hdom, ?_⟩
      rw [Q.tA hdom]
      exact hz.2.2
    · rintro ⟨hx, hle⟩
      exact ⟨Q.inverse x, ⟨mem_univ _, (Q.auh x hx).2.1, hle⟩,
        Q.z7 hx⟩
  · change x ∈ Q.coordinate '' (univ ×ˢ Ico a 1) ↔ x ∈ U ∧ a ≤ (Q.inverse x).2
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hdom : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
        ⟨mem_univ _, ha.1.trans_le hz.2.1, hz.2.2⟩
      refine ⟨Q.dpf hdom, ?_⟩
      rw [Q.tA hdom]
      exact hz.2.1
    · rintro ⟨hx, hle⟩
      exact ⟨Q.inverse x, ⟨mem_univ _, hle, (Q.auh x hx).2.2⟩,
        Q.z7 hx⟩
theorem pSg (Q : ae2 U) (side : Bool)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hab : if side then a < b else b < a) : Q.aN3 side b ⊆ Q.tail side a := by
  intro x hx
  obtain ⟨hxU, hx⟩ := (Q.bDv side hb).mp hx
  apply (Q.a3d side ha).mpr
  refine ⟨hxU, ?_⟩
  cases side
  · exact hx.trans_lt hab
  · exact hab.trans_le hx
theorem jWs (Q : ae2 U) (side : Bool)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : Q.tail side a ⊆ Q.aN3 side a := by
  intro x hx
  obtain ⟨hxU, hx⟩ := (Q.a3d side ha).mp hx
  apply (Q.bDv side ha).mpr
  refine ⟨hxU, ?_⟩
  cases side <;> exact hx.le
theorem x0u (Q : ae2 U) (side : Bool)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : IsConnected (Q.aN3 side a) := by
  let : Qm aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  cases side
  · apply (isConnected_univ.prod (isConnected_Ioc ha.1)).image
    apply Q.av5.continuousOn.mono
    exact fun _ hz => ⟨mem_univ _, hz.2.1, hz.2.2.trans_lt ha.2⟩
  · apply (isConnected_univ.prod (isConnected_Ico ha.2)).image
    apply Q.av5.continuousOn.mono
    exact fun _ hz => ⟨mem_univ _, ha.1.trans_le hz.2.1, hz.2.2⟩
theorem x0v (Q : ae2 U) (side : Bool)
    {Y : Set M} (hY : IsClosed Y) (hYU : Y ⊆ U)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hab : if side then a < b else b < a) (hsub : Q.tail side a ⊆ Y) :
    IsClosed (Q.aN3 side b) := by
  let S : Set ℝ := if side then Ici b else Iic b
  have hS : IsClosed S := by cases side <;> simp [S, isClosed_Ici, isClosed_Iic]
  have heq : Q.aN3 side b = Y ∩ (fun x => (Q.inverse x).2) ⁻¹' S := by
    ext x
    constructor
    · intro hx
      refine ⟨hsub (Q.pSg side ha hb hab hx), ?_⟩
      have hx := ((Q.bDv side hb).mp hx).2
      cases side <;> exact hx
    · rintro ⟨hxY, hx⟩
      apply (Q.bDv side hb).mpr
      refine ⟨hYU hxY, ?_⟩
      cases side <;> exact hx
  rw [heq]
  exact (Q.yF.continuousOn.snd.mono hYU).preimage_isClosed_of_isClosed hY hS
end PoincareMT.ae2
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wWx (n : ℕ)
    (hP : ∀ (M : Type u) [Qb M]
      [Qc (Qa ℝ (Fin n)) M]
      [Qd (𝓡 n) ∞ M] [Qe M] [Qf M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qm M]
      (K : oz n M),
      agf K) :
    lPs.{u} n := by
  refine ⟨?_⟩
  intro M _ _ _ _ _ _ _ _ _ K S
  exact wWE n M K S (hP M K)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
omit [Qe M] [Qf M] [T2Space M] [T3Space M] in
theorem rWj (N : d9 g) {K : Set M}
    (hK : K ⊆ N.carrier)
    (kF : N.region (-N.epsilon⁻¹) 0 ⊆ K ∨ N.region 0 N.epsilon⁻¹ ⊆ K) :
    ¬ Qi K := by
  intro hc
  let f : M → ℝ := fun x => (N.dD x).2
  have hclosed : IsClosed (f '' K) :=
    (hc.image_of_continuousOn (N.afX.continuousOn.snd.mono hK)).isClosed
  have he : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hrange {a b : ℝ} (ha : -N.epsilon⁻¹ ≤ a) (hb : b ≤ N.epsilon⁻¹)
      (hsub : N.region a b ⊆ K) : Ioo a b ⊆ f '' K := by
    intro t ht
    let q := (N.dD N.center).1
    let z : axX N.epsilon := (q, ⟨t, ha.trans_lt ht.1, ht.2.trans_le hb⟩)
    have hi := N.dD_left z
    refine ⟨N.coordinate z, hsub ⟨(N.coordinate z).property, ?_⟩, ?_⟩
    · rw [hi]
      exact ht
    · change (N.dD (N.coordinate z)).2 = t
      rw [hi]
  rcases kF with hn | hp
  · have hmem : -N.epsilon⁻¹ ∈ closure (Ioo (-N.epsilon⁻¹) (0 : ℝ)) := by
      rw [closure_Ioo (neg_ne_zero.mpr he.ne')]
      exact ⟨le_rfl, (neg_lt_zero.mpr he).le⟩
    obtain ⟨x, hx, heq⟩ := closure_minimal (hrange le_rfl he.le hn) hclosed hmem
    have hh := (N.aa3 x (hK hx)).2.1
    change -N.epsilon⁻¹ < f x at hh
    rw [heq] at hh
    exact lt_irrefl _ hh
  · have hmem : N.epsilon⁻¹ ∈ closure (Ioo (0 : ℝ) N.epsilon⁻¹) := by
      rw [closure_Ioo he.ne]
      exact ⟨he.le, le_rfl⟩
    obtain ⟨x, hx, heq⟩ := closure_minimal (hrange (neg_nonpos.mpr he.le) le_rfl hp) hclosed hmem
    have hh := (N.aa3 x (hK hx)).2.2
    change f x < N.epsilon⁻¹ at hh
    rw [heq] at hh
    exact lt_irrefl _ hh
theorem adrY (N : d9 g) {K : Set M}
    (hK : K ⊆ N.carrier) (cW : frontier K = N.lK)
    (hint : (interior K).Nonempty) : ¬ Qi K := by
  intro hc
  have he : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have kH {a b : ℝ} (ha : -N.epsilon⁻¹ ≤ a) (hb : b ≤ N.epsilon⁻¹)
      (hab : a < b) (hzero : b ≤ 0 ∨ 0 ≤ a) {x : M}
      (hx : x ∈ N.region a b) (hxK : x ∈ interior K) : N.region a b ⊆ K := by
    have kO : Disjoint (N.region a b) (frontier K) := by
      rw [cW]
      exact (N.ca3 a b hzero).symm
    have hcover : N.region a b ⊆ interior K ∪ Kᶜ := by
      intro y hy
      by_cases hky : y ∈ K
      · left
        by_contra hn
        exact disjoint_left.mp kO hy ⟨hc.isClosed.closure_eq.symm ▸ hky, hn⟩
      · exact Or.inr hky
    rcases (N.aXh ha hb hab).isPreconnected.subset_or_subset
      isOpen_interior hc.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hcover with h | h
    · exact h.trans interior_subset
    · exact False.elim (h hx (interior_subset hxK))
  obtain ⟨x, hx⟩ := hint
  rcases N.c01 (hK (interior_subset hx)) with
    (hn | hs) | hp
  · exact N.rWj hK
      (Or.inl (kH le_rfl he.le (neg_lt_zero.mpr he) (Or.inl le_rfl) hn hx)) hc
  · exact (cW.symm ▸ hs).2 hx
  · exact N.rWj hK
      (Or.inr (kH (neg_nonpos.mpr he.le) le_rfl he (Or.inr le_rfl) hp hx)) hc
end PoincareMT.d9
namespace PoincareMT.nJ
theorem adrZ :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ},
        0 < ε → ε ≤ ε₀ → ∀ (C : nJ g) (N : d9 g),
        C.epsilon = ε → N.epsilon = ε → ¬ C.vQ ⊆ N.carrier := by
  obtain ⟨ε₀, hε₀, cQ, aeF⟩ := d9.peh.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε hεpos hε C N hC hN hsub
  have hS : C.tZ.lK ⊆ N.carrier := by
    rw [← C.ar5]
    exact C.boX.trans hsub
  obtain ⟨e, K, _, hK, hfix, _, aaW⟩ :=
    aeF hεpos hε N C.tZ hN (C.aA0.trans hC) hS
  have lP : e.symm '' C.vQ ⊆ N.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hout
    have h := hfix (e.symm x) (fun hy => hout (hK hy))
    rw [e.apply_symm_apply] at h
    exact hout (h ▸ hsub hx)
  have cW : frontier (e.symm '' C.vQ) = N.lK := by
    rw [← e.symm.image_frontier, C.aFw,
      C.ar5, ← aaW]
    exact e.toEquiv.symm_image_image N.lK
  have hint : (interior (e.symm '' C.vQ)).Nonempty := by
    rw [← e.symm.image_interior, ← C.ar6]
    exact C.aA1.image e.symm
  exact N.adrY lP cW hint
    (C.aCB.image e.symm.continuous)
theorem adr0 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
        [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ},
        0 < ε → ε ≤ ε₀ → ∀ (C : nJ g) (N : d9 g),
        C.epsilon = ε → N.epsilon = ε → ¬ C.carrier ⊆ N.carrier := by
  obtain ⟨ε₀, hε₀, cQ, lP⟩ := adrZ.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε hεpos hε C N hC hN hsub
  exact lP hεpos hε C N hC hN (C.a3e.trans hsub)
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Manifold
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem ntg (N : d9 g)
    {r : ℝ} (hr : r ∈ Ioo 0 N.epsilon⁻¹) {x : M}
    (hx : x ∉ N.cO '' (univ ×ˢ Icc (-r) r)) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * r) ≤
      g.edist N.center x := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  by_contra h
  have hdist : Manifold.riemannianEDist (𝓡 3) N.center x <
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * r) := lt_of_not_ge h
  obtain ⟨γ, hγ0, hγ1, hγ, uj, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hdist (show (0 : ℝ) < 1 by norm_num)
  have hcenter := (N.aDr N.center).mp N.aay
  have hstart : γ 0 ∈ N.region (-r) r := by
    rw [hγ0]
    exact ⟨hcenter.1, hcenter.2 ▸ neg_lt_zero.mpr hr.1, hcenter.2 ▸ hr.1⟩
  obtain ⟨t, ht, o7, fq, -⟩ := N.dCd
    (show (0 : ℝ) ≤ 1 by norm_num) (neg_lt_neg hr.2) hr.2
    hγ.continuous.continuousOn hstart (hγ1 ▸ hx)
  have hax := N.fTj ht.1.le hγ o7
  have hvalue : |(N.dD (γ t)).2 -
      (N.dD (γ 0)).2| = r := by
    rw [hγ0, hcenter.2, sub_zero]
    rcases fq with hneg | hpos
    · rw [hneg, abs_neg, abs_of_pos hr.1]
    · rw [hpos, abs_of_pos hr.1]
  rw [hvalue] at hax
  have hmono : g.pathELength γ 0 t ≤ g.pathELength γ 0 1 :=
    Manifold.pathELength_mono le_rfl ht.2
  exact (not_lt_of_ge (hax.trans hmono)) uj
theorem adt3
    (N N' : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    (heq : N'.epsilon = N.epsilon)
    (jg : (0.99 : ℝ) * N.scale ≤ N'.scale)
    (hcenter : N'.center ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) :
    N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆
      N'.cO ''
        (univ ×ˢ Icc (-(3 / 4 : ℝ) * N'.epsilon⁻¹) ((3 / 4 : ℝ) * N'.epsilon⁻¹)) := by
  intro x hx
  by_contra hout
  have hinv : 0 < N'.epsilon⁻¹ := inv_pos.mpr N'.epsilon_pos
  have jG := N'.ntg
    (r := (3 / 4 : ℝ) * N'.epsilon⁻¹) ⟨by positivity, by linarith⟩ (by
      simpa only [neg_mul] using hout)
  have j4 := N.pfv hε hx hcenter
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcomm : g.edist x N'.center = g.edist N'.center x :=
    Manifold.riemannianEDist_comm
  rw [hcomm] at j4
  rw [heq] at jG
  have hroot : (0.99 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon)]
  have hs := N.iO
  have hs' := N'.iO
  have hi := inv_pos.mpr N.epsilon_pos
  have hrpos : 0 < Real.sqrt (1 - N.epsilon) := by linarith
  have hprod : (0.99 : ℝ) * ((0.99 : ℝ) * N.scale) ≤
      Real.sqrt (1 - N.epsilon) * N'.scale :=
    mul_le_mul hroot jg (by positivity) (Real.sqrt_nonneg _)
  have hlt : ENNReal.ofReal ((0.51 : ℝ) * N.scale * N.epsilon⁻¹) <
      ENNReal.ofReal (N'.scale * Real.sqrt (1 - N.epsilon) *
        ((3 / 4 : ℝ) * N.epsilon⁻¹)) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hprod hi.le, mul_pos hs hi]
  exact (not_lt_of_ge (jG.trans j4)) hlt
theorem ped :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qf M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon = N.epsilon →
      N'.center ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) →
      N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆
        N'.cO ''
          (univ ×ˢ Icc (-(3 / 4 : ℝ) * N'.epsilon⁻¹) ((3 / 4 : ℝ) * N'.epsilon⁻¹)) := by
  obtain ⟨ε₁, hε₁, _, jg⟩ := rWM.{u}
  refine ⟨min ε₁ (1 / 1000), lt_min hε₁ (by norm_num), min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hε heq hcenter
  exact N.adt3 N'
    (hε.trans (min_le_right _ _)) heq
    (jg N N' (hε.trans (min_le_left _ _))
      (closure_mono (N.bW9 _ _) hcenter)).1 hcenter
end PoincareMT.d9
end
