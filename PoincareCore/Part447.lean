/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.LocallyFinite
import Mathlib.Algebra.Order.ToIntervalMod
import PoincareCore.Part446
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => MeasurableSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => IsManifold
local notation:max "Qh" => IsCompact
local notation:max "Qi" => BorelSpace
local notation:max "Qj" => NormedSpace
local notation:max "Qk" => ConnectedSpace
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => Continuous
local notation:max "Qn" => DecidableEq
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff
open Poincare.Analysis.Sobolev.Weak
namespace PoincareMT
theorem ueD {n m : ℕ} {M : Type*}
    [Qa M] [Qe (Qc ℝ (Fin (n + 1))) M]
    [Qg (𝓡 (n + 1)) ∞ M]
    (g : RiemannianMetric (n + 1) M)
    (e : M → Qc ℝ (Fin m))
    (he : ContMDiff (𝓡 (n + 1)) (𝓡 m) ∞ e) (hei : Topology.IsEmbedding e)
    (yA : q6.aKE (n := n + 1) e)
    (C : ℝ → M) (hC : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 C)
    (l7 : jV (n := n + 1) C 0 ≠ 0)
    (B : M → Qc ℝ (Fin m) →L[ℝ] Qc ℝ (Fin m) →L[ℝ] ℝ)
    (hB : Qm B) {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hsymm : ∀ q v w, B q v w = B q w v) (hpos : ∀ q v, 0 ≤ B q v v)
    {Cm : ℝ} (hCm : 0 ≤ Cm)
    (atg : ∀ (q : M) (v : Qc ℝ (Fin m)),
      v ∈ range (mfderiv (𝓡 (n + 1)) (𝓡 m) e q) → ‖v‖ ^ 2 ≤ Cm * B q v v)
    (hdiag : ∀ (q : M) (v : TangentSpace (𝓡 (n + 1)) q),
      B q (mfderiv (𝓡 (n + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 (n + 1)) (𝓡 m) e q v) = g.inner q v v)
    (U : aW → Qc ℝ (Fin m))
    (V : Fin 2 → aW → Qc ℝ (Fin m)) (f : aW → M)
    (ell : aW → ℝ) {rho C0 H0 beta Lambda : ℝ} (jD : 0 < rho)
    (hU : Ql U (closedBall (0 : aW) (2 * rho)))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (ball (0 : aW) (2 * rho))))
    (aaj : ∀ i j, aaK i (fun z => V i z j) (fun z => U z j)
      (ball (0 : aW) (2 * rho)))
    (hsmooth : ContDiffOn ℝ 2 U (ball (0 : aW) (2 * rho) ∩ {z | 0 < z 1}))
    (auN : EqOn U (e ∘ f) (ball (0 : aW) (2 * rho) ∩ {z | 0 < z 1}))
    (hell : ContinuousAt ell 0) (ceA : ell 0 = 0)
    (htrace : ∀ z ∈ closedBall (0 : aW) rho, z 1 = 0 → U z = e (C (ell z)))
    (abP : ∀ z ∈ ball (0 : aW) (2 * rho) ∩ {z | 0 < z 1},
      xZ g f z 0 0 = xZ g f z 1 1 ∧ xZ g f z 0 1 = 0)
    (hC0 : 0 ≤ C0) (hH0 : 0 ≤ H0) (aam : 0 < beta) (aA9 : 0 ≤ Lambda)
    (hgrowth : ∀ z ∈ ball (0 : aW) (2 * rho) ∩ {z | 0 < z 1},
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ U) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
        C0 * ∑ i : Fin 2, ‖fderiv ℝ U z (EuclideanSpace.single i 1)‖ ^ 2)
    (aru : ∀ x ∈ closedBall (0 : aW) rho,
      ∀ z ∈ closedBall (0 : aW) rho, ‖U z - U x‖ ≤ H0 * dist z x ^ beta)
    (zQ : ∀ x ∈ closedBall (0 : aW) (rho / 2),
      ∀ r : ℝ, 0 < r → r ≤ rho / 2 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖V i z‖ ^ 2) ≤ Lambda * r ^ (2 * beta)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ rho ∧
      ContDiffOn ℝ 1 U (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) ∧
      ∃ F : aW → M,
        ContMDiffOn (𝓡 2) (𝓡 (n + 1)) 1 F
          (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) ∧
        EqOn F f (ball (0 : aW) r ∩ {z | 0 < z 1}) ∧
        (∀ z ∈ closedBall (0 : aW) r, z 1 = 0 → F z = C (ell z)) ∧
        EqOn U (e ∘ F) (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) := by
  obtain ⟨H, J, L, eps, delta, eta, K, oQ, hdelta, jh, -, hK, bkv, -,
    hH, zO, hHD, hJ, -, hright, hJD, hleft, mJ⟩ :=
      ueE e he hei yA C hC l7
        isOpen_univ (mem_univ _)
  let u := H ∘ U
  let W := fun i z => fderiv ℝ H (U z) (V i z)
  have gt6 : U 0 = e (C 0) := by
    simpa only [ceA] using htrace 0 (mem_closedBall_self jD.le) (by simp)
  have k7i : u 0 = 0 := by simp only [u, Function.comp_apply, gt6, bkv]
  have hUa : ContinuousAt U 0 := hU.continuousAt (closedBall_mem_nhds _ (by positivity))
  have hua : ContinuousAt u 0 := hH.continuous.continuousAt.comp hUa
  have b0m : ∀ᶠ z in 𝓝 (0 : aW), dist (U z) (e (C 0)) < delta := by
    have h := hUa.eventually (Metric.ball_mem_nhds (U 0) hdelta)
    simpa only [gt6, mem_ball] using h
  have ueF : ∀ᶠ z in 𝓝 (0 : aW), ‖u z‖ < eps / 4 := by
    have h := hua.eventually (Metric.ball_mem_nhds (u 0) (by positivity : 0 < eps / 4))
    simpa only [k7i, mem_ball, dist_zero_right] using h
  have ueG : ∀ᶠ z in 𝓝 (0 : aW), ell z ∈ Ioo (-eta) eta := by
    apply hell.eventually
    rw [ceA]
    exact Ioo_mem_nhds (by linarith) jh
  obtain ⟨rN, hrN, hN⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (b0m.and (ueF.and ueG))
  let R := min rN rho / 2
  have hR : 0 < R := half_pos (lt_min hrN jD)
  have bz9 : R ≤ rho / 2 := by dsimp only [R]; linarith [min_le_right rN rho]
  have hRR : R < 2 * rho := by linarith only [bz9, jD]
  have azl (z : aW) (hz : z ∈ closedBall 0 R) :
      dist (U z) (e (C 0)) < delta ∧ ‖u z‖ < eps / 4 ∧ ell z ∈ Ioo (-eta) eta := by
    exact hN (closedBall_subset_closedBall
      (by dsimp only [R]; linarith [min_le_left rN rho]) hz)
  have jU (z : aW) (hz : z ∈ closedBall 0 R) : u z ∈ closedBall 0 eps := by
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    linarith only [(azl z hz).2.1, oQ]
  have cQ : closedBall (0 : aW) R ⊆ closedBall 0 rho :=
    closedBall_subset_closedBall (by linarith only [bz9, jD])
  have bmC : closedBall (0 : Qc ℝ (Fin (n + 1))) eps ⊆ ball 0 (2 * eps) :=
    closedBall_subset_ball (by linarith only [oQ])
  let S : Set aW := ball 0 R ∩ {z | 0 < z 1}
  have hS : IsOpen S := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hsub : S ⊆ ball (0 : aW) (2 * rho) ∩ {z | 0 < z 1} :=
    fun z hz => ⟨ball_subset_ball hRR.le hz.1, hz.2⟩
  have hus : ContDiffOn ℝ 2 u S := hH.comp_contDiffOn (hsmooth.mono hsub)
  have c9V : Ql u (closedBall (0 : aW) (2 * rho)) :=
    hH.continuous.comp_continuousOn hU
  have hJe : ContDiffOn ℝ 2 (e ∘ J) (ball 0 (2 * eps)) := by
    intro y hy
    exact (contMDiffAt_iff_contDiffAt.mp
      ((he.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffAt.comp y
        (hJ.contMDiffAt (isOpen_ball.mem_nhds hy)))).contDiffWithinAt
  have hrec (z : aW) (hz : z ∈ S) : J (u z) = f z := by
    have hzU := auN (hsub hz)
    dsimp only [Function.comp_apply] at hzU
    have lZ : dist (e (f z)) (e (C 0)) < delta := by
      rw [← hzU]
      exact (azl z (ball_subset_closedBall hz.1)).1
    simpa only [u, Function.comp_apply, hzU] using (hleft (f z) lZ).2
  have ueH (z : aW) (hz : z ∈ S) : f =ᶠ[𝓝 z] J ∘ u := by
    filter_upwards [hS.mem_nhds hz] with y hy
    exact (hrec y hy).symm
  have ueI (z : aW) (hz : z ∈ S) : U =ᶠ[𝓝 z] (e ∘ J) ∘ u := by
    filter_upwards [hS.mem_nhds hz] with y hy
    exact (auN (hsub hy)).trans (congrArg e (hrec y hy).symm)
  obtain ⟨bVV, dkp, ueJ⟩ := ouK hR hRR hU hV aaj
    (hH.of_le (by norm_num)) hK (fun y => (hHD y).1)
  let G := fun z => fei (e ∘ J) (B ∘ J) (u z)
  obtain ⟨lower, upper, jG, j4, bZ8, d7⟩ :=
    ueK e (he.of_le (by simp)) J H oQ hK
      (hJ.of_le (by norm_num)) (hH.of_le (by norm_num)) hright
      (fun y => (hHD y).1) hJD B hB hb hsymm hpos hCm atg
  have hG : Ql G (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}) :=
    bZ8.comp (c9V.mono (fun z hz =>
      closedBall_subset_closedBall hRR.le hz.1)) (fun z hz => jU z hz.1)
  have acN (z : aW) (hz : z ∈ S) (i j : Fin 2) :
      G z (fderiv ℝ u z (EuclideanSpace.single i 1))
        (fderiv ℝ u z (EuclideanSpace.single j 1)) = xZ g f z i j :=
    ueL g e (he.of_le (by simp)) J B hsymm hdiag
      ((hus.contDiffAt (hS.mem_nhds hz)).differentiableAt (by norm_num))
      ((hJ.contMDiffAt (isOpen_ball.mem_nhds
        (bmC (jU z (ball_subset_closedBall hz.1))))).mdifferentiableAt (by norm_num))
      (ueH z hz) i j
  have ueM (z : aW) (hz : z ∈ S) :
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
        ((K + K * C0) * K ^ 2) *
          ∑ i : Fin 2, ‖fderiv ℝ u z (EuclideanSpace.single i 1)‖ ^ 2 := by
    have hUz := (hsmooth.mono hsub).contDiffAt (hS.mem_nhds hz)
    have huz := (hus.contDiffAt (hS.mem_nhds hz)).differentiableAt (by norm_num)
    have hJz := (hJe.contDiffAt (isOpen_ball.mem_nhds
      (bmC (jU z (ball_subset_closedBall hz.1))))).differentiableAt (by norm_num)
    exact ueN hUz hH.contDiffAt
      (fun i => EuclideanSpace.single i 1) hC0 hK.le hK.le hK.le
      (hHD _).1 (hHD _).2 (hgrowth z (hsub hz))
      (fun i => ueO huz hJz (ueI z hz)
        (hJD _ (jU z (ball_subset_closedBall hz.1))) _)
  have avF (x : aW) (hx : x ∈ closedBall 0 (R / 4))
      (r : ℝ) (hr : 0 < r) (hrR : r ≤ R / 4) :
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖W i z‖ ^ 2) ≤
        (K ^ 2 * Lambda) * r ^ (2 * beta) := by
    have hball : closedBall x r ⊆ ball (0 : aW) (2 * rho) := by
      intro z hz
      apply mem_ball.mpr
      linarith [mem_closedBall.mp hz, mem_closedBall.mp hx, dist_triangle z x (0 : aW)]
    have hcomp := ouL (MeasurePreserving.id volume)
      MeasurableEmbedding.id isClosed_closedBall.measurableSet (mapsTo_id _)
      V W (fun i => (hV i).mono_measure (Measure.restrict_mono_set volume hball))
      (fun i => (dkp i).mono_measure (Measure.restrict_mono_set volume hball))
      (L := K) (fun i z _ => ((fderiv ℝ H (U z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hHD _).1 (norm_nonneg _)))
    calc
      _ ≤ K ^ 2 * ∫ z in closedBall x r, ∑ i : Fin 2, ‖V i z‖ ^ 2 := hcomp
      _ ≤ K ^ 2 * (Lambda * r ^ (2 * beta)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
        exact zQ x (closedBall_subset_closedBall (by linarith) hx) r hr (by linarith)
      _ = _ := by ring
  have hC1 := ueP hR u W
    (bVV.mono_measure (Measure.restrict_mono_set volume (ball_subset_ball hRR.le)))
    (fun i => (dkp i).mono_measure
      (Measure.restrict_mono_set volume (ball_subset_ball hRR.le)))
    ueJ hus (c9V.mono (closedBall_subset_closedBall (by linarith)))
    (by positivity : 0 ≤ (K + K * C0) * K ^ 2)
    (mul_nonneg L.coe_nonneg hH0) aam (mul_nonneg (sq_nonneg K) aA9)
    (fun x hx z hz => by
      have hx' := cQ (closedBall_subset_closedBall (by linarith : R / 2 ≤ R) hx)
      have hz' := cQ (closedBall_subset_closedBall (by linarith : R / 2 ≤ R) hz)
      exact (zO.dist_le_mul (U z) (U x)).trans
        (mul_le_mul_of_nonneg_left (aru x hx' z hz') L.coe_nonneg) |>.trans_eq (by ring))
    (0 : Fin (n + 1)) (fun z hz hz0 j hj => by
      have hzR := closedBall_subset_closedBall (by linarith : R / 2 ≤ R) hz
      have ht := htrace z (cQ hzR) hz0
      have ha := (mJ (ell z) (azl z hzR).2.2).1
      change H (U z) j = 0
      rw [ht, ha]
      simp [Ne.symm hj])
    G hG jG j4 (fun z hz => d7 _ (jU z hz.1))
    (fun z hz => by rw [acN z hz 0 0, acN z hz 1 1, acN z hz 0 1]; exact abP z (hsub hz))
    ueM avF
  have hfinal : (closedBall (0 : aW) (R / 256) ∩ {z | 0 ≤ z 1}) ⊆
      closedBall (0 : aW) R :=
    fun z hz => closedBall_subset_closedBall (by linarith only [hR]) hz.1
  have k7j (z : aW)
      (hz : z ∈ closedBall (0 : aW) (R / 256) ∩ {z | 0 ≤ z 1}) :
      U z = (e ∘ J) (u z) := by
    obtain ⟨q, hq⟩ : ∃ q : M, U z = e q := by
      by_cases hp : 0 < z 1
      · exact ⟨f z, auN ⟨(closedBall_subset_ball hRR) (hfinal hz), hp⟩⟩
      · have hz0 : z 1 = 0 := le_antisymm (le_of_not_gt hp) hz.2
        exact ⟨C (ell z), htrace z (cQ (hfinal hz)) hz0⟩
    have lZ : dist (e q) (e (C 0)) < delta := by
      rw [← hq]
      exact (azl z (hfinal hz)).1
    change U z = e (J (H (U z)))
    rw [hq, (hleft q lZ).2]
  refine ⟨R / 256, by positivity, by linarith only [bz9, jD], ?_, J ∘ u, ?_, ?_, ?_,
    fun z hz => k7j z hz⟩
  · exact ((hJe.of_le (by norm_num)).comp hC1
      (fun z hz => bmC (jU z (hfinal hz)))).congr k7j
  · exact (hJ.of_le (by norm_num)).comp hC1.contMDiffOn
      (fun z hz => bmC (jU z (hfinal hz)))
  · intro z hz
    exact hrec z ⟨ball_subset_ball (by linarith only [hR] : R / 256 ≤ R) hz.1, hz.2⟩
  · intro z hz hz0
    have hzK : z ∈ closedBall (0 : aW) (R / 256) ∩ {z | 0 ≤ z 1} :=
      ⟨hz, hz0.ge⟩
    exact hei.injective ((k7j z hzK).symm.trans (htrace z (cQ (hfinal hzK)) hz0))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ukm
    {H : Plane → ℝ} {V : Cover → ℝ} (hHc : Qm H)
    (hHs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    {P : ℝ} (hP : 0 < P)
    (av3 : ∀ z ∈ ajY, V (z + (0, 1)) = V z + P) :
    ∃ (J : Plane → Plane →L[ℝ] ℝ) (K : ℝ≥0) (W : Cover → ℝ),
      Ql J (closure aaP) ∧ EqOn J (fderiv ℝ H) aaP ∧
      LipschitzWith K W ∧ EqOn W V ajY ∧
      (∀ z ∈ closure ajY, W (z + (0, 1)) = W z + P) ∧
      ∀ r : ℝ, r = 1 ∨ r = 2 →
        ∃ (phi : ℝ ≃ₜ ℝ) (sigma : aZI),
          (∀ x : ℝ, phi x = (c9 / P) * W (r, x / c9)) ∧
          sigma.map = phi.symm ∧
          ContDiff ℝ 1 (phi : ℝ → ℝ) ∧ ContDiff ℝ 1 sigma.map ∧
          StrictMono phi ∧ StrictMono sigma.map ∧
          (∀ x : ℝ, phi (x + c9) = phi x + c9) ∧
          (∀ x : ℝ, HasDerivAt phi
            (clA g J (r, x / c9) (0, 1) / P) x) ∧
          ∀ y : ℝ, HasDerivAt sigma.map
            (clA g J (r, sigma.map y / c9) (0, 1) / P)⁻¹ y := by
  obtain ⟨J, K, W, hJc, bi1, -, hW, hWV, hBc, p8, hdW⟩ :=
    ulQ D hHc hHs ab7 hinner o9 hdV P av3
  refine ⟨J, K, W, hJc, bi1, hW, hWV, p8, ?_⟩
  intro r hr
  have cQy : r ∈ Icc (1 : ℝ) 2 := by rcases hr with rfl | rfl <;> norm_num
  have hp : 0 < c9 := by unfold c9; positivity
  let f : ℝ → ℝ := fun x => (c9 / P) * W (r, x / c9)
  let d : ℝ → ℝ := fun x =>
    clA g J (r, x / c9) (0, 1) / P
  have hd (x : ℝ) : HasDerivAt f (d x) x := by
    have h := ((oxC hdW cQy (x / c9)).comp x
      ((hasDerivAt_id x).div_const c9)).const_mul (c9 / P)
    convert! h using 1
    dsimp only [d]
    field_simp
  have hdc : Qm d := by
    have hc : Qm (fun x : ℝ =>
        clA g J (r, x / c9)) := by
      apply continuousOn_univ.mp
      apply hBc.comp (continuous_const.prodMk (continuous_id.div_const c9)).continuousOn
      intro x _
      rw [erb]
      exact cQy
    exact (hc.clm_apply continuous_const).div_const P
  have akF (x : ℝ) : 0 < d x := div_pos
    (k8k D hHc hHs ab7 hinner o9
      hJc bi1 hr (x / c9)) hP
  have hshift (x : ℝ) : f (x + c9) = f x + c9 := by
    have hz : (r, x / c9) ∈ closure ajY := by
      rw [erb]
      exact cQy
    have hs := p8 (r, x / c9) hz
    simp only [Prod.mk_add_mk, add_zero] at hs
    dsimp only [f]
    rw [add_div, div_self hp.ne', hs]
    field_simp
  obtain ⟨phi, oxF, hmono, oxG, bK0, umw, umx, umy, kYT, L, L', -, hL'⟩ :=
    ulV hd hdc akF hp hshift
  let sigma : aZI :=
    { map := phi.symm
      monotone := oxG.monotone
      bz4 := umy
      axD := L'
      aLK := L'.coe_nonneg
      dmq := by
        intro x y
        simpa only [Real.dist_eq] using hL'.dist_le_mul x y }
  refine ⟨phi, sigma, ?_, rfl, bK0, umw, hmono, oxG, umx, ?_, kYT⟩
  · intro x
    exact congrFun oxF x
  · intro x
    rw [oxF]
    exact hd x
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT
private theorem lg1
    (T : vE) (t : T.Triangle) (face : auq d6)
    (C : Qb d6 d6)
    (b : AffineBasis (Fin 3) ℝ d6)
    (hsource : convexHull ℝ (range b) ⊆ C.source)
    (o7 : face.carrier = C '' convexHull ℝ (range b)) (k : Fin 3)
    (fq : (face.boundary k).map '' Icc (0 : ℝ) 1 =
      (C ∘ adz (b (k.succAbove 0)) (b (k.succAbove 1))) '' Icc (0 : ℝ) 1)
    (p q : d6)
    (u6 : segment ℝ p q ⊆ (face.boundary k).map '' Icc (0 : ℝ) 1)
    (kS : convexHull ℝ (range (acE T t)) ∩ face.carrier ⊆ segment ℝ p q)
    (l : d6 →ᵃ[ℝ] ℝ) (hsurj : Function.Surjective l)
    (hmono : T.aFJ l) (w8 : segment ℝ p q ⊆ {z | l z = 0}) :
    aqX (OpenPartialHomeomorph.refl d6)
      C (acE T t) b := by
  let A := convexHull ℝ (range (acE T t))
  have lU : segment ℝ p q ⊆ face.carrier := u6.trans
    ((face.aPE k).trans face.aoL.frontier_subset)
  have heq : A ∩ face.carrier = A ∩ segment ℝ p q :=
    Subset.antisymm (fun _ hz => ⟨hz.1, kS hz⟩)
      (fun _ hz => ⟨hz.1, lU hz.2⟩)
  have kH : (∀ j, 0 ≤ l (acE T t j)) ∨
      (∀ j, l (acE T t j) ≤ 0) := by
    have hv (j : Fin 3) : acE T t j ∈ T.azs t.1 := by
      change _ ∈ convexHull ℝ (T.position '' (t.1 : Set T.Vertex))
      rw [← aJD]
      exact subset_convexHull ℝ _ (mem_range_self _)
    rcases hmono.d4w T t with hp | hn
    · exact Or.inl (fun j => hp _ (hv j))
    · exact Or.inr (fun j => hn _ (hv j))
  apply aqX.jym
    (OpenPartialHomeomorph.refl d6) C (acE T t) b
    (subset_univ _) hsource (segment ℝ p q) (convex_segment _ _) ?_ l hsurj
    kH w8 k ?_
  · simpa only [OpenPartialHomeomorph.refl_apply, image_id, ← o7] using heq
  · simp only [OpenPartialHomeomorph.refl_apply, image_id, ← o7]
    apply (kS.trans u6).trans
    rw [fq, image_comp]
    apply image_mono
    unfold affineSegment
    apply subset_of_eq
    congr 1
    funext s
    simp [adz, AffineMap.lineMap_apply, add_comm]
open Classical in
theorem oHq
    (L : d6 ≃L[ℝ] d6)
    {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc L.toHomeomorph.toOpenPartialHomeomorph
      lo a b ua wa ub wb ra rb)
    {U K R : Set d6} (hremove : B.carrier ⊆ R)
    (jG : B.akz ⊆ K)
    (hcover : ∀ p ∈ closure U ∩ K, ∃ W : Set d6,
      IsOpen W ∧ p ∈ W ∧ W ∩ closure U ⊆ R) :
    ∃ lines : List (Plane →ᵃ[ℝ] ℝ),
      (∀ l ∈ lines, Function.Surjective l) ∧
      ∀ T : vE, T.tobzA.support ⊆ closure (U \ R) →
        (∀ l ∈ lines, T.aFJ l) →
        ∀ (t : T.Triangle) (i : Fin B.interface.count × Bool),
        aqX (OpenPartialHomeomorph.refl d6)
          (B.adI i) (acE T t) (B.aa5 i) := by
  have hdisj : Disjoint (closure (U \ R)) (interior B.carrier) := by
    apply disjoint_left.mpr
    intro z hz hi
    have hf := Poincare.Topology.jw1 hremove
      ⟨hz, interior_subset hi⟩
    exact hf.2 hi
  have nW : Disjoint (closure (U \ R)) B.akz := by
    exact (Poincare.Topology.h9i hcover).mono_right jG
  let J := m8.symm.trans L
  have himage (p q : ℝ × ℝ) :
      (fun z => L (m8.symm z)) '' segment ℝ p q =
        segment ℝ (J p) (J q) := image_segment ℝ J.toLinearMap.toAffineMap p q
  have htop (i : Fin B.interface.count) : ∃ p q : d6,
      ((B.pair i).upper.boundary 0).map '' Icc (0 : ℝ) 1 = segment ℝ p q := by
    rw [B.jyt]
    change ∃ p q, (fun z => L (m8.symm z)) ''
      segment ℝ (B.interface.cut i.castSucc,
        lo (B.interface.cut i.castSucc) + B.interface.height i.castSucc)
        (B.interface.cut i.succ,
          lo (B.interface.cut i.succ) + B.interface.height i.succ) = segment ℝ p q
    rw [himage]
    exact ⟨_, _, rfl⟩
  have hright : ∃ p q : d6, B.ajW = segment ℝ p q := by
    change ∃ p q, (fun z => L (m8.symm z)) ''
      segment ℝ (b, lo b) (b + rb * ub, lo b + rb * wb) = segment ℝ p q
    rw [himage]
    exact ⟨_, _, rfl⟩
  let I := {i : Fin B.interface.count × Bool // i ≠ (B.agr, true)}
  have z4 (j : I) : ∃ (p q : d6) (k : Fin 3),
      segment ℝ p q ⊆ ((B.face j).boundary k).map '' Icc (0 : ℝ) 1 ∧
      closure (U \ R) ∩ (B.face j).carrier ⊆ segment ℝ p q := by
    rcases j with ⟨⟨i, _ | _⟩, hi⟩
    · by_cases c0s : i = B.agp
      · subst i
        obtain ⟨p, q, heq⟩ := hright
        refine ⟨p, q, 0, ?_, ?_⟩
        · rw [← heq]
          exact B.ffy.symm.subset
        · rw [← heq]
          exact B.oIA hdisj nW
      · refine ⟨B.vertex (i.succ, true), B.vertex (i.succ, true), 0, ?_, ?_⟩
        · rw [segment_same]
          apply singleton_subset_iff.mpr
          refine ⟨1, by simp, ?_⟩
          exact (B.oIB i).symm
        · rw [segment_same]
          exact B.oIC hdisj nW c0s
    · obtain ⟨p, q, heq⟩ := htop i
      refine ⟨p, q, 0, heq.symm.subset, ?_⟩
      rw [← heq]
      exact B.oID hdisj nW
        (fun he => hi (congrArg (fun i => (i, true)) he))
  choose p q k u6 kS using z4
  choose line hsurj w8 using fun i : I =>
    Poincare.Topology.Plane.dQE (p i) (q i)
  let corner : AffineBasis (Fin 3) ℝ Plane := a9Z
    (fun j => L (B.bCg j))
    (B.bCg.ind.map' L.toLinearMap.toAffineMap L.injective)
  have aj7 (p q : Plane) : L '' segment ℝ p q = segment ℝ (L p) (L q) :=
    image_segment ℝ L.toLinearMap.toAffineMap p q
  have oIE : segment ℝ (corner 0) (corner 1) =
      ((B.pair B.agr).upper.boundary 0).map '' Icc (0 : ℝ) 1 := by
    rw [B.lg2]
    exact (aj7 _ _).symm
  have oIF : segment ℝ (corner 0) (corner 2) =
      ((B.pair B.agr).upper.boundary 2).map '' Icc (0 : ℝ) 1 := by
    rw [B.fbO]
    change segment ℝ (corner 0) (corner 2) = B.akV
    rw [B.lg3]
    exact (aj7 _ _).symm
  have uPG : closure (U \ R) ∩ (B.pair B.agr).upper.carrier ⊆
      segment ℝ (corner 0) (corner 1) ∪ segment ℝ (corner 0) (corner 2) := by
    have h := B.oIG hdisj nW
    rw [image_union] at h
    change closure (U \ R) ∩ (B.pair B.agr).upper.carrier ⊆
      L '' segment ℝ (B.bCg 0) (B.bCg 1) ∪
        L '' segment ℝ (B.bCg 0) (B.bCg 2) at h
    rw [aj7, aj7] at h
    exact h
  have uPH : segment ℝ (corner 0) (corner 1) ∪ segment ℝ (corner 0) (corner 2) ⊆
      (B.pair B.agr).upper.carrier := by
    rw [oIE, oIF]
    exact union_subset
      (((B.pair B.agr).upper.aPE 0).trans
        (B.pair B.agr).upper.aoL.frontier_subset)
      (((B.pair B.agr).upper.aPE 2).trans
        (B.pair B.agr).upper.aoL.frontier_subset)
  let lines := [cAj corner, corner.coord 1, corner.coord 2] ++
    (Finset.univ : Finset I).toList.map line
  refine ⟨lines, ?_, ?_⟩
  · intro l hl
    simp only [lines, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with (rfl | rfl | rfl) | hl
    · exact uPI corner
    · exact corner.surjective_coord 1
    · exact corner.surjective_coord 2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      exact hsurj i
  intro S hs aRR t i
  have hmono (i : I) : S.aFJ (line i) := aRR _ (by simp [lines])
  have hsep : S.aFJ (cAj corner) := aRR _ (by simp [lines])
  have kH (j : Fin 3) (hj : j = 1 ∨ j = 2) : S.aFJ (corner.coord j) := by
    rcases hj with rfl | rfl <;> exact aRR _ (by simp [lines])
  have hA : convexHull ℝ (range (acE S t)) ⊆ closure (U \ R) :=
    (aMZ S t).trans hs
  by_cases hi : i = (B.agr, true)
  · subst i
    let A := convexHull ℝ (range (acE S t))
    have kF : (∀ z ∈ A, 0 ≤ cAj corner z) ∨
        (∀ z ∈ A, cAj corner z ≤ 0) := by
      have h := hsep.d4w S t
      change (∀ z ∈ convexHull ℝ (S.position '' (t.1 : Set S.Vertex)), _) ∨
        (∀ z ∈ convexHull ℝ (S.position '' (t.1 : Set S.Vertex)), _) at h
      simpa only [A, aJD] using h
    have heq : A ∩ (B.pair B.agr).upper.carrier =
        A ∩ (segment ℝ (corner 0) (corner 1) ∪ segment ℝ (corner 0) (corner 2)) :=
      Subset.antisymm (fun _ hz => ⟨hz.1, uPG ⟨hA hz.1, hz.2⟩⟩)
        (fun _ hz => ⟨hz.1, uPH hz.2⟩)
    rcases oIH corner kF with fO | kJ
    · apply lg1 S t (B.face (B.agr, true)) _ _
        (B.bdy _) (B.aLP _) 0
        (B.ckQ _ _) (corner 0) (corner 1) oIE.subset ?_
        (corner.coord 2) (corner.surjective_coord 2) (kH 2 (Or.inr rfl)) ?_
      · change A ∩ (B.pair B.agr).upper.carrier ⊆ _
        rw [heq, fO]
        exact inter_subset_right
      · rintro z hz
        rw [segment_eq_image_lineMap] at hz
        obtain ⟨s, _, rfl⟩ := hz
        simp [AffineMap.apply_lineMap]
    · apply lg1 S t (B.face (B.agr, true)) _ _
        (B.bdy _) (B.aLP _) 2
        (B.ckQ _ _) (corner 0) (corner 2) oIF.subset ?_
        (corner.coord 1) (corner.surjective_coord 1) (kH 1 (Or.inl rfl)) ?_
      · change A ∩ (B.pair B.agr).upper.carrier ⊆ _
        rw [heq, kJ]
        exact inter_subset_right
      · rintro z hz
        rw [segment_eq_image_lineMap] at hz
        obtain ⟨s, _, rfl⟩ := hz
        simp [AffineMap.apply_lineMap]
  · let j : I := ⟨i, hi⟩
    exact lg1 S t (B.face i) _ _ (B.bdy i)
      (B.aLP i) (k j) (B.ckQ i (k j))
      (p j) (q j) (u6 j) (fun _ hz => kS j ⟨hA hz.1, hz.2⟩)
      (line j) (hsurj j) (hmono j) (w8 j)
open Classical in
theorem uNq
    {I : Type*} [Finite I]
    (L : I → d6 ≃L[ℝ] d6)
    (lo : I → ℝ → ℝ) (a b ua wa ub wb ra rb : I → ℝ)
    (B : ∀ i, ajc (L i).toHomeomorph.toOpenPartialHomeomorph
      (lo i) (a i) (b i) (ua i) (wa i) (ub i) (wb i) (ra i) (rb i))
    {U K R : Set d6} (hremove : ∀ i, (B i).carrier ⊆ R)
    (jG : ∀ i, (B i).akz ⊆ K)
    (hcover : ∀ p ∈ closure U ∩ K, ∃ W : Set d6,
      IsOpen W ∧ p ∈ W ∧ W ∩ closure U ⊆ R)
    (T : vE) (hT : T.tobzA.support = closure (U \ R)) :
    ∃ lines : List (Plane →ᵃ[ℝ] ℝ),
      (∀ l ∈ lines, Function.Surjective l) ∧
      (T.ac7 lines).tobzA.support = T.tobzA.support ∧
      ∀ i (t : (T.ac7 lines).Triangle) (j : Fin (B i).interface.count × Bool),
        aqX (OpenPartialHomeomorph.refl d6)
          ((B i).adI j) (acE (T.ac7 lines) t)
            ((B i).aa5 j) := by
  let _ := Fintype.ofFinite I
  choose cuts hsurj kS using fun i => oHq
    (L i) (B i) (hremove i) (jG i) hcover
  let lines := (Finset.univ : Finset I).toList.flatMap cuts
  have hmem (i : I) {l : Plane →ᵃ[ℝ] ℝ} (hl : l ∈ cuts i) : l ∈ lines :=
    List.mem_flatMap.mpr ⟨i, by simp, hl⟩
  refine ⟨lines, ?_, T.bxH lines, ?_⟩
  · intro l hl
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hl
    exact hsurj i l hi
  intro i
  apply kS i
  · rw [T.bxH, hT]
  · intro l hl
    exact T.dNG lines (hmem i hl)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
open PoincareMT.Topology.Surface
namespace PoincareMT
structure bWG (gamma : ℝ → d6)
    (a b : ℝ) (U : Set d6) where
  count : ℕ
  count_pos : 0 < count
  cut : Fin (count + 1) → ℝ
  aof : StrictMono cut
  gvE : cut 0 = a
  gvF : cut (Fin.last count) = b
  direction : ℝ → d6
  frame : Fin count → d6 ≃L[ℝ] (ℝ × ℝ)
  parameter : Fin count → Qb ℝ ℝ
  graph : Fin count → ℝ → ℝ
  length : ℝ
  length_pos : 0 < length
  rE : ∀ i : Fin count,
    ajc
      (m8.trans (frame i).symm).toHomeomorph.toOpenPartialHomeomorph
      (graph i) (parameter i (cut i.castSucc)) (parameter i (cut i.succ))
      (frame i (direction (cut i.castSucc))).1 (frame i (direction (cut i.castSucc))).2
      (frame i (direction (cut i.succ))).1 (frame i (direction (cut i.succ))).2 length length
  dAN : ∀ i, (rE i).akz = gamma '' Icc (cut i.castSucc) (cut i.succ)
  eNL : ∀ i, (rE i).akV = segment ℝ (gamma (cut i.castSucc))
    (gamma (cut i.castSucc) + length • direction (cut i.castSucc))
  eNM : ∀ i, (rE i).ajW = segment ℝ (gamma (cut i.succ))
    (gamma (cut i.succ) + length • direction (cut i.succ))
  occupied : ∀ i, (rE i).carrier ⊆ closure U
  cQP : ∀ i, (rE i).carrier \ (rE i).akz ⊆ U
  separated : ∀ i j : Fin count, i.succ < j.castSucc →
    Disjoint (rE i).carrier (rE j).carrier
  adjacent : ∀ i j : Fin count, i.succ = j.castSucc →
    (rE i).carrier ∩ (rE j).carrier = segment ℝ (gamma (cut i.succ))
      (gamma (cut i.succ) + length • direction (cut i.succ))
namespace bWG
theorem gv3 {gamma : ℝ → d6} {a b : ℝ}
    {U : Set d6} (C : bWG gamma a b U)
    (i : Fin C.count) : (C.rE i).akz ⊆ gamma '' Icc a b := by
  rw [C.dAN]
  apply image_mono
  apply Icc_subset_Icc
  · simpa only [C.gvE] using C.aof.monotone (Fin.zero_le i.castSucc)
  · simpa only [C.gvF] using C.aof.monotone (Fin.le_last i.succ)
end bWG
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ENNReal Topology
namespace PoincareMT
private theorem uFW {R : ℝ} (hR : 0 < R) :
    (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal r) = ENNReal.ofReal (R ^ 2 / 2) := by
  have hint : IntegrableOn (fun r : ℝ => r) (Ioo 0 R) :=
    (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hpos : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) R)] (fun r : ℝ => r) :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun _ hr => hr.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hpos,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    integral_id]
  norm_num
theorem uFX
    {R a d : ℝ} (hR : 0 < R) (ha : -Real.pi ≤ a) (hd : d ≤ Real.pi) :
    volume (polarCoord.symm '' (Ioo (0 : ℝ) R ×ˢ Ioo a d)) =
      ENNReal.ofReal (R ^ 2 / 2) * ENNReal.ofReal (d - a) := by
  have agg : Ioo (0 : ℝ) R ×ˢ Ioo a d ⊆ polarCoord.target := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩
    exact ⟨hr.1, ha.trans_lt ht.1, ht.2.trans_le hd⟩
  have hjac := lintegral_abs_det_fderiv_eq_addHaar_image volume
    (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun p (_ : p ∈ Ioo (0 : ℝ) R ×ˢ Ioo a d) =>
      (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono agg)
  rw [← hjac]
  have ads : (∫⁻ p in Ioo (0 : ℝ) R ×ˢ Ioo a d,
      ENNReal.ofReal |(fderivPolarCoordSymm p).det|) =
      ∫⁻ p in Ioo (0 : ℝ) R ×ˢ Ioo a d, ENNReal.ofReal p.1 := by
    apply setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    intro p hp
    change ENNReal.ofReal |(fderivPolarCoordSymm p).det| = ENNReal.ofReal p.1
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1.1]
  rw [ads]
  change (∫⁻ p in Ioo (0 : ℝ) R ×ˢ Ioo a d, ENNReal.ofReal p.1
    ∂(volume.prod volume)) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [lintegral_mul_const _ (show Measurable (fun r : ℝ => ENNReal.ofReal r) by fun_prop),
    uFW hR]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem jxl
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T : ℝ}
    (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : IsCompact K)
    (kO : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc 0 T ∪ K) (hfV : frontier V = frontier U)
    (r : Bool → ℝ) (hr : ∀ e, 0 < r e) (aSD : ∀ e, r e ≤ T / 3)
    (H : Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool → Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (positive vertical : Bool → Bool)
    (hsource : ∀ e i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆ (F e i).source)
    (hF : ∀ e i, ContDiffOn ℝ ∞ (F e i) (F e i).source)
    (hFi : ∀ e i, ContDiffOn ℝ ∞ (F e i).symm (F e i).target)
    (fO : ∀ e i, ∀ s ∈ Icc (0 : ℝ) (r e),
      F e i (s, 0) = H e (aey 0 i (s, 0)))
    (kJ : ∀ e i, ∀ s ∈ Icc (0 : ℝ) (r e),
      F e i (0, s) = H e (aey 0 i (0, s)))
    (ahd : ∀ e i, ∀ t : ℝ, F e i ((1 - t) * r e, t * r e) =
      (1 - t) • F e i (r e, 0) + t • F e i (0, r e))
    (aus : ∀ e i,
      F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆
        H e '' ((H e).source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (mJ : ∀ e : Bool, ∀ s : ℝ,
      H e (if vertical e then (0, s) else (s, 0)) = gamma (if e then T - s else s))
    (htip : ∀ e : Bool,
      (if vertical e then ((0 : ℝ), r e) else (r e, 0)) ∈ (H e).source)
    {O : Set d6} (hO : IsOpen O)
    (erM : gamma '' Icc 0 T ⊆ O) :
    let C (e : Bool) := ⋃ i,
      ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)),
        F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
    (∀ e, C e ⊆ closure U) → Disjoint (C false) (C true) →
    (∀ e : Bool, C e ∩ frontier U ⊆
      (fun s => gamma (if e then T - s else s)) '' Icc 0 (r e) ∪ K) →
    (∀ e : Bool, ∃ W : Set d6, IsOpen W ∧
      gamma (if e then T else 0) ∈ W ∧ W ∩ closure U ⊆ C e) →
    ∃ reversed : Bool,
      let g : ℝ → d6 := fun t => gamma (if reversed then T - t else t)
      let r' (e : Bool) := r (if reversed then !e else e)
      ∃ (d : ℝ → d6) (n : ℕ) (c : Fin (n + 1) → ℝ)
        (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
        (G : Fin n → OpenPartialHomeomorph ℝ ℝ) (f : Fin n → ℝ → ℝ) (ell : ℝ),
        0 < n ∧ StrictMono c ∧ c 0 = r' false ∧ c (Fin.last n) = T - r' true ∧ 0 < ell ∧
        ∃ B : ∀ i : Fin n,
          ajc
            (m8.trans (L i).symm).toHomeomorph.toOpenPartialHomeomorph
            (f i) (G i (c i.castSucc)) (G i (c i.succ))
            (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
            (L i (d (c i.succ))).1 (L i (d (c i.succ))).2 ell ell,
          (∀ i, (B i).carrier ⊆ O) ∧
          (∀ i, (B i).akz = g '' Icc (c i.castSucc) (c i.succ) ∧
            (B i).akV = segment ℝ (g (c i.castSucc))
              (g (c i.castSucc) + ell • d (c i.castSucc)) ∧
            (B i).ajW = segment ℝ (g (c i.succ))
              (g (c i.succ) + ell • d (c i.succ)) ∧
            (B i).carrier ⊆ closure U ∧ (B i).carrier \ (B i).akz ⊆ U) ∧
          (∀ i j : Fin n, i.succ < j.castSucc → Disjoint (B i).carrier (B j).carrier) ∧
          (∀ i j : Fin n, i.succ = j.castSucc →
            (B i).carrier ∩ (B j).carrier = segment ℝ (g (c i.succ))
              (g (c i.succ) + ell • d (c i.succ))) ∧
          (∀ i, (C false ∪ C true) ∩ (B i).carrier =
            (if c i.castSucc = r' false then (B i).akV else ∅) ∪
              (if c i.succ = T - r' true then (B i).ajW else ∅)) ∧
          ∀ p ∈ Icc (0 : ℝ) T, ∃ W : Set d6,
            IsOpen W ∧ g p ∈ W ∧
              W ∩ closure U ⊆ (C false ∪ C true) ∪ ⋃ i, (B i).carrier := by
  classical
  intro C hsub hCC kS aij
  have hT : 0 < T := by linarith [hr false, aSD false]
  obtain ⟨g0, atG, hg0, hi0, b0T, cfT, ctg, aUc⟩ :=
    uH3 hg hT hinj l7 hK kO
      hU hV hdisj hfU hfV
  obtain ⟨reversed, hgeq⟩ :
      ∃ reversed : Bool, g0 = fun t => gamma (if reversed then T - t else t) := by
    rcases atG with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  let flip (e : Bool) := if reversed then !e else e
  let g : ℝ → d6 := fun t => gamma (if reversed then T - t else t)
  have hgeq : g0 = g := hgeq
  have hg' : ContDiff ℝ ∞ g := hgeq ▸ hg0
  have hi' : InjOn g (Icc 0 T) := hgeq ▸ hi0
  have himage : g '' Icc 0 T = gamma '' Icc 0 T := hgeq ▸ b0T
  have hreg : ∀ t ∈ Ioo (0 : ℝ) T, deriv g t ≠ 0 := hgeq ▸ cfT
  have bqC : ∀ t ∈ Ioo (0 : ℝ) T, g t ∉ K := hgeq ▸ ctg
  have acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ z in 𝓝[>] (0 : ℝ),
      g t + z • ajJ (deriv g t) ∈ U := hgeq ▸ aUc
  have u7 (e : Bool) (s : ℝ) :
      gamma (if flip e then T - s else s) = g (if e then T - s else s) := by
    cases reversed <;> cases e <;> simp [g, flip]
  have aEv (e : Bool) (s : ℝ) :
      H (flip e) (if vertical (flip e) then (0, s) else (s, 0)) =
        g (if e then T - s else s) := (mJ (flip e) s).trans (u7 e s)
  have cW : frontier U = g '' Icc 0 T ∪ K := by rw [himage]; exact hfU
  have bcj (e : Bool) :
      C (flip e) ∩ frontier U ⊆
        (fun s => g (if e then T - s else s)) '' Icc 0 (r (flip e)) ∪ K := by
    have heq : (fun s => gamma (if flip e then T - s else s)) =
        (fun s => g (if e then T - s else s)) := funext (u7 e)
    simpa only [heq] using kS (flip e)
  have gvT (e : Bool) : ∃ W : Set d6, IsOpen W ∧
      g (if e then T else 0) ∈ W ∧ W ∩ closure U ⊆ C (flip e) := by
    obtain ⟨W, hW, hpW, hcover⟩ := aij (flip e)
    refine ⟨W, hW, ?_, hcover⟩
    have heq : gamma (if flip e then T else 0) = g (if e then T else 0) := by
      cases reversed <;> cases e <;> simp [g, flip]
    exact heq ▸ hpW
  have hCC' : Disjoint (C (flip false)) (C (flip true)) := by
    cases reversed
    · exact hCC
    · exact hCC.symm
  have hunion : C (flip false) ∪ C (flip true) = C false ∪ C true := by
    cases reversed
    · rfl
    · exact union_comm _ _
  have result := uLJ hg' hi' hreg hK bqC
    hU hV hdisj cW hfV acX (fun e => r (flip e)) (fun e => hr (flip e))
    (fun e => aSD (flip e)) (fun e => H (flip e)) (fun e => F (flip e))
    (fun e => positive (flip e)) (fun e => vertical (flip e))
    (fun e => hsource (flip e)) (fun e => hF (flip e)) (fun e => hFi (flip e))
    (fun e => fO (flip e)) (fun e => kJ (flip e)) (fun e => ahd (flip e))
    (fun e => aus (flip e)) aEv (fun e => htip (flip e))
    hO (by rw [himage]; exact erM) (fun e => hsub (flip e)) hCC' bcj gvT
  refine ⟨reversed, ?_⟩
  dsimp only [C] at hunion
  simpa only [hunion] using result
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
namespace PoincareMT
theorem t8I
    {M : Type*} [Qa M] [Qe lQ M]
    [Qg (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {a b : ℝ} (F : bY 3 M (Icc a b))
    (V : cln F) :
    h6p F :=
  t7Y F V
    (tQ4 F)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem b2k.iq7
    {n : ℕ} (P : b2k.{u} n)
    {M : Type u} [Qa M]
    [Qe (Qc ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    [Qd M] [Qi M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qk M]
    (K : oz n M) : gED K := by
  let hC : ai0.{u} := {
    acO := P.acO
    dA4 := P.dA4
    azp := P.azp
    ay4 := P.ay4
    bSP := P.bSP
    e4_evolution := P.e4_evolution
    bfE := P.bfE }
  apply K.yzI hC
  exact P.fkB n M K.flow K.complete K.au2
    (fun t ht => K.p27 t ht
      (P.acO n M (K.flow.metric t) (K.flow.connection t))) K.a6N
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.a0P
private theorem wdX
    {M : Type u} [Qa M]
    [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    [Qd M] [Qi M] [T3Space M]
    {g : RiemannianMetric 3 M} (C D : nJ g)
    (H : avV g) (hsep : C.j9.IsSeparating) :
    ∃ T : aaz g C.epsilon,
      C.boW H T ∧
      (∀ j ∈ T.shape.active, 0 < j → (T.b9 j).center ∉ D.carrier) ∧
      ∀ S : aaz g C.epsilon,
        C.boW H S →
        (∀ j ∈ S.shape.active, 0 < j → (S.b9 j).center ∉ D.carrier) →
        T.IsExtension S → S.IsExtension T := by
  classical
  let A := {T : aaz g C.epsilon //
    C.boW H T ∧
      ∀ j ∈ T.shape.active, 0 < j → (T.b9 j).center ∉ D.carrier}
  have : Nonempty A := by
    obtain ⟨T, hT, hshape⟩ := C.pd9 H hsep
    refine ⟨⟨T, hT, ?_⟩⟩
    intro j hj hpos
    simp only [hshape, ae6.active, mem_Icc] at hj
    omega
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
    obtain ⟨L, aaD, hsource, hext, -⟩ :=
      aaz.pea (fun T : s => T.1.1) hdir
    let T₀ : s := Classical.choice inferInstance
    have agz (j : ℤ) (hj : j ∈ L.shape.active) :
        ∃ T : s, j ∈ T.1.1.shape.active := by
      rw [aaD] at hj
      exact mem_iUnion.mp hj
    have hL : C.boW H L := by
      constructor
      · exact (hext T₀).1 T₀.1.2.1.bJc
      · intro j hj
        obtain ⟨T, hjT⟩ := agz j hj
        exact T.1.2.1.nonnegative j hjT
      · rw [← (hext T₀).2.2 0 T₀.1.2.1.bJc]
        exact T₀.1.2.1.bPP
      · intro N hN
        rw [hsource] at hN
        obtain ⟨T, hNT⟩ := mem_iUnion.mp hN
        exact T.1.2.1.axq hNT
      · intro j hj hpos
        obtain ⟨T, hjT⟩ := agz j hj
        rw [← (hext T).2.2 j hjT]
        exact T.1.2.1.centers j hjT hpos
      · intro j hj
        obtain ⟨T, hjT⟩ := agz j hj
        rw [← (hext T).2.2 j hjT]
        exact T.1.2.1.separating j hjT
      · intro j hj b53
        obtain ⟨T, hjT⟩ := agz j hj
        obtain ⟨S, hjS⟩ := agz (j + 1) b53
        obtain ⟨P, hTP, hSP⟩ := hdir T S
        rw [← (hext P).2.2 j (hTP.1 hjT),
          ← (hext P).2.2 (j + 1) (hSP.1 hjS)]
        exact P.1.2.1.dpc j (hTP.1 hjT) (hSP.1 hjS)
    have kO : ∀ j ∈ L.shape.active, 0 < j → (L.b9 j).center ∉ D.carrier := by
      intro j hj hpos
      obtain ⟨T, hjT⟩ := agz j hj
      rw [← (hext T).2.2 j hjT]
      exact T.1.2.2 j hjT hpos
    exact ⟨⟨L, hL, kO⟩, fun T hT => hext ⟨T, hT⟩⟩
  obtain ⟨T, hT⟩ := exists_maximal_of_nonempty_chains_bounded hbound
    (fun hTS hSU => aaz.IsExtension.trans hTS hSU)
  exact ⟨T.1, T.2.1, T.2.2, fun S hS kO hTS => hT ⟨S, hS, kO⟩ hTS⟩
private theorem wdY :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (H : avV g), H.epsilon ≤ atS →
        ∀ (C D : nJ g), C ∈ H.caps →
        ∀ T : aaz g C.epsilon,
          C.boW H T →
          (∀ j ∈ T.shape.active, 0 < j → (T.b9 j).center ∉ D.carrier) →
          ∀ P ∈ H.vP, P.center ∈ H.X \ C.carrier → P.center ∉ D.carrier →
          ∀ b ∈ T.shape.active, b + 1 ∉ T.shape.active →
            P.center ∈ closure ((T.b9 b).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) →
            P.center ∉ T.aeA →
            ∃ S : aaz g C.epsilon,
              T.IsExtension S ∧ C.boW H S ∧
              (∀ j ∈ S.shape.active, 0 < j → (S.b9 j).center ∉ D.carrier) ∧
              b + 1 ∈ S.shape.active := by
  obtain ⟨aLZ, h₁, -, adq⟩ :=
    d9.peb.{u}
  obtain ⟨a9d, h₂, cQ, happend⟩ :=
    aaz.pec.{u}
  obtain ⟨btK, h₃, -, w7⟩ :=
    d9.ped.{u}
  refine ⟨min aLZ (min a9d btK), lt_min h₁ (lt_min h₂ h₃),
    ((min_le_right _ _).trans (min_le_left _ _)).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g H he C D hC T hT kO P hP hPX hPD
    b hb hnext cW hout
  have heC := (H.aPS C hC).trans_le he
  have heb := T.aaX b hb
  have heP : P.epsilon = C.epsilon :=
    (H.aR8 P hP).trans (H.aPS C hC).symm
  have lE3 : P.center ∉ (T.b9 b).carrier :=
    fun hx => hout (mem_iUnion.mpr ⟨⟨b, hb⟩, hx⟩)
  obtain ⟨Q, aap, mo, abH, ars, -, wdZ⟩ :=
    adq (T.b9 b) P (hT.separating b hb)
      (heb.trans_le (heC.trans (min_le_left _ _))) (heP.trans heb.symm)
      (by simpa only [heb] using cW) lE3
  have heQ : Q.epsilon = C.epsilon := aap.aaX.trans heP
  have bd0 : Q.center ∈ closure
      ((T.b9 b).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) := by rwa [aap.bfG]
  obtain ⟨S, hshape, hext, hsource, hnew, -⟩ :=
    happend T Q P (heC.trans ((min_le_right _ _).trans (min_le_left _ _))) heQ aap
      hT.separating b hb hnext bd0 (by rwa [aap.bfG])
      (by simpa only [heb] using mo) (by simpa only [heb] using abH)
      (by simpa only [heb] using ars)
  have aaD : S.shape.active = insert (b + 1) T.shape.active := by
    rw [hshape, ae6.jK4 hb hnext]
  have hS : C.boW H S := by
    constructor
    · exact hext.1 hT.bJc
    · intro j hj
      rw [aaD, mem_insert_iff] at hj
      rcases hj with rfl | hj
      · have := hT.nonnegative b hb
        omega
      · exact hT.nonnegative j hj
    · rw [← hext.2.2 0 hT.bJc]
      exact hT.bPP
    · rw [hsource]
      exact insert_subset (mem_insert_of_mem _ hP) hT.axq
    · intro j hj hpos
      rw [aaD, mem_insert_iff] at hj
      rcases hj with rfl | hj
      · rwa [hnew, aap.bfG]
      · rw [← hext.2.2 j hj]
        exact hT.centers j hj hpos
    · intro j hj
      rw [aaD, mem_insert_iff] at hj
      rcases hj with rfl | hj
      · rwa [hnew]
      · rw [← hext.2.2 j hj]
        exact hT.separating j hj
    · apply hT.dpc.pee hext hb hnext hshape
      rw [hnew]
      have abC := w7 (T.b9 b) Q
        (heb.trans_le (heC.trans ((min_le_right _ _).trans (min_le_right _ _))))
        (heQ.trans heb.symm) (by simpa only [heb] using bd0)
      intro x hx
      exact abC (by simpa only [heb] using hx)
  refine ⟨S, hext, hS, ?_, aaD.symm ▸ mem_insert (b + 1) T.shape.active⟩
  intro j hj hpos
  rw [aaD, mem_insert_iff] at hj
  rcases hj with rfl | hj
  · rwa [hnew, aap.bfG]
  · rw [← hext.2.2 j hj]
    exact kO j hj hpos
theorem wdK :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qi M] [T2Space M] [T3Space M]
        [Qk M] {g : RiemannianMetric 3 M},
        ∀ (H : avV g), H.epsilon ≤ atS → H.X = univ →
        ∀ (C D : nJ g), C ∈ H.caps → D ∈ H.caps → H.caps ⊆ {C, D} →
          Disjoint D.vQ C.carrier → Qh (univ : Set M) →
          ∃ (T : aaz g C.epsilon) (b : ℤ),
            C.boW H T ∧ T.shape = .finite 0 b ∧
            (∀ j ∈ T.shape.active, 0 < j → (T.b9 j).center ∉ D.carrier) ∧
            frontier (C.carrier ∪ (T.aeA : Set M)) ⊆ D.carrier ∧
            Disjoint C.vQ (T.aeA : Set M) ∧
            Disjoint D.vQ (T.aeA : Set M) := by
  obtain ⟨aLZ, h₁, cQ, hsep⟩ :=
    nJ.lE4.{u}
  obtain ⟨a9d, h₂, -, bLA⟩ := wdY.{u}
  obtain ⟨btK, h₃, -, afW⟩ :=
    nJ.gC9.{u}
  obtain ⟨eap, h₄, -, eae⟩ :=
    nJ.jKj.{u}
  obtain ⟨eaq, h₅, wd0, kO⟩ :=
    nJ.wd1.{u}
  obtain ⟨ear, h₆, -, hinter⟩ :=
    nJ.jKk.{u}
  let atS := min aLZ
    (min a9d (min btK (min eap (min eaq ear))))
  refine ⟨atS, lt_min h₁ (lt_min h₂ (lt_min h₃ (lt_min h₄ (lt_min h₅ h₆)))),
    ?_, ?_⟩
  · exact ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).trans wd0
  intro M _ _ _ _ _ _ _ _ g H he hX C D hC hD adJ hDC hcompact
  have hepsilon : H.epsilon ≤ aLZ ∧ H.epsilon ≤ a9d ∧
      H.epsilon ≤ btK ∧ H.epsilon ≤ eap ∧
      H.epsilon ≤ eaq ∧ H.epsilon ≤ ear := by
    simpa only [atS, le_min_iff] using he
  obtain ⟨he₁, he₂, he₃, he₄, he₅, he₆⟩ := hepsilon
  have heC := H.aPS C hC
  have heD := H.aPS D hD
  obtain ⟨T, hT, hTD, hmax⟩ := wdX C D H
    (hsep C (heC.trans_le he₁))
  have bhB : frontier (C.carrier ∪ (T.aeA : Set M)) ⊆ D.carrier := by
    intro x hx
    by_contra hxD
    have hout := ((C.rO.union T.aeA.isOpen).frontier_eq ▸ hx).2
    have hxX : x ∈ H.X := hX.symm ▸ mem_univ x
    rcases H.cAT x hxX with ⟨P, hP, hp⟩ | ⟨E, hE, hxE⟩
    · obtain ⟨b, hb, hnext, hpos⟩ := afW C (heC.trans_le he₃) T
        hT.bJc hT.nonnegative hT.bPP hT.dpc x hx
      obtain ⟨S, hext, hS, hSD, hnew⟩ := bLA H he₂ C D hC T hT hTD P hP
        (hp.symm ▸ ⟨hxX, fun h => hout (Or.inl h)⟩) (hp.symm ▸ hxD)
        b hb hnext (hp.symm ▸ hpos) (hp.symm ▸ (fun h => hout (Or.inr h)))
      exact hnext ((hmax S hS hSD hext).1 hnew)
    · rcases mem_insert_iff.mp (adJ hE) with hEC | hED
      · exact hout (Or.inl (C.aWy (hEC ▸ hxE)))
      · exact hxD (D.aWy (mem_singleton_iff.mp hED ▸ hxE))
  have lE5 : (frontier (C.carrier ∪ (T.aeA : Set M))).Nonempty := by
    by_contra hn
    have wd5 := not_nonempty_iff_eq_empty.mp hn
    rcases frontier_eq_empty_iff.mp wd5 with hempty | oL
    · obtain ⟨x, hx⟩ := C.aA1
      have hxU : x ∈ C.carrier ∪ (T.aeA : Set M) :=
        Or.inl (C.aWy hx)
      exact (hempty ▸ hxU : x ∈ (∅ : Set M))
    · obtain ⟨A, -, -, -, hA⟩ := eae C (heC.trans_le he₄) H T hT
      exact A.dcu ((hA.trans oL).symm ▸ hcompact)
  obtain ⟨x, hx⟩ := lE5
  obtain ⟨b, hb, hnext, -⟩ := afW C (heC.trans_le he₃) T
    hT.bJc hT.nonnegative hT.bPP hT.dpc x hx
  refine ⟨T, b, hT, hT.lEG hb hnext,
    hTD, bhB, ?_, ?_⟩
  · exact (hinter C (heC.trans_le he₆) T 0 hT.bJc hT.bPP
      hT.nonnegative (fun j hj hp => (hT.centers j hj hp).2)).2.1
  · apply disjoint_left.mpr
    intro y hyD hyT
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyT
    rcases (hT.nonnegative j.1 j.2).eq_or_lt with hj | hj
    · have heq : T.b9 j.1 = C.j9 := hj ▸ hT.bPP
      exact disjoint_left.mp hDC hyD (C.aoh (heq ▸ hyj))
    · exact disjoint_left.mp (kO D (T.b9 j.1) (heD.trans_le he₅)
        ((T.aaX j.1 j.2).trans (heC.trans heD.symm))
        (hTD j.1 j.2 hj)) hyD hyj
end PoincareMT.a0P
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB.Positive.a9e
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qd M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
  {K : oz 3 M}
  {S : RiemannianMetric.aHG (K.flow.metric 0)} {epsilon D R : ℝ}
  (G : a9e K S epsilon D R)
include G
theorem c1Z : 0 < R * a5L K S.center ^ (-1 / 2 : ℝ) := by
  have hepsilon : 0 < epsilon := G.b9.aZU ▸ G.b9.adU.epsilon_pos
  have jg := G.b9.adU.iO
  exact (by positivity : 0 < (8 * Real.pi + 4 * epsilon⁻¹ + 4) *
    G.b9.adU.scale).trans G.jKf
theorem v7T {x y : M}
    (hx : x ∈ G.b9.adU.carrier) (hy : y ∈ G.b9.adU.carrier) :
    adk (K.flow.metric 0) G.b9.adU.carrier x y <
      ENNReal.ofReal (R * a5L K S.center ^ (-1 / 2 : ℝ)) := by
  let N := G.b9.adU
  have hepsilon : 0 < epsilon := G.b9.aZU ▸ G.b9.adU.epsilon_pos
  have jg := N.iO
  have oQ : N.epsilon = epsilon := G.b9.aZU
  have hroot : Real.sqrt (1 + N.epsilon) ≤ 2 := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon), N.aiJ]
  have lCX : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have mJ : |(N.dD y).2 - (N.dD x).2| ≤
      2 * epsilon⁻¹ := by
    have hx' := (N.aa3 x hx).2
    have hy' := (N.aa3 y hy).2
    rw [oQ] at hx' hy'
    apply abs_le.mpr
    constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
  have hbound : N.scale * Real.sqrt (1 + N.epsilon) *
      (|(N.dD y).2 - (N.dD x).2| +
        Real.sqrt 2 * (Real.pi + 1)) ≤
      (8 * Real.pi + 4 * epsilon⁻¹ + 4) * N.scale := by
    calc
      _ ≤ N.scale * 2 * (2 * epsilon⁻¹ + 2 * (Real.pi + 1)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hroot jg.le
        · exact add_le_add mJ (mul_le_mul_of_nonneg_right lCX (by positivity))
        · positivity
        · positivity
      _ ≤ (8 * Real.pi + 4 * epsilon⁻¹ + 4) * N.scale := by
        nlinarith [mul_pos Real.pi_pos jg]
  exact (N.cma hx hy).trans_lt
    (ENNReal.ofReal_lt_ofReal_iff G.c1Z |>.mpr
      (hbound.trans_lt G.jKf))
theorem v7U {x : M} (hx : x ∈ G.inside) :
    ∃ y ∈ G.b9.adU.lK,
      adk (K.flow.metric 0) (G.inside ∪ G.b9.adU.carrier) x y ≤
        (K.flow.metric 0).edist x y ∧
      ((K.flow.metric 0).edist x y).toReal ≤
        ((K.flow.metric 0).edist x G.b9.adU.center).toReal := by
  have cW : (frontier (closure G.inside)).Nonempty :=
    G.bJb ▸
      ⟨G.b9.adU.center, G.b9.adU.aay⟩
  obtain ⟨y, hy, hL, iJ, γ, hγ0, hγL, ow, oM, _, lU⟩ :=
    (K.flow.metric 0).n9s
      (K.complete 0 le_rfl) G.gCN cW (G.bF3.symm ▸ hx)
  have dRO := G.bJb ▸ hy
  refine ⟨y, dRO, ?_, iJ G.b9.adU.center
    (G.bJb ▸ G.b9.adU.aay)⟩
  have hmap : MapsTo γ (Icc 0 ((K.flow.metric 0).edist x y).toReal)
      (G.inside ∪ G.b9.adU.carrier) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · exact Or.inl (G.bF3 ▸ lU ⟨ht.1, hlt⟩)
    · rw [heq, hγL]
      exact Or.inr (G.b9.adU.abQ dRO)
  have abf := lCY (K.flow.metric 0) hL
    (ow.contMDiffOn.of_le (by simp)) hγ0 hγL hmap
  apply abf.trans_eq
  rw [(K.flow.metric 0).cPA oM]
  simp only [ENNReal.ofReal_one, sub_zero, one_mul,
    ENNReal.ofReal_toReal ((K.flow.metric 0).edist_ne_top x y)]
theorem paY {x : M}
    (hx : x ∈ G.inside ∪ G.b9.adU.carrier) :
    adk (K.flow.metric 0) (G.inside ∪ G.b9.adU.carrier)
      x G.b9.adU.center <
        ENNReal.ofReal ((4 * R) * a5L K S.center ^ (-1 / 2 : ℝ)) := by
  have hcenter := G.b9.adU.abQ
    G.b9.adU.aay
  have ach {y : M} (hy : y ∈ G.b9.adU.carrier) :
      adk (K.flow.metric 0) (G.inside ∪ G.b9.adU.carrier)
        y G.b9.adU.center <
      ENNReal.ofReal (R * a5L K S.center ^ (-1 / 2 : ℝ)) :=
    (paZ (K.flow.metric 0) subset_union_right).trans_lt
      (G.v7T hy hcenter)
  rcases hx with hx | hx
  · obtain ⟨y, hy, abf, iJ⟩ := G.v7U hx
    have apn := (ENNReal.lt_ofReal_iff_toReal_lt
      ((K.flow.metric 0).edist_ne_top S.center x)).mp (G.c1g_ball (Or.inl hx))
    have adp := (K.flow.metric 0).toReal_edist_triangle x S.center G.b9.adU.center
    have bdS : ((K.flow.metric 0).edist S.center G.b9.adU.center).toReal =
        R * a5L K S.center ^ (-1 / 2 : ℝ) := G.b9.bhz ▸ G.lCZ
    rw [bdS] at adp
    have hcomm : (K.flow.metric 0).edist x S.center = (K.flow.metric 0).edist S.center x := by
      let := (K.flow.metric 0).toMetricSpace
      exact edist_comm x S.center
    rw [hcomm] at adp
    have hdist : (K.flow.metric 0).edist x y <
        ENNReal.ofReal ((3 * R) * a5L K S.center ^ (-1 / 2 : ℝ)) :=
      (ENNReal.lt_ofReal_iff_toReal_lt ((K.flow.metric 0).edist_ne_top x y)).mpr (by nlinarith)
    have hsum := ENNReal.add_lt_add (abf.trans_lt hdist)
      (ach (G.b9.adU.abQ hy))
    apply (jKg (K.flow.metric 0)).trans_lt
    convert hsum using 1
    rw [← ENNReal.ofReal_add (by nlinarith [G.c1Z]) G.c1Z.le]
    congr 1
    ring
  · apply (ach hx).trans_le
    apply ENNReal.ofReal_le_ofReal
    nlinarith [G.c1Z]
theorem aPT :
    aog (K.flow.metric 0) (G.inside ∪ G.b9.adU.carrier) <
      ENNReal.ofReal ((9 * R) * a5L K S.center ^ (-1 / 2 : ℝ)) := by
  have hdiam : aog (K.flow.metric 0) (G.inside ∪ G.b9.adU.carrier) ≤
      ENNReal.ofReal ((8 * R) * a5L K S.center ^ (-1 / 2 : ℝ)) := by
    apply sSup_le
    rintro _ ⟨⟨x, y⟩, rfl⟩
    have hx := G.paY x.property
    have hy := G.paY y.property
    rw [pa0] at hy
    apply (jKg (K.flow.metric 0)).trans
    have hsum := add_le_add hx.le hy.le
    convert hsum using 1
    rw [← ENNReal.ofReal_add (by nlinarith [G.c1Z])
      (by nlinarith [G.c1Z])]
    congr 1
    ring
  apply hdiam.trans_lt
  apply ENNReal.ofReal_lt_ofReal_iff (by nlinarith [G.c1Z]) |>.mpr
  nlinarith [G.c1Z]
end PoincareMT.aFB.Positive.a9e
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem paO {a b : ℝ} (hab : a < b)
    {x : M} (hx : x ∈ N.carrier) :
    x ∈ closure (N.region a b) ↔
      a ≤ (N.dD x).2 ∧ (N.dD x).2 ≤ b := by
  have himage : N.aMz.symm.IsImage
      (N.region a b) ((univ : Set aZ) ×ˢ Ioo a b) := by
    intro y hy
    change (N.dD y).1 ∈ univ ∧
      (N.dD y).2 ∈ Ioo a b ↔
        y ∈ N.carrier ∧ a < (N.dD y).2 ∧
          (N.dD y).2 < b
    simp only [mem_univ, true_and, mem_Ioo, show y ∈ N.carrier from hy]
  have h := himage.closure.apply_mem_iff hx
  change N.dD x ∈ closure ((univ : Set aZ) ×ˢ Ioo a b) ↔
    x ∈ closure (N.region a b) at h
  simpa only [closure_prod_eq, closure_univ, closure_Ioo hab.ne,
    mem_prod, mem_univ, true_and, mem_Icc] using h.symm
variable [T2Space M]
theorem v7F {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hab : a < b) (hb : b < N.epsilon⁻¹) :
    closure (N.region a b) = N.b6u (fun _ => a) (fun _ => b) := by
  have hclosed := (N.fjT (fun _ => a) (fun _ => b)
    continuous_const continuous_const (fun _ => ⟨ha, hab.trans hb⟩)
    (fun _ => ⟨ha.trans hab, hb⟩) (fun _ => hab)).isClosed
  apply subset_antisymm
  · exact closure_minimal (fun _ hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩) hclosed
  · intro x hx
    exact (N.paO hab hx.1).mpr hx.2
theorem v7G {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hab : a < b) (hb : b < N.epsilon⁻¹) :
    frontier (N.region a b) =
      range (fun q : aZ => N.cO (q, a)) ∪
        range (fun q : aZ => N.cO (q, b)) := by
  have hopen : IsOpen (N.region a b) :=
    N.afX.continuousOn.snd.isOpen_inter_preimage
      N.rO isOpen_Ioo
  rw [hopen.frontier_eq, N.v7F ha hab hb]
  ext x
  rw [mem_union, N.dcq (fun _ => a)
    (fun _ => ⟨ha, hab.trans hb⟩), N.dcq (fun _ => b)
    (fun _ => ⟨ha.trans hab, hb⟩)]
  change ((x ∈ N.carrier ∧ a ≤ (N.dD x).2 ∧
      (N.dD x).2 ≤ b) ∧
      ¬ (x ∈ N.carrier ∧ a < (N.dD x).2 ∧
        (N.dD x).2 < b)) ↔ _
  constructor
  · rintro ⟨⟨hx, hlo, hhi⟩, hn⟩
    by_cases h : (N.dD x).2 = a
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, le_antisymm hhi (le_of_not_gt (fun hlt =>
        hn ⟨hx, lt_of_le_of_ne hlo (Ne.symm h), hlt⟩))⟩
  · rintro (⟨hx, heq⟩ | ⟨hx, heq⟩)
    · exact ⟨⟨hx, heq.symm.le, heq ▸ hab.le⟩, fun h => by
        have := h.2.1
        rw [heq] at this
        exact (lt_irrefl _ this)⟩
    · exact ⟨⟨hx, heq ▸ hab.le, heq.le⟩, fun h => by
        have := h.2.2
        rw [heq] at this
        exact (lt_irrefl _ this)⟩
end PoincareMT.d9
namespace PoincareMT.aFB.Positive.a9e
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qd M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
  {K : oz 3 M}
  {S : RiemannianMetric.aHG (K.flow.metric 0)} {epsilon D R : ℝ}
  (G : a9e K S epsilon D R) (N : d9 (K.flow.metric 0))
def imX (t : ℝ) : Set M := G.inside ∪ N.region (-N.epsilon⁻¹) t
variable (aaW : N.lK = G.b9.adU.lK)
  (ju : ∀ y ∈ N.carrier, y ∈ closure G.inside ↔ (N.dD y).2 ≤ 0)
include aaW ju
theorem v7H {x : M} (hx : x ∈ N.carrier) :
    x ∈ G.inside ↔ (N.dD x).2 < 0 := by
  constructor
  · intro hi
    have hle := (ju x hx).mp (subset_closure hi)
    apply lt_of_le_of_ne hle
    intro heq
    have hf : x ∈ frontier G.inside := by
      rw [G.dDi, ← aaW]
      exact (N.aDr x).mpr ⟨hx, heq⟩
    exact hf.2 (by simpa only [G.cl3.interior_eq] using hi)
  · intro hlt
    have hc := (ju x hx).mpr hlt.le
    by_contra hi
    have hf : x ∈ frontier G.inside := by
      rw [G.cl3.frontier_eq]
      exact ⟨hc, hi⟩
    rw [G.dDi, ← aaW] at hf
    exact (ne_of_lt hlt) ((N.aDr x).mp hf).2
theorem paP {t : ℝ} (ht : 0 < t)
    {x : M} (hx : x ∈ N.carrier) :
    x ∈ G.imX N t ↔ (N.dD x).2 < t := by
  constructor
  · rintro (hi | hn)
    · exact ((G.v7H N aaW ju hx).mp hi).trans ht
    · exact hn.2.2
  · intro hlt
    exact Or.inr ⟨hx, (N.aa3 x hx).2.1, hlt⟩
omit ju in
theorem v7I {t : ℝ} (ht : 0 < t) :
    closure G.inside ⊆ G.imX N t := by
  intro x hx
  by_cases hi : x ∈ G.inside
  · exact Or.inl hi
  · have hf : x ∈ frontier G.inside := by
      rw [G.cl3.frontier_eq]
      exact ⟨hx, hi⟩
    rw [G.dDi, ← aaW] at hf
    obtain ⟨hxN, heq⟩ := (N.aDr x).mp hf
    exact Or.inr ⟨hxN, (N.aa3 x hxN).2.1,
      by simpa only [heq] using ht⟩
theorem v7J {t : ℝ} (ht : 0 < t) :
    G.imX N t \ N.region 0 t = closure G.inside := by
  ext x
  constructor
  · rintro ⟨hi | hn, hout⟩
    · exact subset_closure hi
    · exact (ju x hn.1).mpr (le_of_not_gt (fun hpos =>
        hout ⟨hn.1, hpos, hn.2.2⟩))
  · intro hc
    refine ⟨G.v7I N aaW ht hc, ?_⟩
    intro hn
    exact (not_lt_of_ge ((ju x hn.1).mp hc)) hn.2.1
theorem v7K {t : ℝ}
    (ht : 0 < t) (htN : t < N.epsilon⁻¹) :
    G.imX N t ∩ frontier (N.region 0 t) = N.lK := by
  rw [N.v7G (neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos)) ht htN]
  ext x
  constructor
  · rintro ⟨hxU, hx0 | hxt⟩
    · have hx := (N.dcq (fun _ => (0 : ℝ))
        (fun _ => ⟨neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos),
          inv_pos.mpr N.epsilon_pos⟩)).mp hx0
      exact (N.aDr x).mpr hx
    · have hx := (N.dcq (fun _ => t)
        (fun _ => ⟨lt_trans (neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos)) ht, htN⟩)).mp hxt
      have hlt := (G.paP N aaW ju ht hx.1).mp hxU
      exact False.elim ((ne_of_lt hlt) hx.2)
  · intro hx
    obtain ⟨hxN, heq⟩ := (N.aDr x).mp hx
    refine ⟨(G.paP N aaW ju ht hxN).mpr
      (by simpa only [heq] using ht),
      Or.inl ?_⟩
    exact (N.dcq (fun _ => (0 : ℝ))
      (fun _ => ⟨neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos),
        inv_pos.mpr N.epsilon_pos⟩)).mpr ⟨hxN, heq⟩
omit aaW in
theorem v7L {t : ℝ} (ht : 0 < t)
    {x : M} (hx : x ∈ N.lK) :
    ∃ U : Set M, ∃ f : M → ℝ,
      IsOpen U ∧ x ∈ U ∧ U ⊆ G.imX N t ∧
        (∀ y ∈ U, y ∈ closure G.inside ↔ f y ≤ 0) ∧ f x = 0 ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U ∧
        ∃ d : TangentSpace (𝓡 3) x, d ≠ 0 ∧ mvfderiv (𝓡 3) f x d ≠ 0 := by
  obtain ⟨hxN, hzero⟩ := (N.aDr x).mp hx
  let z := N.dD x
  let f : M → ℝ := fun y => (N.dD y).2
  let U := N.region (-N.epsilon⁻¹) t
  have hz : z ∈ N.acG := N.aa3 x hxN
  have hxU : x ∈ U := ⟨hxN, hz.2.1, by simpa only [hzero] using ht⟩
  have hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f N.carrier :=
    contMDiff_snd.comp_contMDiffOn N.afX
  refine ⟨U, f, N.a5F _ _, hxU, fun _ hy => Or.inr hy,
    fun y hy => ju y hy.1, hzero, hf.mono (fun _ hy => hy.1), ?_⟩
  let v : aiK z := (0, 1)
  let d : TangentSpace (𝓡 3) x :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v
  have hi := (N.afX.contMDiffAt
    (N.rO.mem_nhds hxN)).mdifferentiableAt (by simp)
  have hd : mvfderiv (𝓡 3) f x d = 1 := by
    change mvfderiv (𝓡 3) (Prod.snd ∘ N.dD) x d = 1
    rw [mvfderiv, mfderiv_comp x mdifferentiableAt_snd hi, mfderiv_snd]
    change (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x d).2 = 1
    have h := N.lCT hz v
    dsimp only [z] at h
    rw [N.aif hxN] at h
    exact congrArg Prod.snd h
  refine ⟨d, ?_, by rw [hd]; norm_num⟩
  intro hd0
  rw [hd0, map_zero] at hd
  norm_num at hd
end PoincareMT.aFB.Positive.a9e
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aFB.Positive
theorem paM :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qd M] [Qi M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
        (K : oz 3 M) {epsilon C : ℝ}
        (cap : nJ (K.flow.metric 0)),
        cap.epsilon = epsilon → cap.aan ≤ C → epsilon ≤ atS →
        (∀ x : M, x ∉ cap.core →
          ∃ N : amh K 0 epsilon, N.center = x) →
        ∃ A : aKh (K.flow.metric 0),
          A.cap = cap ∧ A.iG.epsilon = epsilon ∧ A.carrier = univ ∧
            Disjoint cap.vQ A.iG.carrier := by
  obtain ⟨aLZ, h₁, cQ, hchain⟩ :=
    avV.v79.{u}
  obtain ⟨a9d, h₂, -, eae⟩ :=
    nJ.jKj.{u}
  obtain ⟨btK, h₃, -, hinter⟩ :=
    nJ.jKk.{u}
  let atS := min aLZ (min a9d btK)
  have ab8 : 0 < atS := lt_min h₁ (lt_min h₂ h₃)
  have pbf : atS ≤ aLZ := min_le_left _ _
  have v8a : atS ≤ a9d :=
    (min_le_right _ _).trans (min_le_left _ _)
  have v8b : atS ≤ btK :=
    (min_le_right _ _).trans (min_le_right _ _)
  have im5 : atS ≤ 1 / 200 :=
    (pbf.trans cQ).trans (by norm_num)
  refine ⟨atS, ab8, im5, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K epsilon C cap hcap hconstant hepsilon awx
  classical
  let H : avV (K.flow.metric 0) := {
    epsilon := epsilon
    epsilon_pos := hcap ▸ cap.epsilon_pos
    bIU := atS
    cgC := ab8
    ca8 := im5
    aBZ := hepsilon
    aan := cap.aan
    axN := cap.axN
    X := univ
    bho := isConnected_univ
    vP := range (fun N : amh K 0 epsilon => N.adU)
    caps := {cap}
    cAT := by
      intro x _
      by_cases hx : x ∈ cap.core
      · exact Or.inr ⟨cap, mem_singleton _, hx⟩
      · obtain ⟨N, hN⟩ := awx x hx
        exact Or.inl ⟨N.adU, mem_range_self N, N.bhz.trans hN⟩
    aR8 := by
      rintro N ⟨E, rfl⟩
      exact E.aZU
    aPS := by
      rintro D (rfl : D = cap)
      exact hcap
    bFU := by
      rintro D (rfl : D = cap)
      exact le_rfl }
  have fSG : cap ∈ H.caps := mem_singleton _
  have nZ : (H.X ∩ cap.carrier).Nonempty := by
    obtain ⟨x, hx⟩ := cap.aA1
    exact ⟨x, mem_univ _, cap.aWy hx⟩
  obtain ⟨T, hT, hcover⟩ := hchain H (hepsilon.trans pbf) cap fSG nZ
  have oL : cap.carrier ∪ (T.aeA : Set M) = univ := by
    apply Subset.antisymm (subset_univ _)
    rcases hcover with hcover | ⟨x, hx, D, hD, hxD⟩
    · exact hcover
    · have fjV : D = cap := mem_singleton_iff.mp hD
      subst D
      have hout := ((cap.rO.union T.aeA.isOpen).frontier_eq ▸ hx.2).2
      exact False.elim (hout (Or.inl (cap.aWy hxD)))
  obtain ⟨A, aZD, clY, jKl, v8c⟩ :=
    eae cap (hcap.trans_le (hepsilon.trans v8a)) H T hT
  obtain ⟨-, hdisjoint, -⟩ := hinter cap
    (hcap.trans_le (hepsilon.trans v8b)) T 0 hT.bJc hT.bPP
    hT.nonnegative (fun j hj hpos => (hT.centers j hj hpos).2)
  have fjW :
      (Sigma.mk A.iG.epsilon A.iG.chain :
        (e : ℝ) × aaz (K.flow.metric 0) e) =
      Sigma.mk cap.epsilon T := Sigma.ext clY jKl
  have ajU : A.iG.carrier = (T.aeA : Set M) := by
    calc
      A.iG.carrier = (A.iG.chain.aeA : Set M) := A.iG.aCZ_chain_union
      _ = (T.aeA : Set M) := congrArg
        (fun S : (e : ℝ) × aaz (K.flow.metric 0) e =>
          (S.2.aeA : Set M)) fjW
  exact ⟨A, aZD, clY.trans hcap, v8c.trans oL, ajU ▸ hdisjoint⟩
theorem v7C :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qd M] [Qi M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
        (K : oz 3 M) {epsilon C : ℝ}
        (cap : nJ (K.flow.metric 0)),
        cap.epsilon = epsilon → cap.aan ≤ C → epsilon ≤ atS →
        (∀ x : M, x ∉ cap.core →
          ∃ N : amh K 0 epsilon, N.center = x) →
        ∃ T : do6 K 0 epsilon C,
          T.cap.cap.core = cap.core ∧ T.cap.cap.vQ = cap.vQ ∧
            ∀ x : M, x ∈ T.cap.cap.core ∨
              ∃ N : amh K 0 epsilon, N.center = x := by
  obtain ⟨atS, ab8, cQ, gCM⟩ :=
    paM.{u}
  refine ⟨atS, ab8, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K epsilon C cap hcap hconstant hepsilon awx
  classical
  obtain ⟨A, aZD, clY, oL, hdisjoint⟩ :=
    gCM K cap hcap hconstant hepsilon awx
  let T := jJT K le_rfl A
    (aZD ▸ hcap) clY (aZD ▸ hconstant)
    (fun x hx => awx x (fun lP =>
      disjoint_left.mp hdisjoint (cap.aUF lP) hx)) oL
  have lP : T.cap.cap.core = cap.core := by
    change A.cap.core = cap.core
    exact congrArg nJ.core aZD
  have hclosed : T.cap.cap.vQ = cap.vQ := by
    change A.cap.vQ = cap.vQ
    exact congrArg nJ.vQ aZD
  refine ⟨T, lP, hclosed, ?_⟩
  intro x
  by_cases hx : x ∈ cap.core
  · exact Or.inl (lP ▸ hx)
  · exact Or.inr (awx x hx)
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aFB.Positive.a9e
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qd M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
  {K : oz 3 M}
  {S : RiemannianMetric.aHG (K.flow.metric 0)} {epsilon D R : ℝ}
  (G : a9e K S epsilon D R)
theorem pbt :
    closure (S.euclidean.symm '' G.inside) =
      S.euclidean.symm '' closure G.inside :=
  (S.euclidean.symm.toHomeomorph.image_closure G.inside).symm
theorem v8u :
    interior (S.euclidean.symm '' closure G.inside) =
      S.euclidean.symm '' G.inside := by
  exact (S.euclidean.symm.toHomeomorph.image_interior (closure G.inside)).symm.trans
    (congrArg (fun A => S.euclidean.symm '' A) G.bF3)
theorem v8v :
    frontier (S.euclidean.symm '' G.inside) =
      S.euclidean.symm '' G.b9.adU.lK := by
  exact (S.euclidean.symm.toHomeomorph.image_frontier G.inside).symm.trans
    (congrArg (fun A => S.euclidean.symm '' A) G.dDi)
theorem v8w :
    Nonempty (Poincare.Manifold.auB 3 (S.euclidean.symm '' G.inside)) := by
  let e := S.euclidean.toHomeomorph.toOpenPartialHomeomorph
  have abp : ∀ a : S.euclidean.symm '' closure G.inside,
      ∃ f : Qb (Qc ℝ (Fin 3))
          (Qc ℝ (Fin 3)),
        a.val ∈ f.source ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ f f.source ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ f.symm f.target ∧
        f.IsImage (S.euclidean.symm '' closure G.inside) {y | 0 ≤ y 0} := by
    intro a
    have ha : S.euclidean a.val ∈ closure G.inside := by
      obtain ⟨x, hx, heq⟩ := a.property
      rw [← heq, S.euclidean.apply_symm_apply]
      exact hx
    obtain ⟨f, haf, hf, hfi, himg⟩ := G.v8x ⟨_, ha⟩
    refine ⟨e.trans f, ⟨mem_univ _, haf⟩, ?_, ?_, ?_⟩
    · exact hf.comp S.euclidean.contMDiff.contMDiffOn (fun x hx => hx.2)
    · exact S.euclidean.symm.contMDiff.comp_contMDiffOn
        (hfi.mono (fun x hx => hx.1))
    · intro x hx
      change 0 ≤ f (S.euclidean x) 0 ↔ x ∈ S.euclidean.symm '' closure G.inside
      refine (himg hx.2).trans ?_
      constructor
      · intro h
        exact ⟨S.euclidean x, h, S.euclidean.symm_apply_apply x⟩
      · rintro ⟨y, hy, heq⟩
        change S.euclidean x ∈ closure G.inside
        rw [← heq, S.euclidean.apply_symm_apply]
        exact hy
  choose amb bpR using abp
  obtain ⟨CS, _, _, _, cj2, hemb⟩ :=
    Poincare.Manifold.kFS
      (n := 2) (by simp) (S.euclidean.symm '' closure G.inside) amb bpR
  let := CS
  let := cj2
  have hc := G.gCN.image S.euclidean.symm.continuous
  have hconn := G.fg4.closure.image S.euclidean.symm
    S.euclidean.symm.continuous.continuousOn
  simpa only [G.v8u] using
    Poincare.Manifold.jdY (n := 2) hc hconn hemb
theorem v8y :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      (fun p : aZ =>
        S.euclidean.symm (G.b9.adU.cO (p, 0))) := by
  exact G.b9.adU.gCT.emA
    S.euclidean.symm.isLocalDiffeomorph
    (S.euclidean.symm.injective.comp
      G.b9.adU.gCT.isEmbedding.injective)
theorem v8z :
    range (fun p : aZ =>
      S.euclidean.symm (G.b9.adU.cO (p, 0))) =
      frontier (S.euclidean.symm '' G.inside) := by
  rw [G.v8v, ← G.b9.adU.bkT,
    ← range_comp]
  rfl
end PoincareMT.aFB.Positive.a9e
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
open PoincareMT.d9
theorem voO :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 10000 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
          ∃ (L : cgz S) (B : aaz (E.flow.metric E.time) epsilon),
            B.shape = ae6.finite 0 (L.nodes.length - 1) ∧
            B.b9 = ca9 (L.nodes.map Prod.snd) (L.nodes.head L.nonempty).2 ∧
            B.axq = S.cover.vP ∧ S.cover.X ⊆ B.aeA := by
  obtain ⟨cHi, alq, dPs, hL⟩ := vom.{u}
  obtain ⟨d8t, hKpos, _, hK⟩ := voP.{u}
  refine ⟨min cHi d8t, lt_min alq hKpos,
    (min_le_left _ _).trans dPs, ?_⟩
  intro epsilon C A D₀ D E S hbase cQ
  obtain ⟨L⟩ := hL E S hbase (cQ.trans (min_le_left _ _))
  let l := L.nodes.map Prod.snd
  let fallback := (L.nodes.head L.nonempty).2
  have aaD : (Icc (0 : ℤ) (l.length - 1)).Nonempty := by
    simpa only [l, List.length_map, cgz.active] using L.aBj
  have d8D (i : ℤ) : i ∈ Icc (0 : ℤ) (l.length - 1) ↔ i ∈ L.active := by
    simp only [l, List.length_map, cgz.active]
  have ach (i : ℤ) : ca9 l fallback i = (L.node i).2 :=
    L.etE i
  have hsource (i : ℤ) (hi : i ∈ Icc (0 : ℤ) (l.length - 1)) :
      ∃ N ∈ S.cover.vP, (ca9 l fallback i).btt N := by
    obtain ⟨N, hN, atG, _⟩ := L.gyX ((d8D i).mp hi)
    refine ⟨N, hN, ?_⟩
    rw [ach]
    rcases atG with h | h
    · simpa only [h] using btt.refl N
    · simpa only [h] using N.igm
  have oQ (i : ℤ) (hi : i ∈ Icc (0 : ℤ) (l.length - 1)) :
      (ca9 l fallback i).epsilon = epsilon := by
    rw [ach]
    exact L.cgy ((d8D i).mp hi)
  have u6 (i : ℤ) (hi : i ∈ Icc (0 : ℤ) (l.length - 1))
      (hnext : i + 1 ∈ Icc (0 : ℤ) (l.length - 1)) :
      d8v (ca9 l fallback i) (ca9 l fallback (i + 1)) epsilon := by
    obtain ⟨_, _, _, H⟩ := L.ePV ((d8D i).mp hi)
      ((d8D (i + 1)).mp hnext)
    simpa only [ach] using H
  have oVn (i j : ℤ) (hi : i ∈ L.active) (hj : j ∈ L.active)
      (hij : i < j) : (L.node i).2.center ≠ (L.node j).2.center := by
    have hnext : i + 1 ∈ L.active := by
      change 0 ≤ i + 1 ∧ i + 1 ≤ (L.nodes.length : ℤ) - 1
      have := hi.1
      have := hj.2
      omega
    obtain ⟨_, _, H, _⟩ := L.ePV hi hnext
    have voQ : (L.node (i + 1)).1 ≤ (L.node j).1 := by
      by_cases h : i + 1 = j
      · simp only [h, le_refl]
      · exact (L.fOO hnext hj (by omega)).le
    exact H.vnY
      (S.cRH.le.trans (L.dRB hi).1)
      (L.fOO hi hnext (by omega)) voQ
      ((L.dRB hj).2.trans S.cRI.le)
      S.byp S.aGk.cmc S.aGk.etP
      S.aGk.minimizing (L.fhp hj)
  have aDj (i : ℤ) (hi : i ∈ Icc (0 : ℤ) (l.length - 1))
      (j : ℤ) (hj : j ∈ Icc (0 : ℤ) (l.length - 1)) (hij : i ≠ j) :
      (ca9 l fallback i).center ≠ (ca9 l fallback j).center := by
    rw [ach, ach]
    rcases lt_or_gt_of_ne hij with h | h
    · exact oVn i j ((d8D i).mp hi) ((d8D j).mp hj) h
    · exact (oVn j i ((d8D j).mp hj) ((d8D i).mp hi) h).symm
  have j8 (i : ℤ) (hi : i ∈ Icc (0 : ℤ) (l.length - 1))
      (j : ℤ) (hj : j ∈ Icc (0 : ℤ) (l.length - 1)) (hij : i < j) :
      ∃ s ∈ Ioo (-epsilon⁻¹) 0,
        Disjoint (ca9 l fallback j).carrier
          ((ca9 l fallback i).region (-epsilon⁻¹) s) := by
    have hA : 0 < epsilon⁻¹ := inv_pos.mpr (S.byi ▸ S.cover.epsilon_pos)
    refine ⟨-epsilon⁻¹ / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [ach, ach]
    have hi' := (d8D i).mp hi
    have hj' := (d8D j).mp hj
    have hnext : i + 1 ∈ L.active := by
      change 0 ≤ i + 1 ∧ i + 1 ≤ (L.nodes.length : ℤ) - 1
      have := hi'.1
      have := hj'.2
      omega
    obtain ⟨R, hR, H₀, voR⟩ := L.ePV hi' hnext
    by_cases hadj : j = i + 1
    · simpa only [hadj] using voR.voS
    · have lqW : i + 2 ∈ L.active := by
        change 0 ≤ i + 2 ∧ i + 2 ≤ (L.nodes.length : ℤ) - 1
        have := hi'.1
        have := hj'.2
        omega
      obtain ⟨V, hV, H₁, _⟩ := L.ePV hnext
        (by simpa only [add_assoc, show (1 : ℤ) + 1 = 2 by norm_num] using lqW)
      obtain ⟨N₀, hN₀, gy3, _⟩ := L.gyX hi'
      obtain ⟨P₀, hP₀, gy4, _⟩ := L.gyX hj'
      have k0s : (L.node (i + 2)).1 ≤ (L.node j).1 := by
        by_cases h : i + 2 = j
        · simp only [h, le_refl]
        · exact (L.fOO lqW hj' (by omega)).le
      apply hK E S hbase (cQ.trans (min_le_right _ _)) N₀ hN₀ P₀ hP₀
        (L.node i).2 (L.node j).2 (L.node (i + 1)).2 R (L.node (i + 2)).2 V
        gy3 gy4 (L.node i).1 (L.dRB hi')
        (L.node j).1 (L.dRB hj') (L.node (i + 1)).1 (L.node (i + 2)).1
        (L.fOO hi' hnext (by omega)) (L.fOO hnext lqW (by omega))
        k0s H₀ ?_ (L.fhp hj')
      simpa only [add_assoc, show (1 : ℤ) + 1 = 2 by norm_num] using H₁
  obtain ⟨B, hshape, aHH, dnY⟩ :=
    vos l fallback epsilon aaD
      S.cover.vP hsource oQ aDj u6 j8
  refine ⟨L, B, by simpa only [l, List.length_map] using hshape, aHH, dnY, ?_⟩
  rw [S.cgA]
  rintro x ⟨t, ht, rfl⟩
  obtain ⟨p, hp, hx⟩ := L.covers ht
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp hp
  let i : ℤ := k.val
  have hi : i ∈ L.active := by
    change 0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) ≤ (L.nodes.length : ℤ) - 1
    have := k.isLt
    omega
  have cak : L.node i = p := by
    change L.nodes.getD (k.val : ℤ).toNat (L.nodes.head L.nonempty) = p
    simpa only [Int.toNat_natCast] using
      (List.getD_eq_get L.nodes (L.nodes.head L.nonempty) k).trans hk
  change S.path t ∈ ⋃ j : {j // j ∈ B.shape.active}, (B.b9 j.1).carrier
  refine mem_iUnion.mpr ⟨⟨i, ?_⟩, ?_⟩
  · rw [hshape]
    exact (d8D i).mpr hi
  · rw [aHH, ach, cak]
    exact hx
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology intervalIntegral BigOperators
universe u
namespace PoincareMT
variable {n : ℕ}
theorem oXG
    (j5 : aaM.{u} n)
    (acC : avd.{u} n)
    (jo : kD.{u}) :
    cAx.{u} n := by
  cases jo
  refine ⟨?_⟩
  intro X _ time I G
  exact ⟨k6.vwt
    (ihX.{0} n) aXQ.{0} j5 acC G
    (k6.vxd (ihX.{0} n) j5 G)⟩
theorem jEH (n : ℕ) :
    cAx.{u} n :=
  oXG
    (etr n)
    (cIH n) aXQ
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
open Poincare.bY.ad8
theorem wnB
    (jo : kD.{u})
    (hright :
      ∀ (n : ℕ) (M : Type u) [Qa M]
        [Qe (Qc ℝ (Fin n)) M]
        [Qg (𝓡 n) ∞ M]
        [T2Space M] [T3Space M] [SecondCountableTopology M],
        ∀ T₀ T₁ : ℝ, T₀ < T₁ →
        ∀ F : bY n M (Ioo T₀ T₁),
        (∀ t ∈ Ioo T₀ T₁, mC (F.metric t)) →
        (∀ t ∈ Ioo T₀ T₁, ∀ x : M,
          aO.aaO (F.connection t) x) →
        (∀ t ∈ Ioo T₀ T₁, ∃ K : ℝ, 0 ≤ K ∧
          ∀ x : M, aO.bEA
            (F.connection t) K x) →
        ∀ p : M, ∀ a b : ℝ, a < b → Icc a b ⊆ Ioo T₀ T₁ →
          ∀ c ∈ Ico a b, ∃ d ∈ Ioc c b, ∃ K : ℝ,
            ∀ t ∈ Icc c d, ∀ x ∈ connectedComponent p,
              (F.connection t).iQ x ≤ K) :
    b6A.{u} := by
  apply Poincare.Geometry.bY.ad8.wmy
    jo
  intro n M _ _ _ _ _ _ T₀ T₁ hT F hcomplete kq hbound
  apply wnC
    jo F hcomplete kq hbound
  intro p a b hab hJ
  exact hright n M T₀ T₁ hT F hcomplete kq hbound p a b hab hJ
theorem wmq
    (jo : kD.{u}) : b6A.{u} := by
  apply wnB jo
  intro n M _ _ _ _ _ _ T₀ T₁ _ F hcomplete kq hbound p a b hab hJ c hc
  let : Qd M := borel M
  let : Qi M := ⟨rfl⟩
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1
  obtain ⟨K, hK, hb⟩ := hbound c (hJ ⟨hc.1, hc.2.le⟩)
  obtain ⟨d, hd, B, _, hB⟩ :=
    F.wnt
      jo p hc.2 (by simpa only [interior_Ioo] using hsub.trans hJ)
      (fun t ht => hcomplete t (hJ (hsub ht)))
      (fun t ht x _ => kq t (hJ (hsub ht)) x)
      ⟨K, hK, fun x _ => hb x⟩
  exact ⟨d, hd, B, hB⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
theorem pGZ
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    {theta v : ℝ} (lX : theta < 1) (hv : v ∈ Icc 0 theta)
    {z : cZ}
    (N : a6W S.apM.agW.atlas
      S.apM.agW.flow v (S.aiz.beta * S.setup.epsilon / 3) z
      (Icc (-v * (S.apM.agW.flow.connection v).aF z) 0))
    (hdisjoint : Disjoint N.patch.carrier {y | S.n5.metric.edist 0 y ≤
      ENNReal.ofReal (S.n5.s9.radius + 4)})
    (tO : v * (S.apM.agW.flow.connection v).aF z <
      1 + S.aiz.beta * S.setup.epsilon / 3) :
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
          ajR F base x S.setup.epsilon S.setup.C := by
  let gamma := S.aiz.beta * S.setup.epsilon / 3
  let fnq := S.aiz.beta * S.setup.epsilon / 2
  have hepsilon : 0 < S.setup.epsilon := S.setup.epsilon_pos
  have b50 : S.setup.epsilon < 1 / 2 :=
    (S.setup.a3g.trans (min_le_left _ _)).trans_lt (by norm_num)
  have kN : 0 < gamma := N.epsilon_pos
  have cQ : gamma ≤ 1 / 1200 := by
    have he : S.setup.epsilon ≤ 1 / 200 := S.setup.a3g.trans (min_le_left _ _)
    have hb := mul_le_mul S.aiz.c2q.le he hepsilon.le
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp only [gamma]
    linarith only [hb]
  have hL : (1200 : ℝ) ≤ gamma⁻¹ := by
    have h := inv_anti₀ kN cQ
    norm_num at h
    exact h
  have xC1 : 0 < fnq := div_pos (mul_pos S.aiz.beta_pos hepsilon) (by norm_num)
  have xC2 : fnq < 1 / 2 := by
    have hb := mul_lt_mul_of_pos_right S.aiz.c2q hepsilon
    dsimp only [fnq]
    linarith only [hb, b50]
  have ad7 : 3 * gamma = S.aiz.beta * S.setup.epsilon := by
    dsimp only [gamma]
    ring
  have pKe : fnq⁻¹ = 2 * gamma⁻¹ / 3 := by
    dsimp only [fnq, gamma]
    field_simp
  have lYK : (2 * gamma)⁻¹ = gamma⁻¹ / 2 := by
    simp only [mul_inv_rev, div_eq_mul_inv]
  have iwv : (S.aiz.beta * S.setup.epsilon)⁻¹ = gamma⁻¹ / 3 := by
    rw [← ad7]
    simp only [mul_inv_rev, div_eq_mul_inv]
  obtain ⟨r, hr, E, bm6, ivN, imY, feJ, ew5, bXv, hEr⟩ :=
    pJq N cQ
  let A0 := r + 3
  have hA0 : 0 < A0 := by dsimp only [A0]; linarith only [hr]
  have iww : E.carrier ⊆ S.n5.metric.ball 0 A0 := by
    intro x hx
    exact (hEr hx).trans_le (ENNReal.ofReal_le_ofReal (by dsimp only [A0]; linarith))
  obtain ⟨b59, b1x, _hInvR, _hBirthR⟩ :=
    lYk N cQ hdisjoint tO
  obtain ⟨xC3, xC4, V, xC5, xC6, hV, hzV, hVE, ju, nearby⟩ :=
    pJr S.apM.agW lX hA0 hv N
      (by linarith only [b59]) (by linarith only [b1x])
      E bm6 feJ imY iww
  obtain ⟨xC7, lZg, xC8, xC9, geometry⟩ :=
    xDa S.apM.agW N
      cQ hdisjoint tO
  obtain ⟨omega, fnr, a5f, _homegaOne, iwP, older⟩ :=
    xDb P S B p hp xC1 xC2 hr
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 3)
  let Q0 := max 128 fnr
  have hQ0 : 0 < Q0 := iwP.trans_le (le_max_right _ _)
  refine ⟨A0, min xC3 xC7, xC4, Q0, V,
    hA0, lt_min xC5 xC8, xC6, hQ0, hV, hzV, ?_⟩
  intro A hA eta jh auU nO aqL akr
  obtain ⟨dFa, lZh, cCo, xDc⟩ := older nO aqL akr
  let cutoff := min dFa lZg
  have iwQ : cutoff ≤ dFa := min_le_left _ _
  have xDd : cutoff ≤ lZg := min_le_right _ _
  refine ⟨cutoff, lt_min lZh xC9, iwQ.trans cCo, ?_⟩
  intro F O hH prior aGd aLl next overlap T hT hn i J e initial comparison
    hzero agZ hh s hs hst hJ iJ x hxV base point Q hBase aAE aCi auz aoM
  have z5 : F.n5 = S.n5 := by
    rw [prior.alW, hp.ayk]
    exact S.brb
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq := (Proofs.wI.b2q O prior.alW).trans bjw
  have hQ : 0 < Q := hQ0.trans_le aAE
  have cJ1 : 128 ≤ Q := (le_max_left _ _).trans aAE
  have xDe : fnr ≤ Q := (le_max_right _ _).trans aAE
  have hTA := lZi p hBase hH cJ1 aoM
  have hdelta : ((F.event T hT).vP i).b9.epsilon ≤ lZg := by
    rw [(F.event T hT).bTL i]
    exact (overlap T hTA).trans xDd
  have hxE : x ∈ E.carrier := hVE hxV
  have hxR : x ∈ F.n5.metric.ball 0 r := z5.symm ▸ hEr hxE
  have hEA : E.carrier ⊆ F.n5.metric.ball 0 A := by
    intro y hy
    rw [z5]
    exact (iww hy).trans_le (ENNReal.ofReal_le_ofReal hA)
  have lYL : N.patch.coordinate '' (univ ×ˢ Ioo (-gamma⁻¹ / 2) (gamma⁻¹ / 2)) ⊆
      N.patch.carrier := by
    rintro y ⟨w, hw, rfl⟩
    rw [← N.patch.baW]
    refine ⟨w, ⟨mem_univ _, ?_⟩, rfl⟩
    constructor <;> linarith only [hw.2.1, hw.2.2, hL]
  have hxN : x ∈ N.patch.carrier := lYL (bXv ▸ hxE)
  have gHV : |(N.patch.inverse x).2| ≤ 1 := by
    rw [← ew5]
    exact (ju x hxV).le
  have hsource : N.patch.coordinate '' (univ ×ˢ Ioo (-gamma⁻¹ / 2) (gamma⁻¹ / 2)) ⊆
      F.n5.metric.ball 0 A := bXv ▸ hEA
  obtain ⟨jUd, kO, aby, w7⟩ := geometry F z5 _ oq
    T hT hn i A eta J e initial comparison hzero agZ jh
      (auU.trans (min_le_right _ _)) hdelta hsource x hxN gHV
  obtain ⟨iwx, lZd, ew8, lYM⟩ := nearby A hA F z5 _ oq
    T hT hn i J _ e initial eta jh (auU.trans (min_le_left _ _)) comparison hh
      s hs hst hJ iJ x hxV
  have hqeq : ((F.event T hT).vP i).b9.scale⁻¹ ^ 2 = (F.parameters.h T)⁻¹ ^ 2 := by
    rw [(F.event T hT).chg i]
  obtain ⟨old⟩ := aGd.eTe T hT i
  have xDf : r + 2 < A := by dsimp only [A0] at hA; linarith only [hA]
  have xDg :
      (((F.event T hT).vP i).b9.dD (a0Y initial x)).2 +
        fnq⁻¹ < 0 := by rwa [pKe]
  have z4 := xDc F O hH prior aGd aLl (next.bwg iwQ)
    (fun t ht => (overlap t ht).trans iwQ) hBase xDe aCi auz
      T hT i old aoM (by simpa only [hqeq] using iwx.le)
        (by simpa only [hqeq] using lZd.le) initial xDf x hxR (kO x jUd) xDg
  obtain ⟨aJl, lZj, _hOldConnection, lZk, xDh, _hOldMap, _hOldInverse,
    xDi, lZl, hk, lZm, fXX, _hOldFuture, xDj, xDk,
    xDl⟩ := z4
  have pKf : ∃ fnt : rJ F (F.event T hT).terminal T
      (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) (Icc (-(1 + omega)) 0) aJl.carrier,
      (∀ hz y, HEq (fnt.forward 0 hz y)
        ((F.event T hT).abT.map ((F.event T hT).aaA.inverse y))) ∧
      (∀ hz, ∀ y ∈ aJl.carrier, ∀ a b : TangentSpace (𝓡 3) y,
        fnt.abL 0 hz y a b = (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) *
          (F.event T hT).ani.inner y a b) ∧
      aiP fnq (Icc (-1 : ℝ) 0)
        (fun u z a b =>
          (((F.event T hT).vP i).b9.connection.aF
            (a0Y initial x) / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2)) *
            azP fnt aJl.cO
              (u / (((F.event T hT).vP i).b9.connection.aF
                (a0Y initial x) / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2)))
              z a b) := ⟨fXX, xDj, xDk, xDl⟩
  rw [hqeq] at pKf
  obtain ⟨fnt, lYh, xDm, xDn⟩ := pKf
  simp only [hqeq] at lZl hk lZm
  have kB : 0 < 1 + omega := by linarith only [a5f]
  have hkpos : 0 < ((F.event T hT).vP i).b9.connection.aF
      (a0Y initial x) / ((F.parameters.h T)⁻¹ ^ 2) := by linarith only [hk.1]
  have pKg : aiP aJl.epsilon (Icc (-1 : ℝ) 0)
      (fun u z a b =>
        (((F.event T hT).vP i).b9.connection.aF (a0Y initial x) /
          ((F.parameters.h T)⁻¹ ^ 2)) * azP fnt aJl.cO
            (u / (((F.event T hT).vP i).b9.connection.aF
              (a0Y initial x) / ((F.parameters.h T)⁻¹ ^ 2))) z a b) := by
    simpa only [lZj] using xDn
  obtain ⟨D, bkJ, gHQ, xDo, iwr⟩ := xDp
    hT i fnt aJl.rO ⟨by linarith only [kB], le_rfl⟩ xDi
      (fun y => lYh _ y)
  have xDq : IsOpen
      (N.patch.coordinate '' (univ ×ˢ Ioo (-gamma⁻¹ / 2) (gamma⁻¹ / 2))) := by
    simpa only [neg_div] using N.patch.gGE
      (show gamma⁻¹ / 2 ≤ gamma⁻¹ by linarith only [hL])
  have xDr : MapsTo (a0Y initial)
      (N.patch.coordinate '' (univ ×ˢ Ioo (-gamma⁻¹ / 2) (gamma⁻¹ / 2))) D.source := by
    rw [bkJ, xDh, pKe]
    exact w7
  obtain ⟨_hUpOpen, fnc, xDs⟩ := xDt hT i initial xDq
    hsource kO D xDo xDr
  have jUf : D aJl.center = initial.chart x := by
    rw [lZk]
    exact (xDs x jUd).1
  have pKh : ∀ y ∈ D.source, ∀ a b : TangentSpace (𝓡 3) y,
      (F.metric T).inner (D y) (mfderiv (𝓡 3) (𝓡 3) D y a)
        (mfderiv (𝓡 3) (𝓡 3) D y b) = (F.event T hT).ani.inner y a b := by
    intro y hy a b
    exact iwr y (bkJ ▸ hy) a b
  have iwy : ∀ hz y, y ∈ (F.metric T).ball ((F.event T hT).caps i).tip
      (A * F.parameters.h T) → HEq (e.forward 0 hz y) y := fun _ y hy => agZ y hy
  by_cases hs0 : s = 0
  · have xDu : aJl.epsilon ≤ S.setup.epsilon := by
      rw [lZj]
      have hb := mul_lt_mul_of_pos_right S.aiz.c2q hepsilon
      dsimp only [fnq]
      linarith only [hb, hepsilon]
    have ae8 := xDv
      (F := F) (C := (F.event T hT).terminal) (T := T)
      (q := (F.parameters.h T)⁻¹ ^ 2) (tau := 1 + omega) aJl hkpos kB xDu
      b50 lZl lZm fnt pKg D bkJ
        (fun y => (gHQ y).symm) pKh (Cc := S.setup.C)
    rw [jUf] at ae8
    have hpoint : (⟨base, point⟩ : Σ t, (F.slice t).carrier) = ⟨T, initial.chart x⟩ := by
      apply Sigma.ext (by dsimp only [base]; rw [hs0]; simp only [zero_div, add_zero])
      have xDw : initial.chart x ∈ (F.metric T).ball ((F.event T hT).caps i).tip
          (A * F.parameters.h T) :=
        comparison.choose_spec.2.2.2.1 ▸ mem_image_of_mem initial.chart (hEA hxE)
      have aap (a : ℝ) (ha : a ∈ J) (ha0 : a = 0) :
          HEq (e.forward a ha (initial.chart x)) (initial.chart x) := by
        subst a
        exact iwy ha (initial.chart x) xDw
      exact aap s hs hs0
    exact (congrArg (fun p : Σ t, (F.slice t).carrier =>
      ajR F p.1 p.2 S.setup.epsilon S.setup.C) hpoint).mpr ae8
  · have agR : 0 < s := lt_of_le_of_ne hst.1 (Ne.symm hs0)
    have lYN : |(N.patch.inverse x).2| +
        (S.aiz.beta * S.setup.epsilon)⁻¹ ≤ gamma⁻¹ / 2 := by
      rw [iwv]
      linarith only [gHV, hL]
    have aUu : N.patch.coordinate '' (univ ×ˢ Ioo (-(gamma⁻¹ / 2)) (gamma⁻¹ / 2)) ⊆
        F.n5.metric.ball 0 A := by simpa only [neg_div] using hsource
    obtain ⟨hUp, fnj, patch, apV, _hinverse⟩ := pJs
      initial N.patch (show gamma⁻¹ / 2 ≤ gamma⁻¹ by linarith only [hL])
        (inv_pos.mpr (mul_pos S.aiz.beta_pos hepsilon)) x hxN lYN aUu
    let Up : TopologicalSpace.Opens (F.slice T).carrier :=
      ⟨initial.chart '' (N.patch.coordinate ''
        (univ ×ˢ Ioo (-(gamma⁻¹ / 2)) (gamma⁻¹ / 2))), hUp⟩
    let center : Up := ⟨initial.chart x, fnj⟩
    have xDx : (Up : Set _) ⊆ D.target := by
      change initial.chart '' (N.patch.coordinate ''
        (univ ×ˢ Ioo (-(gamma⁻¹ / 2)) (gamma⁻¹ / 2))) ⊆ D.target
      simpa only [neg_div] using fnc
    have dE4 : (Up : Set _) ⊆ (F.metric T).ball ((F.event T hT).caps i).tip
        (A * F.parameters.h T) := by
      rw [← comparison.choose_spec.2.2.2.1]
      exact image_mono aUu
    obtain ⟨cJY, _recent, cnF, _hRecentMaps, iwz, hfinal, iws⟩ :=
      pJt P e hQ agR hJ iwy Up dE4 center rfl
    have hdomain : ∀ a ∈ Ioo (-(S.aiz.beta * S.setup.epsilon)⁻¹)
        (S.aiz.beta * S.setup.epsilon)⁻¹,
        a + (E.dD x).2 ∈ Ioo (-E.epsilon⁻¹) E.epsilon⁻¹ := by
      intro a ha
      rw [bm6, lYK, ew5]
      have hc := abs_le.mp gHV
      rw [iwv] at ha
      constructor <;> linarith only [ha.1, ha.2, hc.1, hc.2, hL]
    have lYO : ∀ w : e8,
        w.2 ∈ Ioo (-(S.aiz.beta * S.setup.epsilon)⁻¹)
          (S.aiz.beta * S.setup.epsilon)⁻¹ →
        (patch.coordinate w).val =
          initial.chart (E.cO (ayO 1 (E.dD x).2 w)) := by
      simpa only [feJ, ew5] using apV
    have yA : ∀ u (hu : u ∈ Icc (-(Q / ((F.parameters.h T)⁻¹ ^ 2)) * s) 0),
        ∀ y : Up, ∀ a b : TangentSpace (𝓡 3) y,
        (cnF.metric u).inner y a b = (Q / ((F.parameters.h T)⁻¹ ^ 2)) *
          e.abL (s + u / (Q / ((F.parameters.h T)⁻¹ ^ 2))) (ew8 hu) y.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) y a)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) y b) := by
      intro u hu y a b
      exact iwz u (by simpa only [neg_mul] using hu) y a b
    have acg := pJu e initial comparison hh E hEA hdomain
      ew8 Up patch lYO cnF yA
        (by convert lYM using 1; ring)
    have hVopen : IsOpen ((F.metric T).ball ((F.event T hT).caps i).tip
        (A * F.parameters.h T)) := comparison.choose_spec.2.2.2.1 ▸
      (Proofs.wI.aVT initial).open_target
    exact xAk (F := F) (C := (F.event T hT).terminal)
      (T := T) (q := (F.parameters.h T)⁻¹ ^ 2) (tau := 1 + omega)
      P S.aiz.gluing hepsilon b50
      S.aiz.beta_pos (S.aiz.c2q.le.trans (by norm_num))
      aJl lZj hQ hkpos kB agR lZl lZm fnt xDm pKg
      e hVopen hJ iwy Up dE4 center D bkJ xDx
      gHQ pKh jUf cnF patch cJY iwz iws hfinal
      (by simpa only [neg_mul] using acg) rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afgc :
    Qf (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afgd :
    Qj ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afge :
    Qf Bilin := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afgf :
    Qj ℝ Bilin := ContinuousLinearMap.toNormedSpace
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
private local instance afgg : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afgh : Qe E G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance afgi : Qg (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
private local instance afgj : Qd G.limit.carrier.carrier :=
  G.limit.carrier.measurableSpace
private local instance afgk : Qi G.limit.carrier.carrier :=
  G.limit.carrier.borelSpace
private local instance afgl : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
private local instance afgm : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
private local instance afgn :
    SecondCountableTopology G.limit.carrier.carrier := G.limit.carrier.abd
private local instance afgo : Qk G.limit.carrier.carrier :=
  G.limit.connectedSpace
local notation "U" => (fun j : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space j) (G.exhaustion.ak0 j))
theorem xN4
    (P : alX.{u}) (a5S : afB.{u})
    (r : ℕ → ℝ)
    (hfloor : ∀ k, (r k)⁻¹ ^ 2 ≤
      (aDa F W history zG ajo
        ajD al4 alf).scale k)
    (bm6 : ∀ k, (F k).parameters.epsilon = a5S.setup.epsilon)
    (hC : ∀ k, (F k).parameters.C = a5S.setup.C)
    (axr : ∀ k, apl (F k) (Ico 0 (zG k)) (r k))
    (hfinite : H ≠ ⊤) (d K : ℕ → ℝ) (hd : ∀ j, 0 < d j)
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
    (j N : ℕ → ℕ) (hj : ∀ m, closure (G.exhaustion.space m) ⊆ G.exhaustion.space (j m))
    (R ρ : ∀ m, Fin (N m + 1) → ℝ) (hρR : ∀ m i, ρ m i < R m i)
    (Φ : ∀ m, Fin (N m + 1) → PartialDiffeomorph (𝓡 3) (𝓡 3) E (U (j m)) ∞)
    (hsource : ∀ m i, (Φ m i).source = Metric.ball 0 (R m i))
    (hcover : ∀ m, closure (G.exhaustion.space m) ⊆
      ⋃ i, (fun z : E => (Φ m i z).val) '' Metric.ball 0 (ρ m i))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (B : ∀ m, Fin (N m + 1) → ℝ × E → Bilin)
    (hB : ∀ m i, ContDiffOn ℝ ∞ (B m i)
      (Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i)))
    (qO : ∀ m i order C, IsCompact C →
      C ⊆ Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i) →
        TendstoUniformlyOn (fun k => iteratedFDeriv ℝ order (fun p : ℝ × E =>
          ((A (j m) (σ k)).metric (p.1 + (-H.toReal + d (j m) / 4))).c7
            (Φ m i) p.2)) (iteratedFDeriv ℝ order (B m i)) atTop C)
    (gE : RiemannianMetric 3 G.limit.rS.carrier) (DE : aO gE)
    (hcomplete : mC gE) (yZ : ∀ x, DE.aaO x)
    (hinner : ∀ m i, EqOn (fun z => B m i (-d (j m) / 4, z))
      (gE.c7 (fun z : E => (Φ m i z).val)) (Metric.ball 0 (ρ m i)))
    (hconnected : ∀ m, ConnectedSpace (U m))
    (L : ∀ m, bY 3 (U m) (Icc (-(d (j m) / 32)) 0))
    (d7 : ∀ m (x : U m) (v w : E), ((L m).metric 0).inner x v w = gE.inner x.val v w)
    (dUH : ∀ m t, t ∈ Icc (-(d (j m) / 32)) 0 → ∀ x,
      ((L m).connection t).aaO x)
    (a4A : ∀ x y z : G.limit.rS.carrier, ∃ m,
      x ∈ U m ∧ y ∈ U m ∧ z ∈ U m) :
    let seq := aDa F W history zG ajo
      ajD al4 alf
    let Z : ∀ k, G.limit.rS.carrier →
        ((F (G.subsequence k)).slice
          (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))).carrier :=
      fun k x => (history (G.subsequence k)).history.forward
        (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))
        (bei G k 0
          ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩)
        ((G.embedding k).forward 0
          ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩ x)
    ∃ η : ℕ → ℕ, StrictMono η ∧ StrictMono (fun k => G.subsequence (σ (η k))) ∧
      ∃ ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.rS.carrier
          ((F (G.subsequence (σ (η k)))).slice
            (zG (G.subsequence (σ (η k))) +
              -H.toReal / seq.scale (G.subsequence (σ (η k))))).carrier ∞,
        (∀ k, (ψ k).source = G.exhaustion.space k) ∧
        (∀ k, 0 < seq.scale (G.subsequence (σ (η k))) ∧
          zG (G.subsequence (σ (η k))) + -H.toReal / seq.scale (G.subsequence (σ (η k))) ∈
            (F (G.subsequence (σ (η k)))).vO ∧
          zG (G.subsequence (σ (η k))) + -H.toReal / seq.scale (G.subsequence (σ (η k))) ∈
            Ico 0 (zG (G.subsequence (σ (η k))))) ∧
        (∀ k, ∃ b, ∃ _hb : b ≤ -(H.toReal + d (j k) / 2),
          ∃ e : rJ (F (G.subsequence (σ (η k)))) G.limit.rS
              (zG (G.subsequence (σ (η k)))) (seq.scale (G.subsequence (σ (η k))))
              (Icc b 0) (G.exhaustion.space (j k)),
            ∀ ht : -H.toReal ∈ Icc b 0,
              ((ψ k : G.limit.rS.carrier → _) = e.forward (-H.toReal) ht) ∧
              (((ψ k).symm : _ → G.limit.rS.carrier) = e.inverse (-H.toReal) ht)) ∧
        ∃ c : (Σ m, Fin (N m + 1)) →
            PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.rS.carrier E ∞,
          (∀ p, ((c p).symm : E → G.limit.rS.carrier) =
            fun z => (Φ p.1 p.2 z).val) ∧
          (∀ p, (c p).source =
              (fun z : E => (Φ p.1 p.2 z).val) '' Metric.ball 0 (ρ p.1 p.2) ∧
            (c p).target = Metric.ball 0 (ρ p.1 p.2)) ∧
          (∀ x, ∃ p, x ∈ (c p).source) ∧
          (∀ p order C, IsCompact C → C ⊆ (c p).target → TendstoUniformlyOn
            (fun k => iteratedFDeriv ℝ order
              ((ac3 ((F (G.subsequence (σ (η k)))).metric
                  (zG (G.subsequence (σ (η k))) +
                    -H.toReal / seq.scale (G.subsequence (σ (η k)))))
                  (seq.scale (G.subsequence (σ (η k))))
                  (seq.aez (G.subsequence (σ (η k))))).c7
                (ψ k ∘ (c p).symm)))
            (iteratedFDeriv ℝ order (gE.c7 (c p).symm)) atTop C) ∧
          ∃ cb1 : ℝ, 0 < cb1 ∧ (∀ x, DE.iQ x ≤ cb1) ∧
          let pN4 := max 1 (3 * cb1)
          1 ≤ pN4 ∧
          (∀ V : Set G.limit.rS.carrier, IsCompact V → ∀ᶠ k in atTop,
            V ⊆ (ψ k).source ∧ ∀ x ∈ V,
              ((F (G.subsequence (σ (η k)))).connection
                (zG (G.subsequence (σ (η k))) +
                  -H.toReal / seq.scale (G.subsequence (σ (η k))))).aF (ψ k x) ≤
                    (2 * pN4) * seq.scale (G.subsequence (σ (η k)))) ∧
          ∀ m, ∀ᶠ k : ℕ in atTop,
            ∃ b, ∃ _hb : b ≤ -(H.toReal + d (j m) / 2),
              ∃ ht : -H.toReal ∈ Icc b 0,
                ∃ e : rJ (F (G.subsequence (σ (η k)))) G.limit.rS
                    (zG (G.subsequence (σ (η k))))
                    (seq.scale (G.subsequence (σ (η k))))
                    (Icc b 0) (U (j m)),
                  EqOn (ψ k) (e.forward (-H.toReal) ht) (U (j m)) ∧
                  (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U (j m),
                    |((F (G.subsequence (σ (η k)))).connection
                      (zG (G.subsequence (σ (η k))) +
                        s / seq.scale (G.subsequence (σ (η k))))).iQ
                      (e.forward s hs x)| ≤ K (j m) * seq.scale (G.subsequence (σ (η k)))) ∧
                  (∀ s (_hs : s ∈ Icc (-(H.toReal + d (j m) / 2)) 0)
                    (hs' : s ∈ Icc b 0) (x : U (j m)) (v w : E),
                      ((A (j m) (σ (η k))).metric s).inner x v w = e.abL s hs' x.val
                        (mfderiv (𝓡 3) (𝓡 3)
                          (Subtype.val : U (j m) → G.limit.rS.carrier) x v)
                        (mfderiv (𝓡 3) (𝓡 3)
                          (Subtype.val : U (j m) → G.limit.rS.carrier) x w)) ∧
                  (∀ hzero : 0 ∈ Icc b 0, ∀ x ∈ U (j m),
                    e.forward 0 hzero x = Z (σ (η k)) x) := by
  dsimp only
  obtain ⟨η, hη, hn, ψ, fYB, avE, yQ, c, l13, l14, aJM,
    nQ, cb1, ix6, hbound, hrow⟩ :=
    xN5 F W history zG ajo ajD
      al4 alf G P a5S r hfloor bm6 hC axr hfinite d K hd hc A adD
      j N hj R ρ hρR Φ hsource hcover σ hσ B hB qO gE DE hcomplete yZ hinner
      hconnected L d7 dUH a4A
  have aR9 := xN6 F W history zG ajo
    ajD al4 alf G σ η gE DE hbound ψ fYB c aJM
    (fun i m _hm C a1D bXX => nQ i m C a1D bXX)
  exact ⟨η, hη, hn, ψ, fYB, avE, yQ, c, l13, l14, aJM,
    nQ, cb1, ix6, hbound, aR9.1, aR9.2, hrow⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je
theorem xrd
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (N : aKm S)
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
            ajR F base x S.setup.epsilon S.setup.C)
    (hno : ¬ Nonempty (bMu p (Classical.choice (N.induction p hp)))) :
    ∃ k : ℝ, 0 < k ∧ ∀ c : ℕ → ℝ, (∀ n, 0 < c n) →
      ∃ (n0 : ℕ) (r delta : ℕ → ℝ) (F : ℕ → kW.{u})
        (O : ∀ n, adG (F n)) (t : ℕ → ℝ)
        (W : ∀ n, al9 (F n))
        (H : ∀ n, apc (W n))
        (ht : ∀ n, t n ∈ (H n).generalized.interval)
        (y : ∀ n, ((H n).generalized.slice (t n)).carrier),
      ∃ (al4 : ∀ n, 0 < ((F n).connection (t n)).aF
          ((H n).history.forward (t n) (ht n) (y n)))
        (alf : Tendsto (fun n => ((F n).connection (t n)).aF
          ((H n).history.forward (t n) (ht n) (y n))) atTop atTop),
        Tendsto r atTop (𝓝 0) ∧ Tendsto delta atTop (𝓝 0) ∧
        (∀ n, r n = p.r (Fin.last p.i) / ((n + n0 : ℕ) + 1 : ℝ) ∧
          (W n).interval = Icc 0 (t n) ∧
          0 < r n ∧ r n ≤ p.r (Fin.last p.i) ∧
          0 < delta n ∧ delta n ≤ c (n + n0) ∧
          delta n ≤ (Classical.choice (N.induction p hp)).cutoff (r n) ∧
          bMw p (O n) ∧ apF p (F n) (O n) ∧
          ayj (F n) ∧ ai7 (F n) ∧
          aIo (F n) (abg (O n)) ∧
          aJk p (F n) (O n) (r n) (delta n) ∧
          (∀ s ∈ abg (O n) ∩
            Ico (wO (p.i - 1)) (O n).H, (F n).parameters.delta s ≤ delta n) ∧
          t n ∈ Ico (wO p.i) (O n).H ∧
          t n = sInf (cCi (F n) (O n) (r n)) ∧
          apl (F n) (Ico 0 (t n)) (r n) ∧
          (r n)⁻¹ ^ 2 ≤ ((F n).connection (t n)).aF
            ((H n).history.forward (t n) (ht n) (y n)) ∧
          ¬ ajR (F n) (t n)
            ((H n).history.forward (t n) (ht n) (y n))
            (F n).parameters.epsilon (F n).parameters.C ∧
          cu2 (F n) (Icc (wO p.i - 1 / 128) (t n)) k
            (fun _ _ => True)) ∧
        let V := aDa F W H t ht y al4 alf
        ∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ n in atTop,
          ENNReal.ofReal (v / (Real.sqrt (V.scale n)) ^ 3) ≤
            m7 ((V.flow n).metric (V.base n).1) (V.aj2 n rho) := by
  classical
  obtain ⟨gH6, _hQbirth, birth⟩ :=
    xA8 S p hp pointwise
  obtain ⟨ixr, tau, K, _hQcyl, kB, _htauOne, hK, cylinder⟩ :=
    pF2 P.towI S B p hp
      (by norm_num : (0 : ℝ) < 1) pointwise
  let Q0 := max gH6 ixr
  obtain ⟨k, hk, sequence⟩ := xI1 P S N p hp hno
  refine ⟨k, hk, ?_⟩
  intro c hc
  let r0 : ℕ → ℝ := fun n => p.r (Fin.last p.i) / ((n : ℝ) + 1)
  have hr0 (n : ℕ) : 0 < r0 n ∧ r0 n ≤ p.r (Fin.last p.i) :=
    ivg (p.r_pos _) n
  choose dqD xI2 _hdBirthLast xI3 using
    fun n => birth (r0 n) (hr0 n).1 (hr0 n).2
  choose pMo xI4 _hdCylLast ivj using
    fun n => cylinder (r0 n) (hr0 n).1 (hr0 n).2
  let cutoff : ℕ → ℝ := fun n => min (c n) (min (dqD n) (pMo n))
  have aix (n : ℕ) : 0 < cutoff n := lt_min (hc n) (lt_min (xI2 n) (xI4 n))
  obtain ⟨pMp, l0H, jUQ, xI5, l0I, l0J, jrk, fXd, fXe, pMq, data⟩ :=
    sequence cutoff aix
  have cJS (n : ℕ) : pMp n = r0 n := jrk n
  have abo : ∀ᶠ n in atTop,
      Q0 ≤ ((jUQ n).connection (l0I n)).aF (l0J n) :=
    pMq.eventually (eventually_ge_atTop Q0)
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 abo
  let shift : ℕ → ℕ := fun n => n + n0
  have hshift : Tendsto shift atTop atTop :=
    (show StrictMono shift from fun _ _ h => Nat.add_lt_add_right h n0).tendsto_atTop
  let r := pMp ∘ shift
  let delta := l0H ∘ shift
  let F := jUQ ∘ shift
  let O : ∀ n, adG (F n) := fun n => xI5 (shift n)
  let t := l0I ∘ shift
  let x : ∀ n, ((F n).slice (t n)).carrier := fun n => l0J (shift n)
  have tpos (n : ℕ) : 0 < t n := by
    rcases data (shift n) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbase, _⟩
    exact (show 0 < wO p.i by unfold wO; positivity).trans_le
      hbase.1
  have xI6 (n : ℕ) : t n ∈ (F n).vO := by
    rcases data (shift n) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbase, _⟩
    exact (O n).adn ⟨(tpos n).le, hbase.2⟩
  let W (n : ℕ) := (F n).fkU (t n) (tpos n) (xI6 n) ⟨x n⟩
  let H : ∀ n, apc (W n) :=
    fun n => Classical.choice (P.dpz (F n) (W n))
  have ht (n : ℕ) : t n ∈ (H n).generalized.interval := by
    rw [(H n).aPg]
    exact ⟨(tpos n).le, le_rfl⟩
  have preimage (n : ℕ) : ∃ y : ((H n).generalized.slice (t n)).carrier,
      (H n).history.forward (t n) (ht n) y = x n := by
    rcases data (shift n) with
      ⟨_hr, _hrLast, _hd, j8, _hN, hnext, old, aGd, ab5,
        _hpolicy, scales, overlap, hbase, _hinf, past, high, bad, _vol⟩
    apply xI7 (H n) (ht n) (x n) bad
    have hdB : l0H (shift n) ≤ dqD (shift n) :=
      j8.trans ((min_le_right _ _).trans (min_le_left _ _))
    have xI8 := (le_max_left gH6 ixr).trans (hn0 (shift n) (Nat.le_add_left n0 n))
    apply xI3 (shift n) (F n) (O n) hnext.2 old aGd ab5
      (by rw [← cJS]; exact scales.bwg hdB)
      (fun s hs => (overlap s ⟨hs.1, hs.2.1, hs.1.2⟩).trans hdB)
      hbase xI8 (by simpa only [← cJS] using high)
      (fun s hs hsF z hz => past s ⟨hs.1.1, hs.2⟩ hsF z (by
        rw [cJS]; exact hz)) (x n) rfl
  choose y hy using preimage
  have al4 (n : ℕ) : 0 < ((F n).connection (t n)).aF
      ((H n).history.forward (t n) (ht n) (y n)) := by
    rw [hy n]
    rcases data (shift n) with
      ⟨hr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, high, _⟩
    exact (sq_pos_of_pos (inv_pos.mpr hr)).trans_le high
  have alf : Tendsto (fun n => ((F n).connection (t n)).aF
      ((H n).history.forward (t n) (ht n) (y n))) atTop atTop := by
    have heq : (fun n => ((F n).connection (t n)).aF
        ((H n).history.forward (t n) (ht n) (y n))) =
        (fun n => ((jUQ (shift n)).connection (l0I (shift n))).aF
          (l0J (shift n))) := by
      funext n
      rw [hy n]
      rfl
    rw [heq]
    exact pMq.comp hshift
  refine ⟨n0, r, delta, F, O, t, W, H, ht, y, al4, alf,
    fXd.comp hshift, fXe.comp hshift, ?_, ?_⟩
  · intro n
    rcases data (shift n) with
      ⟨hr, akr, hd, j8, hN, hnext, old, aGd, ab5,
        a5O, scales, overlap, hbase, hinf, past, high, bad, vol⟩
    refine ⟨jrk (shift n), rfl, hr, akr, hd, j8.trans (min_le_left _ _),
      hN, hnext, old, aGd, ab5, a5O, scales, overlap, hbase, hinf,
      past, ?_, ?_, vol⟩
    · rw [hy n]
      exact high
    · rw [hy n]
      exact bad
  · let V := aDa F W H t ht y al4 alf
    have jg (n : ℕ) : (H n).generalized.scalar ⟨t n, y n⟩ =
        ((F n).connection (t n)).aF (x n) := by
      change ((H n).generalized.connection (t n)).aF (y n) = _
      rw [← (H n).aBH (t n) (ht n), hy n]
    have cylinders : ∀ n,
        ∃ e : rJ (F n) ((F n).slice (t n)) (t n) (V.scale n)
            (Icc (-tau) 0) (((F n).metric (t n)).ball
              ((H n).history.forward (t n) (ht n) (y n)) (1 / Real.sqrt (V.scale n))),
          (∀ hs z, z ∈ ((F n).metric (t n)).ball
            ((H n).history.forward (t n) (ht n) (y n)) (1 / Real.sqrt (V.scale n)) →
              HEq (e.forward 0 hs z) z) ∧
          ∀ s hs z, z ∈ ((F n).metric (t n)).ball
              ((H n).history.forward (t n) (ht n) (y n)) (1 / Real.sqrt (V.scale n)) →
            ((F n).connection (t n + s / V.scale n)).iQ
              (e.forward s hs z) ≤ K * V.scale n := by
      intro n
      rcases data (shift n) with
        ⟨_hr, _hrLast, _hd, j8, _hN, hnext, old, aGd, ab5,
          _hpolicy, scales, overlap, hbase, _hinf, past, high, bad, _vol⟩
      have hdC : l0H (shift n) ≤ pMo (shift n) :=
        j8.trans ((min_le_right _ _).trans (min_le_right _ _))
      have xI9 : ixr ≤ V.scale n := by
        change ixr ≤ (H n).generalized.scalar ⟨t n, y n⟩
        rw [jg]
        exact (le_max_right gH6 ixr).trans (hn0 (shift n) (Nat.le_add_left n0 n))
      apply ivj (shift n) (F n) (O n) hnext.2 old aGd ab5
        (by rw [← cJS]; exact scales.bwg hdC)
        (fun s hs => (overlap s ⟨hs.1, hs.2.1, hs.1.2⟩).trans hdC)
        (W n) (H n) (ht n) hbase xI9
      · change (r0 (shift n))⁻¹ ^ 2 ≤ (H n).generalized.scalar ⟨t n, y n⟩
        rw [jg, ← cJS]
        exact high
      · intro s hs hsF z hz
        exact past s ⟨hs.1.1, hs.2⟩ hsF z (by rw [cJS]; exact hz)
      · exact rfl
      · rw [hy n]
        exact bad
    have bm6 (n : ℕ) : (F n).parameters.epsilon = S.setup.epsilon := by
      rcases data (shift n) with ⟨_, _, _, _, _, _, old, _⟩
      change (jUQ (shift n)).parameters.epsilon = S.setup.epsilon
      rw [old.aaX, hp.ayk]
    have z9 : ∀ᶠ n in atTop,
        cu2 (F n) (Icc (wO p.i - 1 / 128) (t n)) k
          (fun _ _ => True) ∧ t n ∈ Icc (wO p.i - 1 / 128) (t n) := by
      apply Eventually.of_forall
      intro n
      rcases data (shift n) with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbase, _, _, _, _, vol⟩
      refine ⟨vol, ?_, le_rfl⟩
      exact (sub_le_self _ (by norm_num : (0 : ℝ) ≤ 1 / 128)).trans hbase.1
    exact xJa F W H t ht y al4 alf
      hk (by norm_num : (0 : ℝ) < 1) kB hK.le S.setup.epsilon_pos bm6
      (fun n => Icc (wO p.i - 1 / 128) (t n)) z9
      (Eventually.of_forall cylinders)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem ycm :
    ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ 1 / 200 → ∀ b : ℤ, C.shape = .backward b →
        ∃ (D : Diffeomorph CylModel (𝓡 3) e8 C.aeA ∞)
          (T : Diffeomorph CylModel (𝓡 3) e8 (C.b9 b).aeb ∞),
          (∀ p : e8, p.2 ≤ 0 → (D p : M) = T p) ∧
          (∀ p : e8,
            ((C.b9 b).dD (T p)).2 < (3 / 4 : ℝ) * ε⁻¹ ↔ 0 < p.2) ∧
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => (C.b9 b).cO (q, (3 / 4 : ℝ) * ε⁻¹)) ∧
          (∀ p : e8, ((C.b9 b).dD (T p)).1 = p.1) ∧
          ∃ r : ℝ, 0 < r ∧ ∀ p : e8, |p.2| < r →
            (C.b9 b).dD (T p) =
              (p.1, (3 / 4 : ℝ) * ε⁻¹ - p.2) := by
  intro M _ _ _ _ _ _ _ g ε C hε b hshape
  let N : ℕ → d9 g := fun n => (C.b9 (b - (n : ℤ))).reversed
  have hN0 : N 0 = (C.b9 b).reversed := by simp only [N, Int.natCast_zero, sub_zero]
  have aaD (n : ℕ) : b - (n : ℤ) ∈ C.shape.active := by
    rw [hshape]
    change b - (n : ℤ) ≤ b
    omega
  have hb : b ∈ C.shape.active := by simpa only [Int.natCast_zero, sub_zero] using aaD 0
  have heN (n : ℕ) : (N n).epsilon = ε := C.aaX _ (aaD n)
  have aqp : 0 < ε := heN 0 ▸ (N 0).epsilon_pos
  have hi := inv_pos.mpr aqp
  have aY0 (n : ℕ) : (N n).epsilon ≤ 1 / 200 := by
    rw [heN]
    exact hε
  have hnext (n : ℕ) : b - ((n + 1 : ℕ) : ℤ) + 1 = b - (n : ℤ) := by omega
  have cIU (n : ℕ) : (N (n + 1)).region (-(N (n + 1)).epsilon⁻¹)
      (-(N (n + 1)).epsilon⁻¹ / 2) ⊆ (N n).carrier := by
    rw [heN]
    have h := (C.aBY _ (aaD (n + 1))
      ((hnext n).symm ▸ aaD n)).1
    rw [hnext n] at h
    simpa only [N, d9.b1u, d9.bkQ,
      neg_div, neg_neg] using h
  have edh (n : ℕ) : (N n).carrier ∩ (N (n + 1)).carrier ⊆
      (N n).region (-(N n).epsilon⁻¹ / 2) (N n).epsilon⁻¹ ∩
        (N (n + 1)).region (-(N (n + 1)).epsilon⁻¹) ((N (n + 1)).epsilon⁻¹ / 2) := by
    rw [heN n, heN (n + 1)]
    simp only [N, d9.b1u, d9.bkQ, neg_div, neg_neg]
    intro x hx
    have h := C.aGi _ (aaD (n + 1))
      ((hnext n).symm ▸ aaD n)
    rw [hnext n] at h
    simpa only [neg_div, mem_inter_iff] using (h ⟨hx.2, hx.1⟩).symm
  have dFE (n : ℕ) : Disjoint (N (n + 1)).carrier
      ((N 0).region (-(N 0).epsilon⁻¹) (-(7 / 8 : ℝ) * (N 0).epsilon⁻¹)) := by
    have h := ycn C hε
      (b - ((n + 1 : ℕ) : ℤ)) (aaD (n + 1)) b hb (by omega)
    rw [heN 0, hN0]
    simp only [N, d9.b1u, d9.bkQ, neg_neg, neg_mul]
    apply h.mono_right
    intro x hx
    exact ⟨hx.1, (show ε⁻¹ / 2 < (7 / 8 : ℝ) * ε⁻¹ by linarith).trans hx.2.1, hx.2.2⟩
  obtain ⟨F, T, E, htail, kH, alI, hE, _, hF0, hzero, fZR, r, hr, fZS⟩ :=
    d9.pWs N aY0 cIU edh dFE
  have fZT : (⨆ n, (N n).aeb) = C.aeA := by
    apply SetLike.coe_injective
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Opens.mem_iSup.mp hx
      exact mem_iUnion.mpr ⟨⟨b - (n : ℤ), aaD n⟩, hn⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hib : i.1 ≤ b := by simpa only [hshape, ae6.active, mem_Iic] using i.2
      have hieq : b - ((b - i.1).toNat : ℤ) = i.1 := by omega
      apply Opens.mem_iSup.mpr
      refine ⟨(b - i.1).toNat, ?_⟩
      change x ∈ (C.b9 (b - ((b - i.1).toNat : ℤ))).carrier
      rwa [hieq]
  have hUnion : (⨆ n, d9.bpc N n) = C.aeA :=
    (d9.jXz N).trans fZT
  have hconnected : IsConnected (⋃ n, (d9.bpc N n : Set M)) := by
    rw [← Opens.coe_iSup, hUnion]
    exact C.exT
  obtain ⟨D, ca0⟩ := d9.jXA N heN
    (d9.bpc N) (d9.jXB N) hconnected
    F T E htail (fun n p => by simpa only [heN n] using kH n p)
    (fun n => by simpa only [heN n, heN (n + 1)] using edh n) alI hE
  have asP : range (fun q : aZ => (D (q, 0) : M)) =
      range (fun q : aZ => (C.b9 b).cO (q, (3 / 4 : ℝ) * ε⁻¹)) := by
    rw [show (fun q : aZ => (D (q, 0) : M)) =
      (fun q => (F 0 (q, 0) : M)) from funext (fun q => ca0 (q, 0) le_rfl), hzero]
    rw [heN 0, hN0]
    simp only [d9.eQj, neg_mul, neg_neg]
  have hout : ∃ (D : Diffeomorph CylModel (𝓡 3) e8
      ↥(⨆ n, d9.bpc N n) ∞)
      (T : Diffeomorph CylModel (𝓡 3) e8 (N 0).aeb ∞),
      (∀ p : e8, p.2 ≤ 0 → (D p : M) = T p) ∧
      (∀ p : e8,
        ((C.b9 b).dD (T p)).2 < (3 / 4 : ℝ) * ε⁻¹ ↔ 0 < p.2) ∧
      range (fun q : aZ => (D (q, 0) : M)) =
        range (fun q : aZ => (C.b9 b).cO (q, (3 / 4 : ℝ) * ε⁻¹)) ∧
      (∀ p : e8, ((C.b9 b).dD (T p)).1 = p.1) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ p : e8, |p.2| < r →
        (C.b9 b).dD (T p) = (p.1, (3 / 4 : ℝ) * ε⁻¹ - p.2) := by
    refine ⟨D, T 0, fun p hp => (ca0 p hp).trans (hF0 p), ?_, asP, ?_, r, hr, ?_⟩
    · intro p
      have h := kH 0 p
      rw [heN 0] at h
      have yQ (x : M) : ((N 0).dD x).2 =
          -((C.b9 b).dD x).2 := by
        rw [hN0, d9.bL8]
      rw [yQ] at h
      have hequiv : ((C.b9 b).dD (T 0 p)).2 < (3 / 4 : ℝ) * ε⁻¹ ↔
          -(3 / 4 : ℝ) * ε⁻¹ < -((C.b9 b).dD (T 0 p)).2 := by
        constructor <;> intro ht <;> linarith
      exact hequiv.trans h
    · intro p
      have h := fZR p
      simpa only [hN0, d9.bL8] using h
    · intro p hp
      have h := fZS p hp
      rw [heN 0] at h
      simp only [hN0, d9.bL8] at h
      apply Prod.ext
      · simpa only using congrArg Prod.fst h
      · have hs := congrArg Prod.snd h
        change -((C.b9 b).dD (T 0 p)).2 =
          -(3 / 4 : ℝ) * ε⁻¹ + p.2 at hs
        change ((C.b9 b).dD (T 0 p)).2 = (3 / 4 : ℝ) * ε⁻¹ - p.2
        linarith
  have o7 : (N 0).aeb = (C.b9 b).aeb := by rw [hN0]; rfl
  rw [o7] at hout
  exact hUnion ▸ hout
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem pWq :
    ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ 1 / 200 → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        ∀ a : ℤ, C.shape = .forward a →
        ∃ (D : Diffeomorph CylModel (𝓡 3) e8 C.aeA ∞) (r : ℝ),
          0 < r ∧
          (∀ p : e8, |p.2| < r →
            (D p : M) = (C.b9 a).cO p) ∧
          (fun p : e8 => (D p : M)) '' {p | p.2 ≤ 0} =
            {x | x ∈ (C.b9 a).carrier ∧ ((C.b9 a).dD x).2 ≤ 0} := by
  intro M _ _ _ _ _ _ _ g ε C hε hsep a hshape
  obtain ⟨D, T, alI, _, _, hfst, r₀, hr₀, axC⟩ :=
    yco C hε hsep a hshape
  have ha : a ∈ C.shape.active := by
    rw [hshape]
    change a ≤ a
    exact le_rfl
  have hepsilon := C.aaX a ha
  have hi : 0 < ε⁻¹ := inv_pos.mpr (hepsilon ▸ (C.b9 a).epsilon_pos)
  have j8 : -(3 / 4 : ℝ) * ε⁻¹ ∈ Ioo (-(C.b9 a).epsilon⁻¹) 0 := by
    rw [hepsilon]
    constructor <;> linarith
  have hNU : (C.b9 a).carrier ⊆ C.aeA := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, hx⟩
  exact (C.b9 a).jXC C.aeA hNU
    D T (-(3 / 4 : ℝ) * ε⁻¹) j8 alI hfst r₀ hr₀ axC
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem xRy
    (P : c2Y.{u}) :
    fnM.{u} := by
  obtain ⟨l2I, pOU, pOV, cGh⟩ := M32.xRz P
  obtain ⟨pOW, xRA, _hDownSmall, l2J⟩ :=
    M32.xRB.{u}
  refine {
    gIL := P
    gIM := ⟨l2I, pOU, pOV, ?_⟩
    pOL := ?_
    selection := ?_ }
  · intro epsilon hepsilon cQ r₀ C a1Z rho delta
      hr₀ hC dUL jD iys hdelta A hA
    obtain ⟨h, hh, ju⟩ := cGh epsilon hepsilon cQ
      r₀ C a1Z rho delta hr₀ hC dUL jD iys hdelta A hA
    exact ⟨h, hh, ju.1, ju.2⟩
  · let pOX := min l2I (pOW / anJ)
    have xRC : 0 < pOX :=
      lt_min pOU (div_pos xRA cf6)
    refine ⟨pOX, xRC, (min_le_left _ _).trans pOV, ?_⟩
    intro epsilon C a1Z hepsilon cQ hC dUL A hA
    have xRD : epsilon ≤ l2I := cQ.trans (min_le_left _ _)
    have xRE : anJ * epsilon ≤ pOW :=
      (le_div_iff₀' cf6).mp (cQ.trans (min_le_right _ _))
    apply l2J epsilon C a1Z xRE hC
    intro r₀ rho delta hr₀ jD iys hdelta
    exact cGh epsilon hepsilon xRD r₀ C a1Z rho delta
      hr₀ hC dUL jD iys hdelta A hA
  · intro L31 M _ _ _ _ _ _ _ _ F T H A cQ _hA
    obtain ⟨Q⟩ := (Classical.choose_spec (L31.limit A)).2.2 H cQ
    exact ⟨{ limit := Q }⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aho
theorem x46
    (g9 : kD.{u}) {κ : ℝ} (hκ : 4 < κ)
    (aed : 32 + 6 * (2000000000004 : ℝ) ^ 2 < κ ^ 2) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qd M] [Qi M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ}
        (H : zX F T M), H.epsilon ≤ ε₀ →
        ∀ {A : Set (H.aej g9)}, Qh A →
        ∀ x₀ : H.aej g9, 0 < (H.agV g9).aF x₀ →
      ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
        ∀ C : nJ (F.metric t), C.epsilon = H.epsilon →
          C.aan ≤ H.constant → C.connection = F.connection t →
          H.reference.inverse t ht '' C.carrier ⊆ Subtype.val '' A →
          H.reference.forward t ht x₀ ∈ C.core →
          ∃ N : nJ (H.awp g9),
            N.epsilon = κ * H.epsilon ∧ N.aan ≤ 2 * H.constant ∧
            N.connection = H.agV g9 ∧ x₀ ∈ N.core := by
  obtain ⟨ε₁, hε₁, _, cuB⟩ :=
    x4s.{u}
  obtain ⟨ε₂, hε₂, _, fq⟩ :=
    nJ.x4E.{u}
  obtain ⟨ε₃, hε₃, _, dq1⟩ :=
    x44.{u}
  have izI : 0 < κ := by linarith
  let ε₀ := min (min ε₁ ε₂) (min ε₃ (min (1 / 10000000000000) (1 / (200 * κ))))
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε₁ hε₂)
    (lt_min hε₃ (lt_min (by norm_num) (by positivity)))
  have fgu : ε₀ ≤ 1 / 10000000000000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨ε₀, hε₀, by linarith, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H hε A hA x₀ hx₀
  have he₁ : H.epsilon ≤ ε₁ := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have he₂ : H.epsilon ≤ ε₂ := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have he₃ : H.epsilon ≤ ε₃ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have aZV := hε.trans fgu
  have heκ : H.epsilon ≤ 1 / (200 * κ) :=
    hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let δ := κ * H.epsilon
  have hδ : 0 < δ := mul_pos izI H.epsilon_pos
  have aqC : δ ≤ 1 / 200 := by
    have := (le_div_iff₀ (by positivity : 0 < 200 * κ)).mp heκ
    dsimp [δ]
    nlinarith
  have hεδ : 2 * H.epsilon ≤ δ := by dsimp [δ]; nlinarith [H.epsilon_pos]
  have nQ : (32 + 6 * (2000000000004 : ℝ) ^ 2) * H.epsilon ^ 2 < δ ^ 2 := by
    simpa only [δ, mul_pow] using mul_lt_mul_of_pos_right aed (sq_pos_of_pos H.epsilon_pos)
  obtain ⟨l, u, hl, hu, hscalar⟩ :=
    H.x48 g9 hA x₀ hx₀
  obtain ⟨s, _, hsT, x49⟩ :=
    H.x5a g9 hA H.epsilon_pos
      (by linarith) hεδ (by linarith) hl hu x₀
  filter_upwards [hscalar, dq1 H g9 hA x₀ hx₀,
    Ioo_mem_nhdsLT hsT,
    H.x5b g9 hA H.epsilon_pos aZV
      hεδ (by linarith) hl hu nQ] with t hscalar bBU pTt ach
  intro ht C hCe hCC hCD w7 aj8
  have ddW : H.reference.inverse t ht '' C.carrier ⊆ H.reference.anV := by
    rintro y hy
    obtain ⟨z, _, rfl⟩ := w7 hy
    exact z.property
  have pTu : MapsTo (H.reference.inverse t ht) C.j9.carrier
      H.reference.anV := fun y hy =>
    ddW (mem_image_of_mem _ (C.aoh hy))
  let E := H.fod g9 ht C.j9 x₀ pTu
  have hEe : E.epsilon = H.epsilon := C.afa.trans hCe
  have hEA : E.carrier ⊆ A := H.dq0 g9 t ht _
    ((image_mono C.aoh).trans w7)
  obtain ⟨hEl, hEu⟩ := hscalar ht C hCC hCD w7 aj8 C.j9 C.aoh
  have hEq := H.pTv g9 ht C.j9 x₀ pTu
  let r := δ⁻¹
  let L := C.epsilon⁻¹
  have hr : 0 < r := inv_pos.mpr hδ
  have etV : 200 ≤ r := by
    have := one_div_le_one_div_of_le hδ aqC
    norm_num only [one_div_one_div, div_inv_eq_mul, mul_one, one_div] at this
    exact this
  have hL : L = κ * r := by
    dsimp [L, r, δ]
    rw [hCe, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ izI.ne', mul_one]
  let b := -L + 2 * r
  let d := -L + r / 2
  let shift := -L + r
  have hb : -L < b := by dsimp [b]; linarith
  have dn7 : b < -L / 2 := by
    have := mul_lt_mul_of_pos_right hκ hr
    dsimp [b]
    rw [← hL] at this
    linarith
  have hbL : b < L := by have : 0 < L := hL ▸ mul_pos izI hr; linarith
  have hd : -L < d := by dsimp [d]; linarith
  have hsub : MapsTo (fun z : ℝ => z + shift)
      (Ioo (-δ⁻¹) δ⁻¹) (Ioo (-H.epsilon⁻¹) H.epsilon⁻¹) := by
    intro z hz
    change -r < z ∧ z < r at hz
    have hLe : L = H.epsilon⁻¹ := by dsimp [L]; rw [hCe]
    rw [← hLe]
    dsimp [shift, b] at *
    constructor <;> linarith
  obtain ⟨N, hNe, hND, _, _, hNU, x5c⟩ :=
    ach E hEe hEA (by simpa only [E, hEq] using hEl)
      (by simpa only [E, hEq] using hEu) shift
      (Classical.arbitrary aZ) hsub
  have lrW : N.carrier = H.aWF g9 t ht
      (C.j9.region (-L) b) := by
    rw [hNU]
    have hleft : -δ⁻¹ + shift = -L := by dsimp [shift, r]; ring
    have hright : δ⁻¹ + shift = b := by dsimp [shift, b, r]; ring
    rw [hleft, hright]
    rfl
  have cIU : N.region (-δ⁻¹) (-δ⁻¹ / 2) =
      H.aWF g9 t ht (C.j9.region (-L) d) := by
    rw [x5c _ _ le_rfl (by dsimp [r] at hr; linarith)]
    have hleft : -δ⁻¹ + shift = -L := by dsimp [shift, r]; ring
    have hright : -δ⁻¹ / 2 + shift = d := by dsimp [shift, d, r]; ring
    rw [hleft, hright]
    rfl
  obtain ⟨hBl, hBu⟩ := hscalar ht C hCC hCD w7 aj8 C.tZ C.aEz
  obtain ⟨B, hBe, hBD, _, _, _, _, cBq, hBU, _⟩ :=
    x49 t ht pTt.1.le C.tZ
      (C.aA0.trans hCe)
      ((image_mono C.aEz).trans w7) hBl hBu
  obtain ⟨topology⟩ := cuB H g9 ht C (hCe ▸ he₁) ddW x₀ aj8 b d hb hbL hd
  rw [← lrW, ← cIU] at topology
  obtain ⟨quantitative⟩ := bBU ht C (hCe ▸ he₃) hCC hCD w7 aj8 b
    (by dsimp [b]; linarith) hbL
  have hBsub := fq C (hCe ▸ he₂) b r hb dn7 hr (by
    have := Real.pi_lt_four
    change r < 0.9 * (L + b) - 5 * Real.pi
    dsimp [b]
    linarith)
  obtain ⟨K, hKe, hKC, hKD, _, ebZ, _⟩ := x4X
    (H.awp g9) (H.agV g9) aqC
    (by positivity [H.an2]) C.aqJ C.puncture _ _ _ _ N B hNe hBe hND hBD
    (by rw [hBU]; exact preimage_mono hBsub)
    (by rw [cBq, ← C.ar5]) topology quantitative
  exact ⟨K, hKe, hKC.le, hKD, ebZ.symm ▸ aj8⟩
theorem x5d
    (g9 : kD.{u}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qd M] [Qi M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ}
        (H : zX F T M), H.epsilon ≤ ε₀ →
        ∀ {A : Set (H.aej g9)}, Qh A →
        ∀ x₀ : H.aej g9, 0 < (H.agV g9).aF x₀ →
      ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
        ∀ C : nJ (F.metric t), C.epsilon = H.epsilon →
          C.aan ≤ H.constant → C.connection = F.connection t →
          H.reference.inverse t ht '' C.carrier ⊆ Subtype.val '' A →
          H.reference.forward t ht x₀ ∈ C.core →
          ∃ N : nJ (H.awp g9),
            N.epsilon = anJ * H.epsilon ∧
            N.aan ≤ 2 * H.constant ∧
            N.connection = H.agV g9 ∧ x₀ ∈ N.core :=
  x46 g9
    xRt xRu
end PoincareMT.aho
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aho
theorem x58
    (g9 : kD.{u}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qd M] [Qi M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ}
        (H : zX F T M), H.epsilon ≤ ε₀ →
        ∀ (hΩ : H.reference.anV.Nonempty) (x : H.aej g9),
          0 < (H.agV g9).aF x →
          (∀ s : ℝ, s < T → ∃ t : ℝ, ∃ ht : t ∈ Ioo H.reference.kQ T,
            s < t ∧ ∃ N : zS F t H.epsilon,
              N.center = H.reference.forward t ⟨ht.1.le, ht.2⟩ x) →
          ∃ N : zS (H.bA6 g9 hΩ).extended T (2 * H.epsilon),
            N.center = (H.aQH g9).symm x := by
  obtain ⟨εC, hεC, fhC, w7⟩ := pSH.{u}
  obtain ⟨εS, hεS, _, hscalar⟩ := x51 g9
  refine ⟨min εC εS, lt_min hεC hεS, (min_le_left _ _).trans fhC, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H hε hΩ x hQ aHH
  have pTP : H.epsilon ≤ εC := hε.trans (min_le_left _ _)
  have x59 : H.epsilon ≤ εS := hε.trans (min_le_right _ _)
  obtain ⟨A, hA, b0A, sA, hsA, l5V, w7⟩ := w7 H g9 pTP x x.property
  let AΩ : Set (H.aej g9) := Subtype.val ⁻¹' A
  have hAΩ : Qh AΩ := by
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' hA
    intro y hy
    exact ⟨⟨y, b0A hy⟩, rfl⟩
  obtain ⟨sJ, hsJ, izJ, mK⟩ := H.x5f
    g9 hΩ (pTP.trans fhC) x hQ hAΩ
  obtain ⟨_, sS, hsS, jWU, hmono⟩ := hscalar H x59 x hQ aHH
  obtain ⟨t, ht, aIB, N, hcenter⟩ :=
    aHH (max sA (max sJ sS)) (max_lt l5V (max_lt izJ jWU))
  have fRk : sA < t := (le_max_left _ _).trans_lt aIB
  have x6a : sJ < t := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt aIB)
  have x6b : sS < t := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt aIB)
  have ae0 := (w7 t ⟨ht.1.le, ht.2⟩ fRk.le).1 N hcenter
  have hNA : H.reference.inverse t ⟨ht.1.le, ht.2⟩ '' N.carrier ⊆ Subtype.val '' AΩ := by
    intro y hy
    have hyA := ae0 (subset_closure hy)
    exact ⟨⟨y, b0A hyA⟩, hyA, rfl⟩
  have pTQ : MapsTo (H.reference.inverse t ⟨ht.1.le, ht.2⟩)
      N.carrier H.reference.anV :=
    fun _ hy => b0A (ae0 (subset_closure (mem_image_of_mem _ hy)))
  have hR : (F.connection t).aF N.center <
      (H.agV g9).aF x := by
    have heq : (F.connection t).aF N.center =
        ((H.am8 g9).connection t).aF x := by
      rw [H.dVb g9 ht.2.ne, hcenter]
      exact H.reference.aBH t ⟨ht.1.le, ht.2⟩ x
    rw [heq, ← H.ec6 g9 x]
    exact hmono ⟨x6b, ht.2.le⟩ ⟨jWU, le_rfl⟩ ht.2
  have lZ := mK t ht x6a N hcenter hNA hR
  exact ⟨H.pTR g9 hΩ ht N x hcenter hR
      (show H.epsilon ≤ 2 * H.epsilon by linarith [H.epsilon_pos]) pTQ lZ,
    H.x6c g9 hΩ ht N x hcenter hR _ pTQ lZ⟩
theorem x6d
    (g9 : kD.{u}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qd M] [Qi M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ}
        (H : zX F T M), H.epsilon ≤ ε₀ →
        ∀ (hΩ : H.reference.anV.Nonempty) (x : H.aej g9),
          0 < (H.agV g9).aF x →
          (∀ s : ℝ, s < T → ∃ t : ℝ, ∃ ht : t ∈ Ioo H.reference.kQ T,
            s < t ∧ ∃ N : zS F t H.epsilon,
              N.center = H.reference.forward t ⟨ht.1.le, ht.2⟩ x) →
          ∃ N : zS (H.bA6 g9 hΩ).extended T
              (anJ * H.epsilon),
            N.center = (H.aQH g9).symm x := by
  obtain ⟨ε₀, hε₀, cQ, ach⟩ :=
    x58 g9
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H hε hΩ x hpos aHH
  obtain ⟨N, hcenter⟩ := ach H hε hΩ x hpos aHH
  exact ⟨N.ba1
    (mul_le_mul_of_nonneg_right gIN H.epsilon_pos.le), hcenter⟩
end PoincareMT.aho
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem pdu :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 10000 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C D : nJ g), C.epsilon ≤ ε₀ → D.epsilon = C.epsilon →
        ∀ (H : avV g) (T : aaz g C.epsilon),
          C.boW H T → ∀ b : ℤ, T.shape = .finite 0 b →
          Disjoint D.vQ C.carrier →
          (frontier (C.carrier ∪ (T.aeA : Set M)) ∩ D.core).Nonempty →
          C.carrier ∪ (T.aeA : Set M) ∪ D.carrier =
              connectedComponent C.tZ.center ∧
            Qh (C.carrier ∪ (T.aeA : Set M) ∪ D.carrier) := by
  obtain ⟨ε₁, hε₁, cQ, aeF⟩ := adsv.{u}
  obtain ⟨ε₂, hε₂, -, lZ⟩ := adsN.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C D hε hDC H T hT b hshape hdis kS
  obtain ⟨e, fq, o7, bcj⟩ :=
    aeF C D (hε.trans (min_le_left _ _)) hDC H T hT b hshape hdis kS
  exact lZ C (hε.trans (min_le_right _ _)) H T hT b hshape D e
    fq o7 bcj
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.baL
theorem qGx :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {X : Set M},
        ∀ {C : nJ g} {T : auu g X} {side : Bool},
          baL C T side → C.epsilon ≤ ε₀ →
          let U : Opens M := ⟨C.carrier, C.rO⟩
          let V : Opens M := ⟨T.carrier, T.rO⟩
          ∃ s ∈ Ioo 0 C.epsilon⁻¹,
            ∃ D : Diffeomorph (𝓡 3) (𝓡 3) U (↥(U ⊔ V)) ∞,
              (∀ x : U,
                (x : M) ∈ C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) s) →
                  (D x : M) = x) ∧
              ∀ x : U, (x : M) ∈ C.vQ → (D x : M) = x := by
  obtain ⟨ε₀, hε₀, cQ, aQu⟩ := adsS.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g X C T side A hC
  let U : Opens M := ⟨C.carrier, C.rO⟩
  let V : Opens M := ⟨T.carrier, T.rO⟩
  let W := U ⊓ V
  obtain ⟨s, hs, δ, hδ, hlo, hhi, htail, r, hr, hrδ, F, G, aos, axV,
      hK, hKC, lP, cW, abY, e6G, ntc, csS,
      q4M, b4Q⟩ := aQu A hC
  let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) s)
  have mDB : frontier K = range (fun q : aZ => (F (q, 0) : M)) := by
    rw [cW]
    congr 1
    funext q
    simpa only [add_zero] using (aos (q, 0) (by simpa using hr)).symm
  obtain ⟨D, hDK, _⟩ := Poincare.adsR
    U W V hK.isClosed hKC inter_subset_left inter_subset_right abY
    F G csS b4Q mDB hr
    (fun p hp => (aos p hp).trans (axV p hp).symm)
  exact ⟨s, hs, D, hDK, fun x hx => hDK x (Or.inl hx)⟩
end PoincareMT.baL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace M25
def qmY : Prop :=
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qe (Qc ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qd M] [Qi M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : avV g), H.epsilon ≤ oB →
      (∀ x ∈ H.X, ∃ N ∈ H.vP, N.center = x) →
      (∃ N ∈ H.vP, N.center ∈ H.X ∧ N.bAz) →
      Nonempty (cIv g H)
def qmZ : Prop :=
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qe (Qc ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qd M] [Qi M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : avV g), H.epsilon ≤ oB →
      ∀ (x : M), x ∈ H.X →
      (∃ C0 ∈ H.caps, x ∈ C0.core ∧
        (∀ C1 ∈ H.caps,
          ¬ (C0.carrier \ C0.j9.region (H.epsilon⁻¹ / 2) H.epsilon⁻¹ ⊆
            C1.core)) ∧
        ∃ (b : ℤ) (D : aaz g C0.epsilon),
          0 ≤ b ∧ D.shape = ae6.finite 0 b ∧
          D.axq = insert C0.j9 H.vP ∧ D.b9 0 = C0.j9 ∧
          (∀ i ∈ D.shape.active, (D.b9 i).IsSeparating) ∧
          (∀ i ∈ D.shape.active, 0 < i →
            (D.b9 i).center ∈ H.X \ C0.carrier) ∧
          (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
            closure ((D.b9 i).region (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹) ⊆
                (D.b9 (i + 1)).carrier ∧
              closure ((D.b9 (i + 1)).region
                  (-C0.epsilon⁻¹) (-C0.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier) ∧
          (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
            (D.b9 (i + 1)).center ∈ closure ((D.b9 i).region 0 C0.epsilon⁻¹) ∧
              (D.b9 (i + 1)).center ∉ (D.b9 i).carrier) ∧
          ∃ K : aKh g,
            K.cap = C0 ∧ K.iG.epsilon = H.epsilon ∧ HEq K.iG.chain D ∧
            K.iG.carrier = (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∧
            K.carrier = C0.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∧
            ∃ C1 ∈ H.caps, ∃ y ∈ H.X,
              y ∈ C1.core ∧ y ∉ K.carrier ∧
              y ∈ closure ((D.b9 b).region 0 C0.epsilon⁻¹) ∧
              (K.carrier ∩ C1.aa4).Nonempty) →
      Nonempty (cIv g H)
end M25
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem axp.ac75 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      ∀ (C : aaz g H.epsilon),
      ∀ a b : ℤ, C.shape = ae6.finite a b →
        (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
          ((C.b9 (i + 1)).center ∈
                closure ((C.b9 i).region 0 H.epsilon⁻¹) ∧
              (C.b9 (i + 1)).center ∉ (C.b9 i).carrier) ∨
            ((C.b9 i).center ∈
                closure ((C.b9 (i + 1)).region (-H.epsilon⁻¹) 0) ∧
              (C.b9 i).center ∉ (C.b9 (i + 1)).carrier)) →
        let L := H.epsilon⁻¹
        let A := C.b9 a
        let B := C.b9 b
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        ∀ (R : d9 g), R.epsilon = H.epsilon →
          R.center ∈ closure (A.region (-L) 0) → R.center ∉ U →
          (∀ t ∈ Ioo (0 : ℝ) L,
            ¬ Disjoint R.carrier (B.region t L)) →
          ∀ (P : d9 g), P ∈ H.vP →
            P.center ∈ H.X ∩ B.region (4 * L / 5) L →
            ∃ (Q : d9 g) (F : bW5 g H.X),
              (Q = P ∨ Q = P.reverse) ∧ F.epsilon = H.epsilon ∧
                F.carrier = (U ∪ R.carrier) ∪ Q.carrier := by
  obtain ⟨er, hrpos, eLs, reflect⟩ :=
    aaz.ac76.{u}
  obtain ⟨ec, hcpos, _, circle⟩ :=
    axp.nm3.{u}
  refine ⟨min er ec, lt_min hrpos hcpos, (min_le_left _ _).trans eLs, ?_⟩
  intro M _ _ _ _ _ _ g H he C a b hshape hinc
  rcases le_min_iff.mp he with ⟨her, hec⟩
  let L : ℝ := H.epsilon⁻¹
  let A := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  dsimp only
  intro R heR hy hout aqe P hP hz
  obtain ⟨D, cRy, _hsource, ach, hunion⟩ := reflect C hshape her hinc
  have hDa : D.b9 a = B.reverse := by
    have hindex : a + b - a = b := by omega
    simpa only [hindex] using congrFun ach a
  have hDb : D.b9 b = A.reverse := by
    have hindex : a + b - b = a := by omega
    simpa only [hindex] using congrFun ach b
  have hyD : R.center ∈ closure ((D.b9 b).region 0 L) := by
    simpa only [hDb, d9.bFP, neg_zero] using hy
  have ac77 : R.center ∉ ⋃ i ∈ D.shape.active, (D.b9 i).carrier := by
    rw [hunion]
    exact hout
  have ac78 : ∀ t ∈ Ioo (-L) 0,
      ¬ Disjoint R.carrier ((D.b9 a).region (-L) t) := by
    intro t ht
    have hneg : -t ∈ Ioo (0 : ℝ) L := by
      constructor <;> linarith only [ht.1, ht.2]
    simpa only [hDa, d9.bFP, neg_neg] using aqe (-t) hneg
  have hzD : P.center ∈ H.X ∩ (D.b9 a).region (-L) (-(4 * L / 5)) := by
    simpa only [hDa, d9.bFP, neg_neg] using hz
  obtain ⟨Q, F, hQ, heF, o7⟩ :=
    circle H hec D a b cRy R heR hyD ac77 ac78 P hP hzD
  refine ⟨Q, F, hQ, heF, ?_⟩
  rw [hunion] at o7
  exact o7
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem axp.ac7e :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qe (Qc ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qd M] [Qi M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      (∀ P ∈ H.vP, P.bAz) →
      ∀ (N : d9 g), N.epsilon = H.epsilon → N.center ∈ H.X →
      Disjoint H.X
        (N.region (-H.epsilon⁻¹) (-(4 * H.epsilon⁻¹ / 5))) →
      (∃ (D : aaz g H.epsilon) (a b : ℤ),
        D.shape = ae6.finite a b ∧
          H.X ⊆ ⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∨
      (∃ F : bW5 g H.X, F.epsilon = H.epsilon) := by
  obtain ⟨er, hrp, eLs, restart⟩ :=
    axp.ac7f.{u}
  obtain ⟨ef, hfp, _, forward⟩ :=
    axp.ac7g.{u}
  obtain ⟨ec, hcp, _, circle⟩ :=
    axp.nm3.{u}
  refine ⟨min er (min ef ec), by positivity, (min_le_left _ _).trans eLs, ?_⟩
  intro M _ _ _ _ _ _ g H he hnon N heN hNX kO
  classical
  rcases le_min_iff.mp he with ⟨her, he⟩
  rcases le_min_iff.mp he with ⟨hef, hec⟩
  have singleton (A : d9 g) (epsilon : ℝ) (heA : A.epsilon = epsilon)
      (hcov : H.X ⊆ A.carrier) :
      ∃ (D : aaz g epsilon) (a b : ℤ),
        D.shape = ae6.finite a b ∧
          H.X ⊆ ⋃ i ∈ D.shape.active, (D.b9 i).carrier := by
    subst epsilon
    refine ⟨A.ac7h, 0, 0, rfl, ?_⟩
    intro x hx
    exact mem_iUnion₂.mpr ⟨0, ⟨le_rfl, le_rfl⟩, hcov hx⟩
  by_cases cf0 : H.X ⊆ N.carrier
  · exact Or.inl (singleton N H.epsilon heN cf0)
  obtain ⟨P, Q, hP, hQP, heQ, hQX, auI, _hretain, csR⟩ :=
    restart H her N heN hNX cf0 kO
  rcases csR with ac7i | ⟨S, hS, ac7j⟩
  · exact Or.inl (singleton Q H.epsilon heQ ac7i)
  have ac7k : Q.bAz := by
    rcases hQP with hQP | hQP
    · rw [hQP]
      exact hnon P hP
    · rw [hQP]
      change P.bAz
      exact hnon P hP
  have aeG : ∃ A ∈ H.vP, Q.btt A := by
    refine ⟨P, hP, ?_⟩
    rcases hQP with hQP | hQP
    · rw [hQP]
      try exact P.rOV
    · rw [hQP]
      refine ⟨rfl, rfl, rfl, rfl, rfl, -1, Or.inr rfl, ?_⟩
      intro z _
      change P.cO (z.1, -z.2) = P.cO (z.1, -1 * z.2)
      rw [neg_one_mul]
  obtain ⟨b, D, _hb, hshape, _hsource, hstart, _hcenters,
    _hquarters, _hhistory, hfinal⟩ :=
    forward H hef Q aeG heQ hQX ac7k auI
  rcases hfinal with hcov | ⟨R, _hR, heR, _hRX, cW, hout, aqe⟩
  · exact Or.inl ⟨D, 0, b, hshape, hcov⟩
  obtain ⟨_Q', F, _hQ'S, ac7l, _hFcarrier⟩ :=
    circle H hec D 0 b hshape R heR cW hout
      (by simpa only [hstart] using aqe) S hS
      (by simpa only [hstart] using ac7j)
  exact Or.inr ⟨F, ac7l⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem pRH :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qi M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        ∃ D : Diffeomorph CylModel (𝓡 3) e8 C.aeA ∞,
        ∃ j ∈ C.shape.active, ∃ c ∈ Ioo (-ε⁻¹) ε⁻¹,
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => (C.b9 j).cO (q, c)) := by
  obtain ⟨ε₁, hε₁, cQ, hfinite⟩ := lE9.{u}
  obtain ⟨ε₂, hε₂, _, yI⟩ := rWY.{u}
  obtain ⟨ε₃, hε₃, _, aEm⟩ := rWZ.{u}
  obtain ⟨ε₄, hε₄, _, hbi⟩ := aduY.{u}
  refine ⟨min ε₁ (min ε₂ (min ε₃ ε₄)), lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄)),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε hsep
  have hb : ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ := by
    simpa only [le_min_iff] using hε
  have hεpos : 0 < ε := by
    obtain ⟨i, hi⟩ := C.aBj
    exact C.aaX i hi ▸ (C.b9 i).epsilon_pos
  have hzero : (0 : ℝ) ∈ Ioo (-ε⁻¹) ε⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr hεpos), inv_pos.mpr hεpos⟩
  cases hshape : C.shape with
  | finite a b => simpa only [hshape] using hfinite C hb.1 a b hshape
  | forward a =>
    obtain ⟨D, r, hr, hlocal, _⟩ := yI C hb.2.1 hsep a hshape
    refine ⟨D, a, by change a ≤ a; exact le_rfl, 0, hzero, ?_⟩
    congr 1
    funext q
    exact hlocal (q, 0) (by simpa only [abs_zero] using hr)
  | backward b =>
    obtain ⟨D, r, hr, hlocal, _⟩ := aEm C hb.2.2.1 b hshape
    refine ⟨D, b, by change b ≤ b; exact le_rfl, 0, hzero, ?_⟩
    congr 1
    funext q
    simpa only [neg_zero] using hlocal (q, 0) (by simpa only [abs_zero] using hr)
  | aD7 =>
    obtain ⟨D, asP⟩ := hbi C hb.2.2.2 hsep hshape 0
    exact ⟨D, 0, by trivial, 0, hzero,
      asP.trans (C.b9 0).bkT.symm⟩
end PoincareMT.aaz
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Set
theorem c8.abwg
    {E F : Type*}
    [Qf E] [Qj ℝ E] [FiniteDimensional ℝ E]
    [Qf F] [Qj ℝ F] [FiniteDimensional ℝ F]
    {D Q : Set E} {D' Q' : Set F}
    (hD : c8 (ℝ × ℝ) D Q)
    (hD' : c8 (ℝ × ℝ) D' Q')
    {a b : E} {c d : F} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b)
    (hc : c ∈ Q') (hd : d ∈ Q') (hcd : c ≠ d) :
    ∃ H : Q ≃ₜ Q', H.f8 ∧ (H ⟨a, ha⟩ : F) = c ∧ (H ⟨b, hb⟩ : F) = d := by
  obtain ⟨U, V, hU, hV, hUV, gbo⟩ := hD.b3g ha hb hab
  obtain ⟨W, Z, hW, hZ, hWZ, abwh⟩ := hD'.b3g hc hd hcd
  obtain ⟨p0, hp0, bBu, bvx⟩ := hU.aDH hab
  obtain ⟨p1, hp1, bwh, bGo⟩ := hV.aDH hab
  obtain ⟨q0, hq0, dg6, cEI⟩ := hW.aDH hcd
  obtain ⟨q1, hq1, eC1, dX7⟩ := hZ.aDH hcd
  obtain ⟨G, hG, hleft, _⟩ := PoincareMT.aY.dO.mXo
    gbo abwh p0 p1 q0 q1 hp0 hp1 hq0 hq1 bBu bvx bwh bGo dg6 cEI eC1 dX7
  let H := (Homeomorph.setCongr hUV.symm).trans (G.trans (Homeomorph.setCongr hWZ))
  refine ⟨H, hG.setCongr hUV hWZ, ?_, ?_⟩
  · have heq : (⟨a, hUV.symm.subset ha⟩ : (U ∪ V : Set E)) = ⟨p0 0, Or.inl (p0 0).property⟩ :=
      Subtype.ext bBu.symm
    change (G ⟨a, hUV.symm.subset ha⟩ : F) = c
    rw [heq]
    exact (hleft 0).trans dg6
  · have heq : (⟨b, hUV.symm.subset hb⟩ : (U ∪ V : Set E)) = ⟨p0 1, Or.inl (p0 1).property⟩ :=
      Subtype.ext bvx.symm
    change (G ⟨b, hUV.symm.subset hb⟩ : F) = d
    rw [heq]
    exact (hleft 1).trans cEI
end Set
namespace PoincareMT.aY.dO.Annuli.aqN
open Metric
local notation "V2" => (Fin 2 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
theorem reu : c8 (ℝ × ℝ) Disk Rim :=
  (arl (ι := Fin 2)).blH
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
theorem abvU
    (ends : Bool → V2) (rP : ∀ b, ends b ∈ Rim)
    (hne : ends false ≠ ends true) :
    ∃ H : Rim ≃ₜ Rim, H.f8 ∧
      ∀ b, (H ⟨aEg b (1 / 2), (e3S b (by norm_num)).1⟩ : V2) = ends b := by
  have hmark (b : Bool) : aEg b (1 / 2) ∈ Rim :=
    (e3S b (by norm_num)).1
  have aDj : aEg false (1 / 2) ≠ aEg true (1 / 2) := by
    intro h
    have hc := congrFun h 0
    norm_num [aEg, aht.aAr.sign] at hc
  obtain ⟨H, hH, hfalse, aRU⟩ :=
    reu.abwg
      reu (hmark false) (hmark true) aDj
      (rP false) (rP true) hne
  exact ⟨H, hH, fun b ↦ by cases b <;> assumption⟩
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem aaWS
    {E J : Type*} [Qa E] [T2Space E] [Finite J]
    (A B : J → Set E) (H : ∀ j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ B j)
    (hB : ∀ j, Qh (B j)) (Q : Set E) (hQ : Qh Q)
    (rP : ∀ j (y : B j), (y : E) ∈ Q →
      (0 : ℝ) < ((H j).symm y : E × ℝ).2 ∧ ((H j).symm y : E × ℝ).2 < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ δ ≤ 1/4 ∧ ∀ j (y : B j), (y : E) ∈ Q →
      δ ≤ ((H j).symm y : E × ℝ).2 ∧ ((H j).symm y : E × ℝ).2 ≤ 1-δ := by
  classical
  let height (j : J) (y : B j) : ℝ := ((H j).symm y : E × ℝ).2
  have ju (j : J) : Qm (height j) :=
    continuous_snd.comp (continuous_subtype_val.comp (H j).symm.continuous)
  let V := ⋃ j, height j '' {y : B j | (y : E) ∈ Q}
  have hcV : Qh V := by
    apply isCompact_iUnion
    intro j
    letI : CompactSpace (B j) := isCompact_iff_compactSpace.mp (hB j)
    exact ((hQ.isClosed.preimage continuous_subtype_val).isCompact).image (ju j)
  have hV (t : ℝ) (ht : t ∈ V) : 0 < t ∧ t < 1 := by
    obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp ht
    exact rP j y hy
  let T := V ∪ (fun t : ℝ => 1-t) '' V
  have hcT : Qh T := hcV.union (hcV.image (continuous_const.sub continuous_id))
  have hT (t : ℝ) (ht : t ∈ T) : 0 < t := by
    rcases ht with ht | ⟨u,hu,rfl⟩
    · exact (hV t ht).1
    · linarith [(hV u hu).2]
  by_cases hne : T.Nonempty
  · obtain ⟨a,ha,hmin⟩ := hcT.exists_isLeast hne
    let δ := min (a/2) (1/4 : ℝ)
    have ha0 := hT a ha
    refine ⟨δ,lt_min (by linarith) (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num),
      min_le_right _ _,?_⟩
    intro j y hy
    have hyV : height j y ∈ V := mem_iUnion.mpr ⟨j,y,hy,rfl⟩
    have nW := hmin (Or.inl hyV)
    have tW := hmin (Or.inr ⟨height j y,hyV,rfl⟩)
    have hδ : δ ≤ a/2 := min_le_left _ _
    change δ ≤ height j y ∧ height j y ≤ 1-δ
    constructor <;> linarith
  · refine ⟨1/4,by norm_num,by norm_num,le_rfl,?_⟩
    intro j y hy
    exact (hne ⟨height j y,Or.inl (mem_iUnion.mpr ⟨j,y,hy,rfl⟩)⟩).elim
theorem aaU8
    {E X : Type*} [Qf E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (F : bgl K g S)
    (i₀ i₁ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (hzero : ∀ j y, (H j y : E) ∈ F.cut j.1.1 (i₀ j) ↔ (y : E × ℝ).2 = 0)
    (hone : ∀ j y, (H j y : E) ∈ F.cut j.1.1 (i₁ j) ↔ (y : E × ℝ).2 = 1)
    (Q : Set E) (hQ : Qh Q) (hQS : Disjoint Q (g ⁻¹' S)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ δ ≤ 1/4 ∧ ∀ j (y : F.ball j.1.1 j.1.2), (y : E) ∈ Q →
      δ ≤ ((H j).symm y : E × ℝ).2 ∧ ((H j).symm y : E × ℝ).2 ≤ 1-δ := by
  classical
  letI : Finite (K.acf 4) := K.bwK hK 4
  letI (t : K.acf 4) : Finite (F.asI t) := F.dIw t
  letI : Finite (auL K g S D F.asI F.ball) := by
    unfold auL
    infer_instance
  apply aaWS
    (fun j => F.cut j.1.1 (i₀ j)) (fun j => F.ball j.1.1 j.1.2) H
    (fun j => (F.eCv j.1.1 j.1.2).isCompact) Q hQ
  intro j y hy
  have hyS : g y ∉ S := fun hs => disjoint_left.mp hQS hy hs
  have ht := ((H j).symm y).property.2
  have hnot (i : F.bG4 j.1.1) : (y : E) ∉ F.cut j.1.1 i := by
    intro hi
    exact hyS ((F.e1Y hgi j.1.1
      (F.b3h j.1.1 j.1.2 y.property)).mp (mem_iUnion.mpr ⟨i,hi⟩))
  have h0 : ((H j).symm y : E × ℝ).2 ≠ 0 := by
    intro he
    have hh := (hzero j ((H j).symm y)).mpr he
    exact hnot (i₀ j) (by simpa only [Homeomorph.apply_symm_apply] using hh)
  have h1 : ((H j).symm y : E × ℝ).2 ≠ 1 := by
    intro he
    have hh := (hone j ((H j).symm y)).mpr he
    exact hnot (i₁ j) (by simpa only [Homeomorph.apply_symm_apply] using hh)
  exact ⟨lt_of_le_of_ne ht.1 h0.symm,lt_of_le_of_ne ht.2 h1⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem aaUY
    {E ι : Type*} [Qa E]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (L : C((⋃ i, B i) × I, (⋃ i, B i)))
    (hL : ∀ i (x : B i) (t : I), (L (⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩,t) : E) =
      aU0 (H i) x t)
    (hpair : ∀ i j (x : E) (hi : x ∈ B i) (hj : x ∈ B j),
      cc4 (H i) ⟨x,hi⟩ = cc4 (H j) ⟨x,hj⟩)
    (τ : (⋃ i, as0 (H i)) ≃ₜ (⋃ i, as0 (H i)))
    (bzf : ∀ i (x : A i) (b : Bool),
      (τ (a8m H i x b) : E) = aEG (H i) x (!b))
    (p q : (⋃ i, as0 (H i) : Set E)) (t s : I)
    (heq : bQW H L (p,t) = bQW H L (q,s)) : p = q ∨ p = τ q := by
  obtain ⟨i,⟨⟨a,b⟩,hp⟩⟩ := mem_iUnion.mp p.property
  obtain ⟨j,⟨⟨c,d⟩,hq⟩⟩ := mem_iUnion.mp q.property
  have hp' : p = a8m H i a b := Subtype.ext hp.symm
  have hq' : q = a8m H j c d := Subtype.ext hq.symm
  rw [hp',hq'] at heq ⊢
  have hpoint : (aU0 (H i) (aEG (H i) a b) t : E) =
      aU0 (H j) (aEG (H j) c d) s :=
    (hL i (aEG (H i) a b) t).symm.trans
      ((congrArg Subtype.val heq).trans (hL j (aEG (H j) c d) s))
  have hmem : (aU0 (H i) (aEG (H i) a b) t : E) ∈ B j :=
    hpoint ▸ (aU0 (H j) (aEG (H j) c d) s).property
  have aap : (⟨aU0 (H i) (aEG (H i) a b) t,hmem⟩ : B j) =
      aU0 (H j) (aEG (H j) c d) s := Subtype.ext hpoint
  have he := hpair i j (aU0 (H i) (aEG (H i) a b) t)
    (aU0 (H i) (aEG (H i) a b) t).property hmem
  rw [aap,qYn,qYn,
    qYo,qYo] at he
  have hh : (aEG (H i) a b : E) ∈
      {(aEG (H j) c d : E),(aEG (H j) c (!d) : E)} := he.subset (mem_insert _ _)
  rcases mem_insert_iff.mp hh with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext ((mem_singleton_iff.mp h).trans (bzf j c d).symm))
theorem mM5
    {E ι : Type*} [Qa E]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (L : C((⋃ i, B i) × I, (⋃ i, B i)))
    (hL : ∀ i (x : B i) (t : I), (L (⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩,t) : E) =
      aU0 (H i) x t)
    (hpair : ∀ i j (x : E) (hi : x ∈ B i) (hj : x ∈ B j),
      cc4 (H i) ⟨x,hi⟩ = cc4 (H j) ⟨x,hj⟩)
    (τ : (⋃ i, as0 (H i)) ≃ₜ (⋃ i, as0 (H i)))
    (bzf : ∀ i (x : A i) (b : Bool),
      (τ (a8m H i x b) : E) = aEG (H i) x (!b))
    (z w : (⋃ i, as0 (H i) : Set E) × I) :
    bQW H L z = bQW H L w ↔
      z = w ∨ z = bUN.a0O τ w := by
  rcases z with ⟨p,t⟩
  rcases w with ⟨q,s⟩
  constructor
  · intro h
    rcases aaUY H L hL hpair τ bzf p q t s h with hp | hp
    · subst p
      exact Or.inl (Prod.ext rfl (qYp H L hL q h))
    · subst p
      have ht : unitInterval.symm t = s := qYp H L hL q
        ((qYq H L hL τ bzf q t).symm.trans h)
      have ht' : t = unitInterval.symm s := by
        simpa only [unitInterval.symm_symm] using congrArg unitInterval.symm ht
      exact Or.inr (Prod.ext rfl ht')
  · rintro (h | h)
    · exact congrArg (bQW H L) h
    · rw [h]
      change bQW H L (τ q,unitInterval.symm s) = _
      rw [qYq H L hL τ bzf,unitInterval.symm_symm]
theorem qYr
    {E ι : Type*} [Qa E] [T2Space E] [Finite ι]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (hA : ∀ i, Qh (A i))
    (L : C((⋃ i, B i) × I, (⋃ i, B i)))
    (hL : ∀ i (x : B i) (t : I), (L (⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩,t) : E) =
      aU0 (H i) x t)
    (hpair : ∀ i j (x : E) (hi : x ∈ B i) (hj : x ∈ B j),
      cc4 (H i) ⟨x,hi⟩ = cc4 (H j) ⟨x,hj⟩)
    (τ : (⋃ i, as0 (H i)) ≃ₜ (⋃ i, as0 (H i))) (hτ : Function.Involutive τ)
    (bzf : ∀ i (x : A i) (b : Bool),
      (τ (a8m H i x b) : E) = aEG (H i) x (!b)) :
    ∃ W : bUN.Model τ hτ ≃ₜ (⋃ i, B i : Set E),
      (∀ z, W (bUN.projection τ hτ z) = bQW H L z) ∧
      (∀ p, W (bUN.aCm τ hτ p) = ciS H p) := by
  classical
  let Ends := (⋃ i, as0 (H i) : Set E)
  let : CompactSpace Ends := isCompact_iff_compactSpace.mp
    (isCompact_iUnion (fun i => aaUZ (H i) (hA i)))
  let f := bQW H L
  have eWQ : ∀ z w : Ends × I,
      (bGY.eB1 (bUN.a0O τ)
        (bUN.eai τ hτ)).r z w → f z = f w := by
    intro z w h
    exact (mM5 H L hL hpair τ bzf z w).mpr h
  let φ : bUN.Model τ hτ → (⋃ i, B i : Set E) := Quotient.lift f eWQ
  have hφ : Qm φ := f.continuous.quotient_lift eWQ
  have hinj : Function.Injective φ := by
    intro z w hzw
    obtain ⟨z,rfl⟩ := Quotient.mk_surjective z
    obtain ⟨w,rfl⟩ := Quotient.mk_surjective w
    exact Quotient.sound ((mM5 H L hL hpair τ bzf z w).mp hzw)
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨z,hz⟩ := aaU0 H L hL x
    exact ⟨bUN.projection τ hτ z,hz⟩
  let W := (Equiv.ofBijective φ ⟨hinj,hsurj⟩).toHomeomorphOfContinuousClosed hφ hφ.isClosedMap
  refine ⟨W,fun _ => rfl,?_⟩
  intro p
  obtain ⟨i,⟨⟨a,b⟩,hp⟩⟩ := mem_iUnion.mp p.property
  have hp' : p = a8m H i a b := Subtype.ext hp.symm
  rw [hp']
  apply Subtype.ext
  exact (hL i (aEG (H i) a b) 0).trans
    (congrArg Subtype.val (mIf (H i) (aEG (H i) a b)))
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem aaWk
    {E : Type*} [Qf E] [Qj ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (hH : H.f8)
    (b : Bool) (f : E × ℝ → E)
    (hf : ∀ (a : A) (t : I), f (aEG H a b,t) =
      H ⟨(a,afQ b t),a.property,(afQ b t).property⟩) :
    fF f ((range fun a : A => (aEG H a b : E)) ×ˢ I) := by
  obtain ⟨K,hK,hKs⟩ := qYg H hH b
  obtain ⟨v,hv,atL⟩ := hH.symm
  obtain ⟨u,hu,aw6⟩ := hH
  have hKB : K.space ⊆ B := by
    rintro x hx
    obtain ⟨a,rfl⟩ := hKs.subset hx
    exact (aEG H a b).property
  have hvK : fF v (range fun a : A => (aEG H a b : E)) :=
    hKs ▸ hv.restrict K hK hKB
  obtain ⟨_,_,_,_,_,_,⟨_,⟨J,hJ,hJs,_⟩,_⟩,_⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  have hid : fF (id : ℝ → ℝ) I :=
    ⟨J,hJ,hJs,J.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  let first : (E × ℝ) × ℝ →ᴬ[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.comp
      (ContinuousLinearMap.fst ℝ (E × ℝ) ℝ).toContinuousAffineMap
  let time : (E × ℝ) × ℝ →ᴬ[ℝ] ℝ :=
    if b then ContinuousAffineMap.const ℝ _ 1 -
      (ContinuousLinearMap.snd ℝ (E × ℝ) ℝ).toContinuousAffineMap
    else (ContinuousLinearMap.snd ℝ (E × ℝ) ℝ).toContinuousAffineMap
  let step := first.prod time
  have hstep : fF (step ∘ Prod.map v id)
      ((range fun a : A => (aEG H a b : E)) ×ˢ I) :=
    (hvK.prodMap hid).postcomp step
  have hvalue (a : A) (t : I) :
      (step ∘ Prod.map v id) (aEG H a b,t) = ((a : E),(afQ b t : ℝ)) := by
    have hvp : v (aEG H a b) = ((a : E),if b then (1 : ℝ) else 0) := by
      simpa only [aEG,H.symm_apply_apply] using (atL (aEG H a b)).symm
    cases b <;> simp [Function.comp_def,step,first,time,hvp,afQ,unitInterval.symm]
  have hmap : MapsTo (step ∘ Prod.map v id)
      ((range fun a : A => (aEG H a b : E)) ×ˢ I) (A ×ˢ I) := by
    rintro ⟨x,t⟩ ⟨⟨a,rfl⟩,ht⟩
    rw [hvalue a ⟨t,ht⟩]
    exact ⟨a.property,(afQ b ⟨t,ht⟩).property⟩
  apply (hu.comp hstep hmap).congr
  rintro ⟨x,t⟩ ⟨⟨a,rfl⟩,ht⟩
  change u ((step ∘ Prod.map v id) (aEG H a b,t)) = f (aEG H a b,t)
  rw [hvalue a ⟨t,ht⟩,hf a ⟨t,ht⟩]
  exact (aw6 ⟨(a,afQ b ⟨t,ht⟩),a.property,(afQ b ⟨t,ht⟩).property⟩).symm
theorem aaWl
    {E ι : Type*} [Qf E] [Qj ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {A B : ι → Set E}
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i) (hH : ∀ i, (H i).f8)
    (L : C((⋃ i, B i) × I, (⋃ i, B i)))
    (hL : ∀ i (x : B i) (t : I), (L (⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩,t) : E) =
      aU0 (H i) x t) :
    ∃ f : E × ℝ → E,
      fF f ((⋃ i, as0 (H i)) ×ˢ I) ∧
      ∀ (p : (⋃ i, as0 (H i) : Set E)) (t : I),
        f (p,t) = bQW H L (p,t) := by
  classical
  let f : E × ℝ → E := fun z =>
    if hz : z ∈ (⋃ i, as0 (H i)) ×ˢ I then
      bQW H L (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩) else 0
  have hf (p : (⋃ i, as0 (H i) : Set E)) (t : I) :
      f (p,t) = bQW H L (p,t) := by
    simp only [f,dif_pos (show ((p : E),(t : ℝ)) ∈ (⋃ i, as0 (H i)) ×ˢ I from
      ⟨p.property,t.property⟩)]
  have aiE (z : ι × Bool) : fF f
      ((range fun a : A z.1 => (aEG (H z.1) a z.2 : E)) ×ˢ I) := by
    apply aaWk (H z.1) (hH z.1) z.2 f
    intro a t
    exact (hf (a8m H z.1 a z.2) t).trans
      (fuv H L hL z.1 a z.2 t)
  have hcover : (⋃ z : ι × Bool,
      (range fun a : A z.1 => (aEG (H z.1) a z.2 : E)) ×ˢ I) =
        (⋃ i, as0 (H i)) ×ˢ I := by
    ext ⟨x,t⟩
    simp only [mem_iUnion,mem_prod,mem_range,as0]
    constructor
    · rintro ⟨⟨i,b⟩,⟨a,ha⟩,ht⟩
      exact ⟨⟨i,⟨a,b⟩,ha⟩,ht⟩
    · rintro ⟨⟨i,⟨a,b⟩,ha⟩,ht⟩
      exact ⟨⟨i,b⟩,⟨a,ha⟩,ht⟩
  exact ⟨f,hcover ▸ fF.iUnion aiE,hf⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
universe u
local notation "I" => Icc (0 : ℝ) 1
local notation "V3" => (Fin 3 → ℝ)
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 4000000 in
theorem bgl.aaz3
    {E : Type u} {X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {g : E → X} (hgi : InjOn g K.space) {S : Set X}
    (F : bgl K g S)
    (Q : K.acf 3 → OpenPartialHomeomorph X V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (kO : Disjoint S (g '' K.vertices))
    (arx : ∀ s, a4S (Q s) S g s.1 (A s)) :
    ∃ D : ∀ s : K.acf 3, axw K g S s.1,
    ∃ bad : Set (ConnectedComponents (K.space \ g ⁻¹' S : Set E)),
      bad.Finite ∧ bad.ncard ≤ 4 * Nat.card (K.acf 3) ∧
      (∀ (s : K.acf 3)
        (x : (convexHull ℝ (s.1 : Set E) \ ⋃ i, (D s).arc i : Set E)),
        ConnectedComponents.mk x ∈ (D s).exceptional →
        ConnectedComponents.mk
          (⟨x,(D s).egx s.2.1 hgi x.property⟩ :
            (K.space \ g ⁻¹' S : Set E)) ∈ bad) ∧
    ∃ G : ∀ s k, Square ≃ₜ (D s).carrier k,
      (∀ s k, (G s k).f8) ∧
      (∀ s k x, (G s k x : E) ∈ (D s).arc ((D s).cap k false) ↔
        (x : ℝ × ℝ).2 = 0) ∧
      (∀ s k x, (G s k x : E) ∈ (D s).arc ((D s).cap k true) ↔
        (x : ℝ × ℝ).2 = 1) ∧
      (∀ s k b x, (G s k x : E) ∈ (D s).side k b ↔
        (x : ℝ × ℝ).1 = if b then 1 else 0) ∧
      (∀ s k b t, (G s k (ag3 b t) : E) =
        AffineMap.lineMap (G s k (ag3 b 0) : E)
          (G s k (ag3 b 1) : E) (t : ℝ)) ∧
    let Cell := auL K g S D F.asI F.ball
    ∃ (i₀ i₁ : ∀ j : Cell, F.bG4 j.1.1),
      (∀ j, i₀ j ≠ i₁ j) ∧
      (∀ j, F.cut j.1.1 (i₀ j) ⊆ F.boundary j.1.1 j.1.2 ∧
        F.cut j.1.1 (i₁ j) ⊆ F.boundary j.1.1 j.1.2) ∧
    ∃ flip : ∀ j : Cell,
      avy (fun f : ax2 K j.1.1.1 => D f.1)
        (F.ball j.1.1 j.1.2) → Bool,
    ∃ H : ∀ j : Cell, (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2,
      (∀ j, (H j).f8) ∧
      (∀ j x, (H j x : E) ∈ F.cut j.1.1 (i₀ j) ↔ (x : E × ℝ).2 = 0) ∧
      (∀ j x, (H j x : E) ∈ F.cut j.1.1 (i₁ j) ↔ (x : E × ℝ).2 = 1) ∧
      (∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
        (F.ball j.1.1 j.1.2)) (u t : I),
        ((H j).symm ⟨G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
          z.2 (G _ _ _).property⟩ : E × ℝ) =
          ((G z.1.1.1 z.1.2
            ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ))) ∧
    ∃ C : ∀ j : Cell, (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j),
      (∀ j, (C j).f8) ∧
      (∀ j x, (C j x : E) = H j (a56 (F.cut j.1.1 (i₀ j)) x)) ∧
      Disjoint (⋃ j, akL (H j)) (g ⁻¹' S) ∧
    ∃ (J : (⋃ j, akL (H j)) ≃ₜ (⋃ j, akL (H j))),
      J.f8 ∧ Function.Involutive J ∧
      (∀ j (x : akL (H j)),
        (J ⟨x,mem_iUnion.mpr ⟨j,x.property⟩⟩ : E) = beA (C j) x) ∧
    ∃ (τ : (⋃ j, as0 (C j)) ≃ₜ (⋃ j, as0 (C j)))
      (hτ : Function.Involutive τ),
      (∀ x, τ x ≠ x) ∧
      (∀ x, (τ x : E) = J ⟨x,by
        obtain ⟨j,hj⟩ := mem_iUnion.mp x.property
        exact mem_iUnion.mpr ⟨j,eCw (C j) hj⟩⟩) ∧
      (∀ j (x : F.cut j.1.1 (i₀ j)) (b : Bool),
        (τ (a8m C j x b) : E) = aEG (C j) x (!b)) ∧
      IsCoveringMap (bGY.projection τ hτ) ∧
      (∀ x, bGY.projection τ hτ ⁻¹'
        {bGY.projection τ hτ x} = {x,τ x}) ∧
      let q := bGY.projection τ hτ
      let m := fun j (x : F.cut j.1.1 (i₀ j)) => q (a8m C j x false)
      (∀ j, ∃ fcT : F.cut j.1.1 (i₀ j) ≃ₜ range (m j),
        ∀ x, (fcT x : bGY.Model τ hτ) = m j x) ∧
      (∀ j x, q (a8m C j x true) = m j x) ∧
      (⋃ j, range (m j)) = univ := by
  classical
  let (t : K.acf 4) : Finite (F.bG4 t) := F.qXX t
  let (t : K.acf 4) : Finite (F.asI t) := F.dIw t
  let D (s : K.acf 3) : axw K g S s.1 :=
    Classical.choice (aaTx K g hgi s.2.1 s.2.2
      (Q s) (A s) (hmap s) (hA s) kO (arx s))
  obtain ⟨G,hG,hW,hZ,hL,kH,_⟩ := aaUv.{u,u,_} K hK g hgi D
  obtain ⟨bad,hbad,hbound,aaWv,_⟩ :=
    aazF K hK g hgi S D
  refine ⟨D,bad,hbad,hbound,aaWv,G,hG,hW,hZ,hL,kH,?_⟩
  exact aaWw K hK g hgi D G hG hW hZ hL kH
    F.bG4 F.asI F.cut F.rim F.dgN F.dIv F.qXY
    F.qXZ F.physical F.ball F.boundary F.eCv F.mMS
    F.cover F.intersection F.qX0 F.component
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 600000 in
theorem qYB
    {E X : Type*} [Qf E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (i₀ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (hCv : ∀ j x, (C j x : E) = H j (a56 (F.cut j.1.1 (i₀ j)) x))
    (kO : Disjoint (⋃ j, akL (H j)) (g ⁻¹' S))
    (δ : ℝ) (hδ : 0 ≤ δ) (kF : δ < 1/2)
    (j l : auL K g S D F.asI F.ball) (x : E)
    (hj : x ∈ akL (H j)) (hl : x ∈ akL (H l)) :
    (H j (cEs (F.cut j.1.1 (i₀ j)) δ hδ kF ((C j).symm ⟨x,hj⟩)) : E) =
      H l (cEs (F.cut l.1.1 (i₀ l)) δ hδ kF ((C l).symm ⟨x,hl⟩)) := by
  classical
  by_cases aap : j = l
  · subst l
    rfl
  have hxj := bul (H j) hj
  have hxl := bul (H l) hl
  have hxS : g x ∉ S := fun hs => disjoint_left.mp kO (mem_iUnion.mpr ⟨j,hj⟩) hs
  by_cases ht : j.1.1 = l.1.1
  · exfalso
    rcases j with ⟨⟨t,k⟩,f7S⟩
    rcases l with ⟨⟨u,n⟩,gTc⟩
    dsimp only at ht
    subst u
    have hkn : k ≠ n := fun h => aap (Subtype.ext (by subst n; rfl))
    exact hxS ((F.e1Y hgi t (F.b3h t k hxj)).mp
      ((F.intersection t hkn) ⟨hxj,hxl⟩))
  · let Cell := auL K g S D F.asI F.ball
    let p : Bool → Cell := Bool.rec j l
    have cVG : (p false).1.1.1 ≠ (p true).1.1.1 := fun h => ht (Subtype.ext h)
    obtain ⟨z,w,hz,hw,_⟩ := gTd K g hgi D
      (fun b => (p b).1.1.1) (fun b => (p b).1.1.2.1) (fun b => (p b).1.1.2.2) cVG
      (fun b => F.ball (p b).1.1 (p b).1.2)
      (fun b => (F.eCv (p b).1.1 (p b).1.2).isCompact.isClosed)
      (fun b => F.b3h (p b).1.1 (p b).1.2)
      (fun b _ hx => F.gTe hgi (p b).1.1 (p b).1.2 hx)
      (fun b => (p b).2) ⟨hxj,hxl⟩ hxS
    let zw : ∀ b, avy (fun f : ax2 K (p b).1.1.1 => D f.1)
        (F.ball (p b).1.1 (p b).1.2) := fun b => Bool.rec z w b
    have hmem (b : Bool) : x ∈ (D (zw b).1.1.1).carrier (zw b).1.2 := by
      cases b
      · exact hz
      · exact hw
    have aIF (b : Bool) : x ∈ akL (H (p b)) := by
      cases b
      · exact hj
      · exact hl
    have hr (b : Bool) : bD6 (2*δ-1/2)
        ((H (p b)).symm ⟨x,(zw b).2 (hmem b)⟩ : E × ℝ).2 ∈ I :=
      qYX (H (p b)) (C (p b)) (hCv (p b)) δ hδ kF ⟨x,aIF b⟩
    have he := qYk K g hgi D G hW hZ hL axC
      (fun b => ⟨(zw b).1.1.1,(zw b).1.2⟩)
      (fun b => F.cut (p b).1.1 (i₀ (p b))) (fun b => F.ball (p b).1.1 (p b).1.2)
      (fun b => H (p b)) (fun b => (zw b).2) (fun b => flip (p b) (zw b))
      (fun b => oA (p b) (zw b)) hmem hxS (2*δ-1/2) hr
    exact (qYY (H j) (C j) (hCv j) δ hδ kF ⟨x,hj⟩).trans
      (he.trans (qYY (H l) (C l) (hCv l) δ hδ kF ⟨x,hl⟩).symm)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem mNk
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : B) :
    (bYO H x : E) ∈ akL H := by
  refine ⟨⟨((H.symm x : E × ℝ).1,bYN),
    (H.symm x).property.1,bYN.property⟩,?_⟩
  change (H (a56 A _) : E) = H _
  congr 2
  apply Subtype.ext
  apply Prod.ext
  · rfl
  change 1/4+(1/2 : ℝ)/2 = 1/2
  norm_num
set_option maxHeartbeats 600000 in
theorem aaWj
    {E X : Type*} [Qf E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (i₀ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ))) :
    ∃ m : C((⋃ j : auL K g S D F.asI F.ball,
        F.ball j.1.1 j.1.2 \ g ⁻¹' S), (⋃ j, akL (H j))),
      ∀ j (x : (F.ball j.1.1 j.1.2 \ g ⁻¹' S : Set E)),
        (m ⟨x,mem_iUnion.mpr ⟨j,x.property⟩⟩ : E) =
          bYO (H j) ⟨x,x.property.1⟩ := by
  classical
  let Cell := auL K g S D F.asI F.ball
  let U := ⋃ j : Cell, F.ball j.1.1 j.1.2 \ g ⁻¹' S
  let T := ⋃ j : Cell, akL (H j)
  letI : Finite (K.acf 4) := K.bwK hK 4
  letI (t : K.acf 4) : Finite (F.asI t) := F.dIw t
  letI : Finite Cell := by dsimp [Cell,auL]; infer_instance
  have hagree (j l : Cell) (x : E) (hj : x ∈ F.ball j.1.1 j.1.2)
      (hl : x ∈ F.ball l.1.1 l.1.2) (hxS : g x ∉ S) :
      (bYO (H j) ⟨x,hj⟩ : E) = bYO (H l) ⟨x,hl⟩ := by
    by_cases aap : j = l
    · subst l
      rfl
    by_cases ht : j.1.1 = l.1.1
    · exfalso
      rcases j with ⟨⟨t,k⟩,f7S⟩
      rcases l with ⟨⟨u,n⟩,gTc⟩
      dsimp only at ht
      subst u
      have hkn : k ≠ n := fun h => aap (Subtype.ext (by subst n; rfl))
      exact hxS ((F.e1Y hgi t (F.b3h t k hj)).mp
        ((F.intersection t hkn) ⟨hj,hl⟩))
    · let p : Bool → Cell := Bool.rec j l
      have cVG : (p false).1.1.1 ≠ (p true).1.1.1 := fun h => ht (Subtype.ext h)
      exact aaVm K g hgi D G hW hZ hL axC
        (fun b => (p b).1.1.1) (fun b => (p b).1.1.2.1) (fun b => (p b).1.1.2.2) cVG
        (fun b => F.cut (p b).1.1 (i₀ (p b))) (fun b => F.ball (p b).1.1 (p b).1.2)
        (fun b => (F.eCv (p b).1.1 (p b).1.2).isCompact.isClosed)
        (fun b => F.b3h (p b).1.1 (p b).1.2)
        (fun b _ hx => F.gTe hgi (p b).1.1 (p b).1.2 hx)
        (fun b => (p b).2) (fun b => H (p b)) (fun b => flip (p b))
        (fun b => oA (p b)) ⟨hj,hl⟩ hxS
  have hsource (x : U) : g x ∉ S := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp x.property
    exact hj.2
  let pieces (j : Cell) : Set U := {x | (x : E) ∈ F.ball j.1.1 j.1.2}
  let maps (j : Cell) : C(pieces j,T) :=
    ⟨fun x => ⟨bYO (H j) ⟨x.1,x.2⟩,
      mem_iUnion.mpr ⟨j,mNk (H j) ⟨x.1,x.2⟩⟩⟩,by
      exact (continuous_subtype_val.comp ((aaVi (H j)).comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _⟩
  have hmaps (j l : Cell) (x : U) (hj : x ∈ pieces j) (hl : x ∈ pieces l) :
      maps j ⟨x,hj⟩ = maps l ⟨x,hl⟩ := Subtype.ext (hagree j l x hj hl (hsource x))
  have hcover : ⋃ j, pieces j = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨j,hj⟩ := mem_iUnion.mp x.property
    exact ⟨j,hj.1⟩
  let m := Set.liftCover pieces (fun j => maps j) hmaps hcover
  have hval (j : Cell) (x : pieces j) : m x = maps j x := Set.liftCover_coe x
  have hm : Qm m := by
    apply (locallyFinite_of_finite pieces).continuous hcover
    · intro j
      exact (F.eCv j.1.1 j.1.2).isCompact.isClosed.preimage continuous_subtype_val
    · intro j
      rw [continuousOn_iff_continuous_domRestrict]
      have he : (pieces j).domRestrict m = maps j := funext (hval j)
      rw [he]
      exact (maps j).continuous
  refine ⟨⟨m,hm⟩,?_⟩
  intro j x
  exact congrArg Subtype.val (hval j ⟨⟨x,mem_iUnion.mpr ⟨j,x.property⟩⟩,x.property.1⟩)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 600000 in
theorem qYj
    {E X : Type*} [Qf E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (i₀ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (j l : auL K g S D F.asI F.ball) (x : E)
    (hj : x ∈ F.ball j.1.1 j.1.2) (hl : x ∈ F.ball l.1.1 l.1.2)
    (hxS : g x ∉ S) (r : ℝ)
    (hrj : bD6 r ((H j).symm ⟨x,hj⟩ : E × ℝ).2 ∈ I)
    (hrl : bD6 r ((H l).symm ⟨x,hl⟩ : E × ℝ).2 ∈ I) :
    (dYw (H j) ⟨x,hj⟩ r hrj : E) =
      dYw (H l) ⟨x,hl⟩ r hrl := by
  classical
  by_cases aap : j = l
  · subst l
    rfl
  by_cases ht : j.1.1 = l.1.1
  · exfalso
    rcases j with ⟨⟨t,k⟩,f7S⟩
    rcases l with ⟨⟨u,n⟩,gTc⟩
    dsimp only at ht
    subst u
    have hkn : k ≠ n := fun h => aap (Subtype.ext (by subst n; rfl))
    exact hxS ((F.e1Y hgi t (F.b3h t k hj)).mp
      ((F.intersection t hkn) ⟨hj,hl⟩))
  · let Cell := auL K g S D F.asI F.ball
    let p : Bool → Cell := Bool.rec j l
    have cVG : (p false).1.1.1 ≠ (p true).1.1.1 := fun h => ht (Subtype.ext h)
    obtain ⟨z,w,hz,hw,_⟩ := gTd K g hgi D
      (fun b => (p b).1.1.1) (fun b => (p b).1.1.2.1) (fun b => (p b).1.1.2.2) cVG
      (fun b => F.ball (p b).1.1 (p b).1.2)
      (fun b => (F.eCv (p b).1.1 (p b).1.2).isCompact.isClosed)
      (fun b => F.b3h (p b).1.1 (p b).1.2)
      (fun b _ hx => F.gTe hgi (p b).1.1 (p b).1.2 hx)
      (fun b => (p b).2) ⟨hj,hl⟩ hxS
    let zw : ∀ b, avy (fun f : ax2 K (p b).1.1.1 => D f.1)
        (F.ball (p b).1.1 (p b).1.2) := fun b => Bool.rec z w b
    have hmem (b : Bool) : x ∈ (D (zw b).1.1.1).carrier (zw b).1.2 := by
      cases b
      · exact hz
      · exact hw
    have hr (b : Bool) : bD6 r
        ((H (p b)).symm ⟨x,(zw b).2 (hmem b)⟩ : E × ℝ).2 ∈ I := by
      cases b
      · exact hrj
      · exact hrl
    exact qYk K g hgi D G hW hZ hL axC
      (fun b => ⟨(zw b).1.1.1,(zw b).1.2⟩)
      (fun b => F.cut (p b).1.1 (i₀ (p b))) (fun b => F.ball (p b).1.1 (p b).1.2)
      (fun b => H (p b)) (fun b => (zw b).2) (fun b => flip (p b) (zw b))
      (fun b => oA (p b) (zw b)) hmem hxS r hr
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 600000 in
theorem mM6
    {E X : Type*} [Qf E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (i₀ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (hCv : ∀ j x, (C j x : E) = H j (a56 (F.cut j.1.1 (i₀ j)) x))
    (kO : Disjoint (⋃ j, akL (H j)) (g ⁻¹' S)) :
    ∀ j l (x : E) (hj : x ∈ akL (H j)) (hl : x ∈ akL (H l)) (r : I),
      (aU0 (C j) ⟨x,hj⟩ r : E) =
        aU0 (C l) ⟨x,hl⟩ r := by
  classical
  let Cell := auL K g S D F.asI F.ball
  have hBsub (t : K.acf 4) (k : F.asI t) :
      F.ball t k ⊆ convexHull ℝ (t.1 : Set E) :=
    fun _ hx => (F.cover t).subset (mem_iUnion.mpr ⟨k,hx⟩)
  have aar (t : K.acf 4) (x : E) (hx : x ∈ convexHull ℝ (t.1 : Set E)) :
      x ∈ (⋃ i, F.cut t i) ↔ g x ∈ S :=
    c40 K g hgi t.2.1 (iUnion_subset (F.dIv t)) (F.physical t) hx
  have ahv (t : K.acf 4) : (convexHull ℝ (t.1 : Set E) \ g ⁻¹' S : Set E) =
      convexHull ℝ (t.1 : Set E) \ ⋃ i, F.cut t i := by
    ext x
    exact and_congr_right (fun hx => not_congr (aar t x hx).symm)
  have hlocal (t : K.acf 4) (k : F.asI t) :
      (F.ball t k \ g ⁻¹' S : Set E) = F.ball t k \ ⋃ i, F.cut t i := by
    ext x
    exact and_congr_right (fun hx => not_congr (aar t x (hBsub t k hx)).symm)
  have hcomp (t : K.acf 4) (k : F.asI t) (x : E)
      (hx : x ∈ F.ball t k \ g ⁻¹' S) :
      connectedComponentIn (convexHull ℝ (t.1 : Set E) \ g ⁻¹' S) x = F.ball t k \ g ⁻¹' S := by
    rw [ahv,hlocal]
    exact F.component t k x ((hlocal t k).subset hx)
  intro j l x hj hl r
  by_cases aap : j = l
  · subst l
    rfl
  have hxj := bul (H j) hj
  have hxl := bul (H l) hl
  have hxS : g x ∉ S := fun hx => disjoint_left.mp kO (mem_iUnion.mpr ⟨j,hj⟩) hx
  by_cases ht : j.1.1 = l.1.1
  · exfalso
    rcases j with ⟨⟨t,k⟩,f7S⟩
    rcases l with ⟨⟨u,n⟩,gTc⟩
    dsimp only at ht
    subst u
    have hkn : k ≠ n := fun h => aap (Subtype.ext (by subst n; rfl))
    exact hxS ((aar t x (hBsub t k hxj)).mp ((F.intersection t hkn) ⟨hxj,hxl⟩))
  · let p : Bool → Cell := Bool.rec j l
    have cVG : (p false).1.1.1 ≠ (p true).1.1.1 := fun h => ht (Subtype.ext h)
    have hi := aaVz K g hgi D G hW hZ hL axC
      (fun b => (p b).1.1.1) (fun b => (p b).1.1.2.1) (fun b => (p b).1.1.2.2) cVG
      (fun b => F.cut (p b).1.1 (i₀ (p b))) (fun b => F.ball (p b).1.1 (p b).1.2)
      (fun b => (F.eCv (p b).1.1 (p b).1.2).isCompact.isClosed)
      (fun b => hBsub (p b).1.1 (p b).1.2) (fun b => hcomp (p b).1.1 (p b).1.2)
      (fun b => (p b).2) (fun b => H (p b)) (fun b => flip (p b))
      (fun b => oA (p b)) ⟨hxj,hxl⟩ hxS r
    exact (qYK (H j) (C j) (hCv j) ⟨x,hj⟩ r).trans
      (hi.trans (qYK (H l) (C l) (hCv l) ⟨x,hl⟩ r).symm)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem bgl.mM2
    {E X : Type*} [Qf E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {g : E → X} (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (F : bgl K g S)
    (j : auL K g S D F.asI F.ball)
    (i₀ i₁ : F.bG4 j.1.1) (hne : i₀ ≠ i₁)
    (h₀ : F.cut j.1.1 i₀ ⊆ F.boundary j.1.1 j.1.2)
    (h₁ : F.cut j.1.1 i₁ ⊆ F.boundary j.1.1 j.1.2) :
    F.ball j.1.1 j.1.2 ∩ g ⁻¹' S = F.cut j.1.1 i₀ ∪ F.cut j.1.1 i₁ := by
  classical
  letI := F.qXX j.1.1
  have hc := qY6 K hK g hgi j.1.1.2.1 j.1.1.2.2
    (fun f => D f.1) (F.cut j.1.1) (F.rim j.1.1) (F.dgN j.1.1)
    (F.dIv j.1.1) (F.qXY j.1.1) (F.qXZ j.1.1)
    (F.physical j.1.1) (F.eCv j.1.1 j.1.2) (F.mMS j.1.1 j.1.2)
    (F.qX0 j.1.1 j.1.2) (fun _ hx => F.gTe hgi j.1.1 j.1.2 hx)
    j.2 i₀ i₁ hne h₀ h₁
  rw [← hc]
  ext x
  exact and_congr_right (fun hx => (F.e1Y hgi j.1.1
    (F.b3h j.1.1 j.1.2 hx)).symm)
set_option maxHeartbeats 600000 in
theorem aaU9
    {E X : Type*} [Qf E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (i₀ i₁ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (hne : ∀ j, i₀ j ≠ i₁ j)
    (hcap : ∀ j, F.cut j.1.1 (i₀ j) ⊆ F.boundary j.1.1 j.1.2 ∧
      F.cut j.1.1 (i₁ j) ⊆ F.boundary j.1.1 j.1.2)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (hH : ∀ j, (H j).f8)
    (hzero : ∀ j y, (H j y : E) ∈ F.cut j.1.1 (i₀ j) ↔ (y : E × ℝ).2 = 0)
    (hone : ∀ j y, (H j y : E) ∈ F.cut j.1.1 (i₁ j) ↔ (y : E × ℝ).2 = 1)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (kF : δ < 1/2) :
    ∃ C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ aJS (H j) δ,
      (∀ j, (C j).f8) ∧
      (∀ j x, (C j x : E) = H j (dtR (F.cut j.1.1 (i₀ j)) δ hδ kF x)) ∧
      Disjoint (⋃ j, aJS (H j) δ) (g ⁻¹' S) ∧
    ∃ J : (⋃ j, aJS (H j) δ) ≃ₜ (⋃ j, aJS (H j) δ),
      J.f8 ∧ Function.Involutive J ∧
      (∀ j (x : aJS (H j) δ),
        (J ⟨x,mem_iUnion.mpr ⟨j,x.property⟩⟩ : E) = beA (C j) x) ∧
      ∀ j (x : aJS (H j) δ),
        (((C j).symm x : E × ℝ).2 = 0 ∨ ((C j).symm x : E × ℝ).2 = 1) →
        (J ⟨x,mem_iUnion.mpr ⟨j,x.property⟩⟩ : E) ≠ x := by
  classical
  let Cell := auL K g S D F.asI F.ball
  letI : Finite (K.acf 4) := K.bwK hK 4
  letI (t : K.acf 4) : Finite (F.asI t) := F.dIw t
  letI : Finite Cell := by dsimp [Cell,auL]; infer_instance
  choose C hC hCv using fun j : Cell => qYQ (H j) (hH j) δ hδ kF
  have kO (j : Cell) : Disjoint (aJS (H j) δ) (g ⁻¹' S) := by
    apply disjoint_left.mpr
    intro x hx hxS
    have hc := F.mM2 hK hgi D j (i₀ j) (i₁ j) (hne j) (hcap j).1 (hcap j).2
    exact disjoint_left.mp (aaVR (H j) (hzero j) (hone j) δ hδ) hx
      (hc.subset ⟨cEt (H j) δ hx,hxS⟩)
  let e (j : Cell) := beA (C j)
  have he (j : Cell) : (e j).f8 :=
    qYD (F.dgN j.1.1 (i₀ j)) (C j) (hC j)
  have hinv (j : Cell) : Function.Involutive (e j) := mNe (C j)
  have hagree (j l : Cell) (x : E) (hj : x ∈ aJS (H j) δ) (hl : x ∈ aJS (H l) δ) :
      (e j ⟨x,hj⟩ : E) = e l ⟨x,hl⟩ := by
    by_cases aap : j = l
    · subst l
      rfl
    have hxj := cEt (H j) δ hj
    have hxl := cEt (H l) δ hl
    have hxS : g x ∉ S := fun hs => disjoint_left.mp (kO j) hj hs
    by_cases ht : j.1.1 = l.1.1
    · exfalso
      rcases j with ⟨⟨t,k⟩,f7S⟩
      rcases l with ⟨⟨u,n⟩,gTc⟩
      dsimp only at ht
      subst u
      have hkn : k ≠ n := fun h => aap (Subtype.ext (by subst n; rfl))
      exact hxS ((F.e1Y hgi t (F.b3h t k hxj)).mp
        ((F.intersection t hkn) ⟨hxj,hxl⟩))
    · let p : Bool → Cell := Bool.rec j l
      have cVG : (p false).1.1.1 ≠ (p true).1.1.1 := fun h => ht (Subtype.ext h)
      have href := qY7 K g hgi D G hW hZ hL axC
        (fun b => (p b).1.1.1) (fun b => (p b).1.1.2.1) (fun b => (p b).1.1.2.2) cVG
        (fun b => F.cut (p b).1.1 (i₀ (p b))) (fun b => F.ball (p b).1.1 (p b).1.2)
        (fun b => (F.eCv (p b).1.1 (p b).1.2).isCompact.isClosed)
        (fun b => F.b3h (p b).1.1 (p b).1.2)
        (fun b _ hx => F.gTe hgi (p b).1.1 (p b).1.2 hx)
        (fun b => (p b).2) (fun b => H (p b)) (fun b => flip (p b))
        (fun b => oA (p b)) ⟨hxj,hxl⟩ hxS
      exact (qYR (H j) δ hδ kF (C j) (hCv j) ⟨x,hj⟩).trans
        (href.1.trans (qYR (H l) δ hδ kF (C l) (hCv l) ⟨x,hl⟩).symm)
  have hmaps (j l : Cell) (x : aJS (H j) δ) (hx : (x : E) ∈ aJS (H l) δ) :
      (e j x : E) ∈ aJS (H l) δ :=
    (hagree j l x x.property hx).symm ▸ (e l ⟨x,hx⟩).property
  have hover (j l : Cell) (x : aJS (H j) δ) :
      (x : E) ∈ aJS (H l) δ ↔ (e j x : E) ∈ aJS (H l) δ := by
    refine ⟨hmaps j l x,?_⟩
    intro hx
    simpa only [hinv j x] using hmaps j l (e j x) hx
  obtain ⟨J,hJ,hvalue⟩ := Homeomorph.cwF
    (fun j => aJS (H j) δ) (fun j => aJS (H j) δ) e he hover hagree
  refine ⟨C,hC,hCv,disjoint_iUnion_left.mpr kO,J,hJ,?_,hvalue,?_⟩
  · intro x
    obtain ⟨j,hxj⟩ := mem_iUnion.mp x.property
    have hx : (J x : E) = e j ⟨x,hxj⟩ := hvalue j ⟨x,hxj⟩
    apply Subtype.ext
    calc
      (J (J x) : E) = J ⟨e j ⟨x,hxj⟩,mem_iUnion.mpr ⟨j,(e j ⟨x,hxj⟩).property⟩⟩ :=
        congrArg (fun y => (J y : E)) (Subtype.ext hx)
      _ = e j (e j ⟨x,hxj⟩) := hvalue j _
      _ = x := congrArg Subtype.val (hinv j ⟨x,hxj⟩)
  · intro j x j6 heq
    have hfix : beA (C j) x = x := Subtype.ext ((hvalue j x).symm.trans heq)
    have kF := (kgq (C j) x).mp hfix
    rcases j6 with j6 | j6 <;> linarith
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem aaVB
    {E ι : Type*} [Qa E] [T2Space E] [Finite ι]
    {A B T : ι → Set E} {S : Set E}
    (H : ∀ j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ B j)
    (C : ∀ j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ T j)
    (hA : ∀ j, Qh (A j))
    (hagree : ∀ j k (x : E) (hj : x ∈ T j) (hk : x ∈ T k) (t : I),
      (aU0 (C j) ⟨x,hj⟩ t : E) = aU0 (C k) ⟨x,hk⟩ t)
    (hcap : ∀ j x, (H j x : E) ∈ S ↔ (x : E × ℝ).2 = 0 ∨ (x : E × ℝ).2 = 1)
    (r : E → E) (hr : Ql r (⋃ j,T j))
    (hrv : ∀ j x, r (C j x) = H j x) :
    ∃ Γ : C((⋃ j,as0 (C j)) × I,E),
      (∀ j a b t, Γ (a8m C j a b,t) =
        H j ⟨(a,afQ b t),a.property,(afQ b t).property⟩) ∧
      (∀ p, Γ (p,0) = r p) ∧ (∀ p, Γ (p,0) ∈ S) ∧
      ∀ p (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 → Γ (p,t) ∉ S := by
  obtain ⟨L,hL⟩ := mM8 C hA hagree
  let Γ : C((⋃ j,as0 (C j)) × I,E) :=
    ⟨fun z => r (bQW C L z),
      hr.domRestrict.comp (bQW C L).continuous⟩
  have hΓ (j) (a : A j) (b : Bool) (t : I) :
      Γ (a8m C j a b,t) =
        H j ⟨(a,afQ b t),a.property,(afQ b t).property⟩ := by
    change r (bQW C L _) = _
    rw [fuv C L hL,hrv]
  have d5Q (p : (⋃ j,as0 (C j))) :
      ∃ (j : ι) (a : A j) (b : Bool), p = a8m C j a b := by
    obtain ⟨j,⟨⟨a,b⟩,hp⟩⟩ := mem_iUnion.mp p.property
    exact ⟨j,a,b,Subtype.ext hp.symm⟩
  refine ⟨Γ,hΓ,?_,?_,?_⟩
  · intro p
    obtain ⟨j,a,b,rfl⟩ := d5Q p
    rw [hΓ]
    change (H j _ : E) = r (C j _)
    rw [hrv]
    congr 2
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact qX8 b
  · intro p
    obtain ⟨j,a,b,rfl⟩ := d5Q p
    rw [hΓ,hcap]
    cases b <;> simp
  · intro p t ht ht1
    obtain ⟨j,a,b,rfl⟩ := d5Q p
    rw [hΓ,hcap]
    cases b
    · exact not_or.mpr ⟨ne_of_gt ht,ne_of_lt ht1⟩
    · change ¬ (1 - (t : ℝ) = 0 ∨ 1 - (t : ℝ) = 1)
      exact not_or.mpr ⟨by linarith,by linarith⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Filter
open scoped Topology
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem aaVD
    {E ι : Type*} [Qa E] [T2Space E] [Zero E] [Finite ι]
    {A B : ι → Set E} {S : Set E}
    (H : ∀ j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ B j)
    (C : ∀ j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (hA : ∀ j, Qh (A j))
    (r : E → E) (hr : Ql r (⋃ j, akL (H j)))
    (hrv : ∀ j x, r (C j x) = H j x)
    (R : ((⋃ j, akL (H j)) \ ⋃ j, as0 (C j) : Set E) ≃ₜ
      ((⋃ j, B j) \ S : Set E)) (hR : ∀ x, (R x : E) = r x)
    {γ : ℝ → E} {ε : ℝ} (hε : 0 < ε)
    (hγ : Ql γ (Ioo 0 ε)) (hγ0 : ContinuousAt γ 0) (hzero : γ 0 ∈ S)
    (az2 : ∀ t ∈ Ioo 0 ε, γ t ∈ (⋃ j, B j) \ S) :
    ∃ (x : (⋃ j, as0 (C j))) (η : ℝ → (⋃ j, akL (H j))),
      r x = γ 0 ∧ Tendsto η (𝓝[>] 0) (𝓝 (ciS C x)) ∧
      ∀ t ∈ Ioo 0 ε, (η t : E) ∉ ⋃ j, as0 (C j) ∧ r (η t) = γ t := by
  let U := ⋃ j, akL (H j)
  let Q := ⋃ j, as0 (C j)
  have hcompact (j) : Qh (akL (H j)) := by
    let : CompactSpace (A j ×ˢ I : Set (E × ℝ)) :=
      isCompact_iff_compactSpace.mp ((hA j).prod isCompact_Icc)
    let : CompactSpace (akL (H j)) := (C j).compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  let : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_iUnion hcompact)
  let f : U → E := fun x => r x
  let D : Set U := {x | (x : E) ∉ Q}
  let flatten : D ≃ₜ (U \ Q : Set E) :=
    { toFun := fun x => ⟨x.1.1,x.1.2,x.2⟩
      invFun := fun x => ⟨⟨x.1,x.2.1⟩,x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let R' := flatten.trans R
  have hR' (x : D) : f x = (R' x : E) := (hR (flatten x)).symm
  have hfinite : (f ⁻¹' {γ 0}).Finite := by
    refine (kgu H C r hrv (γ 0)).1.of_injOn ?_
      Subtype.val_injective.injOn
    exact fun x hx => ⟨x.property,hx⟩
  obtain ⟨x,η,hx,hη,dCr⟩ := aaVl
    hr.domRestrict R' hR' hε hγ hγ0 az2 hfinite
  change f x = γ 0 at hx
  have hxQ : (x : E) ∈ Q := by
    by_contra hxQ
    have hnot := (R' ⟨x,hxQ⟩).property.2
    rw [← hR'] at hnot
    change f x ∉ S at hnot
    rw [hx] at hnot
    exact hnot hzero
  refine ⟨⟨x,hxQ⟩,η,hx,hη,?_⟩
  intro t ht
  rw [dCr t ht]
  refine ⟨(R'.symm ⟨γ t,az2 t ht⟩).property,?_⟩
  change f (R'.symm ⟨γ t,az2 t ht⟩) = γ t
  rw [hR',R'.apply_symm_apply]
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem qYF (δ t : ℝ) (kF : δ < 1/2) :
    bD6 ((1/4-δ)/(1-2*δ)) (δ+(1-2*δ)*t) = 1/4+t/2 := by
  have hc : 1-2*δ ≠ 0 := by linarith
  unfold bD6
  field_simp [hc,show 1-δ*2 ≠ 0 by linarith]
  <;> ring
theorem mNf
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B)
    (δ : ℝ) (hδ : 0 ≤ δ) (kF : δ < 1/2)
    (Cδ : (A ×ˢ I : Set (E × ℝ)) ≃ₜ aJS H δ)
    (hCδ : ∀ x, (Cδ x : E) = H (cEs A δ hδ kF x))
    (x : aJS H δ) :
    bD6 ((1/4-δ)/(1-2*δ))
      (H.symm ⟨x,cEt H δ x.property⟩ : E × ℝ).2 ∈ I := by
  let y := Cδ.symm x
  have hx : (x : E) = H (cEs A δ hδ kF y) := by
    simpa only [y,Cδ.apply_symm_apply] using hCδ y
  have hsource : H.symm ⟨x,cEt H δ x.property⟩ = cEs A δ hδ kF y := by
    apply H.injective
    exact (H.apply_symm_apply _).trans (Subtype.ext hx)
  rw [hsource]
  change bD6 ((1/4-δ)/(1-2*δ)) (δ+(1-2*δ)*(y : E × ℝ).2) ∈ I
  rw [qYF δ _ kF]
  constructor <;> linarith [y.property.2.1,y.property.2.2]
theorem qYG
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B)
    (C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ akL H)
    (hCv : ∀ x, (C x : E) = H (a56 A x))
    (δ : ℝ) (hδ : 0 ≤ δ) (kF : δ < 1/2)
    (Cδ : (A ×ˢ I : Set (E × ℝ)) ≃ₜ aJS H δ)
    (hCδ : ∀ x, (Cδ x : E) = H (cEs A δ hδ kF x))
    (x : aJS H δ) :
    (C (Cδ.symm x) : E) =
      dYw H ⟨x,cEt H δ x.property⟩ ((1/4-δ)/(1-2*δ))
        (mNf H δ hδ kF Cδ hCδ x) := by
  let y := Cδ.symm x
  have hx : (x : E) = H (cEs A δ hδ kF y) := by
    simpa only [y,Cδ.apply_symm_apply] using hCδ y
  have hsource : H.symm ⟨x,cEt H δ x.property⟩ = cEs A δ hδ kF y := by
    apply H.injective
    exact (H.apply_symm_apply _).trans (Subtype.ext hx)
  rw [hCv]
  change (H (a56 A y) : E) = H _
  congr 2
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg (fun z : (A ×ˢ I : Set (E × ℝ)) => (z : E × ℝ).1) hsource).symm
  · change 1/4+(y : E × ℝ).2/2 = bD6 ((1/4-δ)/(1-2*δ))
      (H.symm ⟨x,cEt H δ x.property⟩ : E × ℝ).2
    rw [hsource]
    exact (qYF δ (y : E × ℝ).2 kF).symm
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => Metric.closedBall (0 : V2) 1
local notation "Q" => Metric.sphere (0 : V2) 1
theorem rrf
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {R : Set X0} {phi : C(H0, H0)} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < p)
    (geometry : b3M e R phi a b) :
    ∀ s : Bool,
      let N := fun s : Bool => R ∩ wM phi ⁻¹'
        AddCircle.nV p (if s then b else a) (if s then a + p else b)
      N s ⊆ (interior (N (!s)))ᶜ := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let N := fun s : Bool => R ∩ wM phi ⁻¹'
    AddCircle.nV p (if s then b else a) (if s then a + p else b)
  have h10 : N true ⊆ (interior (N false))ᶜ := by
    intro x hx hi
    have hxR : x ∈ interior R := interior_mono inter_subset_left hi
    exact (kpU (wM phi)
      ha hab (by simpa using hb) (geometry.aHW false).2.1 x hxR).mp hx hi
  have h01 : N false ⊆ (interior (N true))ᶜ := by
    have hreg : closure (interior (N false)) = N false := (geometry.aHW false).1.aJn
    rw [← hreg]
    apply closure_minimal _ isOpen_interior.isClosed_compl
    intro x hx hi
    exact h10 (interior_subset hi) hx
  intro s
  cases s
  · exact h01
  · exact h10
theorem ab3w
    {ι κ : Type*} {e : ι → Qb X0 V3}
    {d : κ → Qb X0 V3}
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (psi : Bool → C(H0, H0)) (N A : Bool → Set X0)
    (hN : ∀ s, IsClosed (N s))
    (hsep : ∀ s, N s ⊆ (interior (N (!s)))ᶜ)
    (hA : ∀ s, Qh (A s)) (hAN : ∀ s, A s ⊆ interior (N s))
    (nT : ∀ s x, x ∉ A s → q5 (psi s) x = q5 phi x)
    (hPL : ∀ s, aa8 e d (acD (Fin 0) (Fin 3) L0 (psi s)))
    (fO : ∀ s, rG (psi s) = rG phi)
    (kJ : ∀ s, wM (psi s) = wM phi)
    (H : ∀ s, (q5 phi).HomotopyRel
      (q5 (psi s)) (interior (N s))ᶜ)
    {R : Set X0} (hNR : ∀ s, N s ⊆ R) :
    ∃ oF : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 oF) ∧
      Nonempty (phi.HomotopyRel oF B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel oF B0) ∧
      rG oF = rG phi ∧
      wM oF = wM phi ∧
      (∀ s, EqOn (q5 oF) (q5 (psi s)) (N s)) ∧
      Qh (A false ∪ A true) ∧ (A false ∪ A true) ⊆ interior R ∧
      (∀ x ∉ A false ∪ A true, q5 oF x = q5 phi x) ∧
      ∃ G : (q5 phi).HomotopyRel (q5 oF) (interior R)ᶜ,
        ∀ s t x, x ∈ N s → G (t, x) = H s (t, x) := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  have ab3x (s : Bool) (x : X0) (hx : x ∈ N s) :
      q5 (psi (!s)) x = q5 phi x :=
    nT (!s) x (fun h => hsep s hx (hAN (!s) h))
  have fq (t : unitInterval) (x : X0) (hx : x ∈ frontier (N false)) :
      H false (t, x) = H true (t, x) := by
    have hx0 : x ∉ interior (N false) := fun hi =>
      disjoint_left.mp disjoint_interior_frontier hi hx
    have hx1 : x ∉ interior (N true) := hsep false ((hN false).frontier_subset hx)
    exact (H false).prop t x hx0 |>.trans ((H true).prop t x hx1).symm
  let G : C(unitInterval × X0, X0) :=
    ⟨(Prod.snd ⁻¹' N false).piecewise (H false) (H true),
      Continuous.piecewise
        (fun z hz => fq z.1 z.2 (continuous_snd.frontier_preimage_subset (N false) hz))
        (H false).continuous (H true).continuous⟩
  have aoQ (x : X0) : G (0, x) = q5 phi x := by
    change (if x ∈ N false then H false (0, x) else H true (0, x)) = _
    split_ifs <;> exact ContinuousMap.Homotopy.map_zero_left _ _
  have bCT (s : Bool) (t : unitInterval) (x : X0) (hx : x ∈ N s) :
      G (t, x) = H s (t, x) := by
    change (if x ∈ N false then H false (t, x) else H true (t, x)) = _
    cases s
    · simp only [hx, if_true]
    · split_ifs with hx0
      · exact ((H false).prop t x (hsep true hx)).trans
          ((H true).prop t x (hsep false hx0)).symm
      · rfl
  let g : C(X0, X0) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let oF := bda g
  have hg (x : X0) : q5 oF x = g x := by
    rw [bRj]
  have bU9 (s : Bool) : EqOn g (q5 (psi s)) (N s) := by
    intro x hx
    exact (bCT s 1 x hx).trans ((H s).map_one_left x)
  have b3C : EqOn g (q5 (psi true)) (A false)ᶜ := by
    intro x hx
    change (if x ∈ N false then H false (1, x) else H true (1, x)) = _
    split_ifs with hxN
    · exact ((H false).map_one_left x).trans
        ((nT false x hx).trans (ab3x false x hxN).symm)
    · exact (H true).map_one_left x
  have abw : aa8 e d (bNH g) := by
    have hlocal (x : R0) : ∃ U : Set R0,
        aIT e d (bNH g) U ∧ x ∈ U := by
      by_cases hx : (x : X0) ∈ A false
      · let U : Set R0 := Subtype.val ⁻¹' interior (N false)
        refine ⟨U, (hPL false).congr_mono
          (isOpen_interior.preimage continuous_subtype_val) (subset_univ _) ?_, hAN false hx⟩
        intro y hy
        rw [← i0C]
        exact Subtype.ext (bU9 false (interior_subset hy)).symm
      · let U : Set R0 := Subtype.val ⁻¹' (A false)ᶜ
        refine ⟨U, (hPL true).congr_mono
          ((hA false).isClosed.isOpen_compl.preimage continuous_subtype_val) (subset_univ _) ?_, hx⟩
        intro y hy
        rw [← i0C]
        exact Subtype.ext (b3C hy).symm
    refine ⟨(hPL false).bh2, (hPL false).ciT, isOpen_univ, ?_⟩
    intro x _
    obtain ⟨U, hU, hx⟩ := hlocal x
    obtain ⟨i, j, K, V, f, hK, hV, hxV, _, hVi, hVK, hKt, hKU, hf, hvalue⟩ :=
      hU.coordinates x hx
    refine ⟨i, j, K, V, f, hK, hV, hxV, subset_univ _, hVi, hVK, hKt, ?_, hf, hvalue⟩
    intro z hz
    obtain ⟨y, _, hy⟩ := hKU hz
    exact ⟨y, mem_univ _, hy⟩
  have ao3 (x : X0) : ∃ s : Bool, g x = q5 (psi s) x := by
    by_cases hx : x ∈ N false
    · exact ⟨false, bU9 false hx⟩
    · refine ⟨true, ?_⟩
      change (if x ∈ N false then H false (1, x) else H true (1, x)) = _
      rw [if_neg hx]
      exact (H true).map_one_left x
  refine ⟨oF, ?_, ⟨cdv phi G aoQ⟩,
    ⟨F.trans (cdv phi G aoQ)⟩, ?_, ?_, ?_,
    (hA false).union (hA true), ?_, ?_, ?_⟩
  · rw [dKb]
    exact abw
  · ext x
    obtain ⟨s, hs⟩ := ao3 x
    rw [← bw3, hg, hs, bw3, fO]
  · ext x
    obtain ⟨s, hs⟩ := ao3 x
    rw [bnI, hg, hs, ← bnI, kJ]
  · intro s x hx
    exact (hg x).trans (bU9 s hx)
  · exact union_subset
      ((hAN false).trans (interior_mono (hNR false)))
      ((hAN true).trans (interior_mono (hNR true)))
  · intro x hx
    obtain ⟨s, hs⟩ := ao3 x
    refine (hg x).trans (hs.trans (nT s x ?_))
    cases s
    · exact fun h => hx (Or.inl h)
    · exact fun h => hx (Or.inr h)
  · refine ⟨{
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := aoQ
      map_one_left := fun x => (hg x).symm
      prop' := ?_ }, bCT⟩
    intro t x hx
    change (if x ∈ N false then H false (t, x) else H true (t, x)) = _
    split_ifs
    · exact (H false).prop t x (fun h => hx (interior_mono (hNR false) h))
    · exact (H true).prop t x (fun h => hx (interior_mono (hNR true) h))
structure kpV {ι : Type*}
    (e : ι → Qb X0 V3) (R : Set X0)
    (psi : C(H0, H0)) (a b : ℝ) : Prop where
  aHW : ∀ side : Bool,
    let N := R ∩ aau psi ⁻¹'
      AddCircle.nV p (if side then b else a) (if side then a + p else b)
    j3 e N ∧ frontier N = (N ∩ frontier R) ∪
      ((R ∩ aau psi ⁻¹' {(a : C0)}) ∪
        (R ∩ aau psi ⁻¹' {(b : C0)})) ∧
    ∀ t ∈ ({a, b} : Set ℝ),
      ∃ hSN : R ∩ aau psi ⁻¹' {(t : C0)} ⊆ N,
        ∀ x, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x)
  boundary : ∀ xi : C0, (frontier R ∩ aau psi ⁻¹' {xi}).Nonempty
  components : ∀ t ∈ ({a, b} : Set ℝ),
    let S := R ∩ aau psi ⁻¹' {(t : C0)}
    ∃ (n : ℕ) (T : Fin n → Set X0),
      (⋃ i, T i) = S ∧ Pairwise (fun i k => Disjoint (T i) (T k)) ∧
      ∀ i, Qh (T i) ∧ IsPathConnected (T i) ∧
        (∀ x ∈ T i, connectedComponentIn S x = T i) ∧
        ((∃ (H : D ≃ₜ T i) (k : V2 → X0), e5 e k D ∧
          Topology.IsEmbedding (fun z : D => k z) ∧ MapsTo k D R ∧
          (∀ z : D, k z = (H z : X0)) ∧ k '' D = T i ∧
          ∀ z : D, k z ∈ frontier R ↔ (z : V2) ∈ Q) ∨
        (Disjoint (T i) (frontier R) ∧ Nonempty (oG e (T i)) ∧
          ∃ B : Set X0, Qh B ∧ B ⊆ interior R ∧
            Nonempty (adW e B (T i))))
theorem kpV.congr
    {ι : Type*} {e : ι → Qb X0 V3} {R : Set X0}
    {phi psi : C(H0, H0)} {a b : ℝ}
    (h : kpV e R phi a b) (hR : IsClosed R)
    (heq : EqOn (q5 psi) (q5 phi) R) :
    kpV e R psi a b := by
  have apq (x : X0) (hx : x ∈ R) :
      aau psi x = aau phi x := by
    rw [bBy, heq hx, ← bBy]
  have aKF (T : Set C0) :
      R ∩ aau psi ⁻¹' T = R ∩ aau phi ⁻¹' T := by
    ext x
    by_cases hx : x ∈ R
    · simp only [mem_inter_iff, mem_preimage, apq x hx]
    · simp only [mem_inter_iff, hx, false_and]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · simpa only [aKF] using (h.aHW s).1
    · simpa only [aKF] using (h.aHW s).2.1
    · intro t ht
      have transfer {S T S' T' : Set X0} (hS : S = S') (hT : T = T')
          (hi : ∃ hST : S' ⊆ T', ∀ x,
            Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hST) x)) :
          ∃ hST : S ⊆ T, ∀ x,
            Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hST) x) := by
        subst S'
        subst T'
        exact hi
      exact transfer (aKF {(t : C0)})
        (aKF (AddCircle.nV p (if s then b else a) (if s then a + p else b)))
        ((h.aHW s).2.2 t ht)
  · intro xi
    obtain ⟨x, hx, hxi⟩ := h.boundary xi
    exact ⟨x, hx, by simpa only [mem_preimage, apq x (hR.frontier_subset hx)] using hxi⟩
  · intro t ht
    simpa only [aKF] using h.components t ht
theorem cFd.ab3y
    {ι : Type*} {e : ι → Qb X0 V3} {R : Set X0}
    {psi : C(H0, H0)} {a b : ℝ} (h : cFd e R psi a b) :
    kpV e R psi a b := by
  refine ⟨h.geometry.aHW, h.boundary, ?_⟩
  intro t ht
  obtain ⟨n, T, hcover, hdis, aDX⟩ := h.disks t ht
  exact ⟨n, T, hcover, hdis, fun i =>
    ⟨(aDX i).1, (aDX i).2.1, (aDX i).2.2.1, Or.inl (aDX i).2.2.2⟩⟩
theorem cFd.congr
    {ι : Type*} {e : ι → Qb X0 V3} {R : Set X0}
    {phi psi : C(H0, H0)} {a b : ℝ}
    (h : cFd e R phi a b) (hR : IsClosed R)
    (heq : EqOn (q5 psi) (q5 phi) R) :
    cFd e R psi a b := by
  have aKF (T : Set C0) :
      R ∩ aau psi ⁻¹' T = R ∩ aau phi ⁻¹' T := by
    ext x
    by_cases hx : x ∈ R
    · have apq : aau psi x = aau phi x := by
        rw [bBy, heq hx, ← bBy]
      simp only [mem_inter_iff, mem_preimage, apq]
    · simp only [mem_inter_iff, hx, false_and]
  have aqt := h.ab3y.congr hR heq
  refine ⟨⟨aqt.aHW, ?_⟩, aqt.boundary, ?_, ?_⟩
  · intro t ht
    have transfer {S T : Set X0} (hST : S = T)
        (hi : ∀ x : T, Function.Injective (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X0)) x)) :
        ∀ x : S, Function.Injective (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X0)) x) := by
      subst T
      exact hi
    exact transfer (aKF {(t : C0)}) (h.geometry.groups t ht)
  · intro s
    simpa only [aKF] using h.irreducible s
  · intro t ht
    simpa only [aKF] using h.disks t ht
def kpW {ι κ : Type*}
    (e : ι → Qb X0 V3) (d : κ → Qb X0 V3)
    (phi : C(H0, H0)) (R : Set X0) (oF : C(H0, H0)) (a b : ℝ) : Prop :=
  ∃ (psi : C(H0, H0)) (A : Set X0), Qh A ∧ A ⊆ interior R ∧
    (∀ x ∉ A, q5 psi x = q5 phi x) ∧
    rG psi = rG phi ∧
    wM psi = wM phi ∧
    aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
    Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
    Nonempty ((q5 phi).HomotopyRel (q5 psi) (interior R)ᶜ) ∧
    cFd e R psi a b ∧
    EqOn (q5 oF) (q5 psi) R
theorem ab3z
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (geometry : b3M e R phi a b)
    (h : ∀ s : Bool, m96 e d phi
      (R ∩ wM phi ⁻¹'
        AddCircle.nV p (if s then b else a) (if s then a + p else b))) :
    ∃ (oF : C(H0, H0)) (A : Set X0),
      IsCompact A ∧ A ⊆ interior R ∧
      (∀ x ∉ A, q5 oF x = q5 phi x) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 oF) ∧
      Nonempty (phi.HomotopyRel oF B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel oF B0) ∧
      Nonempty ((q5 phi).HomotopyRel (q5 oF) (interior R)ᶜ) ∧
      rG oF = rG phi ∧
      wM oF = wM phi ∧
      ∀ s : Bool,
        let N := R ∩ wM phi ⁻¹'
          AddCircle.nV p (if s then b else a) (if s then a + p else b)
        ∃ u ∈ Ioo (p / 4) (p / 3), ∃ v ∈ Ioo (2 * p / 3) (3 * p / 4),
          (∀ t ∈ ({u, v} : Set ℝ), bVg e N phi (t : C0)) ∧
          cFd e N oF u v ∧
          kpW e d phi N oF u v := by
  classical
  let N := fun s : Bool => R ∩ wM phi ⁻¹'
    AddCircle.nV p (if s then b else a) (if s then a + p else b)
  change ∀ s, m96 e d phi (N s) at h
  choose u hu v hv hreg psi A hA hAN nT fO kJ hPL cWZ ab3A HH terminal using h
  let H := fun s => Classical.choice (HH s)
  obtain ⟨oF, alb, Hphi, dKi, ab3C, ab3D, heq, hAc, hAR, ab3E, G, _⟩ :=
    ab3w phi F psi N A
      (fun s => (geometry.aHW s).1.closed)
      (rrf ha hab hb geometry)
      hA hAN nT hPL fO kJ H (fun _ => inter_subset_left)
  refine ⟨oF, A false ∪ A true, hAc, hAR, ab3E, alb, Hphi, dKi, ⟨G⟩,
    ab3C, ab3D, ?_⟩
  intro s
  exact ⟨u s, hu s, v s, hv s, hreg s,
    (terminal s).congr (geometry.aHW s).1.closed (heq s),
    psi s, A s, hA s, hAN s, nT s, fO s, kJ s, hPL s,
    cWZ s, ab3A s, HH s, terminal s, heq s⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr.ejr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem rnp
    {V α β : Type*} [Qf V] [Qj ℝ V] [FiniteDimensional ℝ V]
    {e : α → Qb X V3} {d : β → Qb X V3}
    {phi : C(H, H)} {M : eEn e d phi} {uv : ℝ × ℝ}
    {m : cp2 M uv} (S : ejr m)
    (hd : aex (Fin 1) (Fin 2) L d)
    (f : C(R, R))
    (cFZ : ∀ x : wQ (ContinuousMap.id H) uv.1 uv.2,
      (f ⟨x, a7n _ _ _ x.property⟩ : X) = S.map x)
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite) (q : V → R)
    (hq : e5 d (fun z => (q z : X)) K.space)
    (hmap : MapsTo (fun z => (q z : X)) K.space
      (wQ (ContinuousMap.id H) uv.1 uv.2)) :
    e5 e (fun z => (f (q z) : X)) K.space := by
  classical
  by_cases hne : K.space.Nonempty
  · obtain ⟨z0, hz0⟩ := hne
    let r : V → wQ (ContinuousMap.id H) uv.1 uv.2 := fun z =>
      if hz : z ∈ K.space then ⟨q z, hmap hz⟩ else ⟨q z0, hmap hz0⟩
    have hrv (z : V) (hz : z ∈ K.space) : (r z : X) = q z := by
      simp only [r, dif_pos hz]
    have hr : e5 d (fun z => (r z : X)) K.space :=
      hq.congr (fun z hz => (hrv z hz).symm)
    let T := dvk uv.1 uv.2 m.ordered m.short
    let G : C(D × C, X) := ⟨fun z => (S.map (T z) : X), by fun_prop⟩
    have hPL := abW7 M.ko8.bh2 hd
      uv.1 uv.2 m.ordered m.short G S.parameter S.abWZ S.abW0 K hK r hr
    apply hPL.congr
    intro z hz
    change (S.map (T (T.symm (r z))) : X) = f (q z)
    rw [T.apply_symm_apply]
    have heq : (⟨r z, a7n _ _ _ (r z).property⟩ : R) = q z :=
      Subtype.ext (hrv z hz)
    exact (cFZ (r z)).symm.trans (congrArg (fun x : R => (f x : X)) heq)
  · have hempty : K.space = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hempty]
    exact ⟨continuousOn_empty _, fun x => False.elim x.property⟩
end PoincareMT.aY.acr.ejr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "First" => Set.ofPred (fun x : P2 => depth 8 x = -1)
local notation "Last" => Set.ofPred (fun x : P2 => depth 8 x = 1)
theorem acu9
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qb X V3} {R : Set X} (F : Bool → Set X)
    (hR : Qh R) (he : j3 e R) (hF : ∀ b, F b ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F true))
    (bt9 : Disjoint (F false) (F true)) {f g : P2 → X}
    (hf : e5 e f Ann) (hg : e5 e g Ann)
    (hfi : InjOn f Ann) (hgi : InjOn g Ann) (hfR : MapsTo f Ann R) (hgR : MapsTo g Ann R)
    (hfp : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (hgp : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (aZ8 : ∀ x ∈ Ann, f x ∈ F false ↔ depth 8 x = -1)
    (a5U : ∀ x ∈ Ann, g x ∈ F false ↔ depth 8 x = -1)
    (bRR : MapsTo f (Ann ∩ Last) (F true)) (cFj : MapsTo g (Ann ∩ Last) (F true))
    (p : X) (hpoint : ((f '' Ann) ∩ (g '' Ann)) ∩ F false = {p})
    (fq : ∀ x ∈ Ann ∩ frontier Ann, f x ∈ g '' Ann →
      ∃ B : aes e (g '' Ann) (f '' Ann) (f x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ Ann \ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) false)) :
    ∃ k : P2 → X, e5 e k Ann ∧ IsEmbedding (fun x : Ann ↦ k x) ∧
      MapsTo k Ann R ∧ EqOn k f (Ann ∩ First) ∧ MapsTo k (Ann ∩ Last) (F true) ∧
      (∀ x ∈ Ann, k x ∈ frontier R ↔ x ∈ frontier Ann) ∧
      (∀ x ∈ Ann, k x ∈ F false ↔ depth 8 x = -1) ∧
      ((k '' Ann) ∩ (g '' Ann)) ∩ F false = {p} ∧
      Ann ∩ k ⁻¹' (g '' Ann) ⊆ Ann ∩ f ⁻¹' (g '' Ann) ∧
      EqOn k f (Ann ∩ k ⁻¹' (g '' Ann)) ∧
      (∀ x ∈ Ann ∩ frontier Ann, k x ∈ g '' Ann →
        ∃ B : aes e (g '' Ann) (k '' Ann) (k x) true,
          (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
          ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0) ∧
      (∀ x ∈ Ann \ frontier Ann, k x ∈ g '' Ann →
        Nonempty (aes e (g '' Ann) (k '' Ann) (k x) false)) ∧
      c8 ℝ (Ann ∩ g ⁻¹' (k '' Ann))
        ((Ann ∩ g ⁻¹' (k '' Ann)) ∩ frontier Ann) ∧
      ∃ H : unitInterval ≃ₜ (Ann ∩ g ⁻¹' (k '' Ann) : Set P2),
        H.f8 ∧ H.symm.f8 ∧ g (H 0) = p ∧ g (H 1) ∈ F true ∧
        (∀ t : unitInterval, g (H t) ∈ frontier R ↔ t = 0 ∨ t = 1) ∧
        (∀ t : unitInterval, g (H t) ∈ F false ↔ t = 0) ∧
        Nat.card (ConnectedComponents (Ann ∩ g ⁻¹' (k '' Ann) : Set P2)) = 1 := by
  obtain ⟨k, hk, hki, hkR, eAn, ger, hkp, dij, dKs, cwq, cpk,
    _, kst, hkb, bFi⟩ :=
    acva F hR he hF aRc bt9
      hf hg hfi hgi hfR hgR hfp hgp aZ8 a5U bRR cFj p hpoint fq hinterior
  have bB0 : InjOn k Ann := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hki.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have aaj : ∀ x ∈ Ann ∩ frontier Ann, k x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (k '' Ann) (k x) true) := by
    intro x hx hxy
    obtain ⟨B, _, _⟩ := hkb x hx hxy
    exact ⟨B⟩
  obtain ⟨hball, u7⟩ := acu7
    F he hk hg bB0 hgi hkp hgp a5U cFj p dKs kst aaj bFi
  exact ⟨k, hk, hki, hkR, eAn, ger, hkp, dij, dKs, cwq, cpk,
    hkb, bFi, hball, u7⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bsa
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem acoJ
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qh R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w/ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w/ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (Q₁ : uY e (P false).vY (j true))
    (hmap : Q₁.map = (P true).map)
    (hdis : Disjoint (P false).wR Q₁.wR)
    (aEU : IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
      (P false).acw))
    (bkR : IsOpen ((Subtype.val : (P false).vY → X) ⁻¹' Q₁.acw)) :
    frontier Q₁.vY =
      (frontier R \ (U.map '' akT r ∪ (P false).acw ∪ (P true).acw)) ∪
      ((⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
        ((P false).agy ∪ (P true).agy)) ∧
    Q₁.vY = R \ (U.map '' akT r ∪ (P false).acw ∪ (P true).acw) := by
  have hr : 0 < r := (hρ false).trans (hρr false)
  have hQ := aht.af0.dKq U hR he hr hr1
  obtain ⟨hc₀,_,hf₀,hi₀,hu₀,_⟩ := (P false).a9y hQ aEU
  obtain ⟨_,_,hf₁,hi₁,hu₁,_⟩ := Q₁.a9y hc₀ bkR
  obtain ⟨cW,o7,_,_,_⟩ :=
    aht.af0.ndW U hR he hr hr1
      (P false) Q₁ hdis hf₀ hf₁ hi₀ hu₀ hi₁ hu₁
  have hopen : Q₁.acw = (P true).acw := by
    simp only [uY.acw,hmap]
  have j6 : Q₁.agy = (P true).agy := by
    simp only [uY.agy,hmap]
  rw [← e5n.eEM,
    ← e5n.eEM,hopen,j6,
    i2k U hR he hw hr1 P F ρ hρ hρr hwρ hmark amI ahi] at cW
  exact ⟨by simpa only [union_assoc] using cW,by simpa only [hopen] using o7⟩
end PoincareMT.aY.dO.Annuli.bsa
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bsa
open aht aht.aAr aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R Q W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X} {j₀ j₁ : V2 → X}
theorem ryw
    (U : af0 e R W S T C D f₀ f₁)
    (P₀ : uY e Q j₀) (P₁ : uY e Q j₁)
    (hR : Qh R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hwr : w/2 < r) (hr1 : r ≤ 1) :
    ∀ i, e5 e (aOc U P₀ P₁ r w i) Rect ∧
      InjOn (aOc U P₀ P₁ r w i) Rect := by
  have hj {f : P2 → X} (hi : IsEmbedding (fun p : Rect => f p)) : InjOn f Rect := by
    intro p hp q hq hpq
    exact congrArg Subtype.val (hi.injective (a₁ := ⟨p,hp⟩) (a₂ := ⟨q,hq⟩) hpq)
  have bNL (i : Bool × Bool) (b : Bool) :
      e5 e (cjw U r (w/2) i b) Rect ∧
        InjOn (cjw U r (w/2) i b) Rect := by
    have h := ney U hR he (by linarith : 0 < w/2) hwr hr1 i b
    exact ⟨h.1,hj h.2.1⟩
  have hcap {j : V2 → X} (P : uY e Q j) (s : ℝ)
      (hs : s ∈ Icc (-1 : ℝ) 1) :
      e5 e (a8t P s) Rect ∧ InjOn (a8t P s) Rect := by
    have h := ej1 P hs
    exact ⟨h.1,hj h.2.1⟩
  intro i
  fin_cases i <;> simp only [aOc,Matrix.cons_val_zero',Matrix.cons_val_succ']
  · exact bNL _ _
  · have h := hcap P₁ (-1/2) (by norm_num)
    exact ⟨(krV h.1 h.2).1,
      (krV h.1 h.2).2.1⟩
  · exact bNL _ _
  · have h := hcap P₀ (1/2) (by norm_num)
    exact ⟨(krV h.1 h.2).1,
      (krV h.1 h.2).2.1⟩
  · exact bNL _ _
  · exact hcap P₁ (1/2) (by norm_num)
  · exact bNL _ _
  · exact hcap P₀ (-1/2) (by norm_num)
theorem krK
    (U : af0 e R W S T C D f₀ f₁)
    (P₀ : uY e Q j₀) (P₁ : uY e Q j₁)
    (hR : Qh R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hwr : w/2 < r) (hr1 : r ≤ 1) :
    (⋃ i, aOc U P₀ P₁ r w i '' Rect) =
      (⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪ (P₀.agy ∪ P₁.agy) := by
  have himage (i : Bool × Bool) (b : Bool) :=
    (ney U hR he (by linarith : 0 < w/2) hwr hr1 i b).2.2.1
  rw [← nek P₀,← nek P₁]
  ext x
  simp only [mem_iUnion,Prod.exists,Fin.exists_fin_succ,Bool.exists_bool,
    aOc,Matrix.cons_val_zero,Matrix.cons_val_succ,
    image_comp,nez.image_eq,himage,mem_union]
  simp only [not_false_eq_true,IsEmpty.exists_iff,false_or,or_false,neg_div]
  tauto
end PoincareMT.aY.dO.Annuli.bsa
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Cyl" => Set.prod (sphere (0 : V2) 1) (Icc (-(1/2 : ℝ)) (1/2))
local notation "Band" => Set.prod (sphere (0 : V2) 1) (Icc (-1 : ℝ) 1)
def cE0 : E →ᴬ[ℝ] E :=
  (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
    ((1/2 : ℝ) • (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap)
@[simp] theorem i14 (p : E) : cE0 p = (p.1,p.2/2) := by
  simp [cE0,div_eq_mul_inv,mul_comm]
theorem eiP {p : E} : cE0 p ∈ Cyl ↔ p ∈ Band := by
  simp only [i14]
  constructor <;> rintro ⟨hz,hs,ht⟩ <;> exact ⟨hz,by linarith,by linarith⟩
theorem rxr
    (H : Cyl ≃ₜ Cyl)
    (rP : ∀ p : Cyl, (p : E).2= -(1/2 : ℝ) ∨ (p : E).2=1/2 → H p=p)
    (p : Cyl) :
    (H p : E).2 ∈ Ioo (-(1/2 : ℝ)) (1/2) ↔
      (p : E).2 ∈ Ioo (-(1/2 : ℝ)) (1/2) := by
  constructor
  · intro hp
    have hlo : (p : E).2 ≠ -(1/2 : ℝ) := by
      intro hz
      rw [rP p (Or.inl hz),hz] at hp
      exact lt_irrefl _ hp.1
    have hhi : (p : E).2 ≠ 1/2 := by
      intro hz
      rw [rP p (Or.inr hz),hz] at hp
      exact lt_irrefl _ hp.2
    exact ⟨lt_of_le_of_ne p.property.2.1 (Ne.symm hlo),lt_of_le_of_ne p.property.2.2 hhi⟩
  · intro hp
    have hlo : (H p : E).2 ≠ -(1/2 : ℝ) := by
      intro hz
      have heq : H p=p := H.injective (rP (H p) (Or.inl hz))
      rw [heq] at hz
      exact (ne_of_gt hp.1) hz
    have hhi : (H p : E).2 ≠ 1/2 := by
      intro hz
      have heq : H p=p := H.injective (rP (H p) (Or.inr hz))
      rw [heq] at hz
      exact (ne_of_lt hp.2) hz
    exact ⟨lt_of_le_of_ne (H p).property.2.1 (Ne.symm hlo),
      lt_of_le_of_ne (H p).property.2.2 hhi⟩
theorem reb
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {Q : Set X} {j : V2 → X}
    (P : uY e Q j)
    (hopen : IsOpen ((Subtype.val : frontier Q → X) ⁻¹'
      (P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2)))))
    (H : Cyl ≃ₜ Cyl) (hH : H.f8)
    (lP : ∀ z (hz : z ∈ Rim), H ⟨(z,0),hz,by norm_num⟩=⟨(z,0),hz,by norm_num⟩)
    (rP : ∀ p : Cyl, (p : E).2= -(1/2 : ℝ) ∨ (p : E).2=1/2 → H p=p) :
    ∃ F : E → X, e5 e F Band ∧ InjOn F Band ∧
      MapsTo F Band (frontier Q) ∧ (∀ z ∈ Rim, F (z,0)=j z) ∧
      IsOpen ((Subtype.val : frontier Q → X) ⁻¹' (F '' (Rim ×ˢ Ioo (-1 : ℝ) 1))) ∧
      (∀ p (hp : p ∈ Band), F p=P.map (H ⟨cE0 p,eiP.mpr hp⟩)) := by
  obtain ⟨h,hh,hvalue⟩ := hH
  obtain ⟨K,hK,hKs⟩ := dvh (show (-1 : ℝ) < 1 by norm_num)
  have jg : fF cE0 Band :=
    ⟨K,hK,hKs,K.wY cE0⟩
  have jU := hh.comp jg (fun _ hp => eiP.mpr hp)
  let F : E → X := P.map ∘ h ∘ cE0
  have oA (p : E) (hp : p ∈ Band) :
      F p=P.map (H ⟨cE0 p,eiP.mpr hp⟩) :=
    congrArg P.map (hvalue ⟨cE0 p,eiP.mpr hp⟩).symm
  have kL : Cyl ⊆ Disk ×ˢ I := by
    intro p hp
    exact ⟨sphere_subset_closedBall hp.1,by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have acj0 : MapsTo (h ∘ cE0) Band (Disk ×ˢ I) := by
    intro p hp
    rw [Function.comp_apply,← hvalue ⟨cE0 p,eiP.mpr hp⟩]
    exact kL (H _).property
  have hPL : e5 e F Band := by
    have hh := P.polyhedral.afH K hK (hKs.symm ▸ jU)
      (fun _ hp => acj0 (hKs.subset hp))
    rw [hKs] at hh
    change e5 e F Band at hh
    exact hh
  have himage : F '' (Rim ×ˢ Ioo (-1 : ℝ) 1) =
      P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2)) := by
    apply Subset.antisymm
    · rintro y ⟨p,hp,rfl⟩
      have hpB : p ∈ Band := ⟨hp.1,Ioo_subset_Icc_self hp.2⟩
      let q : Cyl := ⟨cE0 p,eiP.mpr hpB⟩
      refine ⟨H q,⟨(H q).property.1,?_⟩,(oA p hpB).symm⟩
      apply (rxr H rP q).mpr
      change (cE0 p).2 ∈ Ioo (-(1/2 : ℝ)) (1/2)
      rw [i14]
      constructor <;> linarith [hp.2.1,hp.2.2]
    · rintro y ⟨q,hq,rfl⟩
      let q' : Cyl := ⟨q,hq.1,Ioo_subset_Icc_self hq.2⟩
      let p := H.symm q'
      have hp : (p : E).2 ∈ Ioo (-(1/2 : ℝ)) (1/2) :=
        (rxr H rP p).mp (by simpa [p] using hq.2)
      have hz : ((p : E).1,2*(p : E).2) ∈ Rim ×ˢ Ioo (-1 : ℝ) 1 :=
        ⟨p.property.1,by constructor <;> linarith [hp.1,hp.2]⟩
      refine ⟨((p : E).1,2*(p : E).2),hz,?_⟩
      rw [oA _ ⟨hz.1,Ioo_subset_Icc_self hz.2⟩]
      have heq : (⟨cE0 ((p : E).1,2*(p : E).2),
          eiP.mpr ⟨hz.1,Ioo_subset_Icc_self hz.2⟩⟩ : Cyl)=p := by
        apply Subtype.ext
        simp
      rw [heq,H.apply_symm_apply]
  refine ⟨F,hPL,?_,?_,?_,by rwa [himage],oA⟩
  · intro p hp q hq heq
    rw [oA p hp,oA q hq] at heq
    have hh := P.injective (kL (H _).property) (kL (H _).property) heq
    have abK := congrArg Subtype.val (H.injective (Subtype.ext hh))
    apply Prod.ext
    · simpa only [i14] using congrArg Prod.fst abK
    · have ht := congrArg Prod.snd abK
      simp only [i14] at ht
      linarith
  · intro p hp
    rw [oA p hp]
    exact (P.proper _ (kL (H _).property)).mpr (H _).property.1
  · intro z hz
    rw [oA (z,0) ⟨hz,by norm_num⟩]
    have heq : (⟨cE0 (z,0),eiP.mpr ⟨hz,by norm_num⟩⟩ : Cyl)=
        ⟨(z,0),hz,by norm_num⟩ := by apply Subtype.ext; simp
    rw [heq,lP z hz]
    exact P.central _ (sphere_subset_closedBall hz)
end PoincareMT.aY.dO.Annuli.aqN
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Filter
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
private noncomputable def d0A
    (r w : ℝ) (side b o : Bool) (s : ℝ) : C3 :=
  bEl r (b, if side then !b else b)
    (dvw w 0 1 b (sign o * s, 1 / 2))
private theorem ack4 (r w : ℝ) (side b o : Bool) :
    Qm (d0A r w side b o) := by
  unfold d0A
  simp only [cM5, bEl, bpI]
  fun_prop
private theorem rxE (r w : ℝ) (side b o : Bool) :
    d0A r w side b o 0 =
      ((sign b * r, sign (if side then !b else b) * r), 1 / 2) := by
  simp [d0A, cM5, bEl, bpI]
private theorem ndM {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (b : Bool) :
    sign b * r ∈ Ioo (-1 : ℝ) 1 := by
  cases b <;> simp only [sign, Bool.false_eq_true, if_false, if_true, one_mul, neg_one_mul]
  all_goals constructor <;> linarith
private theorem ndN
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (w : ℝ) (side b o : Bool) :
    d0A r w side b o 0 ∈ interior iG := by
  rw [rxE]
  simp only [iG, interior_prod_eq, interior_Icc]
  exact ⟨⟨ndM hr hr1 b, ndM hr hr1 _⟩, by norm_num⟩
theorem ackQ
    {X ι κ : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R W Q : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X} {j : V2 → X}
    (U : af0 e R W S T C D f₀ f₁) (side : Bool)
    {r w : ℝ} (hr : 0 < r) (hr1 : r < 1) (hw : 0 < w)
    (P : uY e Q j) (hQ : IsClosed Q) (hQR : Q ⊆ R)
    (himage : j '' Disk = (if side then f₁ '' T else f₀ '' S) ∩ Q)
    (o : Bool → Bool)
    (amI : ∀ b t, t ∈ I → ∀ s ∈ Icc (-1 : ℝ) 1,
      P.map (a2l b t, s) = aIW U r w 0 1 side b (sign (o b) * s, t))
    (E : κ → Qb X C3)
    (hcover : ∀ x ∈ (if side then f₁ '' T else f₀ '' S) \ frontier R,
      ∃ i, x ∈ (E i).source)
    (hpair : ∀ i y, y ∈ (E i).source →
      (y ∈ (if side then f₁ '' T else f₀ '' S) \ frontier R ↔ (E i y).2 = 0))
    (lV : ∀ i k (x : ((if side then f₁ '' T else f₀ '' S) \ frontier R : Set X)),
      (x : X) ∈ (E i).source ∩ (E k).source →
        ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
          EqOn (fun y => SignType.sign (E i y).2) (fun y => SignType.sign (E k y).2) V) :
    o false = o true := by
  let B := Disk ∩ j ⁻¹' (frontier R)ᶜ
  let F := fun z : B × ℝ => P.map (z.1, z.2)
  let G := gdX U side
  obtain ⟨ν, _, hν⟩ := ackT
    P hQ hQR himage E hcover hpair lV
  obtain ⟨μ, hμ, hgμ⟩ := ack1
    U side E hcover hpair lV
  obtain ⟨K, hKs, _, hKv, afBh, ga9⟩ :=
    ack6 U side
  have kF : (1 / 2 : ℝ) ∈ I := by norm_num
  have lW (b : Bool) : a2l b (1 / 2) ∈ Disk :=
    sphere_subset_closedBall (i1Y kF)
  have aar (b : Bool) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
      P.map (a2l b (1 / 2), s) = U.map (d0A r w side b (o b) s) :=
    amI b (1 / 2) kF s hs
  have hcenter (b : Bool) :
      j (a2l b (1 / 2)) = U.map (d0A r w side b (o b) 0) :=
    (P.central _ (lW b)).symm.trans (aar b 0 (by norm_num))
  have hpB (b : Bool) : a2l b (1 / 2) ∈ B := by
    refine ⟨lW b, ?_⟩
    intro cW
    exact disjoint_left.mp (rxF U)
      ⟨_, ndN hr hr1 w side b (o b), (hcenter b).symm⟩ cW
  let p (b : Bool) : B := ⟨a2l b (1 / 2), hpB b⟩
  let q (b : Bool) : eEL :=
    ⟨(sign b * r, 1 / 2), ndM hr hr1 b, by norm_num⟩
  have ae8 (b : Bool) :
      c57 side ((q b).val, 0) =
        d0A r w side b (o b) 0 := by
    rw [rxE]
    cases side <;> cases b <;> simp [c57, q, sign]
  have hF : Ql F (univ ×ˢ Ioo (-1 : ℝ) 1) :=
    P.polyhedral.continuousOn.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨z.1.property.1, hz.2.1.le, hz.2.2.le⟩)
  have acM (b : Bool) : ν = SignType.sign (w * sign (o b)) * μ := by
    have hF0 : F (p b, 0) = U.map (d0A r w side b (o b) 0) :=
      aar b 0 (by norm_num)
    have hbase : F (p b, 0) = G (q b, 0) := by
      rw [hF0]
      change _ = U.map (c57 side ((q b).val, 0))
      rw [ae8 b]
    have hS : F (p b, 0) ∈ (if side then f₁ '' T else f₀ '' S) \ frontier R := by
      change P.map (a2l b (1 / 2), 0) ∈ _
      rw [P.central _ (lW b)]
      exact ⟨(himage.subset (mem_image_of_mem j (lW b))).1, (hpB b).2⟩
    have hK : F (p b, 0) ∈ K.source := by
      rw [hKs, hF0]
      exact mem_image_of_mem _ (ndN hr hr1 w side b (o b))
    have hFe : ∀ᶠ s in 𝓝 (0 : ℝ),
        d0A r w side b (o b) s ∈ interior iG :=
      (ack4 r w side b (o b)).continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds (ndN hr hr1 w side b (o b)))
    have iZg : ∀ᶠ s in 𝓝 (0 : ℝ), (K (F (p b, s))).2 = (w * sign (o b)) * s := by
      filter_upwards [hFe, Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1)] with s hs cQ
      change (K (P.map (a2l b (1 / 2), s))).2 = _
      rw [aar b s ⟨cQ.1.le, cQ.2.le⟩, hKv _ hs]
      change cW1 side (d0A r w side b (o b) s) = _
      rw [d0A, ackj]
      ring
    have hGe : ∀ᶠ s in 𝓝 (0 : ℝ), (q b, s) ∈ i16 side :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        ((ndK side).mem_nhds (ndL side (q b)))
    have gO4 : ∀ᶠ s in 𝓝 (0 : ℝ), (K (G (q b, s))).2 = s := by
      filter_upwards [hGe] with s hs
      change (K (U.map (c57 side ((q b).val, s)))).2 = s
      rw [hKv _ hs]
      exact ackY side _
    exact ack3 E hpair lV K
      (fun y hy => (ga9 y hy).symm) F G (p b) (q b)
      (hF.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, by norm_num⟩))
      ((rxB U side).continuousAt
        ((ndK side).mem_nhds (ndL side (q b))))
      hbase hS hK ν μ (hν (p b)) (hgμ (q b)) (w * sign (o b)) iZg gO4
  have heq := mul_right_cancel₀ hμ ((acM false).symm.trans (acM true))
  rw [sign_mul, sign_mul, sign_pos hw, one_mul, one_mul] at heq
  cases h0 : o false <;> cases h1 : o true <;> simp_all [sign]
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem fyA.ackn
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {Q : Set X} {j : V2 → X}
    {P : uY e Q j} {F : P2 → X} {b : Bool}
    (L : fyA P F (a2l b)) :
    ∃ w : ℝ, 0 < w ∧ w ≤ L.width ∧
      ∀ p ∈ parameter w, 0 < sign b * (L.coordinates p).1 0 := by
  let f : J × I → E := fun z => L.coordinates (L.width * (z.2 : ℝ),(z.1 : ℝ))
  have hf : Qm f := L.bno.continuousOn.comp_continuous
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp continuous_fst)) (by
        intro z
        refine ⟨?_,z.1.property⟩
        constructor <;> nlinarith [z.2.property.1,z.2.property.2,L.positive])
  let O : Set E := {z | 0 < sign b * z.1 0}
  have hO : IsOpen O := isOpen_lt continuous_const
    (continuous_const.mul ((continuous_apply 0).comp continuous_fst))
  have hbase (t : J) : f (t,⟨0,by norm_num⟩) ∈ O := by
    change 0 < sign b * (L.coordinates (L.width*0,(t : ℝ))).1 0
    rw [mul_zero,L.center t t.property]
    cases b <;> norm_num [a2l,sign]
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨a,ha,a8q,aG1⟩ := hf.ciJ hO hbase
  refine ⟨L.width*a,mul_pos L.positive ha,?_,?_⟩
  · nlinarith [L.positive]
  · intro p hp
    have hpa : p.1 / L.width ∈ Icc (-a) a := by
      constructor
      · apply (le_div_iff₀ L.positive).mpr
        nlinarith [hp.1.1]
      · apply (div_le_iff₀ L.positive).mpr
        nlinarith [hp.1.2]
    have hpI : p.1 / L.width ∈ I := by
      constructor <;> linarith [hpa.1,hpa.2]
    have hh := aG1 ⟨p.2,hp.2⟩ ⟨p.1/L.width,hpI⟩ (abs_le.mpr hpa)
    change 0 < sign b * (L.coordinates (L.width*(p.1/L.width),p.2)).1 0 at hh
    simpa [mul_div_cancel₀ _ L.positive.ne'] using hh
theorem fyA.acjL
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {Q : Set X} {j : V2 → X}
    {P : uY e Q j} {F : P2 → X} {b : Bool}
    (L : fyA P F (a2l b)) :
    ∃ (w : ℝ) (g : P2 → P2), 0 < w ∧ w ≤ L.width ∧
      fF g (parameter w) ∧ InjOn g (parameter w) ∧
      MapsTo g (parameter w) (Ioo (-(1/2 : ℝ)) (3/2) ×ˢ Ioo (-(1/2 : ℝ)) (1/2)) ∧
      (∀ t ∈ J, g (0,t) = (t,0)) ∧
      (∀ p ∈ parameter w, P.map (aEg b (g p).1,(g p).2) = F p) ∧
      (∀ p ∈ parameter w, (g p).2=0 ↔ p.1=0) := by
  obtain ⟨w,hw,hwL,lC⟩ := L.ackn
  have hsub : parameter w ⊆ parameter L.width := fun p hp =>
    ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,hp.2⟩
  have hball := (aa2 (by linarith : -w < w)).prod
    (aa2 (show (0 : ℝ) < 1 from zero_lt_one))
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hball
  have hq : fF L.coordinates (parameter w) := by
    simpa only [hKs,parameter] using L.bno.restrict K hK (hKs.subset.trans hsub)
  let g : P2 → P2 := fun p => (cdh b (L.coordinates p).1,(L.coordinates p).2)
  have hg : fF g (parameter w) :=
    (reo (hq.postcomp (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap) b).prod_mk
      (hq.postcomp (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap)
  have wL (p : P2) (hp : p ∈ parameter w) :
      (aEg b (g p).1,(g p).2) = L.coordinates p :=
    Prod.ext (kma b (L.mapsTo (hsub hp)).1 (lC p hp)) rfl
  refine ⟨w,g,hw,hwL,hg,?_,?_,?_,?_,?_⟩
  · intro p hp q hq heq
    apply L.injective (hsub hp) (hsub hq)
    exact (wL p hp).symm.trans ((congrArg (fun z : P2 => (aEg b z.1,z.2)) heq).trans
      (wL q hq))
  · intro p hp
    exact ⟨m1a b (L.mapsTo (hsub hp)).1 (lC p hp),(L.mapsTo (hsub hp)).2⟩
  · intro t ht
    dsimp [g]
    rw [L.center t ht]
    exact Prod.ext (kmb b ht) rfl
  · intro p hp
    rw [wL p hp]
    exact L.physical p (hsub hp)
  · intro p hp
    exact L.zero_iff p (hsub hp)
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr aef
local notation "V2" => (Fin 2 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "Phase" => Icc (-(1/2 : ℝ)) (3/2)
@[simp] theorem i10 (b : Bool) : aEg b (-(1/2 : ℝ)) = ![0,-1] := by
  ext i
  fin_cases i <;> norm_num [aEg]
@[simp] theorem i11 (b : Bool) : aEg b (3/2 : ℝ) = ![0,1] := by
  ext i
  fin_cases i <;> norm_num [aEg]
theorem rxo (b : Bool) {t : ℝ} (ht : t ∈ Phase) :
    cdh b (aEg b t) = t := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h,i10]
    norm_num [cdh]
  · rcases ht.2.lt_or_eq with h' | h'
    · exact ree b ⟨h,h'⟩
    · rw [h',i11]
      norm_num [cdh]
theorem gYX (b : Bool) {t : ℝ} (ht : t ∈ Phase) :
    aEg b t ∈ Rim ∧ 0 ≤ sign b * aEg b t 0 := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h,i10]
    constructor
    · rw [← aBM.toRectangle_rim_iff,
        cji zero_le_one zero_le_one]
      left; left
      norm_num [aBM.toRectangle_apply]
    · simp
  · rcases ht.2.lt_or_eq with h' | h'
    · exact ⟨(e3S b ⟨h,h'⟩).1,(e3S b ⟨h,h'⟩).2.le⟩
    · rw [h',i11]
      constructor
      · rw [← aBM.toRectangle_rim_iff,
          cji zero_le_one zero_le_one]
        left; right
        norm_num [aBM.toRectangle_apply]
      · simp
theorem ndG (b : Bool) : InjOn (aEg b) Phase := by
  intro t ht s hs heq
  exact (rxo b ht).symm.trans
    ((congrArg (cdh b) heq).trans (rxo b hs))
theorem krk (b : Bool) :
    aEg b '' Phase = Rim ∩ {z | 0 ≤ sign b * z 0} := by
  apply Subset.antisymm
  · rintro z ⟨t,ht,rfl⟩
    exact gYX b ht
  · rintro z ⟨hz,hn⟩
    change 0 ≤ sign b * z 0 at hn
    rcases hn.eq_or_lt with h | h
    · have hz0 : z 0=0 := by cases b <;> simpa [sign] using h.symm
      have hf := (aBM.toRectangle_rim_iff z).mpr hz
      rw [cji zero_le_one zero_le_one] at hf
      simp only [aBM.toRectangle_apply,hz0,zero_add,mem_union,mem_prod,
        mem_singleton_iff] at hf
      rcases hf with (h | h) | (h | h)
      · refine ⟨-(1/2 : ℝ),by norm_num,?_⟩
        rw [i10]
        ext i
        fin_cases i
        · exact hz0.symm
        · dsimp; linarith [h.2]
      · refine ⟨3/2,by norm_num,?_⟩
        rw [i11]
        ext i
        fin_cases i
        · exact hz0.symm
        · dsimp; linarith [h.2]
      · norm_num at h
      · norm_num at h
    · exact ⟨cdh b z,Ioo_subset_Icc_self (m1a b hz h),kma b hz h⟩
theorem acju : (aEg false '' Phase) ∪ (aEg true '' Phase) = Rim := by
  rw [krk,krk]
  ext z
  simp only [mem_union,mem_inter_iff,mem_ofPred_eq,sign,Bool.false_eq_true,if_false,
    if_true,one_mul,neg_one_mul]
  constructor
  · exact fun h => h.elim And.left And.left
  · intro hz
    rcases le_total 0 (z 0) with h | h
    · exact Or.inl ⟨hz,h⟩
    · exact Or.inr ⟨hz,neg_nonneg.mpr h⟩
theorem acjv : (aEg false '' Phase) ∩ (aEg true '' Phase) =
    ({![0,-1],![0,1]} : Set V2) := by
  rw [krk,krk]
  ext z
  constructor
  · rintro ⟨⟨hz,hn⟩,⟨_,hm⟩⟩
    change 0 ≤ sign false * z 0 at hn
    change 0 ≤ sign true * z 0 at hm
    simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] at hn hm
    have hz0 : z 0=0 := le_antisymm (neg_nonneg.mp hm) hn
    have hf := (aBM.toRectangle_rim_iff z).mpr hz
    rw [cji zero_le_one zero_le_one] at hf
    simp only [aBM.toRectangle_apply,hz0,zero_add,mem_union,mem_prod,
      mem_singleton_iff] at hf
    rcases hf with (h | h) | (h | h)
    · left
      ext i
      fin_cases i
      · exact hz0
      · dsimp; linarith [h.2]
    · right
      ext i
      fin_cases i
      · exact hz0
      · dsimp; linarith [h.2]
    · norm_num at h
    · norm_num at h
  · rintro (rfl | rfl)
    · have hf := gYX false (t := -(1/2 : ℝ)) (by norm_num)
      have ht := gYX true (t := -(1/2 : ℝ)) (by norm_num)
      simpa only [i10,mem_inter_iff,mem_ofPred_eq] using And.intro hf ht
    · have hf := gYX false (t := 3/2) (by norm_num)
      have ht := gYX true (t := 3/2) (by norm_num)
      simpa only [i11,mem_inter_iff,mem_ofPred_eq] using And.intro hf ht
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "H" => Icc (-(1/2 : ℝ)) (1/2)
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem krL
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qh R) (he : j3 e R)
    {r a : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1)
    {j : V2 → X} (P : uY e (R \ U.map '' akT r) j)
    (F : V2 × ℝ → X)
    (hmark : ∀ z ∈ Rim, ∀ s ∈ J, P.map (z,s) = F (z,a*s))
    (ahi : ∀ z ∈ Rim, ∀ s ∈ J,
      F (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    {p : P2} (hp : p ∈ bRo) {t : ℝ} (ht : t ∈ I) :
    a40 P (p,t) ∈ U.map '' aS6 r ↔
      ∃ b : Bool, p.1 = if b then 0 else 1 := by
  have hpD := krM.1 (show (p,t) ∈ bRo ×ˢ I from ⟨hp,ht⟩)
  have hs : p.2 ∈ J := ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have has : a*p.2 ∈ J := by constructor <;> nlinarith [hs.1,hs.2]
  constructor
  · intro hmem
    have hout := (cW2 P).2.2.1 (show (p,t) ∈ bRo ×ˢ I from ⟨hp,ht⟩)
    have ayS : a40 P (p,t) ∈ U.map '' arn r :=
      (aht.af0.ejZ U hr hr1).subset ⟨hmem,hout.2⟩
    have cW : a40 P (p,t) ∈ frontier (R \ U.map '' akT r) := by
      rw [aht.af0.dvz U hR he hr hr1]
      exact Or.inr ayS
    have hz : aBM.bBz (p.1,t) ∈ Rim :=
      (P.proper _ ⟨hpD.1,hs⟩).mp cW
    have hF : F (aBM.bBz (p.1,t),a*p.2) ∈ U.map '' arn r := by
      rw [← hmark _ hz _ hs]
      exact ayS
    obtain ⟨b,u,hu,hzu⟩ := (ahi _ hz _ has).mp hF
    refine ⟨b,?_⟩
    have hx := congrFun hzu 0
    cases b <;> simp [aBM.bBz,aCo,sign] at hx ⊢ <;> linarith
  · rintro ⟨b,hb⟩
    have ayS : P.map (aCo b t,p.2) ∈ U.map '' arn r := by
      rw [hmark _ (e5l b ht) _ hs]
      exact (ahi _ (e5l b ht) _ has).mpr ⟨b,t,ht,rfl⟩
    have hv : a40 P (p,t) = P.map (aCo b t,p.2) := by
      rw [show p = (if b then 0 else 1,p.2) from Prod.ext hb rfl]
      exact i2i P b p.2 t
    rw [hv]
    exact image_mono (b3Q r) ayS
theorem nea
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qh R) (he : j3 e R)
    {r ρ w : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr1 : r ≤ 1)
    (hw : 0 < w) (hwρ : w/ρ ≤ 1)
    {j : V2 → X} (P : uY e (R \ U.map '' akT r) j)
    (F : V2 × ℝ → X) (side : Bool)
    (hmark : ∀ z ∈ Rim, ∀ s ∈ J, P.map (z,s) = F (z,(w/ρ)*s))
    (amI : ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F (aCo b t,s) = aIW U r ρ 0 1 side b (s,t))
    (ahi : ∀ z ∈ Rim, ∀ s ∈ J,
      F (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    {q p : P2} (hq : q ∈ bbB r) (hp : p ∈ bRo)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    U.map (q,s) = a40 P (p,t) ↔
      ∃ b : Bool, p.1 = (if b then 0 else 1) ∧
        q = bpI r (b,if side then !b else b) (w*(sign b*p.2)) ∧ s = t := by
  have hwr : w/2 < r := by
    have h := (div_le_iff₀ hρ).mp hwρ
    linarith
  have u6 := acmH P F U r side hρ hw hwρ hmark amI
  have sW (b : Bool) :
      (bpI r (b,if side then !b else b) (w*(sign b*p.2)),t) ∈ aS6 r := by
    apply b3Q r
    apply ejY (by linarith : 0 ≤ w/2) hwr.le (b,if side then !b else b)
    exact ⟨gY0 (by linarith : 0 ≤ w/2) _ (by
      cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
      all_goals constructor <;> nlinarith [hp.2.1,hp.2.2]),ht⟩
  constructor
  · intro heq
    have hmem : a40 P (p,t) ∈ U.map '' aS6 r := ⟨(q,s),⟨hq,hs⟩,heq⟩
    obtain ⟨b,hb⟩ := (krL U hR he (hρ.trans hρr) hr1
      (div_pos hw hρ) hwρ P F hmark ahi hp ht).mp hmem
    have hval : a40 P (p,t) = a2n U r (b,if side then !b else b)
        (w*(sign b*p.2),t) := by
      rw [show p = (if b then 0 else 1,p.2) from Prod.ext hb rfl]
      exact u6 b t ht p.2 hp.2
    have hinj := (aht.af0.ej0 U (hρ.trans hρr) hr1).2.1
    have hqt := hinj ⟨hq,hs⟩ (sW b) (heq.trans hval)
    exact ⟨b,hb,congrArg Prod.fst hqt,congrArg Prod.snd hqt⟩
  · rintro ⟨b,hb,hq',hst⟩
    subst s
    rw [hq',show p = (if b then 0 else 1,p.2) from Prod.ext hb rfl]
    exact (u6 b t ht p.2 hp.2).symm
theorem acmI
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qh R) (he : j3 e R)
    {r ρ w : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr1 : r ≤ 1)
    (hw : 0 < w) (hwρ : w/ρ ≤ 1)
    {j : V2 → X} (P : uY e (R \ U.map '' akT r) j)
    (F : V2 × ℝ → X) (side : Bool)
    (hmark : ∀ z ∈ Rim, ∀ s ∈ J, P.map (z,s) = F (z,(w/ρ)*s))
    (amI : ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F (aCo b t,s) = aIW U r ρ 0 1 side b (s,t))
    (ahi : ∀ z ∈ Rim, ∀ s ∈ J,
      F (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    {q p : P2} (hq : q ∈ bbB r) (hp : p ∈ bRo)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    U.map (q,s) = a40 P (p,t) ↔
      U.map (q,0) = a40 P (p,0) ∧ s = t := by
  have h := nea U hR he hρ hρr hr1 hw hwρ P F side
    hmark amI ahi hq hp hs ht
  have h₀ := nea U hR he hρ hρr hr1 hw hwρ P F side
    hmark amI ahi hq hp (by norm_num : (0 : ℝ) ∈ I) (by norm_num : (0 : ℝ) ∈ I)
  rw [h,h₀]
  constructor
  · rintro ⟨b,hb,hq,hst⟩
    exact ⟨⟨b,hb,hq,rfl⟩,hst⟩
  · rintro ⟨⟨b,hb,hq,_⟩,hst⟩
    exact ⟨b,hb,hq,hst⟩
end PoincareMT.aY.dO.Annuli.bgt
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bw8
open aht aht.aAr aqN aef bsa
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem acmV
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qh R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w / ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w / ρ b) * s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J))) :
    Disjoint ((⋃ i : Bool × Bool, U.map '' panel r (w / 2) i) ∪
      ((P false).agy ∪ (P true).agy))
      (U.map '' akT r ∪ (P false).acw ∪ (P true).acw) := by
  have hr : 0 < r := (hρ false).trans (hρr false)
  have acmW := i2k U hR he hw hr1 P F ρ
    hρ hρr hwρ hmark amI ahi
  have hclosed (b : Bool) : (P b).wR ⊆ (P b).map '' (Disk ×ˢ J) := by
    apply image_mono
    rintro z ⟨hz,hs⟩
    exact ⟨hz, by constructor <;> linarith [hs.1,hs.2]⟩
  have hopen (b : Bool) : (P b).acw ⊆ (P b).map '' (Disk ×ˢ J) :=
    (image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)).trans (hclosed b)
  have j6 (b : Bool) : (P b).agy ⊆ (P b).map '' (Disk ×ˢ J) :=
    (P b).b7A.symm.subset.trans (sdiff_subset.trans (hclosed b))
  have ryH (b : Bool) {x : X} (hx : x ∈ (P b).agy) :
      x ∉ U.map '' akT r := by
    obtain ⟨z,hz,rfl⟩ := j6 b hx
    exact ((P b).inside hz).2
  have ryI (b : Bool) {x : X} (hx : x ∈ (P b).agy) :
      x ∉ (P b).acw := ((P b).b7A.symm.subset hx).2
  apply disjoint_left.mpr
  intro x hx xQ
  rcases hx with hx | hx
  · have hp := acmW.symm.subset hx
    have ht := (aht.af0.ejZ U hr hr1).symm.subset hp.1
    rcases xQ with (hxT | hx₀) | hx₁
    · exact ht.2 hxT
    · exact hp.2 (Or.inl hx₀)
    · exact hp.2 (Or.inr hx₁)
  · rcases hx with hx₀ | hx₁
    · rcases xQ with (hxT | ho₀) | ho₁
      · exact ryH false hx₀ hxT
      · exact ryI false hx₀ ho₀
      · exact disjoint_left.mp hdis (j6 false hx₀) (hopen true ho₁)
    · rcases xQ with (hxT | ho₀) | ho₁
      · exact ryH true hx₁ hxT
      · exact disjoint_left.mp hdis (hopen false ho₀) (j6 true hx₁)
      · exact ryI true hx₁ ho₁
end PoincareMT.aY.dO.Annuli.bw8
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}} (C : bhy A.carrier)
  (f g : e8 → A.carrier)
noncomputable def bwG (p : e8) : A.carrier :=
  ciB C f g (p.1, toIcoMod (by norm_num : (0 : ℝ) < 4) 0 p.2)
theorem gQe (z : aZ) (t : ℝ) (n : ℤ) :
    bwG C f g (z, t + n • (4 : ℝ)) =
      bwG C f g (z, t) := by
  simp only [bwG, toIcoMod_add_zsmul]
theorem f5g {p : e8}
    (hp : p.2 ∈ Ico (0 : ℝ) 4) :
    bwG C f g p = ciB C f g p := by
  unfold bwG
  rw [(toIcoMod_eq_self (by norm_num : (0 : ℝ) < 4)).mpr (by simpa using hp)]
theorem iLq {p : e8}
    (hp : p.2 ∈ Ioo (-1 : ℝ) 1) : bwG C f g p = f p := by
  by_cases ht : 0 ≤ p.2
  · rw [f5g C f g ⟨ht, by linarith [hp.2]⟩,
      iLr C f g hp.2]
  · have aOw : p.2 < 0 := lt_of_not_ge ht
    have hmod : toIcoMod (by norm_num : (0 : ℝ) < 4) 0 p.2 = 4 + p.2 := by
      apply (toIcoMod_eq_iff (by norm_num : (0 : ℝ) < 4)).mpr
      refine ⟨⟨by linarith [hp.1], by linarith⟩, -1, ?_⟩
      simp only [neg_smul, one_smul]
      ring
    rw [bwG, hmod,
      iLs C f g (by linarith [hp.1])]
    congr 1
    apply Prod.ext
    · rfl
    · change 4 + p.2 - 4 = p.2
      ring
theorem mBf {p : e8}
    (hp : p.2 ∈ Ioo (1 : ℝ) 3) :
    bwG C f g p = g (p.1, 2 - p.2) := by
  rw [f5g C f g ⟨by linarith [hp.1], by linarith [hp.2]⟩,
    iLt C f g hp]
theorem mBg (z : aZ) :
    bwG C f g (z, 1) = C.collar (z, 0) := by
  rw [f5g C f g (by norm_num), mBh]
theorem aaen {p : e8}
    (hp : p.2 ∈ Ico (0 : ℝ) 4) :
    bwG C f g =ᶠ[𝓝 p] ciB C f g := by
  rcases eq_or_lt_of_le hp.1 with ht | ht
  · filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
      (show p.2 ∈ Ioo (-1 : ℝ) 1 by rw [← ht]; norm_num)] with x hx
    rw [iLq C f g hx, iLr C f g hx.2]
  · filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
      (show p.2 ∈ Ioo (0 : ℝ) 4 from ⟨ht, hp.2⟩)] with x hx
    exact f5g C f g ⟨hx.1.le, hx.2⟩
theorem aaee
    (bap : ∀ p : e8, p.2 ∈ Icc (0 : ℝ) 4 →
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (ciB C f g) p) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (bwG C f g) := by
  intro p
  let n := toIcoDiv (by norm_num : (0 : ℝ) < 4) 0 p.2
  let D := f5f 1 (-(n • (4 : ℝ))) (by norm_num)
  have hD : (D p).2 ∈ Ico (0 : ℝ) 4 := by
    change 1 * p.2 + -(n • (4 : ℝ)) ∈ Ico (0 : ℝ) 4
    simpa only [one_mul, ← sub_eq_add_neg, zero_add] using
      sub_toIcoDiv_zsmul_mem_Ico (by norm_num : (0 : ℝ) < 4) 0 p.2
  have hl := (bap (D p) (Ico_subset_Icc_self hD)).congr_of_eventuallyEq
    (aaen C f g hD)
  apply ((D.isLocalDiffeomorph p).comp (𝓡 3) A.carrier hl).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro x
  change bwG C f g x =
    bwG C f g (x.1, 1 * x.2 + -(n • (4 : ℝ)))
  rw [one_mul, ← neg_smul]
  exact (gQe C f g x.1 x.2 (-n)).symm
theorem aaeg
    (hf : f '' (univ ×ˢ Ioo (-1 : ℝ) 1) = C.ayh)
    (hg : g '' (univ ×ˢ Ioo (-1 : ℝ) 1) = C.aGn) :
    Function.Surjective (bwG C f g) := by
  intro y
  have hy : y ∈ C.ayh ∪ C.aGn ∪ C.sphere := C.cover.symm ▸ mem_univ y
  rcases hy with (hy | hy) | hy
  · obtain ⟨p, hp, rfl⟩ := hf.symm ▸ hy
    exact ⟨p, iLq C f g hp.2⟩
  · obtain ⟨p, hp, rfl⟩ := hg.symm ▸ hy
    refine ⟨(p.1, 2 - p.2), ?_⟩
    rw [mBf C f g
      ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩]
    simp only [sub_sub_cancel, Prod.mk.eta]
  · obtain ⟨p, hp, rfl⟩ := C.c1S.symm ▸ hy
    have hp0 : p.2 = 0 := hp.2
    refine ⟨(p.1, 1), ?_⟩
    rw [mBg C f g]
    congr 1
    exact Prod.ext rfl hp0.symm
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem aaav
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
    (x : azS F T hT) {U : Set aqG.{u}.carrier}
    (hU : IsOpen U) (hconnected : IsConnected U)
    (E : ak4 aqG.{u}
      (av7 (dHs F T hT) x) U univ)
    (f : b2U F T hT P x → aZ → aqG.{u}.carrier)
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (f i))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j)))
    (afW : frontier U = ⋃ i, range (f i))
    (c : b2U F T hT P x →
      OpenPartialHomeomorph e8 aqG.{u}.carrier)
    (hc : ∀ i, ContMDiffOn CylModel (𝓡 3) ∞ (c i) (c i).source)
    (hci : ∀ i, ContMDiffOn (𝓡 3) CylModel ∞ (c i).symm (c i).target)
    (δ : b2U F T hT P x → ℝ) (hδ : ∀ i, 0 < δ i)
    (hsource : ∀ i, univ ×ˢ Ioo (-δ i) (δ i) ⊆ (c i).source)
    (hzero : ∀ i z, c i (z, 0) = f i z)
    (mo : ∀ i (z : aZ) (s : ℝ), 0 < s → s < δ i →
      c i (z, s) ∈ U)
    (acM : ∀ i (z : aZ) (s : ℝ), 0 < s → s < δ i →
      (E.map (c i (z, s))).val.val = (P i.val).collar (z, s)) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    ∃ d : Diffeomorph (𝓡 3) (𝓡 3) aqG.{u}.carrier A.carrier ∞,
      (∀ y ∈ U, d y = fr7 F T hT P x (E.map y)) ∧
      Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  classical
  let A := av7 (aN6 F T hT P)
    (azT F T hT P x)
  obtain ⟨B, r, hr, _, f4W, hUB, mz8⟩ :=
    aaaw hU hconnected f hf hdisjoint afW
      c hc hci δ hδ hsource hzero mo
  obtain ⟨d, hd, _⟩ := kak F T hT P x
    aqG E B f4W hUB (fun i => c i) r δ (fun i => (hr i).1) hδ mz8 acM
  have hcompact : IsCompact (univ : Set A.carrier) := by
    rw [← image_univ_of_surjective d.surjective]
    apply IsCompact.image _ d.contMDiff.continuous
    change IsCompact (univ : Set (ULift.{u} vG))
    exact isCompact_univ
  let e : Diffeomorph (𝓡 3) (𝓡 3) aqG.{u}.carrier vG ∞ := {
    toEquiv := (Homeomorph.ulift : aqG.{u}.carrier ≃ₜ vG).toEquiv
    contMDiff_toFun := dfG vG
    contMDiff_invFun := dfF vG }
  refine ⟨d, ?_, ⟨kaw A cwc iKW
    (d.symm.trans e) hcompact (eA1 _ _)
    (qGn iKW)⟩,
    ⟨(fsb A).toAssembly⟩⟩
  intro y hy
  exact hd y hy
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
theorem z7O
    (N : aKf.{u}) (F : kW.{u})
    (hF : ayj F) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (hcount : (F.event T hT).w6 = 0)
    (hepsilon : 2 * F.parameters.epsilon ≤ N.l8) :
    Nonempty (fqC F T hT) := by
  classical
  let P := fun i => Classical.choice (qEW F T hT i)
  obtain ⟨n, D, hc, hn, hs, ⟨S⟩⟩ :=
    z7P F T hT P N hF hcount
      (aBZ N F hepsilon)
  exact z7Q F T hT P hcount D hc hn hs S
end PoincareMT.M38
end
