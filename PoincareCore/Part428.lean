/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Maps.Proper.Basic
import PoincareCore.Part425
import PoincareCore.Part426
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => MeasurableSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => BorelSpace
local notation:max "Qg" => ContDiff
local notation:max "Qh" => TangentSpace
local notation:max "Qi" => OpenPartialHomeomorph
local notation:max "Qj" => Continuous
local notation:max "Qk" => IsCompact
local notation:max "Ql" => ContMDiffOn
local notation:max "Qm" => ContMDiff
local notation:max "Qn" => ContDiffOn
local notation:max "Qo" => NormedAddCommGroup
local notation:max "Qp" => ContinuousOn
local notation:max "Qq" => PreconnectedSpace
local notation:max "Qr" => ConnectedSpace
local notation:max "Qs" => SimplyConnectedSpace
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
variable {n : ℕ} {M : Type*} [Qa M] [T2Space M] [CompactSpace M]
  [Qc (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
set_option maxHeartbeats 1400000 in
theorem uwK (D : aO g) (A : agw g c0 c1)
    {r : ℝ} (hr : 0 < r) (ai4 : A.area = aMt g c0 c1)
    (hAc : ContMDiffOn (𝓡 2) (𝓡 n) 1 A.map S)
    (hAi : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    (c : Bool → ℝ → M) (sigma : Bool → ℝ → ℝ)
    (hc : ∀ u, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (c u))
    (hcv : ∀ u s, jV (n := n) (c u) s ≠ 0)
    (oO : ∀ u, ContDiff ℝ 1 (sigma u)) (hmono : ∀ u, Monotone (sigma u))
    (htrace : ∀ u s, A.map (g8 s (if u then 1 else 0)) = c u (sigma u s)) :
    let kappa := fun u s => (g.cV (c u s) (jV (n := n) (c u) s))⁻¹ •
      adf D (c u)
        (fun y => (g.cV (c u y) (jV (n := n) (c u) y))⁻¹ •
          jV (n := n) (c u) y) s
    let B := fun (u : Bool) theta =>
      let p := g8 theta (if u then 1 else 0)
      (if u then -1 else 1) * g.inner (A.map p) (kappa u (sigma u theta))
        (mfderivWithin (𝓡 2) (𝓡 n) A.map S p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    let L := fun (u : Bool) (h theta : ℝ) =>
      (if u then 1 else -1) *
        fderiv ℝ (fun p => Real.log (xZ g A.map p 0 0))
          (g8 theta (if u then 1 - h else h)) (EuclideanSpace.basisFun (Fin 2) ℝ 1) / 2
    (∀ u, IntervalIntegrable (B u) volume 0 c9) ∧
      ∃ h : ℕ → ℝ, (∀ k, h k ∈ Ioo (0 : ℝ) (1 / 2)) ∧ Tendsto h atTop (𝓝 0) ∧
        (∀ u k, IntervalIntegrable (L u (h k)) volume 0 c9) ∧
        ∀ u, Tendsto (fun k => ∫ theta in (0 : ℝ)..c9, L u (h k) theta) atTop
          (𝓝 (∫ theta in (0 : ℝ)..c9, B u theta)) := by
  classical
  let P := fun u x => bSH r hr.ne' u x
  let H := fun u x => (chartAt (EuclideanSpace ℝ (Fin n))
    (A.map (g8 x (if u then 1 else 0)))) ∘ A.map ∘ P u x
  let kappa := fun u s => (g.cV (c u s) (jV (n := n) (c u) s))⁻¹ •
    adf D (c u)
      (fun y => (g.cV (c u y) (jV (n := n) (c u) y))⁻¹ •
        jV (n := n) (c u) y) s
  let B := fun (u : Bool) theta =>
    let p := g8 theta (if u then 1 else 0)
    (if u then -1 else 1) * g.inner (A.map p) (kappa u (sigma u theta))
      (mfderivWithin (𝓡 2) (𝓡 n) A.map S p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  let L := fun (u : Bool) (h theta : ℝ) =>
    (if u then 1 else -1) *
      fderiv ℝ (fun p => Real.log (xZ g A.map p 0 0))
        (g8 theta (if u then 1 - h else h)) (EuclideanSpace.basisFun (Fin 2) ℝ 1) / 2
  choose gE DE d e C V _hd hd1 he heD hC hH hV hVi hDV aru lU fq using
    fun (u : Bool) (x : ℝ) => uwL D A hr x u
      ai4 hAc hAi aD2 hinj (hc u) (hcv u) (oO u) (hmono u) (htrace u)
  have c82 (u : Bool) (x : ℝ)
      (z : ℂ) (hz : z ∈ ball (0 : ℂ) (d u x) ∩ {z | 0 < z.im}) :
      (gE u x).inner (H u x z)
        (awK (DE u x) (H u x) (fun w => (V u x w).1) z 1)
        (V u x z).2 = L u z.im (x + r * z.re) := by
    simpa only [H, P, L, h8t] using lU u x z hz
  have p8 : 0 < c9 := by unfold c9; positivity
  exact uwt p8 hr gE DE H V d e C B L he heD hd1 hC
    hH hV hVi hDV aru c82 fq
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Proofs.lT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "I" => Icc (0 : ℝ) c9
local notation "T" => a6B
local notation "a" => c9 / 2
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private theorem k89 :
    MemLp (fun p : aW => p 0) 2 mu := by
  apply biZ
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
private theorem oyT (p : aW) :
    fderiv ℝ (fun q : aW => q 0) p e0 = 1 := by
  have hd : fderiv ℝ (fun q : aW => q 0) p =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : aW →L[ℝ] ℝ) :=
    (show aW →L[ℝ] ℝ from EuclideanSpace.proj 0).fderiv
  rw [hd]
  change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) e0 = 1
  change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1
  rfl
private theorem upj
    {u V : aW → ℝ} {D : ℝ}
    (hu : MemLp u 2 mu) (hV : MemLp V 2 mu)
    (ajN : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1,
        phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V p) +
        (∫ p in S, fderiv ℝ phi p e0 * u p) =
          D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s)) :
    ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1,
        phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * (V p - D / c9)) +
        (∫ p in S, fderiv ℝ phi p e0 *
          (u p - (D / c9) * p 0)) = 0 := by
  intro phi jw p8
  let q : ℝ := D / c9
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    ((measure_mono interior_subset).trans_lt aR3.measure_lt_top).ne
  have hP : c9 ≠ 0 := by
    unfold c9
    norm_num
  have k9a : Qg ℝ 1 (fun p : aW => p 0) := by
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff
      (n := ∞)).of_le (by simp)
  have jU := k8U
    (f := fun p : aW => p 0) (phi := phi) k9a jw
  have bVx :
      (∫ p in S, phi p * (1 : ℝ)) +
        (∫ p in S, fderiv ℝ phi p e0 * p 0) =
          c9 * ∫ s in Icc (0 : ℝ) 1,
            phi (g8 c9 s) := by
    simp only [oyT] at jU
    have hright :
        (∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s) *
          c9) =
          c9 * ∫ s in Icc (0 : ℝ) 1,
            phi (g8 c9 s) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with s
      ring
    calc
      _ = ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s) *
          c9 := by
        simpa [smul_eq_mul, g8] using jU
      _ = _ := hright
  have h7N : MemLp phi 2 mu := biZ jw.continuous
  have guC : MemLp (fun p => fderiv ℝ phi p e0) 2 mu :=
    biZ
      ((jw.continuous_fderiv (by simp)).clm_apply continuous_const)
  have csq : Integrable (fun p => phi p * V p) mu := by
    have h := hV.integrable_mul h7N
    change Integrable (fun p => V p * phi p) mu at h
    simpa only [mul_comm] using h
  have k9b : Integrable (fun p => phi p * q) mu := by
    have hi : Integrable phi mu := h7N.integrable (by norm_num)
    simpa only [Pi.mul_apply, mul_comm] using hi.const_mul q
  have huint : Integrable (fun p => fderiv ℝ phi p e0 * u p) mu := by
    have h := hu.integrable_mul guC
    change Integrable (fun p => u p * fderiv ℝ phi p e0) mu at h
    simpa only [mul_comm] using h
  have biv : Integrable
      (fun p => fderiv ℝ phi p e0 * (q * p 0)) mu := by
    have h := (k89.integrable_mul guC).const_mul q
    change Integrable (fun p => q * (p 0 * fderiv ℝ phi p e0)) mu at h
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  have hq := ajN phi jw p8
  have upk :
      (∫ p in S, phi p * q) +
        (∫ p in S, fderiv ℝ phi p e0 * (q * p 0)) =
          D * ∫ s in Icc (0 : ℝ) 1,
            phi (g8 c9 s) := by
    have fO : (∫ p in S, phi p * q) = q * ∫ p in S, phi p := by
      calc
        _ = ∫ p in S, q * phi p := by
          apply integral_congr_ae
          filter_upwards [] with p
          ring
        _ = _ := by rw [integral_const_mul]
    have kJ :
        (∫ p in S, fderiv ℝ phi p e0 * (q * p 0)) =
          q * ∫ p in S, fderiv ℝ phi p e0 * p 0 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with p
      ring
    have hbase :
        (∫ p in S, phi p) +
            ∫ p in S, fderiv ℝ phi p e0 * p 0 =
          c9 * ∫ s in Icc (0 : ℝ) 1,
            phi (g8 c9 s) := by
      simpa only [mul_one] using bVx
    rw [fO, kJ]
    have cZY := congrArg (fun z : ℝ => q * z) hbase
    rw [mul_add] at cZY
    rw [cZY]
    dsimp [q]
    field_simp [hP]
  change (∫ p in S, phi p * (V p - q)) +
      (∫ p in S, fderiv ℝ phi p e0 * (u p - q * p 0)) = 0
  have jee :
      (∫ p in S, phi p * (V p - q)) =
        (∫ p in S, phi p * V p) - ∫ p in S, phi p * q := by
    calc
      _ = ∫ p in S, (phi p * V p - phi p * q) := by
        apply integral_congr_ae
        filter_upwards [] with p
        ring
      _ = _ := by
        simpa only [mul_comm] using integral_sub csq k9b
  have upl :
      (∫ p in S, fderiv ℝ phi p e0 * (u p - q * p 0)) =
        (∫ p in S, fderiv ℝ phi p e0 * u p) -
          ∫ p in S, fderiv ℝ phi p e0 * (q * p 0) := by
    calc
      _ = ∫ p in S,
          (fderiv ℝ phi p e0 * u p -
            fderiv ℝ phi p e0 * (q * p 0)) := by
        apply integral_congr_ae
        filter_upwards [] with p
        ring
      _ = _ := by exact integral_sub huint biv
  rw [jee, upl]
  linarith [hq, upk]
theorem upm
    {u V : aW → ℝ} {D : ℝ}
    (hu : MemLp u 2 mu) (hV : MemLp V 2 mu)
    (ajN : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1,
        phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V p) +
        (∫ p in S, fderiv ℝ phi p e0 * u p) =
          D * ∫ s in Icc (0 : ℝ) 1,
            phi (g8 c9 s)) :
    ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1,
        phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V (T p)) +
        (∫ p in S, fderiv ℝ phi p e0 * cQA u D p) =
          D * ∫ s in Icc (0 : ℝ) 1,
            phi (g8 c9 s) := by
  let q : ℝ := D / c9
  let w : aW → ℝ := fun p => u p - q * p 0
  let W : aW → ℝ := fun p => V p - q
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    ((measure_mono interior_subset).trans_lt aR3.measure_lt_top).ne
  have hw : MemLp w 2 mu := by
    exact hu.sub (k89.const_mul q)
  have hW : MemLp W 2 mu := by
    exact hV.sub (memLp_const q)
  have hzero := upj hu hV ajN
  intro phi jw p8
  have b9Y : ContDiff ℝ 1 phi := jw.of_le (by simp)
  have h7N : MemLp phi 2 mu := biZ jw.continuous
  have guC : MemLp (fun p => fderiv ℝ phi p e0) 2 mu :=
    biZ
      ((jw.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hwi : Integrable w mu := hw.integrable (by norm_num)
  have hWi : Integrable W mu := hW.integrable (by norm_num)
  have aqn := oyU hwi hWi
    (fun psi aad upn => by
      simpa only [smul_eq_mul] using hzero psi aad upn)
    b9Y p8
  have hWT : MemLp (fun p : aW => w (T p)) 2 mu := by
    simpa only [Function.comp_def] using fKr hw
  have upo : MemLp (fun p : aW => W (T p)) 2 mu := by
    simpa only [Function.comp_def] using fKr hW
  have heq : (fun p => cQA u D p) =ᵐ[mu]
      (fun p => w (T p) + q * p 0 + q * a) := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
      ae_restrict_of_ae oyV] with p hp aqU
    rcases aqU.mp hp with hleft | hright
    · have hT : T p = p + g8 a 0 := by
        simp only [a6B, if_pos hleft.2.1]
      simp only [cQA, if_pos hleft.2.1, w, q]
      rw [hT]
      simp only [PiLp.add_apply, g8, Matrix.cons_val_zero]
      ring
    · have hT : T p = p - g8 a 0 := by
        simp only [a6B, if_neg (not_lt.mpr hright.1.le)]
      simp only [cQA, if_neg (not_lt.mpr hright.1.le), w, q]
      rw [hT]
      simp only [PiLp.sub_apply, g8, Matrix.cons_val_zero]
      have hP : c9 ≠ 0 := by
        unfold c9
        norm_num
      field_simp [hP]
      ring
  have k9a : Qg ℝ 1 (fun p : aW => p 0) := by
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff
      (n := ∞)).of_le (by simp)
  have jU := k8U
    (f := fun p : aW => p 0) (phi := phi) k9a b9Y
  have bVx :
      (∫ p in S, phi p * (1 : ℝ)) +
        (∫ p in S, fderiv ℝ phi p e0 * p 0) =
          c9 * ∫ s in Icc (0 : ℝ) 1,
            phi (g8 c9 s) := by
    simp only [oyT] at jU
    have hright :
        (∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s) *
          c9) =
          c9 * ∫ s in Icc (0 : ℝ) 1,
            phi (g8 c9 s) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with s
      ring
    calc
      _ = ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s) *
          c9 := by
        simpa [smul_eq_mul, g8] using jU
      _ = _ := hright
  have bV4 :
      (∫ p in S, fderiv ℝ phi p e0) = 0 := by
    have h := k8U
      (f := fun _ : aW => (1 : ℝ)) (phi := phi)
      (contDiff_const : Qg ℝ 1 (fun _ : aW => (1 : ℝ))) b9Y
    have hright :
        (∫ s in Icc (0 : ℝ) 1,
          phi (g8 c9 s) * (1 : ℝ) -
            phi (g8 0 s) * (1 : ℝ)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      change phi (g8 c9 s) * (1 : ℝ) -
        phi (g8 0 s) * (1 : ℝ) = (0 : ℝ)
      rw [p8 s hs]
      ring
    have bN6 :
        (∫ s in Icc (0 : ℝ) 1,
          phi (g8 c9 s) • (1 : ℝ) -
            phi (g8 0 s) • (1 : ℝ)) = 0 := by
      simpa only [smul_eq_mul] using hright
    rw [bN6] at h
    simpa only [fderiv_const_apply, zero_apply, zero_mul, mul_zero, integral_zero,
      zero_add, add_zero, mul_one, smul_eq_mul] using h
  have upp : Integrable
      (fun p => phi p * W (T p)) mu := by
    have h := upo.integrable_mul h7N
    change Integrable (fun p => W (T p) * phi p) mu at h
    simpa only [mul_comm] using h
  have k9b : Integrable (fun p => phi p * q) mu := by
    have h := h7N.integrable (by norm_num)
    simpa only [Pi.mul_apply, mul_comm] using h.const_mul q
  have upq :
      (∫ p in S, phi p * V (T p)) =
        (∫ p in S, phi p * W (T p)) + q * ∫ p in S, phi p := by
    have ups :
        (∫ p in S, phi p * q) = q * ∫ p in S, phi p := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with p
      ring
    rw [← ups, ← integral_add upp k9b]
    apply integral_congr_ae
    filter_upwards [] with p
    simp only [W]
    ring
  have oyW : Integrable
      (fun p => fderiv ℝ phi p e0 * w (T p)) mu := by
    have h := hWT.integrable_mul guC
    change Integrable (fun p => w (T p) * fderiv ℝ phi p e0) mu at h
    simpa only [mul_comm] using h
  have h5c : Integrable
      (fun p => fderiv ℝ phi p e0 * (q * p 0)) mu := by
    have h := k89.integrable_mul guC |>.const_mul q
    change Integrable (fun p => q * (p 0 * fderiv ℝ phi p e0)) mu at h
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  have upt : Integrable
      (fun p => fderiv ℝ phi p e0 * (q * a)) mu := by
    have h := (memLp_const (q * a) : MemLp (fun _ : aW => q * a) 2 mu)
      |>.integrable_mul guC
    change Integrable (fun p => (q * a) * fderiv ℝ phi p e0) mu at h
    simpa only [mul_comm] using h
  have upu :
      (∫ p in S, fderiv ℝ phi p e0 * cQA u D p) =
        (∫ p in S, fderiv ℝ phi p e0 * w (T p)) +
          (∫ p in S, fderiv ℝ phi p e0 * (q * p 0)) +
          (∫ p in S, fderiv ℝ phi p e0 * (q * a)) := by
    calc
      _ = ∫ p in S,
          ((fderiv ℝ phi p e0 * w (T p) +
            fderiv ℝ phi p e0 * (q * p 0)) +
            fderiv ℝ phi p e0 * (q * a)) := by
        apply integral_congr_ae
        filter_upwards [heq] with p hp
        rw [hp]
        ring
      _ = (∫ p in S,
          (fderiv ℝ phi p e0 * w (T p) +
            fderiv ℝ phi p e0 * (q * p 0))) +
            (∫ p in S, fderiv ℝ phi p e0 * (q * a)) := by
        exact integral_add (oyW.add h5c) upt
      _ = ((∫ p in S, fderiv ℝ phi p e0 * w (T p)) +
            (∫ p in S, fderiv ℝ phi p e0 * (q * p 0))) +
            (∫ p in S, fderiv ℝ phi p e0 * (q * a)) := by
        rw [integral_add oyW h5c]
  have upv :
      (∫ p in S, fderiv ℝ phi p e0 * (q * p 0)) =
        q * ∫ p in S, fderiv ℝ phi p e0 * p 0 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with p
    ring
  have upw :
      (∫ p in S, fderiv ℝ phi p e0 * (q * a)) = 0 := by
    have jg :
        (∫ p in S, fderiv ℝ phi p e0 * (q * a)) =
          (q * a) * ∫ p in S, fderiv ℝ phi p e0 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with p
      ring
    rw [jg, bV4, mul_zero]
  have oyX :
      (∫ p in S, phi p * W (T p)) +
          ∫ p in S, fderiv ℝ phi p e0 * w (T p) = 0 := by
    simpa only [smul_eq_mul] using aqn
  have upx :
      (∫ p in S, phi p) +
          ∫ p in S, fderiv ℝ phi p e0 * p 0 =
        c9 * ∫ s in Icc (0 : ℝ) 1,
          phi (g8 c9 s) := by
    simpa only [mul_one] using bVx
  have hmain :
      ((∫ p in S, phi p * W (T p)) + q * (∫ p in S, phi p)) +
          ((∫ p in S, fderiv ℝ phi p e0 * w (T p)) +
            (∫ p in S, fderiv ℝ phi p e0 * (q * p 0)) +
            (∫ p in S, fderiv ℝ phi p e0 * (q * a))) =
        q * ((∫ p in S, phi p) +
          (∫ p in S, fderiv ℝ phi p e0 * p 0)) := by
    rw [upv, upw]
    calc
      _ = ((∫ p in S, phi p * W (T p)) +
            (∫ p in S, fderiv ℝ phi p e0 * w (T p))) +
          q * (∫ p in S, phi p) +
          q * (∫ p in S, fderiv ℝ phi p e0 * p 0) := by ring
      _ = _ := by rw [oyX]; ring
  calc
    _ = (∫ p in S, phi p * W (T p)) + q * (∫ p in S, phi p) +
        ((∫ p in S, fderiv ℝ phi p e0 * w (T p)) +
          (∫ p in S, fderiv ℝ phi p e0 * (q * p 0)) +
          (∫ p in S, fderiv ℝ phi p e0 * (q * a))) := by
      rw [upq, upu]
    _ = q * ((∫ p in S, phi p) +
          (∫ p in S, fderiv ℝ phi p e0 * p 0)) := by
      exact hmain
    _ = D * ∫ s in Icc (0 : ℝ) 1,
          phi (g8 c9 s) := by
      rw [upx]
      dsimp [q]
      field_simp [show c9 ≠ 0 by unfold c9; norm_num]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "I" => Icc (0 : ℝ) c9
local notation "T" => a6B
local notation "a" => c9 / 2
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem uoH
    {u V : aW → ℝ} {b0 b1 : ℝ → ℝ} {D : ℝ}
    (hu : MemLp u 2 mu) (hV : MemLp V 2 mu)
    (hb0 : Qj b0) (hb1 : Qj b1)
    (fH6 : ∀ x, b0 (x + c9) = b0 x + D)
    (k7Q : ∀ x, b1 (x + c9) = b1 x + D)
    (alh : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∫ p in S, phi p * V p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        ∫ x in I, phi (g8 x 1) * b1 x - phi (g8 x 0) * b0 x)
    {phi : aW → ℝ} (hp : Qg ℝ 1 phi) :
    (∫ p in S, phi p * V (T p)) +
      (∫ p in S, fderiv ℝ phi p e1 * cQA u D p) =
        ∫ x in I, phi (g8 x 1) * b1 (x + a) -
          phi (g8 x 0) * b0 (x + a) := by
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    ((measure_mono interior_subset).trans_lt aR3.measure_lt_top).ne
  let q : ℝ → ℝ := fun x => if x < a then 0 else D
  have hq : MemLp q 2 (volume.restrict I) := by
    have hqm : Measurable q :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    apply MemLp.of_bound hqm.aestronglyMeasurable |D|
    filter_upwards [] with x
    dsimp only [q]
    split_ifs <;> simp only [norm_zero, abs_nonneg, Real.norm_eq_abs, le_refl]
  have hqP : MemLp (fun p : aW => q (p 0)) 2 mu :=
    hq.comp_measurePreserving guw
  have hd : MemLp (fun p : aW => fderiv ℝ phi p e1) 2 mu :=
    biZ
      ((hp.continuous_fderiv (by simp)).clm_apply continuous_const)
  have huT : MemLp (fun p => u (T p)) 2 mu := fKr hu
  have hv := oyz (hu.integrable (by norm_num))
    (hV.integrable (by norm_num)) hb0 hb1
    (fun psi aad => by simpa only [smul_eq_mul] using alh psi aad) hp
  simp only [smul_eq_mul] at hv
  have zW (p : aW) : cQA u D p = u (T p) + q (p 0) := by
    simp only [cQA, q]
    split_ifs <;> simp
  have htrace {b : ℝ → ℝ} (hb : ∀ x, b (x + c9) = b x + D) (x : ℝ) :
      b (bfA x) + q x = b (x + a) := by
    dsimp only [bfA, q]
    split_ifs with hx
    · simp
    · rw [← hb]
      congr 1
      ring
  have hbd (b : ℝ → ℝ) (hb : Qj b) (s : ℝ) :
      IntegrableOn (fun x => phi (g8 x s) * b (bfA x)) I := by
    have hbT := fKs.integrable_comp_of_integrable
      hb.integrableOn_Icc
    have hpc : Qj (fun x => phi (g8 x s)) := by
      apply hp.continuous.comp
      unfold g8
      fun_prop
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hpc.continuousOn
    exact hbT.bdd_mul hpc.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  have erg (s : ℝ) : IntegrableOn (fun x => phi (g8 x s) * q x) I := by
    have hpc : Qj (fun x => phi (g8 x s)) := by
      apply hp.continuous.comp
      unfold g8
      fun_prop
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hpc.continuousOn
    have k80 : MemLp (fun x => phi (g8 x s)) 2 (volume.restrict I) :=
      MemLp.of_bound hpc.aestronglyMeasurable C
        (ae_restrict_of_forall_mem measurableSet_Icc hC)
    exact k80.integrable_mul hq
  have hdu : Integrable (fun p => fderiv ℝ phi p e1 * u (T p)) mu :=
    hd.integrable_mul huT
  have hdq : Integrable (fun p => fderiv ℝ phi p e1 * q (p 0)) mu :=
    hd.integrable_mul hqP
  have uoI : IntegrableOn (fun x => phi (g8 x 1) * b1 (bfA x) -
      phi (g8 x 0) * b0 (bfA x)) I :=
    (hbd b1 hb1 1).sub (hbd b0 hb0 0)
  have hqI : IntegrableOn (fun x => phi (g8 x 1) * q x -
      phi (g8 x 0) * q x) I := (erg 1).sub (erg 0)
  simp_rw [zW, mul_add]
  rw [integral_add hdu hdq, ← add_assoc, hv,
    ox6 hq hp,
    ← integral_add uoI hqI]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [show phi (g8 x 1) * b1 (bfA x) -
      phi (g8 x 0) * b0 (bfA x) +
      (phi (g8 x 1) * q x - phi (g8 x 0) * q x) =
      phi (g8 x 1) * (b1 (bfA x) + q x) -
        phi (g8 x 0) * (b0 (bfA x) + q x) by ring,
    htrace k7Q, htrace fH6]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
variable {n m : ℕ} {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin n)) M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "T" => a6B
theorem amP.jvy
    {e : M → E} {c0 c1 : ℝ → M}
    (A : amP (n := n) e c0 c1)
    (hc0 : Qj (e ∘ c0)) (hc1 : Qj (e ∘ c1)) :
    ∃ B : amP (n := n) e
      (c0 ∘ bfA) (c1 ∘ bfA),
      B.map = A.map ∘ T ∧
      (∀ i, ∀ᵐ p ∂mu, B.column i p = A.column i (T p)) := by
  let map := A.map ∘ T
  have hmap : MemLp (e ∘ map) 2 mu := by
    simpa only [map, Function.comp_def] using
      fKr A.a5r
  have hcol (i : Fin 2) : MemLp (fun p => A.column i (T p)) 2 mu :=
    fKr (Lp.memLp (A.column i))
  let col := fun i => (hcol i).toLp (fun p => A.column i (T p))
  have jv0 (i : Fin 2) : (col i : aW → E) =ᵐ[mu]
      fun p => A.column i (T p) := (hcol i).coeFn_toLp
  have ae1a : (e ∘ map) =ᵐ[mu] fun p => e (A.map (T p)) := by
    filter_upwards [] with p
    rfl
  have azZ (i : Fin 2) : ∀ᵐ p ∂mu,
      col i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (map p)) := by
    have ha := eq5.quasiMeasurePreserving.ae (A.tangent i)
    filter_upwards [ha, jv0 i] with p hp uus
    obtain ⟨v, hv⟩ := hp
    refine ⟨v, ?_⟩
    change (mfderiv (𝓡 n) (𝓡 m) e (A.map (T p))) v = col i p
    exact hv.trans uus.symm
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    ((measure_mono interior_subset).trans_lt aR3.measure_lt_top).ne
  have hu : Integrable (e ∘ A.map) mu := A.a5r.integrable (by norm_num)
  have hV (i : Fin 2) : Integrable (A.column i) mu := (Lp.memLp _).integrable (by norm_num)
  have uut : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∫ p in S, phi p • A.column 1 p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) • e (A.map p)) =
      ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 1) • e (c1 x) - phi (g8 x 0) • e (c0 x) := by
    intro phi hp
    simpa only [smul_eq_mul, mul_comm] using A.boundary phi hp
  have uuu : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p • A.column 0 p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (0 : Fin 2) 1) • e (A.map p)) = 0 := by
    intro phi hp hs
    simpa only [smul_eq_mul, mul_comm] using A.aAh phi hp hs
  have fq : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∫ p in S, phi p • col 1 p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) • e (map p)) =
      ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 1) • e ((c1 ∘ bfA) x) -
          phi (g8 x 0) • e ((c0 ∘ bfA) x) := by
    intro phi hp
    have h := oyz hu (hV 1) hc0 hc1 uut hp
    have fer : (∫ p in S, phi p • col 1 p) =
        ∫ p in S, phi p • A.column 1 (T p) := by
      apply integral_congr_ae
      filter_upwards [jv0 1] with p hp
      rw [hp]
    have ae1b : (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) •
        e (map p)) = ∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) •
          e (A.map (T p)) := by
      apply integral_congr_ae
      filter_upwards [] with p
      rfl
    rw [fer]
    simpa only [map, Function.comp_def, ozP] using h
  have ajN : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p • col 0 p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (0 : Fin 2) 1) • e (map p)) = 0 := by
    intro phi hp hs
    have h := oyU hu (hV 0) uuu hp hs
    have fer : (∫ p in S, phi p • col 0 p) =
        ∫ p in S, phi p • A.column 0 (T p) := by
      apply integral_congr_ae
      filter_upwards [jv0 0] with p hp
      rw [hp]
    rw [fer]
    simpa only [map, Function.comp_def] using h
  let B : amP (n := n) e
      (c0 ∘ bfA) (c1 ∘ bfA) := {
    map := map
    a5r := hmap
    column := col
    tangent := azZ
    bIp := fun i b => by
      intro phi hp hcompact hsupp
      have hzero (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          phi (g8 c9 s) = 0 ∧ phi (g8 0 s) = 0 := by
        have htop : g8 c9 s ∉ S := by
          intro hh
          exact lt_irrefl _ ((aZJ _).mp hh).2.1
        have hbot : g8 0 s ∉ S := by
          intro hh
          exact lt_irrefl _ ((aZJ _).mp hh).1
        constructor
        · apply image_eq_zero_of_notMem_tsupport
          intro hts
          exact htop (hsupp hts)
        · apply image_eq_zero_of_notMem_tsupport
          intro hts
          exact hbot (hsupp hts)
      have uuv : ∀ s ∈ Icc (0 : ℝ) 1,
          phi (g8 c9 s) = phi (g8 0 s) := by
        intro s hs
        obtain ⟨ht, hb⟩ := hzero s hs
        rw [ht, hb]
      have jw : MemLp phi 2 mu :=
        (hp.continuous.memLp_of_hasCompactSupport hcompact)
      have hD : MemLp (fun p => fderiv ℝ phi p
          (EuclideanSpace.single (0 : Fin 2) 1)) 2 mu :=
        (((hp.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (hcompact.fderiv_apply ℝ _))
      have uuw (x : ℝ) : phi (g8 x 0) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hts
        have hh := (aZJ _).mp (hsupp hts)
        exact (lt_irrefl (0 : ℝ)) ((by simpa [g8] using hh.2.2.1) : (0 : ℝ) < 0)
      have uuy (x : ℝ) : phi (g8 x 1) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hts
        exact lt_irrefl _ ((aZJ _).mp (hsupp hts)).2.2.2
      have r8 (L : E →L[ℝ] ℝ) {f : aW → E}
          (hf : MemLp f 2 mu) {psi : aW → ℝ} (aad : MemLp psi 2 mu) :
          L (∫ p in S, psi p • f p) =
            ∫ p in S, psi p * L (f p) := by
        simpa only [map_smul, smul_eq_mul] using
          (L.integral_comp_comm (bLJ hf aad)).symm
      have hi : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
        fin_cases i <;> simp
      rcases hi with rfl | rfl
      · have h := ajN phi (hp.of_le (by simp)) uuv
        change (∫ p in S, phi p • col 0 p) +
            (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (0 : Fin 2) 1) •
              (e ∘ map) p) = 0 at h
        let L := EuclideanSpace.proj (𝕜 := ℝ) b
        have hs := congrArg L h
        rw [map_add, map_zero, r8 L (Lp.memLp (col 0)) jw,
          r8 L hmap hD] at hs
        have hswap : (∫ p in S, phi p * L (col 0 p)) =
            ∫ p in S, L (col 0 p) * phi p := by
          apply integral_congr_ae
          filter_upwards [] with p
          ring
        rw [hswap] at hs
        simp only [L, EuclideanSpace.coe_proj, Function.comp_def, mul_comm] at hs ⊢
        apply eq_neg_iff_add_eq_zero.mpr
        convert hs using 1
        ring
      · have h := fq phi (hp.of_le (by simp))
        change (∫ p in S, phi p • col 1 p) +
            (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) •
              (e ∘ map) p) =
            ∫ x in Icc (0 : ℝ) c9,
                phi (g8 x 1) • e ((c1 ∘ bfA) x) -
                  phi (g8 x 0) • e ((c0 ∘ bfA) x) at h
        have uuz :
            (∫ x in Icc (0 : ℝ) c9,
              phi (g8 x 1) • e ((c1 ∘ bfA) x) -
                phi (g8 x 0) • e ((c0 ∘ bfA) x)) = 0 := by
          apply integral_eq_zero_of_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          simp [uuy x, uuw x]
        rw [uuz] at h
        let L := EuclideanSpace.proj (𝕜 := ℝ) b
        have hD1 : MemLp (fun p => fderiv ℝ phi p
            (EuclideanSpace.single (1 : Fin 2) 1)) 2 mu :=
          (((hp.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
            (hcompact.fderiv_apply ℝ _))
        have hs := congrArg L h
        rw [map_add, map_zero, r8 L (Lp.memLp (col 1)) jw,
          r8 L hmap hD1] at hs
        have hswap : (∫ p in S, phi p * L (col 1 p)) =
            ∫ p in S, L (col 1 p) * phi p := by
          apply integral_congr_ae
          filter_upwards [] with p
          ring
        rw [hswap] at hs
        simp only [L, EuclideanSpace.coe_proj, Function.comp_def, mul_comm] at hs ⊢
        apply eq_neg_iff_add_eq_zero.mpr
        convert hs using 1
        ring
    boundary := fq
    aAh := ajN }
  refine ⟨B, rfl, ?_⟩
  intro i
  exact jv0 i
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
theorem uqF {n m N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (e : M → EuclideanSpace ℝ (Fin m)) (he : ContMDiff (𝓡 n) (𝓡 m) 1 e)
    (R : EuclideanSpace ℝ (Fin m) →L[ℝ] aW)
    (H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (N + 1)))
    (P : EuclideanSpace ℝ (Fin (N + 1)) → M)
    (beta : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (c : ℝ → M) (phase : ℝ → ℝ)
    {Lip : NNReal} {rho delta eta K k p a b r : ℝ}
    (jD : 0 < rho) (hdelta : 0 < delta) (hK : 0 ≤ K) (hk : k ≠ 0) (hr : 0 < r)
    (hH : ContDiff ℝ 1 H) (zO : LipschitzWith Lip H)
    (hHD : ∀ y, ‖fderiv ℝ H y‖ ≤ K)
    (hP : ContMDiffOn (𝓡 (N + 1)) (𝓡 n) 1 P (ball 0 (2 * rho)))
    (aam : ContDiffOn ℝ 1 beta (ball 0 (2 * rho)))
    (d6r : ∀ y ∈ closedBall 0 rho, R (e (P y)) = lO (k * beta y))
    (hPD : ∀ y ∈ closedBall 0 rho, ‖fderiv ℝ (e ∘ P) y‖ ≤ K)
    (hcap : ∀ q : M, dist (e q) (e (c p)) < delta →
      ‖H (e q)‖ < rho / 4 ∧ P (H (e q)) = q)
    (mJ : ∀ t ∈ Ioo (-eta) eta,
      H (e (c (t + p))) = EuclideanSpace.single 0 t ∧
        P (EuclideanSpace.single 0 t) = c (t + p))
    (ha : a - p ∈ Ioo (-eta) eta) (hb : b - p ∈ Ioo (-eta) eta)
    (zW : Continuous phase)
    (fKg : ∀ t, R (e (c t)) = lO (k * phase t))
    (gamma : ℝ → M) (angular : ℝ → EuclideanSpace ℝ (Fin m)) (L : ℝ → ℝ)
    (kN : AbsolutelyContinuousOnInterval (e ∘ gamma) 0 Real.pi)
    (hang : MemLp angular 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (hinc : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      e (gamma t) - e (gamma s) = ∫ theta in s..t, angular theta)
    (hg0 : gamma 0 = c a) (k9r : gamma Real.pi = c b)
    (hL : ContinuousOn L (Icc (0 : ℝ) Real.pi)) (hL0 : L 0 = phase a)
    (auN : ∀ theta ∈ Icc (0 : ℝ) Real.pi,
      R (e (gamma theta)) = lO (k * L theta))
    (fO : dist (e (c a)) (e (c p)) < delta / 2)
    (cQ : Real.pi * (∫ theta in Icc (0 : ℝ) Real.pi, ‖angular theta‖ ^ 2) <
      (delta / 2) ^ 2) :
    let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
    let label := fun s => AffineMap.lineMap b a ((s + r) / (2 * r))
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
          (basis 1) i * ∫ s in (-r)..r, e (c (label s)) j * test (s • basis 0)) ∧
      (∀ (test : aW → ℝ), ContDiff ℝ 1 test → ∀ i : Fin 2,
        (∫ z in S, W i z * test z + u z * fderiv ℝ test z (basis i)) =
          r * (∫ theta in (0 : ℝ)..Real.pi,
            L theta * test (r • lO theta) * lO theta i) -
          (basis 1) i * ∫ s in (-r)..r, phase (label s) * test (s • basis 0)) ∧
      (∫ z in S, ∑ i : Fin 2, ‖V i z‖ ^ 2) ≤
        (K ^ 4 / 2) * (1 + 4 * Real.pi ^ 2) *
          ∫ theta in Icc (0 : ℝ) Real.pi, ‖angular theta‖ ^ 2 := by
  let v := H ∘ e ∘ gamma
  let d := fun theta => fderiv ℝ H (e (gamma theta)) (angular theta)
  let label := fun s => AffineMap.lineMap b a ((s + r) / (2 * r))
  obtain ⟨hv, hd, h7T, zQ⟩ := utZ H hH zO hHD kN hang hinc
  obtain ⟨uuc, yQ⟩ := utc e H P (c p) hdelta hcap
    gamma angular hang (hinc 0 ⟨le_rfl, Real.pi_pos.le⟩)
    (by simpa only [hg0] using fO) cQ
  have hvb : MapsTo v (Icc (0 : ℝ) Real.pi) (closedBall 0 rho) := by
    intro theta lX
    exact ball_subset_closedBall
      ((ball_subset_ball (by linarith : rho / 4 ≤ rho)) (uuc lX))
  have h0 : v 0 = EuclideanSpace.single 0 (a - p) := by
    change H (e (gamma 0)) = _
    rw [hg0]
    simpa only [sub_add_cancel] using (mJ (a - p) ha).1
  have hpi : v Real.pi = EuclideanSpace.single 0 (b - p) := by
    change H (e (gamma Real.pi)) = _
    rw [k9r]
    simpa only [sub_add_cancel] using (mJ (b - p) hb).1
  have hdiam (s : ℝ) (hs : s ∈ Icc (-r) r) :
      P (bmy r (v 0) (v Real.pi) s) = c (label s) :=
    utR hr (fun t ht => (mJ t ht).2) ha hb h0 hpi hs
  have agN : Continuous label := by
    simp only [label, AffineMap.lineMap_apply_module]
    fun_prop
  have hright : phase (label r) = L 0 := by
    have hratio : (r + r) / (2 * r) = 1 := by
      rw [← two_mul, div_self (mul_ne_zero (by norm_num) hr.ne')]
    simp only [label, hratio, AffineMap.lineMap_apply_one, hL0]
  obtain ⟨f, V, u, W, hf, hV, hu, hW, ht, ho, alh, k9s, hE⟩ :=
    uud e he R hr jD hk hK hP aam d6r hPD
      hv hvb hd h7T yQ hL auN hdiam (zW.comp agN).continuousOn
      hright (fun s _ => fKg (label s))
  refine ⟨f, V, u, W, hf, hV, hu, hW, ht, ho, alh, k9s, hE.trans ?_⟩
  calc
    _ ≤ (K ^ 2 / 2) * (1 + 4 * Real.pi ^ 2) *
        (K ^ 2 * ∫ theta in Icc (0 : ℝ) Real.pi, ‖angular theta‖ ^ 2) :=
      mul_le_mul_of_nonneg_left zQ (by positivity)
    _ = _ := by ring
end PoincareMT.bs8
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "a" => c9 / 2
local notation "T" => a6B
private theorem lab {U V : aW → ℝ}
    (hU : Integrable U mu) (hV : Integrable V mu)
    {eta rho : ℝ → ℝ} (jh : Qg ℝ ∞ eta) (jD : Qg ℝ ∞ rho) :
    Integrable (fun p : aW => deriv eta (p 0) * rho (p 1) * U p +
      eta (p 0) * deriv rho (p 1) * V p) mu := by
  have hc0 : Qj (fun p : aW => deriv eta (p 0) * rho (p 1)) :=
    ((jh.continuous_deriv (by simp)).comp (EuclideanSpace.proj 0).continuous).mul
      (jD.continuous.comp (EuclideanSpace.proj 1).continuous)
  have hc1 : Qj (fun p : aW => eta (p 0) * deriv rho (p 1)) :=
    (jh.continuous.comp (EuclideanSpace.proj 0).continuous).mul
      ((jD.continuous_deriv (by simp)).comp (EuclideanSpace.proj 1).continuous)
  exact (dPP hU hc0).add
    (dPP hV hc1)
theorem oy6
    {U V : aW → ℝ} (hU : Integrable U mu) (hV : Integrable V mu)
    {eta rho : ℝ → ℝ} (jh : Qg ℝ ∞ eta)
    (p8 : Function.Periodic eta c9) (jD : Qg ℝ ∞ rho) :
    (∫ p in S, deriv (fun x => eta (x + a)) (p 0) * rho (p 1) * U (T p) +
      eta (p 0 + a) * deriv rho (p 1) * V (T p)) =
      ∫ p in S, deriv eta (p 0) * rho (p 1) * U p +
        eta (p 0) * deriv rho (p 1) * V p := by
  have hshift {f : ℝ → ℝ} (hf : Function.Periodic f c9) (p : aW) :
      f (p 0 + a) = f (T p 0) := by
    dsimp only [a6B]
    split_ifs with hp
    · rfl
    · change f (p 0 + a) = f (p 0 - a)
      rw [show p 0 + a = (p 0 - a) + c9 by ring, hf]
  have kJ (p : aW) : T p 1 = p 1 := by
    dsimp only [a6B]
    split_ifs <;> simp [g8]
  calc
    _ = ∫ p in S, deriv eta (T p 0) * rho (T p 1) * U (T p) +
        eta (T p 0) * deriv rho (T p 1) * V (T p) := by
      apply integral_congr_ae
      filter_upwards [] with p
      rw [deriv_comp_add_const, hshift (oxQ p8), hshift p8,
        kJ]
    _ = _ := k9d
      (lab hU hV jh jD).aestronglyMeasurable
theorem oy5
    {U V : aW → ℝ} (hU : Integrable U mu) (hV : Integrable V mu)
    {rho : ℝ → ℝ} (jD : Qg ℝ ∞ rho)
    (hzero : ∀ eta : ℝ → ℝ, Qg ℝ ∞ eta →
      Function.Periodic eta c9 → eta 0 = 0 →
      (∫ p in S, deriv eta (p 0) * rho (p 1) * U p +
        eta (p 0) * deriv rho (p 1) * V p) = 0)
    (kF : ∀ eta : ℝ → ℝ, Qg ℝ ∞ eta →
      Function.Periodic eta c9 → eta a = 0 →
      (∫ p in S, deriv eta (p 0) * rho (p 1) * U p +
        eta (p 0) * deriv rho (p 1) * V p) = 0)
    {eta : ℝ → ℝ} (jh : Qg ℝ ∞ eta)
    (p8 : Function.Periodic eta c9) :
    (∫ p in S, deriv eta (p 0) * rho (p 1) * U p +
      eta (p 0) * deriv rho (p 1) * V p) = 0 := by
  let psi : ℝ → ℝ := fun x => (1 + Real.cos x) / 2
  have hs : Qg ℝ ∞ psi := (contDiff_const.add Real.contDiff_cos).div_const 2
  have hp : Function.Periodic psi c9 := by
    intro x
    dsimp only [psi, c9]
    rw [Real.cos_periodic x]
  have hz : psi 0 = 1 := by norm_num [psi]
  have ha : psi a = 0 := by norm_num [psi, c9]
  let dmG : ℝ → ℝ := fun x => eta 0 * psi x
  let adu : ℝ → ℝ := fun x => eta x - dmG x
  have h1s : Qg ℝ ∞ dmG := contDiff_const.mul hs
  have h0s : Qg ℝ ∞ adu := jh.sub h1s
  have h1p : Function.Periodic dmG c9 := fun x => by
    dsimp only [dmG]
    rw [hp]
  have h0p : Function.Periodic adu c9 := fun x => by
    dsimp only [adu]
    rw [p8, h1p]
  have h0 := hzero adu h0s h0p (by simp only [adu, dmG, hz, mul_one, sub_self])
  have h1 := kF dmG h1s h1p (by simp only [dmG, ha, mul_zero])
  have heq (x : ℝ) : eta x = adu x + dmG x := by dsimp only [adu]; ring
  have hd (x : ℝ) : deriv eta x = deriv adu x + deriv dmG x := by
    have hf : eta = fun x => adu x + dmG x := funext heq
    rw [hf]
    exact ((h0s.differentiable (by simp) x).hasDerivAt.add
      (h1s.differentiable (by simp) x).hasDerivAt).deriv
  have hsplit : (∫ p in S, deriv eta (p 0) * rho (p 1) * U p +
      eta (p 0) * deriv rho (p 1) * V p) =
      (∫ p in S, deriv adu (p 0) * rho (p 1) * U p +
        adu (p 0) * deriv rho (p 1) * V p) +
      (∫ p in S, deriv dmG (p 0) * rho (p 1) * U p +
        dmG (p 0) * deriv rho (p 1) * V p) := by
    rw [← integral_add (lab hU hV h0s jD)
      (lab hU hV h1s jD)]
    apply integral_congr_ae
    filter_upwards [] with p
    rw [hd, heq]
    ring
  rw [hsplit, h0, h1, add_zero]
end PoincareMT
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
theorem laa
    {U V : aW → ℝ} (hU : Integrable U mu) (hV : Integrable V mu)
    {eta rho : ℝ → ℝ} (jh : Qg ℝ ∞ eta) (jD : Qg ℝ ∞ rho)
    (utx : (∫ p in S, deriv eta (p 0) * rho (p 1) * U p +
      eta (p 0) * deriv rho (p 1) * V p) = 0) :
    (∫ s in Icc (0 : ℝ) 1, deriv rho s * bSF eta V s) =
      -(∫ s in Icc (0 : ℝ) 1, rho s * bSF (deriv eta) U s) := by
  have hcU : Qj (fun p : aW => deriv eta (p 0) * rho (p 1)) :=
    ((jh.continuous_deriv (by simp)).comp (EuclideanSpace.proj 0).continuous).mul
      (jD.continuous.comp (EuclideanSpace.proj 1).continuous)
  have hcV : Qj (fun p : aW => eta (p 0) * deriv rho (p 1)) :=
    (jh.continuous.comp (EuclideanSpace.proj 0).continuous).mul
      ((jD.continuous_deriv (by simp)).comp (EuclideanSpace.proj 1).continuous)
  rw [integral_add (dPP hU hcU)
    (dPP hV hcV)] at utx
  rw [h8g jh.continuous (jD.continuous_deriv (by simp)) hV,
    h8g (jh.continuous_deriv (by simp)) jD.continuous hU]
  linarith
theorem oAt
    {U V : aW → ℝ} (hU : Integrable U mu) (hV : Integrable V mu)
    {c alpha : ℝ} (hc : 0 ≤ c) {eta theta : ℝ → ℝ}
    (jh : Qg ℝ ∞ eta) (lX : Qg ℝ ∞ theta)
    (fKF : ∀ x, deriv eta x = alpha * theta x)
    (fKG : ∀ x, deriv theta x = -alpha * eta x)
    (fO : ∀ rho : ℝ → ℝ, Qg ℝ ∞ rho → HasCompactSupport rho →
      (∫ p in S, deriv eta (p 0) * rho (p 1) * U p +
        eta (p 0) * deriv rho (p 1) * V p) = 0)
    (kJ : ∀ rho : ℝ → ℝ, Qg ℝ ∞ rho → HasCompactSupport rho →
      tsupport rho ⊆ Ioo (0 : ℝ) 1 →
      (∫ p in S, deriv theta (p 0) * rho (p 1) * (-c * V p) +
        theta (p 0) * deriv rho (p 1) * U p) = 0) :
    bSF eta V =ᵐ[nu] (fun _ => 0) ∧
      (fun s => alpha * bSF theta U s) =ᵐ[nu] (fun _ => 0) := by
  obtain ⟨hcont, heq, fq⟩ := uty hU hV jh fO
  have hsign : 0 ≤ alpha * (c * alpha) := by
    calc
      _ = c * alpha ^ 2 := by ring
      _ ≥ 0 := mul_nonneg hc (sq_nonneg alpha)
  apply utz (alpha := alpha) (beta := c * alpha)
    (by norm_num : (0 : ℝ) < 1) hsign
    (jvT lX.continuous hU)
    hcont heq (by simp only [intervalIntegral.integral_same]) fq
  · intro rho jD hcompact _
    have h := laa hU hV jh jD (fO rho jD hcompact)
    have b0k (s : ℝ) : bSF (deriv eta) U s =
        alpha * bSF theta U s := by
      dsimp only [bSF]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change deriv eta x * U (g8 x s) = _
        rw [fKF]
        ring
    simpa only [b0k] using h
  · intro rho jD hcompact hs
    have h := laa (hV.const_mul (-c)) hU lX jD
      (kJ rho jD hcompact hs)
    have b0k (s : ℝ) : bSF (deriv theta) (fun p => -c * V p) s =
        (c * alpha) * bSF eta V s := by
      dsimp only [bSF]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change deriv theta x * (-c * V (g8 x s)) = _
        rw [fKG]
        ring
    simpa only [b0k] using h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT.M64
open Poincare.Analysis.Sobolev.Weak abq ah8
  aRH
variable {n m : ℕ} {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => interior pJ
local notation "E" => EuclideanSpace ℝ (Fin ((n + 1) + 1))
theorem ozf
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
    {modulus : ℝ} (aYI : 0 < modulus)
    (ai4 : ∀ C : ah9 (n := (n + 1) + 1)
        e axK c0 c1 H0 H1 (c9 / circumference) degree,
      A.annulus.anI B modulus ≤ C.annulus.anI B modulus)
    (hA : ContinuousOn A.annulus.map S) {p0 : aW} (hp0 : p0 ∈ S) :
    let D := aIg (Real.sqrt modulus) (Real.sqrt_pos.mpr aYI).ne'
    ∃ (q : Q.charts.Point) (u : aW → E) (R : ℝ),
      0 < R ∧ closedBall p0 R ⊆ S ∧
      ContDiffOn ℝ ∞ (u ∘ D) (D ⁻¹' ball p0 R) ∧
      MapsTo u (closedBall p0 R) (extChartAt (𝓡 ((n + 1) + 1)) q).target ∧
      EqOn ((extChartAt (𝓡 ((n + 1) + 1)) q).symm ∘ u)
        A.annulus.map (closedBall p0 R) ∧
      ∀ p ∈ D ⁻¹' ball p0 R, (∑ i : Fin 2,
        aco (aaZ
          (g.c7 (extChartAt (𝓡 ((n + 1) + 1)) q).symm)) (u ∘ D)
          (fun z => fderiv ℝ (u ∘ D) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) p) = 0 := by
  let s := Real.sqrt modulus
  let D := aIg s (Real.sqrt_pos.mpr aYI).ne'
  obtain ⟨q, L, R, hR, hRS, lC, hu0, -, hW, hw⟩ :=
    A.annulus.oyM he.continuous yA hA hp0
  obtain ⟨u, hu, heq⟩ := k87 isClosed_closedBall hu0
  have jU (p : aW) (hp : p ∈ closedBall p0 R) :
      u p = extChartAt (𝓡 ((n + 1) + 1)) q (A.annulus.map p) :=
    (heq hp).trans (lC p hp).2
  have huT : MapsTo u (closedBall p0 R) (extChartAt (𝓡 ((n + 1) + 1)) q).target := by
    intro p hp
    rw [jU p hp]
    exact (extChartAt (𝓡 ((n + 1) + 1)) q).map_source (lC p hp).1
  have hmap : EqOn ((extChartAt (𝓡 ((n + 1) + 1)) q).symm ∘ u)
      A.annulus.map (closedBall p0 R) := by
    intro p hp
    change (extChartAt (𝓡 ((n + 1) + 1)) q).symm (u p) = A.annulus.map p
    rw [jU p hp, (extChartAt (𝓡 ((n + 1) + 1)) q).left_inv (lC p hp).1]
  have hwu (i : Fin 2) (j : Fin ((n + 1) + 1)) : aaK i
      (fun p => L (A.annulus.column i p) j) (fun p => u p j) (ball p0 R) := by
    apply bWv ?_ (Eventually.of_forall fun _ => rfl) (hw i j)
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with p hp
    exact congrArg (fun v : E => v j) (heq (ball_subset_closedBall hp)).symm
  have hlocal (p : aW) (hp : p ∈ ball p0 R) :
      ContDiffAt ℝ ∞ (u ∘ D) (D.symm p) ∧ (∑ i : Fin 2,
        aco (aaZ
          (g.c7 (extChartAt (𝓡 ((n + 1) + 1)) q).symm)) (u ∘ D)
          (fun z => fderiv ℝ (u ∘ D) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) (D.symm p)) = 0 := by
    obtain ⟨rho, jD, cQ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (isOpen_ball.mem_nhds hp)
    have cz0 : closedBall p rho ⊆ closedBall p0 R :=
      cQ.trans ball_subset_closedBall
    have guG : ball p rho ⊆ ball p0 R := ball_subset_closedBall.trans cQ
    obtain ⟨radius, aFj⟩ := oy7
      P Q e he hei axK bb9 A g B hB hb hdiag aYI ai4
      q jD (cz0.trans hRS) hu (fun z hz => huT (cz0 hz))
      (fun i => (hW i).mono_measure (Measure.restrict_mono guG le_rfl))
      (fun i j => (hwu i j).restrict isOpen_ball guG)
      (fun z hz => hmap (cz0 hz))
    have hsm := q6.g8R g q (u ∘ D)
      (fun i z => aWo s i • L (A.annulus.column i (D z)))
      (D.symm p) radius aFj
    exact ⟨hsm, q6.nTB aFj hsm⟩
  refine ⟨q, u, R, hR, hRS, ?_, huT, hmap, ?_⟩
  · intro p hp
    have h := (hlocal (D p) hp).1
    rw [D.symm_apply_apply] at h
    exact h.contDiffWithinAt
  · intro p hp
    have h := (hlocal (D p) hp).2
    simpa only [D.symm_apply_apply] using h
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold
namespace PoincareMT.ah9
open Poincare.Analysis.Sobolev.Weak Proofs.lT
variable {n m : ℕ} {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin n)) M]
  {e : M → Qb ℝ (Fin m)}
  {R : Qb ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem k9i
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (hc0 : Qj (e ∘ c0)) (hc1 : Qj (e ∘ c1))
    (hH0 : ∀ x, H0 (x + c9) = H0 x + D)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + D)
    (T : aW ≃ₜ aW) (hT : Qg ℝ ∞ T) (hi : Qg ℝ ∞ T.symm)
    (kJ : ∀ p, T p 1 = p 1) (hpos : ∀ p, 0 < fderiv ℝ T p e0 0)
    (hpre : T ⁻¹' S = S)
    (hzero : ∀ s, T (g8 0 s) = g8 0 s)
    (p8 : ∀ s, T (g8 c9 s) = g8 c9 s)
    (hshift : ∀ x s, T (g8 (x + c9) s) =
      T (g8 x s) + g8 c9 0) :
    ∃ B : ah9 (n := n) e R c0 c1 H0 H1 k D,
      B.annulus.map = A.annulus.map ∘ T ∧
      (∀ i, ∀ᵐ p ∂mu, B.annulus.column i p =
        if i = 0 then fderiv ℝ T p e0 0 • A.annulus.column 0 (T p)
        else fderiv ℝ T p e1 0 • A.annulus.column 0 (T p) + A.annulus.column 1 (T p)) ∧
      B.arz = (fun x => A.arz (T (g8 x 0) 0)) ∧
      B.aBB = (fun x => A.aBB (T (g8 x 1) 0)) ∧
      (B.phase : aW → ℝ) =ᵐ[mu] A.phase ∘ T := by
  have hl := A.cQq hH0 hH1
  obtain ⟨Q, b5A, k9j⟩ := A.annulus.k9i (hc0.comp hl.1)
    (hc1.comp hl.2) T hT hi kJ hpos hpre hzero p8
  let u : aW → ℝ := A.phase ∘ T
  let W := fun (i : Fin 2) (p : aW) =>
    if i = 0 then fderiv ℝ T p e0 0 * A.azH 0 (T p)
    else fderiv ℝ T p e1 0 * A.azH 0 (T p) + A.azH 1 (T p)
  have hu : MemLp u 2 mu := h7P T
    (hT.of_le (by simp)) (hi.of_le (by simp)) kJ hpos hpre (Lp.memLp A.phase)
  have hW (i : Fin 2) : MemLp (W i) 2 mu := by
    fin_cases i
    · exact jvA T (hT.of_le (by simp))
        (hi.of_le (by simp)) kJ hpos hpre (Lp.memLp (A.azH 0)) 0
    · exact (jvA T (hT.of_le (by simp))
        (hi.of_le (by simp)) kJ hpos hpre (Lp.memLp (A.azH 0)) 1).add
        (h7P T (hT.of_le (by simp)) (hi.of_le (by simp))
          kJ hpos hpre (Lp.memLp (A.azH 1)))
  let phase := hu.toLp u
  let column := fun i => (hW i).toLp (W i)
  have zW : (phase : aW → ℝ) =ᵐ[mu] u := hu.coeFn_toLp
  have aPw (i : Fin 2) : (column i : aW → ℝ) =ᵐ[mu] W i := (hW i).coeFn_toLp
  have hq := k9k T (hi.differentiable (by simp)) hpre
  have hint (i : Fin 2) (phi : aW → ℝ) :
      (∫ p in S, phi p * column i p) = ∫ p in S, phi p * W i p :=
    integral_congr_ae ((aPw i).mono fun p hp => congrArg (phi p * ·) hp)
  have hvalue (phi : aW → ℝ) :
      (∫ p in S, phi p * phase p) = ∫ p in S, phi p * A.phase (T p) :=
    integral_congr_ae (zW.mono fun p hp => congrArg (phi p * ·) hp)
  have hw (i : Fin 2) : aaK i (W i) u S := by
    have h := oza T hT hi kJ hpos hpre
      (Lp.memLp A.phase) (Lp.memLp (A.azH 0)) (Lp.memLp (A.azH 1))
      (A.cZU 0) (A.cZU 1)
    fin_cases i
    · exact h.1
    · exact h.2
  have hm (s : ℝ) : StrictMono (fun x => T (g8 x s) 0) :=
    strictMono_of_hasDerivAt_pos
      (fun x => guE (hT.differentiable (by simp)) x s)
      (fun x => hpos (g8 x s))
  have fda (x s : ℝ) : T (g8 (x + c9) s) 0 =
      T (g8 x s) 0 + c9 := by
    rw [hshift]
    rfl
  have ajN : ∀ psi : aW → ℝ, Qg ℝ 1 psi →
      (∀ s ∈ Icc (0 : ℝ) 1,
        psi (g8 c9 s) = psi (g8 0 s)) →
      (∫ p in S, psi p • A.azH 0 p) +
        (∫ p in S, fderiv ℝ psi p e0 • A.phase p) =
      (∫ s in Icc (0 : ℝ) 1, psi (g8 c9 s)) • D := by
    intro psi aad p8
    simpa only [smul_eq_mul, mul_comm] using A.czU psi aad p8
  let B : ah9 (n := n) e R c0 c1 H0 H1 k D := {
    arz := fun x => A.arz (T (g8 x 0) 0)
    aBB := fun x => A.aBB (T (g8 x 1) 0)
    c9X := A.c9X.comp (hm 0).monotone
    c9Y := A.c9Y.comp (hm 1).monotone
    cQr := fun x => by rw [fda, A.cQr]
    cQs := fun x => by rw [fda, A.cQs]
    d6p := by rw [hzero]; exact A.d6p
    d6q := by rw [hzero]; exact A.d6q
    annulus := Q
    phase := phase
    azH := column
    cZU := fun i => bWv zW.symm (aPw i).symm (hw i)
    cay := by
      filter_upwards [hq.ae_eq A.cay, zW] with p hp hu
      rw [b5A]
      exact hp.trans (congrArg (fun z => lO (k * z)) hu.symm)
    offset := A.offset
    dPR := A.dPR
    csK := fun phi hp => by
      rw [hint, hvalue]
      have hbd : ∀ psi : aW → ℝ, Qg ℝ 1 psi →
          (∫ p in S, psi p • A.azH 1 p) +
            (∫ p in S, fderiv ℝ psi p e1 • A.phase p) =
          ∫ x in Icc (0 : ℝ) c9,
            psi (g8 x 1) • (H1 (A.aBB x) + A.offset) -
              psi (g8 x 0) • H0 (A.arz x) := by
        intro psi aad
        exact A.csK psi aad
      simpa only [W, show (1 : Fin 2) ≠ 0 from by decide, ite_false,
        smul_eq_mul, Function.comp_apply] using
        ozb T hT hi kJ hpos hpre hzero p8
          (Lp.memLp A.phase) (Lp.memLp (A.azH 0)) (Lp.memLp (A.azH 1))
          (H0.continuous.comp hl.1) ((H1.continuous.comp hl.2).add_const A.offset) D
          hbd ajN phi hp
    czU := fun phi hp hs => by
      rw [hint, hvalue]
      simpa only [W, ite_true, smul_eq_mul, mul_comm] using
        ozc T hT hi kJ hpos hpre hzero p8
          A.phase (A.azH 0) D ajN phi hp hs }
  exact ⟨B, b5A, k9j, rfl, rfl, zW⟩
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Poincare.Analysis.Sobolev.bgM
namespace PoincareMT
local notation "K" => pJ
local notation "S" => interior K
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
private theorem ovc {eta rho : ℝ → ℝ}
    (jh : Qg ℝ ∞ eta) (jD : Qg ℝ ∞ rho) (p : aW) :
    fderiv ℝ (fun q : aW => eta (q 0) * rho (q 1)) p e0 =
      deriv eta (p 0) * rho (p 1) ∧
    fderiv ℝ (fun q : aW => eta (q 0) * rho (q 1)) p e1 =
      eta (p 0) * deriv rho (p 1) := by
  have h0 := ((jh.differentiable (by simp) (p 0)).hasDerivAt
    ).comp_hasFDerivAt p ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt)
  have h1 := ((jD.differentiable (by simp) (p 1)).hasDerivAt
    ).comp_hasFDerivAt p ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt)
  have hd := (h0.mul h1).fderiv
  change fderiv ℝ (fun q : aW => eta (q 0) * rho (q 1)) p = _ at hd
  rw [hd]
  simp [mul_comm]
private theorem ufQ {eta rho : ℝ → ℝ}
    (jh : tsupport eta ⊆ Ioo (0 : ℝ) c9)
    (jD : tsupport rho ⊆ Ioo (0 : ℝ) 1) :
    HasCompactSupport (fun p : aW => eta (p 0) * rho (p 1)) ∧
      tsupport (fun p : aW => eta (p 0) * rho (p 1)) ⊆ S := by
  have hsub : tsupport (fun p : aW => eta (p 0) * rho (p 1)) ⊆ S := by
    intro p hp
    have h0 := jh (tsupport_comp_subset_preimage eta
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      (tsupport_mul_subset_left hp))
    have h1 := jD (tsupport_comp_subset_preimage rho
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      (tsupport_mul_subset_right hp))
    exact (aZJ p).mpr ⟨h0.1, h0.2, h1⟩
  exact ⟨aR3.of_isClosed_subset (isClosed_tsupport _)
    (hsub.trans interior_subset), hsub⟩
theorem ufR
    {U V : aW → ℝ} {c : ℝ}
    (hU : Qn ℝ 1 U S) (hV : Qn ℝ 1 V S)
    (hUV : ∀ p ∈ S, fderiv ℝ U p e1 = c * fderiv ℝ V p e0)
    {eta rho : ℝ → ℝ} (jh : Qg ℝ ∞ eta) (jD : Qg ℝ ∞ rho)
    (fKd : tsupport eta ⊆ Ioo (0 : ℝ) c9)
    (fKe : tsupport rho ⊆ Ioo (0 : ℝ) 1) :
    (∫ p in S, eta (p 0) * deriv rho (p 1) * U p) =
      c * ∫ p in S, deriv eta (p 0) * rho (p 1) * V p := by
  let phi := fun p : aW => eta (p 0) * rho (p 1)
  have hp : Qg ℝ ∞ phi :=
    (jh.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      (jD.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  obtain ⟨hc, hs⟩ := ufQ fKd fKe
  have hu := enI isOpen_interior hU hp hc hs e1
  have hv := enI isOpen_interior hV hp hc hs e0
  have heq : (∫ p in S, phi p * fderiv ℝ U p e1) =
      c * ∫ p in S, phi p * fderiv ℝ V p e0 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hpS
    rw [hUV p hpS]
    ring
  simp only [smul_eq_mul] at hu hv
  rw [hu, hv] at heq
  have hu' : (∫ p in S, fderiv ℝ phi p e1 * U p) =
      ∫ p in S, eta (p 0) * deriv rho (p 1) * U p := by
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      dsimp only [phi]
      rw [(ovc jh jD p).2]
  have hv' : (∫ p in S, fderiv ℝ phi p e0 * V p) =
      ∫ p in S, deriv eta (p 0) * rho (p 1) * V p := by
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      dsimp only [phi]
      rw [(ovc jh jD p).1]
  rw [hu', hv'] at heq
  linarith
theorem ufS
    {U V : aW → ℝ} {c : ℝ}
    (hU : Qn ℝ 1 U S) (hV : Qn ℝ 1 V S)
    (hUi : Integrable U mu) (hVi : Integrable V mu)
    (hUV : ∀ p ∈ S, fderiv ℝ U p e1 = c * fderiv ℝ V p e0)
    {eta rho : ℝ → ℝ} (jh : Qg ℝ ∞ eta) (jD : Qg ℝ ∞ rho)
    (aqQ : eta 0 = 0) (dAm : eta c9 = 0)
    (fKe : tsupport rho ⊆ Ioo (0 : ℝ) 1) :
    (∫ p in S, eta (p 0) * deriv rho (p 1) * U p) =
      c * ∫ p in S, deriv eta (p 0) * rho (p 1) * V p := by
  have hI : ∀ᵐ p ∂mu, p 0 ∈ Ioo (0 : ℝ) c9 := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    have hh := (aZJ p).mp hp
    exact ⟨hh.1, hh.2.1⟩
  have hleft := (ovd
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable hI
    (dPP hUi
      ((jD.continuous_deriv (by simp)).comp (EuclideanSpace.proj 1).continuous))
    jh aqQ dAm).1
  have hright := (ovd
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable hI
    (dPP hVi
      (jD.continuous.comp (EuclideanSpace.proj 1).continuous))
    jh aqQ dAm).2.const_mul c
  simp only [smul_eq_mul, ← mul_assoc] at hleft hright
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [] with j
  exact (ufR hU hV hUV
    (k7G jh j) jD
    (ufT j).2 fKe).symm
end PoincareMT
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
def a2S (e : Qi Cover Cover) : Cover → Plane :=
  afM ∘ e.symm
theorem k8g (e : Qi Cover Cover)
    (hei : Qn ℝ ∞ e.symm e.target) :
    Qn ℝ ∞ (a2S e) e.target := by
  intro y hy
  exact (bfx.contDiffAt.comp y
    (hei.contDiffAt (e.open_target.mem_nhds hy))).contDiffWithinAt
theorem ov4 (e : Qi Cover Cover)
    (hsource : e.source = ajY)
    (htarget : e.target = bSA)
    (av3 : ∀ z ∈ e.source, e (z + (0, 1)) = e z + (0, 1))
    {y : Cover} (hy : y ∈ e.target) :
    a2S e (y + (0, 1)) = a2S e y := by
  have hy' : y + (0, 1) ∈ e.target := by
    rw [htarget] at hy ⊢
    simpa [bSA] using hy
  have hz : e.symm y ∈ e.source := e.map_target hy
  have hz' : e.symm y + (0, 1) ∈ e.source := by
    rw [hsource] at hz ⊢
    simpa [ajY] using hz
  have hinv : e.symm (y + (0, 1)) = e.symm y + (0, 1) := by
    apply e.injOn (e.map_target hy') hz'
    rw [e.right_inv hy', av3 _ hz, e.right_inv hy]
  simp only [a2S, Function.comp_apply, hinv, d6s]
theorem umj {H : Plane → ℝ} {V : Cover → ℝ}
    (hHs : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    (P : ℝ) {z : Cover} (hz : z ∈ ajY) (v : Cover) :
    fderiv ℝ (a1C H V P) z v =
      (fderiv ℝ H (afM z) (fderiv ℝ afM z v),
        bqy D H (afM z) (fderiv ℝ afM z v) / P) := by
  have hHc : ContDiffAt ℝ ∞ H (afM z) := contMDiffAt_iff_contDiffAt.mp
    (hHs.contMDiffAt (a5t.mem_nhds (bWw hz)))
  have hH := (hHc.differentiableAt (by simp)).hasFDerivAt
  have hC := (bfx.differentiable (by simp) z).hasFDerivAt
  have dNs : HasFDerivAt (fun y => V y / P) (P⁻¹ • aVH D H z) z := by
    convert! (hdV z hz).const_smul P⁻¹ using 1
    ext y
    simp [div_eq_mul_inv, mul_comm]
  have hF := (hH.comp z hC).prodMk dNs
  change HasFDerivAt (a1C H V P) _ z at hF
  rw [hF.fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    smul_apply, smul_eq_mul, aVH, div_eq_mul_inv, mul_comm]
theorem k8y {H : Plane → ℝ} {V : Cover → ℝ}
    (hHs : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    (P : ℝ) (e : Qi Cover Cover)
    (hsource : e.source = ajY)
    (he : (e : Cover → Cover) = a1C H V P)
    (hes : Qn ℝ ∞ e e.source)
    (hei : Qn ℝ ∞ e.symm e.target)
    {y : Cover} (hy : y ∈ e.target) (v : Cover) :
    (fderiv ℝ H (a2S e y)
        (fderiv ℝ (a2S e) y v),
      bqy D H (a2S e y)
        (fderiv ℝ (a2S e) y v) / P) = v := by
  have hz : e.symm y ∈ e.source := e.map_target hy
  have hz' : e.symm y ∈ ajY := hsource ▸ hz
  have hed := (hes.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)
  have b5z := (hei.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hcomp : (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y) =
      ContinuousLinearMap.id ℝ Cover := by
    rw [← fderiv_comp y hed b5z]
    have heq : (e : Cover → Cover) ∘ e.symm =ᶠ[𝓝 y] id := by
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      exact e.right_inv hz
    simpa only [fderiv_id] using heq.fderiv_eq (𝕜 := ℝ)
  have hF : fderiv ℝ (a2S e) y =
      (fderiv ℝ afM (e.symm y)).comp (fderiv ℝ e.symm y) :=
    fderiv_comp y (bfx.differentiable (by simp) _) b5z
  have h := congrArg (fun A : Cover →L[ℝ] Cover => A v) hcomp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  rw [he, umj D hHs hdV P hz'] at h
  rw [hF]
  exact h
theorem owM {H : Plane → ℝ} {V : Cover → ℝ}
    (hHs : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    {P : ℝ} (hP : P ≠ 0) (e : Qi Cover Cover)
    (hsource : e.source = ajY)
    (he : (e : Cover → Cover) = a1C H V P)
    (hes : Qn ℝ ∞ e e.source)
    (hei : Qn ℝ ∞ e.symm e.target)
    {y : Cover} (hy : y ∈ e.target) (v w : Cover) :
    g.inner (a2S e y)
        (D.gradient H (a2S e y))
        (D.gradient H (a2S e y)) *
      g.inner (a2S e y)
        (fderiv ℝ (a2S e) y v)
        (fderiv ℝ (a2S e) y w) =
      v.1 * w.1 + P ^ 2 * v.2 * w.2 := by
  have hv := k8y D hHs hdV P e hsource he hes hei hy v
  have hw := k8y D hHs hdV P e hsource he hes hei hy w
  have hv0 := congrArg Prod.fst hv
  have hw0 := congrArg Prod.fst hw
  dsimp only at hv0 hw0
  have hv1 : bqy D H (a2S e y)
      (fderiv ℝ (a2S e) y v) = v.2 * P :=
    (div_eq_iff hP).mp (congrArg Prod.snd hv)
  have hw1 : bqy D H (a2S e y)
      (fderiv ℝ (a2S e) y w) = w.2 * P :=
    (div_eq_iff hP).mp (congrArg Prod.snd hw)
  rw [← oxw D H, hv0, hw0, hv1, hw1]
  ring
end PoincareMT.agK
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
theorem oDY
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T a b : ℝ}
    (hinj : InjOn gamma (Icc 0 T))
    (ha : 0 < a) (hb : b < T)
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : IsCompact K)
    (kO : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma '' Icc 0 T ∪ K) (hfV : frontier V = frontier U)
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
          (∀ i, (B i).carrier ⊆ S i '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-rho) rho)) ∧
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
    apply uIg hg.continuous hinj (hstep i)
      (ha.trans_le (j8 i.castSucc).1) ((j8 i.succ).2.trans_lt hb) hK
      (fun t ht => kO t ⟨ha.trans_le ((j8 i.castSucc).1.trans ht.1),
        (ht.2.trans (j8 i.succ).2).trans_lt hb⟩) hU cW
      (L i) (G i) (hf i) (r7 i).1 (r7 i).2.1 (r7 i).2.2.2.1
      (r7 i).2.2.2.2.1 (r7 i).2.2.2.2.2 (P i)
    simpa only [Prod.eta, (L i).symm_apply_apply] using
      oFE hg hinj
        ⟨ha.trans_le (j8 i.castSucc).1, (j8 i.castSucc).2.trans_lt hb⟩ l7 hK
        (kO _ ⟨ha.trans_le (j8 i.castSucc).1, (j8 i.castSucc).2.trans_lt hb⟩)
        hU hV hUV cW hfV
        (acX _ ⟨ha.trans_le (j8 i.castSucc).1, (j8 i.castSucc).2.trans_lt hb⟩)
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
  refine ⟨B, hsub, ?_, fun i j hij => (hdisjoint i j hij).mono (hsub i) (hsub j), ?_, ?_⟩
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
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem uDY
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T : ℝ} (hT : 0 < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    (hind : LinearIndependent ℝ
      (![deriv gamma 0, -deriv gamma T] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma t + z • ajJ (deriv gamma t) ∈ U) :
    ∃ (H : OpenPartialHomeomorph (ℝ × ℝ) d6) (r : ℝ)
      (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
      (W : Set d6) (positive : Bool) (d : ℝ → d6),
      let caps (i : Bool × Bool) :=
        F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
      let C := ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)), caps i
      0 < r ∧ r ≤ T / 3 ∧ (0 : ℝ × ℝ) ∈ H.source ∧ H 0 = gamma 0 ∧
      ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
      (∀ s : ℝ, H (s, 0) = gamma s) ∧
      (∀ s : ℝ, H (0, s) = gamma (T - s)) ∧
      (∀ i : Bool × Bool, ∀ s ∈ Icc (0 : ℝ) r,
        aey 0 i (s, 0) ∈ H.source ∧
        aey 0 i (0, s) ∈ H.source) ∧
      (∀ i,
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source ∧
        (F i).target ⊆ H.target ∧
        ContDiffOn ℝ ∞ (F i) (F i).source ∧
        ContDiffOn ℝ ∞ (F i).symm (F i).target ∧
        (∀ s ∈ Icc (0 : ℝ) r, F i (s, 0) = H (aey 0 i (s, 0))) ∧
        (∀ s ∈ Icc (0 : ℝ) r, F i (0, s) = H (aey 0 i (0, s))) ∧
        (∀ t : ℝ, F i ((1 - t) * r, t * r) =
          (1 - t) • F i (r, 0) + t • F i (0, r)) ∧
        caps i ⊆ H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ∧
        caps i ∩ H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
          H '' ((aey 0 i) ''
            ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r)))) ∧
      IsOpen W ∧ gamma 0 ∈ W ∧ IsCompact C ∧ C ⊆ closure U ∧ W ∩ closure U ⊆ C ∧
      C ∩ gamma '' Icc 0 T = gamma '' Icc 0 r ∪ gamma '' Icc (T - r) T ∧
      ∃ (n : ℕ) (c : Fin (n + 1) → ℝ)
        (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
        (G : Fin n → OpenPartialHomeomorph ℝ ℝ) (f : Fin n → ℝ → ℝ),
        0 < n ∧ StrictMono c ∧ c 0 = r ∧ c (Fin.last n) = T - r ∧
        ∃ epsilon > 0, epsilon ≤ 1 ∧
          ∀ lengths : Fin (n + 1) → ℝ,
            (∀ k, lengths k ∈ Ioo (0 : ℝ) epsilon) →
            ∃ B : ∀ i : Fin n,
              ajc
                (m8.trans (L i).symm).toHomeomorph.toOpenPartialHomeomorph
                (f i) (G i (c i.castSucc)) (G i (c i.succ))
                (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
                (L i (d (c i.succ))).1 (L i (d (c i.succ))).2
                (lengths i.castSucc) (lengths i.succ),
              (∀ i, (B i).akz = gamma '' Icc (c i.castSucc) (c i.succ) ∧
                (B i).akV = segment ℝ (gamma (c i.castSucc))
                  (gamma (c i.castSucc) + lengths i.castSucc • d (c i.castSucc)) ∧
                (B i).ajW = segment ℝ (gamma (c i.succ))
                  (gamma (c i.succ) + lengths i.succ • d (c i.succ)) ∧
                (B i).carrier ⊆ closure U ∧ (B i).carrier \ (B i).akz ⊆ U) ∧
              (∀ i j : Fin n, i.succ < j.castSucc → Disjoint (B i).carrier (B j).carrier) ∧
              (∀ i j : Fin n, i.succ = j.castSucc →
                (B i).carrier ∩ (B j).carrier = segment ℝ (gamma (c i.succ))
                  (gamma (c i.succ) + lengths i.succ • d (c i.succ))) ∧
              ∀ i, C ∩ (B i).carrier =
                (if c i.castSucc = r then (B i).akV else ∅) ∪
                  (if c i.succ = T - r then (B i).ajW else ∅) := by
  classical
  obtain ⟨H, r, F, W, positive, hr, aSD, h0, hbase, hH, hHi, mJ, aEv,
    cQ, _, _, hF, hW, hpW, hsub, hcover, kS⟩ :=
    uDZ hg hT j6 hinj hind hU hV hdisj hfU hfV
  let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
  let C := ⋃ i : Bool × Bool, ⋃ (_ : occupied i),
    F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
  have hcompact : IsCompact C := by
    apply isCompact_iUnion
    intro i
    apply isCompact_iUnion
    intro _
    exact d6Y (F i) (hF i).1
  have hrT : r < T := by linarith
  have agG : r < T - r := by linarith
  have h9h (i : Bool × Bool) (hi : occupied i) :
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ C :=
    fun _ hz => mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hz⟩⟩
  have oDS := h9h (true, positive) (by cases positive <;> simp [occupied])
  have oDT := h9h (positive, true) (by cases positive <;> simp [occupied])
  have oDU : ∀ s ∈ Icc (0 : ℝ) r, F (true, positive) (s, 0) = gamma s := by
    intro s hs
    simpa [awP, mJ] using (hF (true, positive)).2.2.2.2.1 s hs
  have oDV : ∀ s ∈ Icc (0 : ℝ) r, F (positive, true) (0, s) = gamma (T - s) := by
    intro s hs
    simpa [awP, aEv] using (hF (positive, true)).2.2.2.2.2.1 s hs
  let dl := F (true, positive) (0, r) - F (true, positive) (r, 0)
  let dr := F (positive, true) (r, 0) - F (positive, true) (0, r)
  have hdl : 0 < inner ℝ (ajJ (deriv gamma r)) dl :=
    oDW hg j6 hinj l7 hU hV hdisj hfU hfV acX
      hr hrT (F (true, positive)) (hF _).1 (hF _).2.2.1 (hF _).2.2.2.1
      (hF _).2.2.2.2.2.2.1 (oDS.trans hsub) false false oDU
  have hdr : 0 < inner ℝ (ajJ (deriv gamma (T - r))) dr :=
    oDW hg j6 hinj l7 hU hV hdisj hfU hfV acX
      hr hrT (F (positive, true)) (hF _).1 (hF _).2.2.1 (hF _).2.2.2.1
      (hF _).2.2.2.2.2.2.1 (oDT.trans hsub) true true oDV
  let d : ℝ → d6 := fun t =>
    if t = r then dl else if t = T - r then dr else ajJ (deriv gamma t)
  have hda : d r = dl := by simp [d]
  have hdb : d (T - r) = dr := by simp [d, ne_of_gt agG]
  have hd : ∀ t ∈ Icc r (T - r), 0 < inner ℝ (ajJ (deriv gamma t)) (d t) := by
    intro t ht
    by_cases hta : t = r
    · simpa only [hta, hda] using hdl
    by_cases htb : t = T - r
    · simpa only [htb, hdb] using hdr
    have hreg := l7 t ⟨hr.trans_le ht.1, ht.2.trans_lt (sub_lt_self T hr)⟩
    have alH : ajJ (deriv gamma t) ≠ 0 := by
      intro hz
      exact hreg (ajJ.injective (by simpa only [map_zero] using hz))
    simpa only [d, if_neg hta, if_neg htb] using real_inner_self_pos.mpr alH
  have arf : ∀ z ∈ Icc (0 : ℝ) 1,
      gamma r + z • d r ∈ C ∧ gamma (T - r) + z • d (T - r) ∈ C := by
    intro z hz
    constructor
    · apply oDS
      refine ⟨((1 - z) * r, z * r),
        ⟨mul_nonneg (sub_nonneg.mpr hz.2) hr.le, mul_nonneg hz.1 hr.le, by dsimp; nlinarith⟩, ?_⟩
      rw [(hF _).2.2.2.2.2.2.1, hda, ← oDU r ⟨hr.le, le_rfl⟩]
      dsimp [dl]
      module
    · apply oDT
      refine ⟨((1 - (1 - z)) * r, (1 - z) * r),
        ⟨by nlinarith [mul_nonneg hz.1 hr.le],
          mul_nonneg (sub_nonneg.mpr hz.2) hr.le, by dsimp; nlinarith⟩, ?_⟩
      rw [(hF _).2.2.2.2.2.2.1, hdb, ← oDV r ⟨hr.le, le_rfl⟩]
      dsimp [dr]
      module
  obtain ⟨cs5, WA, hWA, haW, hnA, hkA, hsA⟩ :=
    oDX hg hr hrT hinj H hbase mJ aEv F
      (fun i => (hF i).1) (fun i => (hF i).2.2.1) (fun i => (hF i).2.2.2.1)
      (fun i => (hF i).2.2.2.2.1) (fun i => (hF i).2.2.2.2.2.1)
      (fun i => (hF i).2.2.2.2.2.2.1) (fun i => (hF i).2.2.2.2.2.2.2.1) positive false
  obtain ⟨cs6, WB, hWB, hbW, hnB, hkB, hsB⟩ :=
    oDX hg hr hrT hinj H hbase mJ aEv F
      (fun i => (hF i).1) (fun i => (hF i).2.2.1) (fun i => (hF i).2.2.2.1)
      (fun i => (hF i).2.2.2.2.1) (fun i => (hF i).2.2.2.2.2.1)
      (fun i => (hF i).2.2.2.2.2.2.1) (fun i => (hF i).2.2.2.2.2.2.2.1) positive true
  change cs5 (deriv gamma r) = 1 at hnA
  change cs6 (deriv gamma (T - r)) = -1 at hnB
  change cs5 dl = 0 at hkA
  change cs6 dr = 0 at hkB
  have hI : Icc r (T - r) ⊆ Ico (0 : ℝ) T :=
    fun _ ht => ⟨hr.le.trans ht.1, ht.2.trans_lt (sub_lt_self T hr)⟩
  have dmP : ∀ t ∈ Ioo r (T - r), gamma t ∉ C :=
    oDJ hr hrT j6 hinj (subset_of_eq kS)
  obtain ⟨n, c, L, G, f, hf, P, rho, jD, hn, hc, fO, hlast,
    r7, aa9, hdisjoint, hadj, eNw⟩ :=
    lcq hg agG (hinj.mono hI)
      (fun t ht => l7 t ⟨hr.trans_le ht.1, ht.2.trans_lt (sub_lt_self T hr)⟩)
      d hd hcompact.isClosed dmP cs5 cs6
      (by simpa only [hda] using hkA) (by simpa only [hdb] using hkB)
      (by rw [hnA]; norm_num) (by rw [hnB]; norm_num) hWA hWB haW hbW
      (fun z hz => hsA z ⟨hz.2, hz.1⟩) (fun z hz => hsB z ⟨hz.2, hz.1⟩)
  have aQl := uDn hg j6 hinj hr
    (sub_lt_self T hr) l7 hU hfU acX d hd arf c L G f hf P hc fO hlast
    r7 jD (fun i => (aa9 i).2.2) hdisjoint hadj eNw
  exact ⟨H, r, F, W, positive, d, hr, aSD, h0, hbase, hH, hHi, mJ, aEv,
    cQ, hF, hW, hpW, hcompact, hsub, hcover, kS,
    n, c, L, G, f, hn, hc, fO, hlast, aQl⟩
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
structure cHK {J : Type*}
    (alpha beta : J → ℝ → d6) (A B : J → ℝ)
    (U : Set d6) where
  chart : J → Qi (ℝ × ℝ) d6
  radius : J → ℝ
  cap : J → Bool × Bool → Qi (ℝ × ℝ) d6
  neighborhood : J → Set d6
  positive : J → Bool
  radius_pos : ∀ j, 0 < radius j
  cHP : ∀ j, radius j ≤ min (A j) (B j) / 3
  lfA : ∀ j, (0 : ℝ × ℝ) ∈ (chart j).source
  base : ∀ j, chart j 0 = alpha j 0
  smooth : ∀ j, Qn ℝ ∞ (chart j) (chart j).source
  yF : ∀ j, Qn ℝ ∞ (chart j).symm (chart j).target
  c0e : ∀ j (s : ℝ), chart j (s, 0) = alpha j s
  c0f : ∀ j (s : ℝ), chart j (0, s) = beta j s
  d7g : ∀ j (i : Bool × Bool), ∀ s ∈ Icc (0 : ℝ) (radius j),
    aey 0 i (s, 0) ∈ (chart j).source ∧
      aey 0 i (0, s) ∈ (chart j).source
  iau : ∀ j, ∀ q ∈ (chart j).source, chart j q ∈ frontier U ↔
    (q.1 = 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.2 = 0)
  lfB : ∀ j, ∀ q ∈ (chart j).source, chart j q ∈ closure U ↔
    if positive j then 0 ≤ q.1 ∧ 0 ≤ q.2 else q.1 ≤ 0 ∨ q.2 ≤ 0
  erR : ∀ j i,
    {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ radius j} ⊆ (cap j i).source
  lfC : ∀ j i, (cap j i).target ⊆ (chart j).target
  erS : ∀ j i, Qn ℝ ∞ (cap j i) (cap j i).source
  cHO : ∀ j i, Qn ℝ ∞ (cap j i).symm (cap j i).target
  dQv : ∀ j i, ∀ s ∈ Icc (0 : ℝ) (radius j),
    cap j i (s, 0) = chart j (aey 0 i (s, 0))
  dQw : ∀ j i, ∀ s ∈ Icc (0 : ℝ) (radius j),
    cap j i (0, s) = chart j (aey 0 i (0, s))
  erT : ∀ j i (t : ℝ), cap j i ((1 - t) * radius j, t * radius j) =
    (1 - t) • cap j i (radius j, 0) + t • cap j i (0, radius j)
  erU : ∀ j i,
    cap j i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ radius j} ⊆
      chart j '' ((chart j).source ∩ (aey 0 i) ''
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2})
  iaH : ∀ j i,
    (cap j i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ radius j}) ∩
      chart j '' ((chart j).source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
        chart j '' ((aey 0 i) ''
          ((Icc (0 : ℝ) (radius j) ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) (radius j))))
  a5x : ∀ j, IsOpen (neighborhood j)
  aKG : ∀ j, alpha j 0 ∈ neighborhood j
  compact : ∀ j, Qk (dm2 (cap j) (radius j) (positive j))
  occupied : ∀ j, dm2 (cap j) (radius j) (positive j) ⊆ closure U
  gv1 : ∀ j, neighborhood j ∩ closure U ⊆
    dm2 (cap j) (radius j) (positive j)
  b5F : ∀ j,
    dm2 (cap j) (radius j) (positive j) ∩ frontier U =
      alpha j '' Icc 0 (radius j) ∪ beta j '' Icc 0 (radius j)
  separated : Pairwise (fun j k => Disjoint
    (dm2 (cap j) (radius j) (positive j))
    (dm2 (cap k) (radius k) (positive k)))
namespace cHK
abbrev carrier {J : Type*} {alpha beta : J → ℝ → d6} {A B : J → ℝ}
    {U : Set d6} (C : cHK alpha beta A B U)
    (j : J) : Set d6 :=
  dm2 (C.cap j) (C.radius j) (C.positive j)
end cHK
theorem uNp
    {J : Type*} [Finite J] (alpha beta : J → ℝ → d6)
    (A B : J → ℝ) (K : J → Set d6)
    (ha : ∀ j, Qg ℝ ∞ (alpha j)) (hb : ∀ j, Qg ℝ ∞ (beta j))
    (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j)
    (hai : ∀ j, InjOn (alpha j) (Icc 0 (A j)))
    (hbi : ∀ j, InjOn (beta j) (Icc 0 (B j)))
    (hbase : ∀ j, beta j 0 = alpha j 0)
    (hind : ∀ j, LinearIndependent ℝ
      (![deriv (alpha j) 0, deriv (beta j) 0] : Fin 2 → d6))
    (hK : ∀ j, Qk (K j)) (hpK : ∀ j, alpha j 0 ∉ K j)
    (aDj : Function.Injective (fun j => alpha j 0))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V)
    (hfU : ∀ j, frontier U = alpha j '' Icc 0 (A j) ∪ beta j '' Icc 0 (B j) ∪ K j)
    (hfV : frontier V = frontier U) :
    Nonempty (cHK alpha beta A B U) := by
  classical
  obtain ⟨H, r, F, W, positive, z4, hsep⟩ :=
    oGG alpha beta A B K ha hb hA hB hai hbi
      hbase hind hK hpK aDj hU hV hdisj hfU hfV
  choose hr aSD hzero bfD hH hHi mJ aEv cQ hf hc bhc
    hW hpW hcompact hsub hcover kS using z4
  exact ⟨{
    chart := H
    radius := r
    cap := F
    neighborhood := W
    positive := positive
    radius_pos := hr
    cHP := aSD
    lfA := hzero
    base := bfD
    smooth := hH
    yF := hHi
    c0e := mJ
    c0f := aEv
    d7g := cQ
    iau := hf
    lfB := hc
    erR := fun j i => (bhc j i).1
    lfC := fun j i => (bhc j i).2.1
    erS := fun j i => (bhc j i).2.2.1
    cHO := fun j i => (bhc j i).2.2.2.1
    dQv := fun j i => (bhc j i).2.2.2.2.1
    dQw := fun j i => (bhc j i).2.2.2.2.2.1
    erT := fun j i => (bhc j i).2.2.2.2.2.2.1
    erU := fun j i => (bhc j i).2.2.2.2.2.2.2.1
    iaH := fun j i => (bhc j i).2.2.2.2.2.2.2.2
    a5x := hW
    aKG := hpW
    compact := hcompact
    occupied := hsub
    gv1 := hcover
    b5F := kS
    separated := hsep }⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem gvt
    {I : Type*} [Finite I] (face : I → auq d6)
    (F : I → Qi d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ v : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i v)})
    (p : I × Fin 3)
    (dak : ∀ q : I × Fin 3,
      au9 face q.1 q.2 = au9 face p.1 p.2 → q = p) :
    ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆
      frontier (⋃ i, (face i).carrier) := by
  classical
  rcases p with ⟨i, k⟩
  have hopen {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      ((face i).boundary k).map t ∈ frontier (⋃ j, (face j).carrier) := by
    let q := ((face i).boundary k).map t
    have bH1 : q ∈ ((face i).boundary k).map '' Icc (0 : ℝ) 1 :=
      mem_image_of_mem _ (Ioo_subset_Icc_self ht)
    have aCe : q ∈ frontier (face i).carrier :=
      (face i).aPE k bH1
    have aRd : q ∈ (face i).carrier := (face i).aoL.frontier_subset aCe
    have gvX (v : Fin 3) : q ≠ F i (b i v) := by
      intro hv
      have hv' : F i (adz (b i (k.succAbove 0)) (b i (k.succAbove 1)) t) =
          F i (b i v) := by
        change (F i ∘ adz (b i (k.succAbove 0)) (b i (k.succAbove 1))) t = _
        rw [← fq]
        exact hv
      rcases Euler.fFX (F i) (b i) (hsource i) k v
        (Ioo_subset_Icc_self ht) hv' with hzero | hone
      · exact ht.1.ne' hzero
      · exact ht.2.ne hone
    have abZ (j : I) (hji : j ≠ i) : q ∉ (face j).carrier := by
      intro hj
      rcases hinter i j hji.symm with ⟨k', l, hk, hl⟩ | ⟨v, hv⟩
      · by_cases hkk : k' = k
        · subst k'
          have he := (dkW face j i l k).mpr hl.symm
          exact hji (congrArg Prod.fst (dak (j, l) he))
        · have oGm := hk ▸ (show q ∈ (face i).carrier ∩ (face j).carrier from ⟨aRd, hj⟩)
          rw [fq] at bH1 oGm
          have hv := Euler.h9j (F i) (b i) (hsource i) k k'
            (Ne.symm hkk) ⟨bH1, oGm⟩
          rcases hv with hv | hv
          · exact gvX _ hv
          · exact gvX _ (mem_singleton_iff.mp hv)
      · exact gvX v (mem_singleton_iff.mp (hv ⟨aRd, hj⟩))
    let other := ⋃ j : {j : I // j ≠ i}, (face j).carrier
    have hclosed : IsClosed other :=
      isClosed_iUnion_of_finite (fun j => (face j).aoL)
    have btg : q ∉ other := by
      intro hq
      obtain ⟨j, hj⟩ := mem_iUnion.mp hq
      exact abZ j.1 j.2 hj
    refine ⟨subset_closure (mem_iUnion.mpr ⟨i, aRd⟩), ?_⟩
    intro lU
    have hnhds : (⋃ j, (face j).carrier) ∩ otherᶜ ∈ 𝓝 q :=
      inter_mem (mem_interior_iff_mem_nhds.mp lU) (hclosed.isOpen_compl.mem_nhds btg)
    have n8 : (face i).carrier ∈ 𝓝 q := mem_of_superset hnhds (by
      intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx.1
      by_cases hji : j = i
      · simpa only [hji] using hj
      · exact False.elim (hx.2 (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)))
    exact aCe.2 (mem_interior_iff_mem_nhds.mpr n8)
  rintro q ⟨t, ht, rfl⟩
  have afe := (((face i).boundary k).smooth.continuousOn t ht).mono
    (show Ioo (0 : ℝ) 1 ⊆ Icc 0 1 from Ioo_subset_Icc_self)
  have bWK : t ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ht
  have h := afe.mem_closure bWK (fun _ hu => hopen hu)
  simpa only [isClosed_frontier.closure_eq] using h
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
structure gv0
    {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
    {T : Bool → ℝ} {S : ℝ} {U : Set d6}
    (C : bFA gamma sigma T S U) where
  face : Bool → Bool × Bool → auq d6
  coordinates : Bool → Bool × Bool → Qi d6 d6
  basis : Bool → Bool × Bool → AffineBasis (Fin 3) ℝ d6
  smooth : ∀ e i, Ql (𝓡 2) (𝓡 2) ∞ (coordinates e i) (coordinates e i).source
  yF : ∀ e i,
    Ql (𝓡 2) (𝓡 2) ∞ (coordinates e i).symm (coordinates e i).target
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
namespace bFA
theorem lfz
    {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
    {T : Bool → ℝ} {S : ℝ} {U : Set d6}
    (C : bFA gamma sigma T S U) :
    Nonempty (gv0 C) := by
  classical
  choose face n8 hzero hone htwo Q b hQ hQi hsource o7 fq using
    fun (e : Bool) (i : Bool × Bool) => d61
      (C.cap e i) (C.radius_pos e) (C.erR e i) (C.erS e i) (C.cHO e i)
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
end bFA
namespace gv0
variable {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
  {T : Bool → ℝ} {S : ℝ} {U : Set d6}
  {C : bFA gamma sigma T S U}
  (A : gv0 C)
theorem fLS (e : Bool) :
    (⋃ i, ⋃ (_ : if C.positive e then i = (true, true) else i ≠ (true, true)),
      (A.face e i).carrier) = C.carrier e := by
  simp only [A.dQx]
theorem ab0 (e : Bool) (i : Bool × Bool) :
    (A.face e i).carrier ⊆ C.chart e '' ((C.chart e).source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) := by
  rw [A.dQx]
  exact C.erU e i
theorem second (e : Bool) (i : Bool × Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((A.face e i).boundary 1).map t =
      C.chart e (aey 0 i (0, t * C.radius e)) := by
  rw [A.iaF]
  exact C.dQw e i _ ⟨mul_nonneg ht.1 (C.radius_pos e).le,
    mul_le_of_le_one_left (C.radius_pos e).le ht.2⟩
theorem first (e : Bool) (i : Bool × Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((A.face e i).boundary 2).map t =
      C.chart e (aey 0 i (t * C.radius e, 0)) := by
  rw [A.iaG]
  exact C.dQv e i _ ⟨mul_nonneg ht.1 (C.radius_pos e).le,
    mul_le_of_le_one_left (C.radius_pos e).le ht.2⟩
theorem chord (e : Bool) (i : Bool × Bool) (t : ℝ) : ((A.face e i).boundary 0).map t =
    (1 - t) • C.chart e (aey 0 i (C.radius e, 0)) +
      t • C.chart e (aey 0 i (0, C.radius e)) := by
  rw [A.iaE, C.erT,
    C.dQv e i (C.radius e) ⟨(C.radius_pos e).le, le_rfl⟩,
    C.dQw e i (C.radius e) ⟨(C.radius_pos e).le, le_rfl⟩]
theorem canonical (e : Bool) (i j : Bool × Bool) (hij : i ≠ j) :
    aqX (A.coordinates e i) (A.coordinates e j)
      (A.basis e i) (A.basis e j) := by
  apply jxN (C.chart e) (C.radius_pos e)
    (A.face e) (A.coordinates e) (A.basis e) (A.carrier e) (A.boundary e) (A.ab0 e)
    (fun i => ?_) (C.d7g e) (A.second e) (A.first e) i j hij
  rw [A.dQx]
  exact C.iaH e i
end gv0
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem uLQ
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T : ℝ}
    (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : IsCompact K)
    (kO : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc 0 T ∪ K) (hfV : frontier V = frontier U)
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma t + z • ajJ (deriv gamma t) ∈ U)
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
      (if vertical e then ((0 : ℝ), r e) else (r e, 0)) ∈ (H e).source) :
    let C (e : Bool) := ⋃ i,
      ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)),
        F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
    (∀ e, C e ⊆ closure U) → Disjoint (C false) (C true) →
    (∀ e : Bool, C e ∩ frontier U ⊆
      (fun s => gamma (if e then T - s else s)) '' Icc 0 (r e) ∪ K) →
    ∃ d : ℝ → d6,
      (∀ t ∈ Icc (r false) (T - r true),
        0 < inner ℝ (ajJ (deriv gamma t)) (d t)) ∧
      (∀ e : Bool, ∀ z ∈ Icc (0 : ℝ) 1,
        gamma (if e then T - r e else r e) +
          z • d (if e then T - r e else r e) ∈ C e) ∧
      ∃ (n : ℕ) (c : Fin (n + 1) → ℝ)
        (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
        (G : Fin n → OpenPartialHomeomorph ℝ ℝ) (f : Fin n → ℝ → ℝ)
        (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (G i).target)
        (P : ∀ i, aF9 (f i) (G i (c i.castSucc)) (G i (c i.succ))
          (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
          (L i (d (c i.succ))).1 (L i (d (c i.succ))).2),
        let S (i : Fin n) := (P i).aIh (L i).symm (G i).open_target (hf i)
        ∃ delta > 0, 0 < n ∧ StrictMono c ∧ c 0 = r false ∧
          c (Fin.last n) = T - r true ∧
          (∀ i, Icc (c i.castSucc) (c i.succ) ⊆ (G i).source ∧
            StrictMonoOn (G i) (G i).source ∧ ContDiffOn ℝ ∞ (G i) (G i).source ∧
            (∀ t ∈ (G i).source, L i (gamma t) = (G i t, f i (G i t))) ∧
            G i '' Icc (c i.castSucc) (c i.succ) =
              Icc (G i (c i.castSucc)) (G i (c i.succ)) ∧
            Icc (G i (c i.castSucc)) (G i (c i.succ)) ⊆ (G i).target) ∧
          (∀ i, delta ≤ (P i).radius ∧
            Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta ⊆ (S i).source ∧
            (fun t => S i (t, 0)) '' Icc (0 : ℝ) 1 =
              gamma '' Icc (c i.castSucc) (c i.succ)) ∧
          (∀ i j : Fin n, i.succ < j.castSucc →
            Disjoint (S i '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta))
              (S j '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta))) ∧
          (∀ i j : Fin n, i.succ = j.castSucc →
            ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
            ∀ z w : ℝ, |z| < delta → |w| < delta →
              S i (t, z) = S j (s, w) → t = 1 ∧ s = 0) ∧
          ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < delta →
            S i (t, z) ∈ C false ∪ C true →
              (c i.castSucc = r false ∧ t = 0) ∨ (c i.succ = T - r true ∧ t = 1) := by
  classical
  intro C hsub hCC kS
  have hT : 0 < T := by linarith [hr false, aSD false]
  have hrT (e : Bool) : r e < T := by linarith [aSD e]
  have agG : r false < T - r true := by linarith [aSD false, aSD true]
  let selected (e : Bool) :=
    if vertical e then (positive e, true) else (true, positive e)
  let v (e : Bool) :=
    if vertical e then F e (selected e) (r e, 0) - F e (selected e) (0, r e)
    else F e (selected e) (0, r e) - F e (selected e) (r e, 0)
  have aeG (e : Bool) :
      if positive e then selected e = (true, true) else selected e ≠ (true, true) := by
    cases hv : vertical e <;> cases hp : positive e <;> simp [selected, hv, hp]
  have h9h (e : Bool) :
      F e (selected e) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆ C e :=
    fun _ hz => mem_iUnion.mpr ⟨selected e, mem_iUnion.mpr ⟨aeG e, hz⟩⟩
  have dQz (e : Bool) : ∀ s ∈ Icc (0 : ℝ) (r e),
      F e (selected e) (if vertical e then (0, s) else (s, 0)) =
        gamma (if e then T - s else s) := by
    intro s hs
    cases hv : vertical e
    · calc
        F e (selected e) (s, 0) = H e (s, 0) := by
          simpa [selected, hv, awP] using
            fO e (true, positive e) s hs
        _ = gamma (if e then T - s else s) := by simpa [hv] using mJ e s
    · calc
        F e (selected e) (0, s) = H e (0, s) := by
          simpa [selected, hv, awP] using
            kJ e (positive e, true) s hs
        _ = gamma (if e then T - s else s) := by simpa only [hv, if_true] using mJ e s
  have alA (e : Bool) :
      0 < inner ℝ (ajJ (deriv gamma (if e then T - r e else r e))) (v e) :=
    oFH hg hinj l7 hK kO hU hV hdisj
      hfU hfV acX (hr e) (hrT e) (F e (selected e)) (hsource e _) (hF e _) (hFi e _)
      (ahd e _) ((h9h e).trans (hsub e)) e (vertical e) (dQz e)
  let d : ℝ → d6 := fun t =>
    if t = r false then v false else if t = T - r true then v true
    else ajJ (deriv gamma t)
  have hde (e : Bool) : d (if e then T - r e else r e) = v e := by
    cases e <;> simp [d, ne_of_gt agG]
  have hda : d (r false) = v false := hde false
  have hdb : d (T - r true) = v true := hde true
  have hd : ∀ t ∈ Icc (r false) (T - r true),
      0 < inner ℝ (ajJ (deriv gamma t)) (d t) := by
    intro t ht
    by_cases hl : t = r false
    · simpa only [hl, hda, Bool.false_eq_true, if_false] using alA false
    by_cases hh : t = T - r true
    · simpa only [hh, hdb, if_true] using alA true
    have hreg := l7 t ⟨(hr false).trans_le ht.1,
      ht.2.trans_lt (sub_lt_self T (hr true))⟩
    have alH : ajJ (deriv gamma t) ≠ 0 := by
      intro hz
      exact hreg (ajJ.injective (by simpa only [map_zero] using hz))
    simpa only [d, if_neg hl, if_neg hh] using real_inner_self_pos.mpr alH
  have arf (e : Bool) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      gamma (if e then T - r e else r e) +
        z • d (if e then T - r e else r e) ∈ C e := by
    rw [hde]
    apply h9h e
    cases hv : vertical e
    · refine ⟨((1 - z) * r e, z * r e),
        ⟨mul_nonneg (sub_nonneg.mpr hz.2) (hr e).le,
          mul_nonneg hz.1 (hr e).le, by dsimp; nlinarith⟩, ?_⟩
      rw [ahd]
      have hbase := dQz e (r e) ⟨(hr e).le, le_rfl⟩
      simp only [hv, Bool.false_eq_true, if_false] at hbase
      rw [← hbase]
      simp only [v, hv, Bool.false_eq_true, if_false]
      module
    · refine ⟨(z * r e, (1 - z) * r e),
        ⟨mul_nonneg hz.1 (hr e).le,
          mul_nonneg (sub_nonneg.mpr hz.2) (hr e).le, by dsimp; nlinarith⟩, ?_⟩
      have hc := ahd e (selected e) (1 - z)
      simp only [sub_sub_cancel] at hc
      rw [hc]
      have hbase := dQz e (r e) ⟨(hr e).le, le_rfl⟩
      simp only [hv, if_true] at hbase
      rw [← hbase]
      simp only [v, hv, if_true]
      module
  have hcompact (e : Bool) : IsCompact (C e) := by
    apply isCompact_iUnion
    intro i
    apply isCompact_iUnion
    intro _
    exact d6Y (F e i) (hsource e i)
  have avZ (e : Bool) := oGX
    hg (hr e) (H e) (F e) (hsource e) (hF e) (hFi e) (fO e) (kJ e)
      (ahd e) (aus e) (positive e) e (vertical e) (mJ e) (htip e)
  choose ell W hW hpW azZ aNB hsep using avZ
  have b0P (e : Bool) : gamma (if e then T - r e else r e) ∈ C e := by
    simpa only [zero_smul, add_zero] using arf e 0 (by simp)
  obtain ⟨W0, hW0, ffa, cHy⟩ := jxq
    (hcompact true).isClosed hCC (b0P false) (hW false) (hpW false) (ell false) (hsep false)
  obtain ⟨W1, hW1, uLR, czM⟩ := jxq
    (hcompact false).isClosed hCC.symm (b0P true) (hW true) (hpW true) (ell true) (hsep true)
  have oGY (e : Bool) : ell e (d (if e then T - r e else r e)) = 0 := by
    rw [hde]
    exact aNB e
  refine ⟨d, hd, arf, ?_⟩
  apply lcq hg agG
    (hinj.mono (Icc_subset_Icc (hr false).le (sub_le_self T (hr true).le)))
    (fun t ht => l7 t ⟨(hr false).trans_le ht.1,
      ht.2.trans_lt (sub_lt_self T (hr true))⟩) d hd
    ((hcompact false).union (hcompact true)).isClosed
    (uHZ hinj r hr (fun e => (hrT e).le)
      C hfU kO kS) (ell false) (ell true)
    (oGY false) (oGY true)
    (by have ht : ell false (deriv gamma (r false)) = 1 := azZ false; linarith)
    (by have ht : ell true (deriv gamma (T - r true)) = -1 := azZ true; linarith)
    hW0 hW1 ffa uLR
  · exact fun z hz => cHy z ⟨hz.2, hz.1⟩
  · intro z hz
    apply czM z
    exact ⟨hz.2, hz.1.elim Or.inr Or.inl⟩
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
theorem t3i
    {M : Type*} [Qa M] [Qc lQ M]
    [Qe (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → Qb ℝ (Fin N)}
    (he : Qm (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e x))
    (hemb : Topology.IsEmbedding e) (compact : Qk (univ : Set M))
    {γ : q9 → M} (hγ : Qj γ)
    (hsmooth : Qm (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (γ ∘ al7))
    (l7 : ∀ t, jV (n := 3) (γ ∘ al7) t ≠ 0)
    (F : awE e γ) (hmin : F.cQj g) {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ (r β H : ℝ) (v : aW → Qb ℝ (Fin N)),
      0 < r ∧ 0 < β ∧ β < 1 ∧ 0 < H ∧ Qp v (closedBall 0 r) ∧
      (v =ᵐ[volume.restrict (closedBall 0 r)] fun z =>
        e (if 0 ≤ z 1 then F.value (aoX p z)
          else F.value (aoX p (akb z)))) ∧
      ∀ x ∈ closedBall (0 : aW) r, ∀ y ∈ closedBall (0 : aW) r,
        ‖v y - v x‖ ≤ H * dist y x ^ β := by
  obtain ⟨Q, R, α, B, hR, hRQ, hα, hα1, hB, X, hXv, _hXd, zQ⟩ :=
    op3 g he hinj hemb compact hγ hsmooth l7
      F hmin hp
  obtain ⟨c, _C, hc, _hC, hb⟩ := eqk g e he hinj compact
  have hRU : closedBall (0 : aW) R ⊆ ball 0 Q := closedBall_subset_ball hRQ
  have avF : ∀ x ∈ closedBall (0 : aW) (R / 2), ∀ r : ℝ, 0 < r → r ≤ R / 2 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ≤
        ((2 / c) * B) * r ^ (2 * (α / 2)) := by
    intro x hx r hr hrR
    have hsub : closedBall x r ⊆ ball (0 : aW) Q :=
      (closedBall_subset_closedBall' (show r + dist x 0 ≤ R by
        have hx' := mem_closedBall.mp hx
        linarith)).trans hRU
    have hEi := X.boa g he hinj hemb compact
      (closedBall x r) (isCompact_closedBall _ _) hsub
    have hDi : IntegrableOn (fun z => ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2)
        (closedBall x r) := by
      apply integrable_finsetSum
      intro i _
      exact (X.a0B i _ (isCompact_closedBall _ _) hsub).norm.integrable_sq
    have jG : (c / 2) *
        (∫ z in closedBall x r, ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ≤
          ∫ z in closedBall x r, axJ g e X.value X.derivative z := by
      simpa only [integral_const_mul] using integral_mono_ae (hDi.const_mul (c / 2)) hEi
        (ae_of_all _ fun z => (fJl g e hb X.value X.derivative z).1)
    have z8 : (∫ z in closedBall x r, ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ≤
        (2 / c) * ∫ z in closedBall x r,
          axJ g e X.value X.derivative z := by
      calc
        _ ≤ (∫ z in closedBall x r,
            axJ g e X.value X.derivative z) / (c / 2) := by
          apply (le_div_iff₀ (show 0 < c / 2 by positivity)).mpr
          simpa only [mul_comm] using jG
        _ = _ := by ring
    calc
      _ ≤ (2 / c) * ∫ z in closedBall x r,
          axJ g e X.value X.derivative z := z8
      _ ≤ (2 / c) * (B * r ^ α) :=
        mul_le_mul_of_nonneg_left (zQ x hx r hr hrR) (by positivity)
      _ = _ := by rw [show 2 * (α / 2) = α by ring]; ring
  obtain ⟨v, H, hH, hv, hAE, aru⟩ := X.k3x isOpen_ball 0 hR hRU
    (show 0 < α / 2 by positivity) (show 0 ≤ (2 / c) * B by positivity) avF
  refine ⟨R / 8, α / 2, H, v, by positivity, by positivity, by linarith, hH, hv, ?_, aru⟩
  exact hAE.mono fun z hz => hz.trans (congrArg e (hXv z))
theorem t3j
    {M : Type*} [Qa M] {N : ℕ}
    {e : M → Qb ℝ (Fin N)} {γ : q9 → M}
    (he : Qj e) (hγ : Qj γ) (cHu : IsClosed (range e))
    (F : awE e γ) {p : ℂ} (hp : ‖p‖ = 1)
    {H : ℝ} (hH : 0 < H) (v : aW → Qb ℝ (Fin N))
    (hv : Qp v (closedBall 0 H))
    (hAE : v =ᵐ[volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1})]
      fun z => e (F.value (aoX p z))) :
    ∃ R : ℝ, 0 < R ∧ R ≤ H ∧ ∀ s ∈ Icc (-R) R,
      v (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) =
        e (γ (F.parameter (aNK hp s))) := by
  obtain ⟨R0, hR0, d4O⟩ := op4 F he hγ cHu hp
  let R := min H R0
  have hR : 0 < R := lt_min hH hR0
  have hRH : R ≤ H := min_le_left _ _
  have cHt : R ≤ R0 := min_le_right _ _
  let axis := fun s : ℝ => s • EuclideanSpace.basisFun (Fin 2) ℝ 0
  let b := fun s : ℝ => e (γ (F.parameter (aNK hp s)))
  have mJ : Qj axis := continuous_id.smul continuous_const
  have hpoint : Qj (fun s : ℝ => aNK hp s) := by
    exact ((bWn p).continuous.comp mJ).subtype_mk _
  have hb : Qj b := he.comp (hγ.comp (F.parameter.continuous.comp hpoint))
  have hnorm (s : ℝ) : ‖axis s‖ = |s| := by
    rw [norm_smul, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one, Real.norm_eq_abs]
  have hvp : Qp (fun s => v (axis s)) (Icc (0 : ℝ) R) :=
    hv.comp mJ.continuousOn (fun s hs => by
      rw [mem_closedBall_zero_iff, hnorm, abs_of_nonneg hs.1]
      exact hs.2.trans hRH)
  have hvn : Qp (fun s => v (axis (-s))) (Icc (0 : ℝ) R) :=
    hv.comp (mJ.comp continuous_neg).continuousOn (fun s hs => by
      rw [mem_closedBall_zero_iff, hnorm, abs_neg, abs_of_nonneg hs.1]
      exact hs.2.trans hRH)
  have mo (ε : ℝ) (hε : 0 < ε) (hεR : ε < R) :
      EqOn (fun s => v (axis s)) b (Icc ε R) ∧
        EqOn (fun s => v (axis (-s))) (fun s => b (-s)) (Icc ε R) := by
    have adX : ∀ᵐ r ∂volume.restrict (Icc ε R),
        v (axis r) = b r ∧ v (axis (-r)) = b (-r) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc le_rfl cHt) (d4O ε hε),
        k4M hε hRH hAE,
        ae_restrict_mem measurableSet_Icc] with r hrad hpull hr
      obtain ⟨_hD, V, t3k, k3G, _hTarget, hV0, hVπ, _hinc, _hgreen⟩ := hrad
      have hrpos : 0 < r := hε.trans_le hr.1
      have hVc : Qp V (Icc (0 : ℝ) Real.pi) := by
        simpa only [uIcc_of_le Real.pi_pos.le] using t3k.continuousOn
      have agL : Qj (fun θ : ℝ => r • Proofs.lT.lO θ) :=
        (continuous_const : Qj (fun _ : ℝ => r)).smul
          Proofs.lT.aDi.continuous
      have t3l : Qp (fun θ => v (r • Proofs.lT.lO θ))
          (Icc (0 : ℝ) Real.pi) :=
        hv.comp agL.continuousOn
          (fun θ _ => by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
              abs_of_pos hrpos, Proofs.lT.amC, mul_one]
            exact hr.2.trans hRH)
      have hboth : V =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)]
          fun θ => v (r • Proofs.lT.lO θ) := by
        filter_upwards [k3G, hpull] with θ h1 h2
        exact h1.trans h2.symm
      have hEq := Measure.eqOn_of_ae_eq hboth hVc t3l
        (closure_interior_Icc Real.pi_pos.ne).symm.subset
      have hzero : r • Proofs.lT.lO 0 = axis r := by
        ext i
        fin_cases i <;> simp [axis, Proofs.lT.lO, EuclideanSpace.basisFun_apply]
      have hpi : r • Proofs.lT.lO Real.pi = axis (-r) := by
        ext i
        fin_cases i <;> simp [axis, Proofs.lT.lO, EuclideanSpace.basisFun_apply]
      refine ⟨?_, ?_⟩
      · simpa only [hzero] using
          (hEq (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)).symm.trans hV0
      · simpa only [hpi] using
          (hEq (show Real.pi ∈ Icc (0 : ℝ) Real.pi from ⟨Real.pi_pos.le, le_rfl⟩)).symm.trans hVπ
    have hsub : Icc ε R ⊆ Icc (0 : ℝ) R := Icc_subset_Icc hε.le le_rfl
    exact ⟨Measure.eqOn_of_ae_eq (adX.mono fun _ h => h.1) (hvp.mono hsub) hb.continuousOn
        (closure_interior_Icc hεR.ne).symm.subset,
      Measure.eqOn_of_ae_eq (adX.mono fun _ h => h.2) (hvn.mono hsub)
        (hb.comp continuous_neg).continuousOn (closure_interior_Icc hεR.ne).symm.subset⟩
  have hpos : EqOn (fun s => v (axis s)) b (Ioc (0 : ℝ) R) := by
    intro s hs
    exact (mo (s / 2) (by linarith [hs.1]) (by linarith [hs.1, hs.2])).1
      ⟨by linarith [hs.1], hs.2⟩
  have hneg : EqOn (fun s => v (axis (-s))) (fun s => b (-s)) (Ioc (0 : ℝ) R) := by
    intro s hs
    exact (mo (s / 2) (by linarith [hs.1]) (by linarith [hs.1, hs.2])).2
      ⟨by linarith [hs.1], hs.2⟩
  have hclosure : Icc (0 : ℝ) R ⊆ closure (Ioc (0 : ℝ) R) := by
    rw [closure_Ioc hR.ne]
  have gkC := hpos.of_subset_closure hvp hb.continuousOn Ioc_subset_Icc_self hclosure
  have t3m := hneg.of_subset_closure hvn (hb.comp continuous_neg).continuousOn
    Ioc_subset_Icc_self hclosure
  refine ⟨R, hR, hRH, ?_⟩
  intro s hs
  by_cases agR : 0 ≤ s
  · exact gkC ⟨agR, hs.2⟩
  · have hn : -s ∈ Icc (0 : ℝ) R := ⟨by linarith, by linarith [hs.1]⟩
    simpa only [neg_neg] using t3m hn
theorem t3n
    {M : Type*} [Qa M] [Qc lQ M]
    [Qe (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) {e : M → Qb ℝ (Fin N)}
    (he : Qm (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e x))
    (hemb : Topology.IsEmbedding e) (compact : Qk (univ : Set M))
    {γ : q9 → M} (hγ : Qj γ)
    (hsmooth : Qm (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (γ ∘ al7))
    (l7 : ∀ t, jV (n := 3) (γ ∘ al7) t ≠ 0)
    (F : awE e γ) (hmin : F.cQj g) {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ (r β H : ℝ) (q : aW → M),
      0 < r ∧ 0 < β ∧ β < 1 ∧ 0 < H ∧ Qp q (closedBall 0 r) ∧
      (q =ᵐ[volume.restrict (closedBall 0 r)] fun z =>
        if 0 ≤ z 1 then F.value (aoX p z)
          else F.value (aoX p (akb z))) ∧
      (∀ x ∈ closedBall (0 : aW) r, ∀ y ∈ closedBall (0 : aW) r,
        ‖e (q y) - e (q x)‖ ≤ H * dist y x ^ β) ∧
      ∀ s ∈ Icc (-r) r, q (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) =
        γ (F.parameter (aNK hp s)) := by
  classical
  obtain ⟨R0, β, H, v, hR0, hβ, hβ1, hH, hv, hAE, aru⟩ :=
    t3i g he hinj hemb compact hγ hsmooth l7
      F hmin hp
  have hclosed : IsClosed (range e) := by
    simpa only [image_univ] using (compact.image he.continuous).isClosed
  have hnonempty : (range e).Nonempty := ⟨e (F.value 0), mem_range_self _⟩
  have j4 : v =ᵐ[volume.restrict (closedBall (0 : aW) R0 ∩ {z | 0 ≤ z 1})]
      fun z => e (F.value (aoX p z)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hAE,
      ae_restrict_mem (measurableSet_closedBall.inter
        (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet)]
      with z hz hzS
    have hzp : 0 ≤ z 1 := hzS.2
    simpa only [if_pos hzp] using hz
  obtain ⟨R1, hR1, _hR10, htrace⟩ := t3j
    he.continuous hγ hclosed F hp hR0 v hv j4
  have k3H : (fun z => infDist (v z) (range e)) =ᵐ[volume.restrict (ball 0 R0)]
      fun _ => (0 : ℝ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hAE] with z hz
    rw [hz]
    exact infDist_zero_of_mem (mem_range_self _)
  have hdist := Measure.eqOn_open_of_ae_eq k3H isOpen_ball
    ((continuous_infDist_pt (range e)).comp_continuousOn (hv.mono ball_subset_closedBall))
    continuousOn_const
  have hmem (z : aW) (hz : z ∈ ball 0 R0) : v z ∈ range e :=
    (hclosed.mem_iff_infDist_zero hnonempty).mpr (hdist hz)
  let : Nonempty M := ⟨F.value 0⟩
  let q : aW → M := fun z => Function.invFun e (v z)
  have heq : EqOn (e ∘ q) v (ball 0 R0) := by
    intro z hz
    obtain ⟨w, hw⟩ := hmem z hz
    change e (Function.invFun e (v z)) = v z
    rw [← hw]
    exact Function.apply_invFun_apply
  let r := min (R0 / 2) R1
  have hr : 0 < r := lt_min (by positivity) hR1
  have cPZ : r < R0 := (min_le_left _ _).trans_lt (by linarith)
  have hrr1 : r ≤ R1 := min_le_right _ _
  have hsub : closedBall (0 : aW) r ⊆ ball 0 R0 := closedBall_subset_ball cPZ
  refine ⟨r, β, H, q, hr, hβ, hβ1, hH, ?_, ?_, ?_, ?_⟩
  · apply hemb.isInducing.continuousOn_iff.mpr
    exact (hv.mono (hsub.trans ball_subset_closedBall)).congr (heq.mono hsub)
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (hsub.trans ball_subset_closedBall) hAE, ae_restrict_mem measurableSet_closedBall]
      with z hz hzr
    exact hemb.injective ((heq (hsub hzr)).trans hz)
  · intro x hx y hy
    change ‖(e ∘ q) y - (e ∘ q) x‖ ≤ _
    rw [heq (hsub hy), heq (hsub hx)]
    exact aru x (ball_subset_closedBall (hsub hx)) y (ball_subset_closedBall (hsub hy))
  · intro s hs
    apply hemb.injective
    have hnorm : ‖s • EuclideanSpace.basisFun (Fin 2) ℝ 0‖ = |s| := by
      rw [norm_smul, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one, Real.norm_eq_abs]
    have mJ : s • EuclideanSpace.basisFun (Fin 2) ℝ 0 ∈ closedBall (0 : aW) r := by
      rw [mem_closedBall_zero_iff, hnorm]
      exact abs_le.mpr hs
    exact (heq (hsub mJ)).trans (htrace s (Icc_subset_Icc (neg_le_neg hrr1) hrr1 hs))
end PoincareMT.avb
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set PoincareMT.bY.Splitting
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M30
theorem ySE :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
        [T3Space M] [Qq M] {g : RiemannianMetric 3 M},
      ∀ (D : aO g), D.adt →
        mC g → D.ahW →
        (∀ x : M, at3 D x = 1) →
        (∀ p : auR D,
          ∃ (U : Set M) (V : (y : M) → Qh (𝓡 3) y),
            IsOpen U ∧ p.1.proj ∈ U ∧
            Ql (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% V) U ∧
            V p.1.proj = p.1.snd ∧
            ∀ y ∈ U, g.inner y (V y) (V y) = 1 ∧
              (∀ w : Qh (𝓡 3) y, D.e4 y (V y) w = 0) ∧
              ∀ w : Qh (𝓡 3) y, D.connection V y w = 0) →
        ∀ N : d9 g, N.epsilon ≤ oB →
          ∃ B : ℝ, 0 < B ∧ (∀ x : M, |D.aF x| ≤ B) ∧
            ∀ x : M, |D.iQ x| ≤ 13 * B := by
  classical
  obtain ⟨oB, aQs, cQ, hlift⟩ :=
    ySl.{u}
  refine ⟨oB, aQs, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g D hD hcomplete hsec hdim hlocal N hN
  let : T25Space M := T3Space.t25Space
  let : T2Space M := T25Space.t2Space
  have c2M (x : M) :
      ∃ (U : Set M) (V : (y : M) → Qh (𝓡 3) y),
        IsOpen U ∧ x ∈ U ∧
        Ql (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% V) U ∧
        ∀ y ∈ U, g.inner y (V y) (V y) = 1 ∧
          ∀ w : Qh (𝓡 3) y, D.e4 y (V y) w = 0 := by
    let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : FiniteDimensional ℝ (Qh (𝓡 3) x) := by
      unfold TangentSpace
      infer_instance
    obtain ⟨z, hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < at3 D x by rw [hdim]; norm_num)
    have hz' : (z : Qh (𝓡 3) x) ≠ 0 := fun he => hz (Subtype.ext he)
    let q := g.inner x z z
    have hq : 0 < q := g.pos x z hz'
    let v : Qh (𝓡 3) x := (Real.sqrt q)⁻¹ • (z : Qh (𝓡 3) x)
    have hv : ∀ w, D.e4 x v w = 0 :=
      (a9b _ _ _).mp ((bcv D x).smul_mem _ z.property)
    have hu : g.inner x v v = 1 := by
      simp only [v, map_smul, smul_apply, smul_eq_mul]
      change (Real.sqrt q)⁻¹ * ((Real.sqrt q)⁻¹ * q) = 1
      field_simp [(Real.sqrt_pos.mpr hq).ne']
      exact (Real.sq_sqrt hq.le).symm
    let p : auR D := ⟨⟨x, v⟩, hu, hv⟩
    obtain ⟨U, V, hU, hx, hV, _, hn⟩ := hlocal p
    exact ⟨U, V, hU, hx, hV, fun y hy => ⟨(hn y hy).1, (hn y hy).2.1⟩⟩
  obtain ⟨hc, hcard⟩ := ySt g D hdim c2M
  let := azN D hc
  let := aEW D hc
  let gQ := b6W D hc
  let X := f1g D hc
  obtain ⟨dQ, hs, aak, h0, hact, d7⟩ :=
    ySB
      D hc hcard hcomplete hdim hlocal
  obtain ⟨j, hj, _, iDG, adx⟩ := hlift N D hN hc hcard
  let : Nonempty aZ := ⟨(N.dD N.center).1⟩
  have hpi := bAQ D hc
  obtain ⟨B, hB, hR⟩ := yR0
    (n := 2) gQ g D hcomplete (am7 D) hpi.contMDiff
    (fun _ _ _ => rfl) j hj iDG X dQ hs aak h0 hact d7 adx
  refine ⟨B, hB, hR, ?_⟩
  intro x
  have asM : 0 ≤ D.a1j x := by
    apply Real.sInf_nonneg
    rintro k ⟨v, w, _, rfl⟩
    exact hsec x v w
  have aDz : D.agn x = 0 :=
    max_eq_right (neg_nonpos.mpr asM)
  exact mfR D hD x hB.le
    ((le_abs_self _).trans (hR x)) (aDz.trans_le hB.le)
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
theorem wbX
    (P : aXn.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ kappa : ℝ, 0 < kappa → ∃ C : ℝ, 0 < C ∧
        ∀ {S : ami kappa}
          {G : aFe S}
          {e : ∀ j, aGJ
            (source := S.term (G.subsequence j)) (target := G.limit)
            (Iic 0 ×ˢ G.exhaustion j)},
          aqw G e →
          (∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
            ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2) →
          ∀ A : nJ (G.limit.flow.flow.metric 0), A.epsilon ≤ l8 →
            ∀ᶠ k in atTop,
              ∃ radius : (S.term (G.subsequence k)).carrier.carrier → ℝ,
                (∀ y ∈ (fun x ↦ ((e k).toFun (0, x)).2) '' A.vQ,
                  0 < radius y ∧
                  aem ((S.term (G.subsequence k)).flow.flow.metric 0)
                    ((S.term (G.subsequence k)).flow.flow.connection 0)
                    (((S.term (G.subsequence k)).flow.flow.metric 0).ball y (radius y)) =
                      (radius y)⁻¹ ^ 2 ∧
                  closure (((S.term (G.subsequence k)).flow.flow.metric 0).ball y (radius y)) ⊆
                    (fun x ↦ ((e k).toFun (0, x)).2) '' A.carrier ∧
                  Qk (closure
                    (((S.term (G.subsequence k)).flow.flow.metric 0).ball y (radius y))) ∧
                  ENNReal.ofReal (kappa * radius y ^ 3) ≤
                    m7 ((S.term (G.subsequence k)).flow.flow.metric 0)
                      ((fun x ↦ ((e k).toFun (0, x)).2) '' A.carrier)) ∧
                ∃ bound : ℝ, C⁻¹ < bound ∧
                  ∀ y ∈ (fun x ↦ ((e k).toFun (0, x)).2) '' A.vQ,
                    ENNReal.ofReal (bound * radius y ^ 3) ≤
                      m7 ((S.term (G.subsequence k)).flow.flow.metric 0)
                        (((S.term (G.subsequence k)).flow.flow.metric 0).ball y (radius y)) := by
  obtain ⟨l8, aIk, cQ, aeF⟩ := pdn
  refine ⟨l8, aIk, cQ, ?_⟩
  intro kappa aaS
  let C := 2 / kappa
  have hC : 0 < C := div_pos (by norm_num) aaS
  have aHi : C⁻¹ < kappa := by
    have heq : C⁻¹ = kappa / 2 := by dsimp [C]; simp
    rw [heq]
    linarith
  refine ⟨C, hC, ?_⟩
  intro S G e hconv nT A hepsilon
  have abE (x : G.limit.carrier.carrier) :
      0 < (G.limit.flow.flow.connection 0).aF x :=
    P.pda G.limit.flow 0 le_rfl x
  have hsource (k : ℕ) (x : (S.term (G.subsequence k)).carrier.carrier) :
      0 < ((S.term (G.subsequence k)).flow.flow.connection 0).aF x :=
    P.pda (S.term (G.subsequence k)).flow 0 le_rfl x
  filter_upwards [aeF hconv nT abE hsource A hepsilon] with k hk
  let B := S.term (G.subsequence k)
  let g := B.flow.flow.metric 0
  let D := B.flow.flow.connection 0
  let radius := bF4 g D (B.flow.complete 0 le_rfl) (hsource k)
  have hr (y : B.carrier.carrier) : 0 < radius y ∧
      aem g D (g.ball y (radius y)) = (radius y)⁻¹ ^ 2 :=
    c10 g D (B.flow.complete 0 le_rfl) (hsource k) y
  have hnc : aBl B.flow.flow kappa := by
    simpa only [B.dct] using B.flow.asd
  have hv (y : B.carrier.carrier) : ENNReal.ofReal (kappa * radius y ^ 3) ≤
      m7 g (g.ball y (radius y)) :=
    wbU P B.flow hnc le_rfl y (hr y).1 (hr y).2.le
  refine ⟨radius, ?_, kappa, aHi, fun y _ ↦ hv y⟩
  rintro y ⟨p, hp, rfl⟩
  have hsubset := hk p hp
  exact ⟨(hr _).1, (hr _).2, hsubset,
    g.aLd (B.flow.complete 0 le_rfl) _ _,
    (hv _).trans (MeasureTheory.measure_mono (subset_closure.trans hsubset))⟩
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
section weZ
end weZ
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
theorem we0
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ kappa : ℝ, 0 < kappa → ∃ C : ℝ, 0 < C ∧
        ∀ {S : ami kappa}
          {G : aFe S}
          {e : ∀ j, aGJ
            (source := S.term (G.subsequence j)) (target := G.limit)
            (Iic 0 ×ˢ G.exhaustion j)},
          aqw G e →
          (∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
            ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2) →
          ∀ A : nJ (G.limit.flow.flow.metric 0), A.epsilon ≤ l8 →
            ∀ᶠ k in atTop,
              ∃ radius : (S.term (G.subsequence k)).carrier.carrier → ℝ,
                (∀ y ∈ (fun x ↦ ((e k).toFun (0, x)).2) '' A.vQ,
                  0 < radius y ∧
                  aem ((S.term (G.subsequence k)).flow.flow.metric 0)
                    ((S.term (G.subsequence k)).flow.flow.connection 0)
                    (((S.term (G.subsequence k)).flow.flow.metric 0).ball y (radius y)) =
                      (radius y)⁻¹ ^ 2 ∧
                  closure (((S.term (G.subsequence k)).flow.flow.metric 0).ball y (radius y)) ⊆
                    (fun x ↦ ((e k).toFun (0, x)).2) '' A.carrier ∧
                  Qk (closure
                    (((S.term (G.subsequence k)).flow.flow.metric 0).ball y (radius y))) ∧
                  ENNReal.ofReal (kappa * radius y ^ 3) ≤
                    m7 ((S.term (G.subsequence k)).flow.flow.metric 0)
                      ((fun x ↦ ((e k).toFun (0, x)).2) '' A.carrier)) ∧
                ∃ bound : ℝ, C⁻¹ < bound ∧
                  ∀ y ∈ (fun x ↦ ((e k).toFun (0, x)).2) '' A.vQ,
                    ENNReal.ofReal (bound * radius y ^ 3) ≤
                      m7 ((S.term (G.subsequence k)).flow.flow.metric 0)
                        (((S.term (G.subsequence k)).flow.flow.metric 0).ball y (radius y)) := by
  obtain ⟨l8, aIk, cQ, aeF⟩ := pdn
  refine ⟨l8, aIk, cQ, ?_⟩
  intro kappa aaS
  let C := 2 / kappa
  have hC : 0 < C := div_pos (by norm_num) aaS
  have aHi : C⁻¹ < kappa := by
    have heq : C⁻¹ = kappa / 2 := by dsimp [C]; simp
    rw [heq]
    linarith
  refine ⟨C, hC, ?_⟩
  intro S G e hconv nT A hepsilon
  have abE (x : G.limit.carrier.carrier) :
      0 < (G.limit.flow.flow.connection 0).aF x :=
    P.pdL G.limit.flow 0 le_rfl x
  have hsource (k : ℕ) (x : (S.term (G.subsequence k)).carrier.carrier) :
      0 < ((S.term (G.subsequence k)).flow.flow.connection 0).aF x :=
    P.pdL (S.term (G.subsequence k)).flow 0 le_rfl x
  filter_upwards [aeF hconv nT abE hsource A hepsilon] with k hk
  let B := S.term (G.subsequence k)
  let g := B.flow.flow.metric 0
  let D := B.flow.flow.connection 0
  let radius := bF4 g D (B.flow.complete 0 le_rfl) (hsource k)
  have hr (y : B.carrier.carrier) : 0 < radius y ∧
      aem g D (g.ball y (radius y)) = (radius y)⁻¹ ^ 2 :=
    c10 g D (B.flow.complete 0 le_rfl) (hsource k) y
  have hnc : aBl B.flow.flow kappa := by
    simpa only [B.dct] using B.flow.asd
  have hv (y : B.carrier.carrier) : ENNReal.ofReal (kappa * radius y ^ 3) ≤
      m7 g (g.ball y (radius y)) :=
    wcX P B.flow hnc le_rfl y (hr y).1 (hr y).2.le
  refine ⟨radius, ?_, kappa, aHi, fun y _ ↦ hv y⟩
  rintro y ⟨p, hp, rfl⟩
  have hsubset := hk p hp
  exact ⟨(hr _).1, (hr _).2, hsubset,
    g.aLd (B.flow.complete 0 le_rfl) _ _,
    (hv _).trans (MeasureTheory.measure_mono (subset_closure.trans hsubset))⟩
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem whq
    (N P : d9 g) (q : aZ) {t₀ v L s₀ lo hi : ℝ}
    (hdom : ∀ s ∈ Icc 0 L, t₀ + v * s ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹)
    (hstart : P.cO (q, t₀) ∈ N.carrier)
    (hs₀ : (N.dD (P.cO (q, t₀))).2 = s₀)
    (hderiv : ∀ s ∈ Icc 0 L,
      MapsTo (fun r => P.cO (q, t₀ + v * r)) (Icc 0 s) N.carrier →
        lo ≤ v * deriv (fun t => (N.dD (P.cO (q, t))).2)
          (t₀ + v * s) ∧
        v * deriv (fun t => (N.dD (P.cO (q, t))).2)
          (t₀ + v * s) ≤ hi)
    (jG : -N.epsilon⁻¹ < min s₀ (s₀ + lo * L))
    (j4 : max s₀ (s₀ + hi * L) < N.epsilon⁻¹) :
    MapsTo (fun s => P.cO (q, t₀ + v * s)) (Icc 0 L) N.carrier ∧
      ∀ s ∈ Icc 0 L,
        s₀ + lo * s ≤ (N.dD (P.cO (q, t₀ + v * s))).2 ∧
        (N.dD (P.cO (q, t₀ + v * s))).2 ≤ s₀ + hi * s := by
  let f : ℝ → ℝ := fun t => (N.dD (P.cO (q, t))).2
  let γ : ℝ → M := fun s => P.cO (q, t₀ + v * s)
  let F : ℝ → ℝ := fun s => f (t₀ + v * s)
  have hF₀ : F 0 = s₀ := by simpa [F, f] using hs₀
  have hγ : Qp γ (Icc 0 L) := by
    apply P.acz.continuousOn.comp
      (continuous_const.prodMk (continuous_const.add
        (continuous_const.mul continuous_id))).continuousOn
    intro s hs
    exact ⟨mem_univ _, hdom s hs⟩
  have hlocal (t : ℝ) (ht : t ∈ Icc 0 L)
      (o7 : MapsTo γ (Icc 0 t) N.carrier) :
      s₀ + lo * t ≤ F t ∧ F t ≤ s₀ + hi * t := by
    have hsub : Icc 0 t ⊆ Icc 0 L := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivAt F (v * deriv f (t₀ + v * s)) s := by
      have hf : HasDerivAt f (deriv f (t₀ + v * s)) (t₀ + v * s) :=
        ((N.iof P q (hdom s (hsub hs))
          (o7 hs)).differentiableAt (by simp)).hasDerivAt
      have ha : HasDerivAt (fun r : ℝ => t₀ + v * r) v s := by
        simpa using ((hasDerivAt_id s).const_mul v).const_add t₀
      have hcomp := hf.comp s ha
      change HasDerivAt F (deriv f (t₀ + v * s) * v) s at hcomp
      rw [mul_comm (deriv f (t₀ + v * s)) v] at hcomp
      exact hcomp
    rcases ht.1.eq_or_lt with rfl | hpos
    · simp [hF₀]
    obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope F hpos
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
    have hprefix : MapsTo γ (Icc 0 c) N.carrier :=
      fun s hs => o7 ⟨hs.1, hs.2.trans hc.2.le⟩
    have hb := hderiv c (hsub (Ioo_subset_Icc_self hc)) hprefix
    rw [(hd c (Ioo_subset_Icc_self hc)).deriv, hF₀, sub_zero] at heq
    have heq' := (eq_div_iff hpos.ne').mp heq
    have hlo := mul_le_mul_of_nonneg_right hb.1 ht.1
    have hhi := mul_le_mul_of_nonneg_right hb.2 ht.1
    change lo * t ≤ (v * deriv f (t₀ + v * c)) * t at hlo
    change (v * deriv f (t₀ + v * c)) * t ≤ hi * t at hhi
    rw [heq'] at hlo hhi
    constructor <;> linarith
  obtain ⟨a, haN, ha⟩ := exists_between jG
  obtain ⟨b, hb, hbN⟩ := exists_between j4
  have ha₀ : a < s₀ := ha.trans_le (min_le_left _ _)
  have hb₀ : s₀ < b := (le_max_left _ _).trans_lt hb
  have abC : γ 0 ∈ N.region a b := by
    exact ⟨by simpa [γ] using hstart, by simpa [γ, hs₀] using ha₀,
      by simpa [γ, hs₀] using hb₀⟩
  have aor : MapsTo γ (Icc 0 L) N.carrier := by
    intro t ht
    by_contra hout
    have bOA : γ t ∉ N.cO '' (univ ×ˢ Icc a b) :=
      fun h => hout ((N.bPx haN hbN).mp h).1
    obtain ⟨τ, hτ, o7, n8, -⟩ := N.dCd
      ht.1 haN hbN (hγ.mono (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)) abC bOA
    have hτL : τ ∈ Icc 0 L := ⟨hτ.1.le, hτ.2.trans ht.2⟩
    have hbounds := hlocal τ hτL o7
    have hlo : min s₀ (s₀ + lo * L) ≤ s₀ + lo * τ := by
      rcases le_total 0 lo with hsign | hsign
      · exact (min_le_left _ _).trans (by nlinarith [mul_nonneg hsign hτL.1])
      · apply (min_le_right _ _).trans
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hsign (sub_nonneg.mpr hτL.2)]
    have hhi : s₀ + hi * τ ≤ max s₀ (s₀ + hi * L) := by
      rcases le_total 0 hi with hsign | hsign
      · exact le_trans (by nlinarith [mul_nonneg hsign (sub_nonneg.mpr hτL.2)])
          (le_max_right _ _)
      · exact le_trans (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hsign hτL.1])
          (le_max_left _ _)
    have nW : a < F τ := ha.trans_le (hlo.trans hbounds.1)
    have tW : F τ < b := (hbounds.2.trans hhi).trans_lt hb
    change F τ = a ∨ F τ = b at n8
    rcases n8 with n8 | n8 <;> linarith
  exact ⟨aor, fun s hs => hlocal s hs
    (fun r hr => aor ⟨hr.1, hr.2.trans hs.2⟩)⟩
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem whj :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        ∀ (S : Set ℝ), IsPreconnected S →
        S ⊆ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ →
        (∀ (q : aZ) (s : ℝ), s ∈ S → N'.cO (q, s) ∈ N.carrier) →
        (∃ a ∈ S, ∃ b ∈ S, a < b) →
          let f := fun (q : aZ) (t : ℝ) =>
            (N.dD (N'.cO (q, t))).2
          (∀ q, StrictMonoOn (f q) S) ∨ (∀ q, StrictAntiOn (f q) S) := by
  obtain ⟨ε₀, hε₀, cQ, hmono⟩ := pfn.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hN' S hS hdom o7 ⟨a, ha, b, hb, hab⟩
  let f := fun (q : aZ) (t : ℝ) =>
    (N.dD (N'.cO (q, t))).2
  have w8 (q : aZ) : StrictMonoOn (f q) S ∨ StrictAntiOn (f q) S :=
    (hmono N N' hN hN' q S hS hdom (o7 q)).1
  have hcont (s : ℝ) (hs : s ∈ S) : Continuous (fun q : aZ => f q s) := by
    have hmap : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : aZ => N.dD (N'.cO (q, s))) := by
      intro q
      exact (N.afX.contMDiffAt
        (N.rO.mem_nhds (o7 q s hs))).comp q
          (N'.jLm (hdom hs) q)
    exact hmap.continuous.snd
  have hne (q : aZ) (_ : q ∈ (univ : Set aZ)) :
      f q b - f q a ≠ 0 := by
    rcases w8 q with h | h
    · exact (sub_pos.mpr (h ha hb hab)).ne'
    · exact (sub_neg.mpr (h ha hb hab)).ne
  rcases isPreconnected_univ.mapsTo_Ioi_or_Iio
      ((hcont b hb).sub (hcont a ha)).continuousOn hne with hpos | hneg
  · left
    intro q
    rcases w8 q with h | h
    · exact h
    · have hp : 0 < f q b - f q a := hpos (mem_univ q)
      have hn := h ha hb hab
      linarith
  · right
    intro q
    rcases w8 q with h | h
    · have hn : f q b - f q a < 0 := hneg (mem_univ q)
      have hp := h ha hb hab
      linarith
    · exact h
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem whu :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon ≤ ε₀ →
        ∀ (q : aZ) (S : Set ℝ), IsPreconnected S →
        S ⊆ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹ →
        (∀ s ∈ S, P.cO (q, s) ∈ N.carrier) →
          let f := fun t : ℝ => (N.dD (P.cO (q, t))).2
          ∀ a ∈ S, ∀ b ∈ S, a < b → ∀ σ : ℝ,
            (σ = 1 ∨ σ = -1) → 0 < σ * (f b - f a) →
            ∀ s ∈ S, (0.9 : ℝ) ≤ σ * deriv f s ∧ σ * deriv f s ≤ (1.1 : ℝ) := by
  obtain ⟨ε₀, hε₀, cQ, hbounds⟩ := pfq.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hN hP q S hS hdom o7
  let f := fun t : ℝ => (N.dD (P.cO (q, t))).2
  dsimp only
  intro a ha b hb hab σ hσ aqD
  have hsmooth (s : ℝ) (hs : s ∈ S) : ContDiffAt ℝ ∞ f s :=
    N.iof P q (hdom hs) (o7 s hs)
  have hcont : ContinuousOn f S :=
    fun s hs => (hsmooth s hs).continuousAt.continuousWithinAt
  have hcont' : ContinuousOn (deriv f) S := by
    intro s hs
    exact ((hsmooth s hs).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hderiv (s : ℝ) (hs : s ∈ S) :
      (0.9 : ℝ) ≤ |deriv f s| ∧ |deriv f s| ≤ (1.1 : ℝ) :=
    hbounds N P hN hP q (hdom hs) (o7 s hs)
  have hne (s : ℝ) (hs : s ∈ S) : deriv f s ≠ 0 := by
    intro heq
    have h := (hderiv s hs).1
    rw [heq, abs_zero] at h
    norm_num at h
  rcases hS.mapsTo_Ioi_or_Iio hcont' hne with hpos | hneg
  · have hmono := strictMonoOn_of_deriv_pos hS.ordConnected.convex hcont
      (fun s hs => hpos (interior_subset hs))
    rcases hσ with rfl | rfl
    · intro s hs
      have hp : 0 < deriv f s := hpos hs
      simpa only [one_mul, abs_of_pos hp] using hderiv s hs
    · have h := hmono ha hb hab
      simp only [neg_one_mul] at aqD
      linarith
  · have hanti := strictAntiOn_of_deriv_neg hS.ordConnected.convex hcont
      (fun s hs => hneg (interior_subset hs))
    rcases hσ with rfl | rfl
    · have h := hanti ha hb hab
      simp only [one_mul] at aqD
      linarith
    · intro s hs
      have hn : deriv f s < 0 := hneg hs
      simpa only [neg_one_mul, abs_of_neg hn] using hderiv s hs
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.d9
theorem pfr :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon = N.epsilon →
        (closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ∩ P.lK).Nonempty →
          closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ⊆
            P.bTF ((0.75 : ℝ) * P.epsilon⁻¹) := by
  obtain ⟨ε₁, hε₁, _, jg⟩ := fS9.{u}
  refine ⟨min ε₁ (1 / 1000), lt_min hε₁ (by norm_num), min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hε heq ⟨x, hx, hxP⟩ y hy
  have cQ : N.epsilon ≤ 1 / 1000 := hε.trans (min_le_right _ _)
  have hN : N.epsilon ≤ ε₁ := hε.trans (min_le_left _ _)
  have hs := (jg N P hN (heq ▸ hN)
    ⟨x, closure_mono (N.bW9 _ _) hx,
      subset_closure (P.abQ hxP)⟩).1
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have j4 : g.edist P.center y ≤
      ENNReal.ofReal ((2 * Real.pi) * P.scale) +
        ENNReal.ofReal ((0.51 : ℝ) * N.scale * N.epsilon⁻¹) := by
    calc
      _ ≤ g.edist P.center x + g.edist x y := Manifold.riemannianEDist_triangle
      _ ≤ _ := add_le_add
        (P.bR1 P.aay hxP)
        (N.lFD cQ hx hy)
  by_contra hout
  have hPε : 0 < P.epsilon⁻¹ := inv_pos.mpr P.epsilon_pos
  have jG := P.lFa
    (show 0 < (0.75 : ℝ) * P.epsilon⁻¹ by positivity)
    (show (0.75 : ℝ) * P.epsilon⁻¹ < P.epsilon⁻¹ by linarith) hout
  have hroot : (0.99 : ℝ) ≤ Real.sqrt (1 - P.epsilon) := by
    have ck9 : P.epsilon ≤ 1 / 1000 := heq ▸ cQ
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - P.epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - P.epsilon)]
  have hinv : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ N.epsilon_pos).mpr
    linarith
  have ePv := N.iO
  have fTi := P.iO
  have eLe := inv_pos.mpr N.epsilon_pos
  have hnum : (2 * Real.pi) * P.scale + (0.51 : ℝ) * N.scale * N.epsilon⁻¹ <
      P.scale * Real.sqrt (1 - P.epsilon) * ((0.75 : ℝ) * P.epsilon⁻¹) := by
    rw [heq]
    rw [heq] at hroot
    have h1 := mul_le_mul_of_nonneg_right hs eLe.le
    have h2 := mul_le_mul_of_nonneg_right Real.pi_le_four fTi.le
    have h3 := mul_le_mul_of_nonneg_left hinv fTi.le
    have h4 := mul_le_mul_of_nonneg_right hroot (mul_nonneg fTi.le eLe.le)
    nlinarith [mul_pos fTi eLe]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at j4
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hnum
  exact (not_lt_of_ge (jG.trans j4)) hlt
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle NNReal
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem whr (N N' : d9 g)
    {a : ℝ} (ha : a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (hmem : ∀ q : aZ, N'.cO (q, a) ∈ N.carrier)
    (jg : N'.scale ≤ 2 * N.scale) (q r : aZ) :
    |(N.dD (N'.cO (q, a))).2 -
      (N.dD (N'.cO (r, a))).2| ≤ 5 * Real.pi := by
  let f : aZ → ℝ :=
    fun p => (N.dD (N'.cO (p, a))).2
  have jU (p : aZ) :=
    N'.acz.contMDiffAt
      (N'.aJf.mem_nhds (show (p, a) ∈ N'.acG from
        ⟨mem_univ _, ha⟩))
  have hinv (p : aZ) := N.afX.contMDiffAt
    (N.rO.mem_nhds (hmem p))
  have hf : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ f := by
    intro p
    exact contMDiffAt_snd.comp p ((hinv p).comp p
      ((jU p).comp p (contMDiffAt_id.prodMk contMDiffAt_const)))
  have hbound (p : aZ) (v : Qh (𝓡 2) p) :
      |mvfderiv (𝓡 2) f p v| ≤ (5 : ℝ) * (ady 2).cV p v := by
    let x := N'.cO (p, a)
    let z := N.dD x
    let w := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO (p, a) (v, 0)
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
    have tW := (N'.bAA (z := (p, a)) ha (v, 0)).2
    have aPC : ada 0 (p, a) (v, 0) (v, 0) = 2 * Y := by
      simp only [Y, ada, buU,
        RiemannianMetric.a8E, sub_zero, mul_one, zero_mul, add_zero]
    change g.inner x w w ≤ (1 + N'.epsilon) * N'.scale ^ 2 *
      ada 0 (p, a) (v, 0) (v, 0) at tW
    rw [aPC] at tW
    have hlo : N.scale ^ 2 / 2 * X ≤ g.inner x w w := by
      nlinarith [mul_nonneg (sq_nonneg N.scale) hX,
        mul_nonneg (sub_nonneg.mpr N.aiJ.le)
          (mul_nonneg (sq_nonneg N.scale) hX)]
    have hhi : g.inner x w w ≤ 3 * N'.scale ^ 2 * Y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr N'.aiJ.le)
        (mul_nonneg (sq_nonneg N'.scale) hY)]
    have eqC : N'.scale ^ 2 ≤ 4 * N.scale ^ 2 := by
      nlinarith [N.iO, N'.iO]
    have hXY : X ≤ 24 * Y := by
      have hs : 0 < N.scale ^ 2 := sq_pos_of_pos N.iO
      have oWb := mul_le_mul_of_nonneg_right eqC hY
      nlinarith
    rw [hderiv]
    change |u.2| ≤ 5 * Real.sqrt Y
    nlinarith [sq_abs u.2, Real.sq_sqrt hY, Real.sqrt_nonneg Y, abs_nonneg u.2]
  let : Qq (ajl 2) :=
    inferInstanceAs (Qq aZ)
  have hdist := (ady 2).dyE
    (hf.of_le (by simp)) (K := (5 : ℝ≥0)) (by norm_num) hbound q r
  have hpi : ((ady 2).edist q r).toReal ≤ Real.pi := by
    rw [cGd (by norm_num), ENNReal.toReal_ofReal
      (Real.arccos_nonneg _)]
    exact Real.arccos_le_pi _
  exact hdist.trans (by simpa using mul_le_mul_of_nonneg_left hpi (by norm_num : (0 : ℝ) ≤ 5))
theorem whk :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        ∀ {a : ℝ}, a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ →
        (∀ q : aZ, N'.cO (q, a) ∈ N.carrier) →
        ∀ q r : aZ,
          |(N.dD (N'.cO (q, a))).2 -
            (N.dD (N'.cO (r, a))).2| ≤ 5 * Real.pi := by
  obtain ⟨ε₀, hε₀, cQ, jg⟩ := fS9.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hN' a ha hmem q r
  have hs := (jg N N' hN hN'
    ⟨N'.cO (q, a), subset_closure (hmem q),
      subset_closure (N'.acj ⟨mem_univ _, ha⟩)⟩).2
  exact N.whr N' ha hmem
    (by linarith [N.iO]) q r
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set PoincareMT.M25.abJ
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem oQf :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB →
      N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ N'.carrier →
      ∃ (A : Diffeomorph (𝓡 2) (𝓡 2)
          aZ aZ ∞)
        (e : Qi e8 M),
        e.source = N.acG ∧ e.target = N.carrier ∧
        Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e
          N.acG ∧
        Ql (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm
          N.carrier ∧
        (∀ z ∈ N.acG,
          (N.dD (e z)).2 = z.2) ∧
        (∀ x ∈ N.carrier,
          (e.symm x).2 = (N.dD x).2) ∧
        (∀ z ∈ N.acG, z.2 ≤ 5 * N.epsilon⁻¹ / 8 →
          e z = N.cO z) ∧
        (∀ x ∈ N.carrier,
          (N.dD x).2 ≤ 5 * N.epsilon⁻¹ / 8 →
          e.symm x = N.dD x) ∧
        (∀ q : aZ,
          A q = (N'.dD
            (N.cO (q, 5 * N.epsilon⁻¹ / 8))).1) ∧
        (∀ z : e8,
          z.2 ∈ Icc (11 * N.epsilon⁻¹ / 16) (13 * N.epsilon⁻¹ / 16) →
          e z ∈ N'.carrier ∧ (N'.dD (e z)).1 = A z.1) ∧
        (∀ x ∈ N.carrier,
          (N.dD x).2 ∈
            Icc (11 * N.epsilon⁻¹ / 16) (13 * N.epsilon⁻¹ / 16) →
          x ∈ N'.carrier ∧
            (e.symm x).1 = A.symm (N'.dD x).1) := by
  classical
  obtain ⟨oB, aqp, cgi, adx⟩ :=
    oQg.{u}
  refine ⟨oB, aqp, cgi, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' aiw
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Qs aZ :=
    Poincare.Topology.eG2 (n := 2) (by norm_num)
  let L := N.epsilon⁻¹
  let a := 5 * L / 8
  let b := 11 * L / 16
  let c := 13 * L / 16
  let d := 7 * L / 8
  have hL : 0 < L := inv_pos.mpr N.epsilon_pos
  have hLa : L / 2 < a := by dsimp only [a]; linarith
  have ha : 0 < a := by dsimp only [a]; positivity
  have hab : a < b := by dsimp only [a, b]; linarith
  have hbc : b < c := by dsimp only [b, c]; linarith
  have hcd : c < d := by dsimp only [c, d]; linarith
  have hdL : d < L := by dsimp only [d]; linarith
  have had : a ≤ d := (hab.trans (hbc.trans hcd)).le
  have aa9 {t : ℝ} (ht : t ∈ Icc a d) :
      t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨by change -L < t; linarith [ht.1], ht.2.trans_lt hdL⟩
  have hnext (t : ℝ) (ht : t ∈ Icc a d) (q : aZ) :
      N.cO (q, t) ∈ N'.carrier := by
    have hz : (q, t) ∈ N.acG := ⟨mem_univ _, aa9 ht⟩
    apply aiw
    refine ⟨N.acj hz, ?_, ?_⟩
    · rw [N.aib hz]
      exact hLa.trans_le ht.1
    · rw [N.aib hz]
      exact (aa9 ht).2
  let F (t : ℝ) (q : aZ) :=
    (N'.dD (N.cO (q, t))).1
  have hlocal (t : ℝ) (ht : t ∈ Icc a d) :
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (F t) := by
    apply N'.oQh N
      (aa9 ht) (hnext t ht)
    intro q
    exact (adx N N' hN hN' (N.cO (q, t))
      (N.acj ⟨mem_univ _, aa9 ht⟩) (hnext t ht q)).2
  let Ft (t : ℝ) (ht : t ∈ Icc a d) :=
    Poincare.Geometry.Manifold.g59
      (n := 0) (F t) (hlocal t ht)
  let A := Ft a ⟨le_rfl, had⟩
  have hA (q : aZ) : A q = F a q := rfl
  let u (s : ℝ) := bAx a b s
  let v (s : ℝ) := bAx c d s
  let rho (s : ℝ) := (1 - u s) * a + u s * ((1 - v s) * s + v s * d)
  have hu (s : ℝ) : 0 ≤ u s ∧ u s ≤ 1 := gxQ a b s
  have hv (s : ℝ) : 0 ≤ v s ∧ v s ≤ 1 := gxQ c d s
  have jD : Qg ℝ ∞ rho :=
    ((contDiff_const.sub (dRh a b)).mul contDiff_const).add
      ((dRh a b).mul
        (((contDiff_const.sub (dRh c d)).mul contDiff_id).add
          ((dRh c d).mul contDiff_const)))
  have oQi {s : ℝ} (hs : s ≤ a) : rho s = a := by
    have hzero : u s = 0 := ePe hab hs
    dsimp only [rho]
    rw [hzero]
    ring
  have vaV {s : ℝ} (hs : d ≤ s) : rho s = d := by
    have bL1 : u s = 1 := esX hab ((hbc.trans hcd).le.trans hs)
    have dnz : v s = 1 := esX hcd hs
    dsimp only [rho]
    rw [bL1, dnz]
    ring
  have oQj {s : ℝ} (hs : s ∈ Icc b c) : rho s = s := by
    have bL1 : u s = 1 := esX hab hs.1
    have aom : v s = 0 := ePe hcd hs.2
    dsimp only [rho]
    rw [bL1, aom]
    ring
  have lmi (s : ℝ) : rho s ∈ Icc a d := by
    by_cases hsa : s ≤ a
    · rw [oQi hsa]
      exact ⟨le_rfl, had⟩
    by_cases hds : d ≤ s
    · rw [vaV hds]
      exact ⟨had, le_rfl⟩
    have has : a ≤ s := (lt_of_not_ge hsa).le
    have hsd : s ≤ d := (lt_of_not_ge hds).le
    by_cases hsc : s ≤ c
    · have aom : v s = 0 := ePe hcd hsc
      dsimp only [rho]
      rw [aom]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      constructor
      · nlinarith [mul_nonneg (hu s).1 (sub_nonneg.mpr has)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr (hu s).2) (sub_nonneg.mpr had),
          mul_nonneg (hu s).1 (sub_nonneg.mpr hsd)]
    · have bL1 : u s = 1 :=
        esX hab (hbc.le.trans (lt_of_not_ge hsc).le)
      dsimp only [rho]
      rw [bL1]
      simp only [sub_self, zero_mul, one_mul, zero_add]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr (hv s).2) (sub_nonneg.mpr has),
          mul_nonneg (hv s).1 (sub_nonneg.mpr had)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr (hv s).2) (sub_nonneg.mpr hsd)]
  let G (s : ℝ) (q : aZ) := A.symm (F (rho s) q)
  have hp : Qm (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × aZ => (p.2, rho p.1)) :=
    contMDiff_snd.prodMk (jD.contMDiff.comp contMDiff_fst)
  have hmap : Qm (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞
      (fun p : ℝ × aZ => N.cO (p.2, rho p.1)) :=
    N.acz.comp_contMDiff hp
      (fun p => ⟨mem_univ _, aa9 (lmi p.1)⟩)
  have jU : Qm (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × aZ =>
        N'.dD (N.cO (p.2, rho p.1))) :=
    N'.afX.comp_contMDiff hmap
      (fun p => hnext (rho p.1) (lmi p.1) p.2)
  have hG : Qm (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × aZ => G p.1 p.2) :=
    A.symm.contMDiff.comp (contMDiff_fst.comp jU)
  have hGt (s : ℝ) : ∃ e : Diffeomorph (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, e q = G s q :=
    ⟨(Ft (rho s) (lmi s)).trans A.symm, fun _ => rfl⟩
  let D := id7 hG hGt id contDiff_id
  have hD (z : e8) : D z = (A.symm (F (rho z.2) z.1), z.2) := rfl
  have lmj (z : e8) : (D z).2 = z.2 := rfl
  have id8 (z : e8) : (D.symm z).2 = z.2 := rfl
  have dOZ (z : e8) (hz : z.2 ≤ a) : D z = z := by
    rw [hD, oQi hz, ← hA, A.symm_apply_apply]
  have vaW (z : e8) (hz : z.2 ≤ a) : D.symm z = z := by
    calc
      D.symm z = D.symm (D z) := congrArg D.symm (dOZ z hz).symm
      _ = z := D.symm_apply_apply z
  have oQk {z : e8} (hz : z ∈ N.acG) :
      D.symm z ∈ N.acG := by
    exact ⟨mem_univ _, by rw [id8]; exact hz.2⟩
  let e := D.symm.toHomeomorph.toOpenPartialHomeomorph.trans N.aMz
  have he (z : e8) : e z = N.cO (D.symm z) := rfl
  have hei (x : M) : e.symm x = D (N.dD x) := rfl
  have hsource : e.source = N.acG := by
    dsimp only [e]
    rw [OpenPartialHomeomorph.trans_source]
    ext z
    change (z ∈ (univ : Set e8) ∧ D.symm z ∈ N.acG) ↔
      z ∈ N.acG
    simp only [mem_univ, true_and]
    change ((D.symm z).1 ∈ (univ : Set aZ) ∧
      (D.symm z).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ↔
        (z.1 ∈ (univ : Set aZ) ∧ z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    rw [id8]
    simp only [mem_univ, true_and]
  have htarget : e.target = N.carrier := by
    dsimp only [e]
    rw [OpenPartialHomeomorph.trans_target]
    ext x
    change (x ∈ N.carrier ∧ N.dD x ∈ (univ : Set e8)) ↔
      x ∈ N.carrier
    simp only [mem_univ, and_true]
  have dkA : Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e
      N.acG :=
    N.acz.comp D.symm.contMDiff.contMDiffOn (fun _ hz => oQk hz)
  have vaX : Ql (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm N.carrier :=
    D.contMDiff.comp_contMDiffOn N.afX
  refine ⟨A, e, hsource, htarget, dkA, vaX, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [he, N.aib (oQk hz)]
    exact id8 z
  · intro x _
    rw [hei]
    exact lmj (N.dD x)
  · intro z _ hz
    rw [he, vaW z hz]
  · intro x _ hx
    rw [hei, dOZ (N.dD x) hx]
  · exact hA
  · intro z hz
    have hw : (D.symm z).2 ∈ Icc a d := by
      rw [id8]
      exact ⟨hab.le.trans hz.1, hz.2.trans hcd.le⟩
    have hn := hnext (D.symm z).2 hw (D.symm z).1
    refine ⟨?_, ?_⟩
    · simpa only [he, Prod.mk.eta] using hn
    · have fO := congrArg Prod.fst (D.apply_symm_apply z)
      change A.symm (F (rho (D.symm z).2) (D.symm z).1) = z.1 at fO
      have vaY : (D.symm z).2 ∈ Icc b c := by rw [id8]; exact hz
      rw [oQj vaY] at fO
      have a1l := congrArg A fO
      rw [A.apply_symm_apply] at a1l
      change F (D.symm z).2 (D.symm z).1 = A z.1
      exact a1l
  · intro x hx sW
    have ht : (N.dD x).2 ∈ Icc a d :=
      ⟨hab.le.trans sW.1, sW.2.trans hcd.le⟩
    have hn := hnext (N.dD x).2 ht (N.dD x).1
    refine ⟨?_, ?_⟩
    · simpa only [Prod.mk.eta, N.aif hx] using hn
    · rw [hei, hD]
      change A.symm (F (rho (N.dD x).2) (N.dD x).1) = _
      rw [oQj sW]
      simp only [F, Prod.mk.eta, N.aif hx]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.d9
theorem gxT :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon = N.epsilon →
      N'.center ∈ closure (N.region 0 N.epsilon⁻¹) →
      N'.center ∉ N.carrier →
      ∃ (R : d9 g) (f : aZ → ℝ),
        (R = N' ∨ R = N'.reverse) ∧
        Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
        (∀ q, f q ∈ Ioo (-R.epsilon⁻¹) R.epsilon⁻¹) ∧
        (∀ q, -(3 * N.epsilon⁻¹ / 10) < f q ∧
          f q < -(N.epsilon⁻¹ / 5)) ∧
        range (fun q : aZ =>
          N.cO (q, 3 * N.epsilon⁻¹ / 4)) =
          range (fun q : aZ => R.cO (q, f q)) := by
  classical
  obtain ⟨bFO, hF, bxR, cW⟩ :=
    lmX.{u}
  obtain ⟨baE, hG, _, r7⟩ := dRi.{u}
  obtain ⟨avU, hS, _, jg⟩ :=
    b1i.{u} (α := 1 / 100) (by norm_num)
  let C := Real.sqrt 2 * (Real.pi + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hden : 0 < 1000 * (C + 1) := by positivity
  refine ⟨min bFO (min baE (min avU (1 / (1000 * (C + 1))))),
    lt_min hF (lt_min hG (lt_min hS (div_pos zero_lt_one hden))),
    (min_le_left _ _).trans bxR, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hepsilon hy aoF
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Qr aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L := N.epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr N.epsilon_pos
  have hr : 0 < N.scale := N.iO
  have hNF : N.epsilon ≤ bFO := hN.trans (min_le_left _ _)
  have hNG : N.epsilon ≤ baE :=
    hN.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hNS : N.epsilon ≤ avU :=
    hN.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have cQ : N.epsilon ≤ 1 / (1000 * (C + 1)) :=
    hN.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcap : N.epsilon ≤ 1 / 200 := hNF.trans bxR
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
  have hc' := (N'.aDr N'.center).mp N'.aay
  have hinter : (N.carrier ∩ N'.carrier).Nonempty := by
    obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp hy N'.carrier N'.rO hc'.1
    exact ⟨z, hz.1, hz'⟩
  have hratio := (jg N N' hNS (by rw [hepsilon]; exact hNS) hinter).2
  have b5Z : (99 : ℝ) / 100 * N.scale ≤ N'.scale :=
    ((lt_div_iff₀ N.iO).mp
      (show (99 : ℝ) / 100 < N'.scale / N.scale by
        linarith [(abs_lt.mp hratio).1])).le
  have d74 : N'.scale ≤ (101 : ℝ) / 100 * N.scale :=
    ((div_lt_iff₀ N.iO).mp
      (show N'.scale / N.scale < (101 : ℝ) / 100 by
        linarith [(abs_lt.mp hratio).2])).le
  have c9h : (9801 : ℝ) / 10000 * N.scale ≤
      N'.scale * Real.sqrt (1 - N.epsilon) := by
    calc
      _ = ((99 / 100) * N.scale) * (99 / 100) := by ring
      _ ≤ _ := mul_le_mul b5Z hb (by norm_num) N'.iO.le
  have ePl : N'.scale * Real.sqrt (1 + N.epsilon) ≤
      (10201 : ℝ) / 10000 * N.scale := by
    calc
      _ ≤ ((101 / 100) * N.scale) * (101 / 100) :=
        mul_le_mul d74 hp (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  let t := 3 * L / 4
  have ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    change -L < t ∧ t < L
    dsimp only [t]
    constructor <;> linarith
  have htpos : 0 < t := by dsimp only [t]; positivity
  have aiw := (cW N N' hNF hepsilon hy aoF).1
  have sO : ∀ q : aZ, N.cO (q, t) ∈ N'.carrier := by
    intro q
    apply aiw
    refine ⟨N.acj ⟨mem_univ _, ht⟩, ?_⟩
    rw [N.aon (q, t) ht]
    change L / 2 < t ∧ t < L
    dsimp only [t]
    constructor <;> linarith
  obtain ⟨⟨h, hh, hdom, heq⟩, _⟩ :=
    r7 N' N (by rw [hepsilon]; exact hNG) hNG t ht sO
  have habs : ∀ q, L / 5 < |h q| ∧ |h q| < 3 * L / 10 := by
    intro q
    let w := N'.cO (q, h q)
    have ian : w ∈ range (fun p : aZ => N.cO (p, t)) := by
      rw [← heq]
      exact mem_range_self q
    obtain ⟨p, hpw⟩ := ian
    have hwN : w ∈ N.carrier := hpw ▸ N.acj ⟨mem_univ _, ht⟩
    have ieM : w ∈ N'.carrier := N'.acj ⟨mem_univ _, hdom q⟩
    have dRs : (N.dD w).2 = t := by
      rw [← hpw, N.aon (p, t) ht]
    have hwh : (N'.dD w).2 = h q := by
      exact congrArg Prod.snd (N'.aon (q, h q) (hdom q))
    have ieO : N.aDE w = L / 4 := by
      rw [aDE, if_pos hwN, dRs, abs_of_pos htpos]
      dsimp only [t, L]
      ring
    have ieP : N.aDE N'.center = 0 := by simp only [aDE, if_neg aoF]
    have lnh : ENNReal.ofReal ((2475 : ℝ) / 10000 * N.scale * L) ≤
        g.edist w N'.center := by
      have hd := N.ctK w N'.center
      rw [ieO, ieP, sub_zero, abs_of_pos (by positivity : 0 < L / 4)] at hd
      apply (ENNReal.ofReal_le_ofReal ?_).trans hd
      calc
        _ = N.scale * (99 / 100) * (L / 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb N.iO.le) (by positivity)
    have lni : g.edist w N'.center ≤
        ENNReal.ofReal ((25351 : ℝ) / 100000 * N.scale * L) := by
      have hu := N.dRq hwN hy aoF
      rw [dRs] at hu
      apply hu.trans (ENNReal.ofReal_le_ofReal ?_)
      change N.scale * Real.sqrt (1 + N.epsilon) * (L - t + C) ≤ _
      calc
        _ = N.scale * Real.sqrt (1 + N.epsilon) * (L / 4 + C) := by
          dsimp only [t]
          ring
        _ ≤ N.scale * (101 / 100) * (L / 4 + C) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp N.iO.le)
            (by positivity)
        _ ≤ N.scale * (101 / 100) * (L / 4 + L / 1000) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hCL) (by positivity)
        _ = _ := by ring
    have dRp : ENNReal.ofReal ((9801 : ℝ) / 10000 * N.scale * |h q|) ≤
        g.edist w N'.center := by
      have hdiff : N'.aDE w - N'.aDE N'.center = -|h q| := by
        simp only [aDE, if_pos ieM, if_pos hc'.1, hwh, hc'.2, abs_zero, sub_zero]
        ring
      have hd := N'.ctK w N'.center
      rw [hdiff, abs_neg, abs_abs, hepsilon] at hd
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right c9h (abs_nonneg _))).trans hd
    have lnj : g.edist w N'.center ≤
        ENNReal.ofReal ((10201 : ℝ) / 10000 * N.scale * (|h q| + C)) := by
      have hu := N'.dnD ieM hc'.1
      rw [hc'.2, hwh, zero_sub, abs_neg, hepsilon] at hu
      exact hu.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ePl (add_nonneg (abs_nonneg _) hC.le)))
    constructor
    · by_contra hn
      have ha : |h q| ≤ L / 5 := le_of_not_gt hn
      have hu : g.edist w N'.center ≤
          ENNReal.ofReal ((2050401 : ℝ) / 10000000 * N.scale * L) := by
        apply lnj.trans (ENNReal.ofReal_le_ofReal ?_)
        calc
          _ ≤ (10201 : ℝ) / 10000 * N.scale * (L / 5 + L / 1000) :=
            mul_le_mul_of_nonneg_left (add_le_add ha hCL) (by positivity)
          _ = _ := by ring
      have hstrict : ENNReal.ofReal ((2050401 : ℝ) / 10000000 * N.scale * L) <
          ENNReal.ofReal ((2475 : ℝ) / 10000 * N.scale * L) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        nlinarith [mul_pos N.iO hL]
      exact (not_le_of_gt hstrict) (lnh.trans hu)
    · by_contra hn
      have ha : 3 * L / 10 ≤ |h q| := le_of_not_gt hn
      have hd : ENNReal.ofReal ((29403 : ℝ) / 100000 * N.scale * L) ≤
          g.edist w N'.center := by
        apply (ENNReal.ofReal_le_ofReal ?_).trans dRp
        calc
          _ = (9801 : ℝ) / 10000 * N.scale * (3 * L / 10) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
      have hstrict : ENNReal.ofReal ((25351 : ℝ) / 100000 * N.scale * L) <
          ENNReal.ofReal ((29403 : ℝ) / 100000 * N.scale * L) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        nlinarith [mul_pos N.iO hL]
      exact (not_le_of_gt hstrict) (hd.trans lni)
  have hnonzero : ∀ q ∈ (univ : Set aZ), h q ≠ 0 := by
    intro q _ hq
    have hbq := (habs q).1
    rw [hq, abs_zero] at hbq
    linarith
  rcases isPreconnected_univ.mapsTo_Ioi_or_Iio hh.continuous.continuousOn hnonzero with
    mo | abH
  · refine ⟨N'.reverse, fun q => -h q, Or.inr rfl,
      contDiff_neg.contMDiff.comp hh, ?_, ?_, ?_⟩
    · intro q
      change -N'.epsilon⁻¹ < -h q ∧ -h q < N'.epsilon⁻¹
      constructor <;> linarith [(hdom q).1, (hdom q).2]
    · intro q
      have hq : 0 < h q := mo (mem_univ q)
      have hbq := habs q
      rw [abs_of_pos hq] at hbq
      change -(3 * L / 10) < -h q ∧ -h q < -(L / 5)
      constructor <;> linarith [hbq.1, hbq.2]
    · change range (fun q : aZ => N.cO (q, t)) =
        range (fun q : aZ => N'.cO (q, - -h q))
      simpa only [neg_neg] using heq.symm
  · refine ⟨N', h, Or.inl rfl, hh, hdom, ?_, heq.symm⟩
    intro q
    have hq : h q < 0 := abH (mem_univ q)
    have hbq := habs q
    rw [abs_of_neg hq] at hbq
    change -(3 * L / 10) < h q ∧ h q < -(L / 5)
    constructor <;> linarith [hbq.1, hbq.2]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.d9
theorem va6 {κ : ℝ} (hκ : κ ∈ Ioc 0 1) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qf M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.center ∈ N.carrier →
      |(N.dD N'.center).2| ≤ (1 - κ) * N.epsilon⁻¹ →
      N'.lK ⊆ N.carrier := by
  obtain ⟨εs, hεs, hcap, jg⟩ := oQp.{u} (α := 1) (by norm_num)
  let C := 2 * a7X
  have hC : 0 < C := mul_pos (by norm_num) dnA
  have hden : 0 < 16 * Real.pi * C := by positivity
  refine ⟨min εs (κ / (16 * Real.pi * C)),
    lt_min hεs (div_pos hκ.1 hden), (min_le_left _ _).trans hcap, ?_⟩
  intro M _ _ _ _ _ ePg g N N' hN hcenter agG y hy
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ ePg)
  have hratio := (abs_lt.mp (jg N (hN.trans (min_le_left _ _)) N' hcenter)).2
  have bvy : N'.scale < 2 * N.scale :=
    (div_lt_iff₀ N.iO).mp (by linarith)
  let δ := N.epsilon⁻¹ - |(N.dD N'.center).2|
  have hδ : 0 < δ :=
    sub_pos.mpr (abs_lt.mpr (N.aa3 N'.center hcenter).2)
  have aby : κ / N.epsilon ≤ δ := by
    dsimp only [δ]
    rw [div_eq_mul_inv]
    linarith
  have cQ : N.epsilon ≤ κ / (16 * Real.pi * C) :=
    hN.trans (min_le_right _ _)
  have va7 : 16 * Real.pi * C ≤ δ := by
    apply le_trans _ aby
    apply (le_div_iff₀ N.epsilon_pos).mpr
    simpa only [mul_comm N.epsilon] using (le_div_iff₀ hden).mp cQ
  have kF : (1 : ℝ) / 2 < Real.sqrt (1 - N.epsilon) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith [N.aiJ])
  let R := N.scale * Real.sqrt (1 - N.epsilon) * δ / C
  have hR : 8 * Real.pi * N.scale ≤ R := by
    apply (le_div_iff₀ hC).mpr
    calc
      (8 * Real.pi * N.scale) * C = (N.scale * (1 / 2)) * (16 * Real.pi * C) := by ring
      _ ≤ (N.scale * (1 / 2)) * δ :=
        mul_le_mul_of_nonneg_left va7 (mul_nonneg N.iO.le (by norm_num))
      _ ≤ N.scale * Real.sqrt (1 - N.epsilon) * δ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left kF.le N.iO.le) hδ.le
  apply N.oQq hcenter
  change g.edist N'.center y < ENNReal.ofReal R
  calc
    _ ≤ ENNReal.ofReal ((2 * Real.pi) * N'.scale) :=
      N'.bR1 N'.aay hy
    _ < ENNReal.ofReal ((4 * Real.pi) * N.scale) := by
      apply (ENNReal.ofReal_lt_ofReal_iff
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) N.iO)).mpr
      nlinarith [mul_lt_mul_of_pos_left bvy Real.pi_pos]
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (by
      have hpos : 0 < Real.pi * N.scale := mul_pos Real.pi_pos N.iO
      linarith)
theorem va8 {κ : ℝ} (hκ : κ ∈ Ioc 0 1) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qf M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB → N'.center ∈ N.carrier →
      |(N.dD N'.center).2| ≤ (1 - κ) * N.epsilon⁻¹ →
      N'.lK ⊆ N.carrier ∧
      (∃ h : aZ → ℝ, Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
        (∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∧
        range (fun q => N.cO (q, h q)) = N'.lK) ∧
      at2 N.carrier N.lK N'.lK := by
  obtain ⟨εc, hcpos, dnB, an4⟩ := va6.{u} hκ
  obtain ⟨εg, cRw, _, r7⟩ := dRi.{u}
  refine ⟨min εc εg, lt_min hcpos cRw, (min_le_left _ _).trans dnB, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' hcenter agG
  have hsub := an4 N N' (hN.trans (min_le_left _ _)) hcenter agG
  have sO (q : aZ) : N'.cO (q, 0) ∈ N.carrier := by
    apply hsub
    rw [← N'.cRx]
    exact mem_range_self q
  have h := r7 N N' (hN.trans (min_le_right _ _)) (hN'.trans (min_le_right _ _))
    0 N'.dRj sO
  rw [N'.cRx] at h
  exact ⟨hsub, h⟩
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem fObₚ
    {M : Type*} [Qa M]
    [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    {z : e8} (hz : z ∈ N.acG) :
    Function.Injective (mfderiv CylModel (𝓡 3) N.cO z) := by
  have hh := mfderiv_comp z
    ((N.afX.contMDiffAt
      (N.rO.mem_nhds (N.acj hz))).mdifferentiableAt (by simp))
    ((N.acz.contMDiffAt
      (N.aJf.mem_nhds hz)).mdifferentiableAt (by simp))
  have heq : N.dD ∘ N.cO =ᶠ[𝓝 z] id := by
    filter_upwards [N.aJf.mem_nhds hz] with w hw
    exact N.aib hw
  rw [heq.mfderiv_eq, mfderiv_id] at hh
  have hleft (v : Qh CylModel z) :
      mfderiv (𝓡 3) CylModel N.dD (N.cO z)
        (mfderiv CylModel (𝓡 3) N.cO z v) = v :=
    (congrArg (fun L => L v) hh).symm
  intro v w hvw
  rw [← hleft v, ← hleft w, hvw]
theorem vrK :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        ∀ s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹,
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∃ (r : ℝ) (D : Diffeomorph CylModel CylModel
            e8 e8 ∞)
          (F : e8 → e8),
          0 < r ∧ Qm CylModel CylModel ∞ F ∧
          (∀ p : e8, (D p).2 = p.2) ∧
          (∀ p : e8, (F p).1 = p.1) ∧
          (∀ p : e8, F p ∈ A.acG) ∧
          (∀ q : aZ, deriv (fun t : ℝ => (F (q, t)).2) 0 ≠ 0) ∧
          ∀ t : ℝ, |t| < r →
            s + t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ ∧
            (∀ q : aZ, B.cO (q, s + t) ∈ A.carrier) ∧
            ∀ q : aZ, F (q, t) =
              A.dD (B.cO ((D.symm (q, t)).1, s + t)) := by
  obtain ⟨ε₀, hε₀, bvP, aTm⟩ := vrT.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc
  obtain ⟨R, D, hR, axY, bIX⟩ := aTm A B hA hB s hs hc
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : 2 * r < R := by dsimp [r]; linarith
  let b : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  let σ : ℝ → ℝ := fun t => t * b t
  have hσ : Qg ℝ ∞ σ := contDiff_id.mul b.contDiff
  have bCU (t : ℝ) (ht : |t| < r) : σ t = t := by
    have hb : b t = 1 := b.one_of_mem_closedBall
      (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht.le)
    simp only [σ, hb, mul_one]
  have b1y (t : ℝ) : |σ t| < R := by
    by_cases ht : |t| < 2 * r
    · have hle : |σ t| ≤ |t| := by
        dsimp [σ]
        rw [abs_mul, abs_of_nonneg b.nonneg]
        nlinarith [b.le_one (x := t), abs_nonneg t]
      exact hle.trans_lt (ht.trans hrR)
    · have hb : b t = 0 := b.zero_of_le_dist
        (by simpa [Real.dist_eq] using le_of_not_gt ht)
      simpa [σ, hb] using hR
  have d8P (p : e8) : (D.symm p).2 = p.2 := by
    simpa only [D.apply_symm_apply] using (axY (D.symm p)).symm
  have hbound (t : ℝ) := (bIX (σ t) (b1y t)).1
  have hcont (t : ℝ) := (bIX (σ t) (b1y t)).2.1
  have hagree (t : ℝ) := (bIX (σ t) (b1y t)).2.2
  let S : e8 → e8 := fun p => (p.1, σ p.2)
  have hS : Qm CylModel CylModel ∞ S :=
    contMDiff_fst.prodMk (hσ.contMDiff.comp contMDiff_snd)
  let bp : e8 → e8 :=
    fun p => ((D.symm (S p)).1, s + σ p.2)
  have hbp : Qm CylModel CylModel ∞ bp :=
    (contMDiff_fst.comp (D.symm.contMDiff.comp hS)).prodMk
      (contMDiff_const.add (hσ.contMDiff.comp contMDiff_snd))
  have d8Q (p : e8) : bp p ∈ B.acG :=
    ⟨mem_univ _, hbound p.2⟩
  have a5y (p : e8) : B.cO (bp p) ∈ A.carrier :=
    hcont p.2 (D.symm (S p)).1
  have hB : Qm CylModel (𝓡 3) ∞ (fun p => B.cO (bp p)) := by
    intro p
    exact (B.acz.contMDiffAt
      (B.aJf.mem_nhds (d8Q p))).comp p hbp.contMDiffAt
  let F : e8 → e8 :=
    fun p => A.dD (B.cO (bp p))
  have hF : Qm CylModel CylModel ∞ F := by
    intro p
    exact (A.afX.contMDiffAt
      (A.rO.mem_nhds (a5y p))).comp p hB.contMDiffAt
  have ct1 (p : e8) : (F p).1 = p.1 := by
    have hh := hagree p.2 (D.symm (S p)).1
    have hpair : ((D.symm (S p)).1, σ p.2) = D.symm (S p) :=
      Prod.ext rfl (d8P (S p)).symm
    rw [hpair, D.apply_symm_apply] at hh
    exact hh.symm
  refine ⟨r, D, F, hr, hF, axY, ct1,
    (fun p => A.aa3 _ (a5y p)), ?_, ?_⟩
  · intro q
    apply aOB.jEc F hF ct1 (q, 0)
    let T : Diffeomorph CylModel CylModel e8 e8 ∞ :=
      { toEquiv := (Equiv.refl aZ).prodCongr (Equiv.addLeft s)
        contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.add contMDiff_snd)
        contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_const.add contMDiff_snd) }
    have igT : bp = fun p => T (D.symm (S p)) := by
      funext p
      exact Prod.ext rfl (congrArg (s + ·) (d8P (S p))).symm
    have hSe : S =ᶠ[𝓝 (q, (0 : ℝ))] id := by
      have hn : {p : e8 | |p.2| < r} ∈ 𝓝 (q, (0 : ℝ)) :=
        (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (by simpa using hr)
      filter_upwards [hn] with p hp
      exact Prod.ext rfl (bCU p.2 hp)
    have igV : Function.Injective (mfderiv CylModel CylModel bp (q, 0)) := by
      rw [igT]
      have heq : (fun p => T (D.symm (S p))) =ᶠ[𝓝 (q, (0 : ℝ))]
          fun p => T (D.symm p) := hSe.fun_comp (fun p => T (D.symm p))
      rw [heq.mfderiv_eq]
      exact ((D.symm.trans T).mfderivToContinuousLinearEquiv (by simp) (q, 0)).injective
    have igW : Function.Injective
        (mfderiv CylModel (𝓡 3) (fun p => B.cO (bp p)) (q, 0)) := by
      change Function.Injective (mfderiv CylModel (𝓡 3) (B.cO ∘ bp) (q, 0))
      rw [mfderiv_comp (q, (0 : ℝ))
        ((B.acz.contMDiffAt
          (B.aJf.mem_nhds (d8Q (q, 0)))).mdifferentiableAt (by simp))
        (hbp.mdifferentiableAt (by simp))]
      exact (fObₚ B (d8Q (q, 0))).comp igV
    have dmc : Function.Injective (mfderiv (𝓡 3) CylModel A.dD
        (B.cO (bp (q, 0)))) := by
      intro v w hvw
      have hv := A.c1h (a5y (q, 0)) v
      have hw := A.c1h (a5y (q, 0)) w
      rw [← hv, ← hw, hvw]
    change Function.Injective (mfderiv CylModel CylModel
      (A.dD ∘ (fun p => B.cO (bp p))) (q, 0))
    rw [mfderiv_comp (q, (0 : ℝ))
      ((A.afX.contMDiffAt
        (A.rO.mem_nhds (a5y (q, 0)))).mdifferentiableAt (by simp))
      (hB.mdifferentiableAt (by simp))]
    exact dmc.comp igW
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · simpa only [bCU t ht] using hbound t
    · intro q
      simpa only [bCU t ht] using hcont t q
    · intro q
      simp only [F, bp, S, bCU t ht]
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem vox
    (N P : d9 g) (q : aZ) {t₀ v L s₀ lo hi : ℝ}
    (hdom : ∀ s ∈ Icc 0 L, t₀ + v * s ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹)
    (hstart : P.cO (q, t₀) ∈ N.carrier)
    (hs₀ : (N.dD (P.cO (q, t₀))).2 = s₀)
    (hderiv : ∀ s ∈ Icc 0 L,
      MapsTo (fun r => P.cO (q, t₀ + v * r)) (Icc 0 s) N.carrier →
        lo ≤ v * deriv (fun t => (N.dD (P.cO (q, t))).2)
          (t₀ + v * s) ∧
        v * deriv (fun t => (N.dD (P.cO (q, t))).2)
          (t₀ + v * s) ≤ hi)
    (jG : -N.epsilon⁻¹ < min s₀ (s₀ + lo * L))
    (j4 : max s₀ (s₀ + hi * L) < N.epsilon⁻¹) :
    MapsTo (fun s => P.cO (q, t₀ + v * s)) (Icc 0 L) N.carrier ∧
      ∀ s ∈ Icc 0 L,
        s₀ + lo * s ≤ (N.dD (P.cO (q, t₀ + v * s))).2 ∧
        (N.dD (P.cO (q, t₀ + v * s))).2 ≤ s₀ + hi * s := by
  let f : ℝ → ℝ := fun t => (N.dD (P.cO (q, t))).2
  let γ : ℝ → M := fun s => P.cO (q, t₀ + v * s)
  let F : ℝ → ℝ := fun s => f (t₀ + v * s)
  have hF₀ : F 0 = s₀ := by simpa [F, f] using hs₀
  have hγ : Qp γ (Icc 0 L) := by
    apply P.acz.continuousOn.comp
      (continuous_const.prodMk (continuous_const.add
        (continuous_const.mul continuous_id))).continuousOn
    intro s hs
    exact ⟨mem_univ _, hdom s hs⟩
  have hlocal (t : ℝ) (ht : t ∈ Icc 0 L)
      (o7 : MapsTo γ (Icc 0 t) N.carrier) :
      s₀ + lo * t ≤ F t ∧ F t ≤ s₀ + hi * t := by
    have hsub : Icc 0 t ⊆ Icc 0 L := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivAt F (v * deriv f (t₀ + v * s)) s := by
      have hf : HasDerivAt f (deriv f (t₀ + v * s)) (t₀ + v * s) :=
        ((N.lr3 P q (hdom s (hsub hs))
          (o7 hs)).differentiableAt (by simp)).hasDerivAt
      have ha : HasDerivAt (fun r : ℝ => t₀ + v * r) v s := by
        simpa using ((hasDerivAt_id s).const_mul v).const_add t₀
      have hcomp := hf.comp s ha
      change HasDerivAt F (deriv f (t₀ + v * s) * v) s at hcomp
      rw [mul_comm (deriv f (t₀ + v * s)) v] at hcomp
      exact hcomp
    rcases ht.1.eq_or_lt with rfl | hpos
    · simp [hF₀]
    obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope F hpos
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
    have hprefix : MapsTo γ (Icc 0 c) N.carrier :=
      fun s hs => o7 ⟨hs.1, hs.2.trans hc.2.le⟩
    have hb := hderiv c (hsub (Ioo_subset_Icc_self hc)) hprefix
    rw [(hd c (Ioo_subset_Icc_self hc)).deriv, hF₀, sub_zero] at heq
    have heq' := (eq_div_iff hpos.ne').mp heq
    have hlo := mul_le_mul_of_nonneg_right hb.1 ht.1
    have hhi := mul_le_mul_of_nonneg_right hb.2 ht.1
    change lo * t ≤ (v * deriv f (t₀ + v * c)) * t at hlo
    change (v * deriv f (t₀ + v * c)) * t ≤ hi * t at hhi
    rw [heq'] at hlo hhi
    constructor <;> linarith
  obtain ⟨a, haN, ha⟩ := exists_between jG
  obtain ⟨b, hb, hbN⟩ := exists_between j4
  have ha₀ : a < s₀ := ha.trans_le (min_le_left _ _)
  have hb₀ : s₀ < b := (le_max_left _ _).trans_lt hb
  have abC : γ 0 ∈ N.region a b := by
    exact ⟨by simpa [γ] using hstart, by simpa [γ, hs₀] using ha₀,
      by simpa [γ, hs₀] using hb₀⟩
  have aor : MapsTo γ (Icc 0 L) N.carrier := by
    intro t ht
    by_contra hout
    have bOA : γ t ∉ N.cO '' (univ ×ˢ Icc a b) :=
      fun h => hout ((N.bPx haN hbN).mp h).1
    obtain ⟨τ, hτ, o7, n8, -⟩ := N.dCd
      ht.1 haN hbN (hγ.mono (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)) abC bOA
    have hτL : τ ∈ Icc 0 L := ⟨hτ.1.le, hτ.2.trans ht.2⟩
    have hbounds := hlocal τ hτL o7
    have hlo : min s₀ (s₀ + lo * L) ≤ s₀ + lo * τ := by
      rcases le_total 0 lo with hsign | hsign
      · exact (min_le_left _ _).trans (by nlinarith [mul_nonneg hsign hτL.1])
      · apply (min_le_right _ _).trans
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hsign (sub_nonneg.mpr hτL.2)]
    have hhi : s₀ + hi * τ ≤ max s₀ (s₀ + hi * L) := by
      rcases le_total 0 hi with hsign | hsign
      · exact le_trans (by nlinarith [mul_nonneg hsign (sub_nonneg.mpr hτL.2)])
          (le_max_right _ _)
      · exact le_trans (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hsign hτL.1])
          (le_max_left _ _)
    have nW : a < F τ := ha.trans_le (hlo.trans hbounds.1)
    have tW : F τ < b := (hbounds.2.trans hhi).trans_lt hb
    change F τ = a ∨ F τ = b at n8
    rcases n8 with n8 | n8 <;> linarith
  exact ⟨aor, fun s hs => hlocal s hs
    (fun r hr => aor ⟨hr.1, hr.2.trans hs.2⟩)⟩
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem vrS :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        ∀ (S : Set ℝ), IsPreconnected S →
        S ⊆ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ →
        (∀ (q : aZ) (s : ℝ), s ∈ S → N'.cO (q, s) ∈ N.carrier) →
        (∃ a ∈ S, ∃ b ∈ S, a < b) →
          let f := fun (q : aZ) (t : ℝ) =>
            (N.dD (N'.cO (q, t))).2
          (∀ q, StrictMonoOn (f q) S) ∨ (∀ q, StrictAntiOn (f q) S) := by
  obtain ⟨ε₀, hε₀, cQ, hmono⟩ := oWh.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hN' S hS hdom o7 ⟨a, ha, b, hb, hab⟩
  let f := fun (q : aZ) (t : ℝ) =>
    (N.dD (N'.cO (q, t))).2
  have w8 (q : aZ) : StrictMonoOn (f q) S ∨ StrictAntiOn (f q) S :=
    (hmono N N' hN hN' q S hS hdom (o7 q)).1
  have hcont (s : ℝ) (hs : s ∈ S) : Continuous (fun q : aZ => f q s) := by
    have hmap : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : aZ => N.dD (N'.cO (q, s))) := by
      intro q
      exact (N.afX.contMDiffAt
        (N.rO.mem_nhds (o7 q s hs))).comp q
          (N'.vrQ (hdom hs) q)
    exact hmap.continuous.snd
  have hne (q : aZ) (_ : q ∈ (univ : Set aZ)) :
      f q b - f q a ≠ 0 := by
    rcases w8 q with h | h
    · exact (sub_pos.mpr (h ha hb hab)).ne'
    · exact (sub_neg.mpr (h ha hb hab)).ne
  rcases isPreconnected_univ.mapsTo_Ioi_or_Iio
      ((hcont b hb).sub (hcont a ha)).continuousOn hne with hpos | hneg
  · left
    intro q
    rcases w8 q with h | h
    · exact h
    · have hp : 0 < f q b - f q a := hpos (mem_univ q)
      have hn := h ha hb hab
      linarith
  · right
    intro q
    rcases w8 q with h | h
    · have hn : f q b - f q a < 0 := hneg (mem_univ q)
      have hp := h ha hb hab
      linarith
    · exact h
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem vrN :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon ≤ ε₀ →
        ∀ (q : aZ) (S : Set ℝ), IsPreconnected S →
        S ⊆ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹ →
        (∀ s ∈ S, P.cO (q, s) ∈ N.carrier) →
          let f := fun t : ℝ => (N.dD (P.cO (q, t))).2
          ∀ a ∈ S, ∀ b ∈ S, a < b → ∀ σ : ℝ,
            (σ = 1 ∨ σ = -1) → 0 < σ * (f b - f a) →
            ∀ s ∈ S, (0.9 : ℝ) ≤ σ * deriv f s ∧ σ * deriv f s ≤ (1.1 : ℝ) := by
  obtain ⟨ε₀, hε₀, cQ, hbounds⟩ := oWe.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hN hP q S hS hdom o7
  let f := fun t : ℝ => (N.dD (P.cO (q, t))).2
  dsimp only
  intro a ha b hb hab σ hσ aqD
  have hsmooth (s : ℝ) (hs : s ∈ S) : ContDiffAt ℝ ∞ f s :=
    N.lr3 P q (hdom hs) (o7 s hs)
  have hcont : ContinuousOn f S :=
    fun s hs => (hsmooth s hs).continuousAt.continuousWithinAt
  have hcont' : ContinuousOn (deriv f) S := by
    intro s hs
    exact ((hsmooth s hs).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hderiv (s : ℝ) (hs : s ∈ S) :
      (0.9 : ℝ) ≤ |deriv f s| ∧ |deriv f s| ≤ (1.1 : ℝ) :=
    hbounds N P hN hP q (hdom hs) (o7 s hs)
  have hne (s : ℝ) (hs : s ∈ S) : deriv f s ≠ 0 := by
    intro heq
    have h := (hderiv s hs).1
    rw [heq, abs_zero] at h
    norm_num at h
  rcases hS.mapsTo_Ioi_or_Iio hcont' hne with hpos | hneg
  · have hmono := strictMonoOn_of_deriv_pos hS.ordConnected.convex hcont
      (fun s hs => hpos (interior_subset hs))
    rcases hσ with rfl | rfl
    · intro s hs
      have hp : 0 < deriv f s := hpos hs
      simpa only [one_mul, abs_of_pos hp] using hderiv s hs
    · have h := hmono ha hb hab
      simp only [neg_one_mul] at aqD
      linarith
  · have hanti := strictAntiOn_of_deriv_neg hS.ordConnected.convex hcont
      (fun s hs => hneg (interior_subset hs))
    rcases hσ with rfl | rfl
    · have h := hanti ha hb hab
      simp only [one_mul] at aqD
      linarith
    · intro s hs
      have hn : deriv f s < 0 := hneg hs
      simpa only [neg_one_mul, abs_of_neg hn] using hderiv s hs
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle NNReal
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem vrL (N N' : d9 g)
    {a : ℝ} (ha : a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (hmem : ∀ q : aZ, N'.cO (q, a) ∈ N.carrier)
    (jg : N'.scale ≤ 2 * N.scale) (q r : aZ) :
    |(N.dD (N'.cO (q, a))).2 -
      (N.dD (N'.cO (r, a))).2| ≤ 5 * Real.pi := by
  let f : aZ → ℝ :=
    fun p => (N.dD (N'.cO (p, a))).2
  have jU (p : aZ) :=
    N'.acz.contMDiffAt
      (N'.aJf.mem_nhds (show (p, a) ∈ N'.acG from
        ⟨mem_univ _, ha⟩))
  have hinv (p : aZ) := N.afX.contMDiffAt
    (N.rO.mem_nhds (hmem p))
  have hf : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ f := by
    intro p
    exact contMDiffAt_snd.comp p ((hinv p).comp p
      ((jU p).comp p (contMDiffAt_id.prodMk contMDiffAt_const)))
  have hbound (p : aZ) (v : Qh (𝓡 2) p) :
      |mvfderiv (𝓡 2) f p v| ≤ (5 : ℝ) * (ady 2).cV p v := by
    let x := N'.cO (p, a)
    let z := N.dD x
    let w := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO (p, a) (v, 0)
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
    have tW := (N'.bAA (z := (p, a)) ha (v, 0)).2
    have aPC : ada 0 (p, a) (v, 0) (v, 0) = 2 * Y := by
      simp only [Y, ada, buU,
        RiemannianMetric.a8E, sub_zero, mul_one, zero_mul, add_zero]
    change g.inner x w w ≤ (1 + N'.epsilon) * N'.scale ^ 2 *
      ada 0 (p, a) (v, 0) (v, 0) at tW
    rw [aPC] at tW
    have hlo : N.scale ^ 2 / 2 * X ≤ g.inner x w w := by
      nlinarith [mul_nonneg (sq_nonneg N.scale) hX,
        mul_nonneg (sub_nonneg.mpr N.aiJ.le)
          (mul_nonneg (sq_nonneg N.scale) hX)]
    have hhi : g.inner x w w ≤ 3 * N'.scale ^ 2 * Y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr N'.aiJ.le)
        (mul_nonneg (sq_nonneg N'.scale) hY)]
    have eqC : N'.scale ^ 2 ≤ 4 * N.scale ^ 2 := by
      nlinarith [N.iO, N'.iO]
    have hXY : X ≤ 24 * Y := by
      have hs : 0 < N.scale ^ 2 := sq_pos_of_pos N.iO
      have oWb := mul_le_mul_of_nonneg_right eqC hY
      nlinarith
    rw [hderiv]
    change |u.2| ≤ 5 * Real.sqrt Y
    nlinarith [sq_abs u.2, Real.sq_sqrt hY, Real.sqrt_nonneg Y, abs_nonneg u.2]
  let : Qq (ajl 2) :=
    inferInstanceAs (Qq aZ)
  have hdist := (ady 2).dyE
    (hf.of_le (by simp)) (K := (5 : ℝ≥0)) (by norm_num) hbound q r
  have hpi : ((ady 2).edist q r).toReal ≤ Real.pi := by
    rw [cGd (by norm_num), ENNReal.toReal_ofReal
      (Real.arccos_nonneg _)]
    exact Real.arccos_le_pi _
  exact hdist.trans (by simpa using mul_le_mul_of_nonneg_left hpi (by norm_num : (0 : ℝ) ≤ 5))
theorem vrM :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N N' : d9 g), N.epsilon ≤ ε₀ → N'.epsilon ≤ ε₀ →
        ∀ {a : ℝ}, a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹ →
        (∀ q : aZ, N'.cO (q, a) ∈ N.carrier) →
        ∀ q r : aZ,
          |(N.dD (N'.cO (q, a))).2 -
            (N.dD (N'.cO (r, a))).2| ≤ 5 * Real.pi := by
  obtain ⟨ε₀, hε₀, cQ, jg⟩ := lqX.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N N' hN hN' a ha hmem q r
  have hs := (jg N N' hN hN'
    ⟨N'.cO (q, a), subset_closure (hmem q),
      subset_closure (N'.acj ⟨mem_univ _, ha⟩)⟩).2
  exact N.vrL N' ha hmem
    (by linarith [N.iO]) q r
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vwu
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n) :
    gzv G :=
  { family := fun _ _ hbase => ⟨o0Z jo j5 hbase⟩
    dRW := vHa v8 jo j5
    vwM := fun _ _ E => E.d8Y
    vwN := fun _ _ E => E.ltM
    ltJ := fun _ _ E => E.bPp
    gxn := fun _ _ E => E.c0M
    vwO := fun _ _ E => E.ltN
    vwP := fun _ _ E => E.fNx
    vwQ := fun _ _ E => E.dnr
    vwR := fun _ _ E => E.gzA
    stable := fun _ _ _ _ hτ E akt => lwO E hτ akt
    vwS := fun _ _ _ => rfl
    vwT := fun _ _ E => vGX E
    vwU := fun _ _ _ _ E H₀ => vGt v8 jo j5 E H₀
    vwV := fun _ _ E => E.da5
    vwW := fun _ _ E => E.oXF }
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
private theorem bys : T2Space (G.Horizontal x) :=
  FiberBundle.t2Space (Qb ℝ (Fin n)) G.Horizontal x
attribute [local instance] bys
private theorem cIK {q r : G.Point} (h : q = r)
    (v : G.Horizontal q) : (h.symm ▸ v : G.Horizontal r).val = v.val := by
  cases h
  rfl
private theorem dox {q r : G.Point} (h : q = r)
    {v : G.Horizontal q} {w : G.Horizontal r} (hv : v.val = w.val) : HEq v w := by
  cases h
  exact heq_of_eq (Subtype.ext hv)
theorem vHd (E : acB G T x)
    (Z W : G.Horizontal x) {s r : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
    (V : aoo G (E.path Z s hs hpos) (E.adZ Z s hs hpos))
    (hV : ∀ t ∈ nU 0 (s ^ 2), ∀ u,
      V.wJ t u = E.gamma (Z + u • W) t)
    (hr : r ∈ nU 0 (s ^ 2)) (lw2 : (Z, r) ∈ E.domain) :
    HEq (axO V r) (E.differential Z r lw2 W) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qo (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hval : (axO V r).val =
      mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun u => V.wJ r u) 0 (1 : ℝ) := by
    exact (cIK (V.a0M r) (cmw V r 0)).trans
      (fh5 V hr hzero)
  have w8 : HasDerivAt (fun u : ℝ => Z + u • W) W 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add Z
  have fJ3 : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, G.Horizontal x))
      (fun u : ℝ => Z + u • W) 0 (1 : ℝ) = W := by
    rw [mfderiv_eq_fderiv, w8.hasFDerivAt.fderiv]
    change (1 : ℝ) • W = W
    exact one_smul ℝ W
  have hchain := mfderiv_comp_apply_of_eq (x := (0 : ℝ))
    ((iil E lw2).mdifferentiableAt (by simp))
    w8.differentiableAt.mdifferentiableAt (by simp only [zero_smul, add_zero]) (1 : ℝ)
  rw [fJ3] at hchain
  have heq : (fun u => V.wJ r u) = (fun u => E.gamma (Z + u • W) r) :=
    funext (hV r hr)
  rw [heq] at hval
  apply dox (cmx E Z hs hpos hr)
  exact hval.trans (hchain.trans (E.d8Y Z r lw2 W).symm)
theorem vHe (E : acB G T x)
    (Z W : G.Horizontal x) {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
    (V : aoo G (E.path Z s hs hpos) (E.adZ Z s hs hpos))
    (hV : ∀ r ∈ nU 0 (s ^ 2), ∀ u,
      V.wJ r u = E.gamma (Z + u • W) r) : V.cms := by
  apply V.dbI.mpr
  intro u hu
  have hzero : (0 : ℝ) ∈ nU 0 (s ^ 2) :=
    ⟨by simp, Real.sqrt_nonneg _⟩
  have h := V.azL 0 hzero u hu
  simpa only [zero_pow (by decide : 2 ≠ 0), hV 0 hzero u, E.bfQ,
    (E.path Z s hs hpos).aTy] using h.symm
theorem vHf (E : acB G T x)
    (Z W : G.Horizontal x) {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
    (hz : (Z, s) ∈ aFx G E)
    (V : aoo G (E.path Z s hs hpos) (E.adZ Z s hs hpos))
    (hmem : ∀ u ∈ V.afZ, (Z + u • W, s) ∈ E.domain)
    (hV : ∀ r ∈ nU 0 (s ^ 2), ∀ u,
      V.wJ r u = E.gamma (Z + u • W) r) :
    a5G V =ᶠ[𝓝 0]
      (fun u => (2 * s) * azw G T 0 x (V.wJ s u)) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qo (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  obtain ⟨H, hZH⟩ := eQx E hz
  have w8 : ContinuousAt (fun u : ℝ => Z + u • W) 0 := by fun_prop
  have hU : H.carrier ∈ 𝓝 (Z + (0 : ℝ) • W) := by
    simpa only [zero_smul, add_zero] using H.rO.mem_nhds hZH
  have hP : V.afZ ∈ 𝓝 (0 : ℝ) := by
    rw [V.afZ_eq]
    exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hsC : s ∈ nU 0 (s ^ 2) := by
    simpa only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le] using
      (show s ∈ Icc 0 s from ⟨hpos.le, le_rfl⟩)
  filter_upwards [w8.preimage_mem_nhds hU, hP] with u hu huP
  have ajQ := eQy E ((H.bAB _).mp hu)
  rw [jGb E Z W hs hpos V hmem hV huP, hV s hsC u,
    oYa E (hmem u huP) hpos
      (fh2 E hpos (hmem u huP) ajQ)]
  exact (mul_div_cancel₀ _ (mul_pos zero_lt_two hpos).ne').symm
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
  {T τ σ : ℝ} {x : G.Point}
theorem o0I (E : acB G T x)
    (hτ : 0 < τ) (ijp : T - τ ∈ I.domain) :
    Nonempty (alT G T τ x E) := by
  have hrange : range G.e9.rW = I.domain := G.e9.ct9
  obtain ⟨q, hq⟩ := hrange.symm ▸ ijp
  exact ⟨jF7 E hτ ⟨q, hq⟩⟩
theorem vGA (E : acB G T x)
    (H : alT G T τ x E) : Icc (T - τ) T ⊆ I.domain := by
  have hrange : range G.e9.rW = I.domain := G.e9.ct9
  have hleft : T - τ ∈ I.domain := hrange ▸
    (show T - τ ∈ range G.e9.rW from
      ⟨(H.ahe 0).val, (H.ahe 0).property⟩)
  have hright : T ∈ I.domain := hrange ▸
    (show T ∈ range G.e9.rW from ⟨x, E.a0H⟩)
  exact I.ordConnected.out hleft hright
theorem vGB
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (H : alT G T τ x E)
    (Hσ : alT G T σ x E) (hle : σ ≤ τ) :
    H.carrier ⊆ Hσ.carrier := by
  intro Z hZ
  apply (Hσ.bAB Z).mpr
  rcases hle.eq_or_lt with heq | hlt
  · subst σ
    exact (H.bAB Z).mp hZ
  · exact lwN v8 jo j5 E Hσ.ai5 hlt
      ((H.bAB Z).mp hZ)
theorem lwR
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (H : alT G T τ x E)
    (hσ : 0 < σ) (hle : σ ≤ τ) :
    ∃ Hσ : alT G T σ x E, H.carrier ⊆ Hσ.carrier := by
  obtain ⟨Hσ⟩ := o0I E hσ
    (vGA E H ⟨sub_le_sub_left hle T, sub_le_self T hσ.le⟩)
  exact ⟨Hσ, vGB v8 jo j5 E H Hσ hle⟩
theorem vGC
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (H : alT G T τ x E)
    {Z : G.Horizontal x} (hZ : Z ∈ H.carrier) :
    ∃ p : zH G T 0 τ x (H.av4 Z), ajV p ∧
      ∀ σ ∈ Ioc 0 τ, ∃ Hσ : alT G T σ x E,
        Z ∈ Hσ.carrier ∧ p.curve σ = Hσ.av4 Z := by
  obtain ⟨p, aak, hmin, _⟩ := H.c0L Z hZ
  refine ⟨p, hmin, ?_⟩
  intro σ hσ
  obtain ⟨Hσ, hsub⟩ := lwR v8 jo j5 E H hσ.1 hσ.2
  exact ⟨Hσ, hsub hZ, (aak ⟨hσ.1.le, hσ.2⟩).trans (Hσ.cgc Z (hsub hZ)).symm⟩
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
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
noncomputable def bXh (H : alT G T τ x E) :
    (G.slices (T - τ)).Point → ℝ :=
  (H.ahe '' H.carrier).indicator (fun q =>
    Real.rpow τ (-(n : ℝ) / 2) * Real.exp (-aQx G T 0 τ x q.val))
theorem ijZ (H : alT G T τ x E)
    {q : (G.slices (T - τ)).Point} (hq : q ∈ H.ahe '' H.carrier) :
    bXh H q = Real.rpow τ (-(n : ℝ) / 2) *
      Real.exp (-aQx G T 0 τ x q.val) :=
  indicator_of_mem hq _
theorem vKD
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (H : alT G T τ x E) :
    Qp (bXh H) (H.ahe '' H.carrier) := by
  have hl := (o0K jo j5 H).continuousOn
  exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hl.neg)).congr
    (fun _ hq => ijZ H hq)
theorem jGz
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (H : alT G T τ x E) : Measurable (bXh H) := by
  classical
  have hl := (o0K jo j5 H).continuousOn
  have hd := (continuousOn_const (c := Real.rpow τ (-(n : ℝ) / 2))).mul
    (Real.continuous_exp.comp_continuousOn hl.neg)
  exact hd.measurable_piecewise continuousOn_const (d9f H).open_target.measurableSet
theorem o2q (H : alT G T τ x E)
    (q : (G.slices (T - τ)).Point) : 0 ≤ bXh H q := by
  exact indicator_nonneg (fun _ _ =>
    (mul_pos (Real.rpow_pos_of_pos H.ai5 _) (Real.exp_pos _)).le) q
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
noncomputable def fQR (E : acB G T x)
    (Z : G.Horizontal x) (s : ℝ) : G.Horizontal x →L[ℝ] G.Horizontal (E.gamma Z s) := by
  classical
  exact if hs : (Z, s) ∈ E.domain then E.differential Z s hs else 0
theorem lxZ (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hs : (Z, s) ∈ E.domain) :
    fQR E Z s = E.differential Z s hs := by
  simp only [fQR, dif_pos hs]
noncomputable def dSk (E : acB G T x)
    (v : Fin n → G.Horizontal x) (Z : G.Horizontal x) (s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  G.e9.q8.inner (E.gamma Z s)
    (fQR E Z s (v i)) (fQR E Z s (v j))
noncomputable def dbV (E : acB G T x)
    (v : Fin n → G.Horizontal x) (Z : G.Horizontal x) (s : ℝ) : ℝ :=
  Real.sqrt (max 0 (dSk E v Z s).det)
theorem o2n (E : acB G T x)
    (v : Fin n → G.Horizontal x) (Z : G.Horizontal x) (s : ℝ) :
    0 ≤ dbV E v Z s := Real.sqrt_nonneg _
theorem o2y (E : acB G T x)
    (v : Fin n → G.Horizontal x) (Z : G.Horizontal x) (s : ℝ) :
    dbV E v Z s = Real.sqrt (dSk E v Z s).det := by
  unfold dbV
  rw [max_comm, ← Real.sq_sqrt', Real.sqrt_sq (Real.sqrt_nonneg _)]
private theorem jGC {p q : G.Point} (hp : p = q)
    {v w : G.Horizontal p} {v' w' : G.Horizontal q}
    (hv : HEq v v') (hw : HEq w w') :
    G.e9.q8.inner p v w =
      G.e9.q8.inner q v' w' := by
  cases hp
  cases hv
  cases hw
  rfl
theorem lxY
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (v : Fin n → G.Horizontal x)
    {Z : G.Horizontal x} {b s : ℝ} (hb : (Z, b) ∈ E.domain) (hpos : 0 < b)
    (hs : s ∈ nU 0 (b ^ 2)) (i j : Fin n) :
    dSk E v Z s i j =
      G.e9.q8.inner ((E.adZ Z b hb hpos).curve s)
        ((bTq jo j5
          (cIP E Z b hb hpos) (v i)).field s)
        ((bTq jo j5
          (cIP E Z b hb hpos) (v j)).field s) := by
  have hs' : s ∈ Icc 0 b := by
    simpa only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le] using hs
  have akt := (E.bIZ Z).out (E.bkW Z) hb hs'
  unfold dSk
  rw [lxZ E akt]
  exact (jGC (cmx E Z hb hpos hs)
    (iju jo j5 E Z (v i) hb hpos hs akt)
    (iju jo j5 E Z (v j) hb hpos hs akt)).symm
theorem vKC {τ : ℝ}
    (E : acB G T x) (H : alT G T τ x E)
    (D : cmE G T τ x E H)
    {Z : G.Horizontal x} (hZ : Z ∈ H.carrier) :
    D.jacobian Z = dbV E D.bcm Z (Real.sqrt τ) := by
  rw [D.gAB Z hZ]
  unfold eQ3 dbV
  congr 2
  apply congrArg Matrix.det
  funext i j
  unfold dSk
  rw [lxZ E (H.awG Z hZ)]
  exact lxq G H Z hZ (D.bcm i) (D.bcm j)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem eQC {q r : G.Point} (h : q = r) (A : G.Horizontal q) :
    G.e9.q8.inner r (h ▸ A) (h ▸ A) =
      G.e9.q8.inner q A A := by
  cases h
  rfl
private theorem luh {q r : G.Point} (h : q = r)
    (f : G.Point → ℝ) (A : G.Horizontal q) :
    mvfderiv (gI n) f q A.val =
      mvfderiv (gI n) f r (h ▸ A).val := by
  cases h
  rfl
theorem vyF
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) (hz : (Z, s) ∈ aFx G E)
    (hpoint : (E.adZ Z s hs hpos).curve s = E.gamma Z s) :
    aQB G (azw G T 0 x) (E.gamma Z s) =
      afA G.wC (E.gamma Z s) / 2 -
        G.e9.q8.inner ((E.adZ Z s hs hpos).curve s)
          ((E.adZ Z s hs hpos).zP s)
          ((E.adZ Z s hs hpos).zP s) / (8 * s ^ 2) -
        E.action Z s / (4 * s ^ 3) := by
  let R := E.adZ Z s hs hpos
  let C := nU 0 (s ^ 2)
  let f := azw G T 0 x
  have aLJ : C = Icc 0 s := by
    change nU 0 (s ^ 2) = Icc 0 s
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le]
  have hsC : s ∈ C := aLJ ▸ (show s ∈ Icc 0 s from ⟨hpos.le, le_rfl⟩)
  have hC : UniqueDiffWithinAt ℝ C s := by
    rw [aLJ]
    exact uniqueDiffOn_Icc hpos s ⟨hpos.le, le_rfl⟩
  have akt : C ⊆ {r | (Z, r) ∈ E.domain} := by
    intro r hr
    exact (E.bIZ Z).out (E.bkW Z) hs (aLJ ▸ hr)
  obtain ⟨H, hZH⟩ := eQx E hz
  have hprefix : ∀ r ∈ Ioc 0 s, (Z, r) ∈ aFx G E := by
    intro r hr
    rcases lt_or_eq_of_le hr.2 with hlt | rfl
    · apply lul v8 jo j5 E H hZH
      simpa only [Real.sqrt_sq hpos.le] using (show r ∈ Ioo 0 s from ⟨hr.1, hlt⟩)
    · exact hz
  have iJ : (fun r => f (R.curve r)) =ᶠ[𝓝[C] s] (fun r => E.action Z r / (2 * r)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpos)]
      with r hr hr0
    have hrc : r ∈ Icc 0 s := aLJ ▸ hr
    exact (congrArg f (cmx E Z hs hpos hr)).trans
      (ltR E (hprefix r ⟨hr0, hrc.2⟩))
  have hden : HasDerivWithinAt (fun r : ℝ => 2 * r) 2 C s := by
    simpa only [id_eq, mul_one] using (hasDerivWithinAt_id s C).const_mul 2
  have hquot := ((E.d8X Z s hs hpos).mono akt).div hden
    (mul_pos zero_lt_two hpos).ne'
  have hnorm := hquot.congr_of_eventuallyEq_of_mem iJ hsC
  have hq : E.gamma Z s ∈ range (fun z : aFx G E => E.gamma z.1.1 z.1.2) :=
    ⟨⟨(Z, s), hz⟩, rfl⟩
  have hfq := (((fPO jo j5 E) _ hq).contMDiffAt
    ((eQw E).mem_nhds hq)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (gI n) (𝓘(ℝ, ℝ)) f (R.curve s) := by
    rw [show R.curve s = E.gamma Z s from hpoint]
    exact hfq
  have hsp := jEI v8 jo j5 E hs hpos hz
    hpoint (hpoint ▸ R.zP s)
  rw [eQC hpoint] at hsp
  have aaL := (luh hpoint f (R.zP s)).trans hsp
  have hchain := oXX R hsC hf
  rw [aaL] at hchain
  have heq := (hchain.derivWithin hC).symm.trans (hnorm.derivWithin hC)
  have ht := congrArg (aQB G f) hpoint
  have hS := congrArg (afA G.wC) hpoint
  rw [ht, hS] at heq
  change 2 * s * aQB G f (E.gamma Z s) +
      G.e9.q8.inner (R.curve s)
        (R.zP s) (R.zP s) / (2 * s) =
    (((1 / 2 : ℝ) * G.e9.q8.inner (R.curve s)
        (R.zP s) (R.zP s) +
        2 * s ^ 2 * afA G.wC (E.gamma Z s)) * (2 * s) -
      E.action Z s * 2) / (2 * s) ^ 2 at heq
  change aQB G f (E.gamma Z s) =
    afA G.wC (E.gamma Z s) / 2 -
      G.e9.q8.inner (R.curve s)
        (R.zP s) (R.zP s) / (8 * s ^ 2) -
      E.action Z s / (4 * s ^ 3)
  field_simp [hpos.ne'] at heq ⊢
  nlinarith [heq]
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vxe (E : acB G T x) {q : G.Point}
    (hq : q ∈ range (fun z : aFx G E => E.gamma z.1.1 z.1.2)) :
    btD G T 0 (T - G.e9.rW q) x q := by
  obtain ⟨⟨⟨Z, s⟩, hz⟩, rfl⟩ := hq
  obtain ⟨_, _, p, hp, _, _⟩ := ihY E hz
  rw [E.clock Z s (dRZ E hz), sub_sub_cancel]
  exact gzB p hp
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
theorem ltQ
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) (hz : (Z, s) ∈ aFx G E)
    (hpoint : (E.adZ Z s hs hpos).curve s = E.gamma Z s)
    (hq : G.e9.rW ((E.adZ Z s hs hpos).curve s) = T - s ^ 2)
    {Y : ∀ r, G.Horizontal ((E.adZ Z s hs hpos).curve r)}
    (EY : ahK G (E.adZ Z s hs hpos).curve
      (nU 0 (s ^ 2)) Y) (hleft : Y 0 = 0) :
    baM G ⟨(E.adZ Z s hs hpos).curve s, hq⟩
        (azw G T 0 x) (Y s) (Y s) ≤
      (∫ r in 0..s, aIn (E.adZ Z s hs hpos) EY EY r) / (2 * s) := by
  let R := E.adZ Z s hs hpos
  let p := E.path Z s hs hpos
  let O := range (fun z : aFx G E => E.gamma z.1.1 z.1.2)
  have hO : IsOpen O := eQw E
  have ckH : R.curve (Real.sqrt (s ^ 2)) = E.gamma Z s := by
    rw [Real.sqrt_sq hpos.le]
    exact hpoint
  have hp : R.curve (Real.sqrt (s ^ 2)) ∈ O := ckH.symm ▸ ⟨⟨(Z, s), hz⟩, rfl⟩
  obtain ⟨H, hZH⟩ := eQx E hz
  have hmin : ajV p := fh2 E hpos hs
    (eQy E ((H.bAB Z).mp hZH))
  have hvalue : azw G T 0 x (R.curve (Real.sqrt (s ^ 2))) =
      ag5 G p / (2 * Real.sqrt (s ^ 2)) := by
    rw [ckH, ltR E hz, Real.sqrt_sq hpos.le,
      E.bPp Z s hs hpos]
  have hfinite : ∀ᶠ q in 𝓝 (R.curve (Real.sqrt (s ^ 2))),
      btD G T 0 (T - G.e9.rW q) x q :=
    Filter.eventually_of_mem (hO.mem_nhds hp) (fun _ hq => vxe E hq)
  have hd : ∀ W : G.Horizontal (R.curve s),
      mvfderiv (gI n) (azw G T 0 x) (R.curve s) W.val =
        G.e9.q8.inner (R.curve s) (R.zP s) W / (2 * s) :=
    ltP hpoint (azw G T 0 x) (R.zP s)
      (2 * s) (jEI v8 jo j5 E hs hpos hz hpoint)
  have lB : G.e9.rW (R.curve (Real.sqrt (s ^ 2))) = T - s ^ 2 := by
    rw [Real.sqrt_sq hpos.le]
    exact hq
  have h := vxf v8 jo j5 hmin
    (azw G T 0 x) O hO hp (fPO jo j5 E)
    hvalue (Eventually.of_forall (fun _ => le_rfl)) hfinite
    (by rw [Real.sqrt_sq hpos.le]; exact hd) lB EY
    (by rw [Real.sqrt_zero]; exact hleft)
  rw [gzC R.curve Y (azw G T 0 x)
    (Real.sqrt_sq hpos.le) lB hq, Real.sqrt_zero, Real.sqrt_sq hpos.le] at h
  exact h
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO}
theorem vwB
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (G : wN n X time I) : oXu G := by
  intro T τ x E H Z hZ N F0 hN hZN fPW _hNF0 hmin m5 oR
  obtain ⟨CR, hCR, m5⟩ := m5
  obtain ⟨bjh, ckB, oR⟩ := oR
  let metric := G.e9.q8.toRiemannianMetric
  let : Qo (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  obtain ⟨akt, hbij, _⟩ := (H.bAB Z).mp hZ
  obtain ⟨P, hP, hzP, O, hO, hzO, inv, hinv, hmem, hright, hleft⟩ :=
    vxx E akt (Real.sqrt_pos.mpr H.ai5) hbij
  have hqO : H.av4 Z ∈ O := by
    rwa [← H.cgc Z hZ] at hzO
  have hcenter : inv (H.av4 Z) = (Z, Real.sqrt τ) := by
    rw [H.cgc Z hZ]
    exact hleft _ ⟨hzP, akt⟩
  have hmap (q : G.Point) (hq : q ∈ O) : inv q ∈ E.domain ∧ 0 < (inv q).2 :=
    ⟨(hmem q hq).1.2, (hmem q hq).2⟩
  have lB (q : G.Point) (hq : q ∈ O) :
      (inv q).2 = Real.sqrt (T - G.e9.rW q) := by
    have ht := E.clock (inv q).1 (inv q).2 (hmap q hq).1
    rw [hright q hq] at ht
    rw [ht, sub_sub_cancel, Real.sqrt_sq (hmap q hq).2.le]
  have bZu : 0 < T - G.e9.rW (H.av4 Z) := by
    rw [H.bhl Z hZ, sub_sub_cancel]
    exact H.ai5
  obtain ⟨ha, hl⟩ := vxD jo j5 E hinv hmap
  obtain ⟨B, hB, hqB, hBN, hBO, δ, S, D, hδ, hD, vxZ, hBL⟩ :=
    vxY E hN hZN hO hqO bZu ha.continuousOn hmap hright
  obtain ⟨C, hC, arf⟩ := vxJ
    v8 j5 hδ hD hCR ckB vxZ
    (fun q hq => hmin q (hBN hq)) hBL m5 oR
  obtain ⟨V, hV, hqV, J, hJ, hsJ, w7⟩ :=
    vxA E H hZ hP hzP
  obtain ⟨A, hA, hqA, htail⟩ := vx0 (x := x)
    H.ai5 (H.bhl Z hZ) (hV.mem_nhds hqV) hC
  have o7 : IsOpen (O ∩ (fun q => (inv q).1) ⁻¹' H.carrier) :=
    hinv.continuousOn.fst.isOpen_inter_preimage hO H.rO
  have ht : Qm (gI n) 𝓘(ℝ) ∞ G.e9.rW :=
    G.e9.bdJ
  have hc : Qj (fun q : G.Point => Real.sqrt (T - G.e9.rW q)) :=
    Real.continuous_sqrt.comp (continuous_const.sub ht.continuous)
  let U := ((B ∩ (O ∩ (fun q => (inv q).1) ⁻¹' H.carrier)) ∩ A) ∩
    (fun q => Real.sqrt (T - G.e9.rW q)) ⁻¹' J
  have hU : IsOpen U := ((hB.inter o7).inter hA).inter (hJ.preimage hc)
  have hqU : H.av4 Z ∈ U := by
    refine ⟨⟨⟨hqB, hqO, ?_⟩, hqA⟩, ?_⟩
    · change (inv (H.av4 Z)).1 ∈ H.carrier
      simpa only [hcenter] using hZ
    · change Real.sqrt (T - G.e9.rW (H.av4 Z)) ∈ J
      simpa only [H.bhl Z hZ, sub_sub_cancel] using hsJ
  have hUO : U ⊆ O := fun _ hq => hBO hq.1.1.1
  have heq : EqOn (azw G T 0 x)
      (fun q => E.action (inv q).1 (inv q).2 / (2 * (inv q).2)) U := by
    intro q hq
    change azw G T 0 x q = E.action (inv q).1 (inv q).2 / (2 * (inv q).2)
    have fPX := hUO hq
    have cRT := hq.1.1.1
    have hs := (hmap q fPX).2
    have jEW := (hmap q fPX).1
    have hbpos : 0 < T - G.e9.rW q := fPW (hBN cRT)
    by_cases aMu : τ < T - G.e9.rW q
    · obtain ⟨p, hp, R, ER, aCz, zQ⟩ := arf q cRT
      have hpV : p.curve τ ∈ V := htail q hq.1.2 p R zQ aMu
      have vx1 : G.e9.rW (p.curve τ) = T - τ :=
        p.ay6 τ ⟨H.ai5.le, aMu.le⟩
      obtain ⟨W, hW, hWP, aTi⟩ := w7 (p.curve τ) hpV vx1 _ hq.2
      obtain ⟨W0, hW0, aak⟩ := vxE E R ER aCz
      have ae3Q : W0 = W := vxG j5 E H hW
        p hp hW0 aMu aak aTi.symm
      subst W0
      have hpoint : E.gamma W (Real.sqrt (T - G.e9.rW q)) = q :=
        (aak ⟨p.ad4.le, le_rfl⟩).symm.trans p.aQy
      have iif : inv q = (W, Real.sqrt (T - G.e9.rW q)) := by
        have h := hleft _ ⟨hWP, hW0⟩
        rwa [hpoint] at h
      have afT := vxR E p hW0
        (Real.sqrt_pos.mpr p.ad4) hpoint aak
      unfold azw
      rw [gzH p hp, afT, iif]
    · have dbJ : (inv q).2 ^ 2 ≤ τ := by
        rw [lB q fPX, Real.sq_sqrt hbpos.le]
        exact le_of_not_gt aMu
      have hp := vxI v8 jo j5 E H
        hq.1.1.2.2 hs dbJ jEW
      exact (congrArg (azw G T 0 x) (hright q fPX)).symm.trans
        (vxS E jEW hs hp)
  have hsmooth : ContMDiffAt (gI n) 𝓘(ℝ) 1 (azw G T 0 x)
      (H.av4 Z) :=
    (((hl.mono hUO).congr heq).contMDiffAt (hU.mem_nhds hqU)).of_le (by simp)
  exact vxw hsmooth (hN.mem_nhds hZN)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X]
  {time : X → ℝ} {I : mO}
  (v8 : ao8.{0} n)
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
include v8 in
theorem vHR {T τ : ℝ} {x : G.Point}
    (E : acB G T x)
    (E' : acB (atR j5 acC G Q hQ a)
      (afw Q a T) x) (H : alT G T τ x E) :
    ∃ H' : alT (atR j5 acC G Q hQ a)
        (afw Q a T) (Q * τ) x E',
      (∀ Z, Z ∈ H.carrier ↔ aX8 G.e9 Q hQ a x Z ∈ H'.carrier) ∧
      ∃ D : cmE G T τ x E H,
        ∃ D' : cmE (atR j5 acC G Q hQ a)
            (afw Q a T) (Q * τ) x E' H',
          (∀ Z, Z ∈ H.carrier → D'.jacobian (aX8 G.e9 Q hQ a x Z) =
            Real.rpow Q ((n : ℝ) / 2) * D.jacobian Z) ∧
          (fun q => q.val) '' (H.ahe '' H.carrier) =
            (fun q => q.val) '' (H'.ahe '' H'.carrier) ∧
          (∫ q in H.ahe '' H.carrier, d9i G T τ x q.val
            ∂m7 (G.slices (T - τ)).abN) =
            ∫ q in H'.ahe '' H'.carrier,
              d9i (atR j5 acC G Q hQ a)
                (afw Q a T) (Q * τ) x q.val
                ∂m7
                  ((atR j5 acC G Q hQ a).slices
                    (afw Q a T - Q * τ)).abN := by
  let H' := o1h j5 acC G Q hQ a E E' H
  have o7 := gAA v8 j5 acC G Q hQ a E E' H H'
  obtain ⟨D⟩ := jGm H
  let b' := D.bcm.map (aX8 G.e9 Q hQ a x).toLinearEquiv
  have hb' (i j : Fin n) :
      (atR j5 acC G Q hQ a).e9.q8.inner x
        (b' i) (b' j) = if i = j then 1 else 0 := by
    exact (o09 G.e9 Q hQ a x
      (D.bcm i) (D.bcm j)).trans (D.fNA i j)
  let D' := gAC H' b' hb'
  refine ⟨H', o7, D, D', ?_,
    vIs v8 j5 acC G Q hQ a E E' H H',
    vIt v8 j5 acC G Q hQ a E E' H H'⟩
  intro Z hZ
  exact vIn v8 j5 acC G Q hQ a E E' H H' D D'
    rfl Z hZ ((o7 Z).mp hZ)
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
private theorem wrW
    (d : ar7 mK n) (c r : ℝ≥0) (hc : 0 < c) (hr : 0 < r)
    (w : ℝ × d.Level) (hw : 0 < w.1)
    (htarget : aGL mK (Real.toNNReal (w.1 / r))
      (d.ajB (aai d.potential d.source (1 / 2) w.2)) ∈ d.ajB.target) :
    d.bv4 c w =
      ((d.dilate (r / c) (div_pos hr hc)).ajB.trans d.ajB.symm)
        (d.bv4 r w) := by
  have hc' : 0 < (c : ℝ) := hc
  have hr' : 0 < (r : ℝ) := hr
  have hcone : d.ajB (d.bv4 r w) = aGL mK
      (Real.toNNReal (w.1 / r)) (d.ajB (aai d.potential d.source (1 / 2) w.2)) := by
    change d.ajB (d.ajB.symm (aGL mK
      (Real.toNNReal (1 + (w.1 / r - 1))) _)) = _
    rw [show 1 + (w.1 / r - 1) = w.1 / r by ring]
    exact d.ajB.right_inv htarget
  change _ = d.ajB.symm
    (aGL mK (r / c) (d.ajB (d.bv4 r w)))
  rw [hcone, dTA]
  have jg : (r / c) * Real.toNNReal (w.1 / r) = Real.toNNReal (w.1 / c) := by
    ext
    simp only [NNReal.coe_mul, NNReal.coe_div,
      Real.coe_toNNReal _ (div_pos hw hr').le, Real.coe_toNNReal _ (div_pos hw hc').le]
    field_simp
  rw [jg]
  change d.ajB.symm (aGL mK
    (Real.toNNReal (1 + (w.1 / c - 1))) _) = _
  rw [show 1 + (w.1 / c - 1) = w.1 / c by ring]
theorem wrX
    (d : ar7 mK n) (c r : ℝ≥0) (hc : 0 < c) (hr : 0 < r)
    (z : d.Level)
    (htarget : aGL mK (r / c)
      (d.ajB (aai d.potential d.source (1 / 2) z)) ∈ d.ajB.target)
    (a b : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    letI : Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
    (d.dilate c hc).metric.inner (d.bv4 c ((r : ℝ), z))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (d.bv4 c) ((r : ℝ), z) (a, v))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (d.bv4 c) ((r : ℝ), z) (b, w)) =
        a * b + (r : ℝ) ^ 2 *
          (RiemannianMetric.arI d.smooth d.source d.regular (1 / 2) d.metric).inner z v w := by
  let : Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let I := 𝓘(ℝ, ℝ).prod (𝓡 n)
  let q : ℝ × d.Level := ((r : ℝ), z)
  let x := aai d.potential d.source (1 / 2) z
  let T := (d.dilate (r / c) (div_pos hr hc)).ajB.trans d.ajB.symm
  have hxT : x ∈ T.source := ⟨z.1.2, htarget⟩
  have hcenter : d.bv4 r q = x := d.lH5 hr z.1.2
  obtain ⟨P, hqP, _, _, hP, _, _, _, _⟩ := d.lH6 r hr z
  have heq : d.bv4 c =ᶠ[𝓝 q] T ∘ d.bv4 r := by
    filter_upwards [P.open_source.mem_nhds hqP] with u hu
    exact d.wrW c r hc hr u (hP u hu).1 (hP u hu).2.2
  obtain ⟨czE, _, lH7⟩ := d.pjo d (r / c) (div_pos hr hc)
  have lH8 : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) T (d.bv4 r q) := by
    rw [hcenter]
    exact (czE.contMDiffAt (T.open_source.mem_nhds hxT)).mdifferentiableAt (by simp)
  have hderiv : mfderiv I (𝓡 (n + 1)) (d.bv4 c) q =
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) T x).comp
        (mfderiv I (𝓡 (n + 1)) (d.bv4 r) q) := by
    rw [heq.mfderiv_eq, mfderiv_comp q lH8 ((d.pjp hr z).mdifferentiableAt (by simp)), hcenter]
  have hvalue : d.bv4 c q = T x := by
    rw [← hcenter]
    exact heq.eq_of_nhds
  let A := mfderiv I (𝓡 (n + 1)) (d.bv4 r) q
  have hinner := lH7 x hxT (A (a, v)) (A (b, w))
  have aZq := d.pjq r hr z a b v w
  rw [d.lH9] at aZq
  change (d.dilate c hc).metric.inner (d.bv4 c q)
    (mfderiv I (𝓡 (n + 1)) (d.bv4 c) q (a, v))
    (mfderiv I (𝓡 (n + 1)) (d.bv4 c) q (b, w)) = _
  rw [d.lH9]
  erw [hvalue, hderiv]
  change (c : ℝ) ^ 2 * d.metric.inner (T x)
    (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) T x (A (a, v)))
    (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) T x (A (b, w))) = _
  rw [hinner]
  have jg : (c : ℝ) ^ 2 * ((r / c : ℝ≥0) : ℝ) ^ 2 = (r : ℝ) ^ 2 := by
    rw [NNReal.coe_div]
    field_simp
  rw [← mul_assoc, jg]
  rw [hcenter] at aZq
  exact aZq
theorem lIa
    (d : ar7 mK n) (c : ℝ≥0) (hc : 0 < c) (z : d.Level) :
    letI : Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
    ∃ Q : OpenPartialHomeomorph (ℝ × d.Level) (avh n),
      ((c : ℝ), z) ∈ Q.source ∧
      Q ((c : ℝ), z) = aai d.potential d.source (1 / 2) z ∧
      Q.target ⊆ d.ajB.source ∧
      (∀ q ∈ Q.source, 0 < q.1 ∧ Q q = d.bv4 c q) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ Q Q.source ∧
      ContMDiffOn (𝓡 (n + 1)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ Q.symm Q.target ∧
      (∀ y ∈ Q.target,
        (Q.symm y).1 = (c : ℝ) * (alk mK (d.ajB y) : ℝ)) ∧
      (∀ y ∈ Q.target,
        d.ajB (aai d.potential d.source (1 / 2) (Q.symm y).2) =
          aGL mK (alk mK (d.ajB y))⁻¹
            (d.ajB y)) ∧
      ∀ q ∈ Q.source, ∀ a b : ℝ, ∀ v w : EuclideanSpace ℝ (Fin n),
        (d.dilate c hc).metric.inner (Q q)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) Q q (a, v))
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) Q q (b, w)) =
            a * b + q.1 ^ 2 *
              (RiemannianMetric.arI d.smooth d.source d.regular (1 / 2) d.metric).inner q.2 v w := by
  let : Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Q, hzQ, hQz, htarget, hQ, hsmooth, yQ, aao, hangle⟩ :=
    d.wrY c hc z
  refine ⟨Q, hzQ, hQz, htarget, hQ, hsmooth, yQ, aao, hangle, ?_⟩
  intro q hq a b v w
  let r : ℝ≥0 := ⟨q.1, (hQ q hq).1.le⟩
  have hr : 0 < r := (hQ q hq).1
  have hc' : 0 < (c : ℝ) := hc
  have hy := Q.map_source hq
  have pjr := aao (Q q) hy
  have pjs := hangle (Q q) hy
  rw [Q.left_inv hq] at pjr pjs
  have jg : r / c = alk mK (d.ajB (Q q)) := by
    ext
    rw [NNReal.coe_div]
    change q.1 / (c : ℝ) = _
    rw [pjr]
    field_simp
  have hcone : aGL mK (r / c)
      (d.ajB (aai d.potential d.source (1 / 2) q.2)) ∈ d.ajB.target := by
    rw [pjs, ← jg, dTA,
      mul_inv_cancel₀ (div_pos hr hc).ne', c2g]
    exact d.ajB.map_source (htarget hy)
  have heq : (Q : ℝ × d.Level → avh n) =ᶠ[𝓝 q] d.bv4 c := by
    filter_upwards [Q.open_source.mem_nhds hq] with u hu
    exact (hQ u hu).2
  have hderiv := heq.mfderiv_eq (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) (I' := 𝓡 (n + 1))
  erw [(hQ q hq).2, hderiv]
  exact d.wrX c r hc hr q.2 hcone a b v w
end Poincare.air.alU.ar7
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
open Set Filter Poincare.Gluing Manifold IsManifold
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {Q : Type*} [Qa Q]
  [Qc (Qb ℝ (Fin n)) Q] [Qe (𝓡 n) ∞ Q]
omit [Qe (𝓡 n) ∞ Q] in
private theorem wwP
    (e : Qi Q (Qb ℝ (Fin n)))
    (he : Ql (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Ql (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (V : TopologicalSpace.Opens Q) (p : V)
    (Ω : Set (Qb ℝ (Fin n))) (hΩ : IsOpen Ω)
    (hp : (p : Q) ∈ e.source) (hpΩ : e p ∈ Ω) :
    ∃ c : Qi V (Qb ℝ (Fin n)),
      p ∈ c.source ∧ c.target ⊆ e.target ∩ Ω ∧
      IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ c.symm c.target ∧
      EqOn (Subtype.val ∘ c.symm) e.symm c.target := by
  let d := (e.symm.restrOpen Ω hΩ).symm
  let c := d.subtypeRestr ⟨p⟩
  have hct : c.target ⊆ e.target ∩ Ω := d.subtypeRestr_target_subset ⟨p⟩
  have hce : EqOn (Subtype.val ∘ c.symm) e.symm c.target := by
    intro x hx
    exact d.subtypeRestr_symm_apply ⟨p⟩ hx
  have hcs : Ql (𝓡 n) (𝓡 n) ∞ c c.source := by
    intro x hx
    have hx' : (x : Q) ∈ e.source := hx.2.1
    exact ((he.contMDiffAt (e.open_source.mem_nhds hx')).comp x
      (contMDiff_subtype_val.contMDiffAt)).contMDiffWithinAt
  have hci : Ql (𝓡 n) (𝓡 n) ∞ c.symm c.target := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff V c.symm c.target x).mp
    exact ((hei.mono (fun x hx => (hct hx).1)).congr hce) x hx
  let dc : PartialDiffeomorph (𝓡 n) (𝓡 n) V (Qb ℝ (Fin n)) ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := hcs
      contMDiffOn_invFun := hci }
  refine ⟨c, ?_, hct, ?_, hce⟩
  · rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact ⟨hp, hpΩ⟩
  · intro x
    exact ⟨dc.symm, x.property, fun _ _ => rfl⟩
private theorem plh
    (g : RiemannianMetric n Q)
    {a b : Qb ℝ (Fin n) → Q}
    {Ω : Set (Qb ℝ (Fin n))} (hΩ : IsOpen Ω) (hab : EqOn a b Ω) :
    EqOn (g.c7 a) (g.c7 b) Ω := by
  intro x hx
  have heq : a =ᶠ[𝓝 x] b := hab.eventuallyEq_of_mem (hΩ.mem_nhds hx)
  simp only [c7, heq.mfderiv_eq]
  ext v w
  exact congrArg (fun q : Q => g.inner q
    (mfderiv (𝓡 n) (𝓡 n) b x v) (mfderiv (𝓡 n) (𝓡 n) b x w)) (hab hx)
end PoincareMT.RiemannianMetric
namespace PoincareMT.adN
variable {n : ℕ} {ι : Type*}
  (U : ι → Set (Qb ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
  [∀ i, Nonempty (Piece U i)] (O : avO (fun i => Piece U i))
theorem wwQ :
    letI := atE U hU O
    ∀ [IsManifold (𝓡 n) ∞ (Quotient O.setoid)]
      {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)]
      [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
      [∀ k, IsManifold (𝓡 n) ∞ (M k)]
      (gs : ∀ k, RiemannianMetric n (M k))
      (g : RiemannianMetric n (Quotient O.setoid))
      (h : ι → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
      (_hcoeff : ∀ i, EqOn (g.c7
        (aeT U hU (O.include i))) (h i).jd (U i))
      (V : TopologicalSpace.Opens (Quotient O.setoid)) (A : ∀ k, Quotient O.setoid → M k)
      (_hA : ∀ᶠ k in atTop, IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (A k) V)
      (_hjets : ∀ z ∈ V, ∃ i, ∃ W : Set (Piece U i), IsOpen W ∧
        z ∈ O.include i '' W ∧ O.include i '' W ⊆ V ∧
        ∀ m C, IsCompact C → C ⊆ Subtype.val '' W →
          TendstoUniformlyOn
            (fun k => iteratedFDeriv ℝ m ((gs k).c7
              (aeT U hU (A k ∘ O.include i))))
            (iteratedFDeriv ℝ m (h i).jd) atTop C),
    let gV := g.atF Subtype.val
      (Poincare.auM (𝓡 n) V)
    ∃ G : ℕ → RiemannianMetric n V,
      (∀ᶠ k in atTop,
        ContMDiff (𝓡 n) (𝓡 n) ∞ (fun y : V => A k y) ∧
        ∀ (x : V) (v w : TangentSpace (𝓡 n) x),
          (G k).inner x v w = (gs k).inner (A k x)
            (mfderiv (𝓡 n) (𝓡 n) (fun y : V => A k y) x v)
            (mfderiv (𝓡 n) (𝓡 n) (fun y : V => A k y) x w)) ∧
      ∀ p : V, ∃ c : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin n)),
        p ∈ c.source ∧ IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ c.symm c.target ∧
        ∀ m C, IsCompact C → C ⊆ c.target →
          TendstoUniformlyOn
            (fun k => iteratedFDeriv ℝ m ((G k).c7 c.symm))
            (iteratedFDeriv ℝ m (gV.c7 c.symm)) atTop C := by
  let := atE U hU O
  intro _ M _ _ _ gs g h hcoeff V A hA qO
  dsimp only
  let gV := g.atF Subtype.val
    (Poincare.auM (𝓡 n) V)
  obtain ⟨G, hG⟩ := RiemannianMetric.wwD gs g V A hA
  refine ⟨G, hG, ?_⟩
  intro p
  obtain ⟨i, W, hW, hpW, _, hj⟩ := qO p p.property
  let e := a9K U hU O i
  have pli : e ∈ maximalAtlas (𝓡 n) ∞ (Quotient O.setoid) :=
    subset_maximalAtlas ⟨i, rfl⟩
  have hp : (p : Quotient O.setoid) ∈ e.source := by
    rw [g56]
    exact image_mono (subset_univ W) hpW
  have hpΩ : e p ∈ Subtype.val '' W := by
    obtain ⟨x, hx, hxp⟩ := hpW
    refine ⟨x, hx, ?_⟩
    rw [← hxp, nLU]
  have hΩ : IsOpen (Subtype.val '' W) :=
    (hU i).isOpenEmbedding_subtypeVal.isOpenMap _ hW
  obtain ⟨c, hpc, hct, hcd, hce⟩ := RiemannianMetric.wwP e
    (contMDiffOn_of_mem_maximalAtlas pli)
    (contMDiffOn_symm_of_mem_maximalAtlas pli) V p _ hΩ hp hpΩ
  refine ⟨c, hpc, hcd, ?_⟩
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target := hcd.contMDiffOn
  have u7 : aeT U hU (O.include i) = e.symm := rfl
  have hsource : ∀ᶠ k in atTop, EqOn ((G k).c7 c.symm)
      ((gs k).c7
        (aeT U hU (A k ∘ O.include i))) c.target := by
    filter_upwards [hG] with k hk
    intro x hx
    rw [RiemannianMetric.jMA
      (gs k) (G k) (fun y : V => A k y) hk.1 hk.2 c.symm
        (hcs.contMDiffAt (c.open_target.mem_nhds hx))]
    apply RiemannianMetric.plh (gs k) c.open_target _ hx
    intro y hy
    exact congrArg (A k) (hce hy)
  have abE : EqOn (gV.c7 c.symm)
      (h i).jd c.target := by
    intro x hx
    rw [RiemannianMetric.jMA g gV Subtype.val
      contMDiff_subtype_val (fun _ _ _ => rfl) c.symm
        (hcs.contMDiffAt (c.open_target.mem_nhds hx))]
    rw [RiemannianMetric.plh g c.open_target hce hx]
    exact hcoeff i (dju U hU O i ▸ (hct hx).1)
  intro m C hC hCt
  apply ((hj m C hC (fun x hx => (hct (hCt hx)).2)).congr ?_).congr_right
  · exact (Poincare.Analysis.Calculus.baA
      c.open_target abE m).symm.mono hCt
  · filter_upwards [hsource] with k hk
    exact (Poincare.Analysis.Calculus.baA
      c.open_target hk m).symm.mono hCt
end PoincareMT.adN
namespace Poincare.air.alU
open PoincareMT
variable {X : Type*} [MetricSpace X] {p : X} (hc : ap7 p) {n : ℕ}
  (hne : Nonempty (aLt p hc))
  (hcover : ∀ z : at4 p hc,
    ∃ (d : ar7 hc n) (x : d.Level), (d.aRo x).1 = z)
  {ι : Type*} (U : ι → Set (Qb ℝ (Fin (n + 1))))
  (hU : ∀ i, IsOpen (U i)) [∀ i, Nonempty (Piece U i)]
  (O : avO (fun i => Piece U i))
  (g : ι → RiemannianMetric (n + 1) (Qb ℝ (Fin (n + 1))))
  (f : Quotient O.setoid → aLt p hc)
  (hf : Topology.IsOpenEmbedding f)
  (hdist : ∀ i (x y : Piece U i), dist (f (O.include i x)) (f (O.include i y)) =
    ((g i).edist x y).toReal)
theorem wvA :
    letI := atE U hU O
    letI := RiemannianMetric.eaG U hU O g f hdist
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ∀ {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)]
      [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (M k)]
      [∀ k, IsManifold (𝓡 (n + 1)) ∞ (M k)]
      (gs : ∀ k, RiemannianMetric (n + 1) (M k))
      (V : TopologicalSpace.Opens (Quotient O.setoid)) (A : ∀ k, Quotient O.setoid → M k)
      (_hA : ∀ᶠ k in atTop,
        IsLocalDiffeomorphOn (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (A k) V)
      (_hjets : ∀ z ∈ V, ∃ i, ∃ W : Set (Piece U i), IsOpen W ∧
        z ∈ O.include i '' W ∧ O.include i '' W ⊆ V ∧
        ∀ m C, IsCompact C → C ⊆ Subtype.val '' W →
          TendstoUniformlyOn
            (fun k => iteratedFDeriv ℝ m ((gs k).c7
              (adN.aeT U hU (A k ∘ O.include i))))
            (iteratedFDeriv ℝ m (g i).jd) atTop C),
    let gQ := fTQ hc hne hcover U hU O g f hf hdist
    let gV := gQ.atF Subtype.val
      (Poincare.auM (𝓡 (n + 1)) V)
    ∃ G : ℕ → RiemannianMetric (n + 1) V,
      (∀ᶠ k in atTop,
        ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (fun y : V => A k y) ∧
        ∀ (x : V) (v w : TangentSpace (𝓡 (n + 1)) x),
          (G k).inner x v w = (gs k).inner (A k x)
            (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (fun y : V => A k y) x v)
            (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (fun y : V => A k y) x w)) ∧
      ∀ p : V, ∃ c : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin (n + 1))),
        p ∈ c.source ∧
        IsLocalDiffeomorphOn (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ c.symm c.target ∧
        (∀ m C, IsCompact C → C ⊆ c.target →
          TendstoUniformlyOn
            (fun k => iteratedFDeriv ℝ m ((G k).c7 c.symm))
            (iteratedFDeriv ℝ m (gV.c7 c.symm)) atTop C) ∧
        (∀ C, IsCompact C → C ⊆ c.target →
          TendstoUniformlyOn (fun k => (G k).c7 c.symm)
            (gV.c7 c.symm) atTop C) ∧
        (∀ C, IsCompact C → C ⊆ c.target →
          TendstoUniformlyOn (fun k => fderiv ℝ ((G k).c7 c.symm))
            (fderiv ℝ (gV.c7 c.symm)) atTop C) := by
  let := atE U hU O
  let := RiemannianMetric.eaG U hU O g f hdist
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  intro M _ _ _ gs V A hA qO
  dsimp only
  obtain ⟨G, hG, abp⟩ :=
    adN.wwQ U hU O gs
      (fTQ hc hne hcover U hU O g f hf hdist) g
      (wwc hc hne hcover U hU O g f hf hdist)
      V A hA qO
  refine ⟨G, hG, ?_⟩
  intro p
  obtain ⟨c, hpc, hcd, hj⟩ := abp p
  refine ⟨c, hpc, hcd, hj, ?_, ?_⟩
  · intro C hC hCt
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))).comp_tendstoUniformlyOn
        (hj 0 C hC hCt)
  · intro C hC hCt
    have fO := Poincare.Analysis.Calculus.dj5
      0 (hj 1 C hC hCt)
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))).comp_tendstoUniformlyOn fO
end Poincare.air.alU
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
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
  [SecondCountableTopology M] [Qr M]
  {S : akq 3 M} (G : apL S) {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
theorem zgl (k : ℕ) :
    InjOn (G.bwy L k) (L.exhaustion k) := by
  intro x hx y hy hxy
  have cQ : L.embedding k x = L.embedding k y :=
    (equivShrink M).symm.injective hxy
  have hh := (L.bCJ k).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) cQ
  exact congrArg Subtype.val hh
theorem zgm (k : ℕ) :
    IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞
      (G.bwy L k) (L.exhaustion k) := by
  intro x
  exact (L.aRj k x).comp (𝓡 3) M
    ((Poincare.Manifold.buK (𝓡 3) M).symm.isLocalDiffeomorph _)
theorem zgn
    (K : Set L.f9.carrier) (hK : Qk K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, K ⊆ L.exhaustion k ∧
      ∀ x ∈ K, ∀ v : Qh (𝓡 3) x,
        |S.metric.inner (G.bwy L k x)
          (mfderiv (𝓡 3) (𝓡 3) (G.bwy L k) x v)
          (mfderiv (𝓡 3) (𝓡 3) (G.bwy L k) x v) -
            (L.m4.metric 0).inner x v v| ≤
          ε * (L.m4.metric 0).inner x v v := by
  let W := al3.window
    (C := fun _ => afq.a4G (M := M))
    (J := fun _ => Iio (1 : ℝ)) (T := 1)
    (fun _ => G.aED.shrink) L
    (a := -1) (b := 1 / 2) (by norm_num) (by norm_num) 0
    (by intro k t ht; exact ht.2.trans (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨j, hj⟩ := W.aoZ hK
  have hmono := monotone_nat_of_le_succ L.aM9
  filter_upwards [W.gK9 hK (by norm_num : (0 : ℝ) ∈ Ioo (-1) (1 / 2)) hε,
    eventually_ge_atTop j] with k hk hjk
  have hmem : K ⊆ L.exhaustion k := fun x hx => hmono hjk (hj hx)
  refine ⟨hmem, fun x hx v => ?_⟩
  have hh := hk x hx v
  change (1 - ε) * (L.m4.metric 0).inner x v v ≤
      bX6 L.f9
        (afq.a4G (M := M))
        (G.aED.shrink.metric 0) (L.embedding k) x v v ∧
    bX6 L.f9
        (afq.a4G (M := M))
        (G.aED.shrink.metric 0) (L.embedding k) x v v ≤
      (1 + ε) * (L.m4.metric 0).inner x v v at hh
  rw [← G.qiF L k x (hmem hx) v v] at hh
  exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qr M]
  {S : akq 3 M} (G : apL S) {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
theorem dGs.qiB
    (B : G.dGs L) (K : Set L.f9.carrier)
    (hK : Qk K) :
    ∀ᶠ k in atTop, K ⊆ L.exhaustion (B.subsequence k) := by
  exact B.ahP.tendsto_atTop.eventually
    ((G.j3X L K hK).mono
      fun _ hk => hk.1)
theorem dGs.zfJ
    (B : G.dGs L) (K : Set L.f9.carrier)
    (hK : Qk K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ x ∈ K,
      |G.bDD L (B.subsequence k) x - B.potential x| ≤ δ ∧
      ∀ v : Qh (𝓡 3) x,
        |mvfderiv (𝓡 3) (G.bDD L (B.subsequence k)) x v -
          mvfderiv (𝓡 3) B.potential x v| ≤
            δ * (L.m4.metric 0).cV x v := by
  apply RiemannianMetric.sHE
    (L.m4.metric 0) B.a65 ?_ B.zfh K hK hδ
  intro A hA
  filter_upwards [B.qiB G L A hA] with k hk x hx
  exact ((G.iF0 L (B.subsequence k)).contMDiffAt
    ((L.ae9 _).mem_nhds (hk hx))).mdifferentiableAt (by simp)
variable {N : Type*} [Qa N] [CompactSpace N]
  [Qc (Qb ℝ (Fin 2)) N] [Qe (𝓡 2) ∞ N]
omit [Qe (𝓡 2) ∞ N] in
theorem dGs.qiC
    (B : G.dGs L)
    (e : N × ℝ → L.f9.carrier)
    (he : Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e) (r : ℝ) :
    ∀ᶠ k in atTop, ∀ y s, s ∈ Icc (-r) r →
      e (y, s) ∈ L.exhaustion (B.subsequence k) := by
  have hK : Qk (e '' (univ ×ˢ Icc (-r) r)) :=
    (isCompact_univ.prod isCompact_Icc).image he.continuous
  filter_upwards [B.qiB G L _ hK] with k hk y s hs
  exact hk ⟨(y, s), ⟨mem_univ _, hs⟩, rfl⟩
theorem dGs.zfK
    (B : G.dGs L) (h : RiemannianMetric 2 N)
    (e : N × ℝ → L.f9.carrier)
    (he : Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e)
    (aoS : ∀ z, B.potential (e z) = z.2)
    (d7 : ∀ (z : N × ℝ)
      (v w : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      (L.m4.metric 0).inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
        h.inner z.1 v.1 w.1 + v.2 * w.2)
    (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ y s, s ∈ Icc (-r) r →
      |G.bDD L (B.subsequence k) (e (y, s)) - s| ≤ δ ∧
      |deriv (fun t => G.bDD L (B.subsequence k) (e (y, t))) s - 1| ≤ δ ∧
      ∀ v : Qh (𝓡 2) y,
        |mvfderiv (𝓡 2)
          (fun z => G.bDD L (B.subsequence k) (e (z, s))) y v| ≤
          δ * h.cV y v := by
  let K := e '' (univ ×ˢ Icc (-r) r)
  have hK : Qk K := (isCompact_univ.prod isCompact_Icc).image he.continuous
  filter_upwards [B.zfJ G L K hK hδ,
    B.qiC G L e he r] with k hk hdomain y s hs
  have hys : e (y, s) ∈ K := ⟨(y, s), ⟨mem_univ _, hs⟩, rfl⟩
  have hf := ((G.iF0 L (B.subsequence k)).contMDiffAt
    ((L.ae9 _).mem_nhds (hdomain y s hs))).mdifferentiableAt (by simp)
  have hb := B.a65.mdifferentiable (by simp) (e (y, s))
  have he' := he.mdifferentiable (by simp) (y, s)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [aoS] using (hk (e (y, s)) hys).1
  · have zL := (hk (e (y, s)) hys).2
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (y, s) (0, 1))
    rw [← RiemannianMetric.nR6 hf he',
      ← RiemannianMetric.nR6 hb he'] at zL
    have hn : (L.m4.metric 0).cV (e (y, s))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (y, s) (0, 1)) = 1 := by
      simp only [RiemannianMetric.cV, d7, map_zero, zero_add,
        one_mul, Real.sqrt_one]
    simpa only [aoS, deriv_id'', hn, mul_one] using zL
  · intro v
    have zL := (hk (e (y, s)) hys).2
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (y, s) (v, 0))
    rw [← RiemannianMetric.nR7 hf he' v,
      ← RiemannianMetric.nR7 hb he' v] at zL
    have hn : (L.m4.metric 0).cV (e (y, s))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (y, s) (v, 0)) =
        h.cV y v := by
      simp only [RiemannianMetric.cV, d7, mul_zero, add_zero]
    have zfL : (fun z => B.potential (e (z, s))) = (fun _ : N => s) :=
      funext fun z => aoS (z, s)
    rw [zfL] at zL
    simpa [mvfderiv, hn] using zL
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
theorem pJb
    (g0 : k5) :
    ∃ adu : ℝ, 0 < adu ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ (t : ℝ) (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
      ∀ (i : Fin (F.event t hT).w6)
        (S : anL F.n5) (A eta : ℝ) (J : Set ℝ)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
          ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
        (initial : asT F t hT i A),
        atT F S A eta e initial.chart →
        ∀ hzero : (0 : ℝ) ∈ J,
          (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
            HEq (e.forward 0 hzero y) y) →
          0 < F.parameters.h t → 0 < eta → eta ≤ adu →
        ∀ x ∈ F.n5.metric.ball 0 A,
          ENNReal.ofReal (F.n5.s9.radius + 104) ≤
            F.n5.metric.edist 0 x →
          initial.chart x ∉ ((F.event t hT).caps i).carrier := by
  let Lambda := 1 + 1 / (g0.s9.radius + 5)
  have hden : 0 < g0.s9.radius + 5 := by
    linarith [g0.s9.radius_pos]
  have aA9 : 1 < Lambda := by
    dsimp only [Lambda]
    linarith [one_div_pos.mpr hden]
  have exa : 0 < Lambda := zero_lt_one.trans aA9
  have iwU : 1 < Lambda ^ 2 := by nlinarith
  let adu := (Lambda ^ 2 - 1) / (2 * Lambda ^ 2)
  have aqQ : 0 < adu := div_pos (sub_pos.mpr iwU) (by positivity)
  refine ⟨adu, aqQ, ?_⟩
  intro F z5 t hT hn i S A eta J e initial comparison hzero hbase hh jh cQ x hx acH
  have aed : 1 ≤ (1 - eta) * Lambda ^ 2 := by
    have heq : adu * (2 * Lambda ^ 2) = Lambda ^ 2 - 1 :=
      div_mul_cancel₀ _ (by positivity)
    have hmul := mul_le_mul_of_nonneg_right cQ (sq_nonneg Lambda)
    nlinarith only [heq, hmul, iwU]
  have hd := pKJ initial.A_pos e initial comparison
    hzero hbase hh jh exa aed hx
  intro hcap
  have o9 := ((F.event t hT).caps i).bTI hcap
  have hrad : F.n5.s9.radius = g0.s9.radius :=
    congrArg (fun g : k5 => g.s9.radius) z5
  have jT3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top o9
  rw [ENNReal.toReal_ofReal (mul_nonneg hh.le
    (by linarith [F.n5.s9.radius_pos])), hrad] at jT3
  have fXP := ENNReal.toReal_mono
    (F.n5.metric.edist_ne_top 0 x) acH
  rw [ENNReal.toReal_ofReal
    (by linarith [F.n5.s9.radius_pos]), hrad] at fXP
  have j4 : (F.n5.metric.edist 0 x).toReal ≤
      g0.s9.radius + 6 := by
    calc
      _ ≤ Lambda * (F.parameters.h t)⁻¹ *
          ((F.metric t).edist ((F.event t hT).caps i).tip (initial.chart x)).toReal := hd
      _ ≤ Lambda * (F.parameters.h t)⁻¹ *
          (F.parameters.h t * (g0.s9.radius + 5)) :=
        mul_le_mul_of_nonneg_left jT3 (mul_nonneg exa.le (inv_pos.mpr hh).le)
      _ = g0.s9.radius + 6 := by
        dsimp only [Lambda]
        field_simp [hh.ne', hden.ne']
        ring
  linarith only [fXP, j4]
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
theorem xEf :
    acF gamma (-v * (G.connection v).aF z)
      (oP
        (M13.ado g0.metric ((G.connection v).aF z) N.ahx)
        N.patch.coordinate) := by
  let R := (G.connection v).aF z
  have hR : 0 < R := N.ahx
  have hu : -v * R ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr N.agF.1) hR.le
  have ahL : -v * R ∈ Icc (-v * R) 0 := ⟨le_rfl, hu⟩
  have htime : v + (-v * R) / R = 0 := by
    field_simp [hR.ne']
    ring
  have z5 : G.metric 0 = g0.metric := G.base.aPW
  obtain ⟨hsmooth, B, hB, qO⟩ := N.close
  have h : acF gamma (-v * R)
      (fun p a b => R * oP (G.metric (v + (-v * R) / R))
        N.patch.coordinate p a b) :=
    ⟨hsmooth (-v * R) ahL, B, hB, qO (-v * R) ahL⟩
  change acF gamma (-v * R)
    (fun p a b => R * oP g0.metric N.patch.coordinate p a b)
  simpa only [htime, z5] using h
section fXu
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem pIQ
    (cQ : gamma ≤ 1 / 1200)
    (hdisjoint : Disjoint N.patch.carrier
      {y | g0.metric.edist 0 y ≤ ENNReal.ofReal (g0.s9.radius + 4)})
    (tO : v * (G.connection v).aF z < 1 + gamma)
    (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-gamma⁻¹) gamma⁻¹)
    (w : Qb ℝ (Fin 3)) :
    (20 / 29 : ℝ) ^ 2 * ‖w‖ ^ 2 ≤
        g0.metric.c7 (N.patch.coordinate ∘ lN.ak1 q)
          (lN.wP.symm (0, s)) w w ∧
      g0.metric.c7 (N.patch.coordinate ∘ lN.ak1 q)
          (lN.wP.symm (0, s)) w w ≤
        (51 / 50 : ℝ) ^ 2 * lN.bJw 0
          (lN.wP.symm (0, s)) w w := by
  let R := (G.connection v).aF z
  let d := v * R
  let p := lN.wP.symm (0, s)
  let B := g0.metric.c7 (N.patch.coordinate ∘ lN.ak1 q) p w w
  let C := lN.bJw (-d) p w w
  let C0 := lN.bJw 0 p w w
  have hR : 0 < R := N.ahx
  have hd : 0 ≤ d := mul_nonneg N.agF.1 hR.le
  have hu : -d ∈ Icc (-2 : ℝ) 0 := by
    constructor
    · dsimp only [d, R]
      nlinarith only [tO, cQ]
    · exact neg_nonpos.mpr hd
  obtain ⟨fkC, etb, bOY, ddB⟩ :=
    lYk N cQ hdisjoint tO
  change (99 / 100 : ℝ) < R at fkC
  change R < (81 / 40 : ℝ) at etb
  change 1 / R ≤ (101 / 100 : ℝ) at bOY
  change (1 + d) / R ≤ (101 / 100 : ℝ) at ddB
  let gR := M13.ado g0.metric R hR
  have lZ : acF gamma (-d)
      (oP gR N.patch.coordinate) := by
    simpa only [neg_mul] using xEf N
  have jG := xyl N.patch gR
    N.epsilon_pos cQ hu lZ q s hs w
  change (197 / 200 : ℝ) * ‖w‖ ^ 2 ≤ R * B at jG
  have hB : 0 ≤ B := by nlinarith [sq_nonneg ‖w‖]
  have afeS : R * B ≤ (81 / 40 : ℝ) * B :=
    mul_le_mul_of_nonneg_right etb.le hB
  constructor
  · change (20 / 29 : ℝ) ^ 2 * ‖w‖ ^ 2 ≤ B
    nlinarith [sq_nonneg ‖w‖]
  · have zL := pIA N.patch gR N.epsilon_pos
      hu lZ q s hs w
    change |R * B - C| ≤ 18 * gamma * ‖w‖ ^ 2 at zL
    have hC0 : ‖w‖ ^ 2 ≤ C0 :=
      lN.gGu (u := 0) le_rfl s w
    have xEg : 0 ≤ C0 := (sq_nonneg _).trans hC0
    have oq : C ≤ (101 / 100 : ℝ) * R * C0 := by
      have aIm : 1 ≤ (101 / 100 : ℝ) * R := (div_le_iff₀ hR).mp bOY
      have aaW : 1 + d ≤ (101 / 100 : ℝ) * R :=
        (div_le_iff₀ hR).mp ddB
      have fO := mul_le_mul_of_nonneg_right aaW
        (sq_nonneg ‖(lN.wP w).1‖)
      have hlast := mul_le_mul_of_nonneg_right aIm
        (sq_nonneg (lN.wP w).2)
      dsimp only [C, C0, p]
      simp only [lN.dEJ,
        ContinuousLinearEquiv.apply_symm_apply, norm_zero, real_inner_self_eq_norm_sq]
      norm_num
      nlinarith
    have aed : 18 * gamma * ‖w‖ ^ 2 ≤ (3 / 200 : ℝ) * C0 :=
      (mul_le_mul_of_nonneg_right (by linarith : 18 * gamma ≤ (3 / 200 : ℝ))
        (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hC0 (by norm_num))
    have afeT : (99 / 100 : ℝ) * C0 ≤ R * C0 :=
      mul_le_mul_of_nonneg_right fkC.le xEg
    have j4 := (abs_le.mp zL).2
    have abK : R * B ≤ R * ((51 / 50 : ℝ) ^ 2 * C0) := by nlinarith
    change B ≤ (51 / 50 : ℝ) ^ 2 * C0
    exact (mul_le_mul_iff_right₀ hR).mp abK
end fXu
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open M45
theorem xEU {g0 : k5}
    (P : bTO.{u} g0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ aeY : ℝ, 0 < aeY ∧ aeY ≤ 1 / 1200 ∧
      ∀ A : ℝ, 2 * (g0.s9.radius + 5) < A →
      ∃ adu : ℝ, 0 < adu ∧ adu ≤ 1 / 1000 ∧
        ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
          (S : anL F.n5), HEq S P.agW.flow →
        ∀ {C : l5.{u}} {g : RiemannianMetric 3 C.carrier}
          (N : d9 g) {origin scale : ℝ} {I : Set ℝ}
          (old : rJ F C origin scale I N.carrier),
          N.epsilon ≤ aeY →
        ∀ (u : ℝ) (hu : u ∈ I), u ∈ Ioo (-1 : ℝ) 0 →
          acF N.epsilon u (azP old N.cO u) →
        ∀ (t : ℝ) (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier]
          (i : Fin (F.event t hT).w6) (J : Set ℝ)
          (cap : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
            ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
          (initial : asT F t hT i A)
          (eta : ℝ), 0 < eta → eta ≤ adu →
          atT F S A eta cap initial.chart →
        ∀ hzero : (0 : ℝ) ∈ J,
          (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
            HEq (cap.forward 0 hzero y) y) →
        ∀ (sigma : ℝ) (oO : sigma ∈ J), sigma ≤ 1 / 2 →
        ∀ (y : (F.slice t).carrier), y ∈ ((F.event t hT).caps i).carrier →
        ∀ (x : C.carrier), x ∈ N.region (-R) R →
          (⟨t + sigma / ((F.parameters.h t)⁻¹ ^ 2), cap.forward sigma oO y⟩ :
            Σ r, (F.slice r).carrier) = ⟨origin + u / scale, old.forward u hu x⟩ → False := by
  obtain ⟨mu, hmu, xEV⟩ :=
    xDR P (theta := (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨K, hK, dE0⟩ :=
    pKs.{u} P.agW (theta := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
  let D := 4 * (g0.s9.radius + 5)
  let aeY := min (1 / 1200 : ℝ)
    (min (1 / (R + 2 + 4 * D * Real.sqrt K)) (mu / (1024 * (K + 1))))
  have hD : 0 < D := by
    have hA0 := g0.s9.radius_pos
    dsimp only [D]
    positivity
  have hdelta : 0 < aeY := by
    dsimp only [aeY]
    positivity
  refine ⟨aeY, hdelta, min_le_left _ _, ?_⟩
  intro A hA
  have agt : 0 < A := by linarith [g0.s9.radius_pos]
  obtain ⟨pKK, xEW, _hTipHalf, xEX⟩ := xEV A agt
  obtain ⟨pKL, xEY, _hScalarHalf, bau⟩ := dE0 A agt
  let adu := min (1 / 1000 : ℝ) (min pKK pKL)
  have xEZ : 0 < adu := lt_min (by norm_num) (lt_min xEW xEY)
  refine ⟨adu, xEZ, min_le_left _ _, ?_⟩
  intro F z5 S hS C g N origin scale I old cQ u hu fX2 lZ
    t hT hn i J cap initial eta jh aqQ comparison hzero hbase sigma oO
    fXL y hy x hx kS
  have auU : eta ≤ 1 / 1000 := aqQ.trans (min_le_left _ _)
  have lVI : eta ≤ pKK :=
    aqQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have xE0 : eta ≤ pKL :=
    aqQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have aEn : N.epsilon ≤ 1 / 1200 := cQ.trans (min_le_left _ _)
  have w7 : N.epsilon ≤ 1 / (R + 2 + 4 * D * Real.sqrt K) :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have asQ : N.epsilon ≤ mu / (1024 * (K + 1)) :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have czu : 2 * (F.n5.s9.radius + 5) < A :=
    z5.symm ▸ hA
  have lBX : y ∈ (F.metric t).ball ((F.event t hT).caps i).tip
      (A * F.parameters.h t) :=
    iwm hT i
      (by linarith [F.n5.s9.radius_pos]) hy
  have j4 := bau F z5 S hS t hT hn i J _ cap initial
    eta jh xE0 comparison hh sigma oO fXL y lBX
  have htip := xEX F z5 S hS t hT hn i J _ cap initial
    eta jh lVI comparison sigma oO fXL
  cases z5
  cases hS
  exact xE1 P.agW N old aEn
    u hu fX2 lZ hR hmu hK w7 asQ czu cap initial comparison
    hzero hbase hh jh auU sigma oO hy hx kS j4 htip
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
namespace PoincareMT.je
theorem xD0
    (A0 L : ℝ) (hA0 : 0 < A0) (hL : 1200 ≤ L) :
    ∃ Lambda adu aeY : ℝ,
      1 < Lambda ∧ Lambda < 1001 / 1000 ∧ 0 < adu ∧ 0 < aeY ∧
      (∀ delta : ℝ, 0 ≤ delta → delta ≤ aeY →
        Real.sqrt (1 + delta) ≤ Lambda ∧ 1 ≤ (1 - delta) * Lambda ^ 2) ∧
      (∀ eta : ℝ, eta ≤ adu → 1 ≤ (1 - eta) * Lambda ^ 2) ∧
      Lambda * (A0 + 5 + Lambda * (2 * L / 3)) <
        A0 + 4 + (20 / 29 : ℝ) * (L - 2) := by
  let sigma := 1 / (100 * (A0 + L + 10))
  have hden : 0 < 100 * (A0 + L + 10) := by positivity
  have oO : 0 < sigma := one_div_pos.mpr hden
  have gHR : sigma < 1 / 1000 := by
    dsimp only [sigma]
    apply (div_lt_iff₀ hden).mpr
    linarith only [hA0, hL]
  have aro : sigma * (A0 + L + 10) = 1 / 100 := by
    dsimp only [sigma]
    field_simp
  let Lambda := 1 + sigma
  have aA9 : 1 < Lambda := by dsimp only [Lambda]; linarith
  have gHT : Lambda < 1001 / 1000 := by
    dsimp only [Lambda]
    linarith only [gHR]
  have iwU : 1 < Lambda ^ 2 := by nlinarith only [aA9]
  have xD1 : Lambda ^ 2 ≤ 4 := by
    nlinarith only [aA9, gHT]
  have pKu : 1 + 2 * sigma ≤ Lambda ^ 2 := by
    dsimp only [Lambda]
    nlinarith only [sq_nonneg sigma]
  let adu := (Lambda ^ 2 - 1) / (2 * Lambda ^ 2)
  let aeY := sigma / 4
  have aqQ : 0 < adu := div_pos (sub_pos.mpr iwU) (by positivity)
  have aPB : 0 < aeY := div_pos oO (by norm_num)
  refine ⟨Lambda, adu, aeY, aA9, gHT, aqQ, aPB, ?_, ?_, ?_⟩
  · intro delta hdelta cQ
    change delta ≤ sigma / 4 at cQ
    have hprod : delta * Lambda ^ 2 ≤ sigma := by
      have h := mul_le_mul_of_nonneg_left xD1 hdelta
      linarith only [h, cQ]
    refine ⟨Real.sqrt_le_iff.mpr ⟨by linarith only [aA9], ?_⟩, ?_⟩
    · linarith only [cQ, pKu, oO]
    · nlinarith only [hprod, pKu, oO]
  · intro eta cQ
    have heq : adu * (2 * Lambda ^ 2) = Lambda ^ 2 - 1 :=
      div_mul_cancel₀ _ (by positivity)
    have hmul := mul_le_mul_of_nonneg_right cQ (sq_nonneg Lambda)
    nlinarith only [heq, hmul, iwU]
  · have aj7 : sigma * (A0 + 5) ≤ 2 * sigma * (A0 + 10) := by
      have h := mul_nonneg oO.le (show 0 ≤ A0 + 15 by linarith only [hA0])
      nlinarith only [h]
    have baf : (2 * sigma + sigma ^ 2) * (2 * L / 3) ≤
        2 * sigma * L := by
      have aek : sigma ^ 2 ≤ sigma := by
        nlinarith only [oO, gHR]
      have h := mul_le_mul_of_nonneg_right aek (show 0 ≤ 2 * L / 3 by linarith)
      nlinarith only [h]
    have yJ : sigma * (A0 + 5) +
        (2 * sigma + sigma ^ 2) * (2 * L / 3) ≤ 1 / 50 := by
      calc
        _ ≤ 2 * sigma * (A0 + 10) + 2 * sigma * L := add_le_add aj7 baf
        _ = 2 * (sigma * (A0 + L + 10)) := by ring
        _ = 1 / 50 := by rw [aro]; norm_num
    have hexpand : Lambda * (A0 + 5 + Lambda * (2 * L / 3)) =
        A0 + 5 + 2 * L / 3 + sigma * (A0 + 5) +
          (2 * sigma + sigma ^ 2) * (2 * L / 3) := by
      dsimp only [Lambda]
      ring
    rw [hexpand]
    linarith only [yJ, hL]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xt2
    (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {theta v : ℝ} (lX : theta < 1) (hv : v ∈ Icc 0 theta)
    (z : cZ)
    (xGo :
      ∀ N : a6W S.apM.agW.atlas
        S.apM.agW.flow v (S.aiz.beta * S.setup.epsilon / 3) z
        (Icc (-v * (S.apM.agW.flow.connection v).aF z) 0),
        Disjoint N.patch.carrier {y | S.n5.metric.edist 0 y ≤
          ENNReal.ofReal (S.n5.s9.radius + 4)} →
        v * (S.apM.agW.flow.connection v).aF z <
          1 + S.aiz.beta * S.setup.epsilon / 3 →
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
  rcases pKM S lX hv z with hcap | ach | hN
  · obtain ⟨N⟩ := hcap
    obtain ⟨A0, adu, aUR, V, hA0, aqQ, ecy, hV, hzV, transfer⟩ :=
      pKm S lX hv N
    refine ⟨A0, adu, aUR, 1, V, hA0, aqQ, ecy, zero_lt_one, hV, hzV, ?_⟩
    intro A hA eta jh auU nO _hrNext _hrLast
    refine ⟨p.Delta (Fin.last p.i), p.cna _, le_rfl, ?_⟩
    intro F O _hH prior _hadmissible _hpinch _next _overlap t hT hn i J e initial
      comparison _hzero _based hh s hs hst _hJ iJ z' hz'
    dsimp only
    intro _hbase _hlarge _hthreshold _hearlier _hage
    have z5 : F.n5 = S.n5 := by
      rw [prior.alW, hp.ayk]
      exact S.brb
    have bjw : HEq p.setup.anT S.apM.agW.flow := by
      rw [hp.ayk]
      exact S.b6Y
    have oq := (Proofs.wI.b2q O prior.alW).trans bjw
    exact transfer A hA F z5 _ oq t hT hn i J _ e initial eta jh auU
      comparison hh s hs hst.2 iJ z' hz'
  · obtain ⟨N⟩ := ach
    have he := S.setup.epsilon_pos
    have cQ : S.setup.epsilon ≤ 1 / 200 :=
      S.setup.a3g.trans (min_le_left _ _)
    have hge : S.aiz.beta * S.setup.epsilon / 3 < S.setup.epsilon := by
      nlinarith only [he, mul_lt_mul_of_pos_right S.aiz.c2q he]
    obtain ⟨A0, adu, aUR, V, hA0, aqQ, ecy, hV, hzV, transfer⟩ :=
      pKr
        S.apM.agW S.setup.C lX hv N hge (by linarith)
    refine ⟨A0, adu, aUR, 1, V, hA0, aqQ, ecy, zero_lt_one, hV, hzV, ?_⟩
    intro A hA eta jh auU nO _hrNext _hrLast
    refine ⟨p.Delta (Fin.last p.i), p.cna _, le_rfl, ?_⟩
    intro F O _hH prior _hadmissible _hpinch _next _overlap t hT hn i J e initial
      comparison _hzero _based hh s hs hst hJ iJ z' hz'
    dsimp only
    intro _hbase _hlarge _hthreshold _hearlier _hage
    have z5 : F.n5 = S.n5 := by
      rw [prior.alW, hp.ayk]
      exact S.brb
    have bjw : HEq p.setup.anT S.apM.agW.flow := by
      rw [hp.ayk]
      exact S.b6Y
    have oq := (Proofs.wI.b2q O prior.alW).trans bjw
    exact transfer A hA F z5 _ oq t hT hn i J _ e initial eta jh auU
      comparison hh s hs hst.2 hJ iJ z' hz'
  · obtain ⟨N, hdisjoint, aoM, _hscalar⟩ := hN
    exact xGo N hdisjoint aoM
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Topology ENNReal
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je
theorem xx0
    (P : alX.{u}) (S : afB.{u})
    (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
    (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
    (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
    (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
    (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
      ((history k).history.forward (zG k) (ajo k) (ajD k)))
    (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
      ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
    (sigma : ℕ → ℕ) (oO : StrictMono sigma)
    (controls : ddw
      (bJA
        (aDa F W history zG ajo
          ajD al4 alf) sigma oO) ⊤)
    {a w kappa : ℝ} (hw : 0 < w) (aaS : 0 < kappa)
    (hbase : ∀ k, a ≤ zG k)
    (bli : ∀ k, (F k).parameters.epsilon = S.setup.epsilon ∧
      (F k).parameters.C = S.setup.C)
    (z9 : ∀ᶠ k in atTop,
      cu2 (F k) (Icc (a - w) (zG k)) kappa (fun _ _ => True))
    (hbad : ∀ k, ¬ ajR (F k) (zG k)
      ((history k).history.forward (zG k) (ajo k) (ajD k))
      (F k).parameters.epsilon (F k).parameters.C) : False := by
  obtain ⟨selected⟩ := P.lVk _ ⊤ controls
  let G := xtC oO selected
  have aix (k : ℕ) : S.setup.epsilon ≤ (F k).parameters.epsilon := by
    rw [(bli k).1]
  have hnc := xx1
    P F W history zG ajo ajD al4 alf G
    hw S.setup.epsilon_pos aaS hbase aix z9
  have ae8 := xx2
    F W history zG ajo ajD al4 alf G P S aaS hnc
  obtain ⟨k, hk⟩ := ae8.exists
  apply hbad (G.subsequence k)
  simpa only [(bli (G.subsequence k)).1,
    (bli (G.subsequence k)).2] using hk
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afgp :
    Qo (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afgq :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afgr :
    Qo V := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afgs :
    NormedSpace ℝ V := ContinuousLinearMap.toNormedSpace
variable {S : aew.{u}} {H : ℝ≥0∞}
  (G : ab9 S (acV H))
private local instance afgt :
    Qa G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance afgu :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afgv :
    Qe (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
variable (j : ℕ → ℕ)
local notation "U" => (fun i : ℕ =>
  TopologicalSpace.Opens.mk (G.exhaustion.space (j i)) (G.exhaustion.ak0 (j i)))
theorem xN7
    (d K R ρ : ℕ → ℝ) (hd : ∀ i, 0 < d i) (hK : ∀ i, 0 < K i)
    (hρ : ∀ i, 0 < ρ i) (hρR : ∀ i, 2 * ρ i < R i)
    (hc : ∀ i, -H.toReal + d i / 4 ∈ acV H)
    (Φ : ∀ i, PartialDiffeomorph (𝓡 3) (𝓡 3) E (U i) ∞)
    (hsource : ∀ i, (Φ i).source = Metric.ball 0 (R i))
    (qO : ∀ i m, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      ∀ ht : -H.toReal + d i / 4 ∈ Icc (-G.exhaustion.time k) 0,
        ∀ A : bY 3 (U i) (Icc (-(H.toReal + d i / 2)) 0),
          (∀ s ∈ Icc (-(H.toReal + d i / 2)) 0, ∀ x : U i,
            |(A.connection s).iQ x| ≤ K i) →
          (∀ (x : U i) (v w : TangentSpace (𝓡 3) x),
            (A.metric (-H.toReal + d i / 4)).inner x v w =
              (G.embedding k).abL (-H.toReal + d i / 4) ht x.val
                (mfderiv (𝓡 3) (𝓡 3)
                  (Subtype.val : U i → G.limit.rS.carrier) x v)
                (mfderiv (𝓡 3) (𝓡 3)
                  (Subtype.val : U i → G.limit.rS.carrier) x w)) →
          ∀ s ∈ Ioo (-((3 * d i / 4) / 2)) 0, ∀ z ∈ Metric.closedBall 0 (ρ i),
            ‖iteratedFDeriv ℝ m (fun p : ℝ × E =>
              (A.metric (p.1 + (-H.toReal + d i / 4))).c7
                (Φ i) p.2) (s, z)‖ ≤ C)
    (A : ∀ i, ℕ → bY 3 (U i) (Icc (-(H.toReal + d i / 2)) 0))
    (eVu : ∀ i, ∀ᶠ k : ℕ in atTop,
      (∀ s ∈ Icc (-(H.toReal + d i / 2)) 0, ∀ x : U i,
        |((A i k).connection s).iQ x| ≤ K i) ∧
      ∃ ht : -H.toReal + d i / 4 ∈ Icc (-G.exhaustion.time k) 0,
        ∀ (x : U i) (v w : TangentSpace (𝓡 3) x),
          ((A i k).metric (-H.toReal + d i / 4)).inner x v w =
            (G.embedding k).abL (-H.toReal + d i / 4) ht x.val
              (mfderiv (𝓡 3) (𝓡 3)
                (Subtype.val : U i → G.limit.rS.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3)
                (Subtype.val : U i → G.limit.rS.carrier) x w)) :
    let Ω := fun i => Ioo (-((3 * d i / 4) / 2)) 0 ×ˢ Metric.ball (0 : E) (ρ i)
    let f := fun i k (p : ℝ × E) =>
      ((A i k).metric (p.1 + (-H.toReal + d i / 4))).c7 (Φ i) p.2
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ B : ℕ → ℝ × E → V,
      (∀ i, ContDiffOn ℝ ∞ (B i) (Ω i)) ∧
      (∀ i m C, IsCompact C → C ⊆ Ω i → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m (f i (σ k)))
        (iteratedFDeriv ℝ m (B i)) atTop C) ∧
      (∀ i p, p ∈ Ω i → Tendsto (fun k => f i (σ k) p) atTop (𝓝 (B i p))) ∧
      (∀ i p, p ∈ Ω i → ∀ v w, B i p v w = B i p w v) ∧
      ∀ i, ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ p ∈ Ω i, ∀ v : E,
        a * ‖v‖ ^ 2 ≤ B i p v v ∧ B i p v v ≤ b * ‖v‖ ^ 2 := by
  classical
  let Ω := fun i => Ioo (-((3 * d i / 4) / 2)) 0 ×ˢ Metric.ball (0 : E) (ρ i)
  let f := fun i k (p : ℝ × E) =>
    ((A i k).metric (p.1 + (-H.toReal + d i / 4))).c7 (Φ i) p.2
  have hsmooth : ∀ i k, ContDiffOn ℝ ∞ (f i k) (Ω i) := by
    intro i k
    have aaV : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Φ i) (Metric.ball 0 (R i)) := by
      simpa only [hsource i] using (Φ i).contMDiffOn
    apply (rH.bdY (A i k) Metric.isOpen_ball aaV).comp
      ((contDiffOn_fst.add contDiffOn_const).prodMk contDiffOn_snd)
    intro p hp
    refine ⟨⟨?_, ?_⟩, Metric.ball_subset_ball (by linarith [hρR i, hρ i]) hp.2⟩
    · linarith [hp.1.1, hd i]
    · linarith [hp.1.2, (hc i).1]
  have hbound : ∀ i C, IsCompact C → C ⊆ Ω i → ∀ m : ℕ, ∃ D : ℝ,
      ∀ᶠ k in atTop, ∀ p ∈ C, ‖iteratedFDeriv ℝ m (f i k) p‖ ≤ D := by
    intro i C _hC hCΩ m
    obtain ⟨D, _hD, htail⟩ := qO i m
    refine ⟨D, ?_⟩
    filter_upwards [htail, eVu i] with k hk hA p hp
    obtain ⟨ht, yA⟩ := hA.2
    exact hk ht (A i k) hA.1 yA p.1 (hCΩ hp).1 p.2
      (Metric.ball_subset_closedBall (hCΩ hp).2)
  obtain ⟨σ, hσ, B, hB, hconv⟩ := xtG
    (fun _ => isOpen_Ioo.prod Metric.isOpen_ball) f hsmooth hbound
  have hpoint : ∀ i p, p ∈ Ω i →
      Tendsto (fun k => f i (σ k) p) atTop (𝓝 (B i p)) := by
    intro i p hp
    have hzero := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → ℝ × E)).comp_tendstoUniformlyOn
        (hconv i 0 {p} isCompact_singleton (singleton_subset_iff.mpr hp))
    have h := hzero.tendsto_at (mem_singleton p)
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using h
  have heval (i : ℕ) (p : ℝ × E) (hp : p ∈ Ω i) (v w : E) :
      Tendsto (fun k => f i (σ k) p v w) atTop (𝓝 (B i p v w)) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.tendsto _).comp
        (hpoint i p hp))
  refine ⟨σ, hσ, B, hB, hconv, hpoint, ?_, ?_⟩
  · intro i p hp v w
    have hsymm : (fun k => f i (σ k) p v w) = fun k => f i (σ k) p w v := by
      funext k
      exact ((A i (σ k)).metric (p.1 + (-H.toReal + d i / 4))).symm _ _ _
    exact tendsto_nhds_unique (heval i p hp v w)
      (hsymm ▸ heval i p hp w v)
  · intro i
    obtain ⟨a, b, ha, hb, afR⟩ := xN8 G
      (hd i) (hK i) (hρ i) (hρR i) (hc i) (j i) (Φ i) (hsource i)
    refine ⟨a, b, ha, hb, ?_⟩
    intro p hp v
    have htail : ∀ᶠ k in atTop,
        a * ‖v‖ ^ 2 ≤ f i k p v v ∧ f i k p v v ≤ b * ‖v‖ ^ 2 := by
      filter_upwards [afR, eVu i] with k hk hA
      obtain ⟨ht, yA⟩ := hA.2
      apply hk ht (A i k) hA.1 yA p.1
        ⟨by linarith [hp.1.1, hd i], hp.1.2.le⟩ p.2
        ((Metric.closedBall_subset_closedBall (by linarith [hρ i]))
          (Metric.ball_subset_closedBall hp.2)) v
    have cfi := hσ.tendsto_atTop.eventually htail
    exact ⟨ge_of_tendsto (heval i p hp v v) (cfi.mono fun _ h => h.1),
      le_of_tendsto (heval i p hp v v) (cfi.mono fun _ h => h.2)⟩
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
private noncomputable local instance afiW :
    Qo (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afiX :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afiY :
    Qo V := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afiZ :
    NormedSpace ℝ V := ContinuousLinearMap.toNormedSpace
variable {S : aew.{u}} {H : ℝ≥0∞}
  (G : ab9 S (acV H))
private local instance afi0 :
    Qa G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance afi1 :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afi2 :
    Qe (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xPo (P : alX.{u})
    (d K : ℕ → ℝ) (hd : ∀ j, 0 < d j) (hK : ∀ j, 0 < K j)
    (hc : ∀ j, -H.toReal + d j / 4 ∈ acV H) (m : ℕ) :
    ∃ j : ℕ, closure (G.exhaustion.space m) ⊆ G.exhaustion.space j ∧
      let U : TopologicalSpace.Opens G.limit.rS.carrier :=
        ⟨G.exhaustion.space j, G.exhaustion.ak0 j⟩
      ∃ N : ℕ, ∃ q : Fin (N + 1) → closure (G.exhaustion.space m),
        ∃ R ρ : Fin (N + 1) → ℝ,
          ∃ Φ : Fin (N + 1) → PartialDiffeomorph (𝓡 3) (𝓡 3) E U ∞,
            (∀ i, 0 < ρ i ∧ 2 * ρ i < R i ∧
              (Φ i).source = Metric.ball 0 (R i) ∧ (Φ i 0).val = (q i).val) ∧
            closure (G.exhaustion.space m) ⊆
              ⋃ i, (fun z : E => (Φ i z).val) '' Metric.ball 0 (ρ i) ∧
            (∀ i z, z ∈ Metric.ball 0 (R i) →
              (Φ i z).val = (extChartAt (𝓡 3) (q i).val).symm
                ((extChartAt (𝓡 3) (q i).val) (q i).val + z)) ∧
            ∀ i order, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
              ∀ ht : -H.toReal + d j / 4 ∈ Icc (-G.exhaustion.time k) 0,
                ∀ A : bY 3 U (Icc (-(H.toReal + d j / 2)) 0),
                  (∀ s ∈ Icc (-(H.toReal + d j / 2)) 0, ∀ x : U,
                    |(A.connection s).iQ x| ≤ K j) →
                  (∀ (x : U) (v w : TangentSpace (𝓡 3) x),
                    (A.metric (-H.toReal + d j / 4)).inner x v w =
                      (G.embedding k).abL (-H.toReal + d j / 4) ht x.val
                        (mfderiv (𝓡 3) (𝓡 3)
                          (Subtype.val : U → G.limit.rS.carrier) x v)
                        (mfderiv (𝓡 3) (𝓡 3)
                          (Subtype.val : U → G.limit.rS.carrier) x w)) →
                  ∀ s ∈ Ioo (-((3 * d j / 4) / 2)) 0,
                    ∀ z ∈ Metric.closedBall 0 (ρ i),
                      ‖iteratedFDeriv ℝ order (fun p : ℝ × E =>
                        (A.metric (p.1 + (-H.toReal + d j / 4))).c7
                          (Φ i) p.2) (s, z)‖ ≤ C := by
  classical
  obtain ⟨j, hj⟩ := G.aoZ (G.exhaustion.fYF m)
  let U : TopologicalSpace.Opens G.limit.rS.carrier :=
    ⟨G.exhaustion.space j, G.exhaustion.ak0 j⟩
  let Good := fun (q : closure (G.exhaustion.space m)) (R ρ : ℝ)
      (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E U ∞) =>
    (∀ z ∈ Metric.ball 0 R, (Φ z).val = (extChartAt (𝓡 3) q.val).symm
      ((extChartAt (𝓡 3) q.val) q.val + z)) ∧
    ∀ order, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      ∀ ht : -H.toReal + d j / 4 ∈ Icc (-G.exhaustion.time k) 0,
        ∀ A : bY 3 U (Icc (-(H.toReal + d j / 2)) 0),
          (∀ s ∈ Icc (-(H.toReal + d j / 2)) 0, ∀ x : U,
            |(A.connection s).iQ x| ≤ K j) →
          (∀ (x : U) (v w : TangentSpace (𝓡 3) x),
            (A.metric (-H.toReal + d j / 4)).inner x v w =
              (G.embedding k).abL (-H.toReal + d j / 4) ht x.val
                (mfderiv (𝓡 3) (𝓡 3)
                  (Subtype.val : U → G.limit.rS.carrier) x v)
                (mfderiv (𝓡 3) (𝓡 3)
                  (Subtype.val : U → G.limit.rS.carrier) x w)) →
          ∀ s ∈ Ioo (-((3 * d j / 4) / 2)) 0, ∀ z ∈ Metric.closedBall 0 ρ,
            ‖iteratedFDeriv ℝ order (fun p : ℝ × E =>
              (A.metric (p.1 + (-H.toReal + d j / 4))).c7 Φ p.2)
                (s, z)‖ ≤ C
  have abp : ∀ q : closure (G.exhaustion.space m),
      ∃ R ρ : ℝ, 0 < ρ ∧ 2 * ρ < R ∧
        ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E U ∞,
          Φ.source = Metric.ball 0 R ∧ (Φ 0).val = q.val ∧ Good q R ρ Φ := by
    intro q
    obtain ⟨_ht, _hclock, R, ρ, hρ, hρR, Φ, hsource, hzero, hmap, qO⟩ :=
      xPk G P (hd j) (hK j) (hc j) j q.val
        (hj q.property)
    exact ⟨R, ρ, hρ, hρR, Φ, hsource, congrArg Subtype.val hzero, hmap, qO⟩
  obtain ⟨N, q, R, ρ, Φ, z4, hcover⟩ := xOh U
    (G.exhaustion.fYF m)
    ⟨G.limit.base, subset_closure (G.exhaustion.aKG m)⟩ Good abp
  refine ⟨j, hj, N, q, R, ρ, Φ, ?_, hcover, ?_, ?_⟩
  · intro i
    exact ⟨(z4 i).1, (z4 i).2.1, (z4 i).2.2.1, (z4 i).2.2.2.1⟩
  · intro i
    exact (z4 i).2.2.2.2.1
  · intro i
    exact (z4 i).2.2.2.2.2
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.je
open Proofs.wI
theorem pLH
    (P : aBn.{u}) (P44 : aqZ.{u})
    (S : afB.{u}) (p : afC S.constants)
    (hp : S.avL p) {B c nO cutoff iw6 : ℝ}
    (hB : 1 ≤ B) (baZ : bcJ S ≤ B) (hc : 0 < c)
    (aqL : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i))
    (aix : cutoff ≤ bwj p.setup.epsilon c nO)
    (aOs : iw6 ≤ wO (p.i - 1) / 2)
    (uniform : bvJ.{u} 3 (wO (p.i + 1))
      (aPZ p / (4 * p.setup.epsilon))
      (p.kappa (Fin.last p.i) * bJB B (p.r (Fin.last p.i)) ^ 3 / 8))
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O)
    {T r : ℝ} {hT : 0 < T} {hTF : T ∈ F.vO} {x : (F.slice T).carrier}
    (H : cJ5 T hT hTF x r) (hTO : T ∈ abg O)
    (bT7 : wO p.i ≤ T) (hr : 0 < r) (c2t : r ≤ p.setup.epsilon)
    (bnb : blj H.e9.geometry.toacL T
      (wO (p.i - 1))
      ((H.e9.geometry.ag2 T).identification H.center).val)
    (avZ : bnb.barrier = aPZ p)
    {a b : ℝ} (hb : b ∈ Icc (-T) 0) (ha : a ∈ Icc b 0)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hU : (U : Set (F.slice T).carrier) = connectedComponent x)
    (hcompact : Qk (U : Set (F.slice T).carrier))
    (hconnected : IsConnected (U : Set (F.slice T).carrier))
    (e : rJ F (F.slice T) T 1 (Icc b 0) U)
    (agZ : ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y)
    (ahL : T + b / 1 = 0 ∨ ∃ bd8 : T + b / 1 ∈ F.lG,
      ∀ [Nonempty (F.slice (T + b / 1)).carrier],
        ∃ i : Fin (F.event (T + b / 1) bd8).w6,
          (e.forward b ⟨le_rfl, hb.2⟩ '' (U : Set (F.slice T).carrier) ∩
            ((F.event (T + b / 1) bd8).caps i).carrier).Nonempty)
    (ece : a = b ∨ ∀ z : U,
      ¬ auT F (T + a / 1) (e.forward a ha z.val))
    (beh : wO p.i - iw6 / 2 < T + a / 1)
    (xIj : ∀ (s : ℝ) (hs : s ∈ F.lG) [Nonempty (F.slice s).carrier],
      s ∈ abg O → wO (p.i - 1) ≤ s →
      ∀ i : Fin (F.event s hs).w6, ∀ y ∈ ((F.event s hs).caps i).carrier,
        c / (2 * (F.parameters.h s) ^ 2) ≤ (F.connection s).aF y) :
    ENNReal.ofReal ((uniform.kappa / 8) * r ^ 3) ≤
      m7 (F.metric T) ((F.metric T).ball x r) := by
  have aa9 : Icc (wO (p.i - 1)) T ⊆
      H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    intro s hs
    exact ⟨(by linarith [hs.1, bro (p.i - 1)]), hs.2⟩
  obtain ⟨region⟩ := xIk P.m12 P.m14
    H.e9.geometry.toacL
    ((H.e9.geometry.ag2 T).identification H.center)
    bnb aa9
  have bo9 : T ≤ wO (p.i + 1) := hTO.2.le.trans inputs.b62.2
  obtain ⟨endpoint, path, hmin, tO, tau, c2V, aby, nW⟩ :=
    xIl P p inputs.amQ H bT7 bo9 bnb region
  have iw7 : p.setup.epsilon ^ 2 ≤ tau :=
    (le_max_left _ _).trans c2V.1
  have kB : tau ∈ Ioc 0 (T - wO (p.i - 1)) := by
    refine ⟨(sq_pos_of_pos p.setup.epsilon_pos).trans_le iw7, ?_⟩
    linarith [c2V.2, sq_nonneg p.setup.epsilon]
  have fX9 : 0 ≤ T - tau := by
    linarith [c2V.2, sq_nonneg p.setup.epsilon, bro (p.i - 1)]
  have aeP : T - tau < T + a / 1 :=
    xIm p aby aOs beh
  have cRB := xIn P.m04 inputs.a6U
    H hTO hb ha U hU hcompact hconnected e agZ ahL ece path kB fX9 aeP
  have xIo : T - tau < wO p.i := by
    linarith [bro (p.i - 1)]
  obtain ⟨xIp, xIq, xIr, xIs, A, hA, hne, z9, arf⟩ :=
    xIt P P44 S p hp hB baZ hc aqL akr aix inputs
      H hTO.2.le path hmin tO c2V xIo nW cRB xIj
  exact xIu P p uniform H hr c2t bnb avZ region
    xIp xIq xIr xIs A hA hne z9 (fun q hq => by
      obtain ⟨comparison, mK⟩ := arf q hq
      exact ⟨comparison, mK.le⟩)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter Metric TopologicalSpace Poincare.Gluing Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology NNReal
universe u v
namespace PoincareMT.je
open adN
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
def lWs
    {P : ℕ → Type*} {X : Type*} [∀ n, Qa (P n)] [Qa X]
    [∀ n, Qc E (P n)] [Qc E X]
    [∀ n, Qe (𝓡 3) ∞ (P n)] [Qe (𝓡 3) ∞ X]
    (tau : ℕ → ℝ) (G : ∀ n, bY 3 (P n) (Icc (-tau n) 0))
    (q : ∀ n, P n → X) (gX : RiemannianMetric 3 X)
    (K : ℕ → Set X) (hK : ∀ m, IsOpen (K m)) : Prop :=
  let domains : ℕ → Opens X := fun m => ⟨K m, hK m⟩
  ∃ (s : ℕ → Finset ℕ) (delta : ℕ → ℝ),
    (∀ m, (s m).Nonempty) ∧
    (∀ m, closure (K m) ⊆ ⋃ n ∈ s m, range (q n)) ∧
    (∀ m, 0 < delta m) ∧ (∀ m n, n ∈ s m → delta m < tau n) ∧
    ∃ F : ∀ m, bY 3 (domains m) (Icc (-delta m) 0),
      (∀ m (y : domains m) (v w : Qh (𝓡 3) y),
        ((F m).metric 0).inner y v w = gX.inner y.val v w) ∧
      (∀ m t, t ∈ Icc (-delta m) 0 → ∀ n, t ∈ Icc (-tau n) 0 →
        ∀ (x : P n) (hx : q n x ∈ domains m) (v w : Qh (𝓡 3) x),
          ((G n).metric t).inner x v w = ((F m).metric t).inner ⟨q n x, hx⟩
            (mfderiv (𝓡 3) (𝓡 3) (q n) x v)
            (mfderiv (𝓡 3) (𝓡 3) (q n) x w)) ∧
      (∀ m l t, t ∈ Icc (-delta m) 0 → t ∈ Icc (-delta l) 0 →
        ∀ (y : X) (hym : y ∈ domains m) (hyl : y ∈ domains l) (v w : E),
          ((F m).metric t).inner ⟨y, hym⟩ v w = ((F l).metric t).inner ⟨y, hyl⟩ v w) ∧
      (∀ x y z : X, ∃ m, x ∈ domains m ∧ y ∈ domains m ∧ z ∈ domains m) ∧
      (∀ m t, t ∈ Icc (-delta m) 0 → ∀ y,
        ((F m).connection t).aaO y) ∧
      ∀ D : aO gX, ∀ x, D.aaO x
section xsS
variable (U : ℕ → Opens E) [∀ n, Nonempty (U n)]
local notation "Uset" => (fun n => (U n : Set E))
local notation "hU" => (fun n => TopologicalSpace.Opens.isOpen (U n))
noncomputable local instance afdX (n : ℕ) : Qc E (U n) :=
  (U n).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
noncomputable local instance afdY (n : ℕ) : Qe (𝓡 3) ∞ (U n) :=
  (U n).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton
local instance afdZ : ∀ n, LocallyCompactSpace (Piece Uset n) :=
  fun n => (U n).isOpen.locallyCompactSpace
local instance afd0 : ∀ n, LocallyCompactSpace (U n) :=
  fun n => (U n).isOpen.locallyCompactSpace
variable
    {M : ℕ → Type v} [∀ k, MetricSpace (M k)] [∀ k, Qc E (M k)]
    [∀ k, Qe (𝓡 3) ∞ (M k)]
    (maps : ∀ k n, U n → M k)
    (D : ∀ n n', C(U n × U n', ℝ))
    {sigma : ℕ → ℕ} (oO : StrictMono sigma)
    (hD : ∀ n n' x y,
      Tendsto (fun k => dist (maps (sigma k) n x) (maps (sigma k) n' y)) atTop
        (𝓝 (D n n' (x, y))))
    (Lip : ℕ → ℝ≥0) (he : ∀ k n, LipschitzWith (Lip n) (maps k n))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (jG : ∀ k n x y, c n * dist x y ≤ dist (maps k n x) (maps k n y))
    (hopen : ∀ k n, Topology.IsOpenEmbedding (maps k n))
    (hconn : ∀ k (x : M k) r, IsPreconnected (ball x r))
    (hsmooth : ∀ k n, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (maps k n))
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants)
    (stage : ℕ → ℕ) (tau R L eta : ℕ → ℝ) (kB : ∀ n, 0 < tau n)
    (hUR : ∀ n, (U n : Set E) ⊆ ball 0 (R n))
    (raw : ℕ → kW.{u}) (base Q nO : ℕ → ℝ)
    (obs : ∀ n (a : {k : ℕ // stage n ≤ k}), adG (raw a.val))
    (W : ∀ n (a : {k : ℕ // stage n ≤ k}), al9 (raw a.val))
    (H : ∀ n a, apc (W n a))
    (C0 : ∀ n, {k : ℕ // stage n ≤ k} → l5.{u})
    (source : ∀ n a, Opens (C0 n a).carrier)
    (cyl : ∀ n a, abI (H n a).generalized (C0 n a)
      (base a.val) (Q a.val) (Icc (-tau n) 0) (source n a))
    (F : ∀ n a, bY 3 (source n a) (Icc (-tau n) 0))
    (C : ∀ n a, bm7 ((F n a).metric 0) (R n))
    (aMv : ∀ n, ∀ᶠ a in Filter.comap
        (Subtype.val : {k : ℕ // stage n ≤ k} → ℕ) atTop,
      cCj S B p (obs n a) (H n a) (source n a) (cyl n a) (F n a)
        (L := L n) (eta := eta n) (nO := nO a.val) (C n a))
    (d7 : ∀ n a s (hs : s ∈ Icc (-tau n) 0) (x : source n a),
      ∀ v w : Qh (𝓡 3) x,
        ((F n a).metric s).inner x v w = (cyl n a).abL s hs x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : source n a → (C0 n a).carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : source n a → (C0 n a).carrier) x w))
    (physical : ∀ k, M k → ((raw k).slice (base k + 0 / Q k)).carrier)
    (yP : ∀ n a
        (ha : cCj S B p (obs n a) (H n a) (source n a)
          (cyl n a) (F n a) (L := L n) (eta := eta n) (nO := nO a.val) (C n a))
        (x : U n),
      physical a.val (maps a.val n x) =
        (H n a).history.forward (base a.val + 0 / Q a.val)
          (ha.htime 0 ⟨neg_nonpos.mpr (kB n).le, le_rfl⟩)
          ((cyl n a).forward 0 ⟨neg_nonpos.mpr (kB n).le, le_rfl⟩
            ((C n a).chart x.val).val))
    (f0 : ℕ → ℕ → E → V)
include oO hD he hc jG hopen hconn hsmooth kB hUR aMv d7 yP in
theorem xsT
    (i j : ℕ) {s : ℝ} (hsi : s ∈ Icc (-(tau i / 4)) 0)
    (hsj : s ∈ Icc (-(tau j / 4)) 0) :
    ∀ x ∈ Subtype.val '' overlap (fun n n' => D n n') i j,
      ∀ᶠ k in atTop, ∀ v w,
        let T := azr Uset hU
          (fun y => Function.invFun (maps (sigma k) j) (maps (sigma k) i y))
        brn (stage j) (fun a => (source j a : Type u))
          (F j) (C j) (f0 j) (sigma k) (s, T x) (fderiv ℝ T x v) (fderiv ℝ T x w) =
        brn (stage i) (fun a => (source i a : Type u))
          (F i) (C i) (f0 i) (sigma k) (s, x) v w := by
  have adX (n : ℕ) : ∀ᶠ k in atTop,
      stage n ≤ sigma k ∧ ∀ a : {l : ℕ // stage n ≤ l}, a.val = sigma k →
        cCj S B p (obs n a) (H n a) (source n a)
          (cyl n a) (F n a) (L := L n) (eta := eta n) (nO := nO a.val) (C n a) := by
    filter_upwards [oO.tendsto_atTop.eventually (eventually_ge_atTop (stage n)),
      oO.tendsto_atTop.eventually (Filter.eventually_comap.mp (aMv n))]
      with k hk hg
    exact ⟨hk, hg⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((adX i).and (adX j))
  let ai := fun k => (⟨sigma (k + N), (hN (k + N) (Nat.le_add_left N k)).1.1⟩ :
    {l : ℕ // stage i ≤ l})
  let aj := fun k => (⟨sigma (k + N), (hN (k + N) (Nat.le_add_left N k)).2.1⟩ :
    {l : ℕ // stage j ≤ l})
  have hgi (k : ℕ) := (hN (k + N) (Nat.le_add_left N k)).1.2 (ai k) rfl
  have hgj (k : ℕ) := (hN (k + N) (Nat.le_add_left N k)).2.2 (aj k) rfl
  let ei := fun k => cu4 (H i (ai k))
    (source i (ai k)) (hgi k).htime (cyl i (ai k))
  let ej := fun k => cu4 (H j (aj k))
    (source j (aj k)) (hgj k).htime (cyl j (aj k))
  have hmi (k : ℕ) := gHt
    (H i (ai k)) (source i (ai k)) (hgi k).htime (cyl i (ai k))
  have hmj (k : ℕ) := gHt
    (H j (aj k)) (source j (aj k)) (hgj k).htime (cyl j (aj k))
  have hsi' : s ∈ Icc (-tau i) 0 := ⟨by linarith [kB i, hsi.1], hsi.2⟩
  have hsj' : s ∈ Icc (-tau j) 0 := ⟨by linarith [kB j, hsj.1], hsj.2⟩
  have htail := xsU Uset hU
    (fun k n => maps (sigma (k + N)) n) D
    (fun n n' x y => (hD n n' x y).comp (tendsto_add_atTop_nat N))
    Lip (fun k => he (sigma (k + N))) c hc
    (fun k => jG (sigma (k + N))) (fun k => hopen (sigma (k + N)))
    (fun k => hconn (sigma (k + N))) (fun k => hsmooth (sigma (k + N))) i j
    (fun k => raw (sigma (k + N))) (fun k => base (sigma (k + N)))
    (fun k => Q (sigma (k + N))) (fun k => C0 i (ai k)) (fun k => C0 j (aj k))
    (fun k => source i (ai k)) (fun k => source j (aj k)) (kB i) (kB j)
    hsi' hsj' ei ej (fun k => (F i (ai k)).metric s) (fun k => (F j (aj k)).metric s)
    (fun k x v w => (d7 i (ai k) s hsi' x v w).trans
      ((hmi k).2 s hsi' x.val x.property _ _).symm)
    (fun k x v w => (d7 j (aj k) s hsj' x v w).trans
      ((hmj k).2 s hsj' x.val x.property _ _).symm)
    (fun k => (C i (ai k)).chart) (fun k => (C j (aj k)).chart)
    (fun k => (C i (ai k)).smooth.mono (hUR i))
    (fun k => (C j (aj k)).smooth.mono (hUR j))
    (fun k => physical (sigma (k + N)))
    (fun k x => (yP i (ai k) (hgi k) x).trans
      (congrFun ((hmi k).1 0 ⟨neg_nonpos.mpr (kB i).le, le_rfl⟩)
        ((C i (ai k)).chart x.val)).symm)
    (fun k x => (yP j (aj k) (hgj k) x).trans
      (congrFun ((hmj k).1 0 ⟨neg_nonpos.mpr (kB j).le, le_rfl⟩)
        ((C j (aj k)).chart x.val)).symm)
    (fun k x => brn (stage i)
      (fun a => (source i a : Type u)) (F i) (C i) (f0 i) (sigma (k + N)) (s, x))
    (fun k x => brn (stage j)
      (fun a => (source j a : Type u)) (F j) (C j) (f0 j) (sigma (k + N)) (s, x))
    (fun k x _ => congrFun (ew3 (stage i)
      (fun a => (source i a : Type u)) (F i) (C i) (f0 i) (ai k).property) (s, x))
    (fun k x _ => congrFun (ew3 (stage j)
      (fun a => (source j a : Type u)) (F j) (C j) (f0 j) (aj k).property) (s, x))
  intro x hx
  rw [← Filter.map_add_atTop_eq_nat N]
  exact htail x hx
local notation "O" => a7W hD Lip (fun k => he (sigma k)) c hc
  (fun k => jG (sigma k)) (fun k => hopen (sigma k)) (fun k => hconn (sigma k))
include oO hD he hc jG hopen hconn hsmooth kB hUR aMv d7 yP in
theorem xrC
    (P : aBn.{u})
    (rho : ℕ → ℝ) (jD : ∀ n, 0 < rho n)
    (bCl : ∀ n, (U n : Set E) = ball 0 (rho n / 2))
    (atx : ∀ n, 2 * rho n < R n)
    (cQ : ∀ n s, |s| ≤ 2 * rho n →
      ((13 * max (4 * L n / 3) 1) * s ^ 2) *
        Real.exp (max 1 ((13 * max (4 * L n / 3) 1) * s ^ 2)) ≤ 3)
    (g : ∀ k, RiemannianMetric 3 (M k))
    (aar : ∀ n k, EqOn (f0 n k)
      ((g k).c7 (aeT Uset hU (maps k n))) (U n))
    (yA : ∀ n a, EqOn (f0 n a.val)
      (((F n a).metric 0).c7 (C n a).chart) (U n))
    (hQ : Tendsto Q atTop atTop)
    (B0 : ℕ → E → V) (aG6 : ℕ → ℝ × E → V)
    (hB0 : ∀ n, ContDiffOn ℝ ∞ (B0 n) (U n))
    (aec : ∀ n, ContDiffOn ℝ ∞ (aG6 n) (Ioo (-(tau n / 2)) 0 ×ˢ (U n : Set E)))
    (hzero : ∀ n K, IsCompact K → K ⊆ U n → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ 0 (f0 n (sigma k))) (iteratedFDeriv ℝ 0 (B0 n)) atTop K)
    (abH : ∀ n m K, IsCompact K → K ⊆ Ioo (-(tau n / 2)) 0 ×ˢ (U n : Set E) →
      TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m
        (brn (stage n) (fun a => (source n a : Type u))
          (F n) (C n) (f0 n) (sigma k))) (iteratedFDeriv ℝ m (aG6 n)) atTop K)
    (G : ∀ n, bY 3 (U n) (Icc (-(tau n / 4)) 0))
    (hcoeff : ∀ n t, t ∈ Icc (-(tau n / 4)) 0 → ∀ (x : U n) v w,
      ((G n).metric t).inner x v w =
        (if t < 0 then aG6 n (t, x) else B0 n x) v w)
    (hO : buN Uset hU O) :
    letI := atE Uset hU O
    letI := aQU Uset hU O hO
    ∀ (gX : RiemannianMetric 3 (Quotient (O).setoid))
    (_hzeroMetric : ∀ n (x : U n) v w,
      B0 n x v w = gX.inner ((O).include n x)
        (mfderiv (𝓡 3) (𝓡 3) ((O).include n) x v)
        (mfderiv (𝓡 3) (𝓡 3) ((O).include n) x w))
    (K : ℕ → Set (Quotient (O).setoid)) (hK : ∀ m, IsOpen (K m))
    (_hconnected : ∀ m, IsConnected (K m))
    (_hcompact : ∀ m, IsCompact (closure (K m)))
    (_hnested : ∀ m, closure (K m) ⊆ K (m + 1))
    (_hexhaust : (⋃ m, K m) = univ),
    lWs (fun n => tau n / 4) G (O).include gX K hK := by
  let := atE Uset hU O
  let := aQU Uset hU O hO
  intro gX xsV K hK hconnected hcompact aF5 aJ2
  let neg := fun n => brn (stage n)
    (fun a => (source n a : Type u)) (F n) (C n) (f0 n)
  let coeff := fun n (z : ℝ × E) => if z.1 < 0 then aG6 n z else B0 n z.2
  have lWP (n : ℕ) : ∀ a, EqOn (f0 n a.val)
      (((F n a).metric 0).c7 (C n a).chart) (ball 0 (rho n / 2)) := by
    simpa only [← bCl n] using yA n
  have lWQ (n : ℕ) (x : E) (hx : x ∈ U n) :
      Tendsto (fun k => f0 n (sigma k) x) atTop (𝓝 (B0 n x)) := by
    have h := (hzero n {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
      (mem_singleton x)
    have heval := ((ContinuousMultilinearMap.uniformContinuous_eval_const
      (𝕜 := ℝ) (0 : Fin 0 → E)).continuous.tendsto _).comp h
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using heval
  have hclosed (n : ℕ) :
      ContDiffOn ℝ ∞ (coeff n) (Icc (-(tau n / 4)) 0 ×ˢ (U n : Set E)) ∧
        ∀ m K, IsCompact K → K ⊆ Ioo (-(tau n / 4)) 0 ×ˢ (U n : Set E) →
          TendstoUniformlyOn (fun k => iteratedFDeriv ℝ m (neg n (sigma k)))
            (iteratedFDeriv ℝ m (coeff n)) atTop K := by
    have h := pF7 (stage n) S B p P
      (kB n) (jD n) (atx n) (cQ n) (fun a => raw a.val)
      (obs n) (W n) (H n) (C0 n) (fun a => base a.val) (fun a => Q a.val)
      (fun a => nO a.val) (source n) (cyl n) (F n) (C n) (aMv n)
      (f0 n) (lWP n) oO (B0 n) (aG6 n)
      (by simpa only [← bCl n] using hB0 n)
      (by simpa only [← bCl n] using aec n)
      (by
        intro x hx
        have hxU : x ∈ (U n : Set E) := (bCl n).symm ▸ hx
        exact lWQ n x hxU)
      (by simpa only [← bCl n] using abH n)
    exact ⟨by simpa only [← bCl n] using h.1,
      by simpa only [← bCl n] using h.2.2⟩
  have qO : ∀ n, ax4 (U n)
      (fun k => (g (sigma k)).c7
        (aeT Uset hU (maps (sigma k) n))) := by
    intro n Z _hZ hZU m
    obtain ⟨d, _hd, hbound⟩ := (ivp (stage n) S B p P
      (kB n) (jD n) (atx n) (cQ n) (fun a => raw a.val)
      (obs n) (W n) (H n) (C0 n) (fun a => base a.val) (fun a => Q a.val)
      (fun a => nO a.val) (source n) (cyl n) (F n) (C n) (aMv n)
      (f0 n) (lWP n)).1 m
    refine ⟨d, ?_⟩
    filter_upwards [oO.tendsto_atTop.eventually hbound] with k hk x hx
    rw [← pGv U (aar n (sigma k)) m (hZU hx)]
    exact hk x ((bCl n) ▸ hZU hx)
  have aBS : ∀ n Z, IsCompact Z → Z ⊆ U n →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ Z, ∀ v,
        a * ‖v‖ ^ 2 ≤ (g (sigma k)).c7
          (aeT Uset hU (maps (sigma k) n)) x v v := by
    intro n Z _hZ hZU
    have hbound := (jTi (stage n) S B p P
      (kB n) (jD n) (atx n) (cQ n) (fun a => raw a.val)
      (obs n) (W n) (H n) (C0 n) (fun a => base a.val) (fun a => Q a.val)
      (fun a => nO a.val) (source n) (cyl n) (F n) (C n) (aMv n)
      (f0 n) (lWP n)).1
    refine ⟨eci (13 * max (4 * L n / 3) 1) (tau n),
      gHv _ _, ?_⟩
    filter_upwards [oO.tendsto_atTop.eventually hbound] with k hk x hx v
    have hb := hk 0 ⟨neg_nonpos.mpr (kB n).le, le_rfl⟩ x ((bCl n) ▸ hZU hx) v
    have hz := jTn (stage n) (fun a => (source n a : Type u))
      (F n) (C n) (U n) (f0 n) (yA n) (sigma k) (hZU hx)
    dsimp only at hz
    rw [hz, aar n (sigma k) (hZU hx)] at hb
    exact hb
  have hconv (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-(tau n / 4)) 0) :
      TendstoLocallyUniformlyOn (fun k x => neg n (sigma k) (t, x))
        (fun x => coeff n (t, x)) atTop (U n) :=
    xsB (stage n)
      (fun a => (source n a : Type u)) (kB n) (F n) (C n) (U n)
      (f0 n) (yA n) sigma (B0 n) (aG6 n) (hzero n) (abH n 0) ht
  have afe (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-(tau n / 4)) 0) :
      ContinuousOn (fun x => coeff n (t, x)) (U n) :=
    (hclosed n).1.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht, hx⟩)
  have hsource := xsT U maps D oO hD
    Lip he c hc jG hopen hconn hsmooth S B p stage tau R L eta kB hUR
    raw base Q nO obs W H C0 source cyl F C aMv d7 physical yP f0
  have hinv := xsW U
    (fun k => maps (sigma k)) D hD Lip (fun k => he (sigma k)) c hc
    (fun k => jG (sigma k)) (fun k => hopen (sigma k))
    (fun k => hconn (sigma k)) (fun k => hsmooth (sigma k))
    (fun k => g (sigma k)) qO aBS hO (fun n => tau n / 4) G
    (fun n k => neg n (sigma k)) coeff hcoeff hconv afe
    (fun i j _ hti htj => hsource i j hti htj)
  have hop (n : ℕ) : ∀ t ∈ Icc (-(tau n / 4)) 0, ∀ x,
      ((G n).connection t).aaO x := by
    apply xsX U n (stage n) S B p P (kB n) (hUR n)
      (fun a => raw a.val) (obs n) (W n) (H n) (C0 n) (fun a => base a.val)
      (fun a => Q a.val) (fun a => nO a.val) (source n) (cyl n) (F n) (C n)
      (aMv n) (d7 n) ?_ (f0 n) oO (coeff n) (G n) (hcoeff n) (hclosed n).2
    exact hQ.comp Filter.tendsto_comap
  have hq : ∀ n, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ((O).include n) :=
    fun n => cxX Uset hU O hO n
  have hcover : ∀ y, ∃ n x, (O).include n x = y := by
    intro y
    have hy : y ∈ ⋃ n, range ((O).include n) := by rw [(O).jTp]; trivial
    obtain ⟨n, x, hx⟩ := mem_iUnion.mp hy
    exact ⟨n, x, hx⟩
  have hterm : ∀ n (x : U n) (v w : TangentSpace (𝓡 3) x),
      ((G n).metric 0).inner x v w = gX.inner ((O).include n x)
        (mfderiv (𝓡 3) (𝓡 3) ((O).include n) x v)
        (mfderiv (𝓡 3) (𝓡 3) ((O).include n) x w) := by
    intro n x v w
    rw [hcoeff n 0 ⟨by linarith [kB n], le_rfl⟩, if_neg (lt_irrefl 0)]
    exact xsV n x v w
  obtain ⟨s, delta, hsne, hs, hdelta, htime, flows, jGB, lC, lV, a4A⟩ :=
    xsb (fun n => tau n / 4)
      (fun n => div_pos (kB n) (by norm_num)) G (O).include hq hcover hinv gX hterm
      K hK hconnected hcompact aF5 aJ2
  let domains : ℕ → Opens (Quotient (O).setoid) := fun m => ⟨K m, hK m⟩
  have hlocal : ∀ m t, t ∈ Icc (-delta m) 0 → ∀ x,
      ((flows m).connection t).aaO x := by
    intro m
    apply pGg (fun n => tau n / 4) G (O).include hq
      (domains m) (s m) ?_ (htime m) (flows m) (lC m) hop
    intro y hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hs m (subset_closure hy))
    obtain ⟨hns, x, hx⟩ := mem_iUnion.mp hn
    exact ⟨n, hns, x, hx⟩
  refine ⟨s, delta, hsne, hs, hdelta, htime, flows, jGB, lC, lV,
    a4A, hlocal, ?_⟩
  intro DX
  apply pF5 DX domains delta hdelta flows
    jGB hlocal
  intro y
  obtain ⟨m, hy, _, _⟩ := a4A y y y
  exact ⟨m, hy⟩
end xsS
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem pWM
    (N : d9 g) (D : aO g) (hε : N.epsilon ≤ 1 / 200)
    {x : M} (hx : x ∈ closure N.carrier) :
    |N.scale ^ 2 * D.aF x - 1| ≤ 1 / 3 := by
  exact le_on_closure
    (fun y hy => (N.iAH D hε hy).le)
    (((continuous_const.mul D.ayr).sub continuous_const).abs.continuousOn)
    continuous_const.continuousOn hx
theorem ydb
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200) (hP : P.epsilon ≤ 1 / 200)
    {x : M} (hx : x ∈ closure N.carrier) (hxP : x ∈ closure P.carrier) :
    N.scale ≤ (3 / 2 : ℝ) * P.scale := by
  have hn := abs_le.mp (N.pWM N.connection hN hx)
  have hp := abs_le.mp (P.pWM N.connection hP hxP)
  have eqC : N.scale ^ 2 ≤ 2 * P.scale ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hp.1 (sq_nonneg N.scale)
    have h₂ := mul_le_mul_of_nonneg_left hn.2 (sq_nonneg P.scale)
    nlinarith
  nlinarith [N.iO, P.iO, sq_nonneg (N.scale - (3 / 2 : ℝ) * P.scale)]
theorem ydc (N : d9 g)
    (hε : N.epsilon ≤ 1 / 200) {x y : M}
    (hx : x ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)
    (hy : y ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) :
    g.edist x y ≤ ENNReal.ofReal ((0.55 : ℝ) * N.scale * N.epsilon⁻¹) := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let z := N.dD x
  let w := N.dD y
  have hz := (N.aa3 x hx.1).2
  have hw := (N.aa3 y hy.1).2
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
  have hinv : (200 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hε (inv_pos.mpr N.epsilon_pos).le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith
  have hroot : Real.sqrt (1 + N.epsilon) ≤ (1.01 : ℝ) := by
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
      Real.sqrt (1 + N.epsilon) * |w.2 - z.2| ≤ (0.55 : ℝ) * N.epsilon⁻¹ := by
    have h₁ := mul_le_mul_of_nonneg_right aaW Real.pi_pos.le
    have h₂ := mul_le_mul hroot mJ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1.01)
    nlinarith [Real.pi_le_four]
  have jg := N.iO
  apply hxy.trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left hnum N.iO.le]
theorem ydd
    (N : d9 g) (hε : N.epsilon ≤ 1 / 200) {x y : M}
    (hx : x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹))
    (hy : y ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹)) :
    g.edist x y ≤ ENNReal.ofReal ((0.55 : ℝ) * N.scale * N.epsilon⁻¹) := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qb ℝ (Fin 3))
      (Qh (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  have hinterior (z : M) (hz : z ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) :
      g.edist z y ≤ ENNReal.ofReal ((0.55 : ℝ) * N.scale * N.epsilon⁻¹) :=
    closure_minimal (fun w hw => N.ydc hε hz hw)
      (isClosed_le (continuous_const.edist continuous_id) continuous_const) hy
  exact closure_minimal hinterior
    (isClosed_le (continuous_id.edist continuous_const) continuous_const) hx
theorem yde (N : d9 g)
    (hε : N.epsilon ≤ 1 / 200) {x : M} (hx : x ∉ N.carrier) :
    ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤ g.edist N.center x := by
  have hs : (0.99 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon)]
  apply (ENNReal.ofReal_le_ofReal ?_).trans (N.jWG hx)
  nlinarith [mul_le_mul_of_nonneg_right hs
    (mul_nonneg N.iO.le (inv_pos.mpr N.epsilon_pos).le)]
theorem l70
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200) (heq : P.epsilon = N.epsilon)
    (kS : (closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ∩
      P.lK).Nonempty) :
    closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ⊆ P.carrier := by
  obtain ⟨x, hx, hxP⟩ := kS
  have hP := heq.trans_le hN
  have hs := N.ydb P hN hP
    (closure_mono (N.bW9 _ _) hx)
    (subset_closure (P.abQ hxP))
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro y hy
  have j4 : g.edist P.center y ≤
      ENNReal.ofReal ((2 * Real.pi) * P.scale) +
        ENNReal.ofReal ((0.55 : ℝ) * N.scale * N.epsilon⁻¹) := by
    calc
      _ ≤ g.edist P.center x + g.edist x y := Manifold.riemannianEDist_triangle
      _ ≤ _ := add_le_add
        (P.bR1 P.aay hxP)
        (N.ydd hN hx hy)
  by_contra hout
  have jG := P.yde hP hout
  rw [heq] at jG
  have hinv : (200 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hN (inv_pos.mpr N.epsilon_pos).le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith
  have hnum : (2 * Real.pi) * P.scale + (0.55 : ℝ) * N.scale * N.epsilon⁻¹ <
      (0.99 : ℝ) * P.scale * N.epsilon⁻¹ := by
    have h₁ := mul_le_mul_of_nonneg_right hs (inv_pos.mpr N.epsilon_pos).le
    have h₂ := mul_le_mul_of_nonneg_right Real.pi_le_four P.iO.le
    have h₃ := mul_le_mul_of_nonneg_left hinv P.iO.le
    nlinarith [P.iO]
  have jg := N.iO
  have fTi := P.iO
  have hepsilon := N.epsilon_pos
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at j4
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hnum
  exact (not_lt_of_ge (jG.trans j4)) hlt
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology InnerProductSpace BigOperators
namespace PoincareMT.d9
open bY.Splitting Poincare.Geometry.Riemannian.akh
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
private theorem l73
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin 3) ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v : E) :
    B v v = ∑ i, ∑ j, b.repr v i * b.repr v j * B (b i) (b j) := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem ydj
    (N : d9 g) (D : aO g) (hε : N.epsilon ≤ 1 / 200)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : Qb ℝ (Fin 3)) :
    |D.e4 (N.bmV q s 0)
        (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0 v)
        (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0 v) -
      ⟪((RiemannianMetric.alu 2).symm v).1,
        ((RiemannianMetric.alu 2).symm v).1⟫_ℝ| ≤
      (7 / 50 : ℝ) * aPd.inner 0 v v := by
  let L := (mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0).toLinearMap
  let B := (cgk D (N.bmV q s 0)).compl₁₂ L L
  let b : Module.Basis (Fin 3) ℝ (Qh (𝓡 3)
      (0 : Qb ℝ (Fin 3))) := afE
  let c := afE.repr v
  have hcoeff (i j : Fin 3) :
      |B (afE i) (afE j) -
        bJD.eyk i j| ≤ bJD.foD i j := by
    simpa only [B, LinearMap.compl₁₂_apply, bS8, L,
      ContinuousLinearMap.coe_coe] using N.ydk D hε q hs i j
  have oq : ⟪((RiemannianMetric.alu 2).symm v).1,
      ((RiemannianMetric.alu 2).symm v).1⟫_ℝ = c 0 ^ 2 + c 1 ^ 2 := by
    let D₀ := aPd.a6k
    have hb₀ (i j : Fin 3) : cgk D₀ 0 (b i) (b j) =
        (if i = j ∧ i ≠ 2 then 1 else 0) := by
      rw [bS8]
      exact lFu D₀ i j
    rw [← lFv D₀]
    rw [← bS8]
    rw [l73 b]
    simp only [hb₀, b]
    norm_num [Fin.sum_univ_three, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
    dsimp [c]
    ring_nf
    rfl
  have d7 : aPd.inner 0 v v =
      2 * c 0 ^ 2 + 2 * c 1 ^ 2 + c 2 ^ 2 := by
    change (aPd.jd 0).toBilinForm v v = _
    rw [l73 afE]
    change (∑ i, ∑ j, c i * c j * aPd.inner 0
      (afE i) (afE j)) = _
    have hg (i j : Fin 3) : aPd.inner 0
        (afE i) (afE j) =
        bJD.a6L i j :=
      congrFun (congrFun l74 i) j
    simp_rw [hg]
    norm_num [Fin.sum_univ_three, bJD.a6L,
      Matrix.diagonal_apply, Matrix.cons_val_two, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide]
    ring
  have h := bJD.ydl
    (fun i j => B (afE i) (afE j)) hcoeff c
  dsimp only [c] at h oq d7
  erw [← l73 b B v,
    ← oq, ← d7] at h
  change |cgk D (N.bmV q s 0) (L v) (L v) -
    ⟪((RiemannianMetric.alu 2).symm v).1,
      ((RiemannianMetric.alu 2).symm v).1⟫_ℝ| ≤
      (7 / 50 : ℝ) * aPd.inner 0 v v at h
  rw [bS8] at h
  exact h
theorem jXH
    (N : d9 g) (D : aO g) (hε : N.epsilon ≤ 1 / 200)
    (z : e8) (hz : z ∈ N.acG) (v : aiK z) :
    |D.e4 (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v) -
      (1 / 2 : ℝ) * (ada 0 z v v - v.2 ^ 2)| ≤
      (7 / 50 : ℝ) * ada 0 z v v := by
  rcases z with ⟨q, s⟩
  let L := mfderiv (𝓡 2) (𝓡 2) (chartAt (Qb ℝ (Fin 2)) q).symm 0
  have hL : Function.Surjective L := by
    apply LinearMap.surjective_of_injective (f := L.toLinearMap)
    apply (injective_iff_map_eq_zero L).mpr
    intro a ha
    have h := cOo q 0 a a
    rw [a9O] at h
    change (ady 2).inner q (L a) (L a) = _ at h
    rw [ha] at h
    norm_num [real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
  obtain ⟨a, ha⟩ := hL v.1
  let V := RiemannianMetric.alu 2 (a, v.2)
  have hV : (RiemannianMetric.alu 2).symm V = (a, v.2) :=
    (RiemannianMetric.alu 2).symm_apply_apply _
  have aaW : (ady 2).inner q v.1 v.1 = ⟪a, a⟫_ℝ := by
    have h := cOo q 0 a a
    rw [a9O] at h
    change (ady 2).inner q (L a) (L a) = _ at h
    rw [ha] at h
    norm_num only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, one_mul] at h
    exact h
  have d7 : aPd.inner 0 V V =
      ada 0 (q, s) v v := by
    change bFQ ((RiemannianMetric.alu 2).symm 0)
      ((RiemannianMetric.alu 2).symm V)
      ((RiemannianMetric.alu 2).symm V) = _
    rw [map_zero, hV, ctI]
    change _ = 2 * (1 - 0) * (ady 2).inner q v.1 v.1 + v.2 * v.2
    rw [aaW]
    norm_num only [Prod.fst_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      sub_zero, mul_one]
  have a95 : ⟪a, a⟫_ℝ =
      (1 / 2 : ℝ) * (ada 0 (q, s) v v - v.2 ^ 2) := by
    change _ = (1 / 2 : ℝ) *
      (2 * (1 - 0) * (ady 2).inner q v.1 v.1 + v.2 * v.2 - v.2 ^ 2)
    rw [aaW]
    ring
  have hderiv : mfderiv (𝓡 3) (𝓡 3) (N.bmV q s) 0 V =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, s) v := by
    rw [N.pe2 q hz.2, hV]
    change (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, s))
      (L a, v.2) = _
    rw [ha, Prod.mk.eta]
  have h := N.ydj D hε q hz.2 V
  erw [hderiv, hV, d7] at h
  rw [jLe] at h
  simpa only [a95] using h
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem iAq
    (N : d9 g) (D : aO g) (hε : N.epsilon ≤ 1 / 200)
    {x : M} (hx : x ∈ N.carrier) :
    D.aF N.center / 2 < D.aF x ∧
      D.aF x < 2 * D.aF N.center := by
  have hc := abs_lt.mp (N.iAr D hε hx)
  have hn := N.fkn D
  have jg := sq_pos_of_pos N.iO
  constructor
  · apply (mul_lt_mul_iff_right₀ jg).mp
    nlinarith only [hc.1, hn]
  · apply (mul_lt_mul_iff_right₀ jg).mp
    nlinarith only [hc.2, hn]
end PoincareMT.d9
namespace PoincareMT.zS
variable {F : uO.{u}} {T epsilon : ℝ}
theorem iAq
    (N : zS F T epsilon) (hε : epsilon ≤ 1 / 200)
    {x : (F.slice T).carrier} (hx : x ∈ N.carrier) :
    (F.connection T).aF N.center / 2 < (F.connection T).aF x ∧
      (F.connection T).aF x < 2 * (F.connection T).aF N.center :=
  (N.atU (hε.trans_lt (by norm_num))).iAq
    (F.connection T) hε hx
end PoincareMT.zS
namespace PoincareMT.arM
end PoincareMT.arM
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
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M] [SecondCountableTopology M]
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
  (hcompact : Qk (closure (U : Set (N.limit.extension.extended.slice T).carrier)))
  (lP : {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2} ⊆ U)
  (htime : ∀ i, (J i).time = T)
  (hdelta : ∀ i, (J i).b9.epsilon = F.parameters.delta T)
  (jg : ∀ i, (J i).b9.scale = F.parameters.h T)
  {lifetime : ℝ≥0∞}
  (O : bY 3 (vY J R U hU hd hc).carrier
    {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < lifetime})
  (bX0 : (⟨vY J R U hU hd hc, bUi J R U hU hd hc⟩ : bln.{u}) =
    ajG.family F T (vY J R U hU hd hc) O T)
local notation "cutSlice" => vY J R U hU hd hc
local notation "E" => B.iAW σ lZ J R U hU hd hc ach hUn cW
  hcompact lP htime hdelta jg (ajG.family F T cutSlice O)
  (fun t ht => Eq.symm (ajG.bA9 F T cutSlice O ht)) bX0
local notation "W" => bpd.dFI I cutSlice O E
local instance : Nonempty (cutSlice).carrier := l8y J R U hU hd hc
variable (hC : Qk (univ : Set (vY J R U hU hd hc).carrier))
  (hRP : chd (vY J R U hU hd hc))
  (hB : ENNReal.ofReal T < lifetime)
  (aBT : lifetime ≠ ⊤ → ∀ a s : ℝ, s < lifetime.toReal →
    ∃ t ∈ Ioo (max T s) lifetime.toReal, ∃ x : (vY J R U hU hd hc).carrier,
      a < (O.connection t).iQ x)
local notation "compat" => B.l8S σ lZ J R U hU hd hc
  ach hUn cW hcompact lP htime hdelta jg O bX0
local notation "A" => bpd.extension I cutSlice O W hC hRP hB aBT compat
local instance : Nonempty ((A).extended.slice T).carrier :=
  bpd.b2v I cutSlice O T I.a6V.le
set_option maxHeartbeats 800000 in
def ygL
    (cuts : ∀ i, bk1 (J i).b9)
    (ana : closure (U : Set (N.limit.extension.extended.slice T).carrier) =
      boZ (N.limit.extension.extended.connection T) I.rho \
        ⋃ i, (cuts i).tail)
    (dFJ : I.bjz.Nonempty)
    (hT : T ∈ (A).extended.lG) :
    iz8 I A hT inferInstance := by
  let r := B.brs σ
  let f := I.akS.identify r
  let e := ajG.bel F T cutSlice O σ.1 σ.2.2
  let d := f.trans e
  letI : Nonempty (N.limit.extension.extended.slice T).carrier := hU.map Subtype.val
  refine {
    dd0 := σ.1
    fZC := r.2
    eV5 := F.parameters.h T
    l6R := F.parameters.h_pos T I.a6V.le
    l6S := rfl
    l6T := lZ
    event := W
    fgd := (bpd.jYh I cutSlice O W hT).symm
    a6U := bpd.ygM I cutSlice O E
      (B.ygN σ lZ J R U hU hd hc ach hUn cW
        hcompact lP htime hdelta jg (ajG.family F T cutSlice O)
        (fun t ht => (ajG.bA9 F T cutSlice O ht).symm) bX0 cuts ana)
    ae7y_mem := I.akS.afN r.2
    ae7y_slab_mem := r.2
    ae7y_eq_reference := rfl
    aL3 := d
    l6U := fun _ => rfl
    at5 := (W).at5
    x9S := rfl
    aA1 := dFJ
    bXZ := d
    l6V := fun _ => rfl
    l6W := fun _ => rfl
    l6X := ?_
    aBF_source := B.bhE ⁻¹' H.reference.anV
    aBF_transport := ?_
    x9U := B.ygO
    x9V := ?_
    l6Z := ?_
    l60 := fun t x hx => (W).b14 t.1 t.2 (d x) hx }
  · intro t htF htS x
    exact (B.l8T σ lZ J R U hU hd hc ach hUn cW
      hcompact lP htime hdelta jg (ajG.family F T cutSlice O)
      (fun t ht => (ajG.bA9 F T cutSlice O ht).symm) bX0 t (f x)).trans
        (congrArg ((A).identify t.1 htF) (I.akS.pXf r t x))
  · change relabel (C := fun p => Set p.1.carrier)
      (ajG.bA9 F T cutSlice O σ.2.2).symm
      (B.aL3 σ ⁻¹' H.reference.anV) =
        d '' (B.bhE ⁻¹' H.reference.anV)
    rw [← gEi]
    have hsource : f '' (B.bhE ⁻¹' H.reference.anV) =
        B.aL3 σ ⁻¹' H.reference.anV := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change B.aL3 σ (f x) ∈ H.reference.anV
        have hid : B.bhE x = B.aL3 σ (f x) :=
          B.edl σ x
        exact hid ▸ hx
      · intro hy
        refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
        change B.bhE (f.symm y) ∈ H.reference.anV
        have hid : B.bhE (f.symm y) = B.aL3 σ (f (f.symm y)) :=
          B.edl σ (f.symm y)
        rw [hid, f.apply_symm_apply]
        exact hy
    change e '' (B.aL3 σ ⁻¹' H.reference.anV) =
      (e ∘ f) '' (B.bhE ⁻¹' H.reference.anV)
    rw [image_comp, hsource]
  · intro x hx
    change (N.limit.extension.extended.connection T).aF
      ((E).aaA.map (e (f x))) ≤ I.rho⁻¹ ^ 2
    have hmap := B.ygP σ lZ J R U hU hd hc ach hUn cW
      hcompact lP htime hdelta jg (ajG.family F T cutSlice O)
      (fun t ht => (ajG.bA9 F T cutSlice O ht).symm) bX0 x
    exact (congrArg (N.limit.extension.extended.connection T).aF hmap).trans_le
      (B.ygQ hx)
  · intro t x v w
    exact B.ygR σ lZ J R U hU hd hc ach hUn cW
      hcompact lP htime hdelta jg (ajG.family F T cutSlice O)
      (fun t ht => (ajG.bA9 F T cutSlice O ht).symm) bX0 t.1 x v w
end PoincareMT.aGO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
universe u
namespace PoincareMT.Proofs.wI
theorem yhY
    (P : aBn.{u}) (S : afB.{u})
    (avoid : ∀ (p : afC S.constants), S.avL p →
      ∀ (nO : ℝ), 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∀ (rho : ℝ), 0 < rho → rho ≤ nO →
      ∀ (Q : dqM S p rho) (cutoff : ℝ),
      cutoff ≤ bwj p.setup.epsilon Q.c (rho / 2) →
        l9f.{u} p nO cutoff rho Q.A Q.eta Q.theta) :
    Nonempty (aKm.{u} S) := by
  let P44 : aqZ.{u} := {
    curvature := P.m04
    a4h := P.m13.a4h
  }
  apply ykq P S
  intro p hp
  let B := max 1 (bcJ S)
  have hB : 1 ≤ B := le_max_left _ _
  have baZ : bcJ S ≤ B := le_max_right _ _
  have ht : 0 < wO (p.i + 1) := by unfold wO; positivity
  have aed : 0 < aPZ p := by unfold aPZ; positivity
  have hl : 0 < aPZ p / (4 * p.setup.epsilon) :=
    div_pos aed (mul_pos (by norm_num) p.setup.epsilon_pos)
  have aqD : 0 < bJB B (p.r (Fin.last p.i)) :=
    jUL hB (p.r_pos _)
  have hV : 0 < p.kappa (Fin.last p.i) *
      bJB B (p.r (Fin.last p.i)) ^ 3 / 8 :=
    div_pos (mul_pos (p.aqS _) (pow_pos aqD _)) (by norm_num)
  obtain ⟨U⟩ := P.pMa _ _ _ ht hl hV
  refine ⟨_, _, _, U, ?_⟩
  intro nO hr akr
  let rho := cCw B nO
  have jD : 0 < rho := pNf hB hr
  have eds : rho ≤ nO := pNg hB hr
  obtain ⟨Q⟩ := jUT S p jD
  have lX : 0 < Q.theta := by linarith [Q.fYa]
  have hA : S.n5.s9.radius + 5 < Q.A := by
    linarith [Q.gIf, Q.A_pos]
  obtain ⟨aeY, aPB, hlast, hfloor, bXG, nW⟩ :=
    ykr P P44 S p hp hB baZ Q.c_pos
      lX Q.theta_one hA Q.aIP hr akr Q.gIg
  let delta := min aeY (bwj p.setup.epsilon Q.c (rho / 2))
  have hdelta : 0 < delta :=
    lt_min aPB (gIh p.setup.epsilon_pos Q.c_pos (by positivity))
  have cQ : delta ≤ aeY := min_le_left _ _
  have id0 : delta ≤ bwj p.setup.epsilon Q.c (rho / 2) := min_le_right _ _
  refine ⟨rho, jD, eds, delta, hdelta, cQ.trans hlast, ?_,
    nW.cb3 cQ⟩
  apply yks P P44 S p hp hB baZ
    Q.c_pos hr akr (cQ.trans hfloor)
  · intro F O inputs
    exact (bXG F O (inputs.cb3 cQ)).2
  · exact avoid p hp nO hr akr rho jD eds Q delta id0
  · exact ykt P p nO delta rho
  · intro F O inputs
    exact (bXG F O (inputs.cb3 cQ)).1
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
theorem xUp :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {S : aew.{u}} {J : Set ℝ}
        (G : ab9 S J) {t : ℝ}, t ∈ J →
      ∀ {C : Type v} [Qa C] [T2Space C] [Qr C]
        [Qc (Qb ℝ (Fin 2)) C] [Qe (𝓡 2) ∞ C]
        (gC : RiemannianMetric 2 C)
        (dQ : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.limit.carrier.carrier),
        (∀ (z : C × ℝ) (v w : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
          (G.limit.flow.metric t).inner (dQ z)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) dQ z v)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) dQ z w) =
            gC.inner z.1 v.1 w.1 + v.2 * w.2) →
      ∀ {K : Set G.limit.carrier.carrier}, Qk K →
        (∀ x ∈ K, 0 < (G.limit.flow.connection t).aF x) →
      ∀ {B : ℝ}, 0 < B →
        ∀ᶠ k in atTop, ∃ htk : t ∈ Icc (-G.exhaustion.time k) 0,
          K ⊆ G.exhaustion.space k ∧
          ∀ x ∈ K, ∀ N : nJ ((S.flow (G.subsequence k)).metric
              ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))),
            N.epsilon ≤ l8 → N.aan ≤ B →
            N.connection = (S.flow (G.subsequence k)).connection
              ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k)) →
            bQa G k t htk x ∉ N.core := by
  obtain ⟨l8, hpos, cQ, r7⟩ := xTf.{u, u, v}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro S J G t ht C pPF t2C xTh pPG pPH gC dQ ad7 K hK mo B hB
  obtain ⟨bkl, aeB, hKK, Lambda, aA9, aor⟩ :=
    xUo G ht hK mo hB
  let delta := 1 / (200 * Lambda)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have xUq : delta * Lambda ≤ (1 / 100 : ℝ) := by
    dsimp [delta]
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 200) aA9)).mpr
    nlinarith
  filter_upwards [aor, pPL G ht aeB
    (by norm_num : (0 : ℝ) < 1 / 2),
    xTA G ht aeB hdelta] with k hc hm hr
  obtain ⟨htk, hsource, adJ⟩ := hc
  obtain ⟨_, _, d7⟩ := hm
  obtain ⟨_, _, asQ⟩ := hr
  let E := bQa G k t htk
  let gM := (S.flow (G.subsequence k)).metric
    ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))
  let DM := (S.flow (G.subsequence k)).connection
    ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))
  have hE : Ql (𝓡 3) (𝓡 3) ∞ E E.source :=
    (jVP G k t htk).1
  have hEi : Ql (𝓡 3) (𝓡 3) ∞ E.symm E.target :=
    (jVP G k t htk).2
  have aMg : ∀ y ∈ bkl, ∀ v : Qh (𝓡 3) y,
      (G.limit.flow.metric t).inner y v v ≤ 2 * S.scale (G.subsequence k) *
        gM.inner (E y) (mfderiv (𝓡 3) (𝓡 3) E y v)
          (mfderiv (𝓡 3) (𝓡 3) E y v) := by
    intro y hy v
    have h := (abs_le.mp (d7 y hy v)).1
    change -(1 / 2 * (G.limit.flow.metric t).inner y v v) ≤
      S.scale (G.subsequence k) *
        gM.inner (E y) (mfderiv (𝓡 3) (𝓡 3) E y v)
          (mfderiv (𝓡 3) (𝓡 3) E y v) - (G.limit.flow.metric t).inner y v v at h
    linarith
  have l3w : ∀ y ∈ bkl, ∀ v : Qh (𝓡 3) y,
      |DM.e4 (E y) (mfderiv (𝓡 3) (𝓡 3) E y v)
          (mfderiv (𝓡 3) (𝓡 3) E y v) - (G.limit.flow.connection t).e4 y v v| ≤
        delta * (G.limit.flow.metric t).inner y v v := by
    intro y hy v
    exact asQ y hy v
  refine ⟨htk, hKK.trans hsource, ?_⟩
  intro x hx N hepsilon hconstant aeS lP
  obtain ⟨htarget, yQ, jg⟩ := adJ x hx N hconstant aeS lP
  have ha : (0 : ℝ) ∈ Ioo (-N.tZ.epsilon⁻¹) N.tZ.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.tZ.epsilon_pos),
      inv_pos.mpr N.tZ.epsilon_pos⟩
  have aaW (q : aZ) : N.tZ.cO (q, 0) ∈ N.aa4 := by
    rw [N.ar5, N.tZ.amF]
    exact ⟨(q, 0), ⟨mem_univ _, mem_singleton _⟩, rfl⟩
  have dAB (q : aZ) : N.tZ.cO (q, 0) ∈ E.target :=
    htarget (N.aoY (aaW q))
  have dx4 (q : aZ) : E.symm (N.tZ.cO (q, 0)) ∈ bkl :=
    yQ (mem_image_of_mem _ (N.aoY (aaW q)))
  have bSG : N.tZ.epsilon ≤ l8 := by
    rw [N.aA0]
    exact hepsilon
  obtain ⟨d, H, _, hH, hrange⟩ := r7 gM gC (G.limit.flow.metric t)
    (G.limit.flow.connection t) DM dQ ad7 E hE hEi N.tZ ha
    aeB hsource (S.aez (G.subsequence k)) aA9 hdelta.le
    jg xUq bSG dAB dx4 aMg l3w
  apply xUj N E htarget dQ.toHomeomorph H hH.continuous
  intro y hy
  rw [N.ar5, N.tZ.amF] at hy
  obtain ⟨⟨q, a⟩, ha', rfl⟩ := hy
  have ha0 : a = 0 := ha'.2
  subst a
  have h := mem_range_self (f := fun q : aZ =>
    dQ.symm (E.symm (N.tZ.cO (q, 0)))) q
  rw [hrange] at h
  exact h
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 16
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
local notation "E3" => EuclideanSpace ℝ (Fin 3)
private theorem xTR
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
private theorem pP7
    (D : aO aPd) :
    D.aF 0 = 1 ∧ D.laplacian D.aF 0 = 0 := by
  have heq : D.aF = fun _ => (1 : ℝ) :=
    funext fun x => jLd D x
  refine ⟨congrFun heq 0, ?_⟩
  rw [heq]
  simp [aO.laplacian, aO.k8,
    aO.axg, mvfderiv_const]
theorem pP8 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {t epsilon : ℝ},
        ∀ N : zS F t epsilon, epsilon ≤ l8 →
          ∀ {tau : ℝ} (kB : tau ∈ Ioc (-1) 0), ∀ x ∈ N.carrier,
            let p := N.alC.aaF tau kB x
            0 < F.scalar p ∧
              3 / 4 < (1 - tau) * bee N.alC x tau ∧
              (1 - tau) * bee N.alC x tau < 5 / 4 ∧
              |(F.connection p.1).laplacian (F.connection p.1).aF p.2| ≤
                (F.scalar p) ^ 2 / 6 := by
  let D0 := aPd.abj
  obtain ⟨jRC, it8, hscalar⟩ := D0.nQc
    0 afE (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨afkk, l3q, xTS⟩ := jVR
    D0 0 (by norm_num : (0 : ℝ) < 1 / 96)
  obtain ⟨l8, hpos, cQ, d64⟩ :=
    pP2.{u} (lt_min it8 l3q)
  refine ⟨l8, hpos, cQ, ?_⟩
  intro F t epsilon N hN tau kB x hx
  let q := (N.dD x).1
  let z := (N.dD x).2
  have hz : z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ := N.aa3 x hx
  have jU : N.cO (q, z) = x := N.dD_right x hx
  obtain ⟨h, Dh, heq, qO⟩ := d64 N hN kB q hz
  have hS := (hscalar h Dh (fun r hr i j =>
    (xTR h aPd r i j).trans_lt
      ((qO r (by omega)).trans_le (min_le_left _ _)))).1
  have hL := xTS h Dh (fun r hr => (qO r hr).trans_le (min_le_right _ _))
  rw [(pP7 D0).1] at hS
  rw [(pP7 D0).2, sub_zero] at hL
  have xTT : (3 / 4 : ℝ) < Dh.aF 0 := by
    linarith [(abs_lt.mp hS).1]
  have jRP : Dh.aF 0 < (5 / 4 : ℝ) := by
    linarith [(abs_lt.mp hS).2]
  have dPs : |Dh.laplacian Dh.aF 0| ≤ (Dh.aF 0) ^ 2 / 6 := by
    have o8 : (1 / 96 : ℝ) < (Dh.aF 0) ^ 2 / 6 := by nlinarith
    exact (hL.trans o8).le
  have aSb := xTK N kB q hz Dh heq
  dsimp only at aSb
  rw [jU] at aSb
  let p := N.alC.aaF tau kB x
  let Q := N.scale⁻¹ ^ 2
  let a := 1 - tau
  let R := F.scalar p
  let lap := (F.connection p.1).laplacian (F.connection p.1).aF p.2
  have hQ : 0 < Q := N.alC.iO
  have ha : 0 < a := by dsimp only [a]; linarith [kB.2]
  have l3r : Dh.aF 0 = a * R / Q := aSb.1
  have xTU : Dh.laplacian Dh.aF 0 = a ^ 2 * lap / Q ^ 2 := aSb.2
  have hR : 0 < R := by
    by_contra! hn
    have atw := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ha.le hn) hQ.le
    rw [← l3r] at atw
    linarith
  have jD : a * bee N.alC x tau = Dh.aF 0 := by
    rw [l3r]
    simp only [bee, dif_pos kB]
    change a * (R / Q) = a * R / Q
    ring
  have ab7 : |lap| ≤ R ^ 2 / 6 := by
    rw [xTU, l3r] at dPs
    have xTV : |a ^ 2 * lap / Q ^ 2| = (a ^ 2 / Q ^ 2) * |lap| := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg Q)]
      ring
    have xTW : (a * R / Q) ^ 2 / 6 = (a ^ 2 / Q ^ 2) * (R ^ 2 / 6) := by ring
    rw [xTV, xTW] at dPs
    exact (mul_le_mul_iff_right₀ (div_pos (pow_pos ha 2) (pow_pos hQ 2))).mp dPs
  exact ⟨hR, jD.symm ▸ xTT, jD.symm ▸ jRP, ab7⟩
theorem pP9
    (jo : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {t epsilon : ℝ},
        ∀ N : zS F t epsilon, epsilon ≤ l8 →
          ∀ x ∈ N.carrier,
            (∀ tau (kB : tau ∈ Ioc (-1) 0),
              let p := N.alC.aaF tau kB x
              let Q := N.scale⁻¹ ^ 2
              let d := ((F.connection p.1).laplacian (F.connection p.1).aF p.2 +
                2 * (F.connection p.1).z6 p.2) / Q ^ 2
              HasDerivWithinAt (bee N.alC x) d (Ioc (-1) 0) tau ∧
                (bee N.alC x tau) ^ 2 / 2 ≤ d ∧ 0 < d) ∧
            MonotoneOn (bee N.alC x) (Ioc (-1) 0) ∧
            ∀ tau (kB : tau ∈ Ioc (-1) 0),
              F.scalar (N.alC.aaF tau kB x) ≤
                (F.connection t).aF x := by
  obtain ⟨l8, hpos, cQ, adh⟩ :=
    pP8.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro F t epsilon N hN x hx
  have hbound (tau : ℝ) (kB : tau ∈ Ioc (-1) 0) := adh N hN kB x hx
  have ab7 (tau : ℝ) (kB : tau ∈ Ioc (-1) 0) :
      |(F.connection (t + tau / (N.scale⁻¹ ^ 2))).laplacian
        (F.connection (t + tau / (N.scale⁻¹ ^ 2))).aF
          (N.alC.forward tau kB x)| ≤
      ((F.connection (t + tau / (N.scale⁻¹ ^ 2))).aF
        (N.alC.forward tau kB x)) ^ 2 / 6 := (hbound tau kB).2.2.2
  have hmono := xTX jo
    N.alC (convex_Ioc (-1) 0) hx ab7
  refine ⟨?_, hmono, ?_⟩
  · intro tau kB
    have hd := pQa jo
      N.alC kB hx (ab7 tau kB)
    have jD : 0 < bee N.alC x tau := by
      simp only [bee, dif_pos kB]
      exact div_pos (hbound tau kB).1 N.alC.iO
    refine ⟨hd.1, hd.2, ?_⟩
    exact (div_pos (sq_pos_of_pos jD) (by norm_num)).trans_le hd.2
  · intro tau kB
    have hzero : (0 : ℝ) ∈ Ioc (-1) 0 := by constructor <;> norm_num
    have h := hmono kB hzero kB.2
    simp only [bee, dif_pos kB, dif_pos hzero,
      N.bWY hzero x hx] at h
    exact (div_le_div_iff_of_pos_right N.alC.iO).mp h
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
theorem l27 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {T epsilon : ℝ}
        (E : awo F T),
        0 < epsilon → epsilon ≤ l8 → ∀ horn : apt E epsilon,
        ∀ N : d9 (E.extended.metric T),
          N.epsilon = epsilon → N.center ∈ horn.carrier →
          ∃ (e : (E.extended.slice T).carrier ≃ₜ (E.extended.slice T).carrier)
            (K : Set (E.extended.slice T).carrier), Qk K ∧
            (∀ x, x ∉ K → e x = x) ∧ e '' horn.aa4 = N.lK ∧
            N.IsSeparating := by
  obtain ⟨l8, hpos, cQ, aeF⟩ :=
    xSr.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro F T epsilon E aqp he horn N hN hcenter
  have kF : epsilon < 1 / 2 := (he.trans cQ).trans_lt (by norm_num)
  obtain ⟨N₀, hN₀⟩ := horn.tZ
  let P := atU N₀ kF
  have hp : P.center ∈ horn.carrier :=
    pPn horn (hN₀ ▸ P.aay)
  have hcover : ∀ x ∈ horn.carrier,
      ∃ Q : d9 (E.extended.metric T), Q.epsilon = epsilon ∧ Q.center = x := by
    intro x hx
    obtain ⟨Q, hQ⟩ := horn.cKc x hx
    exact ⟨atU Q kF, rfl, hQ⟩
  obtain ⟨e, K, hK, hfix, aaW⟩ := aeF aqp he horn.carrier
    (pPb horn) hcover P N rfl hN hp hcenter
  have xO : e '' connectedComponent P.center = connectedComponent N.center := by
    have h := e.image_connectedComponentIn (s := univ) (x := P.center) (mem_univ _)
    simp only [connectedComponentIn_univ, image_univ, e.surjective.range_eq] at h
    apply h.trans
    symm
    apply connectedComponent_eq
    apply N.bhJ
    apply N.abQ
    rw [← aaW]
    exact mem_image_of_mem e P.aay
  have hsep : N.IsSeparating :=
    (P.dqT N e xO aaW).mp
      (xSs horn N₀ kF hN₀)
  refine ⟨e, K, hK, hfix, ?_, hsep⟩
  change e '' N₀.lK = N.lK at aaW
  rwa [hN₀] at aaW
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
noncomputable def pPo (horn : apt E epsilon)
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
    pPb horn⟩
  vP := {N | N.epsilon = epsilon ∧ N.center ∈ horn.carrier}
  bCK := by
    intro x hx
    obtain ⟨N, hN⟩ := horn.cKc x hx
    let kF : epsilon < 1 / 2 :=
      (cQ.trans A.b2j).trans_lt (by norm_num)
    refine ⟨atU N kF, ⟨rfl, ?_⟩, hN⟩
    change N.center ∈ horn.carrier
    rw [hN]
    exact hx
  aR8 := fun _ hN => hN.1
theorem xRS :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {T epsilon : ℝ}
        (E : awo F T),
        ∀ (A : aKf.{u}) (aqp : 0 < epsilon)
          (_he : epsilon ≤ l8) (hA : epsilon ≤ A.l8)
          (horn : apt E epsilon),
        Nonempty (etJ (E.extended.metric T)
          (pPo horn A aqp hA)) := by
  obtain ⟨l8, hpos, cQ, aeF⟩ := l27.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro F T epsilon E A aqp he hA horn
  apply A.a19 (E.extended.metric T) (pPo horn A aqp hA) hA
  intro N hN
  obtain ⟨_, _, _, _, _, hsep⟩ := aeF E aqp he horn N hN.1 hN.2
  exact hsep
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M32
theorem xRR :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      l8 ≤ 1 / (64 * Real.pi) ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {X : Set M}
        (C : auu g X) (N : d9 g),
        C.epsilon ≤ l8 → N.epsilon ≤ l8 → N.center ∈ C.carrier →
        N.bTF (32 * Real.pi) ⊆ C.carrier →
        ∃ (e : M ≃ₜ M) (K : Set M), Qk K ∧ K ⊆ C.carrier ∧
          (∀ x, x ∉ K → e x = x) ∧
          e '' N.lK = C.cylinder.asu ∧ e '' C.carrier = C.carrier := by
  obtain ⟨l8, hpos, cQ, nT, aeF⟩ :=
    xSt.{u}
  refine ⟨l8, hpos, cQ, nT, ?_⟩
  intro M _ _ _ _ _ _ _ g X C N hC hN hcenter ad6
  have hcover := hcenter
  rw [C.aCZ_chain_union, mem_iUnion] at hcover
  obtain ⟨i, hi⟩ := hcover
  let P := C.chain.b9 i.1
  have hP : P.epsilon ≤ l8 := by
    change (C.chain.b9 i.1).epsilon ≤ l8
    rw [C.chain.aaX i.1 i.2]
    exact hC
  have hPU : P.carrier ⊆ C.carrier := by
    rw [C.aCZ_chain_union]
    exact subset_iUnion (fun j : {j // j ∈ C.chain.shape.active} =>
      (C.chain.b9 j.1).carrier) i
  obtain ⟨e, K, hK, fPh, hfix, aaW⟩ := aeF N P hN hP hi
  have hKU : K ⊆ C.carrier :=
    fPh.trans (union_subset ad6 hPU)
  have heU : e '' C.carrier = C.carrier := by
    apply subset_antisymm
    · rintro y ⟨x, hx, rfl⟩
      by_contra hn
      have hyK : e x ∉ K := fun h => hn (hKU h)
      have he : e x = x := e.injective (hfix (e x) hyK)
      apply hn
      rw [he]
      exact hx
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      by_contra hn
      have hxK : e.symm y ∉ K := fun h => hn (hKU h)
      have he : y = e.symm y := (e.apply_symm_apply y).symm.trans (hfix (e.symm y) hxK)
      exact hn (he ▸ hy)
  obtain ⟨f, L, hL, hLU, jVK, xSu, hfU⟩ :=
    xSv C.rO
      (C.bTb i.1 i.2)
  refine ⟨e.trans f, K ∪ L, hK.union hL, union_subset hKU hLU, ?_, ?_, ?_⟩
  · intro x hx
    change f (e x) = x
    rw [hfix x (fun h => hx (Or.inl h))]
    exact jVK x (fun h => hx (Or.inr h))
  · change (f ∘ e) '' N.lK = C.cylinder.asu
    rw [image_comp, aaW]
    exact xSu
  · change (f ∘ e) '' C.carrier = C.carrier
    rw [image_comp, heU, hfU]
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
private theorem pQ4 {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s / 2) : s⁻¹ ^ 2 < r⁻¹ ^ 2 / 2 := by
  have hs : 0 < s / 2 := hr.trans_le hrs
  have hi : (s / 2)⁻¹ ≤ r⁻¹ := (inv_le_inv₀ hs hr).2 hrs
  have heq : (s / 2)⁻¹ = 2 * s⁻¹ := by rw [inv_div]; ring
  rw [heq] at hi
  have hs0 : 0 < s := by linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * s⁻¹) hi 2
  have hpos := sq_pos_of_pos (inv_pos.mpr hr)
  nlinarith
theorem xRB :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 / 200 ∧
      ∀ epsilon C a1Z : ℝ,
        anJ * epsilon ≤ tau → 0 < C →
        (∀ r₀ rho delta : ℝ, 0 < r₀ → 0 < rho → rho < r₀ → 0 < delta →
          ∃ h : ℝ, 0 < h ∧
            jV6.{u} epsilon C a1Z r₀ rho delta h) →
        Nonempty (c2Z.{u} epsilon C a1Z) := by
  obtain ⟨tau, kB, cQ, a85⟩ := pQZ.{u}
  refine ⟨tau, kB, cQ, ?_⟩
  intro epsilon C a1Z hepsilon hC dB5
  apply xW7 hC
  intro r₀ rho delta hr₀ jD iys hdelta
  let b := rho / (2 * C)
  let r := min (rho / 2) (b / 2)
  let eta := min delta tau
  let alpha := max (anJ * epsilon) eta
  have hb : 0 < b := div_pos jD (mul_pos (by norm_num) hC)
  have hr : 0 < r := lt_min (half_pos jD) (half_pos hb)
  have pQ5 : r ≤ rho / 2 := min_le_left _ _
  have dn7 : r ≤ b / 2 := min_le_right _ _
  have a2A : r < rho := pQ5.trans_lt (half_lt_self jD)
  have jh : 0 < eta := lt_min hdelta kB
  have d6l : eta ≤ delta := min_le_left _ _
  have l3T : eta ≤ tau := min_le_right _ _
  have xW9 : eta < 1 := l3T.trans_lt (cQ.trans_lt (by norm_num))
  have dnW : eta < 1 / 2 := l3T.trans_lt (cQ.trans_lt (by norm_num))
  have iyX : anJ * epsilon ≤ alpha := le_max_left _ _
  have iyY : eta ≤ alpha := le_max_right _ _
  have jrq : alpha ≤ tau := max_le hepsilon l3T
  have nW : rho⁻¹ ^ 2 < r⁻¹ ^ 2 / 2 := pQ4 hr pQ5
  have fq : b⁻¹ ^ 2 < r⁻¹ ^ 2 / 2 := pQ4 hr dn7
  obtain ⟨h0, hh0, hpoint⟩ := dB5 r₀ r eta hr₀ hr (a2A.trans iys) jh
  have xXa : h0 < r := (hpoint.1.trans (min_le_left _ _)).trans_lt (by
    calc
      r * eta < r * 1 := mul_lt_mul_of_pos_left xW9 hr
      _ = r := mul_one r)
  refine ⟨h0, hh0, ?_⟩
  intro a ha pQ6
  have j4 : a ≤ min (rho * delta) (rho / (2 * C)) :=
    pQ6.trans (hpoint.1.trans (min_le_min
      (mul_le_mul a2A.le d6l jh.le jD.le)
      (div_le_div_of_nonneg_right a2A.le (by positivity))))
  refine ⟨j4, ?_⟩
  intro F T M _ _ _ _ _ _ _ _ H ae8 he hconstant aVy Q horn hbound
  have hden : 0 < 2 * H.constant := mul_pos (by norm_num) H.an2
  obtain ⟨D⟩ := hpoint.2 H ae8 he hconstant aVy Q horn
    (l3P (div_pos hr hden)
      (div_le_div_of_nonneg_right a2A.le hden.le) hbound)
  by_cases heq : a = h0
  · subst a
    exact ⟨jV5 D H.an2 hr a2A.le jh d6l⟩
  have halt : a < h0 := lt_of_le_of_ne pQ6 heq
  have oW : h0⁻¹ ^ 2 < a⁻¹ ^ 2 :=
    pow_lt_pow_left₀ ((inv_lt_inv₀ hh0 ha).2 halt)
      (inv_nonneg.mpr hh0.le) (by decide)
  obtain ⟨N0, hN0, xXb, hR0, ⟨cut⟩⟩ := D.gIR
  have hclosure := xXc horn N0 cut dnW xXb
  have flh : cut.carrier ⊆ horn.carrier := by
    rw [cut.arX]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have xXd : r⁻¹ ^ 2 < (Q.extension.extended.connection T).aF N0.center := by
    rw [hR0]
    exact pow_lt_pow_left₀ ((inv_lt_inv₀ hr hh0).2 xXa)
      (inv_nonneg.mpr hr.le) (by decide)
  let s := insert N0.center cut.carrier
  have hs : IsPreconnected s := by
    have j8 : IsPreconnected cut.carrier := by
      rw [cut.arX]
      exact isPreconnected_connectedComponentIn
    exact j8.subset_closure (subset_insert _ _) (insert_subset hclosure subset_closure)
  have hsH : s ⊆ horn.carrier := insert_subset hN0 flh
  have hsR : ∀ z ∈ s, r⁻¹ ^ 2 <
      (Q.extension.extended.connection T).aF z := by
    intro z hz
    rcases hz with rfl | hz
    · exact xXd
    · exact lt_of_not_ge (fun xXe => disjoint_left.mp cut.ddK hz xXe)
  have bFu : ∀ z ∈ horn.aa4,
      (Q.extension.extended.connection T).aF z ≤ r⁻¹ ^ 2 / 2 := by
    intro z hz
    have bXe := hbound z hz
    rw [hconstant] at bXe
    exact bXe.trans fq.le
  have xXf : anJ * H.epsilon ≤ alpha := by
    simpa only [he] using iyX
  let seed := cTC N0 iyY
  have aqD : Nonempty (bcK horn seed rho) :=
    ⟨pQW (jV4 cut iyY) hr a2A.le⟩
  obtain ⟨x, hx, hxR⟩ := xXg Q cut hclosure
    (by rw [hR0]; exact oW)
  obtain ⟨Nx, hNx, xXh⟩ := D.gIQ x (flh hx) (by rw [hxR]; exact oW.le)
  have xXi : (cTC Nx iyY).center ∈ s := by
    change Nx.center ∈ s
    rw [hNx]
    exact mem_insert_of_mem _ hx
  obtain ⟨l3U⟩ := a85 horn xXf jrq nW.le bFu hs hsH hsR
    seed (by change N0.center ∈ insert N0.center cut.carrier; simp) aqD
      (cTC Nx iyY) xXi
  let xXj := pQX horn
    (cTC Nx iyY) Nx rfl l3U
  refine ⟨{
    h_pos := ha
    ecS := by simpa only [hconstant] using j4
    gIQ := ?_
    gIR := ?_ }⟩
  · intro y hy hRy
    obtain ⟨Ny, hNy, xXk⟩ := D.gIQ y hy (oW.le.trans hRy)
    exact ⟨cTC Ny d6l, hNy,
      (jV3 Ny d6l).trans xXk⟩
  · refine ⟨cTC Nx d6l, ?_,
      (jV3 Nx d6l).trans xXh, ?_,
      ⟨jV4 xXj d6l⟩⟩
    · change Nx.center ∈ horn.carrier
      rw [hNx]
      exact flh hx
    · change (Q.extension.extended.connection T).aF Nx.center = a⁻¹ ^ 2
      rw [hNx]
      exact hxR
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
namespace a5T
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {F : uO.{u}} {T : ℝ}
theorem pSI
    (R : a5T F T M) (t : ℝ) (ht : t ∈ Ico R.kQ T)
    (x : M) :
    R.inverse t ht '' connectedComponent (R.forward t ht x) = connectedComponent x := by
  let e : M ≃ₜ (F.slice t).carrier := {
    toFun := R.forward t ht
    invFun := R.inverse t ht
    left_inv := R.tA t ht
    right_inv := R.z7 t ht
    continuous_toFun := (R.aa6 t ht).continuous
    continuous_invFun := (R.yF t ht).continuous }
  change e.symm '' connectedComponent (e x) = connectedComponent x
  rw [e.symm.image_eq_preimage_symm, M48.preimage_connectedComponent]
  simp only [Homeomorph.symm_symm, e.symm_apply_apply]
end a5T
namespace aho
theorem izu
    {X : Type u} [Qa X] {U : Set X} (x : U)
    (hU : connectedComponent (x : X) ⊆ U) :
    connectedComponent x = Subtype.val ⁻¹' connectedComponent (x : X) := by
  apply subset_antisymm
  · intro y hy
    exact continuous_subtype_val.image_connectedComponent_subset x ⟨y, hy, rfl⟩
  · have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponent (x : X) : Set U) := by
      apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr hU]
      exact isPreconnected_connectedComponent
    exact hpre.subset_connectedComponent mem_connectedComponent
end aho
namespace zX
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pSJ
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t (ht : t ∈ Ico H.reference.kQ T), s ≤ t →
        ∀ N : aBD (F.metric t) (F.connection t) H.constant,
          H.reference.forward t ht x ∈ N.carrier →
          H.reference.inverse t ht '' N.carrier = connectedComponent (x : M) ∧
          connectedComponent (x : M) ⊆ H.reference.anV ∧
          connectedComponent x = Subtype.val ⁻¹' connectedComponent (x : M) ∧
          Qk (connectedComponent x) := by
  obtain ⟨A, hA, b0A, s, bcL, hsT, w7⟩ :=
    H.x1v g9 x.property
  refine ⟨s, bcL, hsT, ?_⟩
  intro t ht hst N hxN
  have o7 : H.reference.inverse t ht '' N.carrier = connectedComponent (x : M) := by
    have xO := connectedComponent_eq (N.arX ▸ hxN)
    rw [N.arX, xO]
    exact H.reference.pSI t ht x
  have hreg : connectedComponent (x : M) ⊆ H.reference.anV := by
    rw [← o7]
    exact subset_closure.trans ((w7 t ht hst N hxN).trans b0A)
  have yP := aho.izu x hreg
  refine ⟨o7, hreg, yP, ?_⟩
  rw [yP]
  apply Topology.IsInducing.subtypeVal.isCompact_preimage'
  · rw [← o7]
    exact N.compact.image (H.reference.yF t ht).continuous
  · rw [Subtype.range_coe]
    exact hreg
end zX
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aho
private theorem x5Z {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Qn ℝ ∞ f (Ioc a b))
    (aby : ∃ᶠ t in 𝓝[<] b, (1 / 2 : ℝ) * f t ^ 2 ≤ derivWithin f (Ioc a b) t) :
    (1 / 2 : ℝ) * f b ^ 2 ≤ derivWithin f (Ioc a b) b := by
  have hfilter : 𝓝[<] b ≤ 𝓝[Ioc a b] b := nhdsWithin_le_of_mem (Ioc_mem_nhdsLT hab)
  have hvalue : Tendsto f (𝓝[<] b) (𝓝 (f b)) :=
    (hf.continuousOn b ⟨hab, le_rfl⟩).mono_left hfilter
  have hderiv : Tendsto (derivWithin f (Ioc a b)) (𝓝[<] b)
      (𝓝 (derivWithin f (Ioc a b) b)) :=
    ((hf.continuousOn_derivWithin (uniqueDiffOn_Ioc a b) (by simp)) b
      ⟨hab, le_rfl⟩).mono_left hfilter
  exact le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (hvalue.pow 2)) hderiv aby
private theorem x50
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : Qn ℝ ∞ f (Ioc a b))
    (hpos : 0 < derivWithin f (Ioc a b) b) :
    ∃ s : ℝ, a < s ∧ s < b ∧ StrictMonoOn f (Ioc s b) := by
  have hfilter : 𝓝[<] b ≤ 𝓝[Ioc a b] b := nhdsWithin_le_of_mem (Ioc_mem_nhdsLT hab)
  have hderiv : Tendsto (derivWithin f (Ioc a b)) (𝓝[<] b)
      (𝓝 (derivWithin f (Ioc a b) b)) :=
    ((hf.continuousOn_derivWithin (uniqueDiffOn_Ioc a b) (by simp)) b
      ⟨hab, le_rfl⟩).mono_left hfilter
  obtain ⟨c, hcb, mo⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hderiv.eventually_const_lt hpos)
  obtain ⟨s, hs, hsb⟩ := exists_between (max_lt hcb hab)
  have has : a < s := (le_max_right c a).trans_lt hs
  have hcs : c < s := (le_max_left c a).trans_lt hs
  refine ⟨s, has, hsb, strictMonoOn_of_deriv_pos (convex_Ioc s b)
    (hf.continuousOn.mono (Ioc_subset_Ioc_left has.le)) ?_⟩
  intro t ht
  rw [interior_Ioc] at ht
  have h := mo ⟨hcs.trans ht.1, ht.2⟩
  change 0 < derivWithin f (Ioc a b) t at h
  rwa [derivWithin_of_mem_nhds (Ioc_mem_nhds (has.trans ht.1) ht.2)] at h
theorem x51
    (g9 : kD.{u}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ}
        (H : zX F T M), H.epsilon ≤ ε₀ →
        ∀ x : H.aej g9, 0 < (H.agV g9).aF x →
          (∀ s : ℝ, s < T → ∃ t : ℝ, ∃ ht : t ∈ Ioo H.reference.kQ T,
            s < t ∧ ∃ N : zS F t H.epsilon,
              N.center = H.reference.forward t ⟨ht.1.le, ht.2⟩ x) →
          let f := fun t => ((H.am8 g9).connection t).aF x
          (1 / 2 : ℝ) * (H.agV g9).aF x ^ 2 ≤
              derivWithin f (Ioc H.reference.kQ T) T ∧
            ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧ StrictMonoOn f (Ioc s T) := by
  obtain ⟨ε₀, hε₀, cQ, aby⟩ :=
    x5w g9
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H hε x hR aHH
  let f := fun t => ((H.am8 g9).connection t).aF x
  have hf : ContDiffOn ℝ ∞ f (Ioc H.reference.kQ T) :=
    ((g9.azp 3 (H.aej g9) _ (H.am8 g9)).comp
      (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun t ht => ⟨ht, mem_univ x⟩)).contDiffOn
  have izO : ∃ᶠ t in 𝓝[<] T,
      (1 / 2 : ℝ) * f t ^ 2 ≤ derivWithin f (Ioc H.reference.kQ T) t := by
    apply Filter.frequently_iff.mpr
    intro U hU
    obtain ⟨s, hsT, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
    obtain ⟨t, ht, hst, N, hcenter⟩ := aHH s hsT
    obtain ⟨d, hd, hbound⟩ := aby H ht N hε x hcenter
    have heq : f =ᶠ[𝓝 t] (fun z => H.reference.scalar z x) := by
      filter_upwards [Iio_mem_nhds ht.2] with z hz
      exact H.dVb g9 hz.ne x
    have hderiv : derivWithin f (Ioc H.reference.kQ T) t = d :=
      ((hd.congr_of_eventuallyEq heq).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Ioc _ _ t ⟨ht.1, ht.2.le⟩)
    have hvalue : f t = H.reference.scalar t x := H.dVb g9 ht.2.ne x
    refine ⟨t, hs ⟨hst, ht.2⟩, ?_⟩
    rw [hderiv, hvalue]
    exact hbound
  have yP := x5Z H.reference.ag9 hf izO
  have x52 : f T = (H.agV g9).aF x :=
    H.ec6 g9 x
  rw [x52] at yP
  have hpos : 0 < derivWithin f (Ioc H.reference.kQ T) T :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (sq_pos_of_pos hR)).trans_le yP
  exact ⟨yP, x50
    H.reference.ag9 hf hpos⟩
end PoincareMT.aho
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x6H
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qk A)
    {ε l : ℝ} (hε : 0 < ε) (cQ : ε ≤ 1 / 10000000000000) (hl : 0 < l) :
    ∀ᶠ t in 𝓝[<] T,
      ∀ N : d9 ((H.am8 g9).metric t),
        N.epsilon = ε → N.carrier ⊆ A →
        l ≤ N.connection.aF N.center →
        0 < (H.agV g9).aF N.center ∧
        ∀ x ∈ N.carrier,
          0 < (H.agV g9).aF x ∧
          (H.agV g9).aF x /
            (H.agV g9).aF N.center ≤ 2 ∧
          |(H.agV g9).aF x /
            (H.agV g9).aF N.center - 1| ≤
              2000000000004 * ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (H.eau g9 hA) (l * ε) (mul_pos hl hε),
    self_mem_nhdsWithin] with t lZ ht
  intro N hNe hNA jG
  have hs := sq_pos_of_pos N.iO
  have jg : N.scale ^ 2 * l ≤ 1 :=
    (mul_le_mul_of_nonneg_left jG hs.le).trans_eq N.fkm
  have yJ (x : H.aej g9) (hx : x ∈ N.carrier) :
      |N.scale ^ 2 * (H.agV g9).aF x -
        N.scale ^ 2 * N.connection.aF x| < ε := by
    have hq : N.connection.aF x = H.reference.scalar t x :=
      (N.connection.aMm ((H.am8 g9).connection t) x).trans
        (H.dVb g9 (ne_of_lt ht) x)
    have hh : |(H.agV g9).aF x -
        N.connection.aF x| < l * ε := by
      simpa only [Real.dist_eq, hq] using lZ x (hNA hx)
    rw [← mul_sub, abs_mul, abs_of_pos hs]
    exact (mul_lt_mul_of_pos_left hh hs).trans_le (by nlinarith)
  let d := N.scale ^ 2 * (H.agV g9).aF N.center
  have hd : |d - 1| < ε := by
    simpa only [N.fkm] using
      yJ N.center (N.abQ N.aay)
  have cOb : (1 / 2 : ℝ) < d := by linarith [(abs_lt.mp hd).1]
  have hQ : 0 < (H.agV g9).aF N.center := by
    have hp : 0 < d := by linarith
    exact (mul_pos_iff_of_pos_left hs).mp hp
  refine ⟨hQ, ?_⟩
  intro x hx
  let v := N.scale ^ 2 * (H.agV g9).aF x
  have hold := N.whc N.connection
    (show N.epsilon ≤ 1 / 1000000 by rw [hNe]; linarith) x hx
  rw [hNe] at hold
  have hv : |v - 1| ≤ 1000000000001 * ε := by
    have he := yJ x hx
    obtain ⟨hel, heu⟩ := abs_lt.mp he
    obtain ⟨hol, hou⟩ := abs_le.mp hold
    exact abs_le.mpr ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  have hR : 0 < (H.agV g9).aF x := by
    have alA : 0 < v := by linarith [(abs_le.mp hv).1]
    exact (mul_pos_iff_of_pos_left hs).mp alA
  have hratio : (H.agV g9).aF x /
      (H.agV g9).aF N.center = v / d := by
    dsimp [v, d]
    rw [mul_div_mul_left _ _ hs.ne']
  refine ⟨hR, ?_, ?_⟩
  · rw [hratio, div_le_iff₀ (by linarith : 0 < d)]
    linarith [(abs_le.mp hv).2, (abs_lt.mp hd).1]
  · rw [hratio, div_sub_one (by linarith : d ≠ 0), abs_div,
      abs_of_pos (by linarith : 0 < d), div_le_iff₀ (by linarith : 0 < d)]
    have hdiff : |v - d| ≤ 1000000000002 * ε := by
      obtain ⟨hvl, hvu⟩ := abs_le.mp hv
      obtain ⟨hdl, hdu⟩ := abs_lt.mp hd
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact hdiff.trans (by nlinarith)
end PoincareMT.zX
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.ae2
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {U : Set M}
omit [Qe (𝓡 3) ∞ M] [Qd M] [Qf M] [T2Space M] [T3Space M] in
private theorem pSk (Q : ae2 U) (side : Bool) :
    Disjoint (Q.tail side (1 / 2)) (Q.aN3 (!side) (1 / 2)) := by
  have kF : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  rw [disjoint_left]
  intro x hx hy
  have hx := ((Q.a3d side kF).mp hx).2
  have hy := ((Q.bDv (!side) kF).mp hy).2
  cases side <;> exact not_le_of_gt hx hy
omit [Qe (𝓡 3) ∞ M] [Qd M] [Qf M] [T2Space M] [T3Space M] in
private theorem x0z (Q : ae2 U) (side : Bool)
    {K : Set M} (hK : Qk K) (hKU : K ⊆ U) :
    ¬ Q.aN3 side (1 / 2) ⊆ K := by
  intro hsub
  have kF : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨δ, hδ, nW, tW, _, _⟩ := Q.cSx hK hKU
  have aBe : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ.1, by linarith [hδ.2]⟩
  have fn8 : 1 - δ ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hδ.1, hδ.2]
  cases side
  · obtain ⟨x, hx⟩ := (Q.bJe false aBe).nonempty
    have hx' := (Q.a3d false aBe).mp hx
    exact disjoint_left.mp nW hx (hsub ((Q.bDv false kF).mpr
      ⟨hx'.1, hx'.2.le.trans hδ.2.le⟩))
  · obtain ⟨x, hx⟩ := (Q.bJe true fn8).nonempty
    have hx' := (Q.a3d true fn8).mp hx
    have hxt : 1 - δ < (Q.inverse x).2 := hx'.2
    have aqE : δ < 1 / 2 := hδ.2
    exact disjoint_left.mp tW hx (hsub ((Q.bDv true kF).mpr
      ⟨hx'.1, by change 1 / 2 ≤ (Q.inverse x).2; linarith only [hxt, aqE]⟩))
omit [Qe (𝓡 3) ∞ M] [Qd M] [Qf M] [T2Space M] [T3Space M] in
theorem jWu (Q : ae2 U) (side : Bool)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {Y : Set M}
    (hY : IsClosed Y) (hYU : Y ⊆ U) (hsub : Q.aN3 side a ⊆ Y) :
    IsClosed (Q.aN3 side a) := by
  let S : Set ℝ := if side then Ici a else Iic a
  have hS : IsClosed S := by cases side <;> simp [S, isClosed_Ici, isClosed_Iic]
  have heq : Q.aN3 side a = Y ∩ (fun x => (Q.inverse x).2) ⁻¹' S := by
    ext x
    constructor
    · intro hx
      refine ⟨hsub hx, ?_⟩
      have hx := ((Q.bDv side ha).mp hx).2
      cases side <;> exact hx
    · rintro ⟨hxY, hx⟩
      apply (Q.bDv side ha).mpr
      refine ⟨hYU hxY, ?_⟩
      cases side <;> exact hx
  rw [heq]
  exact (Q.yF.continuousOn.snd.mono hYU).preimage_isClosed_of_isClosed hY hS
theorem pSl (Q P : ae2 U) (side : Bool)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hclosed : IsClosed (Q.aN3 side a))
    (hmid : P.asu ⊆ Q.aN3 side a) :
    ∃ bcM : Bool,
      IsClosed (P.aN3 bcM (1 / 2)) ∧
      P.aN3 bcM (1 / 2) ⊆ Q.aN3 side a ∧
      ∃ b ∈ Ioo (0 : ℝ) 1, Q.tail side b ⊆ P.aN3 bcM (1 / 2) := by
  have kF : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hYU : Q.aN3 side a ⊆ U := fun _ hx => ((Q.bDv side ha).mp hx).1
  have abY : U \ Q.aN3 side a = Q.tail (!side) a := by
    ext x
    rw [mem_sdiff, Q.bDv side ha, Q.a3d (!side) ha]
    cases side <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      constructor
    · rintro ⟨hxU, hx⟩
      exact ⟨hxU, lt_of_not_ge (fun hle => hx ⟨hxU, hle⟩)⟩
    · rintro ⟨hxU, hx⟩
      exact ⟨hxU, fun h => not_le_of_gt hx h.2⟩
    · rintro ⟨hxU, hx⟩
      exact ⟨hxU, lt_of_not_ge (fun hle => hx ⟨hxU, hle⟩)⟩
    · rintro ⟨hxU, hx⟩
      exact ⟨hxU, fun h => not_le_of_gt hx h.2⟩
  have x0B : IsConnected (U \ Q.aN3 side a) :=
    abY.symm ▸ Q.bJe (!side) ha
  have x0C : Disjoint (U \ Q.aN3 side a) P.asu :=
    disjoint_left.mpr fun _ hx hS => hx.2 (hmid hS)
  obtain ⟨σ, hσ⟩ := P.l4H x0B sdiff_subset kF x0C
  have hsub : P.aN3 (!σ) (1 / 2) ⊆ Q.aN3 side a := by
    intro x hx
    by_contra hxY
    exact disjoint_left.mp (pSk P σ)
      (hσ ⟨((P.bDv (!σ) kF).mp hx).1, hxY⟩) hx
  refine ⟨!σ, P.jWu (!σ) kF hclosed hYU hsub, hsub, ?_⟩
  have gI8 : P.asu ⊆ U := by
    rintro x ⟨z, hz, rfl⟩
    exact P.dpf ⟨mem_univ _, hz.2 ▸ kF⟩
  obtain ⟨δ, hδ, nW, tW, _, _⟩ :=
    Q.cSx (P.l4G kF) gI8
  let b : ℝ := if side then max (1 - δ) a else min δ a
  have hb : b ∈ Ioo (0 : ℝ) 1 := by
    cases side <;> dsimp [b]
    · exact ⟨lt_min hδ.1 ha.1, (min_le_right _ _).trans_lt ha.2⟩
    · exact ⟨ha.1.trans_le (le_max_right _ _), max_lt (by linarith [hδ.1]) ha.2⟩
  have kO : Disjoint (Q.tail side b) P.asu := by
    have hbase : Disjoint (Q.tail side (if side then 1 - δ else δ)) P.asu := by
      cases side
      · exact nW
      · exact tW
    apply hbase.mono_left
    intro x hx
    have hx := (Q.a3d side hb).mp hx
    have ht : (if side then 1 - δ else δ) ∈ Ioo (0 : ℝ) 1 := by
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        constructor <;> linarith [hδ.1, hδ.2]
    apply (Q.a3d side ht).mpr
    refine ⟨hx.1, ?_⟩
    cases side
    · exact hx.2.trans_le (min_le_left _ _)
    · exact (le_max_left _ _).trans_lt hx.2
  obtain ⟨τ, hτ⟩ := P.l4H (Q.bJe side hb)
    (Q.tail_subset side hb) kF kO
  have hneq : τ ≠ σ := by
    intro heq
    subst τ
    let K := Q.coordinate '' (univ ×ˢ Icc (min a b) (max a b))
    have hK : Qk K := Q.aOz (lt_min ha.1 hb.1) (max_lt ha.2 hb.2)
    have hKU : K ⊆ U := Q.eSt (lt_min ha.1 hb.1) (max_lt ha.2 hb.2)
    apply x0z P (!σ) hK hKU
    intro x hx
    have hxY := (Q.bDv side ha).mp (hsub hx)
    have hxnot : x ∉ Q.tail side b := fun ht =>
      disjoint_left.mp (pSk P σ) (hτ ht) hx
    have hxb : ¬ (if side then b < (Q.inverse x).2 else (Q.inverse x).2 < b) :=
      fun ht => hxnot ((Q.a3d side hb).mpr ⟨hxY.1, ht⟩)
    refine ⟨Q.inverse x, ⟨mem_univ _, ?_⟩, Q.z7 hxY.1⟩
    cases side
    · exact ⟨(min_le_right _ _).trans (le_of_not_gt hxb), hxY.2.trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans hxY.2, (le_of_not_gt hxb).trans (le_max_right _ _)⟩
  have heq : τ = !σ := by cases τ <;> cases σ <;> simp_all
  exact ⟨b, hb, fun x hx => P.jWs (!σ) kF (heq ▸ hτ hx)⟩
end PoincareMT.ae2
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ae2
def cb6 (side : Bool) (a t : ℝ) : ℝ :=
  if side then a + (1 - a) * t else a * (1 - t)
noncomputable def dqY (side : Bool) (a s : ℝ) : ℝ :=
  if side then (s - a) / (1 - a) else 1 - s / a
theorem pR4 (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    cb6 side a t ∈ if side then Ico a 1 else Ioc 0 a := by
  cases side
  · change 0 < a * (1 - t) ∧ a * (1 - t) ≤ a
    constructor
    · exact mul_pos ha.1 (sub_pos.mpr ht.2)
    · nlinarith [mul_nonneg ha.1.le ht.1]
  · change a ≤ a + (1 - a) * t ∧ a + (1 - a) * t < 1
    constructor
    · nlinarith [mul_nonneg (sub_pos.mpr ha.2).le ht.1]
    · nlinarith [mul_lt_mul_of_pos_left ht.2 (sub_pos.mpr ha.2)]
theorem l4I (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : cb6 side a t ∈ Ioo (0 : ℝ) 1 := by
  have h := pR4 side ha ht
  cases side
  · exact ⟨h.1, h.2.trans_lt ha.2⟩
  · exact ⟨ha.1.trans_le h.1, h.2⟩
theorem x0l (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ if side then Ico a 1 else Ioc 0 a) :
    dqY side a s ∈ Ico (0 : ℝ) 1 := by
  cases side
  · change 0 ≤ 1 - s / a ∧ 1 - s / a < 1
    constructor
    · exact sub_nonneg.mpr ((div_le_one ha.1).mpr hs.2)
    · linarith [div_pos hs.1 ha.1]
  · change 0 ≤ (s - a) / (1 - a) ∧ (s - a) / (1 - a) < 1
    exact ⟨div_nonneg (sub_nonneg.mpr hs.1) (sub_pos.mpr ha.2).le,
      (div_lt_one (sub_pos.mpr ha.2)).mpr (by linarith [hs.2])⟩
theorem pR5 (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (t : ℝ) : dqY side a (cb6 side a t) = t := by
  have ha0 := ne_of_gt ha.1
  have ha1 := ne_of_gt (sub_pos.mpr ha.2)
  cases side <;> dsimp [cb6, dqY] <;> field_simp <;> ring
theorem l4J (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (s : ℝ) : cb6 side a (dqY side a s) = s := by
  have ha0 := ne_of_gt ha.1
  have ha1 := ne_of_gt (sub_pos.mpr ha.2)
  cases side <;> dsimp [cb6, dqY] <;> field_simp <;> ring
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] {U : Set M}
def c25 (Q : ae2 U) (side : Bool) (a : ℝ) :
    e8 → M := fun z => Q.coordinate (z.1, cb6 side a z.2)
theorem x0m (Q : ae2 U) (side : Bool)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (z : aZ × Ico (0 : ℝ) 1) :
    Q.c25 side a (z.1, (z.2 : ℝ)) ∈ Q.aN3 side a := by
  exact ⟨(z.1, cb6 side a z.2), ⟨mem_univ _, pR4 side ha z.2.property⟩, rfl⟩
noncomputable def jWr (Q : ae2 U) (side : Bool)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    (aZ × Ico (0 : ℝ) 1) ≃ₜ Q.aN3 side a where
  toFun z := ⟨Q.c25 side a (z.1, (z.2 : ℝ)),
    Q.x0m side ha z⟩
  invFun x := ((Q.inverse x).1, ⟨dqY side a (Q.inverse x).2, by
    obtain ⟨hxU, hx⟩ := (Q.bDv side ha).mp x.property
    apply x0l side ha
    have hdom := (Q.auh x hxU).2
    cases side
    · exact ⟨hdom.1, hx⟩
    · exact ⟨hx, hdom.2⟩⟩)
  left_inv z := by
    have hz : (z.1, cb6 side a z.2) ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
      ⟨mem_univ _, l4I side ha z.2.property⟩
    apply Prod.ext
    · change (Q.inverse (Q.coordinate (z.1, cb6 side a z.2))).1 = z.1
      exact congrArg Prod.fst (Q.tA hz)
    · apply Subtype.ext
      change dqY side a
        (Q.inverse (Q.coordinate (z.1, cb6 side a z.2))).2 = z.2
      rw [Q.tA hz, pR5 side ha]
  right_inv x := by
    apply Subtype.ext
    change Q.coordinate ((Q.inverse x).1,
      cb6 side a (dqY side a (Q.inverse x).2)) = x
    rw [l4J side ha]
    exact Q.z7 ((Q.bDv side ha).mp x.property).1
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Q.av5.continuousOn.comp_continuous
    · cases side <;> dsimp [c25, cb6] <;> fun_prop
    · intro z
      exact ⟨mem_univ _, l4I side ha z.2.property⟩
  continuous_invFun := by
    have hQ : Qj (fun x : Q.aN3 side a => Q.inverse x) :=
      Q.yF.continuousOn.comp_continuous continuous_subtype_val
        (fun x => ((Q.bDv side ha).mp x.property).1)
    apply Continuous.prodMk hQ.fst
    apply Continuous.subtype_mk
    cases side <;> dsimp [dqY] <;> fun_prop
theorem pR6 (Q : ae2 U) (side : Bool)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (z : aZ × Ico (0 : ℝ) 1) :
    (Q.jWr side ha z : M) =
      Q.c25 side a (z.1, (z.2 : ℝ)) := rfl
theorem pR7 (Q : ae2 U) (side : Bool)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hclosed : IsClosed (Q.aN3 side a))
    {L : Set M} (hL : Qk L) :
    Qk {z : aZ × Ico (0 : ℝ) 1 |
      Q.c25 side a (z.1, (z.2 : ℝ)) ∈ L} := by
  exact (hclosed.isProperMap_subtypeVal.comp
    (Q.jWr side ha).isProperMap).isCompact_preimage hL
end PoincareMT.ae2
end
section
open Set TopologicalSpace Topology
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem pR8
    (U : Opens M) [Qs U] {Y : Set M}
    (hY : IsClosed Y) (hYU : Y ⊆ U)
    (abY : IsPreconnected ((U : Set M) \ Y))
    (hNU : N.carrier ⊆ U) (hSY : N.lK ⊆ Y) : N.IsSeparating := by
  let : LocallyPathConnectedSpace U :=
    ChartedSpace.locallyPathConnectedSpace (Qb ℝ (Fin 3)) U
  let F : axX N.epsilon → U := fun z => ⟨N.coordinate z, hNU (N.coordinate z).property⟩
  have bzN : Qj F :=
    (continuous_subtype_val.comp N.coordinate.continuous).subtype_mk _
  have aRc : IsOpenEmbedding F := by
    apply U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isOpenEmbedding_of_comp
      (f := F) ?_ bzN
    exact N.rO.isOpenEmbedding_subtypeVal.comp N.coordinate.isOpenEmbedding
  let S : Set U := Subtype.val ⁻¹' N.lK
  have ihS : range (fun y : aZ =>
      F (y, ⟨0, neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos),
        inv_pos.mpr N.epsilon_pos⟩)) = S := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      change (N.coordinate (q, ⟨0, _⟩) : M) ∈ N.lK
      rw [← N.fkp]
      exact ⟨q, rfl⟩
    · intro hx
      change (x : M) ∈ N.lK at hx
      obtain ⟨q, hq⟩ := N.fkp.symm ▸ hx
      exact ⟨q, Subtype.ext hq⟩
  obtain ⟨A, B, hA, hB, hAc, hBc, hdis, hcover, bkB, a6D, _, _⟩ :=
    N.x0n F aRc
  rw [ihS] at hcover bkB a6D
  have x0o : (U : Set M) ⊆ connectedComponent N.center :=
    (isConnected_iff_connectedSpace.mpr inferInstance).isPreconnected.subset_connectedComponent
      (hNU (N.abQ N.aay))
  have pR9 : ∀ D : Set U, D ⊆ Sᶜ →
      Subtype.val '' D ⊆ connectedComponent N.center \ N.lK := by
    rintro D hD x ⟨y, hy, rfl⟩
    exact ⟨x0o y.property, hD hy⟩
  have pSa : A ⊆ Sᶜ := hcover ▸ subset_union_left
  have pSb : B ⊆ Sᶜ := hcover ▸ subset_union_right
  have eMB (D O : Set U) (hD : IsOpen D) (a90 : D.Nonempty) (dA8 : O.Nonempty)
      (hDO : Disjoint D O) (x0p : D ⊆ Sᶜ) (x0q : O ⊆ Sᶜ)
      (cW : frontier D = S) (hDY : Subtype.val '' D ⊆ Y) : ¬ N.bAz := by
    intro hconn
    let D' : Set M := Subtype.val '' D
    have hD' : IsOpen D' := U.isOpen.isOpenMap_subtype_val _ hD
    have hcl : closure D' ⊆ U := (closure_minimal hDY hY).trans hYU
    have arA : frontier D' ⊆ N.lK := by
      intro x hx
      let y : U := ⟨x, hcl hx.1⟩
      have hy : y ∈ frontier D := by
        have heq := U.isOpen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
          continuous_subtype_val D'
        simpa only [D', Set.preimage_image_eq _ Subtype.val_injective] using
          (show y ∈ frontier (Subtype.val ⁻¹' D') from heq ▸ hx)
      exact (show y ∈ S from cW ▸ hy)
    have kO : Disjoint (connectedComponent N.center \ N.lK) (frontier D') :=
      disjoint_left.mpr fun x hx hxF => hx.2 (arA hxF)
    obtain ⟨x, hx⟩ := a90
    have aga : (x : M) ∈ interior D' := by
      rw [hD'.interior_eq]
      exact ⟨x, hx, rfl⟩
    have hsub := Poincare.Topology.beV
      hconn.isPreconnected kO
      ⟨x, pR9 D x0p ⟨x, hx, rfl⟩, aga⟩
    obtain ⟨y, hy⟩ := dA8
    obtain ⟨z, hz, heq⟩ := interior_subset (hsub (pR9 O x0q ⟨y, hy, rfl⟩))
    have hzy : z = y := Subtype.ext heq
    exact disjoint_left.mp hDO (hzy ▸ hz) hy
  let L : Set U := Subtype.val ⁻¹' ((U : Set M) \ Y)
  have hL : IsPreconnected L := by
    have himage : (Subtype.val : U → M) '' L = (U : Set M) \ Y := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hx.1⟩, hx, rfl⟩
    have hi : IsInducing (Subtype.val : U → M) := IsInducing.subtypeVal
    exact hi.isPreconnected_image.mp (himage.symm ▸ abY)
  have dQJ : L ⊆ A ∪ B := by
    intro x hx
    rw [hcover]
    exact fun hxS => hx.2 (hSY hxS)
  have hsep : ¬ N.bAz := by
    rcases hL.subset_or_subset hA hB hdis dQJ with hLA | hLB
    · apply eMB B A hB hBc.nonempty hAc.nonempty hdis.symm pSb pSa a6D
      rintro x ⟨y, hy, rfl⟩
      by_contra hyY
      exact disjoint_left.mp hdis (hLA ⟨y.property, hyY⟩) hy
    · apply eMB A B hA hAc.nonempty hBc.nonempty hdis pSa pSb bkB
      rintro x ⟨y, hy, rfl⟩
      by_contra hyY
      exact disjoint_left.mp hdis hy (hLB ⟨y.property, hyY⟩)
  exact N.l4K.mpr hsep
theorem pSc {U : Set M} (Q : ae2 U)
    (hU : IsOpen U) (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hclosed : IsClosed (Q.aN3 side a))
    (hNU : N.carrier ⊆ U) (hS : N.lK ⊆ Q.aN3 side a) :
    N.IsSeparating := by
  let Uo : Opens M := ⟨U, hU⟩
  let : Qs aZ :=
    Poincare.Topology.c2N (by simp)
  let : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by constructor <;> norm_num⟩
  let : Qs (aZ × Ioo (0 : ℝ) 1) :=
    ((ContinuousMap.HomotopyEquiv.refl aZ).prodCongr
      (ContractibleSpace.hequiv (Ioo (0 : ℝ) 1) Unit).some |>.trans
        (Homeomorph.prodUnique aZ Unit).toHomotopyEquiv).simplyConnectedSpace
  let : SimplyConnectedSpace Uo := Q.homeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  apply N.pR8 Uo hclosed
    (fun x hx => ((Q.bDv side ha).mp hx).1) ?_ hNU hS
  have heq : U \ Q.aN3 side a = Q.tail (!side) a := by
    ext x
    rw [mem_sdiff, Q.bDv side ha, Q.a3d (!side) ha]
    cases side <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      constructor
    · rintro ⟨hxU, hx⟩
      exact ⟨hxU, lt_of_not_ge (fun hle => hx ⟨hxU, hle⟩)⟩
    · rintro ⟨hxU, hx⟩
      exact ⟨hxU, fun h => not_le_of_gt hx h.2⟩
    · rintro ⟨hxU, hx⟩
      exact ⟨hxU, lt_of_not_ge (fun hle => hx ⟨hxU, hle⟩)⟩
    · rintro ⟨hxU, hx⟩
      exact ⟨hxU, fun h => not_le_of_gt hx h.2⟩
  change IsPreconnected (U \ Q.aN3 side a)
  rw [heq]
  exact (Q.bJe (!side) ha).isPreconnected
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped ContDiff Manifold Topology
universe u
namespace PoincareMT.d9
theorem pSe :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (N P : d9 g),
        N.epsilon ≤ ε₀ → P.epsilon ≤ ε₀ →
        ∀ {a : ℝ}, a ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹ →
        (∀ q : aZ, P.cO (q, a) ∈ N.carrier) →
          ∃ (D : Diffeomorph (𝓡 3) (𝓡 3) M M ∞) (K : Set M),
            Qk K ∧ K ⊆ N.carrier ∪ P.carrier ∧
            (∀ x, x ∉ K → D x = x) ∧
            D '' P.lK = N.lK := by
  obtain ⟨ε₀, hε₀, cQ, r7⟩ := gDf.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hN hP a ha hmem
  obtain ⟨h, hh, hdom, sO, _⟩ := r7 N P hN hP ha hmem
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
end PoincareMT.d9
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
theorem l7R (C : nJ g) :
    ∃ a : ℝ, a ∈ Ioo (-C.tZ.epsilon⁻¹) C.tZ.epsilon⁻¹ ∧
      ∀ q : aZ, C.tZ.cO (q, a) ∈ C.j9.carrier := by
  let B := C.tZ
  have he : 0 < B.epsilon⁻¹ := inv_pos.mpr B.epsilon_pos
  have hmem {a b t : ℝ} (ht : t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
      (hab : t ∈ Ioo a b) (q : aZ) :
      B.cO (q, t) ∈ B.region a b := by
    refine ⟨B.acj ⟨mem_univ _, ht⟩, ?_⟩
    rw [B.aib ⟨mem_univ _, ht⟩]
    exact hab
  rcases C.fZX with ⟨_, hp⟩ | ⟨_, hn⟩
  · have ht : B.epsilon⁻¹ / 2 ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
      constructor <;> linarith
    refine ⟨B.epsilon⁻¹ / 2, ht, fun q => hp (hmem ht ?_ q)⟩
    constructor <;> linarith
  · have ht : -B.epsilon⁻¹ / 2 ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
      constructor <;> linarith
    refine ⟨-B.epsilon⁻¹ / 2, ht, fun q => hn (hmem ht ?_ q)⟩
    constructor <;> linarith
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
theorem gJN (C : nJ g) :
    frontier C.carrier ⊆ frontier C.j9.carrier := by
  intro x hx
  have hout : x ∉ C.carrier := (C.rO.frontier_eq ▸ hx).2
  have hclosure : x ∈ C.vQ ∪ closure C.j9.carrier := by
    have h := frontier_subset_closure hx
    rwa [C.b1R, closure_union,
      C.eSu.closure_eq] at h
  have j6 : x ∈ closure C.j9.carrier := hclosure.resolve_left
    (fun lP => hout (C.a3e lP))
  rw [C.j9.rO.frontier_eq]
  exact ⟨j6, fun hmem => hout (C.aoh hmem)⟩
private theorem adr3
    (C : nJ g)
    (abH : closure (C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) ⊆
      C.carrier) :
    frontier C.carrier ⊆ closure (C.j9.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) := by
  have hinv : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  intro x hx
  have rP := C.j9.l7r
    (a := -C.epsilon⁻¹ / 2) (b := C.epsilon⁻¹ / 2)
    (by rw [C.afa]; linarith)
    (by rw [C.afa]; linarith)
    (C.gJN hx)
  rw [C.afa] at rP
  exact rP.resolve_left (fun hneg =>
    (C.rO.frontier_eq ▸ hx).2 (abH hneg))
omit [T2Space M] in
private theorem adr4 (C : nJ g) :
    (closure (C.j9.reversed.region
      (C.j9.reversed.epsilon⁻¹ / 2) C.j9.reversed.epsilon⁻¹) ∩
        C.tZ.lK).Nonempty := by
  refine ⟨C.tZ.center, ?_, C.tZ.aay⟩
  have fq : C.tZ.center ∈ C.aa4 :=
    C.ar5.symm ▸ C.tZ.aay
  simpa only [d9.a26, d9.b1u,
    C.afa, neg_div] using C.aUy fq
theorem rWk :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
          frontier C.carrier ⊆
            closure (C.j9.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) := by
  obtain ⟨ε₀, hε₀, cQ, kS⟩ :=
    d9.gDq.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε
  have j6 : C.j9.reversed.epsilon ≤ ε₀ := by
    simpa only [d9.a26, C.afa] using hε
  have heq : C.tZ.epsilon = C.j9.reversed.epsilon := by
    rw [d9.a26, C.aA0, C.afa]
  have abH := kS C.j9.reversed C.tZ j6 heq
    C.adr4
  have mTu : closure (C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) ⊆
      C.tZ.carrier := by
    simpa only [d9.a26, d9.b1u,
      C.afa, neg_div] using abH
  exact C.adr3
    (mTu.trans C.aEz)
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem adtH :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ},
        0 < ε → ε ≤ ε₀ → ∀ (C D : nJ g),
        C.epsilon = ε → D.epsilon = ε → C.carrier ⊆ D.carrier →
        Disjoint C.carrier D.aa4 → C.carrier ⊆ D.core := by
  obtain ⟨ε₀, hε₀, cQ, g1F⟩ := adr0.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε hεpos hε C D hC hD hCD hdis
  rcases D.e6E C.aNT.isPreconnected hdis with h | h
  · exact h
  · exfalso
    apply g1F hεpos hε C D.j9 hC (D.afa.trans hD)
    intro x hx
    by_contra hn
    apply h hx
    rw [D.al8]
    exact ⟨hCD hx, hn⟩
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
local notation "slab(" N ")" => d9.cO N ''
  (Set.prod univ (Icc (-(3 / 4 : ℝ) * (d9.epsilon N)⁻¹)
    ((3 / 4 : ℝ) * (d9.epsilon N)⁻¹)))
namespace d9
omit [Qd M] [Qf M] [T2Space M] [T3Space M] in
private theorem ntj (N : d9 g) {x : M} :
    x ∈ slab(N) ↔ x ∈ N.carrier ∧
      -(3 / 4 : ℝ) * N.epsilon⁻¹ ≤ (N.dD x).2 ∧
        (N.dD x).2 ≤ (3 / 4 : ℝ) * N.epsilon⁻¹ := by
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  exact N.bPx (by linarith) (by linarith)
omit [Qd M] [Qf M] [T2Space M] [T3Space M] in
theorem aduw (N N' : d9 g)
    (ars : N.carrier ∩ N'.carrier ⊆
      N.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹ ∩
        N'.region (-N'.epsilon⁻¹) (N'.epsilon⁻¹ / 2))
    (w7 :
      N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ slab(N') ∨
      N'.region (-N'.epsilon⁻¹) (-N'.epsilon⁻¹ / 2) ⊆ slab(N)) :
    N.carrier ∩ N'.carrier ⊆ slab(N) ∪ slab(N') := by
  intro x hx
  have jU := ars hx
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hL' : 0 < N'.epsilon⁻¹ := inv_pos.mpr N'.epsilon_pos
  rcases w7 with hright | hleft
  · by_cases mJ : (N.dD x).2 ≤ (3 / 4 : ℝ) * N.epsilon⁻¹
    · exact Or.inl ((ntj N).mpr ⟨hx.1, by linarith [jU.1.2.1], mJ⟩)
    · exact Or.inr (hright ⟨hx.1, by linarith, jU.1.2.2⟩)
  · by_cases mJ : -(3 / 4 : ℝ) * N'.epsilon⁻¹ ≤ (N'.dD x).2
    · exact Or.inr ((ntj N').mpr ⟨hx.2, mJ,
        by linarith [jU.2.2.2]⟩)
    · exact Or.inl (hleft ⟨hx.2, jU.2.2.1, by linarith⟩)
omit [Qd M] [Qf M] [T2Space M] [T3Space M] in
private theorem adux (N : d9 g) {x : M}
    (hx : x ∈ N.carrier) :
    x ∈ slab(N) ∨ x ∈ N.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ∨
      x ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have jU := (N.aa3 x hx).2
  by_cases hlo : -(3 / 4 : ℝ) * N.epsilon⁻¹ ≤ (N.dD x).2
  · by_cases hhi : (N.dD x).2 ≤ (3 / 4 : ℝ) * N.epsilon⁻¹
    · exact Or.inl ((ntj N).mpr ⟨hx, hlo, hhi⟩)
    · exact Or.inr (Or.inr ⟨hx, by linarith, jU.2⟩)
  · exact Or.inr (Or.inl ⟨hx, jU.1, by linarith⟩)
end d9
namespace aaz
variable {ε : ℝ} (C : aaz g ε)
omit [Qd M] [Qf M] [T2Space M] [T3Space M] in
theorem lE7
    (w7 : ∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
      (C.b9 i).region (ε⁻¹ / 2) ε⁻¹ ⊆ slab(C.b9 (i + 1)) ∨
      (C.b9 (i + 1)).region (-ε⁻¹) (-ε⁻¹ / 2) ⊆ slab(C.b9 i))
    {i : ℤ} (hi : i ∈ C.shape.active) {x : M} (hx : x ∈ (C.b9 i).carrier) :
    (∃ j ∈ C.shape.active, x ∈ slab(C.b9 j)) ∨
      (i - 1 ∉ C.shape.active ∧ x ∈ (C.b9 i).region (-ε⁻¹) (-ε⁻¹ / 2)) ∨
      (i + 1 ∉ C.shape.active ∧ x ∈ (C.b9 i).region (ε⁻¹ / 2) ε⁻¹) := by
  have adq (j : ℤ) (hj : j ∈ C.shape.active) (hj' : j + 1 ∈ C.shape.active) :
      (C.b9 j).carrier ∩ (C.b9 (j + 1)).carrier ⊆
        slab(C.b9 j) ∪ slab(C.b9 (j + 1)) := by
    apply (C.b9 j).aduw (C.b9 (j + 1))
    · simpa only [C.aaX j hj, C.aaX (j + 1) hj'] using
        C.aGi j hj hj'
    · simpa only [C.aaX j hj, C.aaX (j + 1) hj'] using w7 j hj hj'
  have hcases := d9.adux (C.b9 i) hx
  rw [C.aaX i hi] at hcases
  rcases hcases with lP | abH | mo
  · exact Or.inl ⟨i, hi, by simpa only [C.aaX i hi] using lP⟩
  · by_cases aeH : i - 1 ∈ C.shape.active
    · have hi' : i - 1 + 1 ∈ C.shape.active := by simpa using hi
      have hneg := (C.aBY (i - 1) aeH hi').2
      have hover := adq (i - 1) aeH hi'
      simp only [sub_add_cancel] at hneg hover
      rcases hover ⟨hneg abH, hx⟩ with h | h
      · exact Or.inl ⟨i - 1, aeH, h⟩
      · exact Or.inl ⟨i, hi, h⟩
    · exact Or.inr (Or.inl ⟨aeH, abH⟩)
  · by_cases hnext : i + 1 ∈ C.shape.active
    · have hpos := (C.aBY i hi hnext).1
      rcases adq i hi hnext ⟨hx, hpos mo⟩ with h | h
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inl ⟨i + 1, hnext, h⟩
    · exact Or.inr (Or.inr ⟨hnext, mo⟩)
end aaz
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem addo
    (hS : ca5) (hD : cgn)
    {M : Type u} [Qa M] [Qc E3 M]
    [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C1 C2 : bnP g)
    (ggz : C1.aqJ = bkU.euclidean)
    (eFk : C2.aqJ = bkU.euclidean)
    (hcompact : Qk (C1.carrier ∪ C2.carrier)) :
    Nonempty (aDp .bFK
      (C1.carrier ∪ C2.carrier)) := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let U : TopologicalSpace.Opens M :=
    ⟨C1.carrier ∪ C2.carrier, C1.rO.union C2.rO⟩
  obtain ⟨F⟩ := adfI
    hS hD C1 C2 ggz eFk hcompact
  let : Qr vG := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  have hconnected : Qr U :=
    F.toHomeomorph.connectedSpace_iff.mpr inferInstance
  exact aDp.kwk
    .bFK U hcompact (isConnected_iff_connectedSpace.mpr hconnected)
    F.toHomeomorph ⟨F⟩
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem l4v :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon ≤ ε₀ →
        ∀ {a : ℝ}, a ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹ →
        (∀ q : aZ, P.cO (q, a) ∈ N.carrier) →
          ∃ (e : M ≃ₜ M) (K : Set M), Qk K ∧ K ⊆ N.carrier ∪ P.carrier ∧
            (∀ x, x ∉ K → e x = x) ∧
            e '' connectedComponent P.center = connectedComponent N.center ∧
            e '' P.lK = N.lK := by
  obtain ⟨ε₀, hε₀, cQ, r7⟩ := lFE.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hN hP a ha hmem
  obtain ⟨h, hh, hdom, sO⟩ := r7 N P hN hP ha hmem
  obtain ⟨r, hr, hrN, hbound⟩ := N.bPw h hh hdom
  obtain ⟨s, hs, hsP, aHQ⟩ :=
    P.bPw (fun _ => a) continuous_const (fun _ => ha)
  let eN := N.bv1 hr hrN h hh hbound
  let eP := P.bv1 hs hsP (fun _ => a) continuous_const aHQ
  have iyG : eN '' N.lK =
      range (fun q : aZ => P.cO (q, a)) :=
    (N.b1S hr hrN h hh hbound).trans sO.symm
  have fn4 : eP '' P.lK =
      range (fun q : aZ => P.cO (q, a)) :=
    P.b1S hs hsP (fun _ => a) continuous_const aHQ
  have xO : connectedComponent P.center = connectedComponent N.center := by
    let q := (P.dD P.center).1
    have hxP : P.cO (q, a) ∈ P.carrier :=
      P.acj ⟨mem_univ q, ha⟩
    exact (connectedComponent_eq (P.bhJ hxP)).trans
      (connectedComponent_eq (N.bhJ (hmem q))).symm
  refine ⟨eP.trans eN.symm, N.bTF r ∪ P.bTF s,
    (N.dDv hrN).union (P.dDv hsP),
    union_subset_union (N.bAR hrN) (P.bAR hsP),
    ?_, ?_, ?_⟩
  · intro x hx
    have hxN : x ∉ N.bTF r := fun h => hx (Or.inl h)
    have hxP : x ∉ P.bTF s := fun h => hx (Or.inr h)
    have ec1 : eP x = x :=
      P.bXx hs hsP (fun _ => a) continuous_const aHQ hxP
    have l4l : eN x = x := N.bXx hr hrN h hh hbound hxN
    change eN.symm (eP x) = x
    rw [ec1]
    exact eN.symm_apply_eq.mpr l4l.symm
  · change (eN.symm ∘ eP) '' connectedComponent P.center = connectedComponent N.center
    rw [image_comp]
    have ac6W : eP '' connectedComponent P.center = connectedComponent P.center :=
      P.jWf hs hsP (fun _ => a) continuous_const aHQ _
    have lqP : eN '' connectedComponent P.center = connectedComponent P.center :=
      N.jWf hr hrN h hh hbound _
    rw [ac6W]
    calc
      eN.symm '' connectedComponent P.center =
          eN.symm '' (eN '' connectedComponent P.center) :=
        congrArg (fun A => eN.symm '' A) lqP.symm
      _ = connectedComponent P.center := eN.toEquiv.symm_image_image _
      _ = connectedComponent N.center := xO
  · change (eN.symm ∘ eP) '' P.lK = N.lK
    rw [image_comp, fn4, ← iyG]
    exact eN.toEquiv.symm_image_image _
theorem nmZ :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon ≤ ε₀ →
        ∀ {a : ℝ}, a ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹ →
        (∀ q : aZ, P.cO (q, a) ∈ N.carrier) →
          (P.IsSeparating ↔ N.IsSeparating) ∧
            (P.bAz ↔ N.bAz) := by
  obtain ⟨ε₀, hε₀, cQ, aeF⟩ := l4v.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hN hP a ha hmem
  obtain ⟨e, _, _, _, _, xO, aaW⟩ := aeF N P hN hP ha hmem
  exact ⟨P.dqT N e xO aaW,
    P.rOE N e xO aaW⟩
end PoincareMT.d9
end
