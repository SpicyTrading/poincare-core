/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.LocallyFinite
import PoincareCore.Part387
import PoincareCore.Part388
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => TangentSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => ConnectedSpace
local notation:max "Qj" => MeasurableSpace
local notation:max "Qk" => TendstoUniformlyOn
local notation:max "Ql" => ContDiffOn
local notation:max "Qm" => PartialDiffeomorph
local notation:max "Qn" => Continuous
local notation:max "Qo" => BorelSpace
local notation:max "Qp" => ContMDiff
local notation:max "Qq" => ContDiffAt
local notation:max "Qr" => ContMDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace PoincareMT
open aqW Proofs.lT
theorem jvB {epsilon R H : ℝ}
    (hepsilon : 0 < epsilon) (hRH : R ≤ H) {P : aW → Prop}
    (hP : ∀ᵐ z ∂volume.restrict (closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}), P z) :
    ∀ᵐ r ∂volume.restrict (Icc epsilon R),
      ∀ᵐ theta ∂volume.restrict (Icc (0 : ℝ) Real.pi), P (r • lO theta) := by
  let rho := volume.restrict (Icc epsilon R)
  let nu := volume.restrict (Icc (0 : ℝ) Real.pi)
  let K := closedBall (0 : aW) H ∩ {z | 0 ≤ z 1}
  have hK : MeasurableSet K := measurableSet_closedBall.inter
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet
  have hm := (csr (0 : aW)).measurable
  have hangle : Icc (0 : ℝ) Real.pi ⊆ Icc (-Real.pi) Real.pi :=
    Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl
  have hdom : Measure.map (ad2 0) (rho.prod nu) ≤
      (ENNReal.ofReal epsilon)⁻¹ • (volume : Measure aW) :=
    (Measure.map_mono (Measure.prod_mono le_rfl
      (Measure.restrict_mono hangle le_rfl)) hm).trans (eL8 0 hepsilon)
  have hall : ∀ᵐ z : aW ∂volume, z ∈ K → P z := (ae_restrict_iff' hK).mp hP
  have hpull := ae_of_ae_map hm.aemeasurable
    (ae_mono hdom (Measure.ae_smul_measure hall (ENNReal.ofReal epsilon)⁻¹))
  have hmem : ∀ᵐ p ∂rho.prod nu,
      p ∈ Icc epsilon R ×ˢ Icc (0 : ℝ) Real.pi := by
    dsimp only [rho, nu]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  suffices h : ∀ᵐ p ∂rho.prod nu, P (p.1 • lO p.2) from
    Measure.ae_ae_of_ae_prod h
  filter_upwards [hpull, hmem] with p hp hpm
  have hr : 0 ≤ p.1 := hepsilon.le.trans hpm.1.1
  have hz : ad2 0 p ∈ K := by
    constructor
    · rw [mem_closedBall_zero_iff]
      simpa only [ad2, zero_add, norm_smul, Real.norm_of_nonneg hr,
        amC, mul_one] using hpm.1.2.trans hRH
    · change 0 ≤ (0 + p.1 • lO p.2) 1
      simp only [zero_add, PiLp.smul_apply, smul_eq_mul, lO,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact mul_nonneg hr (Real.sin_nonneg_of_mem_Icc hpm.2)
  simpa only [ad2, zero_add] using hp hz
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric Complex
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
open amO atB ak2
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem uwM (A : agw g c0 c1)
    {r : ℝ} (hr : 0 < r) (x : ℝ) (upper : Bool)
    (hAi : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (gE : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (DE : aO gE)
    {R : ℝ} (hR1 : R < 1) :
    let a := g8 x (if upper then 1 else 0)
    let q := chartAt (EuclideanSpace ℝ (Fin n)) (A.map a)
    let P := bSH r hr.ne' upper x
    let H := q ∘ A.map ∘ P
    let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
    let W := ball (0 : ℂ) R ∩ {z | 0 < z.im}
    let V := fun z => bdK (gE.jd (H z))
      (aEQ H R z)
    let rho := fun p => xZ g A.map p 0 0
    MapsTo (A.map ∘ P) K q.source → ContDiffOn ℝ ∞ H W →
      (∀ z ∈ K, gE.jd =ᶠ[𝓝 (H z)] g.c7 q.symm) →
      (∀ z ∈ K, let L := fderivWithin ℝ H K z
        gE.inner (H z) (L 1) (L 1) = gE.inner (H z) (L I) (L I) ∧
          gE.inner (H z) (L 1) (L I) = 0) →
      ∀ z ∈ W, gE.inner (H z) (V z).1 (V z).1 = 1 →
        0 < rho (P z) ∧
        gE.inner (H z) (awK DE H (fun w => (V w).1) z 1) (V z).2 =
          (if upper then 1 else -1) *
            fderiv ℝ (fun p => Real.log (rho p)) (P z)
              (EuclideanSpace.basisFun (Fin 2) ℝ 1) / 2 := by
  let a := g8 x (if upper then 1 else 0)
  let q := chartAt (EuclideanSpace ℝ (Fin n)) (A.map a)
  let e := dP8 r hr.ne' upper
  let P := bSH r hr.ne' upper x
  let H := q ∘ A.map ∘ P
  let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
  let W := ball (0 : ℂ) R ∩ {z | 0 < z.im}
  let rho := fun p => xZ g A.map p 0 0
  let lam := fun z => gE.inner (H z) (fderiv ℝ H z 1) (fderiv ℝ H z 1)
  change MapsTo (A.map ∘ P) K q.source → ContDiffOn ℝ ∞ H W → _
  intro hsource hH d7 abP z hz hunit
  have hWK : W ⊆ K := fun w hw =>
    ⟨ball_subset_closedBall hw.1, (show 0 < w.im from hw.2).le⟩
  have hPW := oBw r x hr.ne' hR1 upper
  have aq3 (w : ℂ) (hw : w ∈ W) : lam w = r ^ 2 * rho (P w) := by
    have hh := uwN g (A.map a) e a
      ((hAi.contMDiffAt (bWt.mem_nhds (hPW hw))).mdifferentiableAt
        (by simp)) (hsource (hWK hw)) (d7 w (hWK hw)).self_of_nhds 1 1
    rw [laO] at hh
    simpa only [lam, H, Function.comp_def, P, bSH, e, a,
      rho, xZ, map_smul, smul_apply, smul_eq_mul, pow_two, mul_assoc] using hh
  obtain ⟨hpos, aeS⟩ := uvz DE hH abP hz hunit
  have jD : 0 < rho (P z) := by
    change 0 < lam z at hpos
    rw [aq3 z hz] at hpos
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hr)).mp hpos
  have hEq : lam =ᶠ[𝓝 z] fun w => r ^ 2 * rho (P w) := by
    filter_upwards [(isOpen_ball.inter (isOpen_lt continuous_const continuous_im)).mem_nhds hz]
      with w hw
    exact aq3 w hw
  have hD : DifferentiableAt ℝ rho (P z) :=
    (eqY
      (hAi.contMDiffAt (bWt.mem_nhds (hPW hz))) 0 0).differentiableAt
        (by simp)
  have hlog := oBu e a (pow_ne_zero 2 hr.ne') hD jD.ne' hEq I
  change fderiv ℝ (fun w => Real.log (lam w)) z I =
    fderiv ℝ (fun p => Real.log (rho p)) (P z) (e I) at hlog
  refine ⟨jD, aeS.trans ?_⟩
  change -fderiv ℝ (fun w => Real.log (lam w)) z I / 2 = _
  rw [hlog, h8s]
  cases upper <;> simp only [P, rho, Bool.false_eq_true, if_false, if_true, map_neg,
    neg_neg, one_mul, neg_one_mul]
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric Complex
open scoped Topology ContDiff
namespace PoincareMT.M64
open ak2 atB
theorem uv3 {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    {H T N : ℂ → Qa ℝ (Fin n)} {U : Set ℂ} (hU : IsOpen U)
    (hH : Ql ℝ 1 H U) (hT : Ql ℝ 1 T U) (hN : Qg N U) :
    Qg (fun z => g.inner (H z)
      (awK D H T z 1) (N z)) U := by
  have hG : Qg (fun z => g.jd (H z)) U :=
    (contDiff_iff_contDiffAt.mpr g.afL).continuous.comp_continuousOn
      hH.continuousOn
  have hDH : Qg (fun z => fderiv ℝ H z 1) U :=
    ((hH.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn).clm_apply continuousOn_const
  have hDT : Qg (fun z => fderiv ℝ T z 1) U :=
    ((hT.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn).clm_apply continuousOn_const
  have ahj : Qg (fun z => ajw D (H z)) U :=
    (bEz D).continuous.comp_continuousOn hH.continuousOn
  exact (hG.clm_apply (hDT.add ((ahj.clm_apply hDH).clm_apply hT.continuousOn))).clm_apply hN
theorem uv4 {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    {H : ℂ → Qa ℝ (Fin n)}
    {V : ℂ → Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    {R e : ℝ} (hR : 0 < R) (heR : e ≤ R)
    (hH : Ql ℝ 1 H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}))
    (hV : Qg V (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}))
    (hT : ∀ t ∈ Icc (-e) e, Qq ℝ 1 (fun s : ℝ => (V (s : ℂ)).1) t) :
    Qg (fun t : ℝ => g.inner (H (t : ℂ))
      (deriv (fun s : ℝ => (V (s : ℂ)).1) t +
        ajw D (H (t : ℂ))
          (fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) (t : ℂ) 1)
          (V (t : ℂ)).1) (V (t : ℂ)).2) (Icc (-e) e) := by
  let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
  let J := Icc (-e) e
  have hmap : MapsTo (fun t : ℝ => (t : ℂ)) J K := by
    intro t ht
    refine ⟨mem_closedBall_zero_iff.mpr ?_, by simp⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans heR
  have hH0 : Qg (fun t : ℝ => H (t : ℂ)) J :=
    hH.continuousOn.comp continuous_ofReal.continuousOn hmap
  have hV0 : Qg (fun t : ℝ => V (t : ℂ)) J :=
    hV.comp continuous_ofReal.continuousOn hmap
  have hD := hH.continuousOn_fderivWithin (bsY hR).2.2.1 le_rfl
  have k2S : Qg (fun t : ℝ => fderivWithin ℝ H K (t : ℂ) 1) J :=
    (hD.clm_apply continuousOn_const).comp continuous_ofReal.continuousOn hmap
  have hDT : Qg (deriv (fun s : ℝ => (V (s : ℂ)).1)) J := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    simpa only [fderiv_apply_one_eq_deriv] using
      (((hT t ht).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
        (continuousAt_const (x := t) (y := (1 : ℝ))))
  have hG : Qg (fun t : ℝ => g.jd (H (t : ℂ))) J :=
    (contDiff_iff_contDiffAt.mpr g.afL).continuous.comp_continuousOn
      hH0
  have ahj : Qg (fun t : ℝ => ajw D (H (t : ℂ))) J :=
    (bEz D).continuous.comp_continuousOn hH0
  exact (hG.clm_apply (hDT.add ((ahj.clm_apply k2S).clm_apply hV0.fst))).clm_apply hV0.snd
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric Complex MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.M64
open ak2 atB
theorem uwr {ι : Type*} [Finite ι] {n : ℕ}
    (g : ι → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    (D : ∀ i, aO (g i))
    (H : ι → ℂ → EuclideanSpace ℝ (Fin n))
    (F : ι → ℂ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (w : ι → ℂ → ℝ) (R e C a b : ι → ℝ)
    (he : ∀ i, 0 < e i) (heR : ∀ i, 2 * e i < R i) (hC : ∀ i, 0 ≤ C i)
    (hab : ∀ i, a i ≤ b i) (hcell : ∀ i, Icc (a i) (b i) ⊆ Icc (-(e i)) (e i))
    (hH : ∀ i, ContDiffOn ℝ 1 (H i) (closedBall (0 : ℂ) (R i) ∩ {z | 0 ≤ z.im}))
    (hw : ∀ i, ContDiffOn ℝ 1 (w i) (closedBall (0 : ℂ) (R i) ∩ {z | 0 ≤ z.im}))
    (hF : ∀ i, ContinuousOn (F i) (closedBall (0 : ℂ) (R i) ∩ {z | 0 ≤ z.im}))
    (hF1 : ∀ i, ContDiffOn ℝ 1 (F i) (ball (0 : ℂ) (R i) ∩ {z | 0 < z.im}))
    (hDF : ∀ i, MemLp (fun z => fderiv ℝ (F i) z 1)
      2 (volume.restrict (ball (0 : ℂ) (R i) ∩ {z | 0 < z.im})))
    (hT0 : ∀ i, ∀ t ∈ Icc (-(e i)) (e i),
      ContDiffAt ℝ 1 (fun s : ℝ => (F i (s : ℂ)).1) t)
    (aru : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (R i) ∩ {z | 0 ≤ z.im},
      ∀ y ∈ closedBall (0 : ℂ) (R i) ∩ {z | 0 ≤ z.im},
        ‖F i z - F i y‖ ≤ C i * Real.sqrt ‖z - y‖) :
    ∃ delta : ℝ, 0 < delta ∧ (∀ i, delta < e i) ∧
      ∃ h : ℕ → ℝ, (∀ k, h k ∈ Ioo (0 : ℝ) delta) ∧ Tendsto h atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun k => ∫ t in (a i)..(b i),
          let z := (t : ℂ) + (h k : ℂ) * I
          w i z * (g i).inner (H i z)
            (awK (D i) (H i) (fun z => (F i z).1) z 1) (F i z).2) atTop
          (𝓝 (∫ t in (a i)..(b i), w i (t : ℂ) * (g i).inner (H i (t : ℂ))
            (deriv (fun s : ℝ => (F i (s : ℂ)).1) t +
              ajw (D i) (H i (t : ℂ))
                (fderivWithin ℝ (H i) (closedBall (0 : ℂ) (R i) ∩ {z | 0 ≤ z.im})
                  (t : ℂ) 1) (F i (t : ℂ)).1) (F i (t : ℂ)).2)) := by
  have iJ : ∀ᶠ d : ℝ in 𝓝 0, ∀ i, d < e i :=
    eventually_all.mpr (fun i => gt_mem_nhds (he i))
  obtain ⟨rho, jD, hsub⟩ := nhds_basis_closedBall.mem_iff.mp iJ
  let delta := rho / 2
  have hd : 0 < delta := half_pos jD
  have hde : ∀ i, delta < e i := hsub (mem_closedBall_zero_iff.mpr (by
    rw [Real.norm_eq_abs, abs_of_pos hd]
    dsimp only [delta]
    linarith))
  let K := fun i => closedBall (0 : ℂ) (R i) ∩ {z | 0 ≤ z.im}
  let W := fun i => ball (0 : ℂ) (R i) ∩ {z | 0 < z.im}
  have hR (i : ι) : 0 < R i := (by linarith [he i] : 0 < 2 * e i).trans (heR i)
  have hWK (i : ι) : W i ⊆ K i := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  have afm (i : ι) (t : ℝ) (ht : t ∈ Icc (a i) (b i))
      (h : ℝ) (hh : h ∈ Icc (0 : ℝ) delta) : (t : ℂ) + (h : ℂ) * I ∈ K i := by
    refine ⟨mem_closedBall_zero_iff.mpr (laG (heR i) (hcell i ht)
      ⟨hh.1, hh.2.trans (hde i).le⟩).le, ?_⟩
    simpa using hh.1
  have eLZ (i : ι) (t : ℝ) (ht : t ∈ Icc (a i) (b i))
      (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) delta) : (t : ℂ) + (h : ℂ) * I ∈ W i := by
    refine ⟨mem_ball_zero_iff.mpr (laG (heR i) (hcell i ht)
      ⟨hh.1.le, hh.2.le.trans (hde i).le⟩), ?_⟩
    simpa using hh.1
  have hDN (i : ι) : MemLp (fun z => fderiv ℝ (fun y => (F i y).2) z 1)
      2 (volume.restrict (K i ∩ W i)) := by
    rw [inter_eq_right.mpr (hWK i)]
    have hp := (hDF i).continuousLinearMap_comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    apply hp.ae_eq
    filter_upwards [ae_restrict_mem ((bsY (hR i)).1.measurableSet)]
      with z hz
    have hzD := ((hF1 i).contDiffAt
      ((bsY (hR i)).1.mem_nhds hz)).differentiableAt one_ne_zero
    simpa using congrArg (fun L => L (1 : ℂ)) hzD.hasFDerivAt.snd.fderiv.symm
  refine ⟨delta, hd, hde, ?_⟩
  apply olM g D H
    (fun i z => (F i z).1) (fun i z => (F i z).2) w
    (fun i => (isCompact_closedBall (0 : ℂ) (R i)).inter_right
      (isClosed_le continuous_const continuous_im))
    (fun i => (bsY (hR i)).2.2.1)
    (fun i => (bsY (hR i)).1) hWK hH hw
    (fun i => (hF i).fst) (fun i => (hF1 i).fst)
    (fun i => (hF i).snd) (fun i => (hF1 i).snd) hDN
    a b C hd hab hC afm eLZ (fun i t ht => hT0 i t (hcell i ht))
  intro i z hz y hy
  exact (norm_fst_le (F i z - F i y)).trans (aru i z hz y hy)
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set MeasureTheory
open scoped ContDiff
namespace PoincareMT.M64
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem uvT
    {lo hi : ℝ} (hlh : lo ≤ hi) {O : Set aW} (hO : IsOpen O)
    (hdom : cZ3 lo hi ⊆ O) {J0 J1 : aW → E}
    (hJ0 : Ql ℝ 1 J0 O) (hJ1 : Ql ℝ 1 J1 O) :
    (∫ p in cZ3 lo hi,
      fderiv ℝ J0 p (EuclideanSpace.single (0 : Fin 2) 1) +
        fderiv ℝ J1 p (EuclideanSpace.single (1 : Fin 2) 1)) =
      ((∫ x in (0 : ℝ)..c9, J1 (g8 x hi)) -
        ∫ x in (0 : ℝ)..c9, J1 (g8 x lo)) +
      ((∫ y in lo..hi, J0 (g8 c9 y)) -
        ∫ y in lo..hi, J0 (g8 0 y)) := by
  let L : (ℝ × ℝ) →L[ℝ] aW :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  have hL (q : ℝ × ℝ) : L q = g8 q.1 q.2 := by
    ext i
    fin_cases i <;> simp [L, g8]
  have hL0 : L (1, 0) = EuclideanSpace.single (0 : Fin 2) 1 := by simp [L]
  have hL1 : L (0, 1) = EuclideanSpace.single (1 : Fin 2) 1 := by simp [L]
  let D := fun p => fderiv ℝ J0 p (EuclideanSpace.single (0 : Fin 2) 1) +
    fderiv ℝ J1 p (EuclideanSpace.single (1 : Fin 2) 1)
  have hclosed (q : ℝ × ℝ) (hq : q ∈ Icc ((0 : ℝ), lo) (c9, hi)) :
      L q ∈ cZ3 lo hi := by
    rw [hL]
    exact ⟨hq.1.1, hq.2.1, hq.1.2, hq.2.2⟩
  have hopen (q : ℝ × ℝ) (hq : q ∈ Ioo (0 : ℝ) c9 ×ˢ Ioo lo hi) : L q ∈ O :=
    hdom (hclosed q ⟨⟨hq.1.1.le, hq.2.1.le⟩, hq.1.2.le, hq.2.2.le⟩)
  have hD0 := (hJ0.fderiv_of_isOpen hO (m := 0) (by norm_num)).continuousOn
  have hD1 := (hJ1.fderiv_of_isOpen hO (m := 0) (by norm_num)).continuousOn
  have hDc : Qg D O :=
    (hD0.clm_apply continuousOn_const).add (hD1.clm_apply continuousOn_const)
  have hDi : IntegrableOn D (cZ3 lo hi) volume :=
    (hDc.mono hdom).integrableOn_compact (laJ lo hi)
  have hpi : IntegrableOn (fun q : ℝ × ℝ => D (L q))
      (Icc ((0 : ℝ), lo) (c9, hi)) volume := by
    change Integrable _ (volume.restrict _)
    simpa only [Function.comp_def, hL] using
      (oBe lo hi).integrable_comp_of_integrable hDi
  have hd0 (q : ℝ × ℝ) (hq : q ∈ Ioo (0 : ℝ) c9 ×ˢ Ioo lo hi) :=
    (hJ0.contDiffAt (hO.mem_nhds (hopen q hq))).differentiableAt one_ne_zero
  have hd1 (q : ℝ × ℝ) (hq : q ∈ Ioo (0 : ℝ) c9 ×ˢ Ioo lo hi) :=
    (hJ1.contDiffAt (hO.mem_nhds (hopen q hq))).differentiableAt one_ne_zero
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun q => J0 (L q)) (fun q => J1 (L q))
    (fun q => (fderiv ℝ J0 (L q)).comp L) (fun q => (fderiv ℝ J1 (L q)).comp L)
    ((0 : ℝ), lo) (c9, hi)
    (show ((0 : ℝ), lo) ≤ (c9, hi) from
      ⟨by unfold c9; positivity, hlh⟩)
    (hJ0.continuousOn.comp L.continuous.continuousOn (fun q hq => hdom (hclosed q hq)))
    (hJ1.continuousOn.comp L.continuous.continuousOn (fun q hq => hdom (hclosed q hq)))
    (fun q hq => (hd0 q hq).hasFDerivAt.comp q L.hasFDerivAt)
    (fun q hq => (hd1 q hq).hasFDerivAt.comp q L.hasFDerivAt)
    (by simpa only [ContinuousLinearMap.comp_apply, hL0, hL1] using hpi)
  change (∫ p in cZ3 lo hi, D p) = _
  rw [uvU]
  simpa only [D, ContinuousLinearMap.comp_apply, hL0, hL1, hL,
    sub_eq_add_neg, add_assoc] using hdiv
theorem uvV
    {lo hi : ℝ} (hlh : lo ≤ hi) {O : Set aW} (hO : IsOpen O)
    (hdom : cZ3 lo hi ⊆ O) {J0 J1 : aW → E}
    (hJ0 : Ql ℝ 1 J0 O) (hJ1 : Ql ℝ 1 J1 O)
    (ajN : ∀ y ∈ Icc lo hi, J0 (g8 c9 y) = J0 (g8 0 y)) :
    (∫ p in cZ3 lo hi,
      fderiv ℝ J0 p (EuclideanSpace.single (0 : Fin 2) 1) +
        fderiv ℝ J1 p (EuclideanSpace.single (1 : Fin 2) 1)) =
      (∫ x in (0 : ℝ)..c9, J1 (g8 x hi)) -
        ∫ x in (0 : ℝ)..c9, J1 (g8 x lo) := by
  rw [uvT hlh hO hdom hJ0 hJ1]
  have heq : (∫ y in lo..hi, J0 (g8 c9 y)) =
      ∫ y in lo..hi, J0 (g8 0 y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    exact ajN y (by simpa only [uIcc_of_le hlh] using hy)
  rw [heq, sub_self, add_zero]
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
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
theorem laL (A : agw g c0 c1)
    (hAc : Qh (𝓡 2) (𝓡 n) 1 A.map S)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    {p : aW} (hp : p ∈ aHP) :
    0 < xZ g A.map p 0 0 := by
  have hWS : aHP ⊆ S := fun _ h => ⟨h.1.le, h.2.le⟩
  have hnh : S ∈ 𝓝 p := mem_of_superset (bWt.mem_nhds hp) hWS
  have hd := h8p A hAc hinj p (hWS hp)
  rw [mfderivWithin_of_mem_nhds hnh] at hd
  have hne : mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≠ 0 := by
    intro hz
    have hb := hd (hz.trans (map_zero _).symm)
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ne_zero 0 hb
  exact g.pos (A.map p) _ hne
theorem oBr (A : agw g c0 c1) (r : ℝ)
    (hAc : Qh (𝓡 2) (𝓡 n) 1 A.map S)
    (hAi : Qh (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (abP : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    {p : aW} (hp : p ∈ aHP) :
    aE9 g r A.map p = r * xZ g A.map p 0 0 := by
  have hWS : aHP ⊆ S := fun _ h => ⟨h.1.le, h.2.le⟩
  have hnh : S ∈ 𝓝 p := mem_of_superset (bWt.mem_nhds hp) hWS
  have hc := (laC A r hAc
    (hAi.mono (fun _ h => h 1 (mem_univ _))) abP p (hWS hp)).1
  rw [mfderivWithin_of_mem_nhds hnh] at hc
  change r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 at hc
  unfold aE9
  rw [← hc]
  ring
theorem uwB (A : agw g c0 c1) {r : ℝ} (hr : 0 < r)
    (hAc : Qh (𝓡 2) (𝓡 n) 1 A.map S)
    (hAi : Qh (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (abP : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    {p : aW} (hp : p ∈ aHP) (v : aW) :
    fderiv ℝ (fun q => Real.log (aE9 g r A.map q)) p v =
      fderiv ℝ (fun q => Real.log (xZ g A.map q 0 0)) p v := by
  have hEq : aE9 g r A.map =ᶠ[𝓝 p]
      fun q => r * xZ g A.map q 0 0 := by
    filter_upwards [bWt.mem_nhds hp] with q hq
    exact oBr A r hAc hAi abP hq
  have hd := (eqY (g := g)
    (hAi.contMDiffAt (bWt.mem_nhds hp)) 0 0).differentiableAt
      (by simp)
  simpa only [zero_add, ContinuousLinearEquiv.refl_apply] using
    oBu (ContinuousLinearEquiv.refl ℝ aW) 0 hr.ne'
      (by simpa only [zero_add, ContinuousLinearEquiv.refl_apply] using hd)
      (by simpa only [zero_add, ContinuousLinearEquiv.refl_apply] using
        (laL A hAc hinj hp).ne')
      (by simpa only [zero_add, ContinuousLinearEquiv.refl_apply] using hEq) v
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
theorem ugO
    (f : aW → M) (c0 c1 : ℝ → M)
    (hf : Qh (𝓡 2) (𝓡 n) 1 f (interior pJ))
    (h0 : ∀ x ∈ Ioo (0 : ℝ) c9,
      ContMDiffWithinAt (𝓡 2) (𝓡 n) 1 (csJ f c0 c1)
        {p : aW | 0 ≤ p 1} (g8 x 0))
    (h1 : ∀ x ∈ Ioo (0 : ℝ) c9,
      ContMDiffWithinAt (𝓡 2) (𝓡 n) 1 (csJ f c0 c1)
        {p : aW | p 1 ≤ 1} (g8 x 1)) :
    Qh (𝓡 2) (𝓡 n) 1 (csJ f c0 c1)
      {p : aW | p 0 ∈ Ioo (0 : ℝ) c9 ∧ p 1 ∈ Icc (0 : ℝ) 1} := by
  let D : Set aW :=
    {p | p 0 ∈ Ioo (0 : ℝ) c9 ∧ p 1 ∈ Icc (0 : ℝ) 1}
  intro p hp
  have hpoint : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  by_cases hp0 : p 1 = 0
  · have hh := (h0 (p 0) hp.1).mono (t := D) (fun q hq => hq.2.1)
    rwa [← hp0, hpoint] at hh
  by_cases hp1 : p 1 = 1
  · have hh := (h1 (p 0) hp.1).mono (t := D) (fun q hq => hq.2.2)
    rwa [← hp1, hpoint] at hh
  have hpS : p ∈ interior pJ :=
    (aZJ p).mpr
      ⟨hp.1.1, hp.1.2, lt_of_le_of_ne hp.2.1 (Ne.symm hp0), lt_of_le_of_ne hp.2.2 hp1⟩
  have heq : csJ f c0 c1 =ᶠ[𝓝 p] f := by
    filter_upwards [isOpen_interior.mem_nhds hpS] with q hq
    have hc := (aZJ q).mp hq
    exact h6X f c0 c1 ⟨hc.2.2.1, hc.2.2.2⟩
  exact ((hf.contMDiffAt (isOpen_interior.mem_nhds hpS)).congr_of_eventuallyEq
    heq).contMDiffWithinAt
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "nu" => volume.restrict (Icc (0 : ℝ) c9)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem oAo
    (b : ℝ → ℝ) (hb : Monotone b) {D : ℝ}
    (hp : ∀ x, b (x + c9) = b x + D) :
    c9 * b 0 ≤ ∫ x in Icc (0 : ℝ) c9, b x ∧
      (∫ x in Icc (0 : ℝ) c9, b x) ≤ c9 * (b 0 + D) := by
  have hP : 0 ≤ c9 := by unfold c9; positivity
  have hi : IntegrableOn b (Icc (0 : ℝ) c9) :=
    (hb.monotoneOn _).integrableOn_isCompact isCompact_Icc
  have hlo := setIntegral_mono_on
    (integrableOn_const (μ := volume) (C := b 0) isCompact_Icc.measure_ne_top)
    hi measurableSet_Icc (fun x hx => hb hx.1)
  have hhi := setIntegral_mono_on hi
    (integrableOn_const (μ := volume) (C := b 0 + D) isCompact_Icc.measure_ne_top)
    measurableSet_Icc (fun x hx => by
      have h := hb hx.2
      have hzero := hp 0
      simp only [zero_add] at hzero
      rwa [hzero] at h)
  simp only [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left hP,
    smul_eq_mul] at hlo hhi
  exact ⟨hlo, hhi⟩
theorem ozn
    (u v : aW → ℝ) (b0 b1 : ℝ → ℝ)
    (hv : MemLp v 2 mu) (hm0 : Monotone b0) (hm1 : Monotone b1)
    {D B C : ℝ} (hp0 : ∀ x, b0 (x + c9) = b0 x + D)
    (hp1 : ∀ x, b1 (x + c9) = b1 x + D)
    (hB : |b0 0| ≤ B) (hC : (∫ p in S, v p ^ 2) ≤ C)
    (alh : ∀ phi : aW → ℝ, ContDiff ℝ 1 phi →
      (∫ p in S, phi p * v p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        ∫ x in Icc (0 : ℝ) c9,
          phi (g8 x 1) * b1 x - phi (g8 x 0) * b0 x) :
    |b1 0| ≤ B + |D| + (volume.real S + C) / (2 * c9) := by
  have hP : 0 < c9 := by unfold c9; positivity
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    ((measure_mono interior_subset).trans_lt aR3.measure_lt_top).ne
  have hi0 : Integrable b0 nu := (hm0.monotoneOn _).integrableOn_isCompact isCompact_Icc
  have hi1 : Integrable b1 nu := (hm1.monotoneOn _).integrableOn_isCompact isCompact_Icc
  have aqc := alh (fun _ => 1) contDiff_const
  simp only [one_mul, fderiv_const_apply, zero_apply, zero_mul, integral_zero,
    add_zero, integral_sub hi1 hi0] at aqc
  have hvi : Integrable v mu := hv.integrable (by norm_num)
  have hconst : Integrable (fun _ : aW => (1 : ℝ)) mu := integrable_const 1
  have j4 := integral_mono (hvi.const_mul 2) (hconst.add hv.integrable_sq)
    (fun p => by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (v p - 1)])
  have jG := integral_mono (hvi.const_mul (-2)) (hconst.add hv.integrable_sq)
    (fun p => by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (v p + 1)])
  simp only [Pi.add_apply] at j4 jG
  rw [integral_add hconst hv.integrable_sq] at j4 jG
  simp only [integral_const_mul, integral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply_univ] at j4 jG
  have oAp := oAo b0 hm0 hp0
  have oAq := oAo b1 hm1 hp1
  have hb0 := abs_le.mp hB
  have hd0 : D ≤ |D| := le_abs_self D
  have hd1 : -D ≤ |D| := neg_le_abs D
  have hdiv : (volume.real S + C) / (2 * c9) * c9 =
      (volume.real S + C) / 2 := by field_simp
  apply (abs_le).mpr
  constructor <;> apply (mul_le_mul_iff_right₀ hP).mp
  · nlinarith [oAp.1, oAq.2]
  · nlinarith [oAp.2, oAq.1]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT.amP
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem umY
    (W : amP (n := n) e c0 c1)
    {g : RiemannianMetric n M} (A : agw g c0 c1)
    (he : Qp (𝓡 n) (𝓡 m) 1 e)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hdiag : ∀ (q : M) (v : Qe (𝓡 n) q),
      B q (mfderiv (𝓡 n) (𝓡 m) e q v) (mfderiv (𝓡 n) (𝓡 m) e q v) = g.inner q v v)
    (hmap : A.map =ᵐ[volume.restrict S] W.map)
    (hA : Qh (𝓡 2) (𝓡 n) 1 A.map S) (r : ℝ) :
    W.anI B r = ∫ p in pJ,
      (r * xZ g A.map p 0 0 + r⁻¹ * xZ g A.map p 1 1) / 2 := by
  obtain ⟨O, hO, hcols, -⟩ := W.h7D A.map hmap
  have fdE : O.map =ᵐ[volume.restrict S] W.map := hO ▸ hmap
  have zQ := W.k7h O fdE hcols B r
  have umZ : Qh (𝓡 2) (𝓡 n) 1 O.map S := hO ▸ hA
  have hc := O.h6R he umZ
  rw [hO] at hc
  exact zQ.symm.trans
    (oxS A e he B hdiag O hO hc r)
end PoincareMT.amP
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "S" => pJ
noncomputable def cav
    (g : RiemannianMetric n M) {c0 c1 : ℝ → M}
    (A : agw g c0 c1) (r : ℝ) : ℝ :=
  ∫ p in S, (r * xZ g A.map p 0 0 +
    r⁻¹ * xZ g A.map p 1 1) / 2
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
theorem owL {H : Plane → ℝ} {V : Cover → ℝ}
    (hHc : Qn H)
    (hHs : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hVc : Qg V ajY)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    {P : ℝ} (hP : 0 < P)
    (av3 : ∀ z ∈ ajY, V (z + (0, 1)) = V z + P)
    (hrange : ∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1) :
    Function.Surjective (dmy H V P hrange) := by
  have hconvex : Convex ℝ bSA :=
    (convex_Ioo (0 : ℝ) 1).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  let : PreconnectedSpace bSA :=
    Subtype.preconnectedSpace hconvex.isPreconnected
  have hopen := owK D hHc hHs ab7 hinner o9 hdV hP.ne' hrange
  have kZ := ujM hHc hinner o9 hrange hVc hP av3
  have hclopen : IsClopen (range (dmy H V P hrange)) :=
    ⟨kZ.isClosedMap.isClosed_range, hopen.isOpen_range⟩
  have kL : range (dmy H V P hrange) = univ := by
    apply (isClopen_iff.mp hclopen).resolve_left
    intro hempty
    let z : ajY := ⟨(3 / 2, 0), by norm_num [ajY]⟩
    have hmem := mem_range_self (f := dmy H V P hrange) z
    rw [hempty] at hmem
    exact hmem
  exact range_eq_univ.mp kL
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem uRd
    {f density phi : ℝ → ℝ} {lo hi : ℝ}
    (hf : Qg f (Icc (0 : ℝ) 1)) (hdensity : Qn density)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt phi (deriv phi t) (Ioo (0 : ℝ) 1) t)
    (hinj : InjOn phi (Ioo (0 : ℝ) 1))
    (himage : phi '' Ioo (0 : ℝ) 1 = Ioo lo hi) (hle : lo ≤ hi)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      |f t| ≤ |deriv phi t| * density (phi t)) :
    |∫ t in (0 : ℝ)..1, f t| ≤ ∫ s in lo..hi, density s := by
  have lhf : IntegrableOn density (phi '' Ioo (0 : ℝ) 1) := by
    rw [himage]
    exact hdensity.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have uRe : IntegrableOn (fun t => |deriv phi t| * density (phi t))
      (Ioo (0 : ℝ) 1) := by
    simpa only [smul_eq_mul] using
      (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        hderiv hinj density).mp lhf
  have uRf : IntegrableOn (fun t => |f t|) (Ioo (0 : ℝ) 1) :=
    (hf.abs.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  calc
    _ = |∫ t in Ioo (0 : ℝ) 1, f t| := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ ≤ ∫ t in Ioo (0 : ℝ) 1, |f t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioo (0 : ℝ) 1, |deriv phi t| * density (phi t) :=
      setIntegral_mono_on uRf uRe measurableSet_Ioo hbound
    _ = ∫ s in Ioo lo hi, density s := by
      simpa only [himage, smul_eq_mul] using
        (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj density).symm
    _ = ∫ s in lo..hi, density s := by
      rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
theorem uKv
    (N : ajz)
    (F : OpenPartialHomeomorph d6 d6)
    (b : AffineBasis (Fin 3) ℝ d6)
    (hF : Qh (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qh (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : convexHull ℝ (range b) ⊆ F.source)
    (Q : RiemannianMetric.a5j N.metric (awf F b))
    {i j : Fin 3} (hij : i ≠ j) {radius : ℝ} (aao : radius ≠ 0)
    {a0 a1 : ℝ} (hinj : InjOn (r9 radius) (Icc a0 a1))
    (himage : (fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)) '' Icc (0 : ℝ) 1 ⊆
      r9 radius '' Icc a0 a1) :
    ∃ lo hi : ℝ, a0 ≤ lo ∧ lo < hi ∧ hi ≤ a1 ∧
      (fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)) '' Icc (0 : ℝ) 1 =
        r9 radius '' Icc lo hi ∧
      |a31 N.connection F b Q i j| ≤
        aMs N.metric N.connection radius lo hi := by
  let eta : ℝ → d6 := fun t => F (AffineMap.lineMap (b i) (b j) t)
  let V := bsG F b i j
  let W := bCd N.metric F b i j
  have hsrc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap (b i) (b j) t ∈ F.source :=
    hsource ((convex_convexHull ℝ (range b)).lineMap_mem
      (subset_convexHull ℝ _ (mem_range_self i))
      (subset_convexHull ℝ _ (mem_range_self j)) ht)
  have htarget (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : eta t ∈ F.target :=
    F.map_source (hsrc t ht)
  have lC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      eta t ∈ (awf F b).source := by
    rw [c8k]
    exact htarget t ht
  have iaU : InjOn eta (Icc (0 : ℝ) 1) := by
    intro s hs t ht heq
    exact AffineMap.lineMap_injective ℝ (b.ind.injective.ne hij)
      (F.injOn (hsrc s hs) (hsrc t ht) heq)
  have kH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Qq ℝ ∞ eta t ∧ deriv eta t = V (eta t) := by
    have h := dkR F b hF hFi hsource i j ht
    refine ⟨contMDiffAt_iff_contDiffAt.mp h.1, ?_⟩
    have hd := h.2
    rw [mfderiv_eq_fderiv] at hd
    change fderiv ℝ eta t 1 = V (eta t) at hd
    simpa only [fderiv_eq_smul_deriv, one_smul] using hd
  have hv : aAu j - aAu i ≠ 0 := by
    intro hz
    have h := congrArg (bEV b) (sub_eq_zero.mp hz)
    rw [cGJ, cGJ] at h
    exact hij (b.ind.injective h).symm
  have hreg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : deriv eta t ≠ 0 := by
    rw [(kH t ht).2]
    exact aO.fbz (awf F b)
      (ce0 F b hFi)
      (cyV F b hF) hv (lC t ht)
  have iaV (s : ℝ) (_hs : s ∈ Icc a0 a1) :
      deriv (r9 radius) s ≠ 0 := by
    intro hz
    have hpos := b5B N aao s
    rw [aot, a4e, hz] at hpos
    simp only [RiemannianMetric.cV, map_zero, Real.sqrt_zero, lt_self_iff_false] at hpos
  obtain ⟨phi, _, hmap, heq, h90, _, hsmooth, hclosed, hopen⟩ :=
    uH9 (bqB radius) hinj iaV
      (fun t ht => (kH t ht).1) iaU hreg himage
  let lo := min (phi 0) (phi 1)
  let hi := max (phi 0) (phi 1)
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hlo : a0 ≤ lo := le_min (hmap hzero).1 (hmap hone).1
  have hhi : hi ≤ a1 := max_le (hmap hzero).2 (hmap hone).2
  have hlohi : lo < hi := min_lt_max.mpr (fun h => zero_ne_one (h90 hzero hone h))
  have aJE : eta '' Icc (0 : ℝ) 1 = r9 radius '' Icc lo hi := by
    calc
      _ = (r9 radius ∘ phi) '' Icc (0 : ℝ) 1 := by
        apply image_congr
        intro t ht
        exact heq ht
      _ = r9 radius '' (phi '' Icc (0 : ℝ) 1) := image_comp _ _ _
      _ = _ := by rw [hclosed]
  refine ⟨lo, hi, hlo, hlohi, hhi, aJE, ?_⟩
  let turn : ℝ → ℝ := fun t => N.connection.aLc Q.first Q.second W V (eta t)
  let density : ℝ → ℝ := fun s => aD1 N.metric N.connection radius s *
    aot N.metric radius s
  have hQ1 : Qh (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% Q.first) F.target := by
    simpa only [c8k] using Q.fbk
  have hQ2 : Qh (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% Q.second) F.target := by
    simpa only [c8k] using Q.fF1
  have oI0 : Qh (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% W) F.target :=
    fFM N.metric F b hF hFi hij
  have bhe : Qh (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% V) F.target := by
    intro x hx
    exact (aO.eJ8 (awf F b)
      (ce0 F b hFi)
      (cyV F b hF)
      (by rwa [c8k])
      (aAu j - aAu i)).contMDiffWithinAt
  have aqn : Qg turn (Icc (0 : ℝ) 1) :=
    N.connection.n7g F.open_target
      hQ1 hQ2 oI0 bhe
      (fun t ht => (kH t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => htarget t ht)
  change |∫ t in (0 : ℝ)..1, turn t| ≤ ∫ s in lo..hi, density s
  apply uRd aqn
    (dQa N aao)
    (fun t ht => ((hsmooth t ht).1.differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt)
    (h90.mono Ioo_subset_Icc_self) hopen hlohi.le
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have jh : eta =ᶠ[𝓝 t] r9 radius ∘ phi := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact heq (Ioo_subset_Icc_self hs)
  have aev : ∀ᶠ s in 𝓝 t, V (eta s) = deriv eta s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (kH s (Ioo_subset_Icc_self hs)).2.symm
  have hW : DifferentiableAt ℝ W (eta t) := by
    have h := oI0.contMDiffAt (F.open_target.mem_nhds (htarget t ht'))
    have hh := (Bundle.contMDiffAt_totalSpace.mp h).2
    have hW' : Qr (𝓡 2) (𝓡 2) ∞ W (eta t) := by
      simpa only [trivializationAt_model_space_apply] using hh
    exact (contMDiffAt_iff_contDiffAt.mp hW').differentiableAt (by simp)
  exact uQY N aao Q.first Q.second
    ((hsmooth t ht).1.of_le (by norm_cast)) (hsmooth t ht).2 jh aev hW
    (Q.dNH _ (lC t ht')) (Q.dNI _ (lC t ht'))
    (Q.orthogonal _ (lC t ht'))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Matrix ENNReal
namespace PoincareMT
theorem uGs
    (N : ajz) (e : d6 → d6)
    (he : Differentiable ℝ e) {height : ℝ → ℝ} (hh : Measurable height)
    {delta r alpha R rho kappa : ℝ}
    (hdelta : 0 < delta) (aGb : delta < 1 / 100) (hr : 0 < r)
    (fO : r < aki N.metric 1 0 acA)
    (aqn : N.bdL delta r) (aal : 100 * delta / r ≤ alpha)
    (hR : 0 < R) (jD : 0 < rho) (aaS : 0 < kappa)
    (hangle : kappa * rho ≤ Real.pi / 4)
    (cll : rho ≤ 3 * r / (1600 * delta))
    (aeW : aAU N.metric < (1 - delta) ^ 2 * R * (r / 10))
    (acX : ∀ a ∈ Ico (0 : ℝ) acA,
      aD1 N.metric N.connection 1 a ≤ alpha →
      InjOn (fun t => e !₂[a, t]) (Icc 0 (height a)))
    (hfocus : ∀ a ∈ Ico (0 : ℝ) acA,
      aD1 N.metric N.connection 1 a ≤ alpha →
      ∀ b ∈ Ico (0 : ℝ) acA,
        aD1 N.metric N.connection 1 b ≤ alpha → a < b →
        (∃ t ∈ Icc 0 (height a), ∃ s ∈ Icc 0 (height b), e !₂[a, t] = e !₂[b, s]) →
        (Real.cos (kappa * rho) * aki N.metric 1 a b ≤
          (Real.sin (kappa * rho) / kappa) *
            aMs N.metric N.connection 1 a b) ∨
        (Real.cos (kappa * rho) * aki N.metric 1 b (a + acA) ≤
          (Real.sin (kappa * rho) / kappa) *
            aMs N.metric N.connection 1 b (a + acA)))
    (d7 : ∀ x : d6, x 0 ∈ Ico (0 : ℝ) acA →
      aD1 N.metric N.connection 1 (x 0) ≤ alpha →
      x 1 ∈ Icc 0 (height (x 0)) → ∀ v : d6,
        (1 - delta) ^ 2 *
          (aot N.metric 1 (x 0) ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
          N.metric.inner (e x) (mfderiv (𝓡 2) (𝓡 2) e x v) (mfderiv (𝓡 2) (𝓡 2) e x v))
    (himage : ∀ x : d6, x 0 ∈ Ico (0 : ℝ) acA →
      aD1 N.metric N.connection 1 (x 0) ≤ alpha →
      x 1 ∈ Icc 0 (height (x 0)) → e x ∈ ap4) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc (0 : ℝ) acA ∧
      (∫ s in E, aot N.metric 1 s) <
        3 * aki N.metric 1 0 acA / 50 ∧
      let S := (Ico (0 : ℝ) acA ∩
        {s | aD1 N.metric N.connection 1 s ≤ alpha}) \ E
      let Z := S ∩ {s | height s < R}
      MeasurableSet S ∧ MeasurableSet Z ∧
      InjOn e {z : d6 | z 0 ∈ S ∧ z 1 ∈ Icc 0 (height (z 0))} ∧
      feQ N alpha <
        aki N.metric 1 0 acA / 50 ∧
      dmV N S height R <
        aki N.metric 1 0 acA / 10 ∧
      (3 / 4 : ℝ) * aki N.metric 1 0 acA <
        (1 - delta) * ∫ s in Z, aot N.metric 1 s := by
  let X := Ico (0 : ℝ) acA ∩
    {s | aD1 N.metric N.connection 1 s ≤ alpha}
  have hX : X ⊆ Ico (0 : ℝ) acA := inter_subset_left
  have hXm : MeasurableSet X := measurableSet_Ico.inter (measurableSet_le
    (fKZ N (by norm_num : (1 : ℝ) ≠ 0)).measurable
    measurable_const)
  obtain ⟨E, hE, bai, h9I, hinj⟩ :=
    uGp N e height hX
      hdelta hr fO aqn jD aaS hangle cll
      (fun a ha => acX a ha.1 ha.2)
      (fun a ha b hb hab nZ => hfocus a ha.1 ha.2 b hb.1 hb.2 hab nZ)
  let S := X \ E
  have hS : MeasurableSet S := hXm.diff hE
  have hSsub : S ⊆ Icc (0 : ℝ) acA :=
    sdiff_subset.trans (hX.trans Ico_subset_Icc_self)
  have aqO : ENNReal.ofReal ((1 - delta) ^ 2) *
      (∫⁻ s in S, ENNReal.ofReal (aot N.metric 1 s) *
        ENNReal.ofReal (height s)) ≤ ENNReal.ofReal (aAU N.metric) := by
    apply oE6 N.metric he hS hh
      (bWE N (by norm_num : (1 : ℝ) ≠ 0)).continuous.measurable
      hinj
    · intro x hx ht v
      exact d7 x hx.1.1 hx.1.2 ht v
    · rintro _ ⟨x, hx, rfl⟩
      exact himage x hx.1.1.1 hx.1.1.2 hx.2
  have hc : 0 < 1 - delta := by linarith
  have atN := uGu N hS hSsub hh hc hR
    fO aqO aeW
  refine ⟨E, hE, bai, h9I, hS,
    hS.inter (measurableSet_lt hh measurable_const), hinj,
    oDo N hdelta hr fO aqn aal, atN, ?_⟩
  exact uGv N hdelta aGb hr
    fO aqn aal hE bai hh h9I atN
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
namespace PoincareMT
theorem uHC
    (N : ajz) {l u : ℝ} (hlu : l ≤ u) {alpha R : ℝ} {E : Set ℝ}
    (hE : MeasurableSet E) (bai : E ⊆ Icc l u)
    {height : ℝ → ℝ} (hh : Measurable height) :
    let X := Ioo l u ∩ {s | aD1 N.metric N.connection 1 s ≤ alpha}
    let S := X \ E
    aki N.metric 1 l u -
        eNR N alpha l u -
        (∫ s in E, aot N.metric 1 s) -
        dmV N S height R ≤
      ∫ s in S ∩ {s | height s < R}, aot N.metric 1 s := by
  let speed := aot N.metric 1
  let B := Ioo l u
  let Y := {s | alpha < aD1 N.metric N.connection 1 s}
  let X := B ∩ {s | aD1 N.metric N.connection 1 s ≤ alpha}
  let S := X \ E
  have oM : Continuous speed :=
    (bWE N (by norm_num : (1 : ℝ) ≠ 0)).continuous
  have hY : MeasurableSet Y := (isOpen_lt continuous_const
    (fKZ N (by norm_num : (1 : ℝ) ≠ 0))).measurableSet
  have hXB : X ⊆ B := inter_subset_left
  have hBI : B ⊆ Icc l u := Ioo_subset_Icc_self
  have bLc : B \ Y = X := by
    ext s
    simp only [Y, X, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_lt]
  have tW : (∫ s in B ∩ Y, speed s) =
      eNR N alpha l u := rfl
  have kL : (∫ s in B, speed s) = aki N.metric 1 l u := by
    change (∫ s in Ioo l u, speed s) = ∫ s in l..u, speed s
    rw [intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo]
  have ld4 := integral_inter_add_sdiff (μ := volume) (s := B) hY
    (oM.integrableOn_Icc.mono_set hBI)
  rw [bLc, tW, kL] at ld4
  have uHD := integral_inter_add_sdiff (μ := volume) (s := X) hE
    (oM.integrableOn_Icc.mono_set (hXB.trans hBI))
  have hremove : (∫ s in X ∩ E, speed s) ≤ ∫ s in E, speed s := by
    apply setIntegral_mono_set (oM.integrableOn_Icc.mono_set bai)
      (Eventually.of_forall (fun _ => Real.sqrt_nonneg _))
    exact Eventually.of_forall (fun _ hs => hs.2)
  have atN : MeasurableSet {s | R ≤ height s} := measurableSet_le measurable_const hh
  have fLw := integral_inter_add_sdiff (μ := volume) (s := S) atN
    (oM.integrableOn_Icc.mono_set (sdiff_subset.trans (hXB.trans hBI)))
  have b9l : S \ {s | R ≤ height s} = S ∩ {s | height s < R} := by
    ext s
    simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_le]
  change (∫ s in S ∩ {s | R ≤ height s}, speed s) +
    (∫ s in S \ {s | R ≤ height s}, speed s) = ∫ s in S, speed s at fLw
  rw [b9l] at fLw
  change dmV N S height R +
    (∫ s in S ∩ {s | height s < R}, speed s) = ∫ s in S, speed s at fLw
  change aki N.metric 1 l u -
      eNR N alpha l u - (∫ s in E, speed s) -
      dmV N S height R ≤ ∫ s in S ∩ {s | height s < R}, speed s
  linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uOv
    (N : ajz) {a : ℝ} {v w : d6}
    (dPT : N.metric.inner (r9 1 a) v v = 1)
    (lgI : N.metric.inner (r9 1 a) w w = 1)
    (jyg : N.metric.inner (r9 1 a) v
      (jV (n := 2) (r9 1) a) = 0)
    (oH0 : N.metric.inner (r9 1 a) w
      (jV (n := 2) (r9 1) a) = 0)
    (lgJ : 0 < inner ℝ (r9 1 a) v)
    (hwin : 0 < inner ℝ (r9 1 a) w) : v = w := by
  let p := r9 1 a
  let T : d6 := jV (n := 2) (r9 1) a
  change N.metric.inner p v v = 1 at dPT
  change N.metric.inner p w w = 1 at lgI
  change N.metric.inner p v T = 0 at jyg
  change N.metric.inner p w T = 0 at oH0
  have hTT : 0 < N.metric.inner p T T :=
    Real.sqrt_pos.mp (b5B N (by norm_num) a)
  have hTv : N.metric.inner p T v = 0 := by
    rw [N.metric.symm]
    exact jyg
  let L : (ℝ × ℝ) →ₗ[ℝ] d6 :=
    { toFun := fun z => z.1 • T + z.2 • v
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := by intros; simp [smul_add, mul_smul] }
  have hL (z : ℝ × ℝ) : L z = z.1 • T + z.2 • v := rfl
  have hLi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro z hz
    have hx := congrArg (fun q => N.metric.inner p q T) hz
    have hy := congrArg (fun q => N.metric.inner p q v) hz
    rw [hL] at hx hy
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      jyg, mul_zero, add_zero, map_zero, zero_apply] at hx
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      hTv, dPT, mul_zero, zero_add, mul_one, map_zero, zero_apply] at hy
    exact Prod.ext ((mul_eq_zero.mp hx).resolve_right hTT.ne') hy
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ d6 := by
    simp
  obtain ⟨z, hz⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hLi w
  have hx := congrArg (fun q => N.metric.inner p q T) hz
  rw [hL] at hx
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    jyg, oH0, mul_zero, add_zero] at hx
  have hx0 : z.1 = 0 := (mul_eq_zero.mp hx).resolve_right hTT.ne'
  have hw : w = z.2 • v := by simpa only [hL, hx0, zero_smul, zero_add] using hz.symm
  have hunit : z.2 ^ 2 = 1 := by
    rw [hw] at lgI
    simpa only [map_smul, smul_apply, smul_eq_mul, dPT, mul_one, pow_two] using lgI
  have hpos : 0 < z.2 := by
    rw [hw, inner_smul_right] at hwin
    exact (mul_pos_iff_of_pos_right lgJ).mp hwin
  have hz1 : z.2 = 1 := by nlinarith
  simpa only [hz1, one_smul] using hw.symm
theorem uOw
    (N : ajz) {normal : ℝ → d6}
    (hnormal : ∀ a,
      N.metric.inner (r9 1 a) (normal a) (normal a) = 1 ∧
      N.metric.inner (r9 1 a) (normal a)
        (jV (n := 2) (r9 1) a) = 0 ∧
      0 < inner ℝ (r9 1 a) (normal a)) :
    Function.Periodic normal acA := by
  intro a
  have hb := cs4 1 a
  have hT : jV (n := 2) (r9 1) (a + acA) =
      jV (n := 2) (r9 1) a := by
    rw [jyh, jyh]
    simp only [acA, Real.sin_add_two_pi, Real.cos_add_two_pi]
  obtain ⟨hu, ho, hi⟩ := hnormal (a + acA)
  rw [hb] at hu ho hi
  rw [hT] at ho
  exact uOv N hu (hnormal a).1 ho
    (hnormal a).2.1 hi (hnormal a).2.2
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oEO
    (N : ajz) {e : d6 → d6}
    {v : d6} (he : DifferentiableAt ℝ e v)
    {gamma : ℝ → d6} (hg : DifferentiableAt ℝ gamma 0) {T a : ℝ}
    (hvalue : ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) = gamma (T - T * t))
    (horth : N.metric.inner (r9 1 a)
      (deriv (r9 1) a) (deriv gamma 0) = 0) (c : ℝ) :
    N.metric.inner (r9 1 a) (fderiv ℝ e v (c • v))
      (bFq N.metric 1 a) = 0 := by
  have hd := uAv he hg hvalue
  have ho : N.metric.inner (r9 1 a) (deriv gamma 0)
      (deriv (r9 1) a) = 0 := by
    rw [N.metric.symm]
    exact horth
  simp only [map_smul, hd, bFq,
    a4e, smul_apply, smul_eq_mul, ho, mul_zero]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uOx
    (G : RiemannianMetric 2 d6)
    {normal : ℝ → d6} {u : ℝ × ℝ → d6}
    (j6 : ∀ z : ℝ × ℝ, ∃ epsilon : ℝ, 0 < epsilon ∧
      ∃ gamma : ℝ → d6,
        G.og gamma (Ioo (-epsilon) (1 + epsilon)) ∧
        gamma 0 = r9 1 z.1 ∧
        HasDerivAt gamma (z.2 • normal z.1) 0 ∧ gamma 1 = u z)
    (a : ℝ) :
    u (a, 0) = r9 1 a ∧
      HasDerivAt (fun t => u (a, t)) (normal a) 0 := by
  obtain ⟨epsilon, hepsilon, gamma, kN, oC, hderiv, _⟩ := j6 (a, 1)
  have hderiv' : HasDerivAt gamma (normal a) 0 := by
    simpa only [one_smul] using hderiv
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon) (1 + epsilon) := ⟨by linarith, by linarith⟩
  have acP : (fun t => u (a, t)) =ᶠ[𝓝 0] gamma := by
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with t ht
    exact oEz G j6 hzero kN oC hderiv' ht
  exact ⟨acP.self_of_nhds.trans oC, hderiv'.congr_of_eventuallyEq acP⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem d6W
    {e : d6 → d6} {U : Set d6}
    (hU : IsOpen U) (he : Qh (𝓡 2) (𝓡 2) ∞ e U)
    {x : d6} (hx : x ∈ U)
    (hi : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e x)) :
    ∃ F : OpenPartialHomeomorph d6 d6,
      x ∈ F.source ∧ F.source ⊆ U ∧ (F : d6 → d6) = e ∧
      Ql ℝ ∞ F F.source ∧ Ql ℝ ∞ F.symm F.target := by
  have hf : Qq ℝ ∞ e x := contMDiffAt_iff_contDiffAt.mp
    (he.contMDiffAt (hU.mem_nhds hx))
  have hif : Function.Injective (fderiv ℝ e x) := by
    simpa only [TangentSpace, mfderiv_eq_fderiv] using hi
  let A : d6 ≃L[ℝ] d6 :=
    (LinearEquiv.ofBijective (fderiv ℝ e x).toLinearMap
      ⟨hif, (LinearMap.injective_iff_surjective (f := (fderiv ℝ e x).toLinearMap)).mp
        hif⟩).toContinuousLinearEquiv
  have hA : A.toContinuousLinearMap = fderiv ℝ e x := rfl
  have hfd : ContinuousAt (fderiv ℝ e) x :=
    (hf.fderiv_right (m := 0) (by simp)).continuousAt
  have bEO : {v : d6 | ∃ B : d6 ≃L[ℝ]
      d6, B.toContinuousLinearMap = fderiv ℝ e v} ∈ 𝓝 x := by
    have h := A.nhds
    rw [hA] at h
    exact hfd.preimage_mem_nhds h
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hx) bEO)
  have hderiv : HasFDerivAt e A.toContinuousLinearMap x := by
    rw [hA]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  let H := hf.toOpenPartialHomeomorph e hderiv (by simp)
  let F := H.restrOpen (Metric.ball x r) Metric.isOpen_ball
  have hsource : F.source ⊆ U := fun v hv => (hsub hv.2).1
  have hF : (F : d6 → d6) = e := rfl
  refine ⟨F, ⟨hf.mem_toOpenPartialHomeomorph_source hderiv (by simp),
    Metric.mem_ball_self hr⟩, hsource, hF, he.contDiffOn.mono hsource, ?_⟩
  intro y hy
  have hys := F.map_target hy
  obtain ⟨B, hB⟩ := (hsub hys.2).2
  have hsmooth : Qq ℝ ∞ F (F.symm y) :=
    (he.contDiffOn.contDiffAt (hU.mem_nhds (hsource hys)))
  have hD : HasFDerivAt F B.toContinuousLinearMap (F.symm y) := by
    rw [hB]
    exact (hsmooth.differentiableAt (by simp)).hasFDerivAt
  exact (F.contDiffAt_symm hy hD hsmooth).contDiffWithinAt
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped ContDiff ENNReal Topology
namespace PoincareMT.M64.aES
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.Euclidean (ac4)
open aPG
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Half" => acT 2
def cQG (R : ℝ) : Set Plane := ball 0 R ∩ Half
def cfR (R : ℝ) : Set Plane :=
  closedBall 0 R ∩ {z : Plane | 0 ≤ z 0}
theorem oCA (p : Plane) :
    (aDC p).im = p 0 := by
  simp [aDC, LinearIsometryEquiv.trans_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply, oAJ]
theorem jwy (R : ℝ) :
    aDC ⁻¹' (ball (0 : ℂ) R ∩ {z | 0 < z.im}) =
      cQG R := by
  ext p
  simp only [mem_preimage, mem_inter_iff, mem_ball_zero_iff, aDC.norm_map,
    mem_ofPred_eq, oCA, cQG, acT]
theorem fKP (R : ℝ) :
    aDC ⁻¹' (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) =
      cfR R := by
  ext p
  simp only [mem_preimage, mem_inter_iff, mem_closedBall_zero_iff,
    aDC.norm_map, mem_ofPred_eq, oCA,
    cfR]
theorem jwB {R : ℝ} (hR : 0 < R) :
    IsOpen (cQG R) ∧ Convex ℝ (cQG R) ∧
      Qf (cfR R) ∧
      UniqueDiffOn ℝ (cfR R) ∧
      closure (cQG R) = cfR R := by
  have kF : Convex ℝ Half :=
    (convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap
  refine ⟨isOpen_ball.inter ayw, (convex_ball (0 : Plane) R).inter kF,
    (isCompact_closedBall (0 : Plane) R).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous), ?_, ?_⟩
  · rw [← fKP]
    exact aDC.toContinuousLinearEquiv.uniqueDiffOn_preimage_iff.mpr
      (atB.bsY hR).2.2.1
  · rw [← jwy]
    change closure (aDC.toHomeomorph ⁻¹'
      (ball (0 : ℂ) R ∩ {z | 0 < z.im})) = _
    rw [← aDC.toHomeomorph.preimage_closure,
      (atB.bsY hR).2.2.2,
      show aDC.toHomeomorph ⁻¹'
        (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) = cfR R from
        fKP R]
variable {n : ℕ}
local notation "Target" => EuclideanSpace ℝ (Fin (n + 1))
theorem uyZ
    {R : ℝ} (hR : 0 < R) {T : Set Target} (hT : IsOpen T)
    {u : Plane → Target}
    {B : Fin (n + 1) → Target → Target →L[ℝ] Target →L[ℝ] ℝ}
    (hc : Ql ℝ 1 u (cfR R))
    (hs : Ql ℝ ∞ u (cQG R))
    (hu : ∀ j, ac4 2 2 (fun z => u z j) (cQG R))
    (hB : ∀ j, Ql ℝ 2 (B j) T)
    (huT : MapsTo u (cfR R) T)
    (hn : ∀ z ∈ cfR R, z 0 = 0 →
      (fderivWithin ℝ u (cfR R) z (EuclideanSpace.single 0 1)) 0 = 0)
    (ht : ∀ j : Fin (n + 1), j ≠ 0 →
      ∀ z ∈ cfR R, z 0 = 0 → u z j = 0)
    (heq : ∀ j z, z ∈ cQG R →
      -(∑ i : Fin 2, (fderiv ℝ (fderiv ℝ u) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) j) =
      cz6 (B j) u (fun i => bSI i u) z) :
    Ql ℝ 2 u (cfR (R / 16)) := by
  have cQ : 0 < R / 16 := by positivity
  obtain ⟨hO, hconv, cHm, _, hclosure⟩ := jwB cQ
  have ad5 := jwB hR
  have hcompact (r : ℝ) : Qf (closure (ball (0 : Plane) r)) :=
    (isCompact_closedBall (0 : Plane) r).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have ake {a b : ℝ} (hab : a < b) : closure (ball (0 : Plane) a) ⊆ ball 0 b :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hab)
  rw [← hclosure]
  apply uy8 ad5.2.2.1 ad5.2.2.2.1
    isOpen_ball (hcompact R)
    (fun _ hz => ⟨ball_subset_closedBall hz.1, hz.2⟩)
    isOpen_ball (hcompact (R / 2)) (ake (by linarith : R / 2 < R))
    isOpen_ball (hcompact (R / 4)) (ake (by linarith : R / 4 < R / 2))
    isOpen_ball (hcompact (R / 8)) (ake (by linarith : R / 8 < R / 4))
    hO (hclosure.symm ▸ cHm) hconv inter_subset_right
    (by
      rw [hclosure]
      exact inter_subset_left.trans (closedBall_subset_ball (by linarith : R / 16 < R / 8)))
    hT hc hs hu hB huT hn ht heq
end PoincareMT.M64.aES
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric Complex
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
theorem oCF (f : aW → M)
    {r : ℝ} (hr : r ≠ 0) (x : ℝ) (upper : Bool)
    {R : ℝ} (hR : 0 < R)
    (hsource : MapsTo (f ∘ bSH r hr upper x)
      (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im})
      (chartAt (Qa ℝ (Fin n))
        (f (g8 x (if upper then 1 else 0)))).source)
    (hC2 : Ql ℝ 2
      ((chartAt (Qa ℝ (Fin n))
        (f (g8 x (if upper then 1 else 0)))) ∘ f ∘
        bSH r hr upper x)
      (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im})) :
    ContMDiffWithinAt (𝓡 2) (𝓡 n) 2 f S
      (g8 x (if upper then 1 else 0)) := by
  let a := g8 x (if upper then 1 else 0)
  let e := dP8 r hr upper
  let P := bSH r hr upper x
  let Q : aW → ℂ := fun p => e.symm (p - a)
  let q := chartAt (Qa ℝ (Fin n)) (f a)
  let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
  let V := Q ⁻¹' closedBall (0 : ℂ) R
  have hQ : ContDiff ℝ 2 Q := e.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hQa : Q a = 0 := by simp [Q]
  have hPQ (p : aW) : P (Q p) = p := by
    change a + e (e.symm (p - a)) = p
    rw [e.apply_symm_apply]
    abel
  have hV : V ∈ 𝓝 a := by
    apply hQ.continuous.continuousAt.preimage_mem_nhds
    rw [hQa]
    exact closedBall_mem_nhds _ hR
  have haS : a ∈ S := by cases upper <;> norm_num [a, g8, Set.mem_ofPred_eq]
  have haV : a ∈ V := by
    change Q a ∈ closedBall (0 : ℂ) R
    rw [hQa]
    exact mem_closedBall_self hR.le
  have hmap : MapsTo Q (S ∩ V) K := by
    intro p hp
    refine ⟨hp.2, ?_⟩
    change 0 ≤ (Q p).im
    have heq := congrArg (fun v : aW => v 1) (hPQ p)
    change (bSH r hr upper x (Q p)) 1 = p 1 at heq
    rw [h8t] at heq
    change (if upper then 1 - (Q p).im else (Q p).im) = p 1 at heq
    cases upper
    · change (Q p).im = p 1 at heq
      rw [heq]
      exact hp.1.1
    · change 1 - (Q p).im = p 1 at heq
      linarith [hp.1.2]
  have wL : Qh (𝓡 n) (𝓡 n) 2 q.symm q.target := contMDiffOn_chart_symm
  have hlocal : Qh 𝓘(ℝ, ℂ) (𝓡 n) 2 (f ∘ P) K := by
    apply (wL.comp hC2.contMDiffOn (fun z hz => q.map_source (hsource hz))).congr
    intro z hz
    exact (q.left_inv (hsource hz)).symm
  have hpull : Qh (𝓡 2) (𝓡 n) 2 f (S ∩ V) := by
    apply (hlocal.comp hQ.contMDiff.contMDiffOn hmap).congr
    intro p _
    simp only [Function.comp_apply, hPQ]
  exact (hpull a ⟨haS, haV⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hV))
theorem uya (f : aW → M)
    {r : ℝ} (hr : r ≠ 0)
    (hinterior : ContMDiffOn (𝓡 2) (𝓡 n) ∞ f aHP)
    (fq : ∀ (x : ℝ) (upper : Bool),
      let a := g8 x (if upper then 1 else 0)
      let q := chartAt (EuclideanSpace ℝ (Fin n)) (f a)
      let P := bSH r hr upper x
      ∃ R : ℝ, 0 < R ∧ R < 1 ∧
        MapsTo (f ∘ P) (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) q.source ∧
        ContDiffOn ℝ 2 (q ∘ f ∘ P) (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im})) :
    ContMDiffOn (𝓡 2) (𝓡 n) 2 f S := by
  intro p hp
  by_cases h0 : p 1 = 0
  · have heq : p = g8 (p 0) 0 := by
      ext i
      fin_cases i <;> simp [g8, h0]
    obtain ⟨R, hR, _, hsrc, hc⟩ := fq (p 0) false
    simpa only [Bool.false_eq_true, if_false, ← heq] using
      oCF f hr (p 0) false hR hsrc hc
  by_cases h1 : p 1 = 1
  · have heq : p = g8 (p 0) 1 := by
      ext i
      fin_cases i <;> simp [g8, h1]
    obtain ⟨R, hR, _, hsrc, hc⟩ := fq (p 0) true
    simpa only [if_true, ← heq] using
      oCF f hr (p 0) true hR hsrc hc
  have lbk : p ∈ aHP :=
    ⟨lt_of_le_of_ne hp.1 (Ne.symm h0), lt_of_le_of_ne hp.2 h1⟩
  exact ((hinterior.contMDiffAt (bWt.mem_nhds lbk)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffWithinAt
end PoincareMT.M64.aES
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
omit [Qd (𝓡 n) ∞ M] in
theorem uyt {f : aW → M}
    (hf : Qh (𝓡 2) (𝓡 n) 1 f S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (x : ℝ) :
    jV (fun y => f (g8 y s)) x =
      mfderivWithin (𝓡 2) (𝓡 n) f S (g8 x s)
        (EuclideanSpace.single (0 : Fin 2) 1) := by
  have w8 := c9W s x
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2)
      (fun y => g8 y s) x := w8.differentiableAt.mdifferentiableAt
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun y => g8 y s) x 1 =
      EuclideanSpace.single (0 : Fin 2) 1 := by
    rw [mfderiv_eq_fderiv, w8.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ _
  have hchain := mfderivWithin_comp x
    ((hf (g8 x s) hs).mdifferentiableWithinAt one_ne_zero)
    (s := univ) (u := S) hmd.mdifferentiableWithinAt (fun _ _ => hs)
      (uniqueMDiffWithinAt_univ 𝓘(ℝ, ℝ) (x := x))
  simp only [mfderivWithin_univ] at hchain
  have h := congrArg (fun L => L (1 : ℝ)) hchain
  simpa +instances only [jV, Function.comp_def,
    ContinuousLinearMap.comp_apply, hd] using! h
theorem oB9
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    (hf : Qh (𝓡 2) (𝓡 n) 1 A.map S)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∀ x, jV (n := n) (fun y => A.map (g8 y s)) x ≠ 0 := by
  have aa9 := h8p A hf hinj
  intro x hzero
  rw [uyt hf hs x] at hzero
  have heq := aa9 (g8 x s) hs
    (hzero.trans (map_zero (mfderivWithin (𝓡 2) (𝓡 n) A.map S (g8 x s))).symm)
  have jU := congrArg (fun p : aW => p 0) heq
  change (1 : ℝ) = 0 at jU
  exact one_ne_zero jU
end PoincareMT.M64.aES
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {ι : Type v} [Fintype ι]
local notation "W" => EuclideanSpace ℝ ι
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
theorem oCc :
    Qp 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun p : ℝ × ℝ => g8 p.1 p.2) := by
  apply contMDiff_iff_contDiff.mpr
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · simpa [g8] using (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ))
  · simpa [g8] using (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
omit [Qd (𝓡 n) ∞ M] in
theorem jwo {f : aW → M} {V : Set ℝ} {k : ℕ∞ω}
    (hk : k ≤ ∞) (hf : Qh (𝓡 2) (𝓡 n) k f {p | p 1 ∈ V})
    {s : ℝ} (hs : s ∈ V) :
    Qp 𝓘(ℝ, ℝ) (𝓡 n) k (fun x => f (g8 x s)) := by
  have w8 : Qp 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun x : ℝ => g8 x s) :=
    (oCc.contDiff.comp
      (contDiff_id.prodMk contDiff_const)).contMDiff
  exact hf.comp_contMDiff (w8.of_le hk) (fun _ => hs)
theorem oB3
    (F : bY n M (Icc a b))
    {e : M → W} (he : Qp (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → M}
    (jD : Qh 𝓘(ℝ, W) (𝓡 n) ∞ rho U) (hre : ∀ p, rho (e p) = p)
    {time : ℝ} (htime : time ∈ Icc a b)
    {f : aW → M} (hf : Qh (𝓡 2) (𝓡 n) 2 f S)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1,
      Function.Periodic (fun x => f (g8 x s)) c9)
    {s0 : ℝ} (hs0 : s0 ∈ Icc (0 : ℝ) 1)
    (ajq : ∀ x, jV (n := n) (fun y => f (g8 y s0)) x ≠ 0)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc (0 : ℝ) 1, |s - s0| < delta →
      (∀ x, jV (n := n) (fun y => f (g8 y s)) x ≠ 0) ∧
      ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
        |akH F (fun y _ => f (g8 y s)) time alpha beta -
          akH F (fun y _ => f (g8 y s0)) time alpha beta| < epsilon ∧
        |aNF F (fun y _ => f (g8 y s)) time alpha beta -
          aNF F (fun y _ => f (g8 y s0)) time alpha beta| < epsilon := by
  have hc0 := jwo (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    hf hs0
  obtain ⟨eta, jh, ad5⟩ := uw6 F he hU heU jD hre
    htime hc0 (hp s0 hs0) ajq hepsilon
  let observed : ℝ × ℝ → W := fun p => e (f (g8 p.1 p.2))
  have auN : Ql ℝ 2 observed (univ ×ˢ Icc (0 : ℝ) 1) := by
    have htarget :=
      (he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp_contMDiffOn hf
    have aae := oCc.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    exact (htarget.comp aae.contMDiffOn (fun p hp => hp.2)).contDiffOn
  have p8 : 0 < c9 := by unfold c9; positivity
  obtain ⟨delta, hdelta, iJ⟩ := uys auN p8
    (fun s hs => (hp s hs).comp e) hs0 jh
  refine ⟨delta, hdelta, ?_⟩
  intro s hs hdist
  exact ad5 (fun y => f (g8 y s))
    (jwo (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) hf hs)
    (iJ s hs hdist)
end PoincareMT.M64.aES
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT
theorem uai
    {n : ℕ} {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {a b : ℝ} {F : bY n M (Icc a b)} {K0 K1 K2 : ℝ}
    (bounds : awg F K0 K1 K2) (hK0 : 0 ≤ K0)
    {t : ℝ} (ht : t ∈ Icc a b) (p : M) :
    (F.connection t).iQ p ≤ (n : ℝ) ^ 2 * K0 := by
  classical
  let g := F.metric t
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let e := g.orthonormalBasis p
  have he (i) : g.cV p (e i) = 1 := by
    change Real.sqrt (inner ℝ (e i) (e i)) = 1
    simp only [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one, one_pow, Real.sqrt_one]
  have hentry (i j k l) :
      (F.connection t).jW p (e i) (e j) (e k) (e l) ^ 2 ≤ K0 ^ 2 := by
    have h := bounds.cPK t ht p ![e i, e j, e k, e l] (by
      intro m
      fin_cases m <;> exact (he _).le)
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hdim : Module.finrank ℝ (Qe (𝓡 n) p) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  have hsum : (∑ i, ∑ j, ∑ k, ∑ l,
      (F.connection t).jW p (e i) (e j) (e k) (e l) ^ 2) ≤
        ((n : ℝ) ^ 2 * K0) ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qe (𝓡 n) p)),
          ∑ _j : Fin (Module.finrank ℝ (Qe (𝓡 n) p)),
          ∑ _k : Fin (Module.finrank ℝ (Qe (𝓡 n) p)),
          ∑ _l : Fin (Module.finrank ℝ (Qe (𝓡 n) p)), K0 ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hentry i j k l
      _ = _ := by simp [hdim]; ring
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (Real.sqrt_sq (mul_nonneg (sq_nonneg _) hK0))
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff Manifold BigOperators
namespace PoincareMT.ak2
open amO atB
private theorem k2I {N : ℕ} (v : ℕ → ℝ)
    (tag : Fin N → ℝ) (f : ℝ → ℝ)
    (hf : ∀ k < N, IntervalIntegrable f volume (v k) (v (k + 1))) :
    (∑ i : Fin N, ∫ t in (v i - tag i)..(v (i.val + 1) - tag i), f (t + tag i)) =
      ∫ t in v 0..v N, f t := by
  simp_rw [intervalIntegral.integral_comp_add_right, sub_add_cancel]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∫ t in v k..v (k + 1), f t) N]
  exact intervalIntegral.sum_integral_adjacent_intervals hf
private theorem tRx
    {g : RiemannianMetric 3 lQ} (D : aO g)
    {H T N : ℂ → lQ} {U : Set ℂ} (hU : IsOpen U)
    (hH : Ql ℝ 1 H U) (hT : Ql ℝ 1 T U)
    (hN : Qg N U) :
    Qg (fun z => g.inner (H z)
      (awK D H T z 1) (N z)) U := by
  have hG : Qg (fun z => g.jd (H z)) U :=
    (contDiff_iff_contDiffAt.mpr g.afL).continuous.comp_continuousOn
      hH.continuousOn
  have hDH : Qg (fun z => fderiv ℝ H z 1) U :=
    ((hH.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn).clm_apply continuousOn_const
  have hDT : Qg (fun z => fderiv ℝ T z 1) U :=
    ((hT.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn).clm_apply continuousOn_const
  have ahj : Qg (fun z => ajw D (H z)) U :=
    (bEz D).continuous.comp_continuousOn hH.continuousOn
  exact (hG.clm_apply (hDT.add ((ahj.clm_apply hDH).clm_apply hT.continuousOn))).clm_apply hN
end PoincareMT.ak2
namespace PoincareMT.aAy
open amO atB ak2
variable {M : Type*} [Qb M] [T2Space M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
set_option maxHeartbeats 2000000 in
theorem tRy (S : aAy g connection gamma)
    (hinj : Function.Injective (gamma : q9 → M))
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo gamma))
    (l7 : ∀ t : ℝ, jV (n := 3) (qo gamma) t ≠ 0)
    (W : (p : M) → TangentSpace (𝓡 3) p)
    (hW : ∀ s, W (qo gamma s) = bSv.dzK connection gamma s) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let B := fun theta => g.inner (S.disk.map (Proofs.lT.lO theta))
      (W (S.disk.map (Proofs.lT.lO theta)))
      (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
        (Proofs.lT.lO theta) (Proofs.lT.lO theta))
    let L := fun (h theta : ℝ) =>
      let z := e.symm (Real.exp (-h) • Proofs.lT.lO theta)
      fderiv ℝ (fun w => Real.log (S.aAf (e w))) z z / 2
    IntervalIntegrable B volume (-Real.pi) Real.pi ∧
      ∃ (h A : ℕ → ℝ), (∀ k, 0 < h k) ∧ Tendsto h atTop (𝓝 0) ∧
        Tendsto A atTop (𝓝 (2 * Real.pi + ∫ theta in (-Real.pi)..Real.pi, B theta)) ∧
        ∀ k, IntervalIntegrable (L (h k)) volume (-Real.pi) Real.pi ∧
          A k ≤ -(∫ theta in (-Real.pi)..Real.pi, L (h k) theta) := by
  classical
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let B := fun theta => g.inner (S.disk.map (Proofs.lT.lO theta))
    (W (S.disk.map (Proofs.lT.lO theta)))
    (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
      (Proofs.lT.lO theta) (Proofs.lT.lO theta))
  let L := fun (h theta : ℝ) =>
    let z := e.symm (Real.exp (-h) • Proofs.lT.lO theta)
    fderiv ℝ (fun w => Real.log (S.aAf (e w))) z z / 2
  have hB : Continuous B := S.tRz hinj hsmooth l7 W hW
  choose gE DE r d C F hr hd hdr hC hH hF hF1 hDF aru ads fq using
    fun a : ℝ => S.olJ hinj hsmooth l7 W hW a
  let P := fun a => e ∘ awh (e.symm (Proofs.lT.lO a))
  let H := fun a => (chartAt lQ (S.disk.map (Proofs.lT.lO a))) ∘
    S.disk.map ∘ P a
  let K := fun a => closedBall (0 : ℂ) (r a) ∩ {z | 0 ≤ z.im}
  let U := fun a => ball (0 : ℂ) (r a) ∩ {z | 0 < z.im}
  have hU (a : ℝ) : IsOpen (U a) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hUK (a : ℝ) : U a ⊆ K a := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  let V := fun a => Ioo (a - d a) (a + d a)
  have hcover : Icc (-Real.pi) Real.pi ⊆ ⋃ a, V a := by
    intro t _ht
    exact mem_iUnion.mpr ⟨t, by exact ⟨sub_lt_self _ (hd t), lt_add_of_pos_right _ (hd t)⟩⟩
  obtain ⟨N, hN, tag, cx6⟩ := olK
    (neg_lt_self Real.pi_pos) V (fun _ => isOpen_Ioo) hcover
  let v := fun k : ℕ => -Real.pi + (Real.pi - (-Real.pi)) * (k : ℝ) / N
  let a := fun i : Fin N => v i - tag i
  let b := fun i : Fin N => v (i.val + 1) - tag i
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hv0 : v 0 = -Real.pi := by simp only [v, Nat.cast_zero, mul_zero, zero_div, add_zero]
  have hvN : v N = Real.pi := by
    dsimp only [v]
    rw [mul_div_cancel_right₀ _ hNR.ne']
    ring
  have hvmono (k : ℕ) : v k ≤ v (k + 1) := by
    dsimp only [v]
    push_cast
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith [Real.pi_pos])) hNR.le
  have hab (i : Fin N) : a i ≤ b i := sub_le_sub_right (hvmono i) _
  have hcell (i : Fin N) : Icc (v i) (v (i.val + 1)) ⊆ V (tag i) := by
    simpa only [v, Nat.cast_add, Nat.cast_one] using cx6 i
  have hlocal (i : Fin N) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      t ∈ Icc (-d (tag i)) (d (tag i)) := by
    have hh := hcell i (show t + tag i ∈ Icc (v i) (v (i.val + 1)) by
      change v i - tag i ≤ t ∧ t ≤ v (i.val + 1) - tag i at ht
      constructor <;> linarith [ht.1, ht.2])
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  obtain ⟨R0, hR0, h4D, mo⟩ := S.olL
  have iJ : ∀ᶠ h : ℝ in 𝓝 0,
      (∀ i : Fin N, h < d (tag i)) ∧ R0 < Real.exp (-h) := by
    have fO : ∀ i : Fin N, ∀ᶠ h : ℝ in 𝓝 0, h < d (tag i) :=
      fun i => gt_mem_nhds (hd (tag i))
    have hlast : ∀ᶠ h : ℝ in 𝓝 0, R0 < Real.exp (-h) :=
      (Real.continuous_exp.comp continuous_neg).continuousAt.eventually
        (lt_mem_nhds (by simpa only [Function.comp_apply, neg_zero, Real.exp_zero] using h4D))
    exact (Filter.eventually_all.mpr fO).and hlast
  obtain ⟨eta, jh, fI1⟩ := Metric.mem_nhds_iff.mp iJ
  let delta := eta / 2
  have hdelta : 0 < delta := half_pos jh
  have tRA : delta < eta := by dsimp only [delta]; linarith
  have cQ (h : ℝ) (hh : h ∈ Icc (0 : ℝ) delta) :
      (∀ i : Fin N, h < d (tag i)) ∧ R0 < Real.exp (-h) := by
    apply fI1
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hh.1]
    exact hh.2.trans_lt tRA
  have afm (i : Fin N) (t : ℝ) (ht : t ∈ Icc (a i) (b i))
      (h : ℝ) (hh : h ∈ Icc (0 : ℝ) delta) :
      (t : ℂ) + (h : ℂ) * I ∈ K (tag i) := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, by simpa using hh.1⟩
    have a0p := abs_le.mpr (hlocal i t ht)
    have c8J := (cQ h hh).1 i
    calc
      ‖(t : ℂ) + (h : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(h : ℂ) * I‖ := norm_add_le _ _
      _ = |t| + h := by
        rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh.1]
      _ ≤ r (tag i) := by linarith [hdr (tag i), hr (tag i)]
  have eLZ (i : Fin N) (t : ℝ) (ht : t ∈ Icc (a i) (b i))
      (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) delta) :
      (t : ℂ) + (h : ℂ) * I ∈ U (tag i) := by
    refine ⟨mem_ball_zero_iff.mpr ?_, by simpa using hh.1⟩
    have a0p := abs_le.mpr (hlocal i t ht)
    have c8J := (cQ h ⟨hh.1.le, hh.2.le⟩).1 i
    calc
      ‖(t : ℂ) + (h : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(h : ℂ) * I‖ := norm_add_le _ _
      _ = |t| + h := by
        rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh.1]
      _ < r (tag i) := by linarith [hdr (tag i), hr (tag i)]
  let T := fun a z => (F a z).1
  let NN := fun a z => (F a z).2
  have hDN (s : ℝ) : MemLp (fun z => fderiv ℝ (NN s) z 1)
      2 (volume.restrict (K s ∩ U s)) := by
    rw [inter_eq_right.mpr (hUK s)]
    apply (hDF s).snd.ae_eq
    filter_upwards [ae_restrict_mem (hU s).measurableSet] with z hz
    have hfz := ((hF1 s).contDiffAt ((hU s).mem_nhds hz)).differentiableAt one_ne_zero
    exact (congrArg (fun L : ℂ →L[ℝ] lQ => L 1) hfz.hasFDerivAt.snd.fderiv).symm
  obtain ⟨h, hh, hlim, aeS⟩ := olM
    (fun i : Fin N => gE (tag i)) (fun i => DE (tag i))
    (fun i => H (tag i)) (fun i => T (tag i)) (fun i => NN (tag i))
    (fun _ _ => (1 : ℝ))
    (fun i => (isCompact_closedBall (0 : ℂ) (r (tag i))).inter_right
      (isClosed_le continuous_const continuous_im))
    (fun i => (bsY (hr (tag i))).2.2.1)
    (fun i => hU (tag i)) (fun i => hUK (tag i)) (fun i => hH (tag i))
    (fun _ => contDiffOn_const) (fun i => (hF (tag i)).fst)
    (fun i => (hF1 (tag i)).fst) (fun i => (hF (tag i)).snd)
    (fun i => (hF1 (tag i)).snd) (fun i => hDN (tag i))
    a b (fun i => C (tag i)) hdelta hab (fun i => hC (tag i)) afm eLZ
    (fun i t ht => (fq (tag i) t (hlocal i t ht)).1)
    (fun i z hz y hy => (norm_fst_le (F (tag i) z - F (tag i) y)).trans
      (aru (tag i) z hz y hy))
  let J := fun (i : Fin N) (h : ℝ) (t : ℝ) =>
    let z := (t : ℂ) + (h : ℂ) * I
    (gE (tag i)).inner (H (tag i) z)
      (awK (DE (tag i)) (H (tag i)) (T (tag i)) z 1)
      (NN (tag i) z)
  let A := fun k => 2 * Real.pi - ∑ i : Fin N, ∫ t in (a i)..(b i), J i (h k) t
  have hLC (k : ℕ) : Continuous (L (h k)) :=
    S.olN (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hh k).1))
      (fun z hz => mo z (by
        rw [hz]
        exact (cQ (h k) ⟨(hh k).1.le, (hh k).2.le⟩).2) (by
        rw [hz]
        exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hh k).1)))
  have hJC (i : Fin N) (k : ℕ) : ContinuousOn (J i (h k)) (Icc (a i) (b i)) :=
    (tRx (DE (tag i)) (hU (tag i))
      ((hH (tag i)).mono (hUK (tag i))) (hF1 (tag i)).fst
      ((hF (tag i)).snd.mono (hUK (tag i)))).comp
        (continuous_ofReal.add continuous_const).continuousOn (fun t ht => eLZ i t ht _ (hh k))
  have dli (i : Fin N) : Tendsto (fun k => ∫ t in (a i)..(b i), J i (h k) t)
      atTop (𝓝 (-(∫ t in (a i)..(b i), B (t + tag i)))) := by
    have heq : (∫ t in (a i)..(b i), (gE (tag i)).inner (H (tag i) (t : ℂ))
        (deriv (fun s : ℝ => T (tag i) (s : ℂ)) t +
          ajw (DE (tag i)) (H (tag i) (t : ℂ))
            (fderivWithin ℝ (H (tag i)) (K (tag i)) (t : ℂ) 1)
            (T (tag i) (t : ℂ))) (NN (tag i) (t : ℂ))) =
        -(∫ t in (a i)..(b i), B (t + tag i)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t ht
      exact (fq (tag i) t (hlocal i t (by
        simpa only [uIcc_of_le (hab i)] using ht))).2
    have hh' := aeS i
    simp only [one_mul] at hh'
    rw [heq] at hh'
    exact hh'
  have enF : (∑ i : Fin N, ∫ t in (a i)..(b i), B (t + tag i)) =
      ∫ t in (-Real.pi)..Real.pi, B t := by
    simpa only [a, b, hv0, hvN] using k2I v tag B
      (fun _ _ => hB.intervalIntegrable _ _)
  have oT : (∑ i : Fin N, (b i - a i)) = 2 * Real.pi := by
    have hc := k2I v tag (fun _ => (1 : ℝ))
      (fun _ _ => intervalIntegrable_const)
    have hc' : (∑ i : Fin N, (b i - a i)) = Real.pi - (-Real.pi) := by
      simpa only [a, b, intervalIntegral.integral_const, smul_eq_mul, mul_one,
        hv0, hvN] using hc
    exact hc'.trans (by ring)
  have a0q : Tendsto A atTop
      (𝓝 (2 * Real.pi + ∫ t in (-Real.pi)..Real.pi, B t)) := by
    have hs := tendsto_finsetSum Finset.univ (fun i _ => dli i)
    have ha := (tendsto_const_nhds : Tendsto (fun _ : ℕ => 2 * Real.pi)
      atTop (𝓝 (2 * Real.pi))).sub hs
    simpa only [Finset.sum_neg_distrib, enF, sub_neg_eq_add, A] using ha
  refine ⟨hB.intervalIntegrable _ _, h, A, fun k => (hh k).1, hlim, a0q, ?_⟩
  intro k
  refine ⟨(hLC k).intervalIntegrable _ _, ?_⟩
  have hle (i : Fin N) : (∫ t in (a i)..(b i), L (h k) (t + tag i)) ≤
      (∫ t in (a i)..(b i), J i (h k) t) - (b i - a i) := by
    have hi := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun t => L (h k) (t + tag i)) (g := fun t => J i (h k) t - 1) (hab i)
      (((hLC k).comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
      (((hJC i k).sub continuousOn_const).intervalIntegrable_of_Icc (hab i))
      (fun t ht => ?_)
    · simpa only [intervalIntegral.integral_sub
        ((hJC i k).intervalIntegrable_of_Icc (hab i)) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_one] using hi
    · have hp := olO (tag i) t (h k)
      have he : awh (e.symm (Proofs.lT.lO (tag i)))
          ((t : ℂ) + (h k : ℂ) * I) =
          e.symm (Real.exp (-h k) • Proofs.lT.lO (t + tag i)) := by
        exact (e.symm_apply_apply _).symm.trans (congrArg e.symm hp)
      have hi := ads (tag i) ((t : ℂ) + (h k : ℂ) * I) (eLZ i t ht _ (hh k))
      change fderiv ℝ (fun w => Real.log (S.aAf (e w)))
          (awh (e.symm (Proofs.lT.lO (tag i)))
            ((t : ℂ) + (h k : ℂ) * I))
          (awh (e.symm (Proofs.lT.lO (tag i)))
            ((t : ℂ) + (h k : ℂ) * I)) / 2 ≤ J i (h k) t - 1 at hi
      rw [he] at hi
      exact hi
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
  have jr6 : (∑ i : Fin N, ∫ t in (a i)..(b i), L (h k) (t + tag i)) =
      ∫ t in (-Real.pi)..Real.pi, L (h k) t := by
    simpa only [a, b, hv0, hvN] using k2I v tag (L (h k))
      (fun _ _ => (hLC k).intervalIntegrable _ _)
  rw [jr6, Finset.sum_sub_distrib, oT] at hsum
  dsimp only [A]
  linarith
end PoincareMT.aAy
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory Complex InnerProductSpace
open scoped Topology ContDiff Manifold
namespace PoincareMT.ak2
private theorem tSd {x a : aW} (hxa : x ≠ a) (w : aW) :
    fderiv ℝ (fun y : aW => Real.log ‖y - a‖) x w =
      inner ℝ (x - a) w / ‖x - a‖ ^ 2 := by
  have hn : ‖x - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa))
  have heq : (fun y : aW => Real.log ‖y - a‖) =
      fun y => (1 / 2 : ℝ) * Real.log (‖y - a‖ ^ 2) := by
    funext y
    rw [Real.log_pow]
    norm_num
    ring
  have hh := (((hasFDerivAt_id x).sub_const a).norm_sq.log hn).const_mul (1 / 2)
  simp only [id_eq] at hh
  rw [heq, hh.fderiv]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply]
  ring
private theorem tSe {x a : aW} (ha : ‖a‖ < ‖x‖) :
    0 ≤ fderiv ℝ (fun y : aW => Real.log ‖y - a‖) x x := by
  have hxa : x ≠ a := fun h => (lt_irrefl ‖a‖) (h ▸ ha)
  rw [tSd hxa]
  apply div_nonneg _ (sq_nonneg _)
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hcs := real_inner_le_norm a x
  have hx := norm_nonneg x
  nlinarith
end PoincareMT.ak2
namespace PoincareMT.aAy
open ak2
variable {M : Type*} [Qb M]
  [Qc lQ M] [Qd (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
set_option maxHeartbeats 1400000 in
theorem tSf (S : aAy g connection gamma) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let L := fun (R theta : ℝ) =>
      let z := e.symm (R • Proofs.lT.lO theta)
      fderiv ℝ (fun w => Real.log (S.aAf (e w))) z z / 2
    ∃ R0 : ℝ, 0 < R0 ∧ R0 < 1 ∧ ∀ R : ℝ, R0 < R → R < 1 →
      IntervalIntegrable (L R) volume (-Real.pi) Real.pi ∧
        -(∫ theta in (-Real.pi)..Real.pi, L R theta) ≤
          ∫ z in closedBall (0 : aW) R, csu S.aAf z := by
  classical
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let f := fun y : aW => Real.log (S.aAf y)
  let L := fun (R theta : ℝ) =>
    let z := e.symm (R • Proofs.lT.lO theta)
    fderiv ℝ (fun w => Real.log (S.aAf (e w))) z z / 2
  obtain ⟨R0, hR0, h4D, hpos⟩ := S.olL
  obtain ⟨B, m, v, hB, hv, oA, d4s⟩ := S.tSg
  have akf (a : ℂ) (ha : a ∈ B) : ‖e a‖ ≤ R0 := by
    by_contra! hn
    have ha1 : ‖e a‖ < 1 := by
      change ‖orthonormalBasisOneI.repr a‖ < 1
      rw [orthonormalBasisOneI.repr.norm_map]
      exact mem_ball_zero_iff.mp ((hB a).mp ha).1
    have hp := hpos (e a) hn ha1
    rw [((hB a).mp ha).2] at hp
    exact (lt_irrefl 0) hp
  let U : Set aW := {z | R0 < ‖z‖ ∧ ‖z‖ < 1}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsmooth (x : aW) (hx : x ∈ U) : ContDiffAt ℝ ∞ f x := by
    have hball : e.symm x ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      change ‖orthonormalBasisOneI.repr.symm x‖ < 1
      rw [orthonormalBasisOneI.repr.symm.norm_map]
      exact hx.2
    have hh := S.fI0.contDiffAt (isOpen_ball.mem_nhds hball)
    have hc : ContDiffAt ℝ ∞ S.aAf x := e.contDiffAt_comp_iff.mp hh
    exact hc.log (hpos x hx.1 hx.2).ne'
  have hlocal (x : aW) (hx : x ∈ U) :
      v =ᶠ[𝓝 x] fun y => f y / 2 - ∑ a ∈ B, (m a : ℝ) * Real.log ‖y - e a‖ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    apply oA y (mem_ball_zero_iff.mpr hy.2)
    intro hb
    have hh := akf (e.symm y) hb
    rw [e.apply_symm_apply] at hh
    exact (not_lt_of_ge hh) hy.1
  have hderiv (x : aW) (hx : x ∈ U) :
      fderiv ℝ v x x = fderiv ℝ f x x / 2 -
        ∑ a ∈ B, (m a : ℝ) * fderiv ℝ (fun y : aW => Real.log ‖y - e a‖) x x := by
    have hlog (a : ℂ) (ha : a ∈ B) :
        DifferentiableAt ℝ (fun y : aW => Real.log ‖y - e a‖) x :=
      (olV (fun h => by
        have hn := akf a ha
        rw [← h] at hn
        exact (not_lt_of_ge hn) hx.1)).1.differentiableAt (by norm_num)
    have hs := HasFDerivAt.fun_sum (fun a ha => (hlog a ha).hasFDerivAt.const_mul (m a : ℝ))
    have hh := (((hsmooth x hx).differentiableAt (by simp)).hasFDerivAt.mul_const
      ((2 : ℝ)⁻¹)).sub hs
    change HasFDerivAt (fun y => f y * (2 : ℝ)⁻¹ -
      ∑ a ∈ B, (m a : ℝ) * Real.log ‖y - e a‖) _ x at hh
    rw [(hlocal x hx).fderiv_eq]
    simp only [div_eq_mul_inv]
    rw [hh.fderiv]
    simp only [sub_apply, smul_apply, sum_apply, smul_eq_mul]
    ring
  refine ⟨R0, hR0, h4D, ?_⟩
  intro R hRR hR1
  have hR : 0 < R := hR0.trans hRR
  let x := fun theta => R • Proofs.lT.lO theta
  have hxnorm (theta : ℝ) : ‖x theta‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, Proofs.lT.amC, mul_one]
  have hxU (theta : ℝ) : x theta ∈ U := by
    change R0 < ‖x theta‖ ∧ ‖x theta‖ < 1
    rw [hxnorm]
    exact ⟨hRR, hR1⟩
  have hLC : Continuous (L R) := S.olN hR hR1
    (fun z hz => hpos z (hz ▸ hRR) (hz ▸ hR1))
  have hVC : Continuous (fun theta =>
      fderiv ℝ v (x theta) (Proofs.lT.lO theta)) := by
    have hDf := (hv.fderiv_of_isOpen isOpen_ball (m := 0) (by norm_num)).continuousOn
    have hxC : Continuous x := Proofs.lT.aDi.continuous.const_smul R
    have hcomp : Continuous (fun theta => fderiv ℝ v (x theta)) :=
      hDf.comp_continuous hxC (fun theta => mem_ball_zero_iff.mpr ((hxnorm theta) ▸ hR1))
    exact hcomp.clm_apply Proofs.lT.aDi.continuous
  have hpoint (theta : ℝ) : -L R theta ≤
      -R * fderiv ℝ v (x theta) (Proofs.lT.lO theta) := by
    have hc := ((hsmooth (x theta) (hxU theta)).differentiableAt (by simp)).hasFDerivAt
    have hc' : HasFDerivAt f (fderiv ℝ f (x theta)) (e (e.symm (x theta))) := by
      simpa only [e.apply_symm_apply] using hc
    have he := congrArg (fun A : ℂ →L[ℝ] ℝ => A (e.symm (x theta)))
      (hc'.comp (e.symm (x theta)) e.hasFDerivAt).fderiv
    have hL : L R theta = fderiv ℝ f (x theta) (x theta) / 2 := by
      change fderiv ℝ (f ∘ e) (e.symm (x theta)) (e.symm (x theta)) / 2 = _
      rw [he, ContinuousLinearMap.comp_apply]
      change fderiv ℝ f (x theta) (e (e.symm (x theta))) / 2 = _
      rw [e.apply_symm_apply]
    have hsum : 0 ≤ ∑ a ∈ B, (m a : ℝ) *
        fderiv ℝ (fun y : aW => Real.log ‖y - e a‖) (x theta) (x theta) := by
      exact Finset.sum_nonneg (fun a ha => mul_nonneg (Nat.cast_nonneg _)
        (tSe ((akf a ha).trans_lt ((hxnorm theta).symm ▸ hRR))))
    have hvx := hderiv (x theta) (hxU theta)
    have tSh : fderiv ℝ v (x theta) (x theta) =
        R * fderiv ℝ v (x theta) (Proofs.lT.lO theta) := by
      exact (fderiv ℝ v (x theta)).map_smul R (Proofs.lT.lO theta)
    rw [hL]
    rw [tSh] at hvx
    linarith
  have hle := intervalIntegral.integral_mono_on (μ := volume) (a := -Real.pi) (b := Real.pi)
    (f := fun theta => -L R theta)
    (g := fun theta => -R * fderiv ℝ v (x theta) (Proofs.lT.lO theta))
    (by linarith [Real.pi_pos]) (hLC.neg.intervalIntegrable _ _)
    ((hVC.const_mul (-R)).intervalIntegrable _ _) (fun theta _ => hpoint theta)
  have hs := (d4s R hR hR1).2
  change (∫ z in closedBall (0 : aW) R, csu S.aAf z) =
    -R * ∫ theta in (-Real.pi)..Real.pi,
      fderiv ℝ v (x theta) (Proofs.lT.lO theta) at hs
  refine ⟨hLC.intervalIntegrable _ _, ?_⟩
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hle
  exact hle.trans_eq hs.symm
end PoincareMT.aAy
end
end
section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff SchwartzMap ENNReal
namespace PoincareMT.avb
theorem t2a :
    ∃ R : ℝ, 0 < R ∧ ∀ (p : ℂ), ‖p‖ = 1 →
      ∀ (u : Lp ℝ 2 (volume.restrict n7))
        (d : Fin 2 → Lp ℝ 2 (volume.restrict n7))
        (b : Lp ℝ 2 aER),
      bvq u d (a5q b) →
      let K := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
      let P := aoX p
      ∃ (U : Lp ℝ 2 (volume.restrict K))
        (D : Fin 2 → Lp ℝ 2 (volume.restrict K))
        (B : Lp ℝ 2 (volume.restrict (Icc (-R) R))),
        U =ᵐ[volume.restrict K] (fun z => u (P z)) ∧
        (∀ i, D i =ᵐ[volume.restrict K] fun z =>
          ∑ j : Fin 2, (fderiv ℝ P z (EuclideanSpace.basisFun (Fin 2) ℝ i)) j * d j (P z)) ∧
        B =ᵐ[volume.restrict (Icc (-R) R)] (fun s =>
          b (P (s • EuclideanSpace.basisFun (Fin 2) ℝ 0))) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᵐ r ∂volume.restrict (Icc ε R),
          MemLp (fun θ => -r * Real.sin θ * D 0 (r • Proofs.lT.lO θ) +
            r * Real.cos θ * D 1 (r • Proofs.lT.lO θ))
              2 (volume.restrict (Icc (0 : ℝ) Real.pi)) ∧
          ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 Real.pi ∧
            (v =ᵐ[volume.restrict (Icc (0 : ℝ) Real.pi)]
              fun θ => U (r • Proofs.lT.lO θ)) ∧
            v 0 = B r ∧ v Real.pi = B (-r) ∧
            (∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
              v t - v s = ∫ θ in s..t,
                -r * Real.sin θ * D 0 (r • Proofs.lT.lO θ) +
                  r * Real.cos θ * D 1 (r • Proofs.lT.lO θ)) ∧
            ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2),
              (∫ z in closedBall (0 : aW) r ∩ {z | 0 ≤ z 1},
                D i z * test z + U z *
                  fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
                r * (∫ θ in (0 : ℝ)..Real.pi,
                  v θ * test (r • Proofs.lT.lO θ) *
                    Proofs.lT.lO θ i) -
                  (EuclideanSpace.basisFun (Fin 2) ℝ 1) i *
                    ∫ s in (-r)..r, B s * test (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
  obtain ⟨R0, hR0, r7⟩ := t2b
  let R := min R0 Real.pi
  have hR : 0 < R := lt_min hR0 Real.pi_pos
  have cHt : R ≤ R0 := min_le_left _ _
  have hRπ : R ≤ Real.pi := min_le_right _ _
  refine ⟨R, hR, ?_⟩
  intro p hp u d b htrace
  obtain ⟨f, A0, D0, C, U0, d0, hf, hA0, hD0, hC, hU0, hd0,
      hAU, hDd, hCb⟩ := r7 p hp u d b htrace
  let K0 := closedBall (0 : aW) R0 ∩ {z | 0 ≤ z 1}
  let K := closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}
  let μ0 := volume.restrict K0
  let μ := volume.restrict K
  let P := aoX p
  have asp : K ⊆ K0 := inter_subset_inter (closedBall_subset_closedBall cHt) Subset.rfl
  have hμ : μ ≤ (1 : ENNReal) • μ0 := by
    simpa only [one_smul] using (Measure.restrict_mono asp le_rfl : μ ≤ μ0)
  let T : Lp ℝ 2 μ0 →L[ℝ] Lp ℝ 2 μ :=
    Lp.LpToLpOfMeasureLeSMul (by norm_num : (1 : ENNReal) ≠ ⊤) hμ
  have hT (V : Lp ℝ 2 μ0) : T V =ᵐ[μ] V :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (by norm_num : (1 : ENNReal) ≠ ⊤) hμ V
  let A (n : ℕ) := T (A0 n)
  let Ds (n : ℕ) (i : Fin 2) := T (D0 n i)
  let U := T U0
  let D (i : Fin 2) := T (d0 i)
  have hAn (n : ℕ) : A n =ᵐ[μ] fun z => f n (P z) :=
    (hT (A0 n)).trans (ae_restrict_of_ae_restrict_of_subset asp (hA0 n))
  have hDn (n : ℕ) (i : Fin 2) : Ds n i =ᵐ[μ]
      fun z => fderiv ℝ (f n ∘ P) z (EuclideanSpace.basisFun (Fin 2) ℝ i) :=
    (hT (D0 n i)).trans (ae_restrict_of_ae_restrict_of_subset asp (hD0 n i))
  have hU : U =ᵐ[μ] fun z => u (P z) :=
    (hT U0).trans (ae_restrict_of_ae_restrict_of_subset asp hU0)
  have hD (i : Fin 2) : D i =ᵐ[μ] fun z =>
      ∑ j : Fin 2, (fderiv ℝ P z (EuclideanSpace.basisFun (Fin 2) ℝ i)) j * d j (P z) :=
    (hT (d0 i)).trans (ae_restrict_of_ae_restrict_of_subset asp (hd0 i))
  have a0q : Tendsto A atTop (𝓝 U) := (T.continuous.tendsto U0).comp hAU
  have ck4 (i : Fin 2) : Tendsto (fun n => Ds n i) atTop (𝓝 (D i)) :=
    (T.continuous.tendsto (d0 i)).comp (hDd i)
  obtain ⟨apT, B, eJc, hB, a7x⟩ := t2c hp hRπ f C b hC hCb
  have hfs (n : ℕ) : ContDiff ℝ 1 (f n ∘ P) :=
    ((hf n).comp (bWn p)).of_le (by simp)
  refine ⟨U, D, B, hU, hD, hB, ?_⟩
  intro ε hε
  have h5Q := opC hε (le_refl R) (fun n => f n ∘ P) hfs
    A Ds U D apT B hAn hDn eJc a0q ck4 a7x
  have hAC := opD hε (le_refl R) (fun n => f n ∘ P) hfs
    A Ds U D apT B hAn hDn eJc a0q ck4 a7x
  filter_upwards [h5Q, hAC] with r hrG hrA
  obtain ⟨_hMemU, hGr⟩ := hrG
  obtain ⟨t2d, v, fJp, hvU, hv0, hvπ, hvint⟩ := hrA
  refine ⟨t2d, v, fJp, hvU, hv0, hvπ, hvint, ?_⟩
  intro test i
  rw [hGr test i]
  congr 2
  apply intervalIntegral.integral_congr_ae_restrict
  have hv : v =ᵐ[volume.restrict (uIoc (0 : ℝ) Real.pi)]
      fun θ => U (r • Proofs.lT.lO θ) := ae_restrict_of_ae_restrict_of_subset
    (by simpa only [uIoc_of_le Real.pi_pos.le] using Ioc_subset_Icc_self) hvU
  filter_upwards [hv] with θ hθ
  rw [hθ]
end PoincareMT.avb
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
universe u
namespace PoincareMT
theorem tZb
    {M : Type u} [Qb M] [T2Space M]
    [Qc lQ M] [Qd (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {γ : yW (M := M)}
    (D : aok g γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D' : aok g γ, D'.area = D.area ∧
      IntegrableOn (agl g D'.map) n7 volume ∧
      (∫ z in n7, agl g D'.map z) < D.area + ε := by
  let e := orthonormalBasisOneI.repr
  let HC := n7.indicator (xZ g D.map)
  let H : ℂ → Matrix (Fin 2) (Fin 2) ℝ := HC ∘ e
  let C := (2 * D.axD) ^ 2
  have hs : MeasurableSet n7 := isClosed_closedBall.measurableSet
  have he : MeasurePreserving e volume volume := orthonormalBasisOneI.measurePreserving_repr
  have hei : MeasurePreserving e.symm volume volume :=
    orthonormalBasisOneI.measurePreserving_repr_symm
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have tZc : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  have hpre : e ⁻¹' n7 = closedBall (0 : ℂ) 1 := by
    ext z
    simp only [mem_preimage, n7, mem_closedBall_zero_iff, e.norm_map]
  have ooJ : e.symm ⁻¹' closedBall (0 : ℂ) 1 = n7 := by
    ext z
    simp only [mem_preimage, n7, mem_closedBall_zero_iff, e.symm.norm_map]
  have her : MeasurePreserving e (volume.restrict (closedBall (0 : ℂ) 1))
      (volume.restrict n7) := by
    simpa only [hpre] using he.restrict_preimage hs
  have js0 : MeasurePreserving e.symm (volume.restrict n7)
      (volume.restrict (closedBall (0 : ℂ) 1)) := by
    simpa only [ooJ] using hei.restrict_preimage
      (s := closedBall (0 : ℂ) 1) isClosed_closedBall.measurableSet
  have hHC : Integrable HC volume :=
    (tYQ D).1.integrable_indicator hs
  have hHI : Integrable H volume := he.integrable_comp_of_integrable hHC
  have tZd : ∀ᵐ z ∂volume, (HC z).PosSemidef ∧ ‖HC z‖ ≤ C := by
    have hb : ∀ᵐ z ∂volume, z ∈ n7 → ‖xZ g D.map z‖ ≤ C :=
      (ae_restrict_iff' hs).mp (oof D)
    filter_upwards [hb] with z hz
    by_cases hzd : z ∈ n7
    · simpa only [HC, indicator_of_mem hzd] using
        And.intro (k3F g D.map z) (hz hzd)
    · simp only [HC, indicator_of_notMem hzd, norm_zero]
      exact ⟨Matrix.PosSemidef.zero, sq_nonneg _⟩
  have hHb : ∀ᵐ z ∂volume, (H z).PosSemidef ∧ ‖H z‖ ≤ C :=
    he.quasiMeasurePreserving.ae tZd
  have aYL (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      H z = xZ g D.map (e z) := by
    change n7.indicator (xZ g D.map) (e z) = _
    exact indicator_of_mem (by rwa [← hpre] at hz) _
  have tZe (z : aW) (hz : z ∈ n7) :
      H (e.symm z) = xZ g D.map z := by
    have hz' : e.symm z ∈ closedBall (0 : ℂ) 1 := by
      change z ∈ e.symm ⁻¹' closedBall (0 : ℂ) 1
      rwa [ooJ]
    simpa only [e.apply_symm_apply] using aYL (e.symm z) hz'
  obtain ⟨K, δ, hδ, hK, hpos, hzero, hout, hWi, tZf⟩ :=
    Matrix.tZg H hHI.locallyIntegrable hHb hε
  let KP := K ∘ e.symm
  have tZh : ContDiff ℝ ∞ KP := hK.comp e.symm.toContinuousLinearEquiv.contDiff
  have ooK (z : aW) : (KP z).PosDef := hpos (e.symm z)
  have tZi : ∀ᶠ z in 𝓝 (0 : aW), KP z = δ • 1 := by
    have ht : Tendsto e.symm (𝓝 (0 : aW)) (𝓝 (0 : ℂ)) := by
      simpa only [map_zero] using e.symm.continuous.tendsto (0 : aW)
    exact ht.eventually hzero
  have tZj (z : aW) (hz : 1 ≤ ‖z‖) : KP z = δ • 1 :=
    hout (e.symm z) (by simpa only [e.symm.norm_map] using hz)
  let W := fun z => Matrix.cfJ (K z) (H z)
  let WP := fun z => Matrix.cfJ (KP z) (xZ g D.map z)
  have ooL : (W ∘ e.symm) =ᵐ[volume.restrict n7] WP := by
    filter_upwards [ae_restrict_mem hs] with z hz
    dsimp only [Function.comp_apply, W, WP, KP]
    rw [tZe z hz]
  have tZk : IntegrableOn WP n7 volume :=
    (js0.integrable_comp_of_integrable hWi).congr ooL
  have tZl : (∫ z in n7, WP z) = ∫ z in closedBall (0 : ℂ) 1, W z := by
    calc
      _ = ∫ z in n7, W (e.symm z) := integral_congr_ae ooL.symm
      _ = _ := js0.integral_comp tZc W
  have aeW : (∫ z in closedBall (0 : ℂ) 1, Real.sqrt (H z).det) = D.area := by
    calc
      _ = ∫ z in closedBall (0 : ℂ) 1, Real.sqrt (xZ g D.map (e z)).det := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
        rw [aYL z hz]
      _ = ∫ z in n7, Real.sqrt (xZ g D.map z).det :=
        her.integral_comp hemb (fun z => Real.sqrt (xZ g D.map z).det)
      _ = D.area := by
        change (∫ z in n7, Real.sqrt (xZ g D.map z).det) =
          ∫ z in n7, bxx g D.map z
        apply integral_congr_ae
        filter_upwards [] with z
        change Real.sqrt (xZ g D.map z).det =
          Real.sqrt (max 0 (xZ g D.map z).det)
        rw [max_eq_right (k3F g D.map z).det_nonneg]
  obtain ⟨Φ, hΦ, hΨ, hclosed, hopen, hiso⟩ :=
    onU KP tZh ooK δ tZi tZj
  obtain ⟨D', fCv, cOK, hE⟩ :=
    tXb D KP ooK Φ hΦ hΨ hclosed hopen hiso tZk
  refine ⟨D', fCv, cOK, ?_⟩
  rw [hE, tZl]
  simpa only [aeW] using tZf
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap
universe u
namespace PoincareMT.aqW
theorem fdO {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M] {N : ℕ} {α : Type*}
    (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (q : α → M) (d : Fin 2 → α → Qa ℝ (Fin N)) (z : α) :
    0 ≤ axJ g e q d z := by
  unfold axJ
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    h5w                 g e (q z) (d i z))
theorem oog
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : Qp (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    (E0 : ℝ) (hE0 : 0 ≤ E0) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (U : Set aW) (F : atO e U), IsOpen U →
        czI g F → ∀ (x : aW) (ε R : ℝ),
          0 < ε → ε < R → closedBall x R ⊆ U →
          (∫ z in closedBall x R, axJ g e F.value F.derivative z) ≤ E0 →
          ∀ᵐ r ∂volume.restrict (Ioo ε R),
            (∫ z in closedBall x r, axJ g e F.value F.derivative z) ≤
              K * r * deriv (fun s => ∫ z in closedBall x s,
                axJ g e F.value F.derivative z) r := by
  obtain ⟨δ, A, hδ, hA, bxN⟩ :=
    tXj g e he hinj hemb compact
  obtain ⟨c, C, hc, _, hb⟩ := eqk g e he hinj compact
  let a := 2 * A / c
  let b := 4 * Real.pi * E0 / (c * δ ^ 2)
  let K := 1 + a + b
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have hK : 1 ≤ K := by dsimp only [K]; linarith
  have haK : a ≤ K := by dsimp only [K]; linarith
  have hbK : b ≤ K := by dsimp only [K]; linarith
  refine ⟨K, hK, ?_⟩
  intro U F hU hmin x ε R hε hεR hRU ajC
  have hR : 0 < R := hε.trans hεR
  have hclosed : IsClosed (range e) := by
    simpa only [image_univ] using (compact.image he.continuous).isClosed
  have agL := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    (F.tXV hU hclosed x hε hR.le hRU)
  have alh := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    (F.tW2 hU x hε hR.le hRU)
  have zQ := ae_restrict_of_ae_restrict_of_subset
    (show Ioo ε R ⊆ Ioo (0 : ℝ) R from fun _ hr => ⟨hε.trans hr.1, hr.2⟩)
    (F.k3P g he hinj hemb compact x hR hRU).2
  filter_upwards [agL, alh, zQ, ae_restrict_mem measurableSet_Ioo]
    with r agL alh zQ hrange
  have hr : 0 < r := hε.trans hrange.1
  have hDU : closedBall x r ⊆ U :=
    (closedBall_subset_closedBall hrange.2.le).trans hRU
  obtain ⟨hW, V, _, hper, htrace, htarget, hac, hinc⟩ := agL
  obtain ⟨hei, hderiv⟩ := zQ
  let W (θ : ℝ) := (-r * Real.sin θ) • F.derivative 0 (ad2 x (r, θ)) +
    (r * Real.cos θ) • F.derivative 1 (ad2 x (r, θ))
  let en := axJ g e F.value F.derivative
  let E (s : ℝ) := ∫ z in closedBall x s, en z
  have hen (z : aW) : 0 ≤ en z := fdO g e F.value F.derivative z
  have e9J : 0 ≤ deriv E r := by
    rw [hderiv.deriv]
    exact mul_nonneg hr.le (integral_nonneg (fun θ => hen (ad2 x (r, θ))))
  have hX : 0 ≤ r * deriv E r := mul_nonneg hr.le e9J
  have hpoint (θ : ℝ) : (c / 2) * ‖W θ‖ ^ 2 ≤ r ^ 2 * en (ad2 x (r, θ)) := by
    have h1 := mul_le_mul_of_nonneg_left
      (k3Q (F.derivative 0 (ad2 x (r, θ)))
        (F.derivative 1 (ad2 x (r, θ))) r θ)
      (show 0 ≤ c / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left
      (fJl g e hb F.value F.derivative
        (ad2 x (r, θ))).1 (sq_nonneg r)
    simp only [Fin.sum_univ_two] at h2
    dsimp only [W, en]
    nlinarith only [h1, h2]
  have hi : (c / 2) * (∫ θ in Icc (-Real.pi) Real.pi, ‖W θ‖ ^ 2) ≤
      r ^ 2 * ∫ θ in Icc (-Real.pi) Real.pi, en (ad2 x (r, θ)) := by
    simpa only [integral_const_mul] using integral_mono_ae
      (hW.norm.integrable_sq.const_mul (c / 2)) (hei.const_mul (r ^ 2))
      (ae_of_all _ hpoint)
  have aTm : (∫ θ in Icc (-Real.pi) Real.pi, ‖W θ‖ ^ 2) ≤
      (2 / c) * (r * deriv E r) := by
    calc
      _ ≤ (r ^ 2 * ∫ θ in Icc (-Real.pi) Real.pi, en (ad2 x (r, θ))) / (c / 2) := by
        apply (le_div_iff₀ (show 0 < c / 2 by positivity)).mpr
        simpa only [mul_comm] using hi
      _ = _ := by rw [hderiv.deriv]; dsimp only [en]; field_simp
  have hEr : E r ≤ E0 := by
    apply le_trans _ ajC
    exact setIntegral_mono_set
      (F.boa g he hinj hemb compact (closedBall x R)
        (isCompact_closedBall x R) hRU)
      (ae_of_all _ hen)
      (ae_of_all _ (fun _ hz => closedBall_subset_closedBall hrange.2.le hz))
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  by_cases cQ : ∀ θ ∈ Icc (-Real.pi) Real.pi, ‖V θ - V (-Real.pi)‖ < δ
  · obtain ⟨G, anQ, hGE⟩ := bxN U F x r hr hDU V W
      (on5 hac) hper htarget htrace hW hinc cQ alh
    have hAE : G.value =ᵐ[volume.restrict (U \ closedBall x r)] F.value := by
      filter_upwards [ae_restrict_mem (hU.measurableSet.diff isClosed_closedBall.measurableSet)]
        with z hz
      exact (anQ z hz.2).1
    calc
      _ ≤ ∫ z in closedBall x r, axJ g e G.value G.derivative z :=
        hmin x r hr hDU G hAE
      _ ≤ A * ∫ θ in Icc (-Real.pi) Real.pi, ‖W θ‖ ^ 2 := hGE
      _ ≤ A * ((2 / c) * (r * deriv E r)) := mul_le_mul_of_nonneg_left aTm hA.le
      _ = a * (r * deriv E r) := by dsimp only [a]; ring
      _ ≤ K * r * deriv E r := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right haK hX
  · push Not at cQ
    obtain ⟨θ, hθ, hθδ⟩ := cQ
    have aE5 := gta hπ hW hinc
      (-Real.pi) ⟨le_rfl, hπ⟩ θ hθ
    have hdelta : δ ^ 2 ≤ (4 * Real.pi / c) * (r * deriv E r) := by
      calc
        _ ≤ ‖V θ - V (-Real.pi)‖ ^ 2 := pow_le_pow_left₀ hδ.le hθδ 2
        _ ≤ (Real.pi - -Real.pi) * ∫ θ in Icc (-Real.pi) Real.pi, ‖W θ‖ ^ 2 := aE5
        _ ≤ (Real.pi - -Real.pi) * ((2 / c) * (r * deriv E r)) :=
          mul_le_mul_of_nonneg_left aTm (by linarith [Real.pi_pos])
        _ = _ := by ring
    have abo : E0 ≤ b * (r * deriv E r) := by
      have h := mul_le_mul_of_nonneg_left hdelta (show 0 ≤ E0 / δ ^ 2 by positivity)
      calc
        E0 = (E0 / δ ^ 2) * δ ^ 2 := by field_simp
        _ ≤ (E0 / δ ^ 2) * ((4 * Real.pi / c) * (r * deriv E r)) := h
        _ = _ := by dsimp only [b]; ring
    exact hEr.trans (abo.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hbK hX))
end PoincareMT.aqW
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Complex Metric
open scoped Topology Manifold ContDiff InnerProductSpace
universe u v
namespace PoincareMT
private theorem t07 (E P q t : ℝ) (hd : 1 - t ^ 2 * q ≠ 0) :
    HasDerivAt (fun s : ℝ => ((1 + s ^ 2 * q) * E - s * P) / (1 - s ^ 2 * q))
      ((4 * t * q * E - (1 + t ^ 2 * q) * P) / (1 - t ^ 2 * q) ^ 2) t := by
  have hsq := ((hasDerivAt_id t).pow 2).mul_const q
  convert! ((((hasDerivAt_const t 1).add hsq).mul_const E).sub
    ((hasDerivAt_id t).mul_const P)).div ((hasDerivAt_const t 1).sub hsq) hd using 1
  dsimp
  ring
private theorem t08 (E P q t C : ℝ)
    (hq : 0 ≤ q) (hC : q ≤ C) (ht : |t| < 1) (htq : t ^ 2 * q < 1 / 2) :
    ‖(4 * t * q * E - (1 + t ^ 2 * q) * P) / (1 - t ^ 2 * q) ^ 2‖ ≤
      16 * C * ‖E‖ + 8 * ‖P‖ := by
  have hC0 := hq.trans hC
  have hqt : 0 ≤ t ^ 2 * q := mul_nonneg (sq_nonneg t) hq
  have hd : 0 < 1 - t ^ 2 * q := by linarith
  have c7G : 0 < (1 - t ^ 2 * q) ^ 2 := sq_pos_of_pos hd
  have hlo : (1 / 4 : ℝ) ≤ (1 - t ^ 2 * q) ^ 2 := by nlinarith
  have fO : ‖4 * t * q * E‖ ≤ 4 * C * ‖E‖ := by
    simp only [norm_mul, Real.norm_ofNat, Real.norm_eq_abs, abs_of_nonneg hq]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg E)
    nlinarith [mul_le_mul_of_nonneg_right ht.le hq]
  have kJ : ‖(1 + t ^ 2 * q) * P‖ ≤ 2 * ‖P‖ := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + t ^ 2 * q)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg P)
  have hnum := (norm_sub_le (4 * t * q * E) ((1 + t ^ 2 * q) * P)).trans
    (add_le_add fO kJ)
  rw [norm_div, Real.norm_of_nonneg (sq_nonneg _)]
  apply (div_le_iff₀ c7G).mpr
  have hb : 0 ≤ 16 * C * ‖E‖ + 8 * ‖P‖ := by positivity
  have hh := mul_le_mul_of_nonneg_left hlo hb
  nlinarith only [hnum, hh]
private theorem t09 {X : Type v} [Qj X]
    (mu : Measure X) (E P q : X → ℝ) (hE : Integrable E mu) (hP : Integrable P mu)
    (hq : AEStronglyMeasurable q mu) {C : ℝ} (hbound : ∀ z, 0 ≤ q z ∧ q z ≤ C) :
    HasDerivAt (fun t : ℝ => ∫ z,
      ((1 + t ^ 2 * q z) * E z - t * P z) / (1 - t ^ 2 * q z) ∂mu)
      (-(∫ z, P z ∂mu)) 0 := by
  let S : Set ℝ := {t | |t| < 1 ∧ t ^ 2 * C < 1 / 2}
  have hS : S ∈ 𝓝 (0 : ℝ) := by
    apply IsOpen.mem_nhds
    · exact (isOpen_lt continuous_abs continuous_const).inter
        (isOpen_lt ((continuous_id.pow 2).mul continuous_const) continuous_const)
    · norm_num [S]
  let V := fun t z => ((1 + t ^ 2 * q z) * E z - t * P z) / (1 - t ^ 2 * q z)
  let W := fun t z => (4 * t * q z * E z - (1 + t ^ 2 * q z) * P z) /
    (1 - t ^ 2 * q z) ^ 2
  have cQ (t : ℝ) (ht : t ∈ S) (z : X) : t ^ 2 * q z < 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hbound z).2 (sq_nonneg t)).trans_lt ht.2
  have hmeas (t : ℝ) : AEStronglyMeasurable (V t) mu :=
    (((aestronglyMeasurable_const.add (hq.const_mul _)).mul hE.1).sub
      (hP.1.const_mul t)).div₀ (aestronglyMeasurable_const.sub (hq.const_mul _))
  have hV0 : V 0 = E := by funext z; simp [V]
  have hW0 : W 0 = fun z => -P z := by funext z; simp [W]
  obtain ⟨_hint, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := V) (F' := W) (bound := fun z => 16 * C * ‖E z‖ + 8 * ‖P z‖) hS
    (Eventually.of_forall hmeas) (hV0 ▸ hE) (hW0 ▸ hP.1.neg)
    (ae_of_all _ fun z t ht => t08 _ _ _ _ _
      (hbound z).1 (hbound z).2 ht.1 (cQ t ht z))
    ((hE.norm.const_mul (16 * C)).add (hP.norm.const_mul 8))
    (ae_of_all _ fun z t ht => t07 _ _ _ _
      (by linarith [cQ t ht z]))
  simpa only [hW0, integral_neg] using hderiv
variable {M : Type u} [Qb M] [Qc lQ M]
  [Qd (𝓡 3) ∞ M] {N : ℕ} {e : M → Qa ℝ (Fin N)}
  {gamma : q9 → M}
private theorem gtj (g : RiemannianMetric 3 M)
    (he : Qp (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    (F : awE e gamma) (i j : Fin 2) :
    Integrable (fun z => aTv g e (F.value z)
      (F.derivative i z) (F.derivative j z)) (volume.restrict n7) := by
  let V := Qa ℝ (Fin N)
  let mu := volume.restrict n7
  let : TopologicalSpace.PseudoMetrizableSpace M := hemb.toIsInducing.pseudoMetrizableSpace
  let J : StrongDual ℝ V →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let A (p : M) : V →L[ℝ] V := J.comp (aTv g e p)
  have hA : Qn A :=
    continuous_const.clm_comp (jsP g e he hinj).continuous
  have fDh (p : M) (v w : V) : ⟪A p v, w⟫_ℝ = aTv g e p v w :=
    InnerProductSpace.toDual_symm_apply
  obtain ⟨C, hC⟩ := compact.exists_bound_of_continuousOn hA.continuousOn
  have hmeas : AEStronglyMeasurable (fun z => A (F.value z)) mu :=
    hA.comp_aestronglyMeasurable (hemb.aestronglyMeasurable_comp_iff.mp
      ((Lp.memLp F.bAb).1.congr F.czJ))
  let T := Lp.bs1 (fun z => A (F.value z)) hmeas C
    (ae_of_all _ fun z => hC _ (mem_univ _))
  apply (L2.integrable_inner (𝕜 := ℝ) (T (F.derivative i)) (F.derivative j)).congr
  filter_upwards [Lp.c9F _ hmeas C
    (ae_of_all _ fun z => hC _ (mem_univ _)) (F.derivative i)] with z hz
  change ⟪T (F.derivative i) z, F.derivative j z⟫_ℝ = _
  rw [hz, fDh]
set_option maxHeartbeats 1600000 in
theorem t1a (g : RiemannianMetric 3 M)
    (he : Qp (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    (kN : Qn gamma) (F : awE e gamma) (hmin : F.cQj g)
    (nu : aW → ℂ) (hnu : ContDiff ℝ ∞ nu) (hsupp : HasCompactSupport nu)
    (lU : tsupport nu ⊆ ball (0 : aW) 1 \ {0}) :
    (∫ z in n7,
      (nu z).re * (aTv g e (F.value z) (F.derivative 0 z) (F.derivative 0 z) -
        aTv g e (F.value z) (F.derivative 1 z) (F.derivative 1 z)) +
      2 * (nu z).im * aTv g e (F.value z)
        (F.derivative 0 z) (F.derivative 1 z)) = 0 := by
  let mu := volume.restrict n7
  let a := fun z => aTv g e (F.value z) (F.derivative 0 z) (F.derivative 0 z)
  let b := fun z => aTv g e (F.value z) (F.derivative 0 z) (F.derivative 1 z)
  let c := fun z => aTv g e (F.value z) (F.derivative 1 z) (F.derivative 1 z)
  let E := fun z => (a z + c z) / 2
  let P := fun z => (nu z).re * (a z - c z) + 2 * (nu z).im * b z
  let q := fun z => ‖nu z‖ ^ 2
  have ha : Integrable a mu := gtj g he hinj hemb compact F 0 0
  have hb : Integrable b mu := gtj g he hinj hemb compact F 0 1
  have hc : Integrable c mu := gtj g he hinj hemb compact F 1 1
  have hE : Integrable E mu := (ha.add hc).div_const 2
  obtain ⟨C0, hC0⟩ := hsupp.exists_bound_of_continuous hnu.continuous
  let C := max C0 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC (z : aW) : ‖nu z‖ ≤ C := (hC0 z).trans (le_max_left _ _)
  have hr (z : aW) : ‖(nu z).re‖ ≤ C := (Complex.abs_re_le_norm _).trans (hC z)
  have hi (z : aW) : ‖(nu z).im‖ ≤ C := (Complex.abs_im_le_norm _).trans (hC z)
  have hP : Integrable P mu := by
    have h1 := (ha.sub hc).bdd_mul
      (Complex.continuous_re.comp hnu.continuous).aestronglyMeasurable (ae_of_all _ hr)
    have h2 := hb.bdd_mul
      (Complex.continuous_im.comp hnu.continuous).aestronglyMeasurable (ae_of_all _ hi)
    convert! h1.add (h2.const_mul 2) using 1
    funext z
    dsimp only [P, Function.comp_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hq : AEStronglyMeasurable q mu := (hnu.continuous.norm.pow 2).aestronglyMeasurable
  have bj8 (z : aW) : 0 ≤ q z ∧ q z ≤ C ^ 2 :=
    ⟨sq_nonneg _, (sq_le_sq₀ (norm_nonneg _) hCpos.le).mpr (hC z)⟩
  let V := fun t : ℝ => ∫ z, ((1 + t ^ 2 * q z) * E z - t * P z) /
    (1 - t ^ 2 * q z) ∂mu
  have hderiv : HasDerivAt V (-(∫ z, P z ∂mu)) 0 :=
    t09 mu E P q hE hP hq bj8
  have t1b : ∀ᶠ z in 𝓝 (0 : aW), nu z = 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hz
    exact (lU hz).2 (mem_singleton _)
  have t1c (z : aW) (hz : 1 ≤ ‖z‖) : nu z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hh
    have hn := mem_ball_zero_iff.mp (lU hh).1
    exact hz.not_gt hn
  have iJ : ∀ᶠ t : ℝ in 𝓝 0, |t| * C < 1 := by
    exact (isOpen_lt (continuous_abs.mul continuous_const) continuous_const).mem_nhds
      (by norm_num)
  have hlocal : IsLocalMin V 0 := by
    filter_upwards [iJ] with t ht
    have hsub (z : aW) : ‖t • nu z‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hC z) (abs_nonneg t)).trans_lt ht
    obtain ⟨G, hG⟩ := t1d g he.continuous kN F
      (fun z => t • nu z) (hnu.const_smul t)
      (t1b.mono fun z hz => by simp only [hz, smul_zero])
      (fun z hz => by simp only [t1c z hz, smul_zero]) hsub
    have hG' : G.energy g = V t := by
      rw [hG]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        dsimp only [awE.gtk, E, P, q, a, b, c]
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          smul_re, smul_im, smul_eq_mul]
        ring
    have hF : F.energy g = V 0 := by
      change (∫ z, axJ g e F.value
        (fun i z => F.derivative i z) z ∂mu) = _
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,
          sub_zero, div_one]
        dsimp only [axJ, E, a, c]
        rw [Fin.sum_univ_two]
        ring
    rw [← hF, ← hG']
    exact hmin G
  have hz := hlocal.hasDerivAt_eq_zero hderiv
  exact neg_eq_zero.mp hz
theorem t1e (g : RiemannianMetric 3 M)
    (he : Qp (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    (kN : Qn gamma) (F : awE e gamma) (hmin : F.cQj g) :
    F.Conformal g := by
  let mu := volume.restrict n7
  let U : Set aW := ball (0 : aW) 1 \ {0}
  let a := fun z => aTv g e (F.value z) (F.derivative 0 z) (F.derivative 0 z)
  let b := fun z => aTv g e (F.value z) (F.derivative 0 z) (F.derivative 1 z)
  let c := fun z => aTv g e (F.value z) (F.derivative 1 z) (F.derivative 1 z)
  have ha : Integrable a mu := gtj g he hinj hemb compact F 0 0
  have hb : Integrable b mu := gtj g he hinj hemb compact F 0 1
  have hc : Integrable c mu := gtj g he hinj hemb compact F 1 1
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have af3 (k : ℂ) (phi : aW → ℝ) (jw : ContDiff ℝ ∞ phi)
      (hsupp : HasCompactSupport phi) (hin : tsupport phi ⊆ U) :
      (∫ z, phi z * (k.re * (a z - c z) + 2 * k.im * b z) ∂mu) = 0 := by
    have hts : tsupport (fun z => phi z • k) ⊆ tsupport phi :=
      tsupport_smul_subset_left phi (fun _ => k)
    have ht := t1a g he hinj hemb compact kN F hmin
      (fun z => phi z • k) (jw.smul contDiff_const) hsupp.smul_right (hts.trans hin)
    convert! ht using 1
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      dsimp only [a, b, c]
      simp only [smul_re, smul_im, smul_eq_mul]
      ring
  have hdiag : ∀ᵐ z ∂mu, z ∈ U → a z - c z = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((ha.sub hc).locallyIntegrable.locallyIntegrableOn U)
    intro phi jw hsupp hin
    simpa only [one_re, one_im, one_mul, mul_zero, zero_mul, add_zero, smul_eq_mul, Pi.sub_apply]
      using af3 1 phi jw hsupp hin
  have aIE : ∀ᵐ z ∂mu, z ∈ U → 2 * b z = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hb.const_mul 2).locallyIntegrable.locallyIntegrableOn U)
    intro phi jw hsupp hin
    simpa only [I_re, I_im, zero_mul, mul_one, zero_add, smul_eq_mul]
      using af3 I phi jw hsupp hin
  have aaW : ∀ᵐ z ∂(volume : Measure aW), z ∉ sphere (0 : aW) 1 :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0 : aW) 1)
  have hcenter : ∀ᵐ z ∂mu, z ∉ ({0} : Set aW) :=
    (countable_singleton (0 : aW)).ae_notMem mu
  filter_upwards [hdiag, aIE, hcenter, ae_restrict_of_ae aaW,
    ae_restrict_mem measurableSet_closedBall] with z hdiag aIE hcenter aaW hz
  have hin : z ∈ U := by
    refine ⟨?_, hcenter⟩
    apply mem_ball_zero_iff.mpr
    have hle := mem_closedBall_zero_iff.mp hz
    have hne : ‖z‖ ≠ 1 := by
      intro hh
      apply aaW
      simpa only [mem_sphere, dist_zero_right] using hh
    exact lt_of_le_of_ne hle hne
  change a z = c z ∧ b z = 0
  exact ⟨sub_eq_zero.mp (hdiag hin), by linarith [aIE hin]⟩
theorem tYt (g : RiemannianMetric 3 M)
    (he : Qp (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    (kN : Qn gamma) (F : awE e gamma)
    {a b c : q9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmin : F.eqo g a b c) : F.Conformal g :=
  t1e g he hinj hemb compact kN F
    (F.ooY g he.continuous kN hab hac hbc hmin)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Metric MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT
private theorem t9q {J : Set ℝ} (hJ : IsOpen J)
    (s t : ℝ) (hst : s ≤ t) (hI : Icc s t ⊆ J) :
    ∃ ell r : ℝ, ell < s ∧ t < r ∧ Icc ell r ⊆ J := by
  obtain ⟨es, hes, hsJ⟩ := Metric.mem_nhds_iff.mp
    (hJ.mem_nhds (hI (left_mem_Icc.mpr hst)))
  obtain ⟨et, het, htJ⟩ := Metric.mem_nhds_iff.mp
    (hJ.mem_nhds (hI (right_mem_Icc.mpr hst)))
  refine ⟨s - es / 2, t + et / 2, by linarith, by linarith, ?_⟩
  intro x hx
  by_cases hxs : x < s
  · apply hsJ
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1]
  · by_cases htx : t < x
    · apply htJ
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.2]
    · exact hI ⟨le_of_not_gt hxs, le_of_not_gt htx⟩
variable {M : Type*} [Qb M] [Qc lQ M]
  [Qd (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {a b : ℝ} {J : Set ℝ} {s t : ℝ}
theorem t88 (F : bY 3 M (Icc a b))
    (hJ : IsOpen J) (_hJF : J ⊆ Ioo a b) (C : bFj F J)
    (hst : s ≤ t) (hI : Icc s t ⊆ J) :
    ∃ (ell r : ℝ) (N : ℕ) (delta : ℝ)
        (Gamma : (Fin N → ℝ) → ℝ → yW (M := M)) (Bad : Set (Fin N → ℝ)),
      ell < s ∧ t < r ∧ Icc ell r ⊆ J ∧ 0 < delta ∧
      Qh 𝓘(ℝ, (Fin N → ℝ) × (ℝ × ℝ)) (𝓡 3) ∞
        (fun z => qo (Gamma z.1 z.2.2) z.2.1)
        (ball 0 delta ×ˢ (univ ×ˢ Ioo ell r)) ∧
      (∀ q ∈ Ioo ell r, ∀ x,
        qo (Gamma 0 q) x = qo (C.loops q) x) ∧
      (∀ p ∈ ball 0 delta, ∀ q ∈ Ioo ell r, ∀ x,
        jV (n := 3) (qo (Gamma p q)) x ≠ 0) ∧
      volume Bad = 0 ∧ ∀ p ∈ ball 0 delta, p ∉ Bad →
        {q | q ∈ Icc s t ∧ ¬Function.Injective (Gamma p q : q9 → M)}.Finite := by
  obtain ⟨ell, r, hell, htr, hKJ⟩ := t9q hJ s t hst hI
  obtain ⟨N, delta, Gamma, Bad, hdelta, ahj, hbase, kYU, cQm, hfinite⟩ :=
    aKP.t8V C hJ (Icc ell r) isCompact_Icc hKJ
  have hOJ : Ioo ell r ⊆ J := Ioo_subset_Icc_self.trans hKJ
  refine ⟨ell, r, N, delta, Gamma, Bad, hell, htr, hKJ, hdelta,
    ahj.mono (prod_mono Subset.rfl (prod_mono Subset.rfl hOJ)),
    fun q hq => hbase q (hOJ hq),
    fun p hp q hq => kYU p hp q (Ioo_subset_Icc_self hq), cQm, ?_⟩
  intro p hp k51
  exact (hfinite p hp k51).subset
    (fun _ hq => ⟨Icc_subset_Icc hell.le htr.le hq.1, hq.2⟩)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tEV
    [T2Space M] (F : bY n M (Icc a b))
    (hcompact : Qf (univ : Set M))
    {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    {c : ℝ → ℝ → M}
    (hc : akG F c (Ico a T))
    {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ t ∈ Ico a T, ∀ x, ah2 F c t x ≤ K) :
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ b ∧ (T < b → T < T') ∧
      ∃ d : ℝ → ℝ → M, akG F d (Icc a T') ∧
        ∀ t ∈ Ico a T, ∀ x, d x t = c x t := by
  classical
  have hi := fHY F hcompact haT hTb (Or.inr rfl) hc
  obtain ⟨kX2, hW6, hbar⟩ :=
    tEW F hcompact haT hTb hc hi hK kq
  by_cases ofS : T < b
  · let : CompactSpace M := isCompact_univ_iff.mp hcompact
    let : Nonempty M := ⟨c 0 a⟩
    let FS := bkh F T b (Icc_subset_Icc_left haT.le) ofS
    have hT : T ∈ Icc a T := ⟨haT.le, le_rfl⟩
    obtain ⟨T', hTT', hS7, q, hq, grt, _hqi⟩ :=
      kX3 FS (fun x => kX2 x T)
        (hW6.periodic T hT) (hW6.wA_regular T hT) (hW6.immersed T hT)
    have hqF : akG F q (Icc T T') :=
      { aIH := fun t ht => ⟨haT.le.trans ht.1, ht.2.trans hS7.le⟩
        periodic := hq.periodic
        wA_regular := hq.wA_regular
        bE3 := hq.bE3
        immersed := hq.immersed
        continuous := hq.continuous
        bbX := hq.bbX
        bdC := hq.bdC
        equation := hq.equation }
    let d : ℝ → ℝ → M := fun x t => if t ≤ T then kX2 x t else q x t
    have hleft : akG F d (Icc a T) :=
      gq8 hW6 (fun t ht x => by simp only [d, if_pos ht.2])
    have hright : akG F d (Icc T T') := by
      apply gq8 hqF
      intro t ht x
      by_cases htT : t ≤ T
      · have cZp : t = T := le_antisymm htT ht.1
        subst t
        simpa only [d, if_pos le_rfl] using (grt x).symm
      · simp only [d, if_neg htT]
    obtain ⟨N, e, he, hemb, hinj⟩ :=
      exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
    obtain ⟨U, ρ, hU, heU, hρ, hρe, _hmin, _huniq⟩ :=
      czj e hemb he hinj
    refine ⟨T', hTT'.le, hS7.le, fun _ => hTT', d,
      tEO F haT hTT' he hU heU hρ hρe hleft hright, ?_⟩
    intro t ht x
    simpa only [d, if_pos ht.2.le] using hbar t ht x
  · exact ⟨T, le_rfl, hTb, fun h => (ofS h).elim, kX2, hW6, hbar⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tGm
    (F : bY n M (Icc a b)) (hab : a < b)
    (hcompact : Qf (univ : Set M))
    (Z : Type u) [Qb Z] [CompactSpace Z]
    (gamma : Z → ℝ → M)
    (kN : Qn (fun z : Z × ℝ => gamma z.1 z.2))
    (fO : Qn (fun z : Z × ℝ =>
      bsK (n := n) (gamma z.1) z.2))
    (kJ : Qn (fun z : Z × ℝ =>
      dOm (F.connection a) (gamma z.1) z.2))
    (p8 : ∀ z, Function.Periodic (gamma z) c9)
    (hC2 : ∀ z, Qp 𝓘(ℝ, ℝ) (𝓡 n) 2 (gamma z))
    (kYU : ∀ z x, jV (n := n) (gamma z) x ≠ 0) :
    ∃ T : ℝ, a < T ∧ T ≤ b ∧ ∃ c : Z → ℝ → ℝ → M,
      (∀ z, akG F (c z) (Icc a T)) ∧
      (∀ z x, c z x a = gamma z x) ∧
      (∀ z, bom F (c z) (Icc a T)) ∧
      Qn (fun z : (Z × ℝ) × Icc a T => c z.1.1 z.1.2 z.2) ∧
      Qn (fun z : (Z × ℝ) × Icc a T =>
        bsK (n := n) (fun x => c z.1.1 x z.2) z.1.2) ∧
      Qn (fun z : (Z × ℝ) × Icc a T =>
        dOm (F.connection z.2)
          (fun x => c z.1.1 x z.2) z.1.2) := by
  classical
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · let := hZ
    let c : Z → ℝ → ℝ → M := fun z => isEmptyElim z
    refine ⟨b, hab, le_rfl, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun z => isEmptyElim z
    · exact fun z => isEmptyElim z
    · exact fun z => isEmptyElim z
    · exact continuous_of_const (fun p _ => isEmptyElim p.1.1)
    · exact continuous_of_const (fun p _ => isEmptyElim p.1.1)
    · exact continuous_of_const (fun p _ => isEmptyElim p.1.1)
  · let := hZ
    let : Nonempty M := ⟨gamma (Classical.choice hZ) 0⟩
    let : CompactSpace M := isCompact_univ_iff.mp hcompact
    let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
    obtain ⟨N, e, he, hemb, hinj⟩ :=
      exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
    obtain ⟨U, ρ, hU, heU, hρ, hρe, _hmin, _huniq⟩ :=
      czj e hemb he hinj
    obtain ⟨_hspace, hzero, fHr, tHn⟩ :=
      oeo F ⟨le_rfl, hab.le⟩ gamma
        kN fO kJ hC2 he hU heU hρ hρe
    obtain ⟨J, hK, _hJ, z4, cla, tHo, tHp, b0v⟩ :=
      tHq gamma p8 hC2 kYU he hρe
        hzero fHr tHn
    let W := Qa ℝ (Fin N)
    let Y := C(AddCircle c9, (W × W) × W)
    let K := range (J : Z → Y)
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let bFb : K → ℝ → M := fun k x =>
      ρ ((k.1 (x : AddCircle c9)).1.1)
    have hlocal := fun k : K => tGD F hab hcompact
      he hU heU hρ hρe bFb (fun k => (z4 k).1)
      (fun k => (z4 k).2.1) (fun k => (z4 k).2.2.1)
      cla tHo tHp k
    obtain ⟨T, haT, hTb, cK, hcK, tHr, tHs, tHt, tHu⟩ :=
      tHv F hab hcompact bFb e hlocal
    let j : Z → K := fun z => ⟨J z, mem_range_self z⟩
    have hj : Qn j := J.continuous.subtype_mk (fun z => mem_range_self z)
    let c : Z → ℝ → ℝ → M := fun z => cK (j z)
    have hc (z : Z) : akG F (c z) (Icc a T) := hcK (j z)
    have hc0 (z : Z) (x : ℝ) : c z x a = gamma z x :=
      (tHr (j z) x).trans (b0v z x)
    let pull : (Z × ℝ) × Icc a T → (K × ℝ) × Icc a T :=
      fun p => ((j p.1.1, p.1.2), p.2)
    have hpull : Qn pull :=
      ((hj.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk continuous_snd
    have kYV : Qn (fun p : (Z × ℝ) × Icc a T =>
        e (c p.1.1 p.1.2 p.2)) := tHs.comp hpull
    have tHw : Qn (fun p : (Z × ℝ) × Icc a T =>
        deriv (fun x => e (c p.1.1 x p.2)) p.1.2) := tHt.comp hpull
    have tHx : Qn (fun p : (Z × ℝ) × Icc a T =>
        deriv (deriv (fun x => e (c p.1.1 x p.2))) p.1.2) := tHu.comp hpull
    let reorder : (Z × Icc a T) × ℝ → (Z × ℝ) × Icc a T :=
      fun p => ((p.1.1, p.2), p.1.2)
    have dy0 : Continuous reorder := by fun_prop
    obtain ⟨hvalue, eLb, tHy⟩ :=
      joZ F
        (fun p : Z × Icc a T => (p.2 : ℝ))
        (continuous_subtype_val.comp continuous_snd)
        (fun p => ⟨p.2.2.1, p.2.2.2.trans hTb⟩)
        (fun p : Z × Icc a T => fun x => c p.1 x p.2)
        (fun p => (hc p.1).wA_regular p.2 p.2.2)
        he hU heU hρ hρe
        (kYV.comp dy0) (tHw.comp dy0) (tHx.comp dy0)
    let undo : (Z × ℝ) × Icc a T → (Z × Icc a T) × ℝ :=
      fun p => ((p.1.1, p.2), p.1.2)
    have fEL : Continuous undo := by fun_prop
    exact ⟨T, haT, hTb, c, hc, hc0,
      fun z => fHY F hcompact haT hTb
        (Or.inl rfl) (hc z),
      hvalue.comp fEL, eLb.comp fEL, tHy.comp fEL⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qj M] [Qo M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  {K : oz n M} (S : afq K)
theorem yCw (P : agf K) :
    ∃ G : ahf S, ∃ l : G.limit.carrier.carrier × ℝ → ℝ,
      Qg l (univ ×ˢ Ioi (0 : ℝ)) ∧
      (∀ z ∈ univ ×ˢ Ioi (0 : ℝ), 0 ≤ l z) ∧
      TendstoLocallyUniformlyOn (fun k z => G.aA5 k z.1 z.2)
        l atTop (univ ×ˢ Ioi (0 : ℝ)) ∧
      (∀ A : Set (G.limit.carrier.carrier × ℝ), Qf A → A ⊆ univ ×ˢ Ioi (0 : ℝ) →
        Qk (fun k z => G.aA5 k z.1 z.2) l atTop A) ∧
      ∀ q : G.limit.carrier.carrier,
        LocallyLipschitzOn ((chartAt (Qa ℝ (Fin n)) q).target ×ˢ Ioi (0 : ℝ))
          (fun z : Qa ℝ (Fin n) × ℝ =>
            l ((chartAt (Qa ℝ (Fin n)) q).symm z.1, z.2)) := by
  let G := S.yCx P
  obtain ⟨σ, hσ, l, hl, hlim, hcompact, hlip⟩ :=
    G.yCy P
  refine ⟨G.eWL σ hσ, l, hl, ?_, hlim, hcompact, hlip⟩
  intro z hz
  exact ge_of_tendsto (hlim.tendsto_at hz)
    (.of_forall (fun k => ((G.eWL σ hσ).jZ2 P k z.1 hz.2).le))
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M] [Qj M] [Qo M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M]
  {K : oz n M} {S : afq K}
theorem yA7
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : EuclideanSpace ℝ (Fin n)} {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ Metric.ball a (r / 2))
    (hφ0 : ∀ x, 0 ≤ φ x) :
    let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
    let g := G.limit.flow.metric (-τ)
    let v := fun x => l (e x, τ)
    let B := fun x => (φ x *
      (-fderiv ℝ v x ((g.c7 e x).inverse (fderiv ℝ v x)) +
        (G.limit.flow.connection (-τ)).aF (e x) + (v x - (n : ℝ)) / τ) -
      2 * fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ v x))) *
      g.zR e x
    IntegrableOn B (Metric.ball a (r / 2)) ∧
      (∫ x in Metric.ball a (r / 2), B x) ≤ 0 := by
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let g := G.limit.flow.metric (-τ)
  let ek := fun k => G.aBJ (σ k) q
  let gk := fun k => (S.rescaling (G.subsequence (σ k))).flow.metric (-τ)
  let O := Metric.ball a (r / 2)
  let u := fun k x => G.aA5 (σ k) (e x) τ
  let v := fun x => l (e x, τ)
  let E := fun k x => (gk k).zR (ek k) x *
    fderiv ℝ (u k) x (((gk k).c7 (ek k) x).inverse (fderiv ℝ (u k) x))
  let E₀ := fun x => g.zR e x *
    fderiv ℝ v x ((g.c7 e x).inverse (fderiv ℝ v x))
  let J := fun k x => (gk k).zR (ek k) x *
    fderiv ℝ φ x (((gk k).c7 (ek k) x).inverse (fderiv ℝ (u k) x))
  let J₀ := fun x => g.zR e x *
    fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ v x))
  let H := fun k x => φ x *
    (((S.rescaling (G.subsequence (σ k))).flow.connection (-τ)).aF (ek k x) +
      (u k x - (n : ℝ)) / τ) * (gk k).zR (ek k) x
  let H₀ := fun x => φ x * ((G.limit.flow.connection (-τ)).aF (e x) +
    (v x - (n : ℝ)) / τ) * g.zR e x
  let B := fun k x => H k x - φ x * E k x - 2 * J k x
  let B₀ := fun x => H₀ x - φ x * E₀ x - 2 * J₀ x
  have cQ : Metric.closedBall a r ⊆ e.source :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans lC
  have hUO : O ⊆ Metric.ball a r := Metric.ball_subset_ball (by linarith)
  have hUC : O ⊆ Metric.closedBall a r := hUO.trans Metric.ball_subset_closedBall
  have hclosure : closure O = Metric.closedBall a (r / 2) := closure_ball a (half_pos hr).ne'
  have hOc : IsCompact (closure O) := hclosure ▸ isCompact_closedBall _ _
  have lZ : closure O ⊆ Metric.closedBall a r := by
    rw [hclosure]
    exact Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨L, C, hC, z4⟩ := G.iCl
    P q hr hτ lC
  have hu : ∀ᶠ k in atTop, LipschitzOnWith L (u k) (Metric.ball a r) :=
    (hσ.tendsto_atTop.eventually z4).mono fun _ hk => hk.1
  have hv : LipschitzOnWith L v (Metric.ball a r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    apply le_of_tendsto ((hlim.tendsto_at (show (e x, τ) ∈ univ ×ˢ Ioi (0 : ℝ)
      from ⟨mem_univ _, hτ⟩)).dist
      (hlim.tendsto_at (show (e y, τ) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ _, hτ⟩)))
    exact hu.mono fun k hk => hk.dist_le_mul x hx y hy
  have hE₀ : IntegrableOn E₀ O := g.jZY e
    contMDiffOn_chart_symm contMDiffOn_chart Metric.isOpen_ball hOc
    (lZ.trans cQ) (hv.mono hUO)
  have hJ₀ : IntegrableOn J₀ O := g.p4i e
    contMDiffOn_chart_symm contMDiffOn_chart Metric.isOpen_ball hOc
    (lZ.trans cQ) (hv.mono hUO) hφ
  have hEJ : ∀ᶠ k in atTop, IntegrableOn (E k) O ∧ IntegrableOn (J k) O := by
    filter_upwards [hσ.tendsto_atTop.eventually z4] with k hk
    obtain ⟨he, hei⟩ := G.drm (σ k) q
    exact ⟨(gk k).jZY (ek k) he hei
      Metric.isOpen_ball hOc (lZ.trans hk.2.1) (hk.1.mono hUO),
      (gk k).p4i (ek k) he hei
        Metric.isOpen_ball hOc (lZ.trans hk.2.1) (hk.1.mono hUO) hφ⟩
  obtain ⟨D, hD⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hφm : AEStronglyMeasurable φ (volume.restrict O) := hφ.continuous.aestronglyMeasurable
  have hφb : ∀ᵐ x ∂volume.restrict O, |φ x| ≤ D := Eventually.of_forall hD
  have mcU : IntegrableOn (fun x => φ x * E₀ x) O := hE₀.bdd_mul hφm hφb
  have hφE : ∀ᶠ k in atTop, IntegrableOn (fun x => φ x * E k x) O :=
    hEJ.mono fun k hk => hk.1.bdd_mul hφm hφb
  have kSp : Tendsto (fun k => ∫ x in O, φ x * E k x) atTop
      (𝓝 (∫ x in O, φ x * E₀ x)) :=
    Poincare.Analysis.Elliptic.yA8
      (hEJ.mono fun _ hk => hk.1) hE₀ hφm hφb
      (G.mcV P hσ l hlim q hr hτ lC)
  have dli : Tendsto (fun k => ∫ x in O, J k x) atTop (𝓝 (∫ x in O, J₀ x)) :=
    Poincare.Analysis.Elliptic.p4j
      (hEJ.mono fun _ hk => hk.2) hJ₀
      (G.yA9 P hσ l hlim q hr hτ lC hφ)
  obtain ⟨hH₀, hH, gre⟩ := G.yAJ
    P hσ l hlim q hr hτ lC hφ.continuous
  change IntegrableOn H₀ O at hH₀
  change ∀ᶠ k in atTop, IntegrableOn (H k) O at hH
  change Tendsto (fun k => ∫ x in O, H k x) atTop (𝓝 (∫ x in O, H₀ x)) at gre
  have hB₀ : IntegrableOn B₀ O := (hH₀.sub mcU).sub (hJ₀.const_mul 2)
  have a7x : Tendsto (fun k => ∫ x in O, B k x) atTop (𝓝 (∫ x in O, B₀ x)) := by
    have h := (gre.sub kSp).sub (dli.const_mul 2)
    have yBa : ((∫ x in O, H₀ x) - ∫ x in O, φ x * E₀ x) -
        2 * ∫ x in O, J₀ x = ∫ x in O, B₀ x := by
      have hs := integral_sub (hH₀.sub mcU) (hJ₀.const_mul 2)
      simp only [Pi.sub_apply, integral_const_mul] at hs
      rw [integral_sub hH₀ mcU] at hs
      exact hs.symm
    rw [yBa] at h
    apply h.congr'
    filter_upwards [hH, hφE, hEJ] with k hkH hkE hkJ
    have hs := integral_sub (hkH.sub hkE) (hkJ.2.const_mul 2)
    simp only [Pi.sub_apply, integral_const_mul] at hs
    rw [integral_sub hkH hkE] at hs
    exact hs.symm
  have yBb : ∀ᶠ k in atTop, (∫ x in O, B k x) ≤ 0 := by
    filter_upwards [hσ.tendsto_atTop.eventually z4,
      hσ.tendsto_atTop.eventually (bq5 (by norm_num : (-1 : ℝ) < 0))]
      with k hk hk₀
    obtain ⟨he, hei⟩ := G.drm (σ k) q
    have h := (S.rescaling (G.subsequence (σ k))).mcW
      P S.reference hτ (ek k) he hei Metric.isOpen_ball (hUC.trans hk.2.1) hφ hφc hφO hφ0
    have hfun := G.gK3 (σ k) q hk₀ τ
    change (fun x => aat K.flow 0 S.reference (ek k x)
      (S.scale (G.subsequence (σ k)) * τ)) = u k at hfun
    dsimp only at h
    simp only [hfun, congrFun hfun] at h
    convert h.2 using 1
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only [B, H, E, J, u, gk, ek]
    ring
  have hle : (∫ x in O, B₀ x) ≤ 0 := le_of_tendsto a7x yBb
  have heq : B₀ = fun x => (φ x *
      (-fderiv ℝ v x ((g.c7 e x).inverse (fderiv ℝ v x)) +
        (G.limit.flow.connection (-τ)).aF (e x) + (v x - (n : ℝ)) / τ) -
      2 * fderiv ℝ φ x ((g.c7 e x).inverse (fderiv ℝ v x))) *
      g.zR e x := by
    funext x
    dsimp only [B₀, H₀, E₀, J₀]
    ring
  rw [heq] at hB₀ hle
  exact ⟨hB₀, hle⟩
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
open Poincare.Analysis.acI.aq7
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qj M] [Qo M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
  {K : oz n M} {S : afq K}
local instance : (volume : Measure (ℝ × Qa ℝ (Fin n))).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))).IsAddHaarMeasure
  infer_instance
theorem yCi
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier)
    (hl : ContDiffOn ℝ ∞
      (fun z : l9 n => l ((chartAt (EuclideanSpace ℝ (Fin n)) q).symm z.1, z.2))
      ((chartAt (EuclideanSpace ℝ (Fin n)) q).target ×ˢ Ioi (0 : ℝ)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) q).target)
    {τ : ℝ} (hτ : 0 < τ) :
    let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
    let g := G.limit.flow.metric (-τ)
    let v := fun y => l (e y, τ)
    2 * deriv (fun s => l (e x, s)) τ +
      fderiv ℝ v x ((g.c7 e x).inverse (fderiv ℝ v x)) -
      (G.limit.flow.connection (-τ)).aF (e x) + l (e x, τ) / τ = 0 := by
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let f := fun z : l9 n => l (e z.1, z.2)
  let D := e.source ×ˢ Ioi (0 : ℝ)
  let F := G.limit.flow
  let ρ := bY.aAD.density F e
  let A := bY.aAD.bMp F e
  let B := fun z : l9 n => ρ z *
    (2 * Canonical.ait f z - (F.connection (-z.2)).aF (e z.1) + f z / z.2) +
      ∑ i, ∑ j, A i j z * Canonical.wW j f z * Canonical.wW i f z
  have hD : IsOpen D := e.open_source.prod isOpen_Ioi
  have hdom : D = bY.aAD.domain (Iio 0) e :=
    (bY.aAD.eSH e).symm
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) D := hl.fderiv_of_isOpen hD (by simp)
  have hdt : ContDiffOn ℝ ∞ (Canonical.ait f) D := hdf.clm_apply contDiffOn_const
  have hdx (i : Fin n) : ContDiffOn ℝ ∞ (Canonical.wW i f) D :=
    hdf.clm_apply contDiffOn_const
  have hρ : ContDiffOn ℝ ∞ ρ D := by
    rw [hdom]
    exact bY.aAD.dlh F e
      contMDiffOn_chart_symm contMDiffOn_chart
  have hA (i j : Fin n) : ContDiffOn ℝ ∞ (A i j) D := by
    rw [hdom]
    exact bY.aAD.evr F e
      contMDiffOn_chart_symm contMDiffOn_chart i j
  have hR : ContDiffOn ℝ ∞
      (fun z : l9 n => (F.connection (-z.2)).aF (e z.1)) D := by
    rw [hdom]
    exact bY.aAD.p4n F e
      contMDiffOn_chart_symm contMDiffOn_chart
  have hB : ContinuousOn B D := by
    have yCj : ContDiffOn ℝ ∞ (fun z => 2 * Canonical.ait f z) D :=
      contDiffOn_const.mul hdt
    have hB' : ContDiffOn ℝ ∞ B D :=
      (hρ.mul ((yCj.sub hR).add
        (hl.div contDiffOn_snd (fun z hz => ne_of_gt hz.2)))).add
        (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
          ((hA i j).mul (hdx j)).mul (hdx i))
    exact hB'.continuousOn
  have oA (z : l9 n) (hz : z ∈ D) : B z = ρ z *
      (2 * deriv (fun s => l (e z.1, s)) z.2 +
        fderiv ℝ (fun y => l (e y, z.2)) z.1
          (((F.metric (-z.2)).c7 e z.1).inverse
            (fderiv ℝ (fun y => l (e y, z.2)) z.1)) -
        (F.connection (-z.2)).aF (e z.1) + l (e z.1, z.2) / z.2) := by
    have hd : DifferentiableAt ℝ f z :=
      (hl.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
    have ht := (hd.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
    have hs (i : Fin n) :
        fderiv ℝ (fun y => f (y, z.2)) z.1 (EuclideanSpace.single i 1) =
          Canonical.wW i f z :=
      bY.aAD.evq hd i
    dsimp only [B]
    simp_rw [← hs]
    change ρ z * (2 * Canonical.ait f z - _ + f z / z.2) +
      (∑ i, ∑ j, aO.Dirichlet.as3 (F.metric (-z.2)) e z.1 i j *
        fderiv ℝ (fun y => f (y, z.2)) z.1 (EuclideanSpace.single j 1) *
        fderiv ℝ (fun y => f (y, z.2)) z.1 (EuclideanSpace.single i 1)) = _
    rw [aO.Dirichlet.cYh]
    change ρ z * (2 * Canonical.ait f z - _ + f z / z.2) + ρ z * _ = _
    change deriv (fun s => l (e z.1, s)) z.2 = Canonical.ait f z at ht
    rw [ht]
    dsimp only [f]
    ring
  obtain ⟨R, aja, hball⟩ := Metric.isOpen_iff.mp e.open_source x hx
  let r := R / 4
  have hr : 0 < r := by dsimp only [r]; positivity
  have lC : Metric.closedBall x (2 * r) ⊆ e.source := by
    intro y hy
    apply hball
    have hd : dist y x ≤ 2 * r := hy
    change dist y x < R
    dsimp only [r] at hd
    linarith
  let U := Ioo (τ / 2) (τ + 1) ×ˢ Metric.ball x (r / 2)
  have hU : IsOpen U := isOpen_Ioo.prod Metric.isOpen_ball
  have hUD (z : ℝ × EuclideanSpace ℝ (Fin n)) (hz : z ∈ U) : z.swap ∈ D := by
    refine ⟨lC ((Metric.closedBall_subset_closedBall (by linarith))
      (Metric.ball_subset_closedBall hz.2)), ?_⟩
    exact (half_pos hτ).trans hz.1.1
  have ha := G.p35
    P hσ l hlim q hr (half_pos hτ) (by linarith : τ / 2 ≤ τ + 1) lC
  let ν : Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
    (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have hb : (fun z : ℝ × EuclideanSpace ℝ (Fin n) => B z.swap) =ᵐ[ν.restrict U] 0 := by
    have hmem : ∀ᵐ z ∂ν.restrict U, z ∈ U := ae_restrict_mem hU.measurableSet
    dsimp only [ν, U] at hmem ⊢
    rw [← Measure.prod_restrict] at hmem ⊢
    filter_upwards [ha, hmem] with z hz hzU
    change B z.swap = 0
    rw [oA z.swap (hUD z hzU)]
    dsimp only [Prod.swap, e, F]
    rw [hz, mul_zero]
  have aQp : EqOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) => B z.swap) 0 U :=
    Measure.eqOn_open_of_ae_eq (μ := ν) hb hU
      (hB.comp continuous_swap.continuousOn hUD) continuousOn_const
  have hzU : (τ, x) ∈ U :=
    ⟨⟨half_lt_self hτ, by linarith⟩, Metric.mem_ball_self (half_pos hr)⟩
  have hz := aQp hzU
  change B (x, τ) = 0 at hz
  rw [oA (x, τ) ⟨hx, hτ⟩] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (bY.aAD.dpl F e contMDiffOn_chart_symm contMDiffOn_chart
      (z := (x, τ)) hx).ne'
theorem p4M
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    (hl : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ l (univ ×ˢ Ioi (0 : ℝ)))
    (x : G.limit.carrier.carrier) {τ : ℝ} (hτ : 0 < τ) :
    let D := G.limit.flow.connection (-τ)
    let g := G.limit.flow.metric (-τ)
    let v := fun y => l (y, τ)
    2 * deriv (fun s => l (x, s)) τ +
      g.inner x (D.gradient v x) (D.gradient v x) - D.aF x + l (x, τ) / τ = 0 := by
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) x).symm
  let y := (chartAt (EuclideanSpace ℝ (Fin n)) x) x
  have hy : y ∈ e.source := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have hey : e y = x := (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv (mem_chart_source _ x)
  have hc : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : l9 n => l (e z.1, z.2)) (e.source ×ˢ Ioi (0 : ℝ)) :=
    hl.comp ((contMDiffOn_chart_symm.comp contMDiffOn_fst (fun z hz => hz.1)).prodMk
      contMDiffOn_snd) (fun z hz => ⟨mem_univ _, hz.2⟩)
  have hc' : ContDiffOn ℝ ∞ (fun z : l9 n => l (e z.1, z.2))
      (e.source ×ˢ Ioi (0 : ℝ)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hc
    exact hc.contDiffOn
  have h := G.yCi P hσ l hlim x hc' hy hτ
  have hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => l (z, τ)) :=
    contMDiffOn_univ.mp (hl.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun z _ => ⟨mem_univ z, hτ⟩))
  let g := G.limit.flow.metric (-τ)
  let D := G.limit.flow.connection (-τ)
  have hnorm := D.jZ0 e contMDiffOn_chart_symm
    contMDiffOn_chart hy ((hv (e y)).mdifferentiableAt (by simp))
  change (g.cV (e y) (D.gradient (fun z => l (z, τ)) (e y))) ^ 2 = _ at hnorm
  have hn : 0 ≤ g.inner (e y) (D.gradient (fun z => l (z, τ)) (e y))
      (D.gradient (fun z => l (z, τ)) (e y)) := by
    by_cases hz : D.gradient (fun z => l (z, τ)) (e y) = 0
    · simp only [hz, map_zero, le_refl]
    · exact (g.pos _ _ hz).le
  rw [RiemannianMetric.cV, Real.sq_sqrt hn] at hnorm
  change g.inner (e y) (D.gradient (fun z => l (z, τ)) (e y))
      (D.gradient (fun z => l (z, τ)) (e y)) =
    fderiv ℝ (fun z => l (e z, τ)) y
      ((g.c7 e y).inverse (fderiv ℝ (fun z => l (e z, τ)) y)) at hnorm
  change 2 * deriv (fun s => l (e y, s)) τ +
    fderiv ℝ (fun z => l (e z, τ)) y
      ((g.c7 e y).inverse (fderiv ℝ (fun z => l (e z, τ)) y)) -
    D.aF (e y) + l (e y, τ) / τ = 0 at h
  rw [← hnorm, hey] at h
  exact h
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
namespace al3
variable {n : ℕ} {C : ℕ → d5.{0} n} {J : ℕ → Set ℝ}
  (F : ∀ k, bY n (C k).carrier (J k)) {p : ∀ k, (C k).carrier} {T : ℝ}
  (G : al3 C (fun k => (F k).metric) p T)
  (hT : 0 < T)
  (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
include hT htime
theorem mdX
    (t : ℝ) (ht : t < T) (x : G.f9.carrier) :
    Tendsto (fun k => ((F (G.subsequence k)).connection t).aF
      (G.embedding k x)) atTop
      (𝓝 ((G.m4.connection t).aF x)) := by
  obtain ⟨a, b, ha, hb, hbT, htw⟩ := cmY hT
    isCompact_singleton (singleton_subset_iff.mpr ht)
  obtain ⟨N, hN⟩ := dpi
    (G.ahP.tendsto_atTop.eventually (htime a b hbT))
  let W := G.window F (ha.trans hb) hbT.le N hN
  apply (tendsto_add_atTop_iff_nat N).mp
  exact W.cRr t (htw (mem_singleton t)) x
end al3
namespace ami
variable {kappa : ℝ} (S : ami kappa)
local instance afoA (k : ℕ) :
    Qi (S.term k).carrier.carrier := (S.term k).connectedSpace
variable (G : al3 (fun k => (S.term k).carrier)
  (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
theorem mdW
    (t : ℝ) (ht : t < 1) (x : G.f9.carrier) :
    Tendsto (fun k => ((S.term (G.subsequence k)).flow.flow.connection (t - 1)).aF
      (G.embedding k x)) atTop (𝓝 ((G.m4.connection t).aF x)) := by
  let F (k : ℕ) : bY 3 (S.term k).carrier.carrier
      ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (S.term k).flow.flow.bd3 1
  apply G.mdX F (by norm_num) ?_ t ht x
  intro a b hb
  exact Eventually.of_forall fun k s hs => by
    change s - 1 ≤ 0
    linarith [hs.2]
theorem yGy
    (P : auG)
    {s t : ℝ} (hst : s ≤ t) (ht : t < 1) (x : G.f9.carrier) :
    (G.m4.connection s).aF x ≤
      (G.m4.connection t).aF x := by
  apply le_of_tendsto_of_tendsto
    (S.mdW G s (hst.trans_lt ht) x)
    (S.mdW G t ht x)
  exact Eventually.of_forall fun k => P.cS9
    (S.term (G.subsequence k)).carrier.carrier (S.term (G.subsequence k)).flow
    (s - 1) (t - 1) (by linarith) (by linarith) (G.embedding k x)
end ami
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance afoo (C : d5.{0} 3) :
    Qi C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {κ : ℝ} (S : ami κ)
  (G : al3 (fun k => (S.term k).carrier)
    (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
  (F : bY 3 G.f9.carrier (Iic 0))
  (hF : ∀ t : ℝ, t < 0 → F.metric t = G.m4.metric (t + 1))
include hF
theorem yGd
    (q : G.f9.carrier) {x₀ : Qa ℝ (Fin 3)} {ρ : ℝ}
    (lC : closedBall x₀ ρ ⊆ (extChartAt (𝓡 3) q).target)
    (B : ℝ × Qa ℝ (Fin 3) → aaI.aaT 3)
    (hB : Ql ℝ ∞ B (Iic 0 ×ˢ closedBall x₀ ρ))
    (hzero : ∀ K, Qf K → K ⊆ Iic 0 ×ˢ closedBall x₀ ρ →
      Qk
        (fun k => iteratedFDerivWithin ℝ 0
          (fun z : ℝ × Qa ℝ (Fin 3) =>
            ((S.term (G.subsequence k)).flow.flow.metric z.1).c7
              (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) z.2)
          (Iic 0 ×ˢ closedBall x₀ ρ))
        (iteratedFDerivWithin ℝ 0 B (Iic 0 ×ˢ closedBall x₀ ρ)) atTop K) :
    EqOn B (fun z : ℝ × Qa ℝ (Fin 3) =>
      (F.metric z.1).c7 (extChartAt (𝓡 3) q).symm z.2)
      (Iic 0 ×ˢ closedBall x₀ ρ) := by
  let A := fun z : ℝ × Qa ℝ (Fin 3) =>
    (F.metric z.1).c7 (extChartAt (𝓡 3) q).symm z.2
  have hA : Ql ℝ ∞ A (Iic 0 ×ˢ closedBall x₀ ρ) :=
    (F.bdY (isOpen_extChartAt_target q)
      (contMDiffOn_extChartAt_symm (n := ∞) q)).mono (prod_mono subset_rfl lC)
  have aya : EqOn B A (Iio 0 ×ˢ closedBall x₀ ρ) := by
    intro z hz
    have yGe : z ∈ Iic 0 ×ˢ closedBall x₀ ρ :=
      ⟨le_of_lt (show z.1 < 0 from hz.1), hz.2⟩
    have hclosed := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → ℝ × Qa ℝ (Fin 3))).comp_tendstoUniformlyOn
        (hzero {z} isCompact_singleton (singleton_subset_iff.mpr yGe))
    have p5X := hclosed.tendsto_at (mem_singleton z)
    simp only [Function.comp_def, iteratedFDerivWithin_zero_apply] at p5X
    have abH := (S.mdT G q 0
      (K := {z}) isCompact_singleton
      (fun w hw => by rcases mem_singleton_iff.mp hw with rfl; exact hz.1)
      (fun w hw => by rcases mem_singleton_iff.mp hw with rfl; exact lC hz.2)).tendsto_at
        (mem_singleton z)
    have hvalue := (continuous_eval_const
      (0 : Fin 0 → ℝ × Qa ℝ (Fin 3))).continuousAt.tendsto.comp abH
    simp only [iteratedFDeriv_zero_apply] at hvalue
    dsimp only [A]
    rw [hF z.1 hz.1]
    exact tendsto_nhds_unique p5X hvalue
  apply aya.of_subset_closure hB.continuousOn hA.continuousOn
    (prod_mono (show Iio (0 : ℝ) ⊆ Iic 0 from
      fun t ht => show t ≤ 0 from le_of_lt ht) subset_rfl)
  rw [closure_prod_eq, closure_Iio, isClosed_closedBall.closure_eq]
theorem mdU
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (q : G.f9.carrier) {x₀ : Qa ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 < ρ)
    (lC : closedBall x₀ ρ ⊆ (extChartAt (𝓡 3) q).target) (m : ℕ)
    {K : Set (ℝ × Qa ℝ (Fin 3))} (hK : Qf K)
    (hKU : K ⊆ Iic 0 ×ˢ closedBall x₀ ρ) :
    Qk
      (fun k => iteratedFDerivWithin ℝ m
        (fun z : ℝ × Qa ℝ (Fin 3) =>
          ((S.term (G.subsequence k)).flow.flow.metric z.1).c7
            (G.embedding k ∘ (extChartAt (𝓡 3) q).symm) z.2)
        (Iic 0 ×ˢ closedBall x₀ ρ))
      (iteratedFDerivWithin ℝ m
        (fun z : ℝ × Qa ℝ (Fin 3) =>
          (F.metric z.1).c7 (extChartAt (𝓡 3) q).symm z.2)
        (Iic 0 ×ˢ closedBall x₀ ρ)) atTop K := by
  obtain ⟨B, hB, qO⟩ := S.p5Y
    G P adh hcomplete q hρ lC
  have hBA := S.yGd G F hF q lC B hB (qO 0)
  exact (qO m K hK hKU).congr_right fun z hz =>
    iteratedFDerivWithin_congr hBA (hKU hz) m
omit hF in
private theorem p5Z
    {x₀ : Qa ℝ (Fin 3)} {ρ : ℝ}
    {z : ℝ × Qa ℝ (Fin 3)} (hz : z.2 ∈ ball x₀ ρ) :
    Iic (0 : ℝ) ×ˢ closedBall x₀ ρ =ᶠ[𝓝 z]
      Iic 0 ×ˢ (univ : Set (Qa ℝ (Fin 3))) := by
  filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_ball.mem_nhds hz)] with w hw
  apply propext
  change (w.1 ≤ 0 ∧ w.2 ∈ closedBall x₀ ρ) ↔ (w.1 ≤ 0 ∧ True)
  simp only [ball_subset_closedBall hw, and_true]
theorem yGf
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (q : G.f9.carrier) {x₀ : Qa ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 < ρ)
    (lC : closedBall x₀ ρ ⊆ (extChartAt (𝓡 3) q).target)
    (m : ℕ) (a b : Fin 3)
    {K : Set (ℝ × Qa ℝ (Fin 3))} (hK : Qf K)
    (hKU : K ⊆ Iic 0 ×ˢ ball x₀ ρ) :
    Qk
      (fun k => cSr m (G.f9.ahT q
        (fun t x v w => bX6 G.f9
          (S.term (G.subsequence k)).carrier ((S.term (G.subsequence k)).flow.flow.metric t)
          (G.embedding k) x v w) a b))
      (cSr m (G.f9.ahT q
        (fun t x v w => (F.metric t).inner x v w) a b)) atTop K := by
  let c := extChartAt (𝓡 3) q
  let Ω : Set (ℝ × Qa ℝ (Fin 3)) := Iic 0 ×ˢ closedBall x₀ ρ
  let Γ : Set (ℝ × Qa ℝ (Fin 3)) := Iic 0 ×ˢ univ
  let f := fun k (z : ℝ × Qa ℝ (Fin 3)) =>
    ((S.term (G.subsequence k)).flow.flow.metric z.1).c7
      (G.embedding k ∘ c.symm) z.2
  let A := fun z : ℝ × Qa ℝ (Fin 3) =>
    (F.metric z.1).c7 c.symm z.2
  let fs := fun k => G.f9.ahT q
    (fun t x v w => bX6 G.f9
      (S.term (G.subsequence k)).carrier ((S.term (G.subsequence k)).flow.flow.metric t)
      (G.embedding k) x v w) a b
  let As := G.f9.ahT q
    (fun t x v w => (F.metric t).inner x v w) a b
  have hKΩ : K ⊆ Ω := hKU.trans (prod_mono subset_rfl ball_subset_closedBall)
  have hconvex : Convex ℝ Ω := (convex_Iic 0).prod (convex_closedBall x₀ ρ)
  have hne : (interior Ω).Nonempty := by
    rw [show Ω = Iic 0 ×ˢ closedBall x₀ ρ from rfl,
      interior_prod_eq, interior_Iic, interior_closedBall x₀ hρ.ne']
    exact ⟨(-1, x₀), by simp [hρ]⟩
  have hunique := uniqueDiffOn_convex hconvex hne
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)
  have hA : Ql ℝ ∞ A Ω :=
    (F.bdY (isOpen_extChartAt_target q)
      (contMDiffOn_extChartAt_symm (n := ∞) q)).mono (prod_mono subset_rfl lC)
  have abE : Qk (fun k => iteratedFDerivWithin ℝ m (f k) Ω)
      (iteratedFDerivWithin ℝ m A Ω) atTop K :=
    S.mdU G F hF
      P adh hcomplete q hρ lC m hK hKΩ
  let L := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin m => ℝ × Qa ℝ (Fin 3))
    (aaI.aaT 3) ℝ (b2z a b)
  have hscalar := L.uniformContinuous.comp_tendstoUniformlyOn abE
  have hAs : As = b2z a b ∘ A := rfl
  have hc : Qg c.symm (closedBall x₀ ρ) :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono lC
  obtain ⟨j, hj⟩ := G.aoZ
    ((isCompact_closedBall x₀ ρ).image_of_continuousOn hc)
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  have hsource : ∀ᶠ k : ℕ in atTop, EqOn (fs k) (b2z a b ∘ f k) Ω := by
    filter_upwards [eventually_ge_atTop j] with k hk z hz
    convert! S.p50
      G q k z.1 z.2 (lC hz.2) (hmono hk (hj (mem_image_of_mem _ hz.2))) a b using 1
  have yGg : Qk
      (fun k => iteratedFDerivWithin ℝ m (fs k) Ω)
      (iteratedFDerivWithin ℝ m As Ω) atTop K := by
    have htarget : Qk
        (fun k => L ∘ iteratedFDerivWithin ℝ m (f k) Ω)
        (iteratedFDerivWithin ℝ m As Ω) atTop K :=
      hscalar.congr_right fun z hz => by
        rw [hAs, (b2z a b).iteratedFDerivWithin_comp_left
          (hA z (hKΩ hz)) hunique (hKΩ hz) hm]
        rfl
    apply htarget.congr
    filter_upwards [hsource, S.j0k G q lC]
      with k hk hfk z hz
    rw [iteratedFDerivWithin_congr hk (hKΩ hz) m,
      (b2z a b).iteratedFDerivWithin_comp_left (hfk z (hKΩ hz))
        hunique (hKΩ hz) hm]
    rfl
  have htarget := yGg.congr_right fun z hz =>
    iteratedFDerivWithin_congr_set (p5Z (hKU hz).2) m
  apply htarget.congr
  exact Eventually.of_forall fun k z hz =>
    iteratedFDerivWithin_congr_set (p5Z (hKU hz).2) m
theorem yGh
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (q : G.f9.carrier) (m : ℕ) (a b : Fin 3)
    {K : Set (ℝ × Qa ℝ (Fin 3))} (hK : Qf K)
    (hKU : K ⊆ Iic 0 ×ˢ (extChartAt (𝓡 3) q).target) :
    Qk
      (fun k => cSr m (G.f9.ahT q
        (fun t x v w => bX6 G.f9
          (S.term (G.subsequence k)).carrier ((S.term (G.subsequence k)).flow.flow.metric t)
          (G.embedding k) x v w) a b))
      (cSr m (G.f9.ahT q
        (fun t x v w => (F.metric t).inner x v w) a b)) atTop K := by
  let U : Set (ℝ × Qa ℝ (Fin 3)) :=
    Iic 0 ×ˢ (extChartAt (𝓡 3) q).target
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  apply TendstoLocallyUniformlyOn.mono (s := U) _ hKU
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  obtain ⟨R, hR, aJ4⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hz.2)
  let ρ := R / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have lC : closedBall z.2 ρ ⊆ (extChartAt (𝓡 3) q).target :=
    (closedBall_subset_ball (by dsimp [ρ]; linarith)).trans aJ4
  let C : Set (ℝ × Qa ℝ (Fin 3)) := Icc (z.1 - 1) 0 ×ˢ closedBall z.2 (ρ / 2)
  have hC : Qf C := isCompact_Icc.prod (isCompact_closedBall _ _)
  have cz5 : C ⊆ Iic 0 ×ˢ ball z.2 ρ :=
    prod_mono (fun _ ht => ht.2) (closedBall_subset_ball (by linarith))
  have j0l : C ∈ 𝓝[U] z := by
    have iJ : Ioi (z.1 - 1) ×ˢ ball z.2 (ρ / 2) ∈ 𝓝 z :=
      (isOpen_Ioi.prod isOpen_ball).mem_nhds ⟨by simp, mem_ball_self (by positivity)⟩
    apply mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds iJ) self_mem_nhdsWithin)
    intro w hw
    exact ⟨⟨hw.1.1.le, hw.2.1⟩, ball_subset_closedBall hw.1.2⟩
  exact ⟨C, j0l, S.yGf G F hF
    P adh hcomplete q hρ lC m a b hC cz5⟩
theorem yGi
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (q : G.f9.carrier) (j m : ℕ)
    (K : Set (ℝ × Qa ℝ (Fin 3))) (hK : Qf K)
    (hKU : K ⊆ {z | z.1 ≤ 0 ∧ z.2 ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm z.2 ∈ G.exhaustion j})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ a b : Fin 3, ∀ z ∈ K,
      ‖cSr m (G.f9.ahT q
          (fun t x v w => bX6 G.f9
            (S.term (G.subsequence k)).carrier ((S.term (G.subsequence k)).flow.flow.metric t)
            (G.embedding k) x v w) a b) z -
        cSr m (G.f9.ahT q
          (fun t x v w => (F.metric t).inner x v w) a b) z‖ < ε := by
  have hc (a b : Fin 3) := Metric.tendstoUniformlyOn_iff.mp
    (S.yGh G F hF P adh hcomplete q m a b hK
      (fun z hz => ⟨(hKU hz).1, (hKU hz).2.1⟩)) ε hε
  have hall := Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (hc a))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine ⟨max j N, le_max_left _ _, fun k hk a b z hz => ?_⟩
  have h := hN k ((le_max_right j N).trans hk) a b z hz
  rwa [dist_eq_norm, norm_sub_rev] at h
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afn1 (C : d5 3) : Qi C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
variable {kappa : ℝ} (S : ami kappa)
theorem p5B
    (G : al3 (fun k ↦ (S.term k).carrier)
      (fun k t ↦ (S.term k).flow.flow.metric (t - 1)) (fun k ↦ (S.term k).base) 1)
    {s c : ℝ} (hs : s < 1) (hc : 0 < c)
    (hscalar : ∀ᶠ k in atTop,
      c ≤ ((S.term k).flow.flow.connection (s - 1)).aF (S.term k).base) :
    0 < (G.m4.connection s).iQ G.base := by
  obtain ⟨a, b, ha, hb, hb1, hsw⟩ := cmY
    (by norm_num : (0 : ℝ) < 1) isCompact_singleton (singleton_subset_iff.mpr hs)
  let aeN (k : ℕ) : bY 3 (S.term k).carrier.carrier
      ((fun t : ℝ ↦ t - 1) ⁻¹' Iic 0) :=
    (S.term k).flow.flow.bd3 1
  have hsub (k : ℕ) : Ioo a b ⊆ (fun t : ℝ ↦ t - 1) ⁻¹' Iic 0 := by
    intro t ht
    change t - 1 ≤ 0
    linarith [ht.2]
  let W := G.window aeN (ha.trans hb) hb1.le 0 (fun k ↦ hsub (G.subsequence (k + 0)))
  have hconv := W.gDE s (hsw (mem_singleton s)) G.base
  change Tendsto (fun k ↦ ((S.term (G.subsequence (k + 0))).flow.flow.connection (s - 1)).iQ
      (G.embedding (k + 0) G.base)) atTop
    (𝓝 ((G.m4.connection s).iQ G.base)) at hconv
  simp only [Nat.add_zero, G.ay7] at hconv
  have htrace : c ≤ 9 * (G.m4.connection s).iQ G.base := by
    apply ge_of_tendsto (tendsto_const_nhds.mul hconv (a := (9 : ℝ)))
    filter_upwards [G.ahP.tendsto_atTop.eventually hscalar] with k hk
    exact hk.trans ((le_abs_self _).trans (by
      simpa only [Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] using ((S.term (G.subsequence k)).flow.flow.connection (s - 1)).bkD
        (S.term (G.subsequence k)).base))
  linarith
theorem mdH
    (P : auG) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      ∀ t : ℝ, t ≤ 0 → ∀ x ∈ ((S.term k).flow.flow.metric 0).ball (S.term k).base r,
        |((S.term k).flow.flow.connection t).iQ x| ≤ B) :
    ∃ G : al3 (fun k ↦ (S.term k).carrier)
        (fun k t ↦ (S.term k).flow.flow.metric (t - 1)) (fun k ↦ (S.term k).base) 1,
      (∀ t ∈ Iio 1, G.f9.aio (G.m4.metric t)) ∧
      (∀ t ∈ Iio 1, ∀ x : G.f9.carrier,
        (G.m4.connection t).iQ x ≤ B) ∧
      ∀ t ∈ Iio 1, ∀ x : G.f9.carrier,
        (G.m4.connection t).aaO x := by
  have adh := S.mdF P (fun r hr ↦ ⟨B, hB, hbound r hr⟩)
  obtain ⟨G, hcomplete⟩ := S.gLb P adh
  let aeN (k : ℕ) : bY 3 (S.term k).carrier.carrier
      ((fun t : ℝ ↦ t - 1) ⁻¹' Iic 0) :=
    (S.term k).flow.flow.bd3 1
  have htime : ∀ a b : ℝ, b < 1 → ∀ᶠ k : ℕ in atTop,
      Icc a b ⊆ (fun t : ℝ ↦ t - 1) ⁻¹' Iic 0 := by
    intro a b hb
    exact Eventually.of_forall fun k t ht ↦ by
      change t - 1 ≤ 0
      linarith [ht.2]
  have hnorm : ∀ t ∈ Iio 1, ∀ x : G.f9.carrier,
      (G.m4.connection t).iQ x ≤ B := by
    apply G.ioL aeN (by norm_num) htime
    intro a b hb r hr
    filter_upwards [hbound r hr] with k hk t ht x hx
    have ht0 : t - 1 ≤ 0 := by linarith [ht.2]
    have hx0 := P.dp9 (S.term k).carrier.carrier (S.term k).flow
      (t - 1) 0 ht0 le_rfl (S.term k).base r hx
    exact (le_abs_self _).trans (hk (t - 1) ht0 x hx0)
  refine ⟨G, ?_, hnorm, ?_⟩
  · exact S.iCG G P adh hcomplete
  · exact S.gLc G
theorem yFh
    (P : auG) {B ν : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      ∀ t : ℝ, t ≤ 0 → ∀ x ∈ ((S.term k).flow.flow.metric 0).ball (S.term k).base r,
        |((S.term k).flow.flow.connection t).iQ x| ≤ B)
    (z9 : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      ENNReal.ofReal (ν * r ^ 3) ≤ m7 ((S.term k).flow.flow.metric 0)
        (((S.term k).flow.flow.metric 0).ball (S.term k).base r)) :
    ∃ G : al3 (fun k ↦ (S.term k).carrier)
        (fun k t ↦ (S.term k).flow.flow.metric (t - 1)) (fun k ↦ (S.term k).base) 1,
      (∀ t ∈ Iio 1, G.f9.aio (G.m4.metric t)) ∧
      (∀ t ∈ Iio 1, ∀ x : G.f9.carrier,
        (G.m4.connection t).iQ x ≤ B) ∧
      (∀ t ∈ Iio 1, ∀ x : G.f9.carrier,
        (G.m4.connection t).aaO x) ∧
      ∀ r : ℝ, 0 < r → ENNReal.ofReal ((ν / Real.exp (27 * B) ^ 6) * r ^ 3) ≤
        m7 (G.m4.metric 0) ((G.m4.metric 0).ball G.base r) := by
  obtain ⟨G, hcomplete, hnorm, yZ⟩ :=
    S.mdH P hB hbound
  refine ⟨G, hcomplete, hnorm, yZ, ?_⟩
  let aeN (k : ℕ) : bY 3 (S.term k).carrier.carrier
      ((fun t : ℝ ↦ t - 1) ⁻¹' Iic 0) :=
    (S.term k).flow.flow.bd3 1
  have htime : ∀ a b : ℝ, b < 1 → ∀ᶠ k : ℕ in atTop,
      Icc a b ⊆ (fun t : ℝ ↦ t - 1) ⁻¹' Iic 0 := by
    intro a b hb
    exact Eventually.of_forall fun k t ht ↦ by
      change t - 1 ≤ 0
      linarith [ht.2]
  have hvol := G.ioO aeN (by norm_num)
    htime (hcomplete 0 (by norm_num)) (ν / Real.exp (27 * B) ^ 6) (by
      intro r hr
      have hv := S.yFr
        (by norm_num : (0 : ℝ) ≤ 1) hbound z9 r hr
      filter_upwards [hv] with k hk
      simpa only [aeN, bY.gDG, zero_sub, mul_one,
        auP] using hk)
  intro r hr
  rw [auP]
  exact hvol r hr
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ami
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afoq (C : d5.{0} 3) :
    Qi C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {κ : ℝ} (S : ami κ)
  (G : al3 (fun k => (S.term k).carrier)
    (fun k t => (S.term k).flow.flow.metric (t - 1)) (fun k => (S.term k).base) 1)
theorem yGm
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0))
    (q : G.f9.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (lC : closedBall (extChartAt (𝓡 3) q q) ρ ⊆ (extChartAt (𝓡 3) q).target) :
    ∃ F : bY 3 (G.gLd q ρ) (Iic 0),
      ∀ t : ℝ, t < 0 → ∀ (x : G.gLd q ρ)
        (v w : Qe (𝓡 3) x),
        (F.metric t).inner x v w =
          (G.m4.metric (t + 1)).inner (G.gLe q ρ x)
            (mfderiv (𝓡 3) (𝓡 3) (G.gLe q ρ) x v)
            (mfderiv (𝓡 3) (𝓡 3) (G.gLe q ρ) x w) := by
  let c := extChartAt (𝓡 3) q
  let U := G.gLd q ρ
  obtain ⟨B, hB, nQ⟩ := S.p5Y
    G P adh hcomplete q hρ lC
  obtain ⟨hsymm, jG⟩ := S.yGc
    G P adh hcomplete q (isCompact_closedBall (c q) ρ) lC B (nQ 0)
  obtain ⟨F, hF⟩ := bY.yGa
    (fun k => (S.term (G.subsequence k)).carrier) hρ
    (fun k => (S.term (G.subsequence k)).flow.flow)
    (G.j0j q)
    (G.yFU q
      (isCompact_closedBall (c q) ρ) lC) U (subset_refl _) B hB
    (fun t ht x hx => hsymm t ht x (ball_subset_closedBall hx))
    (fun t ht x hx => jG t ht x (ball_subset_closedBall hx)) nQ
  refine ⟨F, ?_⟩
  intro t ht x v w
  have hx : (x : Qa ℝ (Fin 3)) ∈ closedBall (c q) ρ :=
    ball_subset_closedBall x.property
  have fcB := bcx.p5W _ B
    (Iic 0 ×ˢ closedBall (c q) ρ) (nQ 0) (z := (t, (x : Qa ℝ (Fin 3))))
    ⟨ht.le, hx⟩
  have hinterior := (S.mdT G q 0
    (K := {(t, (x : Qa ℝ (Fin 3)))}) isCompact_singleton
    (fun z hz => by rcases mem_singleton_iff.mp hz with rfl; exact ht)
    (fun z hz => by rcases mem_singleton_iff.mp hz with rfl; exact lC hx)).tendsto_at
      (mem_singleton _)
  have hvalue := (continuous_eval_const
    (0 : Fin 0 → ℝ × Qa ℝ (Fin 3))).continuousAt.tendsto.comp hinterior
  simp only [iteratedFDeriv_zero_apply] at hvalue
  have heq : B (t, (x : Qa ℝ (Fin 3))) =
      (G.m4.metric (t + 1)).c7 c.symm x :=
    tendsto_nhds_unique fcB hvalue
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q (lC hx)).contMDiffAt
    (extChartAt_target_mem_nhds' (lC hx))
  have hd := Poincare.Geometry.Manifold.ahV.djr
    U c.symm (x := x) (hc.mdifferentiableAt (by simp))
  rw [hF t ht.le x v w, heq]
  change (G.m4.metric (t + 1)).inner (c.symm x)
    (mfderiv (𝓡 3) (𝓡 3) c.symm (x : Qa ℝ (Fin 3)) v)
    (mfderiv (𝓡 3) (𝓡 3) c.symm (x : Qa ℝ (Fin 3)) w) =
    (G.m4.metric (t + 1)).inner (c.symm x)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : U => c.symm y) x v)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : U => c.symm y) x w)
  rw [hd]
  rfl
theorem yGn
    (P : auG)
    (adh : bwv S)
    (hcomplete : G.f9.aio (G.m4.metric 0)) :
    ∃ F : bY 3 G.f9.carrier (Iic 0),
      ∀ t : ℝ, t < 0 → F.metric t = G.m4.metric (t + 1) := by
  classical
  choose ρ hρ lC using G.mdK
  have cQ (q : G.f9.carrier) :
      closedBall (extChartAt (𝓡 3) q q) (ρ q) ⊆ (extChartAt (𝓡 3) q).target :=
    (closedBall_subset_closedBall (by linarith [hρ q] : ρ q ≤ 2 * ρ q)).trans (lC q)
  choose aGh cbN using fun q => S.yGm
    G P adh hcomplete q (hρ q) (cQ q)
  let cJl : bY 3 G.f9.carrier (Iio 0) :=
    G.m4.translate 1 (by
      rintro _ ⟨t, ht, rfl⟩
      exact show t + 1 < 1 by have := ht; change t < 0 at this; linarith)
      ordConnected_Iio ⟨-2, by norm_num, -1, by norm_num, by norm_num⟩
  obtain ⟨F, hF, _⟩ := bY.yGo
    cJl aGh (fun q => G.gLe q (ρ q))
    (fun q => G.yFV q (ρ q)
      (ball_subset_closedBall.trans (cQ q)))
    (G.yFW ρ hρ) (fun t ht q x v w => cbN q t ht x v w)
  exact ⟨F, hF⟩
end PoincareMT.ami
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.cck
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afoK (D : d5 3) : Qi D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
variable (C : ℕ → d5.{0} 3)
  (K : ∀ k, oz 3 (C k).carrier) (p : ∀ k, (C k).carrier)
  (G : al3 C (fun k t => (K k).flow.metric (t - 1)) p 1)
theorem yFJ
    {s r : ℝ} (hs : s < 1) (hr : 0 < r)
    (hcomplete : G.f9.aio (G.m4.metric s))
    (v : ℝ≥0∞)
    (z9 : ∀ᶠ k in atTop, m7 ((K k).flow.metric (s - 1))
      (((K k).flow.metric (s - 1)).ball (p k) r) ≤ v) :
    m7 (G.m4.metric s) ((G.m4.metric s).ball G.base r) ≤ v := by
  obtain ⟨a, b, ha, hb, hb1, hsw⟩ := cmY
    (by norm_num : (0 : ℝ) < 1) isCompact_singleton (singleton_subset_iff.mpr hs)
  let F (k : ℕ) : bY 3 (C k).carrier ((fun t : ℝ => t - 1) ⁻¹' Iic 0) :=
    (K k).flow.bd3 1
  have hsub (k : ℕ) : Ioo a b ⊆ (fun t : ℝ => t - 1) ⁻¹' Iic 0 := by
    intro t ht
    change t - 1 ≤ 0
    linarith [ht.2]
  let W := G.window F (ha.trans hb) hb1.le 0 hsub
  have hconv := W.yJk ⟨ha, hb⟩
    (hsw (mem_singleton s)) hr hcomplete
  change Tendsto (fun k => ((K (G.subsequence (k + 0))).flow.metric (s - 1)).e6
      (((K (G.subsequence (k + 0))).flow.metric (s - 1)).ball (p (G.subsequence (k + 0))) r))
    atTop (𝓝 ((G.m4.metric s).e6 ((G.m4.metric s).ball G.base r))) at hconv
  rw [auP]
  apply le_of_tendsto hconv
  filter_upwards [G.ahP.tendsto_atTop.eventually z9] with k hk
  simpa only [Nat.add_zero, auP] using hk
theorem yFI
    (P : auG)
    {κ : ℝ} (aaS : ∀ k, (K k).kappa = κ)
    (hcomplete : ∀ t : ℝ, t < 1 → G.f9.aio (G.m4.metric t))
    (hscalar : Tendsto (fun k => ((K k).flow.connection 0).aF (p k))
      atTop (𝓝 0))
    {s r : ℝ} (hs : s < 1) (q : G.f9.carrier) (hr : 0 < r) :
    ENNReal.ofReal (κ * r ^ 3) ≤ m7 (G.m4.metric s)
      ((G.m4.metric s).ball q r) := by
  apply j0h C K p G aaS hcomplete hs q hr
  intro t ht x _
  rw [p5N C K p G P hscalar t
    (ht.2.trans_lt hs) x, abs_zero]
  exact sq_nonneg _
end PoincareMT.cck
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bfX
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qj M] [Qo M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
theorem yy6
    {d : ℕ} (H : b2k.{u} d)
    (K : oz 3 M) (S : afq K)
    (G : ahf S)
    (hcompact : CompactSpace G.limit.carrier.carrier)
    (aeV : aC7
      (G.limit.flow.metric (-1)) (G.limit.flow.connection (-1))) :
    aWx K := by
  let : CompactSpace M := G.jK3 hcompact
  let aDO (k : ℕ) := H.acO 3 M
    ((S.rescaling (G.subsequence k)).flow.metric (-1))
    ((S.rescaling (G.subsequence k)).flow.connection (-1))
  have abE := (G.limit.flow.connection (-1)).bRZ
  apply p3k H K
  intro c hc t ht
  have ab5 := pdT G hcompact aDO abE aeV hc
  have abo := (S.fkc.comp G.ahP.tendsto_atTop).eventually
    (eventually_gt_atTop (-t))
  obtain ⟨k, hk, lEV⟩ := (ab5.and abo).exists
  dsimp only [Function.comp_def] at lEV
  refine ⟨S.scale (G.subsequence k) * (-1), by nlinarith, ?_⟩
  intro x
  exact pdU (S.rescaling (G.subsequence k)) (by norm_num)
    (H.acO 3 M _ _) (aDO k) x c (hk x)
end PoincareMT.bfX
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30.Cylinder
variable {F : uO.{u}} {C : l5.{u}}
  {origin scale : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
theorem f03
    (e : abI F C origin scale J.domain U)
    (G : bY 3 U J.domain)
    (hG : ∀ s (hs : s ∈ J.domain) (x : U) (v w : Qe (𝓡 3) x),
      (G.metric s).inner x v w =
        e.abL s hs x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w))
    (s : ℝ) (hs : s ∈ J.domain) (x : U) :
    (G.connection s).aF x = F.scalar (e.aaF s hs x.val) / scale ∧
      (G.connection s).iQ x =
        F.aPX (e.aaF s hs x.val) / scale := by
  let f : U → (F.slice (origin + s / scale)).carrier := fun y => e.forward s hs y.val
  let h := M13.ado (F.metric (origin + s / scale)) scale e.iO
  let D := M13.aol (F.connection (origin + s / scale)) scale e.iO
  have hf : Qp (𝓡 3) (𝓡 3) ∞ f := by
    intro y
    exact ((e.aa6 s hs y.val y.property).contMDiffAt
      (U.isOpen.mem_nhds y.property)).comp y (contMDiff_subtype_val y)
  have d7 : ∀ y ∈ (univ : Set U), ∀ v w : Qe (𝓡 3) y,
      (G.metric s).inner y v w = h.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w) := by
    intro y _ v w
    have yI := (e.aa6 s hs y.val y.property).contMDiffAt
      (U.isOpen.mem_nhds y.property)
    have hder := mfderiv_comp y (yI.mdifferentiableAt (by simp))
      (contMDiff_subtype_val (n := ∞) y |>.mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) f y = _ at hder
    rw [hG s hs y v w]
    change _ = scale * (F.metric (origin + s / scale)).inner (f y)
      (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w)
    rw [hder]
    rfl
  have hscalar := (G.connection s).av9 D
    isOpen_univ hf.contMDiffOn d7 (mem_univ x)
  have hnorm := (G.connection s).bj7 D
    isOpen_univ hf.contMDiffOn d7 (mem_univ x)
  have hhom := M13.aNS
    (F.metric (origin + s / scale)) scale e.iO
  have dBE := M13.bgV
    (F.metric (origin + s / scale)) h
    (Diffeomorph.refl (𝓡 3) (F.slice (origin + s / scale)).carrier ∞)
    scale e.iO hhom (F.connection (origin + s / scale)) D (f x)
  have mfS := M13.b4W
    (F.metric (origin + s / scale)) h
    (Diffeomorph.refl (𝓡 3) (F.slice (origin + s / scale)).carrier ∞)
    scale e.iO hhom (F.connection (origin + s / scale)) D (f x)
  exact ⟨hscalar.trans dBE, hnorm.trans mfS⟩
end PoincareMT.M30.Cylinder
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yRA
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (k : ℕ)
    (q : G.limit.carrier.carrier)
    {V : Set (Qa ℝ (Fin 3))}
    (hV : IsOpen V) (hVc : V ⊆ (extChartAt (𝓡 3) q).target)
    (agz : (extChartAt (𝓡 3) q).symm '' V ⊆ G.exhaustion.space k)
    (a b : Fin 3) :
    Ql ℝ ∞ (azQ (G.embedding k) q a b)
      (Icc (-G.exhaustion.time k) 0 ×ˢ V) := by
  classical
  let E := Qa ℝ (Fin 3)
  let : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : Nonempty G.limit.rS.carrier := ⟨G.limit.base⟩
  let W : mO := {
    domain := Icc (-G.exhaustion.time k) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-G.exhaustion.time k,
      ⟨le_rfl, neg_nonpos.mpr (G.exhaustion.af7 k).le⟩,
      0, ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩,
      (neg_lt_zero.mpr (G.exhaustion.af7 k)).ne⟩ }
  let Y : TopologicalSpace.Opens G.limit.rS.carrier :=
    ⟨G.exhaustion.space k, G.exhaustion.ak0 k⟩
  obtain ⟨P, hP⟩ := Cylinder.mfl (J := W) (U := Y) (G.embedding k)
    (Cylinder.mfm (J := W) (U := Y) (G.embedding k))
  let c := extChartAt (𝓡 3) q
  let psi : E → Y := fun x => if hx : c.symm x ∈ Y then ⟨c.symm x, hx⟩
    else ⟨G.limit.base, G.exhaustion.aKG k⟩
  have hval (x : E) (hx : x ∈ V) : (psi x).val = c.symm x := by
    have hy : c.symm x ∈ Y := agz (mem_image_of_mem c.symm hx)
    simp only [psi, dif_pos hy]
  have iJ (x : E) (hx : x ∈ V) :
      (Subtype.val : Y → G.limit.rS.carrier) ∘ psi =ᶠ[𝓝 x] c.symm := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact hval y hy
  have aad (x : E) (hx : x ∈ V) : Qr (𝓡 3) (𝓡 3) ∞ psi x := by
    apply (ContMDiffAt.subtypeVal_comp_iff Y psi x).mp
    exact ((contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (hVc hx))).congr_of_eventuallyEq
        (iJ x hx)
  have hsmooth := P.smooth.c0S hV
    (fun x hx => (aad x hx).contMDiffWithinAt)
  have hscalar : Ql ℝ ∞
      (fun p : ℝ × E => (P.metric p.1).c7 psi p.2
        (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) (W.domain ×ˢ V) :=
    (hsmooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  apply hscalar.congr
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  change t ∈ Icc (-G.exhaustion.time k) 0 at ht
  have hd := (mfderiv_comp x
    ((contMDiff_subtype_val (U := Y) (I := 𝓡 3) (n := ∞) (psi x)).mdifferentiableAt
      (by simp)) ((aad x hx).mdifferentiableAt (by simp))).symm.trans
        (iJ x hx).mfderiv_eq
  simp only [azQ, dif_pos ht]
  change _ = (P.metric t).inner (psi x)
    (mfderiv (𝓡 3) (𝓡 3) psi x (EuclideanSpace.basisFun (Fin 3) ℝ a))
    (mfderiv (𝓡 3) (𝓡 3) psi x (EuclideanSpace.basisFun (Fin 3) ℝ b))
  rw [hP t ht]
  erw [congrArg (fun L => L (EuclideanSpace.basisFun (Fin 3) ℝ a)) hd,
    congrArg (fun L => L (EuclideanSpace.basisFun (Fin 3) ℝ b)) hd, hval x hx]
  rfl
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.M30
theorem dVH (S : aew.{u}) (k : ℕ) (R : ℝ) :
    IsOpen (S.aj2 k R) := by
  let C := (S.flow k).slice (S.base k).1
  let g : RiemannianMetric 3 C.carrier := (S.flow k).metric (S.base k).1
  let : Bundle.RiemannianBundle (Qe (𝓡 3) : C.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qe (𝓡 3) : C.carrier → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace C.carrier := EMetricSpace.ofRiemannianMetric (𝓡 3) C.carrier
  change IsOpen {x : C.carrier |
    edist (S.base k).2 x < ENNReal.ofReal (R / Real.sqrt (S.scale k))}
  exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
theorem eyP (S : aew.{u}) (k : ℕ)
    {R : ℝ} (hR : 0 < R) :
    (S.base k).2 ∈ S.aj2 k R ∧ Qi (S.aj2 k R) := by
  let C := (S.flow k).slice (S.base k).1
  let g : RiemannianMetric 3 C.carrier := (S.flow k).metric (S.base k).1
  let : Bundle.RiemannianBundle (Qe (𝓡 3) : C.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hp : (S.base k).2 ∈ S.aj2 k R := by
    change g.edist (S.base k).2 (S.base k).2 <
      ENNReal.ofReal (R / Real.sqrt (S.scale k))
    have hself : g.edist (S.base k).2 (S.base k).2 = 0 :=
      Manifold.riemannianEDist_self
    rw [hself]
    exact ENNReal.ofReal_pos.mpr
      (div_pos hR (Real.sqrt_pos.mpr (S.aez k)))
  exact ⟨hp, Subtype.connectedSpace
    ⟨⟨(S.base k).2, hp⟩, g.isPreconnected_ball (S.base k).2 _⟩⟩
theorem j0J
    {S : aew.{u}} {k : ℕ} {R T B eta : ℝ}
    (E : aJN S k R T B eta) (hR : 0 < R) (hT : 0 < T) :
    let C := (S.flow k).slice (S.base k).1
    let U : TopologicalSpace.Opens C.carrier := ⟨S.aj2 k R, dVH S k R⟩
    let gbar : RiemannianMetric 3 C.carrier :=
      M13.ado ((S.flow k).metric (S.base k).1)
        (S.scale k) (S.aez k)
    ∃ G : bY 3 U (Icc (-T) 0),
      (∀ s (hs : s ∈ Icc (-T) 0) (x : U) (v w : TangentSpace (𝓡 3) x),
        (G.metric s).inner x v w = E.embedding.abL s hs x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)) ∧
      (∀ (x : U) (v w : TangentSpace (𝓡 3) x),
        (G.metric 0).inner x v w = gbar.inner x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)) ∧
      (letI : ConnectedSpace U := (eyP S k hR).2;
        letI : MetricSpace U := (G.metric 0).toMetricSpace;
        (∀ x y : U, edist x y = (G.metric 0).edist x y) ∧
          ∀ q : U, ∀ r : ℝ, IsPreconnected (Metric.ball q r)) := by
  let C := (S.flow k).slice (S.base k).1
  let U : TopologicalSpace.Opens C.carrier := ⟨S.aj2 k R, dVH S k R⟩
  let gbar : RiemannianMetric 3 C.carrier :=
    M13.ado ((S.flow k).metric (S.base k).1)
      (S.scale k) (S.aez k)
  let : Nonempty C.carrier := ⟨(S.base k).2⟩
  let J : mO := {
    domain := Icc (-T) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-T, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩,
      by linarith⟩ }
  let e : abI (S.flow k) C (S.base k).1 (S.scale k) J.domain U :=
    E.embedding
  obtain ⟨G, hG⟩ := Cylinder.mfl e (Cylinder.mfm e)
  refine ⟨G, hG, ?_, ?_⟩
  · intro x v w
    have h₀ : (0 : ℝ) ∈ J.domain := ⟨by linarith, le_rfl⟩
    rw [hG 0 h₀ x v w,
      Cylinder.p7I U.isOpen e h₀
        (E.aL2 h₀) x.val x.property]
    rfl
  · let : ConnectedSpace U := (eyP S k hR).2
    let : MetricSpace U := (G.metric 0).toMetricSpace
    refine ⟨fun _ _ => rfl, ?_⟩
    intro q r
    rw [(G.metric 0).toMetricSpace_ball]
    exact (G.metric 0).isPreconnected_ball q r
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space d5.abd
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1200000 in
theorem yLV
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    {S : auw 3 (-T / 2) (T / 2)}
    (G : adL S)
    (axR : ∀ k : ℕ, bY 3 (S.carrier k).carrier (Icc (-T) 0))
    (d7 : ∀ (k : ℕ) (t : ℝ),
      (axR k).metric t = (S.flow k).flow.metric (t + T / 2))
    (q : G.f9.carrier) {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hKc : K ⊆ (extChartAt (𝓡 3) q).target) :
    let e := fun (k : ℕ) =>
      (fun y : G.f9.carrier => ((G.embedding k).toFun (0, y)).2) ∘
        (extChartAt (𝓡 3) q).symm
    let A := fun (k : ℕ) (t : ℝ) =>
      ((axR (G.subsequence k)).metric t).c7 (e k)
    (∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ Icc (-T) 0, ∀ x ∈ K,
        ((axR (G.subsequence k)).connection t).aah j (e k x) ≤ C) →
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      (∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-T) 0, ∀ x ∈ K,
        ∀ v : EuclideanSpace ℝ (Fin 3),
          α * ‖v‖ ^ 2 ≤ A k t x v v ∧ A k t x v v ≤ β * ‖v‖ ^ 2) ∧
      (∀ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
        ∀ x ∈ K, ∀ j : ℕ, j ≤ d →
          (∀ t ∈ Icc (-T) 0, ‖iteratedFDeriv ℝ j (A k t) x‖ ≤ B) ∧
          (∀ s ∈ Icc (-T) 0, ∀ t ∈ Icc (-T) 0,
            ‖iteratedFDeriv ℝ j (A k t) x - iteratedFDeriv ℝ j (A k s) x‖ ≤
              B * |t - s|)) := by
  classical
  intro e A kq
  have hzero : -T / 2 < 0 ∧ 0 < T / 2 := ⟨by linarith, by linarith⟩
  have hr : -T / 2 ∈ Ioo (-T) (0 : ℝ) := ⟨by linarith, by linarith⟩
  have hrc : -T / 2 ∈ Icc (-T) (0 : ℝ) := Ioo_subset_Icc_self hr
  have href (k : ℕ) : (axR k).metric (-T / 2) = (S.flow k).flow.metric 0 := by
    rw [d7]
    congr 1
    ring
  choose C hC p7L using kq
  have aZq (j : ℕ) : ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ k : ℕ in atTop,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ j (A k (-T / 2)) x‖ ≤ Z := by
    obtain ⟨Z, hZ, hbound⟩ :=
      yLW G hzero q hK hKc j
    refine ⟨Z, hZ, ?_⟩
    filter_upwards [hbound] with k hk x hx
    dsimp only [A]
    rw [href]
    exact hk x hx
  choose Z _hZ yLX using aZq
  obtain ⟨α₀, β₀, hα₀, hβ₀, yLY⟩ :=
    yLZ G hzero q hK hKc
  have yL0 : ∀ᶠ k : ℕ in atTop, ∀ x ∈ K, ∀ v : EuclideanSpace ℝ (Fin 3),
      α₀ * ‖v‖ ^ 2 ≤ A k (-T / 2) x v v ∧
        A k (-T / 2) x v v ≤ β₀ * ‖v‖ ^ 2 := by
    filter_upwards [yLY] with k hk x hx v
    dsimp only [A]
    rw [href]
    exact hk x hx v
  let L : ℝ := 27 * C 0
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (hC 0)
  let α : ℝ := Real.exp (-(2 * L) * T) * α₀
  let β : ℝ := Real.exp ((2 * L) * T) * β₀
  have hα : 0 < α := mul_pos (Real.exp_pos _) hα₀
  have hβ : 0 < β := mul_pos (Real.exp_pos _) hβ₀
  have hell : ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-T) 0, ∀ x ∈ K,
      ∀ v : EuclideanSpace ℝ (Fin 3),
        α * ‖v‖ ^ 2 ≤ A k t x v v ∧ A k t x v v ≤ β * ‖v‖ ^ 2 := by
    filter_upwards [p7L 0, yL0] with k hk hkr t ht x hx v
    let F := axR (G.subsequence k)
    let p := e k x
    let w := mfderiv (𝓡 3) (𝓡 3) (e k) x v
    have hQ (s : ℝ) : 0 ≤ (F.metric s).inner p w w := by
      by_cases hw : w = 0
      · rw [hw]
        simp only [map_zero, le_refl]
      · exact ((F.metric s).pos p w hw).le
    have m5 (s : ℝ) (hs : s ∈ Icc (-T) 0) :
        |(F.connection s).e4 p w w| ≤ L * (F.metric s).inner p w w := by
      have hRm : (F.connection s).iQ p ≤ C 0 := by
        simpa only [aO.yLn] using hk s hs x hx
      have hnorm := (F.connection s).bxt p w
      have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) p) = 3 :=
        finrank_euclideanSpace_fin
      norm_num only [Fintype.card_fin, hdim] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRm (by norm_num)) (hQ s))
    have mK := F.cHo (convex_Icc (-T) 0)
      (Subset.refl _) p w L m5 hrc ht
    have bWB : |t - (-T / 2)| ≤ T :=
      abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have nW : Real.exp (-(2 * L) * T) ≤
        Real.exp (-(2 * L) * |t - (-T / 2)|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left bWB (by linarith))
    have apz : Real.exp ((2 * L) * |t - (-T / 2)|) ≤ Real.exp ((2 * L) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left bWB (by positivity))
    have aZq := hkr x hx v
    change α₀ * ‖v‖ ^ 2 ≤ (F.metric (-T / 2)).inner p w w ∧
      (F.metric (-T / 2)).inner p w w ≤ β₀ * ‖v‖ ^ 2 at aZq
    change α * ‖v‖ ^ 2 ≤ (F.metric t).inner p w w ∧
      (F.metric t).inner p w w ≤ β * ‖v‖ ^ 2
    constructor
    · calc
        α * ‖v‖ ^ 2 = Real.exp (-(2 * L) * T) * (α₀ * ‖v‖ ^ 2) := by
          dsimp only [α]
          ring
        _ ≤ Real.exp (-(2 * L) * T) * (F.metric (-T / 2)).inner p w w :=
          mul_le_mul_of_nonneg_left aZq.1 (Real.exp_nonneg _)
        _ ≤ Real.exp (-(2 * L) * |t - (-T / 2)|) *
            (F.metric (-T / 2)).inner p w w :=
          mul_le_mul_of_nonneg_right nW (hQ (-T / 2))
        _ ≤ (F.metric t).inner p w w := mK.1
    · calc
        (F.metric t).inner p w w ≤ Real.exp ((2 * L) * |t - (-T / 2)|) *
            (F.metric (-T / 2)).inner p w w := mK.2
        _ ≤ Real.exp ((2 * L) * T) * (F.metric (-T / 2)).inner p w w :=
          mul_le_mul_of_nonneg_right apz (hQ (-T / 2))
        _ ≤ Real.exp ((2 * L) * T) * (β₀ * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left aZq.2 (Real.exp_nonneg _)
        _ = β * ‖v‖ ^ 2 := by
          dsimp only [β]
          ring
  let c := extChartAt (𝓡 3) q
  let ψ (k : ℕ) : G.f9.carrier → (S.carrier (G.subsequence k)).carrier :=
    fun y => ((G.embedding k).toFun (0, y)).2
  let U (k : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
    c.target ∩ c.symm ⁻¹' G.exhaustion k
  have hU (k : ℕ) : IsOpen (U k) :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 3) q) (G.ae9 k)
  have lC {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ c.target) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have ag1 (k : ℕ) {y : EuclideanSpace ℝ (Fin 3)}
      (hy : c.symm y ∈ G.exhaustion k) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ψ k) (c.symm y) :=
    (G.embedding k).aVQ (G.ae9 k) hzero hy
  have he (k : ℕ) : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (e k) (U k) := by
    intro y hy
    exact ((ag1 k hy.2).comp y (lC hy.1)).contMDiffWithinAt
  have hi (k : ℕ) (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ U k) :
      (mfderiv (𝓡 3) (𝓡 3) (e k) y).IsInvertible := by
    have hbij := (G.embedding k).dcy
      (G.ae9 k) hzero hy.2
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (ψ k) (c.symm y)
    have hD : D.IsInvertible :=
      ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hbij.1)
        (LinearMap.range_eq_top.mpr hbij.2), rfl⟩
    have hc : (mfderiv (𝓡 3) (𝓡 3) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hy.1
    change (mfderiv (𝓡 3) (𝓡 3) (ψ k ∘ c.symm) y).IsInvertible
    rw [mfderiv_comp y ((ag1 k hy.2).mdifferentiableAt (by simp))
      ((lC hy.1).mdifferentiableAt (by simp))]
    exact hD.comp hc
  have hcK : ContinuousOn c.symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc
  obtain ⟨k₀, hk₀⟩ := G.aoZ (hK.image_of_continuousOn hcK)
  refine ⟨α, β, hα, hβ, hell, ?_⟩
  intro d
  obtain ⟨B, hB, hbound⟩ := yLt.{0}
    3 d C Z hC hα hβ.le
  have yL1 := Filter.eventually_all.mpr (fun j : Fin (d + 1) => p7L (j : ℕ))
  have yL2 := Filter.eventually_all.mpr (fun j : Fin (d + 1) => yLX (j : ℕ))
  refine ⟨B, hB, ?_⟩
  filter_upwards [hell, yL1, yL2, eventually_ge_atTop k₀]
    with k hk hck hzk agz x hx j hj
  have hxU : x ∈ U k :=
    ⟨hKc hx, G.auQ agz (hk₀ (mem_image_of_mem _ hx))⟩
  exact hbound hT hT1 (axR (G.subsequence k)) (hU k) (he k) (hi k) hr hxU
    (fun t ht v => hk t ht x hx v)
    (fun i hi t ht => hck ⟨i, Nat.lt_succ_of_le hi⟩ t ht x hx)
    (fun i hi => hzk ⟨i, Nat.lt_succ_of_le hi⟩ x hx) j hj
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem waH
    (P : aXn.{u})
    (fjO : ∃ b1O : ℝ, 0 < b1O ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon < b1O →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qc (Qa ℝ (Fin 3)) M]
            [Qd (𝓡 3) ∞ M] [Qj M] [Qo M]
            [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M],
            ∀ K : oz 3 M, ¬ aWx K →
              cbz K epsilon C)
    (dB5 : ∃ byB : ℝ, 0 < byB ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ byB →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qc (Qa ℝ (Fin 3)) M]
            [Qd (𝓡 3) ∞ M] [Qj M] [Qo M]
            [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M],
            ∀ K : oz 3 M, ¬ aWx K →
              ¬ Nonempty (bvY K) →
                ∀ t, t ≤ 0 → ∀ x : M,
                  c1U K t x epsilon C) :
    c1V.{u} := by
  classical
  obtain ⟨Cd, hCd, hderiv⟩ := lDI P
  constructor
  · obtain ⟨b1O, hbar, ad5⟩ := fjO
    refine ⟨b1O, hbar, fun epsilon hepsilon cQ => ?_⟩
    obtain ⟨Cg, hCg, ad5⟩ := ad5 epsilon hepsilon cQ
    refine ⟨max Cg Cd, lt_of_lt_of_le hCg (le_max_left _ _), ?_⟩
    intro M _ _ _ _ _ _ _ _ _ K
    have hd : fjF K Cd := hderiv K
    refine ⟨hepsilon, lt_of_lt_of_le hCg (le_max_left _ _), ?_,
      hd.bkZ (le_max_right _ _)⟩
    by_cases hr : aWx K
    · obtain ⟨Q⟩ := pcj K hr
      exact .round hr Q
    · obtain ⟨B, _, _, hb⟩ := hd
      exact (ad5 K hr).bkZ hCg (le_max_left _ _) (fun x => (hb 0 le_rfl x).1)
  · obtain ⟨byB, hprime, hpoint⟩ := dB5
    refine ⟨byB, hprime, fun epsilon hepsilon cQ => ?_⟩
    obtain ⟨C, hC, hpoint⟩ := hpoint epsilon hepsilon cQ
    refine ⟨C, hC, ?_⟩
    intro M _ _ _ _ _ _ _ _ _ K d95 t ht x
    by_cases hr : aWx K
    · exact pci K hr hepsilon C t ht x
    · exact hpoint K hr d95 t ht x
theorem waI
    (P : aXn.{u})
    (fjO : ∃ b1O : ℝ, 0 < b1O ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon < b1O →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qc (Qa ℝ (Fin 3)) M]
            [Qd (𝓡 3) ∞ M] [Qj M] [Qo M]
            [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M],
            ∀ K : oz 3 M, ¬ aWx K →
              cbz K epsilon C) :
    c1V.{u} := by
  apply waH P fjO
  obtain ⟨b1O, hbar, ad5⟩ := fjO
  refine ⟨b1O / 2, by positivity, fun epsilon hepsilon cQ => ?_⟩
  obtain ⟨C, hC, ad5⟩ := ad5 epsilon hepsilon (by linarith)
  refine ⟨dcp C, ?_, ?_⟩
  · have hpow := Real.rpow_pos_of_pos hC (1 / 2 : ℝ)
    dsimp [dcp]
    positivity
  · intro M _ _ _ _ _ _ _ _ _ K _ d95 t ht x
    apply v6l P hepsilon hC
      (fun L => ?_) K d95 t ht x
    by_cases hr : aWx L
    · obtain ⟨Q⟩ := pcj L hr
      exact .round hr Q
    · exact ad5 L hr
theorem waJ
    (P : aXn.{u})
    (fjO : ∃ b1O : ℝ, 0 < b1O ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon < b1O →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qc (Qa ℝ (Fin 3)) M]
            [Qd (𝓡 3) ∞ M] [Qj M] [Qo M]
            [T2Space M] [T3Space M] [SecondCountableTopology M] [Qi M],
            ∀ K : oz 3 M, ¬ aWx K →
              (∀ t : ℝ, t ≤ 0 → bTx K t) →
                cbz K epsilon C) :
    c1V.{u} := by
  obtain ⟨ep, hep, mo⟩ := fjO
  obtain ⟨es, hes, _, aaW⟩ := waK P
  obtain ⟨eq, heq, _, b8K⟩ := waL P
  obtain ⟨_, _, hderiv⟩ := lDI P
  apply waI P
  refine ⟨min ep (min es eq), lt_min hep (lt_min hes heq), ?_⟩
  intro epsilon hepsilon cQ
  have hp := cQ.trans_le (min_le_left ep (min es eq))
  have hs := cQ.le.trans ((min_le_right ep (min es eq)).trans (min_le_left es eq))
  have hq := cQ.le.trans ((min_le_right ep (min es eq)).trans (min_le_right es eq))
  obtain ⟨Cp, hCp, mo⟩ := mo epsilon hepsilon hp
  obtain ⟨Cq, hCq, b8K⟩ := b8K epsilon hepsilon hq
  refine ⟨max Cp Cq, hCp.trans_le (le_max_left _ _), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K aLq
  obtain ⟨_, _, _, hscalar⟩ := hderiv K
  rcases P.dDf.gCA K with
    hpos | oq | oq | oq
  · exact (mo K aLq hpos).bkZ hCp (le_max_left _ _)
      (fun x => (hscalar 0 le_rfl x).1)
  · obtain ⟨model⟩ := oq
    exact aaW epsilon hepsilon hs K model (max Cp Cq)
  · obtain ⟨model⟩ := oq
    exact .fjG model
  · obtain ⟨model⟩ := oq
    exact (b8K K model).bkZ hCq (le_max_right _ _)
      (fun x => (hscalar 0 le_rfl x).1)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
open bfX
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qj M] [Qo M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
private theorem wdn
    (P : aJL.{u}) (K : oz 3 M)
    (abH : ∀ t < 0, ∀ x, ∀ v w : Qe (𝓡 3) x,
      (K.flow.connection t).e4 x v w =
        ((K.flow.connection t).aF x / 3) * (K.flow.metric t).inner x v w) :
    ∀ x, ∀ v w : Qe (𝓡 3) x,
      (K.flow.connection 0).e4 x v w =
        ((K.flow.connection 0).aF x / 3) * (K.flow.metric 0).inner x v w := by
  intro x v w
  have hR : Qg (fun t => (K.flow.connection t).aF x) (Iic 0) :=
    ((P.azp M (Iic 0) K.flow).comp
      (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun t ht => ⟨ht, mem_univ x⟩)).continuousOn
  have m5 : Qg (fun t => (K.flow.connection t).e4 x v w) (Iic 0) :=
    fun t ht => (P.e4_evolution M (Iic 0) K.flow t ht x v w).continuousWithinAt
  have hg : Qg (fun t => (K.flow.metric t).inner x v w) (Iic 0) :=
    fun t ht => (K.flow.equation t ht x v w).continuousWithinAt
  have heq : EqOn (fun t => (K.flow.connection t).e4 x v w)
      (fun t => ((K.flow.connection t).aF x / 3) *
        (K.flow.metric t).inner x v w) (Iio 0) := fun t ht => abH t ht x v w
  exact heq.of_subset_closure m5 ((hR.div_const 3).mul hg) Iio_subset_Iic_self
    (by rw [closure_Iio]) (by simp)
theorem wdo [CompactSpace M]
    (P : aJL.{u}) (K : oz 3 M)
    (aBW : ∀ c : ℝ, 1 < c → ∀ t : ℝ, t < 0 → ∃ a : ℝ, a < t ∧
      (letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
        ⟨(K.flow.metric a).toRiemannianMetric⟩
      ∀ x : M, (K.flow.connection a).a4s
        (P.acO 3 M (K.flow.metric a) (K.flow.connection a)) x ∈
          a1Q c)) :
    aWx K := by
  let aDO (s : ℝ) := P.acO 3 M (K.flow.metric s) (K.flow.connection s)
  have abH (t : ℝ) (ht : t < 0) :
      ∀ x, ∀ v w : TangentSpace (𝓡 3) x,
        (K.flow.connection t).e4 x v w =
          ((K.flow.connection t).aF x / 3) * (K.flow.metric t).inner x v w := by
    apply (K.flow.connection t).pdR (aDO t)
    intro c hc x
    obtain ⟨a, hat, ha⟩ := aBW c hc t ht
    have ha0 := hat.trans ht
    let F := Poincare.Geometry.bY.ad8.asr K.flow
      (show Ico a 0 ⊆ Iic 0 from fun _ hs => hs.2.le)
      ordConnected_Ico
      (show (Ico a 0).Nontrivial from
        ⟨a, ⟨le_rfl, ha0⟩, a / 2, ⟨by linarith, by linarith⟩, by linarith⟩)
    exact lEU F aDO
      (P.azp M (Ico a 0) F)
      (fun s hs => P.bSP M (Ico a 0) F s hs)
      hc.le ha ⟨hat.le, ht⟩ x
  have hzero := wdn P K abH
  intro t ht
  apply (K.flow.connection t).pdS (aDO t)
    (K.au2 t ht) (K.a6N t ht)
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact abH t hlt
  · exact hzero
theorem wdf
    (P : aJL.{u})
    (K : oz 3 M) (S : afq K)
    (G : ahf S)
    (hcompact : CompactSpace G.limit.carrier.carrier)
    (aeV : aC7
      (G.limit.flow.metric (-1)) (G.limit.flow.connection (-1))) :
    aWx K := by
  let : CompactSpace M := G.jK3 hcompact
  let aDO (k : ℕ) := P.acO 3 M
    ((S.rescaling (G.subsequence k)).flow.metric (-1))
    ((S.rescaling (G.subsequence k)).flow.connection (-1))
  have abE := (G.limit.flow.connection (-1)).bRZ
  apply wdo P K
  intro c hc t ht
  have ab5 := pdT G hcompact aDO abE aeV hc
  have abo := (S.fkc.comp G.ahP.tendsto_atTop).eventually
    (eventually_gt_atTop (-t))
  obtain ⟨k, hk, lEV⟩ := (ab5.and abo).exists
  dsimp only [Function.comp_def] at lEV
  refine ⟨S.scale (G.subsequence k) * (-1), by nlinarith, ?_⟩
  intro x
  exact pdU (S.rescaling (G.subsequence k)) (by norm_num)
    (P.acO 3 M _ _) (aDO k) x c (hk x)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
private theorem wei
    {M N : Type*} [Qb N]
    [Qc (Qa ℝ (Fin 3)) N] [Qd (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 N) (D : aO g) (f : M → N) (U : Set M) :
    aem g D (f '' U) =
      sSup (range (fun x : U => D.aF (f x))) := by
  unfold aem
  congr 1
  ext r
  constructor
  · rintro ⟨⟨y, hy⟩, hr⟩
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, hr⟩
  · rintro ⟨x, hr⟩
    exact ⟨⟨f x, mem_image_of_mem f x.property⟩, hr⟩
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem pel
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (A : nJ (G.limit.flow.flow.metric 0)) :
    Qk (fun k x =>
      ((S.term (G.subsequence k)).flow.flow.connection 0).aF
        ((e k).toFun (0, x)).2) A.connection.aF atTop A.carrier := by
  have h := (hconv.eau nT
    (A.djY (G.limit.flow.complete 0 le_rfl))).mono subset_closure
  have heq : A.connection.aF =
      (G.limit.flow.flow.connection 0).aF :=
    funext (A.connection.aMm (G.limit.flow.flow.connection 0))
  rwa [heq]
theorem jKW
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (A : nJ (G.limit.flow.flow.metric 0)) :
    Tendsto (fun k => aem
      ((S.term (G.subsequence k)).flow.flow.metric 0)
      ((S.term (G.subsequence k)).flow.flow.connection 0)
      ((fun x => ((e k).toFun (0, x)).2) '' A.carrier)) atTop
      (𝓝 (aem (G.limit.flow.flow.metric 0) A.connection A.carrier)) := by
  simpa only [wei] using
    A.wej (hconv.pel nT A)
theorem pdb
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (A : nJ (G.limit.flow.flow.metric 0)) :
    ∀ᶠ k in atTop,
      (∀ x ∈ (fun x => ((e k).toFun (0, x)).2) '' A.carrier,
        0 < ((S.term (G.subsequence k)).flow.flow.connection 0).aF x) ∧
      ∃ b : ℝ, b < A.aan ∧
        ∀ x ∈ (fun x => ((e k).toFun (0, x)).2) '' A.carrier,
        ∀ y ∈ (fun x => ((e k).toFun (0, x)).2) '' A.carrier,
          ((S.term (G.subsequence k)).flow.flow.connection 0).aF y ≤
            b * ((S.term (G.subsequence k)).flow.flow.connection 0).aF x := by
  filter_upwards [A.wek
    (hconv.pel nT A)] with k hk
  refine ⟨?_, hk.2.choose, hk.2.choose_spec.1, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hk.1 x hx
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hk.2.choose_spec.2 x hx y hy
theorem pdc
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (A : nJ (G.limit.flow.flow.metric 0)) :
    ∀ᶠ k in atTop,
      aog ((S.term (G.subsequence k)).flow.flow.metric 0)
          ((fun x => ((e k).toFun (0, x)).2) '' A.carrier) <
        ENNReal.ofReal (4 * A.aan *
          (aem ((S.term (G.subsequence k)).flow.flow.metric 0)
            ((S.term (G.subsequence k)).flow.flow.connection 0)
            ((fun x => ((e k).toFun (0, x)).2) '' A.carrier)) ^ (-1 / 2 : ℝ)) := by
  let R := aem (G.limit.flow.flow.metric 0) A.connection A.carrier
  have hR : 0 < R ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos A.c1T _
  have ht := (hconv.jKW nT A).rpow_const
    (p := (-1 / 2 : ℝ)) (Or.inl A.c1T.ne')
  have jG := ht.eventually (lt_mem_nhds (half_lt_self hR))
  filter_upwards [hconv.wel A, jG] with k hk jg
  apply hk.trans_lt
  have hstrict := ENNReal.mul_right_strictMono
    (by norm_num : ENNReal.ofReal 2 ≠ 0) ENNReal.ofReal_ne_top A.aPT
  apply hstrict.trans_le
  dsimp only
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  have hmul := mul_le_mul_of_nonneg_left jg.le
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) A.axN.le)
  change 2 * (A.aan * R ^ (-1 / 2 : ℝ)) ≤ _
  nlinarith
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aFe
variable {kappa : ℝ} {S : ami kappa}
  (G : aFe S)
  (e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j))
theorem lFh
    (N : d9 (G.limit.flow.flow.metric 0)) (hN : Qf (closure N.carrier)) :
    ∀ᶠ k in atTop, ∀ t s : ℝ, akJ N.epsilon (fun z v w =>
      s * oP ((S.term (G.subsequence k)).flow.flow.metric t)
        (G.aWz e N N.epsilon k) z v w) := by
  filter_upwards [G.gDk e N hN] with k hk t s
  exact eSg
    ((S.term (G.subsequence k)).flow.flow.metric t) hk.2.2.1 s
theorem we9
    (N : d9 (G.limit.flow.flow.metric 0)) (hN : Qf (closure N.carrier)) :
    ∀ᶠ k in atTop, akJ N.epsilon (fun z v w =>
      ((S.term (G.subsequence k)).flow.flow.connection 0).aF
          ((e k).toFun (0, N.center)).2 *
        oP ((S.term (G.subsequence k)).flow.flow.metric 0)
          (G.aWz e N N.epsilon k) z v w) := by
  filter_upwards [G.lFh e N hN] with k hk
  exact hk 0 _
end aFe
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem wfa
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0)) (hN : Qf (closure N.carrier)) :
    ∀ᶠ k in atTop,
      (G.aWz e N N.epsilon k).source = N.acG ∧
      0 < ((S.term (G.subsequence k)).flow.flow.connection 0).aF
        ((e k).toFun (0, N.center)).2 := by
  have hR : 0 < (G.limit.flow.flow.connection 0).aF N.center := by
    rw [← N.connection.aMm (G.limit.flow.flow.connection 0)]
    exact N.aiy
  have hprod := hconv.gDj
    (fun k t ht x hx => nT k t 0 x ht le_rfl hx) N.center
  have hp := hprod.comp (tendsto_id.prodMk tendsto_const_nhds)
  filter_upwards [G.gDk e N hN,
    hp.eventually (lt_mem_nhds hR)] with k hk hpos
  exact ⟨hk.1, hpos⟩
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
namespace aqw
open adY
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem peJ
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0))
    (hcompact : Qf (closure N.carrier)) (cQ : N.epsilon < 1 / 200)
    {J : Set ℝ} (hJ : Qf J) (cHz : J ⊆ Iic 0)
    (tau : ℕ → ℝ) (kB : ∀ k, tau k ∈ J)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j : ℕ, j ≤ ⌊N.epsilon⁻¹⌋₊ →
        ‖iteratedFDeriv ℝ j (fun y =>
          ((S.term (G.subsequence k)).flow.flow.metric (tau k)).aiY
            (fun x => ((e k).toFun (0, aku N z.1 z.2 x)).2) y -
          (G.limit.flow.flow.metric (tau k)).aiY
            (aku N z.1 z.2) y) 0‖ ≤ η := by
  classical
  let : LocallyCompactSpace G.limit.carrier.carrier :=
    ChartedSpace.locallyCompactSpace E _
  let m := ⌊N.epsilon⁻¹⌋₊
  have hm : 1 ≤ m := by
    have htwo := N.fkh
    omega
  have hlocal (q : G.limit.carrier.carrier) :
      ∃ U ∈ 𝓝 q, ∀ᶠ k in atTop, ∀ z : e8,
        z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → N.cO z ∈ U →
        ∀ j : ℕ, j ≤ m →
          ‖iteratedFDeriv ℝ j (fun y =>
            ((S.term (G.subsequence k)).flow.flow.metric (tau k)).aiY
              (fun x => ((e k).toFun (0, aku N z.1 z.2 x)).2) y -
            (G.limit.flow.flow.metric (tau k)).aiY
              (aku N z.1 z.2) y) 0‖ ≤ η := by
    obtain ⟨K, c79, aHh, hK⟩ := local_compact_nhds
      ((isOpen_extChartAt_source (I := 𝓡 3) q).mem_nhds (mem_extChartAt_source q))
    obtain ⟨C, hC, hCj⟩ := lFl
      N cQ q hK aHh m hm le_rfl
    let Z := {z : e8 //
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧ N.cO z ∈ K}
    let f := fun z : Z => aku N z.1.1 z.1.2
    have hf (z : Z) : ∃ U, IsOpen U ∧ (0 : E) ∈ U ∧
        Qh (𝓡 3) (𝓡 3) ∞ (f z) U := by
      refine ⟨aL0 N z.1.2, bjo N z.1.2,
        bmU N z.2.1, ?_⟩
      intro y hy
      exact (a9g N z.1.1 z.1.2 hy).contMDiffWithinAt
    have hmap (z : Z) : f z 0 ∈ K := by
      simpa only [f, cJg] using z.2.2
    have hj (z : Z) (j : ℕ) (_hj₀ : 1 ≤ j) (hj : j ≤ m + 1) :
        ‖iteratedFDeriv ℝ j ((extChartAt (𝓡 3) q) ∘ f z) 0‖ ≤ C :=
      hCj z z.2.1 z.2.2 j hj
    refine ⟨K, c79, ?_⟩
    filter_upwards [hconv.wfI
      nT q hK aHh f hf hmap m hC hj hJ cHz tau kB hη] with k hk z hz hKz j hj
    exact hk ⟨z, hz, hKz⟩ j hj
  choose U hU hbound using hlocal
  obtain ⟨t, _, ht⟩ := hcompact.elim_nhds_subcover U (fun q _ => hU q)
  filter_upwards [t.eventually_all.mpr (fun q _ => hbound q)] with k hk z hz j hj
  have ca6 : N.cO z ∈ closure N.carrier :=
    subset_closure (b6y N z ⟨mem_univ _, hz⟩)
  obtain ⟨q, hqt, hzq⟩ := mem_iUnion₂.mp (ht ca6)
  exact hk q hqt z hz hzq j hj
theorem wfJ
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0))
    (hcompact : Qf (closure N.carrier)) (cQ : N.epsilon < 1 / 200)
    (tau : ℕ → ℝ) (kB : ∀ k, tau k ∈ Icc (-1 : ℝ) 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j : ℕ, j ≤ ⌊N.epsilon⁻¹⌋₊ →
        ‖iteratedFDeriv ℝ j (fun y =>
          ((S.term (G.subsequence k)).flow.flow.metric (tau k)).aiY
            (fun x => ((e k).toFun (0, aku N z.1 z.2 x)).2) y -
          (G.limit.flow.flow.metric (tau k)).aiY
            (aku N z.1 z.2) y) 0‖ ≤ η := by
  exact hconv.peJ
    nT N hcompact cQ isCompact_Icc (fun _ ht => ht.2) tau kB hη
theorem wfy
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0))
    (hcompact : Qf (closure N.carrier)) (cQ : N.epsilon < 1 / 200)
    {J : Set ℝ} (hJ : Qf J) (cHz : J ⊆ Iic 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ t ∈ J, ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j : ℕ, j ≤ ⌊N.epsilon⁻¹⌋₊ →
        ‖iteratedFDeriv ℝ j (fun y =>
          ((S.term (G.subsequence k)).flow.flow.metric t).aiY
            (fun x => ((e k).toFun (0, aku N z.1 z.2 x)).2) y -
          (G.limit.flow.flow.metric t).aiY
            (aku N z.1 z.2) y) 0‖ ≤ η := by
  classical
  by_cases hne : J.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    let Q (k : ℕ) (t : ℝ) : Prop := ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j : ℕ, j ≤ ⌊N.epsilon⁻¹⌋₊ →
        ‖iteratedFDeriv ℝ j (fun y =>
          ((S.term (G.subsequence k)).flow.flow.metric t).aiY
            (fun x => ((e k).toFun (0, aku N z.1 z.2 x)).2) y -
          (G.limit.flow.flow.metric t).aiY
            (aku N z.1 z.2) y) 0‖ ≤ η
    let tau (k : ℕ) : ℝ :=
      if h : ∃ t ∈ J, ¬ Q k t then Classical.choose h else t₀
    have kB (k : ℕ) : tau k ∈ J := by
      dsimp only [tau]
      split_ifs with h
      · exact (Classical.choose_spec h).1
      · exact ht₀
    have adX : ∀ᶠ k in atTop, Q k (tau k) :=
      hconv.peJ
        nT N hcompact cQ hJ cHz tau kB hη
    change ∀ᶠ k in atTop, ∀ t ∈ J, Q k t
    filter_upwards [adX] with k hk t ht
    by_contra hQt
    have hbad : ∃ t ∈ J, ¬ Q k t := ⟨t, ht, hQt⟩
    have aOl : ¬ Q k (tau k) := by
      simpa only [tau, dif_pos hbad] using (Classical.choose_spec hbad).2
    exact aOl hk
  · filter_upwards [] with k t ht
    exact (hne ⟨t, ht⟩).elim
theorem we4
    (hconv : aqw G e)
    (nT : ∀ k (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion k →
        ((e k).toFun (s, x)).2 = ((e k).toFun (t, x)).2)
    (N : d9 (G.limit.flow.flow.metric 0))
    (hcompact : Qf (closure N.carrier)) (cQ : N.epsilon < 1 / 200)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ t ∈ Ioc (-1 : ℝ) 0, ∀ z : e8,
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j : ℕ, j ≤ ⌊N.epsilon⁻¹⌋₊ →
        ‖iteratedFDeriv ℝ j (fun y =>
          ((S.term (G.subsequence k)).flow.flow.metric t).aiY
            (fun x => ((e k).toFun (0, aku N z.1 z.2 x)).2) y -
          (G.limit.flow.flow.metric t).aiY
            (aku N z.1 z.2) y) 0‖ ≤ η := by
  classical
  let Q (k : ℕ) (t : ℝ) : Prop := ∀ z : e8,
    z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
    ∀ j : ℕ, j ≤ ⌊N.epsilon⁻¹⌋₊ →
      ‖iteratedFDeriv ℝ j (fun y =>
        ((S.term (G.subsequence k)).flow.flow.metric t).aiY
          (fun x => ((e k).toFun (0, aku N z.1 z.2 x)).2) y -
        (G.limit.flow.flow.metric t).aiY
          (aku N z.1 z.2) y) 0‖ ≤ η
  let tau (k : ℕ) : ℝ :=
    if h : ∃ t ∈ Ioc (-1 : ℝ) 0, ¬ Q k t then Classical.choose h else 0
  have kB (k : ℕ) : tau k ∈ Icc (-1 : ℝ) 0 := by
    dsimp only [tau]
    split_ifs with h
    · exact ⟨(Classical.choose_spec h).1.1.le, (Classical.choose_spec h).1.2⟩
    · constructor <;> norm_num
  have adX : ∀ᶠ k in atTop, Q k (tau k) :=
    hconv.wfJ nT N hcompact cQ
      tau kB hη
  change ∀ᶠ k in atTop, ∀ t ∈ Ioc (-1 : ℝ) 0, Q k t
  filter_upwards [adX] with k hk t ht
  by_contra hQt
  have hbad : ∃ t ∈ Ioc (-1 : ℝ) 0, ¬ Q k t := ⟨t, ht, hQt⟩
  have aOl : ¬ Q k (tau k) := by
    simpa only [tau, dif_pos hbad] using (Classical.choose_spec hbad).2
  exact aOl hk
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
section weV
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [T3Space M] [Qi M]
theorem weJ (g : RiemannianMetric 3 M)
    (D : aO g) (hc : mC g)
    (hpos : ∀ x : M, 0 < D.aF x) (p x : M) :
    bF4 g D hc hpos p ≤
      max (g.edist p x).toReal (Real.sqrt (D.aF x))⁻¹ := by
  let : MetricSpace M := g.toMetricSpace
  let : ProperSpace M := g.a0j hc
  have hs := c10 g D hc hpos p
  apply dph.pey
    D.ayr hpos p hs.1
  simpa only [aem, ← Set.image_eq_range, ← g.toMetricSpace_ball] using hs.2
theorem weI (g : RiemannianMetric 3 M)
    (D : aO g) (hc : mC g)
    (hpos : ∀ x : M, 0 < D.aF x) (p : M) :
    ∃ x : M, (g.edist p x).toReal ≤ bF4 g D hc hpos p ∧
      (Real.sqrt (D.aF x))⁻¹ = bF4 g D hc hpos p := by
  let : MetricSpace M := g.toMetricSpace
  let : ProperSpace M := g.a0j hc
  obtain ⟨r, hr, heq, x, hx, jg⟩ :=
    dph.lFe
      (fun x _ hr ↦ dph.jK6
        (fun x y _ _ hr hε ↦ g.hN5 x y hr hε) x hr)
      D.aF D.ayr hpos p
  have aao : r = bF4 g D hc hpos p :=
    lFb g D hc hpos p hr (by
      simpa only [aem, ← Set.image_eq_range, ← g.toMetricSpace_ball] using heq)
  rw [aao] at hx jg
  exact ⟨x, by simpa only [Metric.mem_closedBall, dist_comm,
    RiemannianMetric.toMetricSpace_dist] using hx, jg⟩
end weV
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem weG
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (hpos : ∀ x, 0 < (G.limit.flow.flow.connection 0).aF x)
    {K : Set G.limit.carrier.carrier} (hK : Qf K) :
    Qk (fun k x ↦
      (Real.sqrt (((S.term (G.subsequence k)).flow.flow.connection 0).aF
        ((e k).toFun (0, x)).2))⁻¹)
      (fun x ↦ (Real.sqrt ((G.limit.flow.flow.connection 0).aF x))⁻¹)
      atTop K := by
  classical
  have hcont : Qn (fun x ↦
      (Real.sqrt ((G.limit.flow.flow.connection 0).aF x))⁻¹) :=
    (Real.continuous_sqrt.comp (G.limit.flow.flow.connection 0).ayr).inv₀
      (fun x ↦ (Real.sqrt_pos.mpr (hpos x)).ne')
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  have hlocal (p : G.limit.carrier.carrier) :
      ∃ U ∈ 𝓝 p, ∀ᶠ k in atTop, ∀ x ∈ U,
        dist (Real.sqrt ((G.limit.flow.flow.connection 0).aF x))⁻¹
          (Real.sqrt (((S.term (G.subsequence k)).flow.flow.connection 0).aF
            ((e k).toFun (0, x)).2))⁻¹ < δ := by
    have hlim := (hcont.continuousAt.tendsto (x := p)).comp
      (tendsto_snd : Tendsto (Prod.snd : ℕ × G.limit.carrier.carrier → _)
        (atTop ×ˢ 𝓝 p) (𝓝 p))
    have hsource := ((hconv.gDj nT p).sqrt).inv₀
      (Real.sqrt_pos.mpr (hpos p)).ne'
    have zL := (hlim.dist hsource).eventually
      (gt_mem_nhds (by simpa only [dist_self] using hδ))
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp zL
    exact ⟨{x | Q x}, hQ, hP.mono (fun k hk x hx ↦ hPQ hk hx)⟩
  choose U hU hbound using hlocal
  obtain ⟨s, _, hs⟩ := hK.elim_nhds_subcover U (fun x _ ↦ hU x)
  filter_upwards [s.eventually_all.mpr (fun x _ ↦ hbound x)] with k hk x hx
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hs hx)
  exact hk p hp x hxp
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
namespace bmS
theorem v8L
    {I J : Set ℝ} {B₀ : ℝ → abl}
    {B : ℕ → ℝ → abl}
    (nQ : ∀ p : aZ, ∀ q : ℕ → aZ,
      (∀ k, ‖(q k : Qa ℝ (Fin 3)) - p‖ < 1 / 2) →
      ∀ τ : ℕ → ℝ, (∀ k, τ k ∈ I) → ∀ a b : Fin 3, ∀ j : ℕ,
        Qk (fun k x => iteratedFDeriv ℝ j (fun y =>
          vh (B k (τ k))
              (chartAt (Qa ℝ (Fin 2)) (q k)) y a b -
            vh (B₀ (τ k))
              (chartAt (Qa ℝ (Fin 2)) (q k)) y a b) x)
          (fun _ => 0) atTop (({0} : Set (Qa ℝ (Fin 2))) ×ˢ J))
    (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ u ∈ I, ∀ z : e8, z.2 ∈ J →
      ∀ j, j ≤ m → ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (B k u)
              (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
            vh (B₀ u)
              (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ η := by
  have hconv (j : ℕ) (a b : Fin 3) : Qk
      (fun k (x : aZ × (ℝ × ℝ)) => iteratedFDeriv ℝ j (fun y =>
        vh (B k x.2.1)
            (chartAt (Qa ℝ (Fin 2)) x.1) y a b -
          vh (B₀ x.2.1)
            (chartAt (Qa ℝ (Fin 2)) x.1) y a b) (0, x.2.2))
      (fun _ => 0) atTop (univ ×ˢ (I ×ˢ J)) := by
    apply Poincare.Topology.pbC
      (g := fun _ : ℝ × ℝ => (0 :
        n6 [×j]→L[ℝ] ℝ)) isCompact_univ
    intro p _
    refine ⟨Metric.ball p (1 / 2), Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num), ?_⟩
    intro q hq
    have hpq (k : ℕ) : ‖(q k : Qa ℝ (Fin 3)) - p‖ < 1 / 2 := by
      simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using (hq k).2
    apply Poincare.Topology.pbD
      (g := fun _ : ℝ => (0 : n6 [×j]→L[ℝ] ℝ))
    intro τ hτ
    exact ((nQ p q hpq τ hτ a b j).comp (fun s : ℝ => (0, s))).mono
      (fun s hs => ⟨mem_singleton 0, hs⟩)
  have af9 (j : ℕ) (a b : Fin 3) : ∀ᶠ k in atTop,
      ∀ u ∈ I, ∀ z : e8, z.2 ∈ J →
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (B k u)
              (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
            vh (B₀ u)
              (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ η := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hconv j a b) η hη] with k hk u hu z hz
    have h := hk (z.1, (u, z.2)) ⟨mem_univ _, hu, hz⟩
    simpa only [dist_zero_left] using h.le
  have hall : ∀ᶠ k in atTop, ∀ j ≤ m, ∀ a b : Fin 3,
      ∀ u ∈ I, ∀ z : e8, z.2 ∈ J →
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (B k u)
              (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
            vh (B₀ u)
              (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ η :=
    (eventually_all_finite (finite_Iic m)).mpr fun j _ =>
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => af9 j a b
  exact hall.mono fun k hk u hu z hz j hj a b => hk j hj a b u hu z hz
end bmS
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance ae48 (C : d5.{0} 3) :
    Qi C.carrier := connectedSpace_iff_univ.mpr C.connected
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem v8M
    (hconv : aqw G e)
    (nT : ∀ j (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion j →
        ((e j).toFun (s, x)).2 = ((e j).toFun (t, x)).2)
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    {Φ : e8 → G.limit.carrier.carrier}
    (hΦ : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
      (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹)) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ u ∈ Icc (-1 : ℝ) 0, ∀ z : e8,
      z.2 ∈ Icc (-ε⁻¹) ε⁻¹ → ∀ j, j ≤ m → ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh
              (oP ((S.term (G.subsequence k)).flow.flow.metric u)
                (fun z => ((e k).toFun (0, Φ z)).2))
              (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
            vh
              (oP (G.limit.flow.flow.metric u) Φ)
              (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ η := by
  apply bmS.v8L ?_ m hη
  intro p q hpq τ hτ a b j
  have hc := hconv.v8N
    nT (J := Icc (-1 : ℝ) 0) isCompact_Icc (fun _ hu => hu.2)
    τ hτ hΦ p q hpq a b
  apply hc.2 j _ (isCompact_singleton.prod isCompact_Icc)
  rintro ⟨x, s⟩ ⟨hx, hs⟩
  have hx0 : x = 0 := mem_singleton_iff.mp hx
  subst x
  have hinv : ε⁻¹ < δ⁻¹ := (inv_lt_inv₀ (hδ.trans hδε) hδ).mpr hδε
  exact ⟨Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2),
    (neg_lt_neg hinv).trans_le hs.1, hs.2.trans_lt hinv⟩
theorem v8O
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    {Φ : e8 → G.limit.carrier.carrier}
    (hΦ : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
      (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹)) :
    ∀ᶠ k in atTop, ∀ u : ℝ, akJ ε
      (oP ((S.term (G.subsequence k)).flow.flow.metric u)
        (fun z => ((e k).toFun (0, Φ z)).2)) := by
  have hinv : ε⁻¹ < δ⁻¹ := (inv_lt_inv₀ (hδ.trans hδε) hδ).mpr hδε
  have hsub : univ ×ˢ Icc (-ε⁻¹) ε⁻¹ ⊆ (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹ :
      Set e8) := fun z hz =>
    ⟨hz.1, (neg_lt_neg hinv).trans_le hz.2.1, hz.2.2.trans_lt hinv⟩
  have hK : Qf (univ ×ˢ Icc (-ε⁻¹) ε⁻¹ : Set e8) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨j, hj⟩ := G.aoZ
    (hK.image_of_continuousOn (hΦ.continuousOn.mono hsub))
  filter_upwards [eventually_ge_atTop j] with k hk u
  have hs : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun z => ((e k).toFun (0, Φ z)).2) (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) := by
    intro z hz
    have hzK : z ∈ univ ×ˢ Icc (-ε⁻¹) ε⁻¹ := ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
    have hzG := G.auQ hk (hj (mem_image_of_mem Φ hzK))
    exact (((e k).fjX (G.ae9 k)
      (t := 0) le_rfl hzG).comp z
        (hΦ.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds (hsub hzK)))).contMDiffWithinAt
  simpa only [one_mul] using eSg
    ((S.term (G.subsequence k)).flow.flow.metric u) hs 1
theorem v8P
    (hconv : aqw G e)
    (nT : ∀ j (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion j →
        ((e j).toFun (s, x)).2 = ((e j).toFun (t, x)).2)
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    {Φ : e8 → G.limit.carrier.carrier}
    (hΦ : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
      (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹))
    (lZ : aiP δ (Ioc (-1 : ℝ) 0)
      (fun u => oP (G.limit.flow.flow.metric u) Φ)) :
    ∀ᶠ k in atTop, aiP ε (Ioc (-1 : ℝ) 0)
      (fun u => oP ((S.term (G.subsequence k)).flow.flow.metric u)
        (fun z => ((e k).toFun (0, Φ z)).2)) := by
  apply bmS.v8Q hδ hδε lZ
  · exact (v8O (G := G) (e := e) hδ hδε hΦ).mono
      fun k hk u _ => hk u
  · intro η hη
    exact (hconv.v8M nT hδ hδε hΦ
      ⌊ε⁻¹⌋₊ hη).mono fun k hk u hu z hz => hk u ⟨hu.1.le, hu.2⟩ z ⟨hz.1.le, hz.2.le⟩
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem pgo
    {a b : ℝ} {S : auw 3 a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    {Φ : e8 → G.f9.carrier}
    (hΦ : Qp ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ)
    (t : ℝ) {K : Set n6} (hK : Qf K) :
    ∀ᶠ i in atTop, ∀ q : aZ, ∀ x ∈ K,
      Qq ℝ ∞
        (((S.flow (G.subsequence i)).w9 t).aiY
          (fun y => ((G.embedding i).toFun
            (0, Φ ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2))).2)) x := by
  have hcompact : Qf (univ ×ˢ (Prod.snd '' K) : Set e8) :=
    isCompact_univ.prod (hK.image continuous_snd)
  obtain ⟨j, hj⟩ := G.aoZ (hcompact.image hΦ.continuous)
  filter_upwards [eventually_ge_atTop j] with i hji q x hx
  have hmem : Φ ((chartAt (Qa ℝ (Fin 2)) q).symm x.1, x.2) ∈
      G.exhaustion i := G.auQ hji
    (hj (mem_image_of_mem Φ ⟨mem_univ _, mem_image_of_mem Prod.snd hx⟩))
  have hmap := ((G.embedding i).aVQ
    (G.ae9 i) hzero hmem).comp x
      ((hΦ.comp (byl q)) x)
  exact ((S.flow (G.subsequence i)).w9 t).b4O hmap
theorem wjV
    {K : Set n6} (hK : Qf K)
    (hKU : K ⊆ Metric.ball (0 : Qa ℝ (Fin 2)) (1 / 2) ×ˢ univ)
    {aSa : ℝ} (bhb : 0 < aSa) (m : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧
      ∀ {a b : ℝ} {S : auw 3 a b}
        (G : adL S) (_hzero : a < 0 ∧ 0 < b)
        {Φ : e8 → G.f9.carrier},
        Qp ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ →
        ∀ {t : ℝ}, t ∈ Ioo a b → ∀ {s₀ : ℝ}, aSa ≤ s₀ →
        (fun z v w => s₀ * oP (G.m4.w9 t) Φ z v w) =
          ada 0 →
        ∀ᶠ i in atTop, ∀ q : aZ, ∀ x ∈ K,
          ‖iteratedFDeriv ℝ m
            (((S.flow (G.subsequence i)).w9 t).aiY
              (fun y => ((G.embedding i).toFun
                (0, Φ ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2))).2)) x‖ ≤ Z := by
  obtain ⟨Z, hZ, hbound⟩ := pgj hK m
  refine ⟨aSa⁻¹ * Z + 1, by positivity, ?_⟩
  intro a b S G hzero Φ hΦ t ht s₀ hrs aeV
  have hs₀ : 0 < s₀ := bhb.trans_le hrs
  have hconv := G.lF8
    hzero hΦ ht m hK hKU
  have ae3 := (Metric.tendstoUniformlyOn_iff.mp hconv) 1 (by norm_num)
  filter_upwards [G.pgo hzero hΦ t hK,
    ae3] with i hi he q x hx
  let f : n6 → G.f9.carrier :=
    fun y => Φ ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2)
  let A := ((S.flow (G.subsequence i)).w9 t).aiY
    (fun y => ((G.embedding i).toFun (0, f y)).2)
  let A₀ := (G.m4.w9 t).aiY f
  have hA : Qq ℝ ∞ A x := hi q x hx
  have hA₀ : Qq ℝ ∞ A₀ x :=
    (G.m4.w9 t).b4O
      ((hΦ.comp (byl q)) x)
  have yJ : ‖iteratedFDeriv ℝ m (A - A₀) x‖ < 1 := by
    simpa only [dist_zero_left, A, A₀, f, Pi.sub_def] using
      he (q, x) ⟨mem_univ _, hx⟩
  rw [iteratedFDeriv_sub_apply (hA.of_le (by exact_mod_cast le_top))
    (hA₀.of_le (by exact_mod_cast le_top))] at yJ
  have oq : A₀ = s₀⁻¹ • bFQ := by
    funext y
    exact (eq_inv_smul_iff₀ hs₀.ne').mpr
      (jB9
        (G.m4.w9 t) hΦ s₀ aeV q y)
  have hlim : ‖iteratedFDeriv ℝ m A₀ x‖ ≤ aSa⁻¹ * Z := by
    rw [oq, iteratedFDeriv_const_smul_apply
      (fOg.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs₀.le)]
    exact mul_le_mul (inv_anti₀ bhb hrs) (hbound x hx)
      (norm_nonneg _) (by positivity)
  change ‖iteratedFDeriv ℝ m A x‖ ≤ _
  calc
    _ ≤ ‖iteratedFDeriv ℝ m A x - iteratedFDeriv ℝ m A₀ x‖ +
        ‖iteratedFDeriv ℝ m A₀ x‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 + aSa⁻¹ * Z := add_le_add yJ.le hlim
    _ = _ := by ring
theorem lF9
    {K : Set n6} (hK : Qf K)
    (hKU : K ⊆ Metric.ball (0 : Qa ℝ (Fin 2)) (1 / 2) ×ˢ univ)
    {aSa : ℝ} (bhb : 0 < aSa) :
    ∃ Z : ℕ → ℝ, (∀ m, 0 ≤ Z m) ∧
      ∀ {a b : ℝ} {S : auw 3 a b}
        (G : adL S), a < 0 ∧ 0 < b →
        ∀ {Φ : e8 → G.f9.carrier},
        Qp ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ →
        ∀ {t : ℝ}, t ∈ Ioo a b → ∀ {s₀ : ℝ}, aSa ≤ s₀ →
        (fun z v w => s₀ * oP (G.m4.w9 t) Φ z v w) =
          ada 0 →
        ∀ d : ℕ, ∀ᶠ i in atTop, ∀ m ≤ d, ∀ q : aZ, ∀ x ∈ K,
          ‖iteratedFDeriv ℝ m
            (((S.flow (G.subsequence i)).w9 t).aiY
              (fun y => ((G.embedding i).toFun
                (0, Φ ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2))).2)) x‖ ≤ Z m := by
  choose Z hZ hbound using fun m =>
    wjV hK hKU bhb m
  refine ⟨Z, hZ, ?_⟩
  intro a b S G hzero Φ hΦ t ht s₀ hrs aeV d
  exact (eventually_all_finite (finite_Iic d)).mpr
    (fun m _ => hbound m G hzero hΦ ht hrs aeV)
theorem lGa
    {a b : ℝ} {S : auw 3 a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    {Φ : e8 → G.f9.carrier}
    (hΦ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ)
    {t : ℝ} (ht : t ∈ Ioo a b) {aSa eax s₀ : ℝ}
    (bhb : 0 < aSa) (hmin : aSa ≤ s₀) (hmax : s₀ ≤ eax)
    (aeV : (fun z v w => s₀ * oP (G.m4.w9 t) Φ z v w) =
      ada 0)
    {J : Set ℝ} (hJ : IsCompact J) :
    ∀ᶠ i in atTop, ∀ q : aZ, ∀ r ∈ J, ∀ v : n6,
      let A := ((S.flow (G.subsequence i)).w9 t).aiY
        (fun y => ((G.embedding i).toFun
          (0, Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm y.1, y.2))).2) (0, r)
      (eax⁻¹ / 2) * ‖v‖ ^ 2 ≤ A v v ∧
        A v v ≤ (3 * aSa⁻¹ + 1) * ‖v‖ ^ 2 := by
  have hs₀ : 0 < s₀ := bhb.trans_le hmin
  have ck0 : 0 < eax := hs₀.trans_le hmax
  let K : Set n6 := {0} ×ˢ J
  have hK : IsCompact K := isCompact_singleton.prod hJ
  have hKU : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ×ˢ univ := by
    intro x hx
    have hx0 : x.1 = 0 := hx.1
    exact ⟨by rw [hx0]; exact Metric.mem_ball_self (by norm_num), mem_univ _⟩
  let θ : ℝ := min (eax⁻¹ / 2) 1
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hconv := G.lF8
    hzero hΦ ht 0 hK hKU
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) θ hθ] with i hi q r hr v
  let f : n6 → G.f9.carrier :=
    fun y => Φ ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm y.1, y.2)
  let A := ((S.flow (G.subsequence i)).w9 t).aiY
    (fun y => ((G.embedding i).toFun (0, f y)).2) (0, r)
  let A₀ := (G.m4.w9 t).aiY f (0, r)
  have yJ : ‖A - A₀‖ ≤ θ := by
    have h := hi (q, (0, r)) ⟨mem_univ _, by exact ⟨rfl, hr⟩⟩
    have hlt : ‖A - A₀‖ < θ := by
      simpa only [dist_zero_left, norm_iteratedFDeriv_zero] using h
    exact hlt.le
  have heval : |A v v - A₀ v v| ≤ θ * ‖v‖ ^ 2 := by
    have h := (A - A₀).le_of_opNorm₂_le_of_le yJ (le_refl ‖v‖) (le_refl ‖v‖)
    simpa only [sub_apply, Real.norm_eq_abs, pow_two, mul_assoc] using h
  have oq : A₀ = s₀⁻¹ • bFQ (0, r) :=
    (eq_inv_smul_iff₀ hs₀.ne').mpr
      (jB9
        (G.m4.w9 t) hΦ s₀ aeV q (0, r))
  have jG : eax⁻¹ * ‖v‖ ^ 2 ≤ A₀ v v := by
    rw [oq]
    change _ ≤ s₀⁻¹ * bFQ (0, r) v v
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hs₀ hmax) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (jLB r v).1
        (inv_nonneg.mpr hs₀.le))
  have j4 : A₀ v v ≤ 3 * aSa⁻¹ * ‖v‖ ^ 2 := by
    rw [oq]
    change s₀⁻¹ * bFQ (0, r) v v ≤ _
    calc
      _ ≤ s₀⁻¹ * (3 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (jLB r v).2
          (inv_nonneg.mpr hs₀.le)
      _ ≤ aSa⁻¹ * (3 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ bhb hmin) (by positivity)
      _ = _ := by ring
  have he := abs_le.mp heval
  have pgp := mul_le_mul_of_nonneg_right (min_le_left (eax⁻¹ / 2) 1) (sq_nonneg ‖v‖)
  have pgq := mul_le_mul_of_nonneg_right (min_le_right (eax⁻¹ / 2) 1) (sq_nonneg ‖v‖)
  change (eax⁻¹ / 2) * ‖v‖ ^ 2 ≤ A v v ∧ A v v ≤ _
  constructor <;> dsimp only [θ] at he <;> nlinarith [he.1, he.2]
theorem lGb
    {a b : ℝ} {S : auw 3 a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    {Φ : e8 → G.f9.carrier}
    (hΦ : Qp ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ)
    {t : ℝ} (ht : t ∈ Ioo a b) {s : ℝ} (hs : 0 < s)
    (aeV : (fun z v w => s * oP (G.m4.w9 t) Φ z v w) =
      ada 0)
    {K : Set n6} (hK : Qf K)
    (hKU : K ⊆ Metric.ball (0 : Qa ℝ (Fin 2)) (1 / 2) ×ˢ univ)
    (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ j ≤ d, ∀ q : aZ, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j
          (((S.flow (G.subsequence i)).w9 t).aiY
            (fun y => ((G.embedding i).toFun
              (0, Φ ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2))).2)) x -
        s⁻¹ • iteratedFDeriv ℝ j bFQ x‖ ≤ η := by
  have yJ : ∀ᶠ i in atTop, ∀ j ≤ d, ∀ q : aZ, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y =>
          ((S.flow (G.subsequence i)).w9 t).aiY
            (fun z => ((G.embedding i).toFun
              (0, Φ ((chartAt (Qa ℝ (Fin 2)) q).symm z.1, z.2))).2) y -
          (G.m4.w9 t).aiY
            (fun z => Φ ((chartAt (Qa ℝ (Fin 2)) q).symm z.1, z.2)) y) x‖ ≤ η := by
    apply (eventually_all_finite (finite_Iic d)).mpr
    intro j _
    have hconv := G.lF8 hzero hΦ ht j hK hKU
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) η hη] with i hi q x hx
    simpa only [dist_zero_left] using (hi (q, x) ⟨mem_univ _, hx⟩).le
  filter_upwards [yJ, G.pgo
    hzero hΦ t hK] with i hi hsmooth j hj q x hx
  let f : n6 → G.f9.carrier :=
    fun y => Φ ((chartAt (Qa ℝ (Fin 2)) q).symm y.1, y.2)
  let A := ((S.flow (G.subsequence i)).w9 t).aiY
    (fun y => ((G.embedding i).toFun (0, f y)).2)
  let A₀ := (G.m4.w9 t).aiY f
  have hA : Qq ℝ ∞ A x := hsmooth q x hx
  have hA₀ : Qq ℝ ∞ A₀ x :=
    (G.m4.w9 t).b4O
      ((hΦ.comp (byl q)) x)
  have h := hi j hj q x hx
  change ‖iteratedFDeriv ℝ j (A - A₀) x‖ ≤ η at h
  rw [iteratedFDeriv_sub_apply (hA.of_le (by exact_mod_cast le_top))
    (hA₀.of_le (by exact_mod_cast le_top))] at h
  have oq : A₀ = s⁻¹ • bFQ := by
    funext y
    exact (eq_inv_smul_iff₀ hs.ne').mpr
      (jB9
        (G.m4.w9 t) hΦ s aeV q y)
  rw [oq, iteratedFDeriv_const_smul_apply
    (fOg.contDiffAt.of_le (by exact_mod_cast le_top))] at h
  exact h
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem u1n (S : aPQ.{u}) (P60 : kJZ.{u}) :
    b5R.{u} S.quotient := by
  have construction :
      (∀ {M : Type u} [Qb M]
        [Qc lQ M] [Qd (𝓡 3) ∞ M]
        [T2Space M] [SecondCountableTopology M] (g : RiemannianMetric 3 M),
        Qf (Set.univ : Set M) → g8o g) →
      aVC.{u} := by
    intro filling
    constructor
    · intro M _ _ _ _ _ g hcompact F aag
      exact oMy g (filling g hcompact) F aag
    · intro M _ _ _ _ _ g hcompact F aag
      exact u02 g (filling g hcompact) F aag
  have core := construction P60.filling
  refine
    { toaVC := core
      u1a := ?_
      esq := ?_
      sphere := ?_
      u1b := u05 core P60.d3k }
  · intro M _ _ _ _ _ compact connected x fNg
    exact u1j (S.core compact connected x fNg)
  · intro M _ _ _ _ _ g compact connected x fNg alpha
    exact u1l core (S.core compact connected x fNg)
      g compact alpha
  · intro n M _ _ _ _ _ g compact x fNg
    exact u04 g (P60.sGg g compact x fNg)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem oQp {α : ℝ} (hα : 0 < α) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qj M] [Qo M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N : d9 g), N.epsilon ≤ oB →
      ∀ (N' : d9 g), N'.center ∈ N.carrier → |N'.scale / N.scale - 1| < α := by
  have hp : ContinuousAt (fun x : ℝ => x ^ (-1 / 2 : ℝ)) 1 :=
    Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
  obtain ⟨delta, hdelta, aoK⟩ := Metric.continuousAt_iff.mp hp α hα
  obtain ⟨oB, hpos, hcap, hscalar⟩ :=
    jBG.{u} hdelta
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N hepsilon N' hcenter
  have h := hscalar N hepsilon N'.center hcenter
  rw [← N'.jBM N.connection] at h
  have lZ := aoK (show dist
      (N.scale ^ 2 * N'.connection.aF N'.center) 1 < delta by
    simpa only [Real.dist_eq] using h)
  have jg : (N.scale ^ 2 : ℝ) ^ (-1 / 2 : ℝ) = N.scale⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul N.iO.le]
    norm_num [Real.rpow_neg_one]
  rw [Real.mul_rpow (sq_nonneg N.scale) N'.aiy.le,
    jg, ← N'.aye, Real.one_rpow] at lZ
  simpa only [Real.dist_eq, div_eq_mul_inv, mul_comm N'.scale] using lZ
theorem b1i {α : ℝ} (hα : 0 < α) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qj M] [Qo M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB →
      (N.carrier ∩ N'.carrier).Nonempty →
      |(N'.scale / N.scale) ^ 2 - 1| < α ∧ |N'.scale / N.scale - 1| < α := by
  let delta : ℝ := min (1 / 2) (α / 4)
  have hdelta : 0 < delta := lt_min (by norm_num) (by positivity)
  have a8Z : delta ≤ 1 / 2 := min_le_left _ _
  have eNK : 4 * delta ≤ α := by linarith [min_le_right (1 / 2 : ℝ) (α / 4)]
  obtain ⟨oB, hpos, hcap, hscalar⟩ :=
    jBG.{u} hdelta
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' hinter
  obtain ⟨x, hx, hx'⟩ := hinter
  have hR : N'.connection.aF x = N.connection.aF x := by
    unfold aO.aF aO.e4
    simp_rw [N'.connection.eO5 N.connection x]
  let a := N.scale ^ 2 * N.connection.aF x
  let b := N'.scale ^ 2 * N.connection.aF x
  let t := N'.scale / N.scale
  have ha : |a - 1| < delta := hscalar N hN x hx
  have hb : |b - 1| < delta := by
    simpa only [b, hR] using hscalar N' hN' x hx'
  have dbb : 1 / 2 < a := by linarith [(abs_lt.mp ha).1]
  have dBJ : 0 < a := by linarith
  have ht : 0 < t := div_pos N'.iO N.iO
  have hba : b - a = a * (t ^ 2 - 1) := by
    dsimp [a, b, t]
    field_simp [N.iO.ne']
  have hab : |b - a| < 2 * delta := by
    have adp : |b - a| ≤ |b - 1| + |a - 1| := by
      simpa only [abs_sub_comm 1 a] using abs_sub_le b 1 a
    linarith
  rw [hba, abs_mul, abs_of_pos dBJ] at hab
  have hsq : |t ^ 2 - 1| < 4 * delta := by
    nlinarith [abs_nonneg (t ^ 2 - 1)]
  have xg : |t ^ 2 - 1| = |t - 1| * (t + 1) := by
    rw [show t ^ 2 - 1 = (t - 1) * (t + 1) by ring, abs_mul,
      abs_of_pos (show 0 < t + 1 by linarith)]
  have hroot : |t - 1| ≤ |t ^ 2 - 1| := by
    rw [xg]
    nlinarith [abs_nonneg (t - 1)]
  exact ⟨hsq.trans_le eNK, hroot.trans_lt (hsq.trans_le eNK)⟩
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aaz
theorem vb4 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [Qj M] [Qo M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
      ∀ a b : ℝ, epsilon⁻¹ / 2 < a → a ≤ b → b < epsilon⁻¹ →
        LocallyFinite (fun i : {i : ℤ // i ∈ C.shape.active} =>
          (C.b9 i.1).cO '' (univ ×ˢ Icc a b)) := by
  obtain ⟨oB, he0, cgi, adh⟩ :=
    d9.jBG.{u} (α := 1 / 2) (by norm_num)
  refine ⟨oB, he0, cgi, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C he hsep a b ha hab hb
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Bundle.RiemannianBundle (Qe (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qe (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  obtain ⟨i₀, hi₀⟩ := C.aBj
  have aqp : 0 < epsilon := C.aaX i₀ hi₀ ▸ (C.b9 i₀).epsilon_pos
  let L := epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr aqp
  have hroot : 0 < Real.sqrt (1 - epsilon) := Real.sqrt_pos.mpr (by linarith [he.trans cgi])
  have haL : a ∈ Ioo (L / 2) L := ⟨ha, hab.trans_lt hb⟩
  have aAb {i j k : ℤ} (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hik : i ≤ k) (hkj : k ≤ j) : k ∈ C.shape.active := by
    cases hs : C.shape <;>
      simp only [hs, ae6.active, mem_Icc, mem_Ici, mem_Iic, mem_univ] at * <;> omega
  let Kc : ℤ → Set M := fun i => connectedComponent (C.b9 i).center
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun v : aZ => (C.b9 i).cO (v, t))
  let A : ℤ → ℝ → Set M := fun i t => connectedComponentIn (S i t)ᶜ
    ((C.b9 i).cO
      (((C.b9 i).dD (C.b9 i).center).1, (t - L) / 2))
  obtain ⟨H, _, hH, hK, _, ahw, horder⟩ := C.fgI hsep
  change ∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, Kc i = Kc j at hK
  have hA (i : ℤ) (hi : i ∈ C.shape.active) :
      A i a = Kc i ∩ (H i) ⁻¹' Iio a :=
    (ahw i hi a ⟨by linarith [haL.1], haL.2⟩).1
  let Z : ℤ → Set M := fun i => (C.b9 i).cO '' (univ ×ˢ Icc a b)
  have abC {i : ℤ} (hi : i ∈ C.shape.active) {z : M} (hz : z ∈ Z i) :
      z ∈ (C.b9 i).carrier ∧ a ≤ H i z ∧ H i z ≤ b := by
    obtain ⟨⟨v, t⟩, hvt, rfl⟩ := hz
    have ht : t ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ := by
      rw [C.aaX i hi]
      constructor <;> linarith [hvt.2.1, hvt.2.2]
    have hc := (C.b9 i).acj (z := (v, t)) ⟨mem_univ _, ht⟩
    refine ⟨hc, ?_⟩
    rw [(hH i hi).2.1 _ hc, (C.b9 i).aon _ ht]
    exact hvt.2
  have o8 {i j : ℤ} (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hij : i < j) {p q : M} (hp : p ∈ Z i) (hq : q ∈ Z j) :
      i + 1 ∈ C.shape.active ∧ p ∈ (C.b9 (i + 1)).carrier ∧
      ENNReal.ofReal ((C.b9 (i + 1)).scale * Real.sqrt (1 - epsilon) *
        (a - L / 2)) ≤ g.edist p q := by
    have hn : i + 1 ∈ C.shape.active := aAb hi hj (by omega) (by omega)
    obtain ⟨hpc, hpa, hpb⟩ := abC hi hp
    obtain ⟨hqc, hqa, _⟩ := abC hj hq
    have vck : p ∈ (C.b9 i).region (L / 2) L := by
      refine ⟨hpc, ?_⟩
      rw [← (hH i hi).2.1 _ hpc]
      exact ⟨ha.trans_le hpa, hpb.trans_lt hb⟩
    have hpn := (C.aBY i hi hn).1 vck
    have hpnH : H (i + 1) p < L / 2 := by
      rw [(hH (i + 1) hn).2.1 _ hpn]
      exact (C.aGi i hi hn ⟨hpc, hpn⟩).2.2.2
    have hqnH : a ≤ H (i + 1) q := by
      by_cases heq : i + 1 = j
      · simpa only [heq] using hqa
      · by_contra hnot
        have hqK : q ∈ Kc (i + 1) := by
          have fLK : q ∈ Kc j := (C.b9 j).a86 hqc
          exact hK j hj (i + 1) hn ▸ fLK
        have hqA : q ∈ A (i + 1) a := (hA (i + 1) hn).symm ▸ ⟨hqK, lt_of_not_ge hnot⟩
        have oQ9 := (horder (i + 1) hn j hj (by omega) a haL a haL).1
          (subset_closure hqA)
        change q ∈ A j a at oQ9
        exact (not_lt_of_ge hqa) (show H j q < a from ((hA j hj) ▸ oQ9).2)
    have hdiff : a - L / 2 ≤ |H (i + 1) p - H (i + 1) q| := by
      rw [abs_sub_comm]
      linarith [le_abs_self (H (i + 1) q - H (i + 1) p)]
    refine ⟨hn, hpn, (ENNReal.ofReal_le_ofReal ?_).trans ((hH (i + 1) hn).2.2.2 p q)⟩
    exact mul_le_mul_of_nonneg_left hdiff
      (mul_nonneg (C.b9 (i + 1)).iO.le hroot.le)
  intro x
  let D := (C.b9 i₀).connection
  have hscalar (N : d9 g) (z : M) :
      N.connection.aF z = D.aF z := by
    unfold aO.aF aO.e4
    simp_rw [N.connection.eO5 D z]
  let K := |D.aF x| + 1
  have hKpos : 0 < K := by dsimp only [K]; positivity
  let rho := Real.sqrt (1 / (2 * K))
  have jD : 0 < rho := Real.sqrt_pos.mpr (by positivity)
  have ePk : rho ^ 2 = 1 / (2 * K) := Real.sq_sqrt (by positivity)
  have bS6 : rho ^ 2 * K = 1 / 2 := by
    rw [ePk]
    field_simp
  have jg {i : ℤ} (hi : i ∈ C.shape.active) {z : M}
      (hz : z ∈ (C.b9 i).carrier) (hzK : D.aF z < K) :
      rho ≤ (C.b9 i).scale := by
    have h := adh (C.b9 i) (by rw [C.aaX i hi]; exact he) z hz
    rw [hscalar] at h
    have jG : (1 : ℝ) / 2 < (C.b9 i).scale ^ 2 * D.aF z := by
      linarith [(abs_lt.mp h).1]
    have j4 := mul_lt_mul_of_pos_left hzK (sq_pos_of_pos (C.b9 i).iO)
    by_contra hn
    have hsq : (C.b9 i).scale ^ 2 < rho ^ 2 :=
      (sq_lt_sq₀ (C.b9 i).iO.le jD.le).mpr (lt_of_not_ge hn)
    have hprod := mul_lt_mul_of_pos_right hsq hKpos
    rw [bS6] at hprod
    linarith
  let d := rho * Real.sqrt (1 - epsilon) * (a - L / 2)
  have hd : 0 < d := mul_pos (mul_pos jD hroot) (sub_pos.mpr ha)
  let V := {z | D.aF z < K} ∩ {z | g.edist z x < ENNReal.ofReal (d / 3)}
  have hV : IsOpen V :=
    (isOpen_lt D.ayr continuous_const).inter
      (isOpen_lt (continuous_id.edist continuous_const) continuous_const)
  have hxV : x ∈ V := by
    refine ⟨?_, ?_⟩
    · change D.aF x < |D.aF x| + 1
      linarith [le_abs_self (D.aF x)]
    · change edist x x < ENNReal.ofReal (d / 3)
      simpa only [edist_self] using ENNReal.ofReal_pos.mpr (div_pos hd (by norm_num))
  have b0i {i j : ℤ} (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hij : i < j) {p q : M} (hp : p ∈ Z i) (hpV : p ∈ V)
      (hq : q ∈ Z j) (hqV : q ∈ V) : False := by
    obtain ⟨hn, hpn, hdist⟩ := o8 hi hj hij hp hq
    have ePv := jg hn hpn hpV.1
    have vcl : ENNReal.ofReal d ≤ g.edist p q := by
      apply (ENNReal.ofReal_le_ofReal ?_).trans hdist
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ePv hroot.le) (sub_nonneg.mpr ha.le)
    have vcm : g.edist p q < ENNReal.ofReal d := by
      calc
        g.edist p q ≤ g.edist p x + g.edist x q := edist_triangle p x q
        _ < ENNReal.ofReal (d / 3) + ENNReal.ofReal (d / 3) :=
          ENNReal.add_lt_add hpV.2 (by
            change edist x q < _
            rw [edist_comm]
            exact hqV.2)
        _ < ENNReal.ofReal d := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact (ENNReal.ofReal_lt_ofReal_iff hd).mpr (by linarith)
    exact not_lt_of_ge vcl vcm
  refine ⟨V, hV.mem_nhds hxV, Set.Subsingleton.finite ?_⟩
  intro i hi j hj
  obtain ⟨p, hp, hpV⟩ := hi
  obtain ⟨q, hq, hqV⟩ := hj
  apply Subtype.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact b0i i.2 j.2 hij hp hpV hq hqV
  · exact b0i j.2 i.2 hji hq hqV hp hpV
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
variable {F : uO.{u}}
  {C : l5.{u}} {a q : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
  (hI : (Proofs.M12.ap5 a q e.iO J).domain ⊆ F.interval)
structure btv where
  geometry : Proofs.M12.boH F
  metric : aPa
    (Proofs.M12.clZ geometry.realization e hI)
  ordinary : aZN geometry.wC
    (Proofs.M12.clZ geometry.realization e hI) metric
  rescaling : bIN ordinary.flow q e.iO a
theorem gys :
    Nonempty (btv e hI) := by
  obtain ⟨G, K, ⟨W⟩⟩ := vhC e hI
  obtain ⟨P⟩ := M13.fNN _ W.flow q e.iO a
  exact ⟨{
    geometry := G
    metric := K
    ordinary := W
    rescaling := P
  }⟩
noncomputable def gyv
    (s : (alD q e.iO a
      (Proofs.M12.ap5 a q e.iO J)).domain) : J.domain :=
  Proofs.M12.bCH a q e.iO J
    ⟨am6 q a s.val,
      (a4i q e.iO a
        (Proofs.M12.ap5 a q e.iO J) s.val).1 s.property⟩
@[simp] theorem oSB
    (s : (alD q e.iO a
      (Proofs.M12.ap5 a q e.iO J)).domain) :
    (gyv e s).val = s.val := by
  unfold gyv
  dsimp [Proofs.M12.bCH]
  exact cgv q e.iO a s.val
theorem oSA
    (H : btv e hI)
    (s : (alD q e.iO a
      (Proofs.M12.ap5 a q e.iO J)).domain)
    (x : U) (v w : Qe (𝓡 3) x) :
    (H.rescaling.flow.metric s.val).inner x v w =
      e.abL (gyv e s).val (gyv e s).property x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w) := by
  let K := Proofs.M12.ap5 a q e.iO J
  let t : K.domain :=
    ⟨am6 q a s.val,
      (a4i q e.iO a K s.val).1 s.property⟩
  let sJ : J.domain := gyv e s
  have hsJ : sJ.val = s.val := oSB e s
  have ht : t.val = a + sJ.val / q := by
    calc
      t.val = am6 q a s.val := rfl
      _ = a + s.val / q := by rfl
      _ = a + sJ.val / q := by rw [hsJ]
  calc
    (H.rescaling.flow.metric s.val).inner x v w =
        q * (H.ordinary.flow.metric (am6 q a s.val)).inner x v w :=
      H.rescaling.ahN s.val x v w
    _ = q * (H.metric.metric (am6 q a s.val)).inner x v w := by
      rw [H.ordinary.ahN]
    _ = q * (H.metric.metric t.val).inner x v w := by rfl
    _ = q * (e.abL sJ.val sJ.property x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w) / q) := by
      rw [ht]
      rw [Proofs.M12.eO4 H.geometry.realization e hI H.metric sJ
        (H.geometry.ag2 (a + sJ.val / q)) x v w]
    _ = e.abL sJ.val sJ.property x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w) := by
      field_simp [ne_of_gt e.iO]
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem fPZ {x y : G.Point} (h : x = y)
    {v : G.Horizontal x} {w : G.Horizontal y} (hv : HEq v w) :
    G.e9.q8.inner x v v = G.e9.q8.inner y w w := by
  cases h
  cases hv
  rfl
theorem vG4
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {Z : G.Horizontal x} {S r : ℝ} (hS : 0 < S)
    (akt : (Z, S) ∈ aXj G T x) (hr : r ∈ Icc 0 S) :
    doF G T x Z r =
      ∫ t in 0..r, a4q G (aNV G T x Z) (Icc 0 S) t := by
  let P := gAn ⟨hS, (doE hS).mp akt⟩
  have hC : nU 0 (S ^ 2) = Icc 0 S := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hS.le]
  have heq : EqOn (aNV G T x Z) P.adZ.curve (Icc 0 S) := by
    simpa only [hC] using doD jo j5 P
  rw [lwI jo j5 P
    (by simpa only [Real.sqrt_sq hS.le] using hr)]
  apply intervalIntegral.integral_congr_Ioo_of_le hr.1
  intro t ht
  have htC : t ∈ Icc 0 S := ⟨ht.1.le, ht.2.le.trans hr.2⟩
  have hv := d9d (G := G) heq htC
  rw [fQr P.adZ
    (by rw [hC]) htC (uniqueDiffOn_Icc hS t htC)] at hv
  have hinner := fPZ (heq htC) hv
  unfold bI0 a4q
  rw [hinner, heq htC]
theorem vG5
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {U : Set (G.Horizontal x)} {S : ℝ} (hU : IsOpen U) (hS : 0 < S)
    (akt : U ×ˢ Icc 0 S ⊆ aXj G T x)
    (hsm : et6 G (aNV G T x) (U ×ˢ Icc 0 S)) :
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    ContMDiffOn ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
      (fun z => doF G T x z.1 z.2) (U ×ˢ Icc 0 S) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let : FiniteDimensional ℝ (G.Horizontal x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n)) G.Horizontal x
  have hγ₀ : ContMDiffOn ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun z : G.Horizontal x × ℝ => aNV G T x z.1 z.2) (U ×ˢ Icc 0 S) := hsm
  have hγ : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, G.Horizontal x))) (gI n) ∞
      (fun z : ℝ × G.Horizontal x => aNV G T x z.2 z.1) (Icc 0 S ×ˢ U) :=
    hγ₀.comp (contMDiff_snd.prodMk contMDiff_fst).contMDiffOn (fun _ hz => ⟨hz.2, hz.1⟩)
  have hd := ijg j5 (uniqueDiffOn_Icc hS) hU hγ
  have hp := jE2 hS hU _ hd
  have ha : ContDiffOn ℝ ∞ (fun z : G.Horizontal x × ℝ => doF G T x z.1 z.2)
      (U ×ˢ Icc 0 S) := by
    apply hp.congr
    intro z hz
    exact vG4 jo j5 hS
      (akt ⟨hz.1, hS.le, le_rfl⟩) hz.2
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact ha.contMDiffOn
theorem vG6
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) :
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    ContMDiffOn ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
      (fun z => doF G T x z.1 z.2)
      (aXj G T x ∩ {z | 0 < z.2}) := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  rintro ⟨Z, s⟩ ⟨akt, hpos⟩
  obtain ⟨S, hsS, U, hU, hZU, iJ, ajU, hsm⟩ :=
    lwV jo j5 hbase hpos akt
  exact ((vG5 jo j5 hU (hpos.trans_le hsS) ajU hsm)
    (Z, s) ⟨hZU, hpos.le, hsS⟩).mono_of_mem_nhdsWithin
      (nhdsWithin_mono (Z, s) (fun _ hz => fQB hbase hz.1) iJ)
theorem ih8
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) :
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    ContMDiffOn ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
      (fun z => E.action z.1 z.2) (E.domain ∩ {z | 0 < z.2}) := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have h := vG6 jo j5 E.a0H
  rw [← jGa E] at h
  exact h.congr (fun _ hz => o0H jo j5 E hz.1 hz.2)
end PoincareMT.k6
end
section
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.bY
theorem wuQ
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
      (((F.aCg (Q k) (hQ k) t₀ ht₀).metric 0).edist p (q j k)).toReal)
    (hbounded : ∀ j, ∃ A : ℝ, ∀ k,
      (((F.aCg (Q k) (hQ k) t₀ ht₀).metric 0).edist p (q j k)).toReal ≤ A) :
    ∃ S : ℝ, 0 < S ∧ S < 1 / 8 ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ Φ : ℕ → ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      let G := fun k => F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀
      (∀ k j, (Φ k j).source = Metric.ball 0 S ∧
        (Φ k j).target = ((G k).metric 0).ball (q j (σ k)) S ∧ Φ k j 0 = q j (σ k) ∧
        ∀ x ∈ Metric.ball 0 S,
          ((G k).metric 0).edist (q j (σ k)) (Φ k j x) = ENNReal.ofReal ‖x‖) ∧
      ∃ (g : ℕ → RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (D : ∀ j, aO (g j)) (r : ℝ), ∃ hr : 0 < r,
        2 * r < S / 4 ∧
        (∀ k j, ∀ x ∈ Metric.closedBall 0 (2 * r), ∀ v,
          (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ((G k).metric 0).c7 (Φ k j) x v v ∧
          ((G k).metric 0).c7 (Φ k j) x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) ∧
        (∀ j v w, (g j).inner 0 v w = inner ℝ v w) ∧
        (∀ j (x v : EuclideanSpace ℝ (Fin n)), ‖v‖ / 2 ≤ (g j).cV x v ∧
          (g j).cV x v ≤ 3 * ‖v‖ / 2) ∧
        (∀ j x v, (g j).inner x x v = inner ℝ x v) ∧
        (∀ j m C, IsCompact C → C ⊆ Metric.closedBall 0 r → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m (((G k).metric 0).c7 (Φ k j)))
          (iteratedFDeriv ℝ m (g j).jd) atTop C) ∧
        (∀ j x, x ∈ Metric.closedBall 0 r → (D j).iQ x = 0) ∧
        (∀ j, TendstoUniformlyOn
          (fun k (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
            (((G k).metric 0).edist (Φ k j z.1) (Φ k j z.2)).toReal)
          (fun z => ((g j).edist z.1 z.2).toReal) atTop
          (Metric.closedBall 0 (r / 20) ×ˢ Metric.closedBall 0 (r / 20))) ∧
        (∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ ρ < S / 2 ∧ ∀ j m,
          TendstoUniformlyOn
            (fun k (z : ℝ × EuclideanSpace ℝ (Fin n)) => iteratedFDeriv ℝ m
              (((G k).metric z.1).c7 (Φ k j)) z.2)
            (fun z => iteratedFDeriv ℝ m (g j).jd z.2) atTop
            (Icc (-1) 0 ×ˢ Metric.closedBall 0 ρ)) ∧
        let X := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 20)
        letI : Nonempty X := ⟨⟨0, Metric.mem_ball_self (by positivity)⟩⟩
        ∃ d : ℕ → ℕ → C(X × X, ℝ),
          (∀ i j, TendstoLocallyUniformly
            (fun k (z : X × X) => (((G k).metric 0).edist (Φ k i z.1) (Φ k j z.2)).toReal)
            (d i j) atTop) ∧
          (∀ i (x y : X), d i i (x, y) = ((g i).edist x y).toReal) ∧
          ∃ T : ℕ → ℕ → OpenPartialHomeomorph X X,
            (∀ i j (x y : X), x ∈ (T i j).source ∧ T i j x = y ↔ d i j (x, y) = 0) ∧
            (∀ i, (T i i).source = univ) ∧ (∀ i x, T i i x = x) ∧
            (∀ i j l x, x ∈ (T i j).source → T i j x ∈ (T j l).source →
              x ∈ (T i l).source ∧ T j l (T i j x) = T i l x) ∧
            (∀ i j, IsClosed {z : X × X | z.1 ∈ (T i j).source ∧ T i j z.1 = z.2}) ∧
            (∀ i j x, x ∈ (T i j).source →
              Tendsto (fun k => Function.invFun (fun z : X => Φ k j z) (Φ k i x))
                atTop (𝓝 (T i j x))) ∧
            ∀ i j (x y : X), x ∈ (T i j).source → y ∈ (T i j).source →
              ((g i).edist x y).toReal = ((g j).edist (T i j x) (T i j y)).toReal := by
  obtain ⟨S, hS, hSr, σ, hσ, L₀, Φ, kq, abp, g, D, r, hr, hrS,
    aBS, hnorm, ahv, afr, abY, qO, hflat, hdist⟩ :=
    F.wuR
      hC hcomplete yZ hK hbound
      hκ ark hn t₀ ht₀ p hzero Q hQ hQzero q hcenter
  let G := fun k => F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀
  have hcoeff (j : ℕ) : TendstoUniformlyOn
      (fun k => ((G k).metric 0).c7 (Φ k j))
      (g j).jd atTop (Metric.closedBall 0 r) := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn
          (qO j 0 _ (isCompact_closedBall _ _) Subset.rfl)
  obtain ⟨ρ, hρ, hρr, hρS, aEm⟩ :=
    F.wuS hC hcomplete yZ hK hbound
      t₀ ht₀ p hzero (Q ∘ σ) (fun k => hQ (σ k)) (hQzero.comp hσ.tendsto_atTop)
      (fun j k => q j (σ k)) (fun j k => hcenter j (σ k)) hS hSr L₀ Φ
      (fun k j => (abp k j).1) (fun k j => (abp k j).2.2.1)
      (fun k j => (abp k j).2.2.2.1) (fun k j => (abp k j).2.2.2.2.1)
      (fun k j => (abp k j).2.2.2.2.2.1) (fun k j => (abp k j).2.2.2.2.2.2)
      g hr (fun j x hx => (hcoeff j).tendsto_at (Metric.ball_subset_closedBall hx))
  have hpair (i j : ℕ) : ∃ A : ℝ, ∀ k,
      (((G k).metric 0).edist (q i (σ k)) (q j (σ k))).toReal ≤ A := by
    obtain ⟨A, hA⟩ := hbounded i
    obtain ⟨B, hB⟩ := hbounded j
    refine ⟨A + B, ?_⟩
    intro k
    let := ((G k).metric 0).toMetricSpace
    have ht := dist_triangle (q i (σ k)) p (q j (σ k))
    rw [dist_comm (q i (σ k)) p] at ht
    exact ht.trans (add_le_add (hA (σ k)) (hB (σ k)))
  obtain ⟨τ, hτ, d, hd, T, c9z, lIG, hself, lIH, hclosed, aNA⟩ :=
    RiemannianMetric.wuN (M := fun _ => M)
      (fun k => (G k).metric 0) (fun k j => q j (σ k)) Φ
      (by positivity : 0 < r / 20) (by linarith : 3 * (r / 20) ≤ S)
      (fun k j => (abp k j).1) (fun k j => (abp k j).2.1)
      (fun k j => (abp k j).2.2.2.2.2.2)
      (fun k j x hx v => aBS k j x
        (Metric.ball_subset_closedBall ((Metric.ball_subset_ball
          (by linarith : 3 * (r / 20) ≤ 2 * r)) hx)) v) hpair
  let X := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 20)
  have pkK (j : ℕ) : TendstoUniformlyOn
      (fun k (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
        (((G (τ k)).metric 0).edist (Φ (τ k) j z.1) (Φ (τ k) j z.2)).toReal)
      (fun z => ((g j).edist z.1 z.2).toReal) atTop
      (Metric.closedBall 0 (r / 20) ×ˢ Metric.closedBall 0 (r / 20)) := by
    intro V hV
    exact hτ.tendsto_atTop.eventually (hdist j V hV)
  have mD (i j : ℕ) (x y : X) : Tendsto
      (fun k => (((G (τ k)).metric 0).edist (Φ (τ k) i x) (Φ (τ k) j y)).toReal)
      atTop (𝓝 (d i j (x, y))) :=
    (hd i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  have hdiagonal (i : ℕ) (x y : X) : d i i (x, y) = ((g i).edist x y).toReal := by
    have hxy : ((x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))) ∈
        Metric.closedBall 0 (r / 20) ×ˢ Metric.closedBall 0 (r / 20) :=
      ⟨Metric.ball_subset_closedBall x.property, Metric.ball_subset_closedBall y.property⟩
    exact tendsto_nhds_unique (mD i i x y) ((pkK i).tendsto_at hxy)
  have hsymm (i j : ℕ) (x y : X) : d i j (x, y) = d j i (y, x) := by
    apply tendsto_nhds_unique (mD i j x y)
    apply (mD j i y x).congr
    intro k
    let := ((G (τ k)).metric 0).toMetricSpace
    exact dist_comm (Φ (τ k) j y) (Φ (τ k) i x)
  have aCV (i j : ℕ) (x y a b : X) :
      d i i (x, y) ≤ d i j (x, a) + d j j (a, b) + d i j (y, b) := by
    apply le_of_tendsto_of_tendsto (mD i i x y)
      (((mD i j x a).add (mD j j a b)).add (mD i j y b))
    exact Filter.Eventually.of_forall fun k => by
      let := ((G (τ k)).metric 0).toMetricSpace
      have h := dist_triangle4 (Φ (τ k) i x) (Φ (τ k) j a)
        (Φ (τ k) j b) (Φ (τ k) i y)
      rwa [dist_comm (Φ (τ k) j b) (Φ (τ k) i y)] at h
  have d7 (i j : ℕ) (x y : X) (hx : x ∈ (T i j).source)
      (hy : y ∈ (T i j).source) :
      ((g i).edist x y).toReal = ((g j).edist (T i j x) (T i j y)).toReal := by
    have amE := (c9z i j x (T i j x)).mp ⟨hx, rfl⟩
    have hyzero := (c9z i j y (T i j y)).mp ⟨hy, rfl⟩
    have hf := aCV i j x y (T i j x) (T i j y)
    have hb := aCV j i (T i j x) (T i j y) x y
    rw [← hsymm i j x (T i j x), ← hsymm i j y (T i j y)] at hb
    rw [amE, hyzero, zero_add, add_zero, hdiagonal, hdiagonal] at hf hb
    exact le_antisymm hf hb
  refine ⟨S, hS, hSr, σ ∘ τ, hσ.comp hτ, (fun k => Φ (τ k)), ?_,
    g, D, r, hr, hrS, (fun k => aBS (τ k)), hnorm, ahv, afr, ?_, hflat,
    pkK, ⟨ρ, hρ, hρr, hρS, fun j m =>
      (aEm j m).seq_tendstoUniformlyOn τ hτ.tendsto_atTop⟩,
    d, hd, hdiagonal, T, c9z, lIG, hself, lIH, hclosed,
    aNA, d7⟩
  · intro k j
    exact ⟨(abp (τ k) j).1, (abp (τ k) j).2.1,
      (abp (τ k) j).2.2.1, (abp (τ k) j).2.2.2.2.2.2⟩
  · intro j m C a1D bqH V hV
    exact hτ.tendsto_atTop.eventually (qO j m C a1D bqH V hV)
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace PoincareMT.RiemannianMetric
theorem wuY
    {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (D : aO g) (U : Opens (Qa ℝ (Fin n)))
    (f : Qa ℝ (Fin n) → ℝ) {ρ : ℝ}
    (hU : (U : Set (Qa ℝ (Fin n))) ⊆ Metric.ball 0 ρ)
    {C : ℝ≥0} (zO : LipschitzOnWith C f (Metric.closedBall 0 ρ))
    (afR : ∀ (γ : ℝ → Qa ℝ (Fin n)) (ε : ℝ), 0 < ε →
      g.og γ (Ioo (-ε) (1 + ε)) → MapsTo γ (Icc (0 : ℝ) 1) U →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1)) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
          (g.edist (γ 0) (γ 1)).toReal ^ 2 / 2) :
    ∀ x ∈ U, Qr (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x ∧
      ∀ v w : Qa ℝ (Fin n), D.k8 f x v w = g.inner x v w := by
  let e : U → Qa ℝ (Fin n) := Subtype.val
  have he : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e :=
    Poincare.auM (𝓡 n) U
  let gU := g.atF e he
  let DU : aO gU := gU.abj
  have hid (x : U) : mfderiv (𝓡 n) (𝓡 n) e x =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) :=
    Poincare.Geometry.Manifold.ahV.a6g U x
  have d7 (x : U) (v w : Qa ℝ (Fin n)) :
      gU.inner x v w = g.inner (x : Qa ℝ (Fin n)) v w := by
    change g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
      (mfderiv (𝓡 n) (𝓡 n) e x w) = _
    rw [hid]
    rfl
  have pkN : ∀ (γ : ℝ → U) (ε : ℝ), 0 < ε →
      gU.og γ (Ioo (-ε) (1 + ε)) → ∀ t ∈ Icc (0 : ℝ) 1,
      f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
        gU.cV (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) ^ 2 / 2 := by
    intro γ ε hε hγ t ht
    have hγE := hγ.pi3 d7 isOpen_Ioo
    have hh := g.pi5 f U afR hε hγE
      (fun s _ => (γ s).property) t ht
    have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
    have hs := pi4 d7
      ((hγ.contMDiffAt h0).mdifferentiableAt one_ne_zero)
    rw [← hs] at hh
    exact hh
  have hfU : Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x : U => f x) :=
    gU.jBt (fun x : U => f x)
      (Poincare.air.alU.pi6
        U hU f zO) pkN
  intro x hx
  let y : U := ⟨x, hx⟩
  let c := extChartAt (𝓡 n) y
  have hcx : x ∈ c.target := mem_extChartAt_target y
  have hc : Qr (𝓡 n) (𝓡 n) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) y hcx).contMDiffAt
      (extChartAt_target_mem_nhds' hcx)
  have hlocal : (fun z => f (c.symm z : Qa ℝ (Fin n))) =ᶠ[𝓝 x] f := by
    filter_upwards [extChartAt_target_mem_nhds' hcx] with z hz
    exact congrArg f (c.right_inv hz)
  have hf : Qr (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x :=
    ((hfU (c.symm x)).comp x hc).congr_of_eventuallyEq hlocal.symm
  refine ⟨hf, ?_⟩
  intro v w
  have hh := DU.cx3 D (he.contMDiff y)
    (Eventually.of_forall (fun z => by
      rw [hid z]
      exact ⟨ContinuousLinearEquiv.refl ℝ (Qa ℝ (Fin n)), rfl⟩))
    (Eventually.of_forall (fun _ _ _ => rfl)) hf v w
  rw [hid] at hh
  change DU.k8 (fun z : U => f z) y v w = D.k8 f x v w at hh
  rw [← hh, DU.pjh hfU pkN, d7]
theorem wuJ
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qi M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (Dg : aO g)
    (hc : mC g) (hsec : Dg.ahW) (p : M)
    (h : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO h)
    (q : ℕ → M) (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
    (hQzero : Tendsto Q atTop (𝓝 0))
    (Φ : ℕ → Qm (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {S : ℝ} (hS : 0 < S)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (htarget : ∀ k, (Φ k).target = (ac3 g (Q k) (hQ k)).ball (q k) S)
    (ads : ∀ k x, x ∈ Metric.ball 0 S →
      (ac3 g (Q k) (hQ k)).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V) (aNU : 0 ∈ V)
    (hconv : ∀ K : Set (Qa ℝ (Fin n)), Qf K → K ⊆ V →
      Qk (fun k => (ac3 g (Q k) (hQ k)).c7 (Φ k))
        h.jd atTop K)
    (f : Qa ℝ (Fin n) → ℝ) (hfzero : 0 < f 0)
    {ρ : ℝ} (hVρ : V ⊆ Metric.ball 0 ρ)
    {C : ℝ≥0} (zO : LipschitzOnWith C f (Metric.closedBall 0 ρ))
    (aoS : Qk
      (fun k x => ((ac3 g (Q k) (hQ k)).edist p (Φ k x)).toReal ^ 2 / 2)
      f atTop V) :
    ∃ U : Set (Qa ℝ (Fin n)), IsOpen U ∧ 0 ∈ U ∧ U ⊆ V ∧
      ∀ x ∈ U, 0 < f x ∧ Qr (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x ∧
        (∀ v w : Qa ℝ (Fin n), D.k8 f x v w = h.inner x v w) ∧
        h.inner x (D.gradient f x) (D.gradient f x) = 2 * f x := by
  have jg : Tendsto (fun k => Real.sqrt (Q k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hQzero
  obtain ⟨W, hWo, aTp, hWV, _, wuZ⟩ :=
    g.piM hc p
      (fun a b ha hb α β hα0 hβ0 fkF dTy =>
        g.evA Dg hc hsec ha hb hα0 hβ0 fkF dTy)
      h q Q hQ jg Φ hS hsource htarget ads hV aNU hconv f hfzero aoS
  let dDJ : Opens (Qa ℝ (Fin n)) := ⟨W, hWo⟩
  have afR : ∀ (γ : ℝ → Qa ℝ (Fin n)) (ε : ℝ), 0 < ε →
      h.og γ (Ioo (-ε) (1 + ε)) → MapsTo γ (Icc (0 : ℝ) 1) dDJ →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        h.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * h.edist (γ 0) (γ 1)) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
          (h.edist (γ 0) (γ 1)).toReal ^ 2 / 2 := by
    intro γ ε hε hγ hγW hmin t ht
    apply wuZ (γ 0) (hγW (by simp)) (γ t) (hγW ht) (γ 1) (hγW (by simp)) t ht
    · rw [hmin 0 (by simp) t ht, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), zero_sub, abs_neg, abs_of_nonneg ht.1]
    · rw [hmin t ht 1 (by simp), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonpos (by linarith [ht.2]), neg_sub]
  have l7 := h.wuY D dDJ f
    (hWV.trans hVρ) zO afR
  obtain ⟨U, hUo, aO7, hUW, pkO⟩ :=
    wqU
      (fun k => ac3 g (Q k) (hQ k))
      (fun k => cj3 g (Q k) (hQ k) hc)
      h D p q Φ hS hsource htarget ads hWo aTp
      (fun K hK hKW => hconv K hK (hKW.trans hWV)) f hfzero
      (fun x hx => (l7 x hx).1) (aoS.mono hWV)
  refine ⟨U, hUo, aO7, hUW.trans hWV, ?_⟩
  intro x hx
  exact ⟨(pkO x hx).1, (l7 x (hUW hx)).1,
    (l7 x (hUW hx)).2, (pkO x hx).2⟩
end PoincareMT.RiemannianMetric
universe u
namespace PoincareMT.bY
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter Metric TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.bY
set_option maxHeartbeats 800000 in
theorem wpO
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [SecondCountableTopology M] [Qi M] [NoncompactSpace M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    [Qj M] [Qo M]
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
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C)
    (mK : ∀ a b : ℝ, 0 < a → 0 < b → ∀ α β : ℝ → M,
      α 0 = p → β 0 = p →
      (∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) a,
        (F.metric t₀).edist (α s) (α t) = ENNReal.ofReal |s - t|) →
      (∀ s ∈ Icc (0 : ℝ) b, ∀ t ∈ Icc (0 : ℝ) b,
        (F.metric t₀).edist (β s) (β t) = ENNReal.ofReal |s - t|) →
      ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) b,
        s ^ 2 + t ^ 2 - 2 * s * t *
          ((a ^ 2 + b ^ 2 - ((F.metric t₀).edist (α a) (β b)).toReal ^ 2) / (2 * a * b)) ≤
            ((F.metric t₀).edist (α s) (β t)).toReal ^ 2) : False := by
  obtain ⟨K₀, S, ρ, _hK₀, hS, hρ, hρS, σ, hσ, _L₀, Φ,
    _hcompleteG, _hoperatorG, _hcurvG, _hscalarG, abp,
    B, hB, qO, U, aO7, hU, dDI, wpQ, _hFlower,
    wpR, lAg, _hFnorm, _hFscalarLimit⟩ :=
    F.wpS hC hcomplete yZ hK hbound hκ
      ark hn t₀ ht₀ p q hQ hd hA bdI hratio avF
  let G := fun k => F.aCg
    ((F.connection t₀).aF (q (σ k))) (hQ (σ k)) t₀ ht₀
  obtain ⟨τ, hτ, C₀, f, zO, aoS, _hfzero, wpT, _hfnonneg, wpU⟩ :=
    F.wpV t₀ ht₀ p q hQ hA hratio
      σ hσ hρ (by linarith : ρ ≤ S) Φ
      (fun k => (abp k).1) (fun k => (abp k).2.2.1) B hB
      (fun k => (abp k).2.2.2.2.2.2) qO
  obtain ⟨ayB, _DLimit, V, aNU, hVU, _hVcoeff, d7, lqp⟩ :=
    wpW (fun k => G (τ k))
      (fun k => Φ (τ k)) U aO7 hU dDI B hB
      (fun x v w => wpQ 0 (by simp) x v w) wpU
  let jL5 : Opens (Qa ℝ (Fin n)) :=
    V ⊓ ⟨Metric.ball 0 (ρ / 2), isOpen_ball⟩
  have wpX : (0 : Qa ℝ (Fin n)) ∈ jL5 :=
    ⟨aNU, Metric.mem_ball_self (by positivity)⟩
  have lHz : jL5 ≤ V := inf_le_left
  have piL : (jL5 : Set (Qa ℝ (Fin n))) ⊆ Metric.ball 0 (ρ / 2) :=
    fun _ hx => hx.2
  let Q : ℕ → ℝ := fun k => (F.connection t₀).aF (q (σ (τ k)))
  have hQ' (k : ℕ) : 0 < Q k := hQ _
  have jL6 (k : ℕ) : (G (τ k)).metric 0 = ac3 (F.metric t₀) (Q k) (hQ' k) := by
    simp only [G, cm0, zero_div, add_zero, Q]
  have hQzero : Tendsto (fun k => Real.sqrt (Q k)) atTop (𝓝 0) := by
    have hz := (F.lHA t₀ p q hd hratio).sqrt
    simpa only [Real.sqrt_zero, Function.comp_def, Q] using
      hz.comp (hσ.comp hτ).tendsto_atTop
  obtain ⟨W, hWo, aTp, lHB, _hfposW, aro⟩ :=
    (F.metric t₀).piM
      (hcomplete t₀ ht₀) p mK ayB (fun k => q (σ (τ k))) Q hQ' hQzero
      (fun k => Φ (τ k)) hS (fun k => (abp (τ k)).1)
      (fun k => by rw [← jL6]; exact (abp (τ k)).2.1)
      (fun k x hx => by rw [← jL6]; exact (abp (τ k)).2.2.2.2.2.2 x hx)
      jL5.isOpen wpX
      (fun E hE hEV => by
        simpa only [← jL6] using lqp E hE (hEV.trans lHz))
      f wpT (by
        simpa only [← jL6] using aoS.mono
          (piL.trans ball_subset_closedBall))
  let dDJ : Opens (Qa ℝ (Fin n)) := ⟨W, hWo⟩
  have wpY : dDJ ≤ U := fun x hx => hVU (lHz (lHB hx))
  apply dDI.wpZ hC wpR ayB dDJ
    wpY (fun x hx v w => d7 x (lHz (lHB hx)) v w) f
    (lHB.trans piL) zO _ ⟨0, aO7⟩ aTp lAg
  intro γ ε hε hγ hγW hmin t ht
  apply aro (γ 0) (hγW (by simp)) (γ t) (hγW ht) (γ 1) (hγW (by simp)) t ht
  · rw [hmin 0 (by simp) t ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      zero_sub, abs_neg, abs_of_nonneg ht.1]
  · rw [hmin t ht 1 (by simp), ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonpos (sub_nonpos.mpr ht.2)]
    ring
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] aK7 aK8 aK9
set_option maxHeartbeats 600000 in
theorem plp
    {m : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]
    (hC : ai0.{u}) (hm : 0 < m)
    (J : ℕ → Set ℝ) (F : ∀ i, bY (m + 1) M (J i))
    {δ Λ scale : ℝ} (hδ : 0 < δ) (hΛ : 0 ≤ Λ) (jg : 0 < scale)
    (aya : ∀ i a, Icc a 0 ⊆ J i)
    (hJ : ∀ i, Icc (-δ) 0 ⊆ interior (J i))
    (hcomplete : ∀ i t, t ∈ Icc (-δ) 0 → mC ((F i).metric t))
    (m5 : ∀ i t, t ∈ Icc (-δ) 0 → ∀ x : M, ∀ v : TangentSpace (𝓡 (m + 1)) x,
      0 ≤ ((F i).connection t).e4 x v v)
    (q : ℕ → M) (L : ℕ → ℝ)
    (j4 : ∀ i t, t ∈ Icc (-δ) 0 → ∀ z ∈ ((F i).metric 0).ball (q i) (L i),
      ∀ v : TangentSpace (𝓡 (m + 1)) z,
        ((F i).connection t).e4 z v v ≤ Λ * ((F i).metric t).inner z v v)
    (G : al3
      (fun _ => (d5.btL (m + 1) M).shrink)
      (fun i t => (F i).shrink.metric (t - δ)) (fun i => equivShrink M (q i)) δ)
    (azO : G.f9.aio (G.m4.metric 0))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (aby : ∀ i, 4 * Real.exp (Λ * δ) * r i ≤ L (G.subsequence (σ i)))
    (minus plus : ℕ → ℝ → M) (a b : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (cqO : ∀ i, minus i 0 = q (G.subsequence (σ i)))
    (cx8 : ∀ i, plus i 0 = q (G.subsequence (σ i)))
    (aec : ∀ i, ∀ s ∈ Icc (0 : ℝ) (a i), ∀ t ∈ Icc (0 : ℝ) (a i),
      (((F (G.subsequence (σ i))).metric 0).edist (minus i s) (minus i t)).toReal = |s - t|)
    (aeB : ∀ i, ∀ s ∈ Icc (0 : ℝ) (b i), ∀ t ∈ Icc (0 : ℝ) (b i),
      (((F (G.subsequence (σ i))).metric 0).edist (plus i s) (plus i t)).toReal = |s - t|)
    (hx : ∀ i, minus i (a i) ∈
      ((F (G.subsequence (σ i))).metric 0).ball (q (G.subsequence (σ i))) (r i))
    (hy : ∀ i, plus i (b i) ∈
      ((F (G.subsequence (σ i))).metric 0).ball (q (G.subsequence (σ i))) (r i))
    (dps : Tendsto a atTop atTop) (dpt : Tendsto b atTop atTop)
    (hcos : Tendsto (fun i =>
      (a i ^ 2 + b i ^ 2 - (((F (G.subsequence (σ i))).metric 0).edist
        (minus i (a i)) (plus i (b i))).toReal ^ 2) / (2 * a i * b i)) atTop (𝓝 (-1)))
    (mK : ∀ i (u v : ℝ → M) (A B : ℝ), 0 < A → 0 < B →
      u 0 = q (G.subsequence (σ i)) → v 0 = q (G.subsequence (σ i)) →
      (∀ s ∈ Icc (0 : ℝ) A, ∀ t ∈ Icc (0 : ℝ) A,
        (((F (G.subsequence (σ i))).metric (-δ)).edist (u s) (u t)).toReal = |s - t|) →
      (∀ s ∈ Icc (0 : ℝ) B, ∀ t ∈ Icc (0 : ℝ) B,
        (((F (G.subsequence (σ i))).metric (-δ)).edist (v s) (v t)).toReal = |s - t|) →
      ∀ s ∈ Icc (0 : ℝ) A, ∀ t ∈ Icc (0 : ℝ) B,
        s ^ 2 + t ^ 2 - 2 * s * t *
          ((A ^ 2 + B ^ 2 - (((F (G.subsequence (σ i))).metric (-δ)).edist
            (u A) (v B)).toReal ^ 2) / (2 * A * B)) ≤
          (((F (G.subsequence (σ i))).metric (-δ)).edist (u s) (v t)).toReal ^ 2) :
    letI := G.f9.aTE (G.m4.metric 0)
    ∃ gamma : ℝ → G.f9.carrier, Isometry gamma ∧ gamma 0 = G.base := by
  obtain ⟨hAB, lI5, lI6, hangle, u, v, j6, hu, hv⟩ :=
    ww8 hC hm
      (fun i => J (G.subsequence (σ i))) (fun i => F (G.subsequence (σ i)))
      hδ hΛ jg (fun i => hJ (G.subsequence (σ i)))
      (fun i => hcomplete (G.subsequence (σ i))) (fun i => m5 (G.subsequence (σ i)))
      (fun i => q (G.subsequence (σ i))) r (fun i => L (G.subsequence (σ i)))
      hr aby (fun i => j4 (G.subsequence (σ i)))
      minus plus a b ha hb cqO cx8 aec aeB hx hy dps dpt hcos
  let A := fun i => (((F (G.subsequence (σ i))).metric (-δ)).edist
    (q (G.subsequence (σ i))) (minus i (a i))).toReal
  let B := fun i => (((F (G.subsequence (σ i))).metric (-δ)).edist
    (q (G.subsequence (σ i))) (plus i (b i))).toReal
  let us : ℕ → ℝ → Shrink.{0} M := fun i t => equivShrink M (u i t)
  let vs : ℕ → ℝ → Shrink.{0} M := fun i t => equivShrink M (v i t)
  have htime : ∀ c d : ℝ, d < δ → ∀ᶠ i in atTop,
      Icc c d ⊆ (fun t : ℝ => t - δ) ⁻¹' J i := by
    intro c d hd
    exact Eventually.of_forall fun i t ht =>
      aya i (c - δ) ⟨sub_le_sub_right ht.1 δ, by linarith [ht.2]⟩
  apply al3.lI7
    (C := fun _ => (d5.btL (m + 1) M).shrink)
    (fun i => (F i).shrink.bd3 δ) G hδ htime azO σ hσ us vs
    (fun i => congrArg (equivShrink M) (j6 i).1)
    (fun i => congrArg (equivShrink M) (j6 i).2.2.1) lI5 lI6
  · intro i s hs t ht
    change (((F (G.subsequence (σ i))).shrink.metric (0 - δ)).edist
      (equivShrink M (u i s)) (equivShrink M (u i t))).toReal = |s - t|
    rw [cj6, Equiv.symm_apply_apply, Equiv.symm_apply_apply, zero_sub]
    exact hu i s hs t ht
  · intro i s hs t ht
    change (((F (G.subsequence (σ i))).shrink.metric (0 - δ)).edist
      (equivShrink M (v i s)) (equivShrink M (v i t))).toReal = |s - t|
    rw [cj6, Equiv.symm_apply_apply, Equiv.symm_apply_apply, zero_sub]
    exact hv i s hs t ht
  · change Tendsto (fun i =>
      (A i ^ 2 + B i ^ 2 - (((F (G.subsequence (σ i))).shrink.metric (0 - δ)).edist
        (equivShrink M (u i (A i))) (equivShrink M (v i (B i)))).toReal ^ 2) /
          (2 * A i * B i)) atTop (𝓝 (-1))
    simp only [cj6, Equiv.symm_apply_apply, zero_sub]
    simpa only [A, B, (j6 _).2.1, (j6 _).2.2.2] using hangle
  · intro i s hs t ht
    change s ^ 2 + t ^ 2 - 2 * s * t *
      ((A i ^ 2 + B i ^ 2 - (((F (G.subsequence (σ i))).shrink.metric (0 - δ)).edist
        (equivShrink M (u i (A i))) (equivShrink M (v i (B i)))).toReal ^ 2) /
          (2 * A i * B i)) ≤
      (((F (G.subsequence (σ i))).shrink.metric (0 - δ)).edist
        (equivShrink M (u i s)) (equivShrink M (v i t))).toReal ^ 2
    simp only [cj6, Equiv.symm_apply_apply, zero_sub]
    exact mK i (u i) (v i) (A i) (B i) (hAB i).1 (hAB i).2.1
      (j6 i).1 (j6 i).2.2.1 (hu i) (hv i) s hs t ht
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
attribute [local instance] aK7 aK8 aK9
  bsl bZx bZy
private theorem wx5
    {n : ℕ} {M : Type} [Qb M] [T2Space M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (hC : ai0.{u}) {J : Set ℝ} (F : bY n M J)
    (t : ℝ) (yZ : ∀ x, (F.connection t).aaO x) :
    ∀ x : M, ∀ v : Qe (𝓡 n) x, 0 ≤ (F.connection t).e4 x v v := by
  let : Qc (Qa ℝ (Fin n)) (ULift.{u} M) :=
    Poincare.Manifold.aMS _ M
  let : Qd (𝓡 n) ∞ (ULift.{u} M) :=
    Poincare.Manifold.aTa (𝓡 n) M
  let H : bY n (ULift.{u} M) J := F.ulift
  let e := Poincare.Manifold.bdh (𝓡 n) M
  intro x v
  let z : ULift.{u} M := ULift.up x
  obtain ⟨w, hw⟩ := (e.mfderivToContinuousLinearEquiv (by simp) z).surjective v
  change mfderiv (𝓡 n) (𝓡 n) e z w = v at hw
  have hnonneg := ((H.connection t).aH9
    (hC.acO n (ULift.{u} M) (H.metric t) (H.connection t)) z
    ((F.cAl t z).mpr (yZ x)) w).1
  change 0 ≤ ((F.a5z e).connection t).e4 z w w at hnonneg
  rw [F.lhi, hw] at hnonneg
  exact hnonneg
theorem wxe
    {m : ℕ} (hm : 0 < m) {M : Type u}
    [Qb M] [T3Space M] [SecondCountableTopology M]
    [Qi M] [Qj M] [Qo M]
    [Qc (Qa ℝ (Fin (m + 1))) M] [Qd (𝓡 (m + 1)) ∞ M]
    (hC : ai0.{u}) (F : bY (m + 1) M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {t₀ t₁ : ℝ} (ht₀ : t₀ < 0) (ht₁ : t₁ ≤ 0) (fkN : t₀ ≤ t₁)
    (p : M) (z9 : 0 < (F.metric t₁).aEt p)
    (q : ℕ → M) (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
    {δ : ℝ} (hδ : 0 < δ)
    (G : al3
      (fun _ => (d5.btL (m + 1) M).shrink)
      (fun k t => (F.eaL (Q k) (hQ k) t₀).shrink.metric (t - δ))
      (fun k => equivShrink M (q k)) δ)
    (wx6 : G.f9.aio (G.m4.metric 0)) :
    0 < (G.m4.metric 0).aEt G.base := by
  let H := fun k => F.eaL (Q k) (hQ k) t₀
  let aeN := fun k => (H k).shrink.bd3 δ
  have htime : ∀ a b : ℝ, b < δ → ∀ᶠ k in atTop,
      Icc a b ⊆ (fun t : ℝ => t - δ) ⁻¹' Iio (-t₀ * Q k) := by
    intro a b hb
    exact Eventually.of_forall (fun k t ht =>
      (sub_neg.mpr (ht.2.trans_lt hb)).trans
        (mul_pos (neg_pos.mpr ht₀) (hQ k)))
  have jMO (k : ℕ) {t : ℝ} (ht : t < δ) :
      t₀ + (t - δ) / Q k ≤ 0 := by
    have hdiv := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) (hQ k).le
    linarith
  have wx7 : ∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
      (G.m4.connection t).aaO x := by
    apply al3.eSK
      (C := fun _ => (d5.btL (m + 1) M).shrink) aeN G hδ htime
    intro t ht
    apply Eventually.of_forall
    intro k x
    change ((H k).shrink.connection (t - δ)).aaO x
    rw [fMl]
    apply F.cJk
    exact yZ _ (jMO k ht) _
  have m5 : ∀ x : G.f9.carrier, ∀ w : Qe (𝓡 (m + 1)) x,
      0 ≤ (G.m4.connection 0).e4 x w w :=
    wx5 hC G.m4 0 (wx7 0 hδ)
  let v := (F.metric t₁).aEt p / 2 ^ (m + 1)
  have hv : 0 < v := div_pos z9 (by positivity)
  apply al3.wx8
    (C := fun _ => (d5.btL (m + 1) M).shrink) aeN G
      (by omega) hδ htime wx6 m5 hv
  intro r hr
  apply Eventually.of_forall
  intro k
  let τ := t₀ + (0 - δ) / Q k
  have hτ₀ : τ ≤ 0 := jMO k hδ
  have hτ₁ : τ ≤ t₁ := by
    have hdiv := div_nonpos_of_nonpos_of_nonneg
      (show 0 - δ ≤ 0 by linarith) (hQ k).le
    dsimp [τ]
    linarith
  have hratio : (F.metric t₁).aEt p ≤
      (F.metric τ).aEt p :=
    F.plF hC hm
      hcomplete yZ hK hbound p hτ₀ ht₁ hτ₁
  have abK := (F.metric τ).wx9
    (F.connection τ) (by omega) (hcomplete τ hτ₀)
    (fun x w => ((F.connection τ).aH9
      (hC.acO (m + 1) M (F.metric τ) (F.connection τ))
        x (yZ τ hτ₀ x) w).1)
    p (q k) ((F.metric τ).edist_ne_top p (q k)) (z9.trans_le hratio)
    (Q k) (hQ k) hr
  change ENNReal.ofReal (v * r ^ (m + 1)) ≤
    ((H k).shrink.metric (0 - δ)).e6
      (((H k).shrink.metric (0 - δ)).ball (equivShrink M (q k)) r)
  rw [eOf, Equiv.symm_apply_apply]
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hratio (by positivity : (0 : ℝ) ≤ 2 ^ (m + 1)))
      (pow_nonneg hr.le (m + 1)))).trans abK
end PoincareMT.bY
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.abd
attribute [local instance] aK7 aK8 aK9
theorem pgr
    {m : ℕ} (hC : kD.{u}) (hm : 0 < m) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (C : ℕ → d5.{u} (m + 1)) (J : ℕ → Set ℝ)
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
        (aC5 : ∀ k, ((F k).connection 0).aF (p k) = 1)
        (hbase : ∀ k, ∀ t ∈ Icc (-A k) 0,
          ((F k).connection t).aF (p k) ≤ 1)
        {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∀ G : al3 (fun k => (C k).shrink)
          (fun k t => (F k).shrink.metric (t - δ))
          (fun k => equivShrink (C k).carrier (p k)) δ,
          1 - D * δ ≤ (G.m4.connection 0).aF G.base ∧
            (G.m4.connection 0).aF G.base ≤ 1 := by
  obtain ⟨D, hD, hbound⟩ :=
    wpd hC hm
  refine ⟨D, hD, ?_⟩
  intro C J F p A L hA hL hJ hcomplete yZ hscalar aC5 hbase
    δ hδ aBe G
  have hconv : Tendsto (fun k : ℕ =>
      ((F (G.subsequence k)).connection (-δ)).aF (p (G.subsequence k)))
      atTop (𝓝 ((G.m4.connection 0).aF G.base)) := by
    have h := al3.lF5
      (C := fun k => (C k).shrink)
      (fun k => (F k).shrink.bd3 δ) G hδ
      (fTp J A hA hJ δ)
    apply h.congr'
    filter_upwards [] with k
    change ((F (G.subsequence k)).shrink.connection (0 - δ)).aF
      (equivShrink (C (G.subsequence k)).carrier (p (G.subsequence k))) = _
    rw [dw6, Equiv.symm_apply_apply, zero_sub]
  have hsource : ∀ᶠ k in atTop, ∀ t ∈ Icc (-1 : ℝ) 0,
      ((F k).connection 0).aF (p k) -
          ((F k).connection t).aF (p k) ≤ D * (0 - t) :=
    hbound C J F p A L hA hL hJ hcomplete yZ hscalar
  constructor
  · apply ge_of_tendsto hconv
    filter_upwards [G.ahP.tendsto_atTop.eventually hsource] with k hk
    have h := hk (-δ) ⟨by linarith, by linarith⟩
    rw [aC5] at h
    linarith
  · apply le_of_tendsto hconv
    filter_upwards [(hA.comp G.ahP.tendsto_atTop).eventually_ge_atTop 1]
      with k hk
    change 1 ≤ A (G.subsequence k) at hk
    exact hbase (G.subsequence k) (-δ) ⟨by linarith, by linarith⟩
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
attribute [local instance] aK7 aK8 aK9
theorem wpc
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [Qj M] [Qo M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) (Q : ℝ) (hQ : 0 < Q) (τ : ℝ) (p : M)
    (r ν : ℝ)
    (z9 : ENNReal.ofReal (ν * (r / Real.sqrt Q) ^ n) ≤
      (F.metric τ).e6 ((F.metric τ).ball p (r / Real.sqrt Q))) :
    ENNReal.ofReal (ν * r ^ n) ≤ ((F.fTz Q hQ τ).metric 0).e6
      (((F.fTz Q hQ τ).metric 0).ball p r) := by
  change ENNReal.ofReal (ν * r ^ n) ≤
    (ac3 (F.metric (τ + 0 / Q)) Q hQ).e6
      ((ac3 (F.metric (τ + 0 / Q)) Q hQ).ball p r)
  rw [djz, cJj, zero_div, add_zero]
  simp only [MeasureTheory.Measure.smul_apply, smul_eq_mul]
  have h := mul_le_mul' (le_refl (ENNReal.ofReal (Real.sqrt Q) ^ n)) z9
  have hid : ENNReal.ofReal (Real.sqrt Q) ^ n *
      ENNReal.ofReal (ν * (r / Real.sqrt Q) ^ n) = ENNReal.ofReal (ν * r ^ n) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg Q),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg Q) n)]
    congr 1
    have hne := (Real.sqrt_pos.mpr hQ).ne'
    calc
      Real.sqrt Q ^ n * (ν * (r / Real.sqrt Q) ^ n) =
          ν * (Real.sqrt Q * (r / Real.sqrt Q)) ^ n := by rw [mul_pow]; ring
      _ = ν * r ^ n := by rw [mul_div_cancel₀ _ hne]
  rwa [hid] at h
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
attribute [local instance] aK7 aK8 aK9
theorem wpn
    {m : ℕ} (hC : kD.{u}) (hm : 0 < m)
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
    (aC5 : ∀ k, ((F k).connection 0).aF (p k) = 1)
    {ν : ℝ} (hν : 0 < ν)
    (cs0 : ∀ r : ℝ, 0 < r → ∃ᶠ k in atTop, ENNReal.ofReal (ν * r ^ (m + 1)) ≤
      ((F k).metric 0).e6 (((F k).metric 0).ball (p k) r)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ G : al3 (fun k => (C (σ k)).shrink)
        (fun k t => (F (σ k)).shrink.metric (t - δ))
        (fun k => equivShrink (C (σ k)).carrier (p (σ k))) δ,
        (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) ∧
        (0 < (G.m4.connection 0).iQ G.base ∧
         (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
           (G.m4.connection t).iQ x ≤
             ((m + 1 : ℕ) : ℝ) ^ 2 * 4) ∧
         (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
           (G.m4.connection t).aaO x)) ∧
        (∀ r : ℝ, 0 < r → ENNReal.ofReal ((ν / 2 ^ (m + 1)) * r ^ (m + 1)) ≤
          (G.m4.metric 0).e6 ((G.m4.metric 0).ball G.base r)) := by
  have hzero : ∀ᶠ k in atTop, (0 : ℝ) ∈ Icc (-A k) 0 := by
    filter_upwards [hA.eventually_ge_atTop 0] with k hk
    exact ⟨neg_nonpos.mpr hk, le_rfl⟩
  have wpo : ∀ᶠ k in atTop, mC ((F k).metric 0) :=
    hzero.mono (fun k hk => hcomplete k 0 hk)
  have m5 : ∀ᶠ k in atTop, ∀ x : (C k).carrier,
      ∀ v : Qe (𝓡 (m + 1)) x, 0 ≤ ((F k).connection 0).e4 x v v := by
    filter_upwards [hzero] with k hk x v
    exact (((F k).connection 0).aH9
      (hC.acO (m + 1) _ _ _) x (yZ k 0 hk x) v).1
  obtain ⟨σ, hσ, z9⟩ := RiemannianMetric.wpk
    (by omega : 1 ≤ m + 1) C (fun k => (F k).metric 0) (fun k => (F k).connection 0)
    wpo m5 p hν.le cs0
  have hunit : ∀ᶠ k in atTop, ENNReal.ofReal ν ≤
      ((F (σ k)).metric 0).e6 (((F (σ k)).metric 0).ball (p (σ k)) 1) := by
    simpa only [one_pow, mul_one] using z9 1 (by norm_num)
  obtain ⟨δ, hδ, aBe, G, azO, wpp⟩ :=
    piE hC hm
      (fun k => C (σ k)) (fun k => J (σ k)) (fun k => F (σ k))
      (fun k => p (σ k)) (A ∘ σ) (L ∘ σ)
      (hA.comp hσ.tendsto_atTop) (hL.comp hσ.tendsto_atTop)
      (fun k => hJ (σ k)) (fun k => hcomplete (σ k))
      (fun k => yZ (σ k)) (fun k => hscalar (σ k))
      (fun k => aC5 (σ k)) hν hunit
  refine ⟨σ, hσ, δ, hδ, aBe, G, azO, wpp, ?_⟩
  exact wpb hC hm
    (fun k => C (σ k)) (fun k => J (σ k)) (fun k => F (σ k))
    (fun k => p (σ k)) (A ∘ σ) (L ∘ σ)
    (hA.comp hσ.tendsto_atTop) (hL.comp hσ.tendsto_atTop)
    (fun k => hJ (σ k)) (fun k => hcomplete (σ k))
    (fun k => yZ (σ k)) (fun k => hscalar (σ k))
    hν.le hδ aBe.le z9 G (azO 0 hδ)
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
  [Qj M] [Qo M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qi M]
theorem awI.zjU
    {K : oz 2 M} {S : afq K}
    (L : awI S) : bC7 K := by
  let C := L.convergence.limit.carrier
  let : Qb C.carrier := C.topologicalSpace
  let : Qc (Qa ℝ (Fin 2)) C.carrier := C.chartedSpace
  let : Qd (𝓡 2) ∞ C.carrier := C.isManifold
  let : CompactSpace M := L.convergence.jK3 L.compactSpace
  have hR : ∀ x : C.carrier,
      (L.convergence.limit.flow.connection (-1)).aF x = 1 := by
    simpa using L.qjO (by norm_num : (-1 : ℝ) < 0)
      (L.round (by norm_num : (-1 : ℝ) < 0))
  have hlim := L.convergence.zjV L.compactSpace
    (by norm_num : (0 : ℝ) < 1) hR
  exact K.zjW
    (tendsto_neg_atTop_atBot.comp
      (S.fkc.comp L.convergence.ahP.tendsto_atTop))
    (S.zjX L.convergence.subsequence hlim)
theorem fl3.zcQ
    (P : fl3 (M := M))
    (K : oz 2 M) (S : afq K) :
    bC7 K := by
  obtain ⟨L⟩ := P.m18 K S
  exact L.zjU
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
namespace PoincareMT.je
private theorem pKS
    {a x y z r alpha delta eta : ℝ}
    (ha0 : 0 ≤ a) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hr0 : 0 ≤ r)
    (aal : 0 ≤ alpha) (hdelta : 0 ≤ delta)
    (ha : a ≤ alpha) (hx : x ≤ delta) (hy : y ≤ delta) (hr : r ≤ (71 / 100 : ℝ))
    (hR : alpha * (71 / 100 : ℝ) ≤ 3 / 4)
    (hH : 2 * alpha * delta * ((7 / 4 : ℝ) * alpha + 7 / 4) ≤ 1 / 10)
    (hQ : 18 * alpha ^ 3 * delta ≤ eta) :
    a * x * r + (3 + 2 * a * x * (Real.sqrt 3 * a + Real.sqrt 3)) * z +
        18 * a ^ 3 * y ^ 2 ≤
      (3 / 4 : ℝ) * x + eta * y + (31 / 10 : ℝ) * z := by
  have hs0 := Real.sqrt_nonneg (3 : ℝ)
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs : Real.sqrt 3 ≤ (7 / 4 : ℝ) := by nlinarith
  have awc : a * r ≤ (3 / 4 : ℝ) := (mul_le_mul ha hr hr0 aal).trans hR
  have hax : 2 * a * x ≤ 2 * alpha * delta :=
    mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hx hx0 (by positivity)
  have hroot : Real.sqrt 3 * a + Real.sqrt 3 ≤ (7 / 4 : ℝ) * alpha + 7 / 4 :=
    add_le_add (mul_le_mul hs ha ha0 (by norm_num)) hs
  have hh : 2 * a * x * (Real.sqrt 3 * a + Real.sqrt 3) ≤ (1 / 10 : ℝ) :=
    (mul_le_mul hax hroot (by positivity) (by positivity)).trans hH
  have ha3 : a ^ 3 ≤ alpha ^ 3 := pow_le_pow_left₀ ha0 ha 3
  have hq : 18 * a ^ 3 * y ≤ eta :=
    (mul_le_mul (mul_le_mul_of_nonneg_left ha3 (by norm_num)) hy hy0 (by positivity)).trans hQ
  have hbase := mul_le_mul_of_nonneg_right awc hx0
  have dxe := mul_le_mul_of_nonneg_right hh hz0
  have baf := mul_le_mul_of_nonneg_right hq hy0
  nlinarith only [hbase, dxe, baf]
theorem xzr
    {a x y z r : ℝ}
    (ha0 : 0 ≤ a) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hr0 : 0 ≤ r)
    (ha : a ≤ (1200 / 1199 : ℝ)) (hx : x ≤ (1 / 1200 : ℝ))
    (hy : y ≤ (1 / 1200 : ℝ)) (hr : r ≤ (71 / 100 : ℝ)) :
    a * x * r + (3 + 2 * a * x * (Real.sqrt 3 * a + Real.sqrt 3)) * z +
        18 * a ^ 3 * y ^ 2 ≤
      (3 / 4 : ℝ) * x + (1 / 50 : ℝ) * y + (31 / 10 : ℝ) * z :=
  pKS ha0 hx0 hy0 hz0 hr0 (by norm_num) (by norm_num)
    ha hx hy hr (by norm_num) (by norm_num) (by norm_num)
theorem xCR
    {a x y z r : ℝ}
    (ha0 : 0 ≤ a) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hr0 : 0 ≤ r)
    (ha : a ≤ (200 / 199 : ℝ)) (hx : x ≤ (1 / 200 : ℝ))
    (hy : y ≤ (1 / 200 : ℝ)) (hr : r ≤ (71 / 100 : ℝ)) :
    a * x * r + (3 + 2 * a * x * (Real.sqrt 3 * a + Real.sqrt 3)) * z +
        18 * a ^ 3 * y ^ 2 ≤
      (3 / 4 : ℝ) * x + (1 / 10 : ℝ) * y + (31 / 10 : ℝ) * z :=
  pKS ha0 hx0 hy0 hz0 hr0 (by norm_num) (by norm_num)
    ha hx hy hr (by norm_num) (by norm_num) (by norm_num)
theorem pJw
    {x y z epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (zQ : x ^ 2 + y ^ 2 + z ^ 2 ≤ epsilon ^ 2) :
    (3 / 4 : ℝ) * x + (1 / 10 : ℝ) * y + (31 / 10 : ℝ) * z ≤
      (16 / 5 : ℝ) * epsilon := by
  have hxy := sq_nonneg ((3 / 4 : ℝ) * y - (1 / 10 : ℝ) * x)
  have hxz := sq_nonneg ((3 / 4 : ℝ) * z - (31 / 10 : ℝ) * x)
  have hyz := sq_nonneg ((1 / 10 : ℝ) * z - (31 / 10 : ℝ) * y)
  have hcs : ((3 / 4 : ℝ) * x + (1 / 10 : ℝ) * y + (31 / 10 : ℝ) * z) ^ 2 ≤
      (4073 / 400 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2) := by
    nlinarith only [hxy, hxz, hyz]
  have hsum := mul_le_mul_of_nonneg_left zQ (by norm_num : (0 : ℝ) ≤ 4073 / 400)
  nlinarith only [hcs, hsum, hepsilon, sq_nonneg epsilon]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
theorem xCp
    (P : alX.{u}) {F : kW.{u}}
    {C : l5.{u}} {T q left zeta K : ℝ}
    (axi : 0 < zeta) (dE7 : zeta ≤ 1 / 8)
    (hleft : left ≤ -1 - 4 * zeta)
    (U : TopologicalSpace.Opens C.carrier) (hne : (U : Set C.carrier).Nonempty)
    (D : rJ F C T q (Icc left (-1 / 2)) U)
    (kq : ∀ v (hv : v ∈ Icc left (-1 / 2)),
      v ∈ Icc (-1 - 4 * zeta) (-1 + zeta) → ∀ x ∈ U,
        (F.connection (T + v / q)).iQ (D.forward v hv x) ≤ K * q) :
    let raw := fun s : ℝ => -1 + zeta + s
    ∃ hmem : MapsTo raw (Icc (-(5 * zeta)) 0) (Icc left (-1 / 2)),
      ∃ G : bY 3 U (Icc (-(5 * zeta)) 0),
        (∀ s (hs : s ∈ Icc (-(5 * zeta)) 0) (x : U),
          (∀ v w : TangentSpace (𝓡 3) x,
            (G.metric s).inner x v w = D.abL (raw s) (hmem hs) x.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)) ∧
          (G.connection s).aF x =
            (F.connection (T + raw s / q)).aF
              (D.forward (raw s) (hmem hs) x.val) / q ∧
          (G.connection s).iQ x =
            (F.connection (T + raw s / q)).iQ
              (D.forward (raw s) (hmem hs) x.val) / q) ∧
        ∀ s ∈ Icc (-(5 * zeta)) 0, ∀ x : U, (G.connection s).iQ x ≤ K := by
  let raw := fun s : ℝ => -1 + zeta + s
  have z8 : MapsTo raw (Icc (-(5 * zeta)) 0) (Icc (-1 - 4 * zeta) (-1 + zeta)) := by
    intro s hs
    dsimp only [raw]
    constructor <;> linarith only [hs.1, hs.2]
  have hmem : MapsTo raw (Icc (-(5 * zeta)) 0) (Icc left (-1 / 2)) := by
    intro s hs
    have hr := z8 hs
    exact ⟨hleft.trans hr.1, by linarith only [hr.2, dE7]⟩
  have hmono : StrictMono raw := by
    intro s t hst
    dsimp only [raw]
    linarith only [hst]
  have lB : ∀ s ∈ Icc (-(5 * zeta)) 0,
      (T + (-1 + zeta) / q) + s / q = T + raw s / q := by
    intro s _hs
    dsimp only [raw]
    ring
  let e := Proofs.je.bm9 D D.iO ordConnected_Icc
    raw hmem (hmono.strictMonoOn _) lB
  have kB : 0 < 5 * zeta := by positivity
  obtain ⟨G, yA⟩ := lWT P kB U hne e
  have bDo (s : ℝ) (hs : s ∈ Icc (-(5 * zeta)) 0) :
      (⟨(T + (-1 + zeta) / q) + s / q, fun y : U => e.forward s hs y.val⟩ :
        (t : ℝ) × (U → (F.slice t).carrier)) =
          ⟨T + raw s / q, fun y : U => D.forward (raw s) (hmem hs) y.val⟩ := by
    apply Sigma.ext (lB s hs)
    apply Function.hfunext rfl
    intro y y' hyy
    cases hyy
    exact Proofs.je.bo7 D D.iO ordConnected_Icc
      raw hmem (hmono.strictMonoOn _) lB s hs y.val
  have hfinal (s : ℝ) (hs : s ∈ Icc (-(5 * zeta)) 0) (x : U) :
      (∀ v w : TangentSpace (𝓡 3) x,
        (G.metric s).inner x v w = D.abL (raw s) (hmem hs) x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)) ∧
      (G.connection s).aF x =
        (F.connection (T + raw s / q)).aF
          (D.forward (raw s) (hmem hs) x.val) / q ∧
      (G.connection s).iQ x =
        (F.connection (T + raw s / q)).iQ
          (D.forward (raw s) (hmem hs) x.val) / q := by
    refine ⟨?_, ?_, ?_⟩
    · intro v w
      rw [(yA s hs x).1 v w,
        Proofs.je.eUY D D.iO ordConnected_Icc
          raw hmem (hmono.strictMonoOn _) lB s hs]
      rw [div_self D.iO.ne', one_mul]
    · have hr := congrArg (fun p : (t : ℝ) × (U → (F.slice t).carrier) =>
        (F.connection p.1).aF (p.2 x) / q) (bDo s hs)
      exact (yA s hs x).2.1.trans hr
    · have hr := congrArg (fun p : (t : ℝ) × (U → (F.slice t).carrier) =>
        (F.connection p.1).iQ (p.2 x) / q) (bDo s hs)
      exact (yA s hs x).2.2.trans hr
  refine ⟨hmem, G, hfinal, ?_⟩
  intro s hs x
  rw [(hfinal s hs x).2.2]
  exact (div_le_iff₀ D.iO).mpr (kq (raw s) (hmem hs) (z8 hs) x.val x.property)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open Proofs.je
private theorem xHR
    {F : kW.{u}} {T q : ℝ} {J : Set ℝ} {V : Set (F.slice T).carrier}
    (e : rJ F (F.slice T) T q J V)
    (U : TopologicalSpace.Opens (F.slice T).carrier) (hUV : (U : Set _) ⊆ V)
    (hz : (0 : ℝ) ∈ J) (agZ : ∀ x ∈ V, HEq (e.forward 0 hz x) x)
    (x : U) (v w : Qe (𝓡 3) x) :
    e.abL 0 hz x.val
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x v)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x w) =
      q * (F.metric T).inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x w) := by
  have bDo : (⟨T + 0 / q, fun y : U => e.forward 0 hz y.val⟩ :
      (t : ℝ) × (U → (F.slice t).carrier)) = ⟨T, Subtype.val⟩ := by
    apply Sigma.ext (by simp only [zero_div, add_zero])
    apply Function.hfunext rfl
    intro y y' hyy
    cases hyy
    exact agZ y.val (hUV y.property)
  have hm := congrArg (fun p : (t : ℝ) × (U → (F.slice t).carrier) =>
    q * (F.metric p.1).inner (p.2 x)
      (mfderiv (𝓡 3) (𝓡 3) p.2 x v) (mfderiv (𝓡 3) (𝓡 3) p.2 x w)) bDo
  have he := ((e.aa6 0 hz).mono hUV).contMDiffAt (U.isOpen.mem_nhds x.property)
  have hd := mfderiv_comp x (he.mdifferentiableAt (by simp))
    (contMDiff_subtype_val (n := ∞) x |>.mdifferentiableAt (by simp))
  change mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward 0 hz y.val) x = _ at hd
  rw [hd] at hm
  exact hm
theorem pJt
    (P : alX.{u}) {F : kW.{u}}
    {T q Q s : ℝ} {J : Set ℝ} {V : Set (F.slice T).carrier}
    (e : rJ F (F.slice T) T q J V)
    (hQ : 0 < Q) (hs : 0 < s) (hJ : Icc (0 : ℝ) s ⊆ J)
    (agZ : ∀ hz x, x ∈ V → HEq (e.forward 0 hz x) x)
    (U : TopologicalSpace.Opens (F.slice T).carrier) (hUV : (U : Set _) ⊆ V)
    (center : U)
    (hscalar : (F.connection (T + s / q)).aF
      (e.forward s (hJ ⟨hs.le, le_rfl⟩) center.val) = Q) :
    let H := Q / q
    ∃ avE : MapsTo (fun u : ℝ => s + u / H) (Icc (-(H * s)) 0) J,
    ∃ recent : rJ F (F.slice T) (T + s / q) Q (Icc (-(H * s)) 0) U,
    ∃ G : bY 3 U (Icc (-(H * s)) 0),
      (∀ u (hu : u ∈ Icc (-(H * s)) 0) x,
        (⟨(T + s / q) + u / Q, recent.forward u hu x⟩ : Σ t, (F.slice t).carrier) =
          ⟨T + (s + u / H) / q, e.forward (s + u / H) (avE hu) x⟩) ∧
      (∀ u (hu : u ∈ Icc (-(H * s)) 0) (x : U) (v w : TangentSpace (𝓡 3) x),
        (G.metric u).inner x v w = H * e.abL (s + u / H) (avE hu) x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x w)) ∧
      (G.connection 0).aF center = 1 ∧
      ∀ (x : U) (v w : TangentSpace (𝓡 3) x),
        (G.metric (-(H * s))).inner x v w = Q * (F.metric T).inner x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x w) := by
  let H := Q / q
  have hq : 0 < q := e.iO
  have hH : 0 < H := div_pos hQ hq
  have hdr : 0 < H * s := mul_pos hH hs
  let phi := fun u : ℝ => s + u / H
  have avE : MapsTo phi (Icc (-(H * s)) 0) J := by
    intro u hu
    apply hJ
    have hlo : -s ≤ u / H := (le_div_iff₀ hH).mpr (by nlinarith only [hu.1])
    have hhi : u / H ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu.2 hH.le
    constructor <;> dsimp only [phi] <;> linarith only [hlo, hhi]
  have hmono : StrictMonoOn phi (Icc (-(H * s)) 0) := by
    intro u _ v _ huv
    have h := (div_lt_div_iff_of_pos_right hH).mpr huv
    change s + u / H < s + v / H
    linarith only [h]
  have lB : ∀ u ∈ Icc (-(H * s)) 0,
      (T + s / q) + u / Q = T + phi u / q := by
    intro u _
    dsimp only [phi, H]
    field_simp
    ring
  let raw := bm9 e hQ ordConnected_Icc phi avE hmono lB
  let recent := raw.restrict Subset.rfl ordConnected_Icc hUV
  obtain ⟨G, hG⟩ := lWT P hdr U ⟨center.val, center.property⟩ recent
  have hmaps (u : ℝ) (hu : u ∈ Icc (-(H * s)) 0) (x : (F.slice T).carrier) :
      (⟨(T + s / q) + u / Q, recent.forward u hu x⟩ : Σ t, (F.slice t).carrier) =
        ⟨T + phi u / q, e.forward (phi u) (avE hu) x⟩ := by
    apply Sigma.ext (lB u hu)
    exact bo7 e hQ ordConnected_Icc phi avE hmono lB u hu x
  have d7 (u : ℝ) (hu : u ∈ Icc (-(H * s)) 0)
      (x : U) (v w : TangentSpace (𝓡 3) x) :
      (G.metric u).inner x v w = H * e.abL (phi u) (avE hu) x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x w) := by
    rw [(hG u hu x).1 v w]
    exact eUY e hQ ordConnected_Icc phi avE hmono lB u hu _ _ _
  refine ⟨avE, recent, G, hmaps, d7, ?_, ?_⟩
  · have hz : (0 : ℝ) ∈ Icc (-(H * s)) 0 := ⟨by linarith only [hdr], le_rfl⟩
    have aap (r : ℝ) (hr : r ∈ J) (hrs : r = s) :
        HEq (e.forward r hr center.val) (e.forward s (hJ ⟨hs.le, le_rfl⟩) center.val) := by
      subst r
      rfl
    have hp : (⟨(T + s / q) + 0 / Q, recent.forward 0 hz center.val⟩ :
        Σ t, (F.slice t).carrier) =
        ⟨T + s / q, e.forward s (hJ ⟨hs.le, le_rfl⟩) center.val⟩ := by
      apply Sigma.ext (by simp only [zero_div, add_zero])
      exact (bo7 e hQ ordConnected_Icc phi avE hmono lB
        0 hz center.val).trans (aap _ _ (by simp only [phi, zero_div, add_zero]))
    have hr := congrArg (fun p : Σ t, (F.slice t).carrier =>
      (F.connection p.1).aF p.2) hp
    rw [(hG 0 hz center).2.1, hr, hscalar, div_self hQ.ne']
  · intro x v w
    have hb : -(H * s) ∈ Icc (-(H * s)) 0 := ⟨le_rfl, by linarith only [hdr]⟩
    have jw : s + (-(H * s)) / H = 0 := by
      field_simp
      ring
    have xHS (r : ℝ) (hr : r ∈ J) (hr0 : r = 0) :
        e.abL r hr x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x w) =
        q * (F.metric T).inner x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x w) := by
      subst r
      exact xHR e U hUV _ (agZ _) x v w
    rw [d7 (-(H * s)) hb x v w, xHS _ _ jw]
    dsimp only [H]
    field_simp
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.je
theorem ivS
    {F : kW.{u}} {T epsilon a b : ℝ} {J : Set ℝ}
    (N : bfY F T epsilon)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hU : (U : Set (F.slice T).carrier) = N.b9.carrier)
    (E : rJ F (F.slice T) T 1 (Icc a b) U)
    (G : bY 3 U J)
    (d7 : ∀ (s : ℝ) (hs : s ∈ Icc a b) (x : U)
      (v w : Qe (𝓡 3) x),
      (F.metric (T + s / 1)).inner (E.forward s hs x.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : U => E.forward s hs y.val) x v)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : U => E.forward s hs y.val) x w) =
          (G.metric (T + s / 1)).inner x v w)
    (avE : ∀ s ∈ Ioc (-1 : ℝ) 0, s / (N.b9.scale⁻¹ ^ 2) ∈ Icc a b)
    (hagree : ∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
      (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc a b), ∀ x ∈ U,
        HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x))
    (N0 : d9 (G.metric T)) (hepsilon : N0.epsilon = N.b9.epsilon)
    (jg : N0.scale = N.b9.scale)
    (apV : ∀ z : e8,
      z.2 ∈ Ioo (-N.b9.epsilon⁻¹) N.b9.epsilon⁻¹ →
        (N0.cO z).val = N.b9.cO z) :
    aiP N0.epsilon (Ioc (-1 : ℝ) 0)
      (fun s z v w => N0.scale⁻¹ ^ 2 *
        oP (G.metric (T + s / (N0.scale⁻¹ ^ 2)))
          N0.cO z v w) := by
  have yA (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0)
      (x : U) (v w : Qe (𝓡 3) x) :
      (G.metric (T + s / (N.b9.scale⁻¹ ^ 2))).inner x v w =
        (F.metric (T + s / (N.b9.scale⁻¹ ^ 2))).inner (N.cylinder.forward s hs x.val)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : U => N.cylinder.forward s hs y.val) x v)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : U => N.cylinder.forward s hs y.val) x w) := by
    have htime : T + (s / (N.b9.scale⁻¹ ^ 2)) / 1 =
        T + s / (N.b9.scale⁻¹ ^ 2) := by rw [div_one]
    have bDo :
        (⟨T + (s / (N.b9.scale⁻¹ ^ 2)) / 1,
          fun y : U => E.forward (s / (N.b9.scale⁻¹ ^ 2)) (avE s hs) y.val⟩ :
            (t : ℝ) × (U → (F.slice t).carrier)) =
          ⟨T + s / (N.b9.scale⁻¹ ^ 2), fun y : U => N.cylinder.forward s hs y.val⟩ := by
      apply Sigma.ext htime
      apply Function.hfunext rfl
      intro y y' hyy
      cases hyy
      exact hagree s hs (avE s hs) y.val y.property
    have hpull := congrArg (fun p : (t : ℝ) × (U → (F.slice t).carrier) =>
      (F.metric p.1).inner (p.2 x)
        (mfderiv (𝓡 3) (𝓡 3) p.2 x v) (mfderiv (𝓡 3) (𝓡 3) p.2 x w)) bDo
    exact (congrArg (fun t => (G.metric t).inner x v w) htime).symm.trans
      ((d7 _ (avE s hs) x v w).symm.trans hpull)
  rw [hepsilon, jg, N.aaX]
  apply N.aj0.congr_cylinder
  intro s hs z hz v w
  have hzN : z.2 ∈ Ioo (-N.b9.epsilon⁻¹) N.b9.epsilon⁻¹ := by
    simpa only [N.aaX] using hz
  have hz0 : z.2 ∈ Ioo (-N0.epsilon⁻¹) N0.epsilon⁻¹ := by
    simpa only [hepsilon] using hzN
  have xv2 := (N0.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz0⟩)).mdifferentiableAt (by simp)
  have hlocal : (fun z : e8 => (N0.cO z).val) =ᶠ[𝓝 z]
      N.b9.cO := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show z ∈ univ ×ˢ Ioo (-N.b9.epsilon⁻¹) N.b9.epsilon⁻¹ from ⟨mem_univ _, hzN⟩)]
      with y hy
    exact apV y hy.2
  have pHF : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : U → (F.slice T).carrier) (N0.cO z) :=
    (contMDiff_subtype_val (n := ∞) (N0.cO z)).mdifferentiableAt (by simp)
  have xv3 := mfderiv_comp z pHF xv2
  have xv4 :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        (fun z : e8 => (N0.cO z).val) z =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.b9.cO z :=
    hlocal.mfderiv_eq
  have pHG :
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier)
        (N0.cO z)).comp
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N0.cO z) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.b9.cO z :=
    xv3.symm.trans xv4
  have hx : (N0.cO z).val ∈ N.b9.carrier := by
    rw [← hU]
    exact (N0.cO z).property
  have hfd := ((N.cylinder.aa6 s hs).contMDiffAt
    (N.b9.rO.mem_nhds hx)).mdifferentiableAt (by simp)
  have pHH := mfderiv_comp (N0.cO z) hfd pHF
  change mfderiv (𝓡 3) (𝓡 3)
    (fun y : U => N.cylinder.forward s hs y.val) (N0.cO z) = _ at pHH
  have feo := yA s hs (N0.cO z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N0.cO z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N0.cO z w)
  rw [pHH] at feo
  simp only [ContinuousLinearMap.comp_apply] at feo
  have hv := congrArg (fun A => A v) pHG
  have hw := congrArg (fun A => A w) pHG
  simp only [ContinuousLinearMap.comp_apply] at hv hw
  rw [hv, hw, apV z hzN] at feo
  simp only [azP, dif_pos hs, rJ.abL,
    oP]
  exact congrArg (fun r : ℝ => N.b9.scale⁻¹ ^ 2 * r) feo.symm
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem gHF
    {F : kW.{u}} {T : ℝ} {I J : Set ℝ}
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (e : rJ F (F.slice T) T 1 I U) (hzero : (0 : ℝ) ∈ I)
    (agZ : ∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x)
    (G : bY 3 U J)
    (d7 : ∀ x : U, ∀ v w : Qe (𝓡 3) x,
      (F.metric (T + 0 / 1)).inner (e.forward 0 hzero x.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward 0 hzero y.val) x v)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward 0 hzero y.val) x w) =
          (G.metric (T + 0 / 1)).inner x v w)
    (x : U) (v w : Qe (𝓡 3) x) :
    (G.metric T).inner x v w = (F.metric T).inner x.val
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x v)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice T).carrier) x w) := by
  have bDo :
      (⟨T + 0 / 1, fun y : U => e.forward 0 hzero y.val⟩ :
        (t : ℝ) × (U → (F.slice t).carrier)) =
          ⟨T, (Subtype.val : U → (F.slice T).carrier)⟩ := by
    apply Sigma.ext (by simp only [zero_div, add_zero])
    apply Function.hfunext rfl
    intro y y' hyy
    cases hyy
    exact agZ _ y.val y.property
  have hpull := congrArg (fun p : (t : ℝ) × (U → (F.slice t).carrier) =>
    (F.metric p.1).inner (p.2 x)
      (mfderiv (𝓡 3) (𝓡 3) p.2 x v) (mfderiv (𝓡 3) (𝓡 3) p.2 x w)) bDo
  exact (congrArg (fun t => (G.metric t).inner x v w)
    (show T + 0 / 1 = T by simp only [zero_div, add_zero])).symm.trans
      ((d7 x v w).symm.trans hpull)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.Proofs.je
open PoincareMT.je
theorem xvn
    (g : RiemannianMetric 3 cZ) (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {epsilon : ℝ} (he : 0 < epsilon) (cQ : epsilon ≤ 1 / 1200)
    {center : cZ} (N : ah5 epsilon⁻¹ center)
    (lZ : acF epsilon 0 (oP g N.coordinate)) :
    (0 : cZ) ∉ N.carrier := by
  intro htip
  obtain ⟨⟨q, s⟩, hs, htip⟩ := N.baW.symm ▸ htip
  obtain ⟨g1, D1, W, hW, hpW, hcoeff, it6⟩ :=
    xxp g D nY N q s hs.2 htip
  let D0 := D1.dkL (lN.ayN 0 zero_lt_one)
  obtain ⟨h0, h1, h2⟩ := pFN he
    (show epsilon ≤ 1 / 2 by linarith) _ lZ g1 D0 q hW hcoeff s hs.2 hpW
  obtain ⟨hang, mJ⟩ := xxq D0 q s
  exact xwA D0 D1 _ chK
    (pFc s) (iu3 0 zero_lt_one D0 q s)
    hang mJ he.le cQ h0 h1 h2 it6
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xO4
    (P : alX.{u})
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {C : l5.{u}}
    {base Q b c tau K : ℝ} (U : TopologicalSpace.Opens C.carrier)
    (hne : (U : Set C.carrier).Nonempty)
    (hbase : base ∈ H.generalized.interval) (kB : 0 < tau) (hb : b < -tau)
    (E : rJ F C base Q (Icc b 0) U)
    (e0 : abI H.generalized C base Q (Icc c 0) U)
    (aMu : ∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0), ∀ x ∈ U,
      E.forward s hs' x = H.history.forward (base + s / Q)
        ((H.generalized.aXf _).mp ⟨e0.forward s hs x⟩)
        (e0.forward s hs x))
    (kq : ∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U,
      |(F.connection (base + s / Q)).iQ (E.forward s hs x)| ≤ K * Q) :
    ∃ G : bY 3 U (Icc (-tau) 0),
      (∀ s (hs : s ∈ Icc (-tau) 0) (x : U),
        (∀ v w : Qe (𝓡 3) x,
          (G.metric s).inner x v w = E.abL s ⟨hb.le.trans hs.1, hs.2⟩ x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)) ∧
        (G.connection s).aF x =
          (F.connection (base + s / Q)).aF
            (E.forward s ⟨hb.le.trans hs.1, hs.2⟩ x.val) / Q ∧
        (G.connection s).iQ x =
          (F.connection (base + s / Q)).iQ
            (E.forward s ⟨hb.le.trans hs.1, hs.2⟩ x.val) / Q) ∧
      (∀ s ∈ Icc (-tau) 0, ∀ x : U, |(G.connection s).iQ x| ≤ K) ∧
      (∀ s (hs : s ∈ Icc c 0) (_hs' : s ∈ Icc (-tau) 0) (x : U),
        ∀ v w : Qe (𝓡 3) x,
          (G.metric s).inner x v w = e0.abL s hs x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)) := by
  obtain ⟨htime, e, hmap, d7, _hfuture, jVk⟩ :=
    pOh H hbase kB hb U.isOpen E e0 aMu
  obtain ⟨G, hG⟩ := lWB P kB U hne e
  have yA (s : ℝ) (hs : s ∈ Icc (-tau) 0) (x : U) :
      (∀ v w : Qe (𝓡 3) x,
        (G.metric s).inner x v w = E.abL s ⟨hb.le.trans hs.1, hs.2⟩ x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)) ∧
      (G.connection s).aF x =
        (F.connection (base + s / Q)).aF
          (E.forward s ⟨hb.le.trans hs.1, hs.2⟩ x.val) / Q ∧
      (G.connection s).iQ x =
        (F.connection (base + s / Q)).iQ
          (E.forward s ⟨hb.le.trans hs.1, hs.2⟩ x.val) / Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro v w
      exact ((hG s hs x).1 v w).trans (d7 s hs x.val x.property _ _)
    · rw [(hG s hs x).2.1, ← H.aBH _ (htime s hs), hmap s hs x.val x.property]
    · rw [(hG s hs x).2.2, ← H.dqx _ (htime s hs),
        hmap s hs x.val x.property]
  refine ⟨G, yA, ?_, ?_⟩
  · intro s hs x
    rw [(yA s hs x).2.2, abs_div, abs_of_pos E.iO]
    exact (div_le_iff₀ E.iO).mpr (kq s _ x.val x.property)
  · intro s hs hs' x v w
    exact ((hG s hs' x).1 v w).trans (jVk s hs hs' x.val x.property _ _)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem l1W
    (P : alX.{u}) {J : Set ℝ} {L : akC.{u} J}
    {G : uO.{u}} {b Q τ : ℝ} (hτ : 0 < τ)
    (U : TopologicalSpace.Opens L.rS.carrier)
    (hne : (U : Set L.rS.carrier).Nonempty)
    (e : abI G L.rS b Q (Icc (-τ) 0) U)
    (q : L.rS.carrier) (a b' : Fin 3) :
    Ql ℝ ∞ (azQ e q a b')
      (Icc (-τ) 0 ×ˢ ((extChartAt (𝓡 3) q).target ∩
        (extChartAt (𝓡 3) q).symm ⁻¹' U)) := by
  classical
  obtain ⟨F, hF⟩ := lWB P hτ U hne e
  let c := extChartAt (𝓡 3) q
  let W := c.target ∩ c.symm ⁻¹' (U : Set L.rS.carrier)
  let i := U.openPartialHomeomorphSubtypeCoe (show Nonempty U from ⟨⟨hne.choose, hne.choose_spec⟩⟩)
  let φ : E → U := i.symm ∘ c.symm
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) U.isOpen
  have hval {x : E} (hx : x ∈ W) : (φ x).val = c.symm x :=
    i.right_inv (by
      rw [U.openPartialHomeomorphSubtypeCoe_target]
      exact hx.2)
  have heq {x : E} (hx : x ∈ W) :
      (fun y => (φ y).val) =ᶠ[𝓝 x] c.symm :=
    Filter.mem_of_superset (hW.mem_nhds hx) (fun _ hy => hval hy)
  have hc {x : E} (hx : x ∈ W) : Qr (𝓡 3) (𝓡 3) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx.1).contMDiffAt
      (extChartAt_target_mem_nhds' hx.1)
  have hφ : Qh (𝓡 3) (𝓡 3) ∞ φ W := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (ContMDiffAt.subtypeVal_comp_iff U φ x).mp
    exact (hc hx).congr_of_eventuallyEq (heq hx)
  have hcoeff := F.lNC hW hφ
    contDiff_id (fun _ hs => hs)
    (EuclideanSpace.basisFun (Fin 3) ℝ a)
    (EuclideanSpace.basisFun (Fin 3) ℝ b')
  apply hcoeff.congr
  intro z hz
  have hp := (hφ z.2 hz.2).contMDiffAt (hW.mem_nhds hz.2)
  have hd := mfderiv_comp z.2
    ((contMDiff_subtype_val (n := ∞) (φ z.2)).mdifferentiableAt (by simp))
    (hp.mdifferentiableAt (by simp))
  have hdc := (heq hz.2).mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  change mfderiv (𝓡 3) (𝓡 3) (fun y => (φ y).val) z.2 = _ at hd
  have hm := (hF z.1 hz.1 (φ z.2)).1
    (mfderiv (𝓡 3) (𝓡 3) φ z.2 (EuclideanSpace.basisFun (Fin 3) ℝ a))
    (mfderiv (𝓡 3) (𝓡 3) φ z.2 (EuclideanSpace.basisFun (Fin 3) ℝ b'))
  have hv (v : E) :
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → L.rS.carrier) (φ z.2)
        (mfderiv (𝓡 3) (𝓡 3) φ z.2 v) =
      mfderiv (𝓡 3) (𝓡 3) c.symm z.2 v :=
    congrArg (fun A => A v) (hd.symm.trans hdc)
  rw [hv, hv, hval hz.2] at hm
  simpa only [azQ, dif_pos hz.1, c, id_eq] using hm.symm
theorem xMP
    (P : alX.{u}) {J : Set ℝ} {L : akC.{u} J}
    {G : uO.{u}} {b Q τ : ℝ} (hτ : 0 < τ)
    (U : TopologicalSpace.Opens L.rS.carrier)
    (hne : (U : Set L.rS.carrier).Nonempty)
    (e : abI G L.rS b Q (Icc (-τ) 0) U)
    (q : L.rS.carrier) (r : ℕ) (a b' : Fin 3) (z : ℝ × E)
    (hz : z.1 ∈ Icc (-τ) 0 ∧ z.2 ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm z.2 ∈ U) :
    iteratedFDeriv ℝ r (fun y => azQ e q a b' (z.1, y)) z.2 =
      (iteratedFDerivWithin ℝ r (azQ e q a b')
        (Icc (-τ) 0 ×ˢ (extChartAt (𝓡 3) q).target) z).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  exact jPg
    (l1W P hτ U hne e q a b')
    (uniqueDiffOn_Icc (neg_lt_zero.mpr hτ))
    ((continuousOn_extChartAt_symm q).isOpen_inter_preimage
      (isOpen_extChartAt_target q) U.isOpen)
    inter_subset_left hz.1 hz.2 (WithTop.coe_le_coe.mpr le_top)
section Convergence
variable (P : alX.{u}) {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
local instance : Qb C.limit.carrier.carrier :=
  C.limit.carrier.topologicalSpace
local instance : Qc E C.limit.carrier.carrier := C.limit.carrier.chartedSpace
local instance : Qd (𝓡 3) ∞ C.limit.carrier.carrier := C.limit.carrier.isManifold
include P
theorem jVa
    (hJ : UniqueDiffOn ℝ J) (q : C.limit.rS.carrier) (r : ℕ)
    {aYd : Set ℝ} (bMF : Qf aYd) (hKJ : aYd ⊆ J)
    {H : Set E} (hH : Qf H) (hHt : H ⊆ (extChartAt (𝓡 3) q).target)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ k : ℕ in atTop,
      aYd ⊆ Icc (-C.exhaustion.time k) 0 ∧
      (extChartAt (𝓡 3) q).symm '' H ⊆ C.exhaustion.space k ∧
      ∀ s ∈ aYd, ∀ y ∈ H, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ r
            (fun z => azQ (C.embedding k) q a b (s, z)) y -
          iteratedFDeriv ℝ r
            (fun z => d5.ahT C.limit.carrier q
              (fun t x v w => (C.limit.flow.metric t).inner x v w) a b (s, z)) y‖ <
          epsilon := by
  let c := extChartAt (𝓡 3) q
  have hc : Qf (c.symm '' H) :=
    hH.image_of_continuousOn ((continuousOn_extChartAt_symm q).mono hHt)
  obtain ⟨j, hj⟩ := C.aoZ hc
  have hdom : aYd ×ˢ H ⊆ {z | z ∈ aXr C.limit q ∧
      c.symm z.2 ∈ C.exhaustion.space j} := by
    intro z hz
    exact ⟨⟨hKJ hz.1, hHt hz.2⟩, hj ⟨z.2, hz.2, rfl⟩⟩
  obtain ⟨N, hjN, hN⟩ := xMQ
    C q j r (aYd ×ˢ H) (bMF.prod hH) hdom epsilon hepsilon
  filter_upwards [eventually_ge_atTop N,
    C.exhaustion.bJr aYd bMF hKJ] with k hk htime
  have oD : c.symm '' H ⊆ C.exhaustion.space k :=
    hj.trans (C.exhaustion.avu (hjN.trans hk))
  refine ⟨htime, oD, ?_⟩
  intro s hs y hy a b
  have hsource := xMP P
    (C.exhaustion.af7 k)
    (⟨C.exhaustion.space k, C.exhaustion.ak0 k⟩ :
      TopologicalSpace.Opens C.limit.rS.carrier)
    ⟨C.limit.base, C.exhaustion.aKG k⟩ (C.embedding k) q r a b (s, y)
    ⟨htime hs, hHt hy, oD ⟨y, hy, rfl⟩⟩
  have abE := flM
    (C.limit.flow.dSp q a b) hJ
    (isOpen_extChartAt_target q) (hKJ hs) (hHt hy)
    (show (r : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  rw [hsource]
  change ‖_ - iteratedFDeriv ℝ r
    (fun z => (C.limit.flow.metric s).inner (c.symm z)
      (mfderiv (𝓡 3) (𝓡 3) c.symm z (EuclideanSpace.basisFun (Fin 3) ℝ a))
      (mfderiv (𝓡 3) (𝓡 3) c.symm z (EuclideanSpace.basisFun (Fin 3) ℝ b))) y‖ < _
  rw [abE]
  exact (hN k hk).2 a b (s, y) ⟨hs, hy⟩
end Convergence
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xlj
    (P : alX.{u}) {F : kW.{u}} {a T kappa r : ℝ}
    (haT : a < T) (x : (F.slice T).carrier) (hr : 0 < r)
    (byH : r ≤ F.parameters.epsilon)
    (e : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
      ((F.metric T).ball x r))
    (agZ : ∀ hs y, y ∈ (F.metric T).ball x r → HEq (e.forward 0 hs y) y)
    (kq : ∀ s hs y, y ∈ (F.metric T).ball x r →
      (F.connection (T + s / 1)).iQ (e.forward s hs y) ≤ r⁻¹ ^ 2)
    (hinterior : ∀ (s : ℝ) (hs : s ∈ Icc (-r ^ 2) 0), s < 0 → a ≤ T + s / 1 →
      ∀ q : ℝ, 0 < q → q ≤ F.parameters.epsilon →
      ∀ d : rJ F (F.slice (T + s / 1)) (T + s / 1) 1
        (Icc (-q ^ 2) 0) ((F.metric (T + s / 1)).ball (e.forward s hs x) q),
        (∀ h y, y ∈ (F.metric (T + s / 1)).ball (e.forward s hs x) q →
          HEq (d.forward 0 h y) y) →
        (∀ u hu y, y ∈ (F.metric (T + s / 1)).ball (e.forward s hs x) q →
          (F.connection ((T + s / 1) + u / 1)).iQ
            (d.forward u hu y) ≤ q⁻¹ ^ 2) →
        ENNReal.ofReal (kappa * q ^ 3) ≤ m7 (F.metric (T + s / 1))
          ((F.metric (T + s / 1)).ball (e.forward s hs x) q)) :
    ENNReal.ofReal (kappa * r ^ 3) ≤
      m7 (F.metric T) ((F.metric T).ball x r) := by
  apply pEc
  intro theta lX
  let q := theta ^ 2 * r
  let R := theta * r
  let C := theta⁻¹
  have hq : 0 < q := mul_pos (sq_pos_of_pos lX.1) hr
  have hR : 0 < R := mul_pos lX.1 hr
  have xln : theta ^ 2 < 1 := by nlinarith only [lX.1, lX.2]
  have hqr : q < r := by
    simpa only [q, one_mul] using mul_lt_mul_of_pos_right xln hr
  have hRr : R < r := by
    simpa only [R, one_mul] using mul_lt_mul_of_pos_right lX.2 hr
  have hC : 1 < C := by
    change 1 < theta⁻¹
    rw [← one_div]
    exact (lt_div_iff₀ lX.1).mpr (by simpa only [one_mul] using lX.2)
  have hCpos : 0 < C := zero_lt_one.trans hC
  have hquot : R / C = q := by
    dsimp only [R, C, q]
    rw [div_inv_eq_mul]
    ring
  obtain ⟨s, hs, haS, aEm, xg⟩ :=
    xll haT hr hq hqr hC
  have hsI : s ∈ Icc (-r ^ 2) 0 := Ioo_subset_Icc_self hs
  let U : TopologicalSpace.Opens (F.slice T).carrier :=
    ⟨(F.metric T).ball x r, isOpen_Iio.preimage
      ((M36.cnk (F.metric T)).comp
        (continuous_const.prodMk continuous_id))⟩
  have hxU : x ∈ U := by
    change (F.metric T).edist x x < ENNReal.ofReal r
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hr
  have d7 := pEd P (neg_neg_of_pos (sq_pos_of_pos hr))
    (sq_nonneg r⁻¹) U ⟨x, hxU⟩ e agZ kq hsI xg
  let D := rH.aWD e U.isOpen s hsI
  have jG (y : (F.slice T).carrier) (hy : y ∈ D.source)
      (v : Qe (𝓡 3) y) :
      (F.metric T).inner y v v ≤ C ^ 2 * (F.metric (T + s / 1)).inner (D y)
        (mfderiv (𝓡 3) (𝓡 3) D y v) (mfderiv (𝓡 3) (𝓡 3) D y v) := by
    simpa only [D, rH.aWD, rJ.abL, one_mul]
      using (d7 y hy v).1
  have j4 (y : (F.slice T).carrier) (hy : y ∈ D.source)
      (v : Qe (𝓡 3) y) :
      (F.metric (T + s / 1)).inner (D y)
        (mfderiv (𝓡 3) (𝓡 3) D y v) (mfderiv (𝓡 3) (𝓡 3) D y v) ≤
          C ^ 2 * (F.metric T).inner y v v := by
    simpa only [D, rH.aWD, rJ.abL, one_mul]
      using (d7 y hy v).2
  have hT : T ∈ F.vO := by
    simpa only [zero_div, add_zero] using
      e.afN (mem_image_of_mem _ (show (0 : ℝ) ∈ Icc (-r ^ 2) 0 from
        ⟨by nlinarith only [sq_nonneg r], le_rfl⟩))
  have hcompact : Qf (closure ((F.metric T).ball x R)) :=
    (F.aLV T hT).of_isClosed_subset isClosed_closure (subset_univ _)
  have hsource : closure ((F.metric T).ball x R) ⊆ D.source :=
    (F.metric T).lOo x hr hRr
  have hcover := lVm (F.metric T) (F.metric (T + s / 1))
    D hCpos jG x hR hcompact hsource
  rw [hquot] at hcover
  let V := (F.metric (T + s / 1)).ball (e.forward s hsI x) q
  have hV : V ⊆ e.forward s hsI '' (U : Set (F.slice T).carrier) :=
    hcover.trans (image_mono (subset_closure.trans hsource))
  have hrange : ∀ u ∈ Icc (-q ^ 2) 0, s + 1 * u ∈ Icc (-r ^ 2) 0 := by
    intro u hu
    constructor <;> linarith only [hu.1, hu.2, aEm, hs.2]
  obtain ⟨d, iuO, iuP⟩ := jSL e U.isOpen s hsI hrange V hV kq
  have af3 : r⁻¹ ^ 2 ≤ q⁻¹ ^ 2 := pow_le_pow_left₀ (inv_pos.mpr hr).le
    ((inv_le_inv₀ hr hq).mpr hqr.le) 2
  have z9 := hinterior s hsI hs.2 (by simpa only [div_one] using haS)
    q hq (hqr.le.trans byH) d iuO
      (fun u hu y hy => (iuP u hu y hy).trans af3)
  have acM := pEe (F.metric T) (F.metric (T + s / 1))
    D hCpos jG j4 x hR hcompact hsource
  rw [hquot] at acM
  have hball : (F.metric T).ball x R ⊆ (F.metric T).ball x r :=
    subset_closure.trans hsource
  have hbound := z9.trans (acM.trans (mul_le_mul' le_rfl (measure_mono hball)))
  have hcancel : ENNReal.ofReal (theta ^ 3) * ENNReal.ofReal C ^ 3 = 1 := by
    rw [← ENNReal.ofReal_pow hCpos.le,
      ← ENNReal.ofReal_mul (pow_nonneg lX.1.le 3)]
    have heq : theta ^ 3 * C ^ 3 = 1 := by
      dsimp only [C]
      field_simp [lX.1.ne']
    rw [heq, ENNReal.ofReal_one]
  calc
    ENNReal.ofReal (kappa * theta ^ 9 * r ^ 3) =
        ENNReal.ofReal (theta ^ 3) * ENNReal.ofReal (kappa * q ^ 3) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg lX.1.le 3)]
      congr 1
      dsimp only [q]
      ring
    _ ≤ ENNReal.ofReal (theta ^ 3) * (ENNReal.ofReal C ^ 3 *
        m7 (F.metric T) ((F.metric T).ball x r)) :=
      mul_le_mul_right hbound _
    _ = _ := by rw [← mul_assoc, hcancel, one_mul]
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aKp
theorem xnq
    (hC : kD.{u}) (F : kW.{u})
    {J : Set ℝ} (a5O : aIo F J)
    {T : ℝ} (hTJ : T ∈ J) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier]
    {C : l5.{u}} {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale I U) {x : C.carrier} (hx : x ∈ U)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (hv : origin + b / scale ∈ Ico (F.event T hT).kQ T)
    (q : (F.slice (F.event T hT).kQ).carrier)
    (ao4 : e.forward b hb x =
      (F.event T hT).abr ⟨origin + b / scale, hv⟩ q)
    (ana : q ∈ (F.event T hT).acu)
    {i : Fin (F.event T hT).w6}
    (kS : (connectedComponent ((F.event T hT).abT.map q) ∩
      ((F.event T hT).caps i).carrier).Nonempty) :
    ¬ auT F (origin + a / scale) (e.forward a ha x) := by
  intro hpos
  have yP := Proofs.wI.iuZ e hx ha hb hab hpos
  rw [ao4] at yP
  exact pEN hC F a5O hTJ hT
    ⟨origin + b / scale, hv⟩ q ana kS yP
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.je
theorem pLI
    (hC : kD.{u})
    {F : kW.{u}} {G : uO.{u}}
    (H : aG8 G F)
    {J : Set ℝ} (a5O : aIo F J)
    {T : ℝ} (hTJ : T ∈ J) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier]
    (q : G.alS) (x : (G.box q).carrier.carrier)
    (exn : T ∈ (G.box q).interval)
    (v : Ico (F.event T hT).kQ T) (cgu : v.val ∈ (G.box q).interval)
    {i : Fin (F.event T hT).w6}
    (kS : (connectedComponent
      (H.forward T (ba0 G q exn) ((G.box q).forward T exn x)) ∩
      ((F.event T hT).caps i).carrier).Nonempty) :
    ¬ auT F v.val
      (H.forward v.val (ba0 G q cgu)
        ((G.box q).forward v.val cgu x)) := by
  let E := F.event T hT
  let pre := (E.abr v).symm
    (H.forward v.val (ba0 G q cgu) ((G.box q).forward v.val cgu x))
  have ana : pre ∈ E.acu := interior_subset
    (H.aVR q T exn hT v.val cgu v.property x)
  have aGe := H.aY5 q T exn hT v.val cgu v.property x
  have xIv : (connectedComponent (E.abT.map pre) ∩
      (E.caps i).carrier).Nonempty := by
    rw [aGe]
    exact kS
  have hnot := aKp.pEN
    hC F a5O hTJ hT v pre ana xIv
  simpa only [pre, E, Diffeomorph.apply_symm_apply] using hnot
theorem xIw
    (hC : kD.{u})
    {F : kW.{u}} {G : uO.{u}}
    (H : aG8 G F)
    {J : Set ℝ} (a5O : aIo F J)
    {C : l5.{u}} {origin a : ℝ}
    (U : TopologicalSpace.Opens C.carrier)
    (hcompact : Qf (U : Set C.carrier))
    (hconnected : IsConnected (U : Set C.carrier)) (x0 : U)
    (e : rJ F C origin 1 (Icc a 0) U)
    (ha : a < 0) (l0g : origin + a / 1 ∈ J)
    (ahL : origin + a / 1 ∈ F.lG)
    [Nonempty (F.slice (origin + a / 1)).carrier]
    {i : Fin (F.event (origin + a / 1) ahL).w6}
    (kS : (connectedComponent (e.forward a ⟨le_rfl, ha.le⟩ x0.val) ∩
      ((F.event (origin + a / 1) ahL).caps i).carrier).Nonempty)
    (q : G.alS) (x : (G.box q).carrier.carrier)
    (jUB : origin + a / 1 ∈ (G.box q).interval)
    (v : Ico (F.event (origin + a / 1) ahL).kQ (origin + a / 1))
    (cgu : v.val ∈ (G.box q).interval)
    {s : ℝ} (hs : s ∈ Ioc a 0)
    (dqL : origin + s / 1 ∈ (G.box q).interval)
    (hfree : Disjoint F.lG (Ioc (origin + a / 1) (origin + s / 1)))
    (hpost : H.forward (origin + s / 1) (ba0 G q dqL)
      ((G.box q).forward (origin + s / 1) dqL x) ∈
        e.forward s ⟨hs.1.le, hs.2⟩ '' (U : Set C.carrier)) :
    ¬ auT F v.val
      (H.forward v.val (ba0 G q cgu)
        ((G.box q).forward v.val cgu x)) := by
  have haI : a ∈ Icc a 0 := ⟨le_rfl, ha.le⟩
  have hsI : s ∈ Icc a 0 := ⟨hs.1.le, hs.2⟩
  have hbs : origin + a / 1 < origin + s / 1 := by
    simp only [div_one]
    linarith [hs.1]
  have htime : Icc (origin + a / 1) (origin + s / 1) ⊆ F.vO :=
    F.aJc.out (e.afN (mem_image_of_mem _ haI))
      (e.afN (mem_image_of_mem _ hsI))
  let slab := F.am3 _ _ hbs htime hfree
  obtain ⟨z, hz, xIx⟩ := hpost
  have adD : H.forward (origin + a / 1) (ba0 G q jUB)
      ((G.box q).forward (origin + a / 1) jUB x) = e.forward a haI z := by
    apply (show Function.Injective (slab.transport
      ⟨origin + a / 1, ⟨le_rfl, hbs.le⟩⟩ ⟨origin + s / 1, ⟨hbs.le, le_rfl⟩⟩) from
        (slab.identify ⟨origin + s / 1, ⟨hbs.le, le_rfl⟩⟩).injective.comp
          (slab.identify ⟨origin + a / 1, ⟨le_rfl, hbs.le⟩⟩).symm.injective)
    have hH := H.aNd q _ _ hbs htime hfree _ _
      ⟨le_rfl, hbs.le⟩ ⟨hbs.le, le_rfl⟩ jUB dqL x
    have he := e.aNd _ _ hbs htime hfree a haI s hsI
      ⟨le_rfl, hbs.le⟩ ⟨hbs.le, le_rfl⟩ z hz
    exact hH.trans (xIx.symm.trans he.symm)
  have l0h : e.forward a haI z ∈
      connectedComponent (e.forward a haI x0.val) := by
    rw [← dUF e U.isOpen hcompact hconnected a haI x0.property]
    exact mem_image_of_mem _ hz
  apply pLI hC H a5O l0g ahL
    q x jUB v cgu (i := i)
  rw [adD, ← connectedComponent_eq l0h]
  exact kS
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
open Proofs.wI
theorem pL9
    (P : aBn.{u}) {K : agd}
    (p : afC K) {B : ℝ} (hB : 1 ≤ B) :
    Nonempty (bvJ.{u} 3 (wO (p.i + 1))
      (aPZ p / (4 * p.setup.epsilon))
      (p.kappa (Fin.last p.i) * bJB B (p.r (Fin.last p.i)) ^ 3 / 8)) := by
  have hH : 0 < wO (p.i + 1) :=
    (by norm_num : (0 : ℝ) < 1 / 32).trans_le (bro _)
  have aed : 0 < aPZ p := by unfold aPZ; positivity
  have hl0 : 0 < aPZ p / (4 * p.setup.epsilon) :=
    div_pos aed (mul_pos (by norm_num) p.setup.epsilon_pos)
  have jD := jUL hB (p.r_pos (Fin.last p.i))
  have aaS := p.aqS (Fin.last p.i)
  exact P.pMa _ _ _ hH hl0 (by positivity)
theorem xIu
    (P : aBn.{u}) {K : agd}
    (p : afC K) {V : ℝ}
    (uniform : bvJ.{u} 3 (wO (p.i + 1))
      (aPZ p / (4 * p.setup.epsilon)) V)
    {F : kW.{u}} {T r : ℝ} {hT : 0 < T} {hTF : T ∈ F.vO}
    {x : (F.slice T).carrier} (H : cJ5 T hT hTF x r)
    (hr : 0 < r) (c2t : r ≤ p.setup.epsilon)
    (bnb : blj H.e9.geometry.toacL T
      (wO (p.i - 1))
      ((H.e9.geometry.ag2 T).identification H.center).val)
    (avZ : bnb.barrier = aPZ p)
    (region : dUS H.e9.geometry.toacL T
      (wO (p.i - 1))
      ((H.e9.geometry.ag2 T).identification H.center).val bnb)
    {tau : ℝ} (kB : p.setup.epsilon ^ 2 ≤ tau)
    (exq : tau ≤ T - wO (p.i - 1))
    (ecE : tau ≤ wO (p.i + 1))
    (htime : T - tau ∈ interior H.e9.history.generalized.interval)
    (A : Set (H.e9.geometry.toacL.slices (T - tau)).Point)
    (hA : IsOpen A) (hne : A.Nonempty)
    (z9 : ENNReal.ofReal V ≤ m7
      (H.e9.geometry.toacL.slices (T - tau)).abN A)
    (arf : ∀ q ∈ closure A,
      ∃ path : zH H.e9.geometry.toacL T 0 tau
        ((H.e9.geometry.ag2 T).identification H.center).val q.val,
        ag5 H.e9.geometry.toacL path ≤ aPZ p / 2) :
    ENNReal.ofReal ((uniform.kappa / 8) * r ^ 3) ≤
      m7 (F.metric T) ((F.metric T).ball x r) := by
  have gIm : 0 < tau := (sq_pos_of_pos p.setup.epsilon_pos).trans_le kB
  have a8C : 0 < wO (p.i + 1) :=
    (by norm_num : (0 : ℝ) < 1 / 32).trans_le (bro _)
  have alq : 0 < aPZ p := by unfold aPZ; positivity
  have xIV : 0 < aPZ p / (4 * p.setup.epsilon) :=
    div_pos alq (mul_pos (by norm_num) p.setup.epsilon_pos)
  have hbelow : aPZ p / 2 < bnb.barrier := by rw [avZ]; linarith
  have xIW : p.setup.epsilon ≤ Real.sqrt tau := by
    nlinarith [Real.sq_sqrt gIm.le, Real.sqrt_nonneg tau, p.setup.epsilon_pos]
  have aiA : aPZ p / 2 ≤
      2 * (aPZ p / (4 * p.setup.epsilon)) * Real.sqrt tau := by
    calc
      aPZ p / 2 =
          (2 * (aPZ p / (4 * p.setup.epsilon))) * p.setup.epsilon := by
        field_simp [p.setup.epsilon_pos.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left xIW (mul_pos (by norm_num) xIV).le
  have aao : (r / 2) ^ 2 ≤ tau := by nlinarith [p.setup.epsilon_pos]
  let ball := Proofs.M15.fYn H.e9.geometry P.m13 H.center
    (half_pos hr) H.cylinder H.afN H.based H.curvature
  obtain ⟨E, ⟨Q⟩⟩ := xIB P.m12 P.m14
    H.e9.geometry.toacL
    ((H.e9.geometry.ag2 T).identification H.center)
    ball H.dBv bnb region gIm exq ecE
    aao htime (by positivity : 0 ≤ aPZ p / 2) hbelow aiA
    A hA hne z9 arf
  have h := H.e9.pMb uniform P H.agF H.center
    (half_pos hr) H.cylinder H.afN H.based H.curvature E Q rfl
  simpa only [H.bfG] using h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem jUV
    (P : alX.{u}) {F : kW.{u}} {T b : ℝ}
    (hb : b < 0) (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hcompact : Qf (U : Set (F.slice T).carrier))
    (hconnected : IsConnected (U : Set (F.slice T).carrier)) (x : U)
    (e : rJ F (F.slice T) T 1 (Icc b 0) U)
    (based : ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y)
    (mo : auT F T x.val) :
    ∃ a ∈ Ico b 0, ∃ G : bY 3 U (Icc (T + a) T),
      ∃ d : rJ F (F.slice T) T 1 (Icc a 0) U,
        (∀ s hs hse y, d.forward s hs y = e.forward s hse y) ∧
        (∀ hs y, y ∈ U → HEq (d.forward 0 hs y) y) ∧
        (∀ s (hs : s ∈ Icc a 0) (y : U),
          (∀ v w : Qe (𝓡 3) y,
            (F.metric (T + s / 1)).inner (d.forward s hs y.val)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => d.forward s hs z.val) y v)
              (mfderiv (𝓡 3) (𝓡 3) (fun z : U => d.forward s hs z.val) y w) =
                (G.metric (T + s / 1)).inner y v w) ∧
          (G.connection (T + s / 1)).aF y =
            (F.connection (T + s / 1)).aF (d.forward s hs y.val) ∧
          (G.connection (T + s / 1)).iQ y =
            (F.connection (T + s / 1)).iQ (d.forward s hs y.val)) ∧
        (∀ t ∈ Icc (T + a) T, ∀ y : U, ∀ v w : Qe (𝓡 3) y,
          0 ≤ (G.connection t).jW y v w v w) ∧
        (∀ s ∈ Ico b a, ∀ (hs : s ∈ Icc b 0) (y : U),
          ¬ auT F (T + s / 1) (e.forward s hs y.val)) ∧
        (a = b ∨ ∀ (ha : a ∈ Icc a 0) (y : U),
          ¬ auT F (T + a / 1) (d.forward a ha y.val)) := by
  obtain ⟨a, ha, G0, d, hagree, agZ, yA, hstart, aw7, aeP, ece⟩ :=
    aKp.xob P hb U hcompact hconnected x e based mo
  have hI : Icc (T + (a - T)) T ⊆ Icc a T := by
    simpa only [add_sub_cancel] using (Subset.refl (Icc a T))
  let G : bY 3 U (Icc (T + (a - T)) T) := {
    metric := G0.metric
    connection := G0.connection
    interval := ordConnected_Icc
    nontrivial := ⟨a, by simpa only [add_sub_cancel] using
      (show               a ∈ Icc a T from ⟨le_rfl, ha.2.le⟩), T,
      by simpa only [add_sub_cancel] using (show T ∈ Icc a T from ⟨ha.2.le, le_rfl⟩), ha.2.ne⟩
    smooth := G0.smooth.mono (prod_mono hI Subset.rfl)
    equation := fun t ht y v w => (G0.equation t (hI ht) y v w).mono hI }
  refine ⟨a - T, ⟨by linarith only [ha.1], sub_neg.mpr ha.2⟩,
    G, d, hagree, agZ, yA, ?_, aeP, ?_⟩
  · intro t ht y v w
    have ht' : t ∈ Icc a T := hI ht
    rcases eq_or_lt_of_le ht'.1 with hta | hta
    · subst t
      exact hstart y v w
    · exact (G0.connection t).jf6 y
        (fun v w hv hw hvw => (aw7 t ⟨hta, ht'.2⟩ y v w ⟨hv, hw, hvw⟩).le) v w
  · rcases ece with ahL | cRB
    · exact Or.inl (by linarith only [ahL])
    · exact Or.inr (fun _ y => cRB y)
theorem jUW
    {F : kW.{u}} {T a b : ℝ}
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hcompact : Qf (U : Set (F.slice T).carrier))
    (hconnected : IsConnected (U : Set (F.slice T).carrier))
    (e : rJ F (F.slice T) T 1 (Icc b 0) U)
    (d : rJ F (F.slice T) T 1 (Icc a 0) U)
    (hb : b ≤ 0)
    (hagree : ∀ s hs hse y, d.forward s hs y = e.forward s hse y)
    (ece : a = b ∨ ∀ (ha : a ∈ Icc a 0) (y : U),
      ¬ auT F (T + a / 1) (d.forward a ha y.val))
    (ahL : T + b / 1 = 0 ∨ ∃ hT : T + b / 1 ∈ F.lG,
      ∀ [Nonempty (F.slice (T + b / 1)).carrier],
        ∃ i : Fin (F.event (T + b / 1) hT).w6,
          (e.forward b ⟨le_rfl, hb⟩ '' (U : Set (F.slice T).carrier) ∩
            ((F.event (T + b / 1) hT).caps i).carrier).Nonempty) :
    ∀ (ha : a ∈ Icc a 0) (y : U), T + a / 1 = 0 ∨
      ¬ auT F (T + a / 1) (d.forward a ha y.val) ∨
      ∃ hT : T + a / 1 ∈ F.lG,
        ∀ [Nonempty (F.slice (T + a / 1)).carrier],
          ∃ i : Fin (F.event (T + a / 1) hT).w6,
            (connectedComponent (d.forward a ha y.val) ∩
              ((F.event (T + a / 1) hT).caps i).carrier).Nonempty := by
  intro ha y
  rcases ece with hab | cRB
  · subst a
    rcases ahL with hzero | ⟨hT, kS⟩
    · exact Or.inl hzero
    · refine Or.inr (Or.inr ⟨hT, ?_⟩)
      intro hn
      obtain ⟨i, hi⟩ := kS
      refine ⟨i, ?_⟩
      rw [hagree b ha ⟨le_rfl, hb⟩ y.val,
        ← je.dUF e U.isOpen hcompact hconnected
          b ⟨le_rfl, hb⟩ y.property]
      exact hi
  · exact Or.inr (Or.inl (cRB ha y))
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open M36 PoincareMT.Proofs.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xoA
    {M : Type u} [Qb M] [Qc E M] [Qd (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g) (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 200) (theta : aZ) :
    ∃ a b : Qe (𝓡 2) theta,
      0 < D.jW (N.cO (theta, 0))
        (mfderiv (𝓡 2) (𝓡 3) (fun theta => N.cO (theta, 0)) theta a)
        (mfderiv (𝓡 2) (𝓡 3) (fun theta => N.cO (theta, 0)) theta b)
        (mfderiv (𝓡 2) (𝓡 3) (fun theta => N.cO (theta, 0)) theta a)
        (mfderiv (𝓡 2) (𝓡 3) (fun theta => N.cO (theta, 0)) theta b) := by
  let D0 := lN.eUl 0 (by norm_num)
  obtain ⟨g1, D1, U, hU, h0, hdomain, hcoeff, hb0, hb1, hb2⟩ :=
    xoB N theta D0
  have hz : lN.wP.symm ((0, 0) : n6) = 0 := by
    exact lN.wP.symm.map_zero
  have he (v w : E) :
      (lN.ayN 0 (by norm_num)).inner 0
        (chK v) (chK w) = inner ℝ v w := by
    convert! pFc 0 v w using 1
    exact congrArg (fun y : E =>
      (lN.ayN 0 (by norm_num)).jd y
        (chK v) (chK w)) hz.symm
  have hnormal (v w : E) : D0.aeZ v w 0 = 0 := by
    simpa only [hz] using iu3 0 (by norm_num) D0 theta 0 v w
  have aek : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have he0 : chK (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      (Real.sqrt 2)⁻¹ • EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
    simpa only [Fin.reduceEq, if_false] using jS3 0
  have he1 : chK (EuclideanSpace.basisFun (Fin 3) ℝ 1) =
      (Real.sqrt 2)⁻¹ • EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
    simpa only [Fin.reduceEq, if_false] using jS3 1
  have oq := xoC D0 theta 0
    (Real.sqrt 2)⁻¹ aek chK he0 he1
  rw [hz] at oq
  let e0 := chK (EuclideanSpace.basisFun (Fin 3) ℝ 0)
  let e1 := chK (EuclideanSpace.basisFun (Fin 3) ℝ 1)
  have mo : 0 < D1.jW 0 e0 e1 e0 e1 := by
    exact lt_trans (by norm_num : (0 : ℝ) < 1 / 4)
      (xoD D0 D1 0 chK he hnormal
        oq N.epsilon_pos.le cQ hb0 hb1 hb2)
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have pFd := bmU N hzero
  have hpull := D1.cqU (cnj N)
    (a9g N theta 0 pFd)
    (by
      filter_upwards [(bjo N 0).mem_nhds pFd] with x hx
      exact chv N theta 0 hx)
    (by
      filter_upwards [hU.mem_nhds h0] with x hx
      intro v w
      exact congrArg (fun B => B v w) (hcoeff x hx)) e0 e1 e0 e1
  rw [hpull, cnj, ppI] at mo
  have ach := (mul_pos_iff_of_pos_left N.aiy).mp mo
  have heq := D.bdj N.connection (f := id)
    isOpen_univ contMDiff_id.contMDiffOn
    (fun x _ v w => by simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply])
    (mem_univ (aku N theta 0 0))
    (mfderiv (𝓡 3) (𝓡 3) (aku N theta 0) 0 e0)
    (mfderiv (𝓡 3) (𝓡 3) (aku N theta 0) 0 e1)
    (mfderiv (𝓡 3) (𝓡 3) (aku N theta 0) 0 e0)
    (mfderiv (𝓡 3) (𝓡 3) (aku N theta 0) 0 e1)
  simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] at heq
  have adD := heq.symm ▸ ach
  have fW4 : ahr e0 = 0 := by
    dsimp only [e0]
    rw [he0, map_smul, bXy]
    norm_num [oK]
  have xoE : ahr e1 = 0 := by
    dsimp only [e1]
    rw [he1, map_smul, bXy]
    norm_num [oK]
  refine ⟨mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) theta).symm 0
      (aDs e0),
    mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) theta).symm 0
      (aDs e1), ?_⟩
  rw [pFe N theta e0 fW4,
    pFe N theta e1 xoE]
  let v0 : E := mfderiv (𝓡 3) (𝓡 3) (aku N theta 0) 0 e0
  let v1 : E := mfderiv (𝓡 3) (𝓡 3) (aku N theta 0) 0 e1
  have hpoint := congrArg (fun x : M => D.jW x v0 v1 v0 v1)
    (cJg N theta 0)
  exact hpoint ▸ adD
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xo1
    {S : kW.{u}} {C : l5.{u}}
    {b Q : ℝ} {I : Set ℝ} (V : TopologicalSpace.Opens C.carrier)
    (e : rJ S C b Q I V) (s : ℝ) (hs : s ∈ I) (q : V)
    (g : RiemannianMetric 3 V)
    (d7 : ∀ (y : V) (v w : Qe (𝓡 3) y),
      g.inner y v w = e.abL s hs y.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → C.carrier) y v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → C.carrier) y w)) :
    ∃ oF : Qm (𝓡 3) (𝓡 3) V (S.slice (b + s / Q)).carrier ∞,
      oF.source = univ ∧ (∀ y : V, oF y = e.forward s hs y.val) ∧
        ∀ (y : V) (v w : Qe (𝓡 3) y),
          g.inner y v w = (ac3 (S.metric (b + s / Q)) Q e.iO).inner
            (oF y) (mfderiv (𝓡 3) (𝓡 3) oF y v) (mfderiv (𝓡 3) (𝓡 3) oF y w) := by
  obtain ⟨oF, hsource, alb⟩ :=
    Proofs.je.jS8 V e s hs q
  refine ⟨oF, hsource, alb, ?_⟩
  intro y v w
  have hmap : (oF : V → (S.slice (b + s / Q)).carrier) =
      fun z : V => e.forward s hs z.val := funext alb
  have hf := (e.aa6 s hs y.val y.property).contMDiffAt
    (V.isOpen.mem_nhds y.property)
  have hd := mfderiv_comp y (hf.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) y).mdifferentiableAt (by simp))
  change mfderiv (𝓡 3) (𝓡 3) (fun z : V => e.forward s hs z.val) y = _ at hd
  change g.inner y v w = Q * (S.metric (b + s / Q)).inner (oF y)
    (mfderiv (𝓡 3) (𝓡 3) oF y v) (mfderiv (𝓡 3) (𝓡 3) oF y w)
  rw [hmap, hd]
  exact d7 y v w
theorem xo2
    {M : Type u} {N : Type v} {X : Type w}
    [Qb M] [Qc E M]
    [Qb N] [Qc E N]
    [Qb X] [Qc E X]
    (phi : Qm (𝓡 3) (𝓡 3) X M ∞)
    (oF : Qm (𝓡 3) (𝓡 3) M N ∞) (alb : oF.source = univ) :
    (phi.trans oF).source = phi.source := by
  ext x
  change (x ∈ phi.source ∧ phi x ∈ oF.source) ↔ x ∈ phi.source
  rw [alb]
  simp only [mem_univ, and_true]
theorem xo3
    {M : Type u} {N : Type v} {X : Type w}
    [Qb M] [Qc E M] [Qd (𝓡 3) ∞ M]
    [Qb N] [Qc E N] [Qd (𝓡 3) ∞ N]
    [Qb X] [Qc E X] [Qd (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (phi : Qm (𝓡 3) (𝓡 3) X M ∞)
    (oF : Qm (𝓡 3) (𝓡 3) M N ∞) (alb : oF.source = univ)
    (d7 : ∀ (y : M) (v w : Qe (𝓡 3) y),
      g.inner y v w = h.inner (oF y)
        (mfderiv (𝓡 3) (𝓡 3) oF y v) (mfderiv (𝓡 3) (𝓡 3) oF y w))
    (c : Qm (𝓡 3) (𝓡 3) X E ∞)
    (m : ℕ) {x : E} (hx : x ∈ (phi.symm.trans c).target) :
    iteratedFDeriv ℝ m (h.c7 ((phi.trans oF) ∘ c.symm)) x =
      iteratedFDeriv ℝ m (g.c7 (phi ∘ c.symm)) x := by
  have heq : h.c7 ((phi.trans oF) ∘ c.symm)
      =ᶠ[𝓝 x] g.c7 (phi ∘ c.symm) := by
    filter_upwards [(phi.symm.trans c).open_target.mem_nhds hx] with y hy
    have hA := (phi.symm.trans c).contMDiffOn_invFun.contMDiffAt
      ((phi.symm.trans c).open_target.mem_nhds hy)
    have hf := oF.contMDiffOn_toFun.contMDiffAt
      (oF.open_source.mem_nhds (show phi (c.symm y) ∈ oF.source by rw [alb]; trivial))
    exact rH.fUR g h
      (hf.mdifferentiableAt (by simp)) (hA.mdifferentiableAt (by simp))
      (Filter.EventuallyEq.refl _ _) (fun v w => (d7 _ v w).symm)
  exact (heq.iteratedFDeriv ℝ m).self_of_nhds
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xs5
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants)
    {F₀ : kW.{u}} (O : adG F₀)
    (awR : F₀.n5 = S.setup.n5)
    (aPY : F₀.aj5 = S.constants)
    (hC : F₀.parameters.C = S.setup.C)
    {base τ r Q₀ : ℝ}
    (hBase : base ∈ Ico (wO p.i) O.H)
    (hτ₀ : 0 ≤ τ)
    (aN1 : 64 * (τ + 1) ≤ Q₀)
    (aAE : B.bo6 ≤ Q₀)
    (aCi : r⁻¹ ^ 2 ≤ Q₀)
    (awX : ai7 F₀)
    (auz : apl
      F₀ (abg O ∩ Iio base) r)
    (aGp : ∀ u ∈ abg O ∩
      Ico (wO (p.i - 1)) O.H,
      F₀.parameters.delta u ≤ B.delta S.setup.n5 S.constants)
    (P : aBn.{u})
    {W : al9 F₀}
    (H : apc W)
    {C₀ : l5.{u}}
    (hτ : 0 < τ)
    (U : TopologicalSpace.Opens C₀.carrier)
    (e : abI H.generalized C₀ base Q₀
      (Icc (-τ) 0) (U : Set C₀.carrier))
    (F : bY 3 U (Icc (-τ) 0))
    (htime : ∀ s ∈ Icc (-τ) 0,
      base + s / Q₀ ∈ H.generalized.interval)
    (hnorm : ∀ (s : ℝ) (hs : s ∈ Icc (-τ) 0) (x : U),
      (F.connection s).iQ x =
        (H.generalized.connection (base + s / Q₀)).iQ
          (e.forward s hs x.val) / Q₀)
    {R L eta : ℝ} (hL : 1 ≤ L)
    (bGm : ∀ x : C₀.carrier, x ∈ (U : Set C₀.carrier) →
      bee e x 0 ≤ L)
    (bCI : aTJ S B * L * τ ≤ 1 / 4)
    (jh : 0 < eta)
    (bT5 : bP8 (4 * L / 3) eta ≤ Q₀)
    (C : bm7 (F.metric 0) R) :
    (∀ s ∈ Icc (-τ) 0, base + s / Q₀ ∈ H.generalized.interval) ∧
      ∀ s ∈ Icc (-τ) 0, ∀ y ∈ C.chart '' Metric.ball 0 R,
        (F.connection s).iQ y ≤
          13 * max (4 * L / 3) 1 := by
  have bOD : 0 < τ := lt_of_le_of_ne hτ₀ (Ne.symm (ne_of_gt hτ))
  refine ⟨htime, ?_⟩
  intro s hs y hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hx : (C.chart z).val ∈ (U : Set C₀.carrier) := (C.chart z).property
  have z8 := pFF S B p O
    awR aPY hC hBase bOD.le aN1 aAE aCi awX
    auz aGp P H e hx hL (bGm (C.chart z).val hx) bCI
    jh bT5 s hs
  have kq :
      |(H.generalized.connection (base + s / Q₀)).iQ
          (e.forward s hs (C.chart z).val)| ≤
        (13 * max (4 * L / 3) 1) * Q₀ := by
    simpa only [uO.aPX,
      abI.aaF] using z8.1
  rw [hnorm s hs (C.chart z)]
  apply (div_le_iff₀ e.iO).2
  exact (le_abs_self _).trans kq
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
private noncomputable def xsO
    {C : l5.{u}} (U : TopologicalSpace.Opens C.carrier) (p : U) :
    Qm (𝓡 3) (𝓡 3) U C.carrier ∞ := by
  let e := U.openPartialHomeomorphSubtypeCoe ⟨p⟩
  have hi : Qh (𝓡 3) (𝓡 3) ∞ e.symm e.target := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target x).mp
    apply contMDiffWithinAt_id.congr_of_mem _ hx
    intro y hy
    exact e.right_inv hy
  exact {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := hi }
private theorem xsP
    {C : l5.{u}} (U : TopologicalSpace.Opens C.carrier)
    (S : ℝ → l5.{u}) {a b : ℝ} (hab : a = b)
    (e : Qm (𝓡 3) (𝓡 3) U (S a).carrier ∞) :
    ∃ j : Qm (𝓡 3) (𝓡 3) U (S b).carrier ∞,
      j.source = e.source ∧
      (⟨b, fun x : U => j x⟩ : (t : ℝ) × (U → (S t).carrier)) =
        ⟨a, fun x : U => e x⟩ := by
  cases hab
  exact ⟨e, rfl, rfl⟩
private theorem pGy
    {S : kW.{u}} {C : l5.{u}} {b Q : ℝ} {I : Set ℝ}
    (U : TopologicalSpace.Opens C.carrier) (p : U)
    (e : rJ S C b Q I U) (h0 : (0 : ℝ) ∈ I) :
    ∃ j : Qm (𝓡 3) (𝓡 3) U (S.slice b).carrier ∞,
      j.source = univ ∧
      (⟨b, fun x : U => j x⟩ : (t : ℝ) × (U → (S.slice t).carrier)) =
        ⟨b + 0 / Q, fun x : U => e.forward 0 h0 x.val⟩ := by
  let a := (xsO U p).trans (rH.aWD e U.isOpen 0 h0)
  obtain ⟨j, hsource, hmap⟩ := xsP U S.slice (by simp : b + 0 / Q = b) a
  refine ⟨j, hsource.trans ?_, hmap⟩
  ext x
  change (x ∈ (univ : Set U) ∧ x.val ∈ U) ↔ x ∈ (univ : Set U)
  simp only [mem_univ, true_and, iff_true]
  exact x.property
noncomputable def bXS
    {S : kW.{u}} {C : l5.{u}} {b Q : ℝ} {I : Set ℝ}
    (U : TopologicalSpace.Opens C.carrier) (p : U)
    (e : rJ S C b Q I U) (h0 : (0 : ℝ) ∈ I) :
    Qm (𝓡 3) (𝓡 3) U (S.slice b).carrier ∞ :=
  (pGy U p e h0).choose
theorem fmT
    {S : kW.{u}} {C : l5.{u}} {b Q : ℝ} {I : Set ℝ}
    (U : TopologicalSpace.Opens C.carrier) (p : U)
    (e : rJ S C b Q I U) (h0 : (0 : ℝ) ∈ I) :
    let j := bXS U p e h0
    j.source = univ ∧ j.target = range (fun x : U => j x) ∧
      (⟨b, fun x : U => j x⟩ : (t : ℝ) × (U → (S.slice t).carrier)) =
        ⟨b + 0 / Q, fun x : U => e.forward 0 h0 x.val⟩ := by
  let j := bXS U p e h0
  have hj := (pGy U p e h0).choose_spec
  refine ⟨hj.1, ?_, hj.2⟩
  have ht := j.toPartialEquiv.image_source_eq_target
  have hsource : j.source = univ := hj.1
  rw [hsource, image_univ] at ht
  exact ht.symm
theorem jTg
    {S : kW.{u}} {C : l5.{u}} {b Q : ℝ} {I J : Set ℝ}
    (U : TopologicalSpace.Opens C.carrier) (p : U)
    (e : rJ S C b Q I U) (h0 : (0 : ℝ) ∈ I)
    (F : bY 3 U J)
    (d7 : ∀ (x : U) (v w : TangentSpace (𝓡 3) x),
      (F.metric 0).inner x v w = e.abL 0 h0 x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w))
    (hnorm : ∀ x : U, (F.connection 0).iQ x =
      (S.connection (b + 0 / Q)).iQ (e.forward 0 h0 x.val) / Q) :
    let j := bXS U p e h0
    (∀ (x : U) (v w : TangentSpace (𝓡 3) x),
      (F.metric 0).inner x v w = Q * (S.metric b).inner (j x)
        (mfderiv (𝓡 3) (𝓡 3) j x v) (mfderiv (𝓡 3) (𝓡 3) j x w)) ∧
      ∀ x : U, (F.connection 0).iQ x =
        (S.connection b).iQ (j x) / Q := by
  let j := bXS U p e h0
  have hmap := (fmT U p e h0).2.2
  constructor
  · intro x v w
    have hm := congrArg (fun q : (t : ℝ) × (U → (S.slice t).carrier) =>
      (S.metric q.1).inner (q.2 x)
        (mfderiv (𝓡 3) (𝓡 3) q.2 x v) (mfderiv (𝓡 3) (𝓡 3) q.2 x w)) hmap
    have hf := (e.aa6 0 h0 x.val x.property).contMDiffAt
      (U.isOpen.mem_nhds x.property)
    have hd := mfderiv_comp x (hf.mdifferentiableAt (by simp))
      (contMDiff_subtype_val (n := ∞) x |>.mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward 0 h0 y.val) x = _ at hd
    rw [hd] at hm
    exact (d7 x v w).trans (congrArg (fun z : ℝ => Q * z) hm.symm)
  · intro x
    have hn := congrArg (fun q : (t : ℝ) × (U → (S.slice t).carrier) =>
      (S.connection q.1).iQ (q.2 x)) hmap
    exact (hnorm x).trans (congrArg (fun z : ℝ => z / Q) hn.symm)
end PoincareMT.je
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qj M] [Qo M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem jXJ
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (h : RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (heq : h.jd =ᶠ[𝓝 0] N.bv2 q s)
    (r : ℕ) (hr : r ≤ 2) (i j : Fin 3) (a : Fin r → Fin 3) :
    |iteratedFDeriv ℝ r h.jd 0
        (fun k => afE (a k))
        (afE i) (afE j) -
      iteratedFDeriv ℝ r aPd.jd 0
        (fun k => afE (a k))
        (afE i) (afE j)| ≤
      (if r = 0 then 2 else if r = 1 then 3 else 6) * N.epsilon := by
  have nQ := N.ydT q hs h heq r hr i j a
  have hreg (h' : RiemannianMetric 3 (Qa ℝ (Fin 3))) :
      Qq ℝ r (fun x => h'.inner x (afE i)
        (afE j)) 0 :=
    (((h'.afL 0).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).of_le (by norm_cast; exact le_top)
  change |iteratedFDeriv ℝ r ((fun x => h.inner x
        (afE i) (afE j)) -
      (fun x => aPd.inner x
        (afE i) (afE j))) 0
      (fun k => afE (a k))| ≤ _ at nQ
  rw [iteratedFDeriv_sub_apply (hreg h) (hreg aPd)] at nQ
  simp only [sub_apply, aO.l78] at nQ
  exact nQ
theorem pWR
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (h : RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (heq : h.jd =ᶠ[𝓝 0] N.bv2 q s)
    (hzero : fderiv ℝ aPd.jd 0 = 0)
    (i j k : Fin 3) :
    |fderiv ℝ h.jd 0 (afE i)
      (afE j) (afE k)| ≤ 3 * N.epsilon := by
  have nQ := N.jXJ q hs h heq 1 (by decide) j k ![i]
  simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, hzero, zero_apply, sub_zero,
    show ¬(1 : ℕ) = 0 by decide, ite_false, ite_true] using nQ
theorem pWS
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (h : RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (heq : h.jd =ᶠ[𝓝 0] N.bv2 q s)
    (i j k l : Fin 3) :
    |fderiv ℝ (fderiv ℝ h.jd) 0
        (afE i) (afE j)
        (afE k) (afE l) -
      fderiv ℝ (fderiv ℝ aPd.jd) 0
        (afE i) (afE j)
        (afE k) (afE l)| ≤ 6 * N.epsilon := by
  have nQ := N.jXJ q hs h heq 2 (by decide) k l ![i,j]
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    show ¬(2 : ℕ) = 0 by decide, show ¬(2 : ℕ) = 1 by decide, ite_false] using nQ
end PoincareMT.d9
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aO
open abq aho.byV
variable {n : ℕ} {g h : RiemannianMetric n (Qa ℝ (Fin n))}
theorem l8n
    (Dg : aO g) (x a b c : Qa ℝ (Fin n))
    (hzero : aaZ g.jd x = 0) :
    fderiv ℝ (fun y => h.inner y b c) x a =
      Dg.j7 (chY g h) x ![a, b, c] := by
  have hconn (a b : Qa ℝ (Fin n)) : Dg.aeZ a b x = 0 := by
    rw [aeZ, Dg.bbL]
    change aaZ g.jd x a b = 0
    simp only [hzero, zero_apply]
  have cCG : fderiv ℝ (fun y => g.inner y b c) x a = 0 := by
    have he := pW0 g x a b c
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] at he
    rw [he, Dg.l8o]
    simp only [hconn, map_zero, zero_apply, add_zero]
  have hsm (g' : RiemannianMetric n (Qa ℝ (Fin n))) :
      DifferentiableAt ℝ (fun y => g'.inner y b c) x :=
    (((g'.afL x).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  erw [Dg.pXt
    (izA g h) x a ![b, c] hzero]
  change _ = fderiv ℝ (fun y => h.inner y b c - g.inner y b c) x a
  rw [fderiv_fun_sub (hsm h) (hsm g)]
  simp only [sub_apply, cCG, sub_zero]
theorem pXu
    (Dg : aO g) (Dh : aO h)
    (x : Qa ℝ (Fin n)) {epsilon : ℝ}
    (hzero : aaZ g.jd x = 0)
    (fO : ∀ a b c : Qa ℝ (Fin n),
      |Dg.j7 (chY g h) x ![a, b, c]| ≤
        epsilon * ‖a‖ * ‖b‖ * ‖c‖)
    (a b c : Qa ℝ (Fin n)) :
    |h.inner x (Dh.aeZ a b x) c| ≤
      (3 / 2 : ℝ) * epsilon * ‖a‖ * ‖b‖ * ‖c‖ := by
  have hp := Dh.bZK x a b c
  change 2 * h.inner x (Dh.aeZ a b x) c = _ at hp
  rw [Dg.l8n x a b c hzero,
    Dg.l8n x b c a hzero,
    Dg.l8n x c a b hzero] at hp
  have h₁ := abs_le.mp (fO a b c)
  have h₂ := abs_le.mp (fO b c a)
  have h₃ := abs_le.mp (fO c a b)
  rw [abs_le]
  constructor <;> nlinarith
theorem yeT
    (Dg : aO g) (Dh : aO h)
    (x : Qa ℝ (Fin n)) {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (aflA : epsilon < 1)
    (hnormal : g.jd x = innerSL ℝ)
    (hzero : aaZ g.jd x = 0)
    (d7 : ∀ w : Qa ℝ (Fin n),
      |chY g h x ![w, w]| ≤ epsilon * ‖w‖ ^ 2)
    (fO : ∀ a b c : Qa ℝ (Fin n),
      |Dg.j7 (chY g h) x ![a, b, c]| ≤
        epsilon * ‖a‖ * ‖b‖ * ‖c‖)
    (a b : Qa ℝ (Fin n)) :
    ‖Dh.aeZ a b x‖ ≤
      (3 * epsilon / (2 * (1 - epsilon))) * ‖a‖ * ‖b‖ := by
  let A := Dh.aeZ a b x
  have oq : g.inner x A A = ‖A‖ ^ 2 := by
    change g.jd x A A = _
    rw [hnormal]
    exact real_inner_self_eq_norm_sq A
  have nW := (abs_le.mp (d7 A)).1
  change -(epsilon * ‖A‖ ^ 2) ≤ h.inner x A A - g.inner x A A at nW
  rw [oq] at nW
  have apz := (le_abs_self (h.inner x A A)).trans
    (Dg.pXu Dh x hzero
      fO a b A)
  change h.inner x A A ≤ (3 / 2 : ℝ) * epsilon * ‖a‖ * ‖b‖ * ‖A‖ at apz
  have hden : 0 < 2 * (1 - epsilon) := by linarith
  by_cases hA : ‖A‖ = 0
  · change ‖A‖ ≤ _
    rw [hA]
    positivity
  · have agt : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)
    have hlin : 2 * (1 - epsilon) * ‖A‖ ≤ 3 * epsilon * ‖a‖ * ‖b‖ := by
      nlinarith
    change ‖A‖ ≤ _
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact (le_div_iff₀ hden).mpr (by nlinarith)
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F0 : kW.{u}} {k : Nat}
  (Q : a0S S N C F0 k)
noncomputable def aBG (t : Real) : Nat := by
  classical
  exact Nat.find (Q.ipN t)
theorem pnD (t : Real) :
    t < (Q.observation (Q.aBG t)).H := by
  classical
  exact Nat.find_spec (Q.ipN t)
theorem fUl (t : Real) (ht : 0 <= t) :
    t ∈ (Q.flow (Q.aBG t)).vO :=
  Q.fUf _ ht (Q.pnD t)
noncomputable def evW (t : Real) : kW.{u} :=
  if 0 <= t then Q.flow (Q.aBG t) else F0
noncomputable def aMG (t : Real) : l5.{u} :=
  (Q.evW t).slice t
noncomputable def cSQ (t : Real) :
    RiemannianMetric 3 (Q.aMG t).carrier :=
  (Q.evW t).metric t
noncomputable def ipS (t : Real) : aO (Q.cSQ t) :=
  (Q.evW t).connection t
structure wDB (t : Real) (G : kW.{u}) where
  identify : ∀ n, t ∈ (Q.flow n).vO →
    Diffeomorph (𝓡 3) (𝓡 3) ((Q.flow n).slice t).carrier (G.slice t).carrier ∞
  metric : ∀ n ht x v w,
    (G.metric t).inner (identify n ht x)
      (mfderiv (𝓡 3) (𝓡 3) (identify n ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (identify n ht) x w) =
        ((Q.flow n).metric t).inner x v w
  compatible : ∀ n m (hnm : n <= m) ht x,
    identify m (Q.eTq n m hnm ht) (Q.bk4 n m hnm t ht x) =
      identify n ht x
noncomputable def lKj (t : Real) (ht0 : 0 <= t) :
    Q.wDB t (Q.evW t) := by
  unfold evW
  rw [if_pos ht0]
  refine {
    identify := fun n ht => Q.compare n (Q.aBG t) t ht
      (Q.fUl t ht0)
    metric := fun n ht x v w => Q.wDC n (Q.aBG t) t ht
      (Q.fUl t ht0) x v w
    compatible := ?_ }
  intro n m hnm ht x
  simpa only [Q.wDD n m hnm] using
    Q.wDE n m (Q.aBG t) t ht (Q.eTq n m hnm ht)
      (Q.fUl t ht0) x
noncomputable def a3h (n : Nat) (t : Real)
    (ht : t ∈ (Q.flow n).vO) :
    Diffeomorph (𝓡 3) (𝓡 3) ((Q.flow n).slice t).carrier
      (Q.aMG t).carrier ∞ :=
  (Q.lKj t ((Q.flow n).ao7 ht)).identify n ht
theorem gEq (n : Nat) (t : Real)
    (ht : t ∈ (Q.flow n).vO) (x : ((Q.flow n).slice t).carrier)
    (v w : Qe (𝓡 3) x) :
    (Q.cSQ t).inner (Q.a3h n t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (Q.a3h n t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (Q.a3h n t ht) x w) =
        ((Q.flow n).metric t).inner x v w :=
  (Q.lKj t ((Q.flow n).ao7 ht)).metric n ht x v w
theorem wDj (n : Nat) (t : Real)
    (ht : t ∈ (Q.flow n).vO) :
    ame ((Q.flow n).metric t) (Q.cSQ t)
      (Q.a3h n t ht) 1 := by
  intro x v w
  simpa only [one_mul] using Q.gEq n t ht x v w
theorem gEr (n m : Nat) (hnm : n <= m) (t : Real)
    (ht : t ∈ (Q.flow n).vO) (x : ((Q.flow n).slice t).carrier) :
    Q.a3h m t (Q.eTq n m hnm ht)
      (Q.bk4 n m hnm t ht x) = Q.a3h n t ht x :=
  (Q.lKj t ((Q.flow n).ao7 ht)).compatible n m hnm ht x
def a1U : Set Real := {t | ∃ n, t ∈ (Q.flow n).lG}
theorem lKg (n : Nat) {t : Real}
    (ht : t ∈ (Q.flow n).lG) : t ∈ Q.a1U := ⟨n, ht⟩
theorem ipP (n : Nat) (t : Real)
    (ht : t ∈ (Q.flow n).vO) :
    t ∈ Q.a1U ↔ t ∈ (Q.flow n).lG := by
  constructor
  · rintro ⟨m, hm⟩
    have hmq := bk2.fkV
      (Q.b16 m (max n m) (le_max_right _ _))
      (Q.b6H m (max n m) (le_max_right _ _))
      t ((Q.flow m).aiI hm)
    have hnq := bk2.fkV
      (Q.b16 n (max n m) (le_max_left _ _))
      (Q.b6H n (max n m) (le_max_left _ _)) t ht
    exact hnq.mp (hmq.mpr hm)
  · exact Q.lKg n
theorem lKb : Q.a1U ⊆ Ici 0 := by
  rintro t ⟨n, hn⟩
  exact (Q.flow n).ao7 ((Q.flow n).aiI hn)
theorem wC7 : 0 ∉ Q.a1U := by
  rintro ⟨n, hn⟩
  exact (Q.flow n).cAv hn
theorem wC8 (t : Real) (ht : 0 <= t) :
    ∃ d : Real, 0 < d ∧ (Q.a1U ∩ Ioo (t - d) (t + d)).Finite := by
  obtain ⟨n, hn⟩ := Q.ipN (t + 1)
  have htF := Q.fUf n ht (by linarith : t < (Q.observation n).H)
  obtain ⟨d, hd, hfinite⟩ := (Q.flow n).eTc t htF
  refine ⟨min 1 d, lt_min (by norm_num) hd, hfinite.subset ?_⟩
  intro s hs
  have he1 : min 1 d <= 1 := min_le_left _ _
  have hed : min 1 d <= d := min_le_right _ _
  have hsF := Q.fUf n
    (Q.lKb hs.1)
    (by linarith [hs.2.2] : s < (Q.observation n).H)
  exact ⟨(Q.ipP n s hsF).mp hs.1,
    ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
end PoincareMT.M51.a0S
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem yn4 (j5 : aaM.{u} 3)
    {T tau : ℝ} (kB : 0 < tau) (gamma : ℝ → G.Point) (kN : Qn gamma)
    (lB : ∀ s ∈ Icc 0 (Real.sqrt tau),
      G.e9.rW (gamma s) = T - s ^ 2)
    (R : cTO gamma 0 (Real.sqrt tau))
    (hfinite : btD G T 0 tau (gamma 0) (gamma (Real.sqrt tau)))
    (u : ∀ i, ℝ → G.jN.wA (R.gauge i).index)
    (hu : ∀ i, Qg (u i) (Icc (R.node i.castSucc) (R.node i.succ)))
    (hleft : ∀ i, u i (R.node i.castSucc) = ((R.gauge i).lift (gamma (R.node i.castSucc))).2)
    (hright : ∀ i, u i (R.node i.succ) = ((R.gauge i).lift (gamma (R.node i.succ))).2)
    (w : ∀ i, M08.axc (Qa ℝ (Fin 3)) (R.node i.castSucc) (R.node i.succ))
    (anz : ∀ i s, s ∈ Icc (R.node i.castSucc) (R.node i.succ) →
      (u i s).val = (u i (R.node i.castSucc)).val + ∫ r in R.node i.castSucc..s, w i r) :
    aMx G T 0 tau (gamma 0) (gamma (Real.sqrt tau)) ≤
      ∑ i, b67 (R.gauge i).index
        (fun s => ((R.gauge i).lift (gamma s)).1) (u i) (w i) := by
  obtain ⟨p, hp⟩ := ynx j5 kB gamma kN lB R
    u hu hleft hright w anz
  exact ge_of_tendsto hp (Eventually.of_forall (fun k => k6.fP0 hfinite (p k)))
theorem ynX (j5 : aaM.{u} 3)
    {T tau : ℝ} (kB : 0 < tau) (gamma : ℝ → G.Point) (kN : Qn gamma)
    (lB : ∀ s ∈ Icc 0 (Real.sqrt tau),
      G.e9.rW (gamma s) = T - s ^ 2)
    (R : cTO gamma 0 (Real.sqrt tau))
    (hfinite : btD G T 0 tau (gamma 0) (gamma (Real.sqrt tau)))
    (hmin : R.action ≤ aMx G T 0 tau (gamma 0) (gamma (Real.sqrt tau)))
    (j : Fin R.count) (u : ℝ → G.jN.wA (R.gauge j).index)
    (hu : Qg u (Icc (R.node j.castSucc) (R.node j.succ)))
    (hleft : u (R.node j.castSucc) = ((R.gauge j).lift (gamma (R.node j.castSucc))).2)
    (hright : u (R.node j.succ) = ((R.gauge j).lift (gamma (R.node j.succ))).2)
    (w : M08.axc (Qa ℝ (Fin 3)) (R.node j.castSucc) (R.node j.succ))
    (anz : ∀ s ∈ Icc (R.node j.castSucc) (R.node j.succ),
      (u s).val = (u (R.node j.castSucc)).val + ∫ r in R.node j.castSucc..s, w r) :
    b67 (R.gauge j).index (fun s => ((R.gauge j).lift (gamma s)).1)
        (fun s => ((R.gauge j).lift (gamma s)).2) (R.velocity j) ≤
      b67 (R.gauge j).index (fun s => ((R.gauge j).lift (gamma s)).1) u w := by
  classical
  let base (i : Fin R.count) (s : ℝ) := ((R.gauge i).lift (gamma s)).2
  let theta (i : Fin R.count) (s : ℝ) := ((R.gauge i).lift (gamma s)).1
  have hsrc (i : Fin R.count) :
      MapsTo gamma (Icc (R.node i.castSucc) (R.node i.succ)) (R.gauge i).source :=
    fun _ hs => R.source i (R.bem i hs)
  have hbase (i : Fin R.count) : Qg (base i)
      (Icc (R.node i.castSucc) (R.node i.succ)) :=
    (R.gauge i).smooth.continuousOn.snd.comp kN.continuousOn (hsrc i)
  have hcomp := yn4 j5 kB gamma kN lB R hfinite
    (Function.update base j u)
    (by
      intro i
      by_cases h : i = j
      · subst i
        simpa using hu
      · simpa [h] using hbase i)
    (by
      intro i
      by_cases h : i = j
      · subst i
        simpa using hleft
      · simp [h, base])
    (by
      intro i
      by_cases h : i = j
      · subst i
        simpa using hright
      · simp [h, base])
    (Function.update R.velocity j w)
    (by
      intro i
      by_cases h : i = j
      · subst i
        simpa using anz
      · simpa [h, base] using R.primitive i)
  let f (i : Fin R.count) :=
    b67 (R.gauge i).index (theta i) (base i) (R.velocity i)
  let g (i : Fin R.count) := b67 (R.gauge i).index (theta i)
    (Function.update base j u i) (Function.update R.velocity j w i)
  have hsum : R.action = ∑ i, f i := by
    apply Finset.sum_congr rfl
    intro i _
    exact (l99 (R.gauge i) gamma (hsrc i)
      (R.monotone (Fin.castSucc_le_succ i)) (R.velocity i)).symm
  have hle : (∑ i, f i) ≤ ∑ i, g i := by
    rw [← hsum]
    exact hmin.trans hcomp
  have hrest : ∑ i ∈ Finset.univ.erase j, f i = ∑ i ∈ Finset.univ.erase j, g i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_erase] at hi
    simp [g, f, hi.1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j), hrest] at hle
  have := (add_le_add_iff_left _).mp hle
  simpa only [f, g, Function.update_self, theta, base] using this
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem pY7
    (jo : kD.{0})
    (j5 : aaM.{u} n)
    (LG : bmH G)
    (E : acB G T x) {a c D : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (htime : ∀ b ∈ Icc a c, T - b ^ 2 ∈ I.domain)
    {K : Set G.Point} (hK : Qf K)
    (abP : ∀ Z b, b ∈ Icc a c → (Z, b) ∈ E.domain → E.action Z b ≤ D →
      MapsTo (E.gamma Z) (Icc 0 b) K) :
    Qf {z : G.Horizontal x × ℝ |
      z.2 ∈ Icc a c ∧ z ∈ E.domain ∧ E.action z.1 z.2 ≤ D} := by
  classical
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let : FiniteDimensional ℝ (G.Horizontal x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n)) G.Horizontal x
  let : FirstCountableTopology (G.Horizontal x × ℝ) := UniformSpace.firstCountableTopology _
  let : SequentialSpace (G.Horizontal x × ℝ) :=
    @FrechetUrysohnSpace.to_sequentialSpace _ _
      FirstCountableTopology.frechetUrysohnSpace
  obtain ⟨CR, bjh, hCR, ckB, m5, oR⟩ := l9U j5 hK
  obtain ⟨C, hC, zQ⟩ := l9Y j5 E
    (H := c) ha hD hCR ckB m5 oR
  let B : Set (G.Horizontal x × ℝ) :=
    {z | z.2 ∈ Icc a c ∧ z ∈ E.domain ∧ E.action z.1 z.2 ≤ D}
  have foW (z : G.Horizontal x × ℝ) (hz : z ∈ B)
      (s : ℝ) (hs : s ∈ Icc 0 z.2) :
      G.e9.q8.inner
        ((E.adZ z.1 z.2 hz.2.1 (ha.trans_le hz.1.1)).curve s)
        ((E.adZ z.1 z.2 hz.2.1 (ha.trans_le hz.1.1)).zP s)
        ((E.adZ z.1 z.2 hz.2.1 (ha.trans_le hz.1.1)).zP s) ≤ C :=
    zQ z.1 z.2 hz.1.1 hz.1.2 hz.2.1 hz.2.2
      (fun r hr => abP z.1 z.2 hz.1 hz.2.1 hz.2.2 hr) s hs
  have hclosed : IsClosed B := by
    apply IsSeqClosed.isClosed
    intro zs z hzs hlim
    have ht : z.2 ∈ Icc a c := isClosed_Icc.mem_of_tendsto
      (continuous_snd.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun k => (hzs k).1)
    have hz : z ∈ E.domain := yoi jo j5 E
      (ha.trans_le ht.1) (htime z.2 ht)
      (continuous_fst.continuousAt.tendsto.comp hlim)
      (continuous_snd.continuousAt.tendsto.comp hlim)
      (fun k => ha.trans_le (hzs k).1.1) (fun k => (hzs k).2.1) hK C
      (fun k s hs => abP (zs k).1 (zs k).2 (hzs k).1 (hzs k).2.1 (hzs k).2.2 hs)
      (fun k s hs => foW (zs k) (hzs k) s hs)
    have ars : Tendsto zs atTop (𝓝[E.domain ∩ {w | 0 < w.2}] z) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim,
        Eventually.of_forall fun k => ⟨(hzs k).2.1, ha.trans_le (hzs k).1.1⟩⟩
    have afT := (LG.exponential.dRW T x E).1.continuousOn
      z ⟨hz, ha.trans_le ht.1⟩
    exact ⟨ht, hz, le_of_tendsto (Filter.Tendsto.comp afT ars)
      (Eventually.of_forall fun k => (hzs k).2.2)⟩
  have hbounded : B ⊆ Metric.closedBall (0 : G.Horizontal x) (Real.sqrt C) ×ˢ Icc a c := by
    intro z hz
    have hb : 0 < z.2 := ha.trans_le hz.1.1
    let Q : aIj G T (z.2 ^ 2) x (E.gamma z.1 z.2) z.1 := {
      path := E.path z.1 z.2 hz.2.1 hb
      adZ := E.adZ z.1 z.2 hz.2.1 hb
      extension := E.c0O z.1 z.2 hz.2.1 hb
      euler := E.da5 z.1 z.2 hz.2.1 hb
      bSZ := E.eO0 z.1 z.2 hz.2.1 hb }
    have hbound := foW z hz 0 ⟨le_rfl, hb.le⟩
    change G.e9.q8.inner (Q.adZ.curve 0)
      (Q.adZ.zP 0) (Q.adZ.zP 0) ≤ C at hbound
    rw [l93 Q] at hbound
    change 4 * inner ℝ z.1 z.1 ≤ C at hbound
    rw [real_inner_self_eq_norm_sq] at hbound
    have hnorm : ‖z.1‖ ≤ Real.sqrt C := by
      nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg C, norm_nonneg z.1, sq_nonneg ‖z.1‖]
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm, hz.1⟩
  have hcompact := (isCompact_closedBall (0 : G.Horizontal x) (Real.sqrt C)).prod
    (isCompact_Icc : Qf (Icc a c))
  exact hcompact.of_isClosed_subset hclosed hbounded
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem f7w
    {X ι Y : Type*} [Qb X] [T2Space X] [Qb Y]
    (e : ι → OpenPartialHomeomorph X V3) (R : Set X) (hR : j3 e R)
    (F : Set X) (hF : F ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    (f : C(D2, R)) (gamma : C(Q2, F))
    (kN : ∀ x : Q2,
      (f ⟨x, sphere_subset_closedBall x.property⟩ : X) = (gamma x : X))
    (u : C(F, Y))
    (anv : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((acZ.map gamma.continuous).map u.continuous)) ≠ 1) :
    ∃ (j : V2 → X) (rim : C(Q2, F)),
      e5 e j D2 ∧ IsEmbedding (fun x : D2 ↦ j x) ∧ MapsTo j D2 R ∧
      (∀ x : Q2, j x = (rim x : X)) ∧
      (∀ x : D2, j x ∈ frontier R ↔ (x : V2) ∈ Q2) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((acZ.map rim.continuous).map u.continuous)) ≠ 1 := by
  let q := Path.refl (u (gamma ajf))
  let phi := iRk u q
  let J := phi.ker
  have hJ : J.Normal := inferInstance
  have hout : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ∉ J := by
    intro h
    change phi (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous))) = 1 at h
    rw [mQB] at h
    exact anv ((q.f8I _).mp h)
  obtain ⟨j, rim, hj, hi, lU, fq, kZ, p, hp⟩ :=
    aa3l e R hR F hF aRc f gamma kN J hJ hout
  refine ⟨j, rim, hj, hi, lU, fq, kZ, ?_⟩
  intro aag
  apply hp
  change phi (p.auX (acZ.map rim.continuous)) = 1
  rw [q1u]
  exact ((q.trans (p.map u.continuous)).f8I _).mpr aag
end PoincareMT.aY.dO
end
