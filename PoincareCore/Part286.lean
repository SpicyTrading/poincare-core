/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.Deriv.Inverse
import PoincareCore.Part281
import PoincareCore.Part282
import PoincareCore.Part125
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => FundamentalGroup
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => DecidableEq
local notation:max "Qi" => ContinuousOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private theorem sJJ {O : Set Plane} {u p : Plane → ℝ} {i : Fin 2}
    (hw : aaK i p u O) (c : ℝ) :
    aaK i (fun x => c * p x) (fun x => c * u x) O := by
  intro φ hφ hc hs
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, hw φ hφ hc hs, mul_neg]
private theorem jhn {g : Plane → ℝ}
    (hg : Integrable g (volume.restrict (Metric.ball 0 2))) {B : ℝ}
    (hb : ∀ x ∈ Metric.ball (0 : Plane) 2, g x ≤ B) :
    (∫ x in Metric.ball 0 2, g x) ≤ 4 * Real.pi * B := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane) 2)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (Metric.ball (0 : Plane) 2) < ⊤)⟩
  have hvol : volume.real (Metric.ball (0 : Plane) 2) = 4 * Real.pi := by
    simp only [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.toReal_ofReal Real.pi_pos.le]
    norm_num
  calc
    _ ≤ ∫ _x in Metric.ball (0 : Plane) 2, B := by
      apply integral_mono_ae hg (integrable_const B)
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx using hb x hx
    _ = _ := by simp only [integral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply_univ] at hvol ⊢; rw [hvol]
theorem sJK :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (m : ℕ) (D F : ℝ), 0 ≤ D → 0 ≤ F →
      ∀ {u : Plane → Qd ℝ (Fin m)}
        {p : Fin 2 → Plane → Qd ℝ (Fin m)}
        {H : Fin 2 → Fin 2 → Plane → Qd ℝ (Fin m)}
        {f : Plane → Qd ℝ (Fin m)},
      MemLp u 2 (volume.restrict (Metric.ball 0 2)) →
      (∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 2))) →
      (∀ i b, aaK i (fun x => p i x b) (fun x => u x b)
        (Metric.ball 0 2)) →
      (∀ i j, MemLp (H i j) 2 (volume.restrict (Metric.ball 0 2))) →
      (∀ i j b, aaK j (fun x => H i j x b) (fun x => p i x b)
        (Metric.ball 0 2)) →
      MemLp f 4 (volume.restrict (Metric.ball 0 2)) →
      (∀ i, Qi (p i) (Metric.ball 0 2)) →
      (∀ x ∈ Metric.ball (0 : Plane) 2, ‖u x‖ ≤ D) →
      (∀ i, ∀ x ∈ Metric.ball (0 : Plane) 2, ‖p i x‖ ≤ D) →
      (∀ x ∈ Metric.ball (0 : Plane) 2, ‖f x‖ ≤ F) →
      (∀ x ∈ Metric.ball (0 : Plane) 2,
        ‖(∑ i : Fin 2, H i i x) - f x‖ ≤
          δ * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2)) →
      ∀ i, ∀ x ∈ Metric.closedBall (0 : Plane) (1 / 4),
        ∀ y ∈ Metric.closedBall (0 : Plane) (1 / 4),
        dist (p i x) (p i y) ≤ C * (D + F) * Real.sqrt (Real.sqrt (dist x y)) := by
  obtain ⟨δH, CH, hδH, hCH, dxC⟩ := sJL
  obtain ⟨δQ, CQ, hδQ, hCQ, d3z⟩ := nTf
  let K := 12 * Real.pi * CH + 2 * Real.sqrt Real.pi + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨min δH δQ, 4 * CQ * Real.sqrt K, lt_min hδH hδQ, by positivity, ?_⟩
  intro m D F hD hF u p H f hu hp hw hH hwH hf hc huB hpB hfB hres
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane) 2)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (Metric.ball (0 : Plane) 2) < ⊤)⟩
  have hf2 : MemLp f 2 (volume.restrict (Metric.ball 0 2)) := hf.mono_exponent (by norm_num)
  have sJM : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) 2),
      ‖(∑ i : Fin 2, H i i x) - f x‖ ≤
        δH * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact (hres x hx).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
  have hHb := dxC m hu hp hw hH hwH hf2 sJM
  have hUb := jhn hu.norm.integrable_sq
    (fun x hx => (sq_le_sq₀ (norm_nonneg _) hD).mpr (huB x hx))
  have hPb := jhn
    (integrable_finsetSum Finset.univ (fun i _ => (hp i).norm.integrable_sq))
    (B := 2 * D ^ 2) (by
      intro x hx
      have h0 := (sq_le_sq₀ (norm_nonneg _) hD).mpr (hpB (0 : Fin 2) x hx)
      have h1 := (sq_le_sq₀ (norm_nonneg _) hD).mpr (hpB (1 : Fin 2) x hx)
      simp only [Fin.sum_univ_two]
      linarith)
  have hFb := jhn hf2.norm.integrable_sq
    (fun x hx => (sq_le_sq₀ (norm_nonneg _) hF).mpr (hfB x hx))
  have hHb' : aJ5 H (Metric.ball (0 : Plane) 1) ≤
      CH * (12 * Real.pi * D ^ 2 + 4 * Real.pi * F ^ 2) := by
    have h := hHb.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hPb hUb) hFb) hCH.le)
    exact h.trans_eq (by ring)
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  let a : Plane → Plane := fun x => 0 + (1 / 2 : ℝ) • x
  let v : Plane → Qd ℝ (Fin m) := fun x => u (a x)
  let P : Fin 2 → Plane → Qd ℝ (Fin m) := fun i x => (1 / 2 : ℝ) • p i (a x)
  let J : Fin 2 → Fin 2 → Plane → Qd ℝ (Fin m) :=
    fun i j x => (1 / 2 : ℝ) ^ 2 • H i j (a x)
  let ff : Plane → Qd ℝ (Fin m) := fun x => (1 / 2 : ℝ) ^ 2 • f (a x)
  have hpre : (fun x : Plane => 0 + (1 / 2 : ℝ) • x) ⁻¹' Metric.ball (0 : Plane) 1 =
      Metric.ball 0 2 := by
    simpa only [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using enD 0 hs 2
  have hsub : Metric.ball (0 : Plane) 1 ⊆ Metric.ball 0 2 := Metric.ball_subset_ball (by norm_num)
  have ha (x : Plane) (hx : x ∈ Metric.ball (0 : Plane) 2) :
      a x ∈ Metric.ball (0 : Plane) 2 := by
    have hx' : x ∈ (fun z : Plane => 0 + (1 / 2 : ℝ) • z) ⁻¹' Metric.ball (0 : Plane) 1 := by
      rwa [hpre]
    exact hsub hx'
  have hv : MemLp v 2 (volume.restrict (Metric.ball 0 2)) := by
    simpa only [hpre] using dxB
      (hu.mono_measure (Measure.restrict_mono hsub le_rfl)) 0 hs
  have hP (i) : MemLp (P i) 2 (volume.restrict (Metric.ball 0 2)) := by
    have h : MemLp (fun x => p i (a x)) 2 (volume.restrict (Metric.ball 0 2)) := by
      simpa only [hpre] using dxB
        ((hp i).mono_measure (Measure.restrict_mono hsub le_rfl)) 0 hs
    exact h.const_smul (1 / 2 : ℝ)
  have hJ (i j) : MemLp (J i j) 2 (volume.restrict (Metric.ball 0 2)) := by
    have h : MemLp (fun x => H i j (a x)) 2 (volume.restrict (Metric.ball 0 2)) := by
      simpa only [hpre] using dxB
        ((hH i j).mono_measure (Measure.restrict_mono hsub le_rfl)) 0 hs
    exact h.const_smul ((1 / 2 : ℝ) ^ 2)
  have hff : MemLp ff 4 (volume.restrict (Metric.ball 0 2)) := by
    have h : MemLp (fun x => f (a x)) 4 (volume.restrict (Metric.ball 0 2)) := by
      simpa only [hpre] using dxB
        (hf.mono_measure (Measure.restrict_mono hsub le_rfl)) 0 hs
    exact h.const_smul ((1 / 2 : ℝ) ^ 2)
  have hwP (i b) : aaK i (fun x => P i x b) (fun x => v x b)
      (Metric.ball 0 2) := by
    simpa only [P, v, Function.comp_apply, PiLp.smul_apply, smul_eq_mul, hpre] using
      e92 ((hw i b).restrict Metric.isOpen_ball hsub) 0 hs
  have hwJ (i j b) : aaK j (fun x => J i j x b) (fun x => P i x b)
      (Metric.ball 0 2) := by
    have h := sJJ
      (e92 ((hwH i j b).restrict Metric.isOpen_ball hsub) 0 hs) (1 / 2 : ℝ)
    change aaK j
      (fun x => (1 / 2 : ℝ) * ((1 / 2 : ℝ) * H i j (a x) b))
      (fun x => (1 / 2 : ℝ) * p i (a x) b) _ at h
    simpa only [J, P, PiLp.smul_apply, smul_eq_mul, pow_two, mul_assoc, hpre] using h
  have sJN : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) 2),
      ‖(∑ i : Fin 2, J i i x) - ff x‖ ≤
        δQ * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖J i j x‖ ^ 2) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have h := (hres (a x) (ha x hx)).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
    have he : (∑ i : Fin 2, ∑ j : Fin 2, ‖J i j x‖ ^ 2) =
        (1 / 16 : ℝ) * (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j (a x)‖ ^ 2) := by
      simp only [J, norm_smul, mul_pow, ← Finset.mul_sum]
      norm_num
    have ht : (∑ i : Fin 2, J i i x) - ff x = (1 / 4 : ℝ) •
        ((∑ i : Fin 2, H i i (a x)) - f (a x)) := by
      simp only [J, ff, ← Finset.smul_sum, ← smul_sub]
      norm_num
    rw [he, ht, norm_smul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    norm_num at h ⊢
    nlinarith
  obtain ⟨Q, hQc, sJO, hQb⟩ := d3z m hv hP hwP hJ hwJ hff sJN
  have sJP : aJ5 J (Metric.ball (0 : Plane) 2) =
      (1 / 4 : ℝ) * aJ5 H (Metric.ball 0 1) := by
    simpa only [J, a, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using nTd H 0 hs 2
  have sJQ (x : Plane) (hx : x ∈ Metric.ball (0 : Plane) 2) : ‖ff x‖ ≤ F := by
    have h := hfB (a x) (ha x hx)
    dsimp only [ff]
    rw [norm_smul]
    norm_num
    nlinarith [norm_nonneg (f (a x))]
  have sJR := jhn (hff.integrable_norm_pow (by norm_num))
    (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (sJQ x hx) 4)
  have sJS : Real.sqrt (∫ x in Metric.ball (0 : Plane) 2, ‖ff x‖ ^ 4) ≤
      2 * Real.sqrt Real.pi * F ^ 2 := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    exact sJR.trans_eq (by simp only [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring)
  have hroot : Real.sqrt (aJ5 J (Metric.ball (0 : Plane) 2) +
      Real.sqrt (∫ x in Metric.ball 0 2, ‖ff x‖ ^ 4)) ≤ Real.sqrt K * (D + F) := by
    have hEF : aJ5 J (Metric.ball (0 : Plane) 2) ≤
        12 * Real.pi * CH * (D + F) ^ 2 := by
      rw [sJP]
      have h0 : 0 ≤ aJ5 H (Metric.ball (0 : Plane) 1) := integral_nonneg fun x =>
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have mD := mul_nonneg (mul_nonneg Real.pi_pos.le hCH.le) (mul_nonneg hD hF)
      have bxp := mul_nonneg (mul_nonneg Real.pi_pos.le hCH.le) (sq_nonneg F)
      nlinarith
    have hF2 : F ^ 2 ≤ (D + F) ^ 2 := by nlinarith
    have ayH := sJS.trans (mul_le_mul_of_nonneg_left hF2 (by positivity))
    calc
      _ ≤ Real.sqrt (K * (D + F) ^ 2) := Real.sqrt_le_sqrt (by dsimp only [K]; nlinarith)
      _ = _ := by rw [Real.sqrt_mul hK.le, Real.sqrt_sq (add_nonneg hD hF)]
  have hPc (i : Fin 2) : Qi (P i) (Metric.closedBall (0 : Plane) (1 / 2)) := by
    apply ((hc i).comp (by fun_prop) ?_).const_smul (1 / 2 : ℝ)
    intro x hx
    apply ha x
    exact (Metric.closedBall_subset_ball (by norm_num)) hx
  have heq (i : Fin 2) : EqOn (Q i) (P i) (Metric.closedBall (0 : Plane) (1 / 2)) := by
    have ho := Measure.eqOn_open_of_ae_eq (sJO i) Metric.isOpen_ball
      ((hQc i).mono Metric.ball_subset_closedBall) ((hPc i).mono Metric.ball_subset_closedBall)
    exact ho.of_subset_closure (hQc i) (hPc i) Metric.ball_subset_closedBall
      (by rw [closure_ball _ (by norm_num)])
  intro i x hx y hy
  have aEM (z : Plane) (hz : z ∈ Metric.closedBall (0 : Plane) (1 / 4)) :
      (2 : ℝ) • z ∈ Metric.closedBall (0 : Plane) (1 / 2) := by
    have h := Metric.mem_closedBall.mp hz
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul] at h ⊢
    norm_num
    linarith
  have hh := hQb i ((2 : ℝ) • x) (aEM x hx) ((2 : ℝ) • y) (aEM y hy)
  rw [heq i (aEM x hx), heq i (aEM y hy)] at hh
  have dkb (z : Plane) : P i ((2 : ℝ) • z) = (1 / 2 : ℝ) • p i z := by
    simp [P, a, smul_smul]
  have hdist : dist ((2 : ℝ) • x) ((2 : ℝ) • y) = 2 * dist x y := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul]
    norm_num
  rw [dkb, dkb, hdist, dist_eq_norm, ← smul_sub, norm_smul] at hh
  norm_num at hh
  have aiw : Real.sqrt (Real.sqrt (2 * dist x y)) ≤
      2 * Real.sqrt (Real.sqrt (dist x y)) := by
    calc
      _ ≤ Real.sqrt (Real.sqrt (16 * dist x y)) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by nlinarith [show 0 ≤ dist x y from dist_nonneg]))
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
        norm_num
  have hprod := mul_le_mul
    (mul_le_mul_of_nonneg_left hroot hCQ.le) aiw
    (Real.sqrt_nonneg _) (by positivity)
  norm_num at hprod
  change dist (p i x) (p i y) ≤ _
  rw [dist_eq_norm]
  nlinarith
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem n6W
    (c d : AffineBasis (Fin 3) ℝ Plane) {α σ : ℝ}
    (hd1 : d.coord 1 = σ • c.coord 2)
    (hd2 : d.coord 2 = σ • (c.coord 2 + α • c.coord 1))
    (hσα : 0 < σ * α) (v w : Plane)
    (hv1 : 0 < (c.coord 1).linear v) (hv2 : (c.coord 2).linear v = 0)
    (hw1 : (c.coord 1).linear w < 0)
    (hw2 : (c.coord 2 + α • c.coord 1).linear w = 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ v = a • (d 2 - d 0) ∧ w = b • (d 1 - d 0) := by
  have tfx : (d.coord 1).linear v = 0 := by
    rw [hd1]
    change σ * (c.coord 2).linear v = 0
    rw [hv2, mul_zero]
  have tfy : 0 < (d.coord 2).linear v := by
    rw [hd2]
    change 0 < σ * ((c.coord 2).linear v + α * (c.coord 1).linear v)
    rw [hv2, zero_add, ← mul_assoc]
    exact mul_pos hσα hv1
  have tfz : (d.coord 2).linear w = 0 := by
    rw [hd2]
    change σ * (c.coord 2 + α • c.coord 1).linear w = 0
    rw [hw2, mul_zero]
  have tfA : 0 < (d.coord 1).linear w := by
    change (c.coord 2).linear w + α * (c.coord 1).linear w = 0 at hw2
    rw [hd1]
    change 0 < σ * (c.coord 2).linear w
    have he : (c.coord 2).linear w = -(α * (c.coord 1).linear w) := by linarith
    rw [he, mul_neg, ← mul_assoc]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hσα hw1)
  refine ⟨(d.coord 2).linear v, (d.coord 1).linear w, tfy, tfA, ?_, ?_⟩
  · simpa only [tfx, zero_smul, zero_add] using dNX d v
  · simpa only [tfz, zero_smul, add_zero] using dNX d w
variable {M : Type*} [Qe M]
  [ChartedSpace Plane M] [IsManifold (𝓡 2) ∞ M]
theorem s9C
    (g : RiemannianMetric 2 M) (x : M) (L : Plane →L[ℝ] Plane)
    (c d : AffineBasis (Fin 3) ℝ Plane) {α : ℝ} (hα : 0 < α)
    (hd1 : d.coord 1 = c.coord 2) (hd2 : d.coord 2 = c.coord 2 + α • c.coord 1)
    (v w u : Plane)
    (hv1 : 0 < (c.coord 1).linear v) (hv2 : (c.coord 2).linear v = 0)
    (hw1 : (c.coord 1).linear w < 0)
    (hw2 : (c.coord 2 + α • c.coord 1).linear w = 0)
    (hu1 : (c.coord 1).linear u = 0) (hu2 : 0 < (c.coord 2).linear u)
    (hu : L u ≠ 0) :
    g.agT x (L v) (L u) + g.agT x (L w) (L u) =
      g.agT x (L (d 1 - d 0)) (L (d 2 - d 0)) := by
  obtain ⟨a, b, ha, hb, hv, hw⟩ := n6W c d
    (σ := 1) (by simpa only [one_smul] using hd1) (by simpa only [one_smul] using hd2)
    (by simpa only [one_mul] using hα) v w hv1 hv2 hw1 hw2
  have h1 : 0 < (d.coord 1).linear u := by rw [hd1]; exact hu2
  have h2 : 0 < (d.coord 2).linear u := by
    rw [hd2]
    change 0 < (c.coord 2).linear u + α * (c.coord 1).linear u
    simpa only [hu1, mul_zero, add_zero] using hu2
  have hs := fFT g x d L u h1 h2 hu
  dsimp only [TangentSpace] at hs ⊢
  rw [hv, hw, map_smul, map_smul, g.b9u _ _ _ ha,
    g.b9u _ _ _ hb, g.cYY x _ (L u),
    g.cYY x _ (L u)]
  linarith
theorem s9A
    (g : RiemannianMetric 2 M) (x : M) (L : Plane →L[ℝ] Plane)
    (c d : AffineBasis (Fin 3) ℝ Plane) {α : ℝ} (hα : α < 0)
    (hd1 : d.coord 1 = -c.coord 2) (hd2 : d.coord 2 = -(c.coord 2 + α • c.coord 1))
    (v w u : Plane)
    (hv1 : 0 < (c.coord 1).linear v) (hv2 : (c.coord 2).linear v = 0)
    (hw1 : (c.coord 1).linear w < 0)
    (hw2 : (c.coord 2 + α • c.coord 1).linear w = 0)
    (hu1 : (c.coord 1).linear u = 0) (hu2 : 0 < (c.coord 2).linear u)
    (hu : L u ≠ 0) :
    g.agT x (L v) (L u) + g.agT x (L w) (L u) =
      2 * Real.pi - g.agT x (L (d 1 - d 0)) (L (d 2 - d 0)) := by
  obtain ⟨a, b, ha, hb, hv, hw⟩ := n6W c d
    (σ := -1) (by simpa only [neg_one_smul] using hd1)
    (by simpa only [neg_one_smul] using hd2) (by linarith) v w hv1 hv2 hw1 hw2
  have h1 : 0 < (d.coord 1).linear (-u) := by
    rw [hd1]
    change 0 < -(c.coord 2).linear (-u)
    simpa only [map_neg, neg_neg] using hu2
  have h2 : 0 < (d.coord 2).linear (-u) := by
    rw [hd2]
    change 0 < -((c.coord 2).linear (-u) + α * (c.coord 1).linear (-u))
    simpa only [map_neg, hu1, neg_zero, mul_zero, add_zero, neg_neg] using hu2
  have hn : L (-u) ≠ 0 := by rwa [map_neg, neg_ne_zero]
  have hs := fFT g x d L (-u) h1 h2 hn
  dsimp only [TangentSpace] at hs ⊢
  rw [L.map_neg u, g.cPh, g.cPh] at hs
  rw [hv, hw, map_smul, map_smul, g.b9u _ _ _ ha,
    g.b9u _ _ _ hb, g.cYY x _ (L u),
    g.cYY x _ (L u)]
  linarith
theorem s9B
    (g : RiemannianMetric 2 M) (x : M) (L : Plane →L[ℝ] Plane)
    (c : AffineBasis (Fin 3) ℝ Plane) (v w u : Plane)
    (hv1 : 0 < (c.coord 1).linear v) (hv2 : (c.coord 2).linear v = 0)
    (hw1 : (c.coord 1).linear w < 0) (hw2 : (c.coord 2).linear w = 0) :
    g.agT x (L v) (L u) + g.agT x (L w) (L u) = Real.pi := by
  have hv : v = (c.coord 1).linear v • (c 1 - c 0) := by
    simpa only [hv2, zero_smul, add_zero] using dNX c v
  have hw : w = (-(c.coord 1).linear w) • (-(c 1 - c 0)) := by
    simpa only [hw2, zero_smul, add_zero, neg_smul, smul_neg, neg_neg] using
      dNX c w
  rw [hv, hw, map_smul, map_smul, map_neg,
    g.b9u _ _ _ hv1,
    g.b9u _ _ _ (neg_pos.mpr hw1), g.cPh]
  ring
namespace afO.aGE.aPD
variable {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qa Plane M} {a b : ℝ}
  {S : D.aGE e R C a b}
  {aWZ aVw : Plane} (K : S.aPD aWZ aVw)
  {δ r : ℝ}
  (B : ∀ i : Fin S.count, (S.piece i).azF (K.atz i) δ r r)
theorem s9D
    (g : RiemannianMetric 2 M)
    (hC : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source)
    (hCi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (i j : Fin S.count) (hij : i.succ = j.castSucc)
    (n6Y : (Fin (B i).faces.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ))
    (n6Z : (Fin (B j).faces.interface.count × Bool) → List (Plane →ᵃ[ℝ] ℝ)) :
    let q := C.symm ((D.edge e.1 e.2).map (S.cut i.succ)) + r • K.direction i.succ
    let L := mfderiv (𝓡 2) (𝓡 2) C q
    ((∑ p : Fin (B i).faces.interface.count × Bool,
      afF g ((B i).faces.adI p)
        ((vE.single ((B i).faces.aa5 p) ((B i).faces.aa5 p).ind).ac7 (n6Y p))
        (C q)) +
     ∑ p : Fin (B j).faces.interface.count × Bool,
      afF g ((B j).faces.adI p)
        ((vE.single ((B j).faces.aa5 p) ((B j).faces.aa5 p).ind).ac7 (n6Z p))
        (C q)) +
      (g.agT (C q) (L ((B i).ajX (B i).faces.agp.castSucc - q))
        (L (K.direction i.succ)) +
       g.agT (C q) (L ((B j).ajX (B j).faces.agr.succ - q))
        (L (K.direction i.succ))) = 2 * Real.pi := by
  let q := C.symm ((D.edge e.1 e.2).map (S.cut i.succ)) + r • K.direction i.succ
  have hlast : (B i).faces.agp.succ = Fin.last (B i).faces.interface.count := by
    apply Fin.ext
    dsimp [ajc.agp]
    have hn := (B i).faces.interface.count_pos
    omega
  have hi : (B i).ajX (B i).faces.agp.succ = q := by
    rw [hlast, (B i).n4b (S.aAR i).le]
    simp only [q, Prod.eta, ContinuousLinearEquiv.symm_apply_apply]
  have hj : (B j).ajX 0 = q := by
    rw [(B j).jlF (S.aAR j).le]
    simp only [q, Prod.eta, ContinuousLinearEquiv.symm_apply_apply, hij]
  have kR4 := (B i).tfu g hC hCi n6Y
  have kR5 := (B j).tft g hC hCi (S.aAR j).le n6Z
  dsimp only at kR4 kR5 ⊢
  simp only [hi, hj, Prod.eta, ContinuousLinearEquiv.symm_apply_apply, ← hij] at kR4 kR5
  have hai := congrArg (fun z : Plane => g.agT (C z)
    ((mfderiv (𝓡 2) (𝓡 2) C z) ((B i).ajX (B i).faces.agp.castSucc - q))
    ((mfderiv (𝓡 2) (𝓡 2) C z) (K.direction i.succ))) hi
  have haj := congrArg (fun z : Plane => g.agT (C z)
    ((mfderiv (𝓡 2) (𝓡 2) C z) ((B j).ajX (B j).faces.agr.succ - q))
    ((mfderiv (𝓡 2) (𝓡 2) C z) (K.direction i.succ))) hj
  rw [hai] at kR4
  rw [haj] at kR5
  change _ + (_ + _) = 2 * Real.pi
  linarith
end afO.aGE.aPD
end PoincareMT.Topology.Surface
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qe S] [T2Space S]
  [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
  (T : awe (M := S))
theorem n3O
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 ∈ (T.bands p i).faces.akz)
    (hcap : ∀ v s, q.1 ∉ ((T.caps v).face s).carrier) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  rw [(T.chains p).go3 (T.bands p) i] at hq
  obtain ⟨t, ht, hq⟩ := hq
  have aIF := (T.graphs p).jlz i ht
  have hleft : t ≠ T.cut p.1.2 false := by
    intro he
    obtain ⟨s, hs⟩ := T.kQM p.1.2 false
    apply hcap (T.decomposition.afi p.1.2 false) s
    have hpoint : T.decomposition.ahk p.1.2 false (T.cut p.1.2 false) = q.1 := by
      simpa only [afO.ahk, Bool.false_eq_true,
        ↓reduceIte, he] using hq
    exact hpoint ▸ hs
  have hright : t ≠ 1 - T.cut p.1.2 true := by
    intro he
    obtain ⟨s, hs⟩ := T.kQM p.1.2 true
    apply hcap (T.decomposition.afi p.1.2 true) s
    have hpoint : T.decomposition.ahk p.1.2 true (T.cut p.1.2 true) = q.1 := by
      simpa only [afO.ahk, ↓reduceIte, he] using hq
    exact hpoint ▸ hs
  exact T.s7F g p.1.2 q
    ⟨lt_of_le_of_ne aIF.1 (Ne.symm hleft), lt_of_le_of_ne aIF.2 hright⟩ hq hcap
theorem s8B
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 ∈ (T.bands p i).faces.carrier)
    (hcap : ∀ v s, q.1 ∉ ((T.caps v).face s).carrier)
    (hleft : q.1 ∉ (T.bands p i).faces.akV)
    (hright : q.1 ∉ (T.bands p i).faces.ajW) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  let B := T.bands p i
  by_cases hint : q.1 ∈ interior B.faces.carrier
  · exact T.s7L g p i q hint
  have hf : q.1 ∈ frontier B.faces.carrier := ⟨subset_closure hq, hint⟩
  rw [B.faces.fF2] at hf
  rcases hf with ((jG | htop) | hl) | hr
  · exact T.n3O g p i q jG hcap
  · rw [← B.faces.dNJ] at htop
    obtain ⟨t, ht, he⟩ := htop
    have ht0 : t ≠ 0 := by
      intro h
      subst t
      apply hleft
      rw [← B.faces.cGN]
      exact ⟨B.faces.height 0, ⟨(B.faces.height_pos (by norm_num)).le, le_rfl⟩, he⟩
    have ht1 : t ≠ 1 := by
      intro h
      subst t
      apply hright
      rw [← B.faces.cyZ]
      exact ⟨B.faces.height 1, ⟨(B.faces.height_pos (by norm_num)).le, le_rfl⟩, he⟩
    apply T.s83 g p i
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩ q
    exact he.symm.trans (B.bLe _)
  · exact False.elim (hleft hl)
  · exact False.elim (hright hr)
theorem s8y
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    {q : S} (hcap : ∀ v s, q ∉ ((T.caps v).face s).carrier)
    (hq : q ∈ (T.bands p i).faces.akV ∪ (T.bands p i).faces.ajW) :
    ∃ j k : Fin (T.graphs p).count, j.succ = k.castSucc ∧
      q ∈ (T.chains p).b0e j.succ '' Icc (0 : ℝ) T.length := by
  rcases hq with hl | hr
  · have hne : i ≠ (T.graphs p).asn := by
      intro he
      rw [he, T.goX] at hl
      exact hcap _ _ ((T.aRS p).hoO T.d4m hl)
    have hipos : 0 < i.val := by
      by_contra h
      exact hne (Fin.ext (by change i.val = 0; omega))
    let j : Fin (T.graphs p).count := ⟨i.val - 1, by omega⟩
    have hji : j.succ = i.castSucc := Fin.ext (by dsimp [j]; omega)
    refine ⟨j, i, hji, ?_⟩
    rw [hji, ← (T.chains p).kQN (T.bands p) i]
    exact hl
  · have hne : i ≠ (T.graphs p).asR := by
      intro he
      rw [he, T.hog] at hr
      exact hcap _ _ ((T.aRT p).hoO T.d4m hr)
    have hilt : i.val + 1 < (T.graphs p).count := by
      by_contra h
      exact hne (Fin.ext (by change i.val = (T.graphs p).count - 1; omega))
    let j : Fin (T.graphs p).count := ⟨i.val + 1, hilt⟩
    refine ⟨i, j, Fin.ext rfl, ?_⟩
    rw [← (T.chains p).jlA (T.bands p) i]
    exact hr
theorem s8A
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i j : Fin (T.graphs p).count) (hij : i.succ = j.castSucc)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hcap : ∀ v s, q.1 ∉ ((T.caps v).face s).carrier)
    (hq : q.1 ∈ (T.chains p).b0e i.succ '' Ico (0 : ℝ) T.length) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  obtain ⟨u, hu, he⟩ := hq
  by_cases hz : u = 0
  · subst u
    apply T.n3O g p i q _ hcap
    rw [(T.chains p).go3 (T.bands p) i]
    exact ⟨(T.graphs p).cut i.succ, ⟨((T.graphs p).aAR i).le, le_rfl⟩,
      ((T.chains p).n3P i).symm.trans he⟩
  · exact T.s7I g p i j hij q
      ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hz), hu.2⟩, he⟩
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qe S] [T2Space S]
  [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
  (T : awe (M := S))
def eoH (q : S) : Prop :=
  ∃ (e : T.decomposition.ajr) (terminal : Bool),
    q = T.decomposition.ahk e terminal (T.cut e terminal)
def eoG (p : T.decomposition.vertices) (q : S) : Prop :=
  (∃ i, q = (T.caps p).akN i) ∨ ∃ i, q = (T.caps p).akO i
def eJP (a : T.decomposition.aoB) (terminal : Bool) : S :=
  (chartAt Plane (T.chart a.1.1 : S)).symm
    (chartAt Plane (T.chart a.1.1 : S)
      (T.decomposition.ahk a.1.2 terminal (T.cut a.1.2 terminal)) +
        T.length • (if terminal then (T.aRT a).direction else (T.aRS a).direction))
omit [T2Space S] in
theorem s9F
    (p : T.decomposition.vertices) (s : Bool × Bool)
    (a : T.decomposition.aoB) (i : Fin (T.graphs a).count)
    {q : S} (hc : q ∈ ((T.caps p).face s).carrier)
    (hb : q ∈ (T.bands a i).faces.carrier)
    (hK : q ∉ acU T.decomposition.centers T.decomposition.radius) :
    T.region p s = a.1.1 := by
  have wD := T.decomposition.d4r a.1.1
    ⟨T.rE_regions a i hb, hK⟩
  by_contra hne
  exact disjoint_left.mp (T.decomposition.jlg (Ne.symm hne))
    wD (T.fbr p s hc)
omit [T2Space S] in
theorem n3Y
    (p : T.decomposition.vertices) (s : Bool × Bool)
    (a : T.decomposition.aoB) (i : Fin (T.graphs a).count)
    {q : S} (hc : q ∈ ((T.caps p).face s).carrier)
    (hb : q ∈ (T.bands a i).faces.carrier)
    (hK : q ∉ acU T.decomposition.centers T.decomposition.radius) :
    (i = (T.graphs a).asn ∧ q ∈ (T.aRS a).be8 T.length) ∨
      (i = (T.graphs a).asR ∧ q ∈ (T.aRT a).be8 T.length) := by
  have hR := T.s9F p s a i hc hb hK
  have hcap : q ∈ T.decomposition.aYG T.caps T.region a.1.1 :=
    mem_iUnion.mpr ⟨⟨(p, s), hR⟩, hc⟩
  have h := T.rE_caps a i ▸ (show q ∈ (T.bands a i).faces.carrier ∩
    T.decomposition.aYG T.caps T.region a.1.1 from ⟨hb, hcap⟩)
  rcases h with h | h
  · split_ifs at h with hi
    · exact Or.inl ⟨hi, h⟩
    · exact False.elim h
  · split_ifs at h with hi
    · exact Or.inr ⟨hi, h⟩
    · exact False.elim h
omit [T2Space S] in
theorem n3Z
    (p : T.decomposition.vertices) (s : Bool × Bool)
    (aIF : ∀ e : T.decomposition.ajr,
      Disjoint ((T.caps p).face s).carrier
        ((T.decomposition.edge e.1 e.2).map '' Ioo (T.cut e false) (1 - T.cut e true)))
    (a : T.decomposition.aoB) (i : Fin (T.graphs a).count)
    {q : S} (hc : q ∈ ((T.caps p).face s).carrier)
    (hb : q ∈ (T.bands a i).faces.carrier)
    (hK : q ∈ acU T.decomposition.centers T.decomposition.radius) :
    T.eoH q := by
  have h := T.rE_boundary a i ▸ (show q ∈ (T.bands a i).faces.carrier ∩
    acU T.decomposition.centers T.decomposition.radius from ⟨hb, hK⟩)
  obtain ⟨t, ht, htq⟩ := h
  have hlo : T.cut a.1.2 false ≤ t := by
    have h := (T.graphs a).aof.monotone (Fin.zero_le i.castSucc)
    rw [(T.graphs a).aJ7] at h
    exact h.trans ht.1
  have hhi : t ≤ 1 - T.cut a.1.2 true := by
    have h := (T.graphs a).aof.monotone (Fin.le_last i.succ)
    rw [(T.graphs a).aId] at h
    exact ht.2.trans h
  by_cases hleft : t = T.cut a.1.2 false
  · exact ⟨a.1.2, false, by simpa only [hleft,
      afO.ahk, Bool.false_eq_true, ite_false] using htq.symm⟩
  by_cases hright : t = 1 - T.cut a.1.2 true
  · exact ⟨a.1.2, true, by simpa only [hright,
      afO.ahk, ite_true] using htq.symm⟩
  exact False.elim (disjoint_left.mp (aIF a.1.2) hc
    ⟨t, ⟨lt_of_le_of_ne hlo (Ne.symm hleft), lt_of_le_of_ne hhi hright⟩, htq⟩)
theorem n30 (a : T.decomposition.aoB)
    {q : S} (hq : q ∈ (T.aRS a).be8 T.length) :
    T.eoH q ∨ q ∈ (T.aRS a).ckK T.length ∨
      q = T.eJP a false := by
  obtain ⟨u, hu, huq⟩ := hq
  by_cases hzero : u = 0
  · subst u
    left
    refine ⟨a.1.2, false, ?_⟩
    have hs : T.decomposition.ahk a.1.2 false (T.cut a.1.2 false) ∈
        (chartAt Plane (T.chart a.1.1 : S)).source := by
      apply T.bxG a.1.1
      have h := T.fbr _ _ (T.aRS a).fbw
      simpa only [(T.aRS a).ab0_region] using h
    simpa only [zero_smul, add_zero, (chartAt Plane (T.chart a.1.1 : S)).left_inv hs] using huq.symm
  by_cases htop : u = T.length
  · right; right
    simpa only [htop, eJP, Bool.false_eq_true, ite_false] using huq.symm
  · exact Or.inr (Or.inl ⟨u,
      ⟨lt_of_le_of_ne hu.1 (Ne.symm hzero), lt_of_le_of_ne hu.2 htop⟩, huq⟩)
theorem n31 (a : T.decomposition.aoB)
    {q : S} (hq : q ∈ (T.aRT a).be8 T.length) :
    T.eoH q ∨ q ∈ (T.aRT a).ckK T.length ∨
      q = T.eJP a true := by
  obtain ⟨u, hu, huq⟩ := hq
  by_cases hzero : u = 0
  · subst u
    left
    refine ⟨a.1.2, true, ?_⟩
    have hs : T.decomposition.ahk a.1.2 true (T.cut a.1.2 true) ∈
        (chartAt Plane (T.chart a.1.1 : S)).source := by
      apply T.bxG a.1.1
      have h := T.fbr _ _ (T.aRT a).fbw
      simpa only [(T.aRT a).ab0_region] using h
    simpa only [zero_smul, add_zero, (chartAt Plane (T.chart a.1.1 : S)).left_inv hs] using huq.symm
  by_cases htop : u = T.length
  · right; right
    simpa only [htop, eJP, ite_true] using huq.symm
  · exact Or.inr (Or.inl ⟨u,
      ⟨lt_of_le_of_ne hu.1 (Ne.symm hzero), lt_of_le_of_ne hu.2 htop⟩, huq⟩)
omit [T2Space S] in
theorem n33 (p : T.decomposition.vertices) (s : Bool × Bool)
    (terminal : Bool) :
    T.eoG p ((((T.caps p).face s).boundary 0).map (if terminal then 1 else 0)) := by
  cases terminal
  · left
    refine ⟨s.1, ?_⟩
    rw [(T.caps p).amf]
    simpa [adz, Fin.succAbove] using
      (T.caps p).dNK s.1 s.2
  · right
    refine ⟨s.2, ?_⟩
    rw [(T.caps p).amf]
    simpa [adz, Fin.succAbove] using
      (T.caps p).dNL s.2 s.1
theorem s9G
    (p : T.decomposition.vertices) {q : S}
    (hq : ∃ s, q ∈ ((T.caps p).face s).carrier)
    (hint : q ∉ interior (⋃ s, ((T.caps p).face s).carrier))
    (htip : ¬ T.eoG p q) :
    ∃ (s : Bool × Bool) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧
      (((T.caps p).face s).boundary 0).map t = q := by
  have cW : q ∈ frontier (⋃ s, ((T.caps p).face s).carrier) :=
    ⟨subset_closure (mem_iUnion.mpr hq), hint⟩
  obtain ⟨s, t, ht, htq⟩ := mem_iUnion.mp ((T.caps p).jlC cW)
  have hzero : t ≠ 0 := by
    intro he
    subst t
    apply htip
    exact htq ▸ T.n33 p s false
  have hone : t ≠ 1 := by
    intro he
    subst t
    apply htip
    exact htq ▸ T.n33 p s true
  exact ⟨s, t, ⟨lt_of_le_of_ne ht.1 (Ne.symm hzero), lt_of_le_of_ne ht.2 hone⟩, htq⟩
theorem jlD (p : T.decomposition.vertices) {q : S}
    (hq : T.eoG p q) (v : T.decomposition.vertices) (s : Bool × Bool) :
    q ∉ (((T.caps v).face s).boundary 0).map '' Ioo (0 : ℝ) 1 := by
  rintro ⟨t, ht, htq⟩
  rcases hq with ⟨i, hi⟩ | ⟨i, hi⟩
  · have aRU := T.fFU v s ht p (i, true) (by
      rw [htq, hi]
      exact ((T.caps p).cPc i (i, true)).mpr rfl)
    have hfalse := T.fFU v s ht p (i, false) (by
      rw [htq, hi]
      exact ((T.caps p).cPc i (i, false)).mpr rfl)
    have he := congrArg Prod.snd (aRU.2.trans hfalse.2.symm)
    exact Bool.noConfusion he
  · have aRU := T.fFU v s ht p (true, i) (by
      rw [htq, hi]
      exact ((T.caps p).cPd i (true, i)).mpr rfl)
    have hfalse := T.fFU v s ht p (false, i) (by
      rw [htq, hi]
      exact ((T.caps p).cPd i (false, i)).mpr rfl)
    have he := congrArg Prod.fst (aRU.2.trans hfalse.2.symm)
    exact Bool.noConfusion he
theorem s9H (p : T.decomposition.vertices)
    (hr : T.length < 1)
    (aIF : ∀ (s : Bool × Bool) (e : T.decomposition.ajr),
      Disjoint ((T.caps p).face s).carrier
        ((T.decomposition.edge e.1 e.2).map '' Ioo (T.cut e false) (1 - T.cut e true)))
    {q : S} (hq : T.eoG p q) (hoZ : ¬ T.eoH q)
    (a : T.decomposition.aGD T.chart T.cut T.graphs) :
    q ∉ (T.bands a.1 a.2).faces.carrier := by
  intro ha
  have hc : ∃ s, q ∈ ((T.caps p).face s).carrier := by
    rcases hq with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨(i, true), hi ▸ ((T.caps p).cPc i (i, true)).mpr rfl⟩
    · exact ⟨(true, i), hi ▸ ((T.caps p).cPd i (true, i)).mpr rfl⟩
  obtain ⟨s, hs⟩ := hc
  have hK : q ∉ acU T.decomposition.centers T.decomposition.radius := by
    intro h
    exact hoZ (T.n3Z p s (aIF s) a.1 a.2 hs ha h)
  rcases T.n3Y p s a.1 a.2 hs ha hK with
    ⟨_, hleft⟩ | ⟨_, hright⟩
  · rcases T.n30 a.1 hleft with h | h | h
    · exact hoZ h
    · exact T.jlD p hq _ _
        ((T.aRS a.1).fbn T.d4m h)
    · apply T.jlD p hq
        (T.decomposition.afi a.1.1.2 false) (T.aRS a.1).ab0
      apply (T.aRS a.1).fbn (r := 1) le_rfl
      exact ⟨T.length, ⟨T.length_pos, hr⟩, by simpa only [eJP,
        Bool.false_eq_true, ite_false] using h.symm⟩
  · rcases T.n31 a.1 hright with h | h | h
    · exact hoZ h
    · exact T.jlD p hq _ _
        ((T.aRT a.1).fbn T.d4m h)
    · apply T.jlD p hq
        (T.decomposition.afi a.1.1.2 true) (T.aRT a.1).ab0
      apply (T.aRT a.1).fbn (r := 1) le_rfl
      exact ⟨T.length, ⟨T.length_pos, hr⟩, by simpa only [eJP,
        ite_true] using h.symm⟩
theorem s9I
    (p : T.decomposition.vertices) {q : S}
    (hq : ∃ s, q ∈ ((T.caps p).face s).carrier)
    (hint : q ∉ interior (⋃ s, ((T.caps p).face s).carrier))
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      q ∉ (T.bands a.1 a.2).faces.carrier) :
    ∃ R : T.decomposition.regions,
      q ∈ (chartAt Plane (T.chart R : S)).symm '' (T.refined.mesh R).tobzA.support ∧
      ∀ s, q ∈ ((T.caps p).face s).carrier → T.region p s = R := by
  have hex : ∃ R : T.decomposition.regions,
      q ∈ (chartAt Plane (T.chart R : S)).symm '' (T.refined.mesh R).tobzA.support := by
    by_contra hn
    push Not at hn
    have lP : ∀ᶠ z in 𝓝 q, ∀ R : T.decomposition.regions, z ∉
        (chartAt Plane (T.chart R : S)).symm '' (T.refined.mesh R).tobzA.support := by
      apply Filter.eventually_all.mpr
      intro R
      have hc : IsClosed ((chartAt Plane (T.chart R : S)).symm ''
          (T.refined.mesh R).tobzA.support) := by
        rw [T.n3g R]
        exact isClosed_closure
      exact hc.isOpen_compl.mem_nhds (hn R)
    have adJ : ∀ᶠ z in 𝓝 q, ∀ a : T.decomposition.vertices × (Bool × Bool),
        a.1 ≠ p → z ∉ ((T.caps a.1).face a.2).carrier := by
      apply Filter.eventually_all.mpr
      intro a
      by_cases ha : a.1 = p
      · exact Filter.Eventually.of_forall (fun _ h => False.elim (h ha))
      · have hnot : q ∉ ((T.caps a.1).face a.2).carrier := by
          intro h
          obtain ⟨s, hs⟩ := hq
          exact disjoint_left.mp (T.jlE a.1 p ha a.2 s) h hs
        filter_upwards [((T.caps a.1).face a.2).aoL.isOpen_compl.mem_nhds hnot]
          with z hz
        exact fun _ => hz
    have aQl : ∀ᶠ z in 𝓝 q,
        ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
          z ∉ (T.bands a.1 a.2).faces.carrier := by
      apply Filter.eventually_all.mpr
      intro a
      exact (T.bands a.1 a.2).faces.aoL.isOpen_compl.mem_nhds (sW a)
    apply hint
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [lP, adJ, aQl] with z eoI s9J s9K
    have hcover : z ∈ ⋃ R ∈ T.decomposition.regions, closure (connectedComponentIn
        (acU T.decomposition.centers T.decomposition.radius)ᶜ R) := by
      rw [T.decomposition.hoF]
      trivial
    obtain ⟨R, hR, hRz⟩ := mem_iUnion₂.mp hcover
    rw [T.refined.cover ⟨R, hR⟩] at hRz
    rcases hRz with (hc | hb) | hk
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hc
      have he : a.1.1 = p := by_contra (fun h => s9J a.1 h ha)
      have he' := congrArg (fun v : T.decomposition.vertices =>
        ((T.caps v).face a.1.2).carrier) he
      exact mem_iUnion.mpr ⟨a.1.2, he' ▸ ha⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hb
      exact False.elim (s9K a.1 ha)
    · exact False.elim (eoI ⟨R, hR⟩ hk)
  obtain ⟨R, hR⟩ := hex
  refine ⟨R, hR, ?_⟩
  intro s hs
  by_contra hne
  exact disjoint_left.mp (T.decomposition.jlg (Ne.symm hne))
    (T.refined.cYP R hR) (T.fbr p s hs)
theorem s9L (p : T.decomposition.vertices)
    (hr : T.length < 1)
    (aIF : ∀ (s : Bool × Bool) (e : T.decomposition.ajr),
      Disjoint ((T.caps p).face s).carrier
        ((T.decomposition.edge e.1 e.2).map '' Ioo (T.cut e false) (1 - T.cut e true)))
    {q : S} (hq : T.eoG p q) (hoZ : ¬ T.eoH q)
    (hint : q ∉ interior (⋃ s, ((T.caps p).face s).carrier)) :
    ∃ R : T.decomposition.regions,
      q ∈ (chartAt Plane (T.chart R : S)).symm '' (T.refined.mesh R).tobzA.support ∧
      q ∈ connectedComponentIn
        (acU T.decomposition.centers T.decomposition.radius)ᶜ R ∧
      (∀ s, q ∈ ((T.caps p).face s).carrier → T.region p s = R) ∧
      ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
        q ∉ (T.bands a.1 a.2).faces.carrier := by
  have hb := T.s9H p hr aIF hq hoZ
  have hc : ∃ s, q ∈ ((T.caps p).face s).carrier := by
    rcases hq with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨(i, true), hi ▸ ((T.caps p).cPc i (i, true)).mpr rfl⟩
    · exact ⟨(true, i), hi ▸ ((T.caps p).cPd i (true, i)).mpr rfl⟩
  obtain ⟨R, hR, aMn⟩ := T.s9I p hc hint hb
  exact ⟨R, hR, T.refined.cYP R hR, aMn, hb⟩
theorem s78 (p : T.decomposition.vertices)
    (aIF : ∀ (s : Bool × Bool) (e : T.decomposition.ajr),
      Disjoint ((T.caps p).face s).carrier
        ((T.decomposition.edge e.1 e.2).map '' Ioo (T.cut e false) (1 - T.cut e true)))
    {q : S} (hq : ∃ s, q ∈ ((T.caps p).face s).carrier) :
    q ∈ interior (⋃ s, ((T.caps p).face s).carrier) ∨
      T.eoH q ∨
      (T.eoG p q ∧ ¬ T.eoH q ∧
        q ∉ interior (⋃ s, ((T.caps p).face s).carrier)) ∨
      (∃ (s : Bool × Bool) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧
        (((T.caps p).face s).boundary 0).map t = q ∧
        ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
          q ∉ (T.bands a.1 a.2).faces.carrier) ∨
      (∃ a : T.decomposition.aoB,
        q ∈ (T.aRS a).ckK T.length ∨
          q ∈ (T.aRT a).ckK T.length) ∨
      ∃ (a : T.decomposition.aoB) (terminal : Bool),
        q = T.eJP a terminal := by
  by_cases hint : q ∈ interior (⋃ s, ((T.caps p).face s).carrier)
  · exact Or.inl hint
  right
  by_cases htip : T.eoH q
  · exact Or.inl htip
  right
  by_cases o9 : T.eoG p q
  · exact Or.inl ⟨o9, htip, hint⟩
  right
  obtain ⟨s, t, ht, htq⟩ := T.s9G p hq hint o9
  by_cases hb : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      q ∉ (T.bands a.1 a.2).faces.carrier
  · exact Or.inl ⟨s, t, ht, htq, hb⟩
  right
  push Not at hb
  obtain ⟨a, ha⟩ := hb
  have hc : q ∈ ((T.caps p).face s).carrier :=
    htq ▸ (((T.caps p).d4o s s ht).mpr rfl)
  have hK : q ∉ acU T.decomposition.centers T.decomposition.radius := by
    intro h
    exact htip (T.n3Z p s (aIF s) a.1 a.2 hc ha h)
  rcases T.n3Y p s a.1 a.2 hc ha hK with
    ⟨_, hleft⟩ | ⟨_, hright⟩
  · rcases T.n30 a.1 hleft with h | h | h
    · exact False.elim (htip h)
    · exact Or.inl ⟨a.1, Or.inl h⟩
    · exact Or.inr ⟨a.1, false, h⟩
  · rcases T.n31 a.1 hright with h | h | h
    · exact False.elim (htip h)
    · exact Or.inl ⟨a.1, Or.inr h⟩
    · exact Or.inr ⟨a.1, true, h⟩
end PoincareMT.Topology.Surface.awe
end
end
section
open Set Metric IsManifold
open scoped Manifold ContDiff
namespace PoincareMT.M25.abJ
theorem rRh
    (e : OpenPartialHomeomorph E3 vG) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hes : e.source = ball 0 R)
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hdis : Disjoint e.target
      ((fun x : vG => -x) '' e.target)) :
    let q := e 0
    let D := e '' closedBall 0 r
    let m := (r + R) / 2
    let Fix := (e '' ball 0 m ∪
      (fun x : vG => -x) '' (e '' ball 0 m))ᶜ
    ∃ (rho : OpenPartialHomeomorph ℝ ℝ)
      (H : OpenPartialHomeomorph vG vG),
      rho.source = Ioo 0 R ∧ rho.target = Ioo r R ∧
      ContDiffOn ℝ ∞ rho rho.source ∧
      ContDiffOn ℝ ∞ rho.symm rho.target ∧
      StrictMonoOn (rho : ℝ → ℝ) rho.source ∧
      EqOn (rho : ℝ → ℝ) id (Ico m R) ∧
      EqOn (rho.symm : ℝ → ℝ) id (Ico m R) ∧
      H.source = ({q, -q} : Set vG)ᶜ ∧
      H.target = (D ∪ (fun x : vG => -x) '' D)ᶜ ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ H H.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ H.symm H.target ∧
      IsConnected H.target ∧
      (∀ x ∈ H.source, H (-x) = -H x) ∧
      (∀ x ∈ H.target, H.symm (-x) = -H.symm x) ∧
      EqOn (H : vG → vG) id Fix ∧
      EqOn (H.symm : vG → vG) id Fix ∧
      (∀ x : E3, 0 < ‖x‖ → ‖x‖ < R →
        H (e x) = e ((rho ‖x‖ / ‖x‖) • x)) ∧
      (∀ x : E3, r < ‖x‖ → ‖x‖ < R →
        H.symm (e x) = e ((rho.symm ‖x‖ / ‖x‖) • x)) := by
  classical
  let m := (r + R) / 2
  have hrm : r < m := by dsimp [m]; linarith
  have hmR : m < R := by dsimp [m]; linarith
  have hm : 0 < m := hr.trans hrm
  have hR : 0 < R := hr.trans hrR
  obtain ⟨tau, hts, htt, htd, g1a, htm, htf, htif⟩ :=
    Real.rQI
      (a := -R) (r := -m) (b := 0) (c := -r)
      (by linarith) (by linarith) (by linarith)
  have gb9 {s : ℝ} (hs : s ∈ Ioo 0 R) : -s ∈ tau.source := by
    rw [hts]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have npE {s : ℝ} (hs : s ∈ Ioo r R) : -s ∈ tau.target := by
    rw [htt]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have cHH {s : ℝ} (hs : s ∈ Ioo 0 R) : -tau (-s) ∈ Ioo r R := by
    have hh := htt ▸ tau.map_source (gb9 hs)
    exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have addA {s : ℝ} (hs : s ∈ Ioo r R) : -tau.symm (-s) ∈ Ioo 0 R := by
    have hh := hts ▸ tau.map_target (npE hs)
    exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hrd : ContDiffOn ℝ ∞ (fun s => -tau (-s)) (Ioo 0 R) :=
    (htd.comp contDiff_neg.contDiffOn (fun _ hs => gb9 hs)).neg
  have hrid : ContDiffOn ℝ ∞ (fun s => -tau.symm (-s)) (Ioo r R) :=
    (g1a.comp contDiff_neg.contDiffOn (fun _ hs => npE hs)).neg
  let rho : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := fun s => -tau (-s)
      invFun := fun s => -tau.symm (-s)
      source := Ioo 0 R
      target := Ioo r R
      map_source' := fun _ hs => cHH hs
      map_target' := fun _ hs => addA hs
      left_inv' := fun s hs => by
        rw [neg_neg, tau.left_inv (gb9 hs), neg_neg]
      right_inv' := fun s hs => by
        rw [neg_neg, tau.right_inv (npE hs), neg_neg]
      open_source := isOpen_Ioo
      open_target := isOpen_Ioo
      continuousOn_toFun := hrd.continuousOn
      continuousOn_invFun := hrid.continuousOn }
  have cOs : StrictMonoOn (rho : ℝ → ℝ) rho.source := by
    intro s hs t ht hst
    exact neg_lt_neg (htm (gb9 ht) (gb9 hs) (neg_lt_neg hst))
  have a2N : EqOn (rho : ℝ → ℝ) id (Ico m R) := by
    intro s hs
    change -tau (-s) = s
    rw [htf ⟨by linarith [hs.2], by linarith [hs.1]⟩, id_eq, neg_neg]
  have rRi : EqOn (rho.symm : ℝ → ℝ) id (Ico m R) := by
    intro s hs
    change -tau.symm (-s) = s
    rw [htif ⟨by linarith [hs.2], by linarith [hs.1]⟩, id_eq, neg_neg]
  let A0 : Set E3 := {x | 0 < ‖x‖ ∧ ‖x‖ < R}
  let Ar : Set E3 := {x | r < ‖x‖ ∧ ‖x‖ < R}
  let B : E3 → E3 := fun x => (rho ‖x‖ / ‖x‖) • x
  let Bi : E3 → E3 := fun x => (rho.symm ‖x‖ / ‖x‖) • x
  have bHU {x : E3} (hx : x ∈ A0) : ‖B x‖ = rho ‖x‖ := by
    have hp := hr.trans (rho.map_source hx).1
    dsimp only [B]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hp hx.1),
      div_mul_cancel₀ _ hx.1.ne']
  have rRj {x : E3} (hx : x ∈ Ar) : ‖Bi x‖ = rho.symm ‖x‖ := by
    have hp := (rho.map_target hx).1
    dsimp only [Bi]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hp (hr.trans hx.1)),
      div_mul_cancel₀ _ (hr.trans hx.1).ne']
  have cGs : MapsTo B A0 Ar := by
    intro x hx
    change r < ‖B x‖ ∧ ‖B x‖ < R
    rw [bHU hx]
    exact rho.map_source hx
  have rRk : MapsTo Bi Ar A0 := by
    intro x hx
    change 0 < ‖Bi x‖ ∧ ‖Bi x‖ < R
    rw [rRj hx]
    exact rho.map_target hx
  have ldX {x : E3} (hx : x ∈ A0) : Bi (B x) = x := by
    change (rho.symm ‖B x‖ / ‖B x‖) • ((rho ‖x‖ / ‖x‖) • x) = x
    rw [bHU hx, rho.left_inv hx, smul_smul]
    have hp := hr.trans (rho.map_source hx).1
    rw [div_mul_div_comm, mul_comm ‖x‖, div_self (mul_ne_zero hp.ne' hx.1.ne'), one_smul]
  have h9E {x : E3} (hx : x ∈ Ar) : B (Bi x) = x := by
    change (rho ‖Bi x‖ / ‖Bi x‖) • ((rho.symm ‖x‖ / ‖x‖) • x) = x
    rw [rRj hx, rho.right_inv hx, smul_smul]
    have hp := (rho.map_target hx).1
    rw [div_mul_div_comm, mul_comm ‖x‖,
      div_self (mul_ne_zero hp.ne' (hr.trans hx.1).ne'), one_smul]
  have hBd : ContDiffOn ℝ ∞ B A0 := by
    intro x hx
    have hn := contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hx.1)
    have hh := (hrd.contDiffAt (isOpen_Ioo.mem_nhds hx)).comp x hn
    exact ((hh.div hn hx.1.ne').smul contDiffAt_id).contDiffWithinAt
  have kuF : ContDiffOn ℝ ∞ Bi Ar := by
    intro x hx
    have hn := contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp (hr.trans hx.1))
    have hh := (hrid.contDiffAt (isOpen_Ioo.mem_nhds hx)).comp x hn
    exact ((hh.div hn (hr.trans hx.1).ne').smul contDiffAt_id).contDiffWithinAt
  let RB : OpenPartialHomeomorph E3 E3 :=
    { toFun := B
      invFun := Bi
      source := A0
      target := Ar
      map_source' := cGs
      map_target' := rRk
      left_inv' := fun _ hx => ldX hx
      right_inv' := fun _ hx => h9E hx
      open_source := (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
      open_target := (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
      continuousOn_toFun := hBd.continuousOn
      continuousOn_invFun := kuF.continuousOn }
  let q := e 0
  let D := e '' closedBall 0 r
  let E := e '' ball 0 m
  let K := (e.symm.trans RB).trans e
  have hzero : (0 : E3) ∈ e.source := by rw [hes]; simpa using hR
  have hq : q ∈ e.target := e.map_source hzero
  have aBz : D ⊆ e.target := e.e6r hes hrR
  have hEs : E ⊆ e.target := by
    rintro x ⟨v, hv, rfl⟩
    exact e.map_source (hes.symm ▸ ball_subset_ball hmR.le hv)
  have bS9 (V : Set vG) (x : vG) :
      x ∈ (fun y : vG => -y) '' V ↔ -x ∈ V := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [neg_neg] using hy
    · intro hx
      exact ⟨-x, hx, neg_neg x⟩
  have kw2 {x : vG} (hx : x ∈ e.target) : -x ∉ e.target := by
    intro hh
    exact disjoint_left.mp hdis hx ((bS9 e.target x).mpr hh)
  have hnorm {x : vG} (hx : x ∈ e.target) : ‖e.symm x‖ < R := by
    simpa only [hes, mem_ball_zero_iff] using e.map_target hx
  have kk0 {x : vG} (hx : x ∈ e.target) : x ∉ D ↔ r < ‖e.symm x‖ := by
    constructor
    · intro hd
      exact lt_of_not_ge fun hn => hd ⟨e.symm x,
        mem_closedBall_zero_iff.mpr hn, e.right_inv hx⟩
    · intro hn
      rintro ⟨v, hv, hvx⟩
      have heq : v = e.symm x := e.injOn
        (hes.symm ▸ closedBall_subset_ball hrR hv) (e.map_target hx)
        (hvx.trans (e.right_inv hx).symm)
      exact (not_le_of_gt hn) (heq ▸ mem_closedBall_zero_iff.mp hv)
  have bn8 (x : vG) : x ∈ K.source ↔ x ∈ e.target ∧ x ≠ q := by
    constructor
    · intro hx
      refine ⟨hx.1.1, ?_⟩
      intro hxq
      have hn : 0 < ‖e.symm x‖ := hx.1.2.1
      rw [hxq, e.left_inv hzero, norm_zero] at hn
      exact lt_irrefl _ hn
    · rintro ⟨hx, hxq⟩
      have hn : 0 < ‖e.symm x‖ := norm_pos_iff.mpr fun h0 =>
        hxq ((e.right_inv hx).symm.trans (congrArg e h0))
      have hz : e.symm x ∈ A0 := ⟨hn, hnorm hx⟩
      exact ⟨⟨hx, hz⟩, hes.symm ▸ mem_ball_zero_iff.mpr (cGs hz).2⟩
  have aWm (x : vG) : x ∈ K.target ↔ x ∈ e.target ∧ x ∉ D := by
    constructor
    · intro hx
      exact ⟨hx.1, (kk0 hx.1).mpr hx.2.1.1⟩
    · rintro ⟨hx, hxd⟩
      have hz : e.symm x ∈ Ar := ⟨(kk0 hx).mp hxd, hnorm hx⟩
      refine ⟨hx, hz, ?_⟩
      change Bi (e.symm x) ∈ e.source
      rw [hes]
      exact mem_ball_zero_iff.mpr (rRk hz).2
  have hKd : ContMDiffOn (𝓡 3) (𝓡 3) ∞ K K.source :=
    he.comp (hBd.contMDiffOn.comp (hei.mono (fun _ hx => hx.1.1))
      (fun _ hx => hx.1.2)) (fun _ hx => hx.2)
  have h5P : ContMDiffOn (𝓡 3) (𝓡 3) ∞ K.symm K.target :=
    he.comp (kuF.contMDiffOn.comp (hei.mono inter_subset_left)
      (fun _ hx => hx.2.1)) (fun _ hx => hx.2.2)
  have cDa {x : vG} (hx : x ∈ e.target) (hxe : x ∉ E) :
      K x = x ∧ K.symm x = x := by
    have hn : m ≤ ‖e.symm x‖ := le_of_not_gt fun hh =>
      hxe ⟨e.symm x, mem_ball_zero_iff.mpr hh, e.right_inv hx⟩
    have hp : 0 < ‖e.symm x‖ := hm.trans_le hn
    constructor
    · change e ((rho ‖e.symm x‖ / ‖e.symm x‖) • e.symm x) = x
      rw [a2N ⟨hn, hnorm hx⟩, id_eq, div_self hp.ne', one_smul, e.right_inv hx]
    · change e ((rho.symm ‖e.symm x‖ / ‖e.symm x‖) • e.symm x) = x
      rw [rRi ⟨hn, hnorm hx⟩, id_eq, div_self hp.ne', one_smul, e.right_inv hx]
  let Src : Set vG := ({q, -q} : Set vG)ᶜ
  let Tgt : Set vG := (D ∪ (fun x : vG => -x) '' D)ᶜ
  let Fix : Set vG := (E ∪ (fun x : vG => -x) '' E)ᶜ
  let f : vG → vG := fun x =>
    if x ∈ e.target then K x else if -x ∈ e.target then -K (-x) else x
  let fi : vG → vG := fun x =>
    if x ∈ e.target then K.symm x else if -x ∈ e.target then -K.symm (-x) else x
  have hsrc (x : vG) : x ∈ Src ↔ x ≠ q ∧ x ≠ -q := by
    simp only [Src, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  have aKg (x : vG) : x ∈ Tgt ↔ x ∉ D ∧ -x ∉ D := by
    simp only [Tgt, mem_compl_iff, mem_union, bS9, not_or]
  have hfix (x : vG) : x ∈ Fix ↔ x ∉ E ∧ -x ∉ E := by
    simp only [Fix, mem_compl_iff, mem_union, bS9, not_or]
  have kw3 {x : vG} (hx : x ∈ Src) : -x ∈ Src := by
    obtain ⟨hxq, hxn⟩ := (hsrc x).mp hx
    apply (hsrc (-x)).mpr
    constructor
    · intro hh
      exact hxn (by simpa only [neg_neg] using congrArg Neg.neg hh)
    · intro hh
      exact hxq (neg_injective hh)
  have addB {x : vG} (hx : x ∈ Tgt) : -x ∈ Tgt := by
    simpa only [aKg, neg_neg, and_comm] using (aKg x).mp hx
  have rRl {x : vG} (hx : x ∈ K.target) : x ∈ Tgt := by
    obtain ⟨hxt, hxd⟩ := (aWm x).mp hx
    exact (aKg x).mpr ⟨hxd, fun hn => kw2 hxt (aBz hn)⟩
  have rRm {x : vG} (hx : x ∈ K.source) : x ∈ Src := by
    obtain ⟨hxt, hxq⟩ := (bn8 x).mp hx
    refine (hsrc x).mpr ⟨hxq, ?_⟩
    intro hh
    exact kw2 hxt (by simpa only [hh, neg_neg] using hq)
  have hfP {x : vG} (hx : x ∈ e.target) : f x = K x := if_pos hx
  have e6t {x : vG} (hx : x ∈ e.target) : fi x = K.symm x := if_pos hx
  have hfN {x : vG} (hx : -x ∈ e.target) : f x = -K (-x) := by
    have hn : x ∉ e.target := by simpa only [neg_neg] using kw2 hx
    simp only [f, if_neg hn, if_pos hx]
  have g1b {x : vG} (hx : -x ∈ e.target) : fi x = -K.symm (-x) := by
    have hn : x ∉ e.target := by simpa only [neg_neg] using kw2 hx
    simp only [fi, if_neg hn, if_pos hx]
  have rRn (x : vG) : f (-x) = -f x := by
    by_cases hx : x ∈ e.target
    · rw [hfP hx, hfN (by simpa only [neg_neg] using hx), neg_neg]
    · by_cases hn : -x ∈ e.target
      · rw [hfN hn, hfP hn, neg_neg]
      · simp only [f, if_neg hx, if_neg hn, neg_neg]
  have rRo (x : vG) : fi (-x) = -fi x := by
    by_cases hx : x ∈ e.target
    · rw [e6t hx, g1b (by simpa only [neg_neg] using hx), neg_neg]
    · by_cases hn : -x ∈ e.target
      · rw [g1b hn, e6t hn, neg_neg]
      · simp only [fi, if_neg hx, if_neg hn, neg_neg]
  have aEP : MapsTo f Src Tgt := by
    intro x hx
    by_cases ht : x ∈ e.target
    · rw [hfP ht]
      exact rRl (K.map_source ((bn8 x).mpr ⟨ht, ((hsrc x).mp hx).1⟩))
    · by_cases hn : -x ∈ e.target
      · rw [hfN hn]
        exact addB (rRl (K.map_source
          ((bn8 (-x)).mpr ⟨hn, ((hsrc (-x)).mp (kw3 hx)).1⟩)))
      · simp only [f, if_neg ht, if_neg hn]
        exact (aKg x).mpr ⟨fun hd => ht (aBz hd), fun hd => hn (aBz hd)⟩
  have addC : MapsTo fi Tgt Src := by
    intro x hx
    by_cases ht : x ∈ e.target
    · rw [e6t ht]
      exact rRm (K.map_target ((aWm x).mpr ⟨ht, ((aKg x).mp hx).1⟩))
    · by_cases hn : -x ∈ e.target
      · rw [g1b hn]
        exact kw3 (rRm (K.map_target
          ((aWm (-x)).mpr ⟨hn, ((aKg x).mp hx).2⟩)))
      · simp only [fi, if_neg ht, if_neg hn]
        refine (hsrc x).mpr ⟨fun hh => ht (hh.symm ▸ hq), ?_⟩
        intro hh
        exact hn (by simpa only [hh, neg_neg] using hq)
  have fmA {x : vG} (hx : x ∈ Src) : fi (f x) = x := by
    by_cases ht : x ∈ e.target
    · have hk := (bn8 x).mpr ⟨ht, ((hsrc x).mp hx).1⟩
      rw [hfP ht, e6t ((aWm _).mp (K.map_source hk)).1, K.left_inv hk]
    · by_cases hn : -x ∈ e.target
      · have hk := (bn8 (-x)).mpr ⟨hn, ((hsrc (-x)).mp (kw3 hx)).1⟩
        rw [hfN hn, rRo, e6t ((aWm _).mp (K.map_source hk)).1,
          K.left_inv hk, neg_neg]
      · simp only [f, fi, if_neg ht, if_neg hn]
  have lTs {x : vG} (hx : x ∈ Tgt) : f (fi x) = x := by
    by_cases ht : x ∈ e.target
    · have hk := (aWm x).mpr ⟨ht, ((aKg x).mp hx).1⟩
      rw [e6t ht, hfP ((bn8 _).mp (K.map_target hk)).1, K.right_inv hk]
    · by_cases hn : -x ∈ e.target
      · have hk := (aWm (-x)).mpr ⟨hn, ((aKg x).mp hx).2⟩
        rw [g1b hn, rRn, hfP ((bn8 _).mp (K.map_target hk)).1,
          K.right_inv hk, neg_neg]
      · simp only [f, fi, if_neg ht, if_neg hn]
  have byU : EqOn f id Fix := by
    intro x hx
    obtain ⟨hxE, npF⟩ := (hfix x).mp hx
    by_cases ht : x ∈ e.target
    · exact (hfP ht).trans (cDa ht hxE).1
    · by_cases hn : -x ∈ e.target
      · rw [hfN hn, (cDa hn npF).1, neg_neg]
        rfl
      · exact by simp only [f, if_neg ht, if_neg hn, id_eq]
  have rRp : EqOn fi id Fix := by
    intro x hx
    obtain ⟨hxE, npF⟩ := (hfix x).mp hx
    by_cases ht : x ∈ e.target
    · exact (e6t ht).trans (cDa ht hxE).2
    · by_cases hn : -x ∈ e.target
      · rw [g1b hn, (cDa hn npF).2, neg_neg]
        rfl
      · exact by simp only [fi, if_neg ht, if_neg hn, id_eq]
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hneg : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : vG => -x) :=
    contMDiff_neg_sphere
  let Mid := e '' closedBall 0 m
  let Outside := (Mid ∪ (fun x : vG => -x) '' Mid)ᶜ
  have rRq : IsCompact Mid := e.g07 hes hmR
  have mIp : IsOpen Outside :=
    (rRq.union (rRq.image hneg.continuous)).isClosed.isOpen_compl
  have rRr : Outside ⊆ Fix := by
    intro x hx hh
    apply hx
    rcases hh with hh | hh
    · exact Or.inl (image_mono ball_subset_closedBall hh)
    · exact Or.inr (image_mono (image_mono ball_subset_closedBall) hh)
  have rRs {x : vG} (hx : x ∉ e.target) (hn : -x ∉ e.target) :
      x ∈ Outside := by
    rintro (hy | hy)
    · exact hx (e.e6r hes hmR hy)
    · exact hn (e.e6r hes hmR ((bS9 Mid x).mp hy))
  have hfd : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f Src := by
    intro x hx
    by_cases ht : x ∈ e.target
    · have hk := (bn8 x).mpr ⟨ht, ((hsrc x).mp hx).1⟩
      exact (((hKd x hk).contMDiffAt (K.open_source.mem_nhds hk)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (e.open_target.mem_nhds ht)
          (fun y hy => hfP hy))).contMDiffWithinAt
    · by_cases hn : -x ∈ e.target
      · have hk := (bn8 (-x)).mpr ⟨hn, ((hsrc (-x)).mp (kw3 hx)).1⟩
        have hh := (hneg (K (-x))).comp x
          (((hKd (-x) hk).contMDiffAt (K.open_source.mem_nhds hk)).comp x (hneg x))
        exact (hh.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
          ((e.open_target.preimage hneg.continuous).mem_nhds hn)
          (fun y hy => hfN hy))).contMDiffWithinAt
      · exact ((contMDiff_id x).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
          (mIp.mem_nhds (rRs ht hn))
          (fun y hy => byU (rRr hy)))).contMDiffWithinAt
  have gWm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ fi Tgt := by
    intro x hx
    by_cases ht : x ∈ e.target
    · have hk := (aWm x).mpr ⟨ht, ((aKg x).mp hx).1⟩
      exact (((h5P x hk).contMDiffAt (K.open_target.mem_nhds hk)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (e.open_target.mem_nhds ht)
          (fun y hy => e6t hy))).contMDiffWithinAt
    · by_cases hn : -x ∈ e.target
      · have hk := (aWm (-x)).mpr ⟨hn, ((aKg x).mp hx).2⟩
        have hh := (hneg (K.symm (-x))).comp x
          (((h5P (-x) hk).contMDiffAt (K.open_target.mem_nhds hk)).comp x (hneg x))
        exact (hh.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
          ((e.open_target.preimage hneg.continuous).mem_nhds hn)
          (fun y hy => g1b hy))).contMDiffWithinAt
      · exact ((contMDiff_id x).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
          (mIp.mem_nhds (rRs ht hn))
          (fun y hy => rRp (rRr hy)))).contMDiffWithinAt
  have bhY : IsCompact D := e.g07 hes hrR
  let H : OpenPartialHomeomorph vG vG :=
    { toFun := f
      invFun := fi
      source := Src
      target := Tgt
      map_source' := aEP
      map_target' := addC
      left_inv' := fun _ hx => fmA hx
      right_inv' := fun _ hx => lTs hx
      open_source := ((finite_singleton (-q)).insert q).isClosed.isOpen_compl
      open_target := (bhY.union (bhY.image hneg.continuous)).isClosed.isOpen_compl
      continuousOn_toFun := hfd.continuousOn
      continuousOn_invFun := gWm.continuousOn }
  let theta := aK0 q
  have addD : theta.symm '' ({0} : Set E3)ᶜ = Src := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzt : z ∈ theta.target := by rw [c36]; trivial
      refine (hsrc _).mpr ⟨?_, ?_⟩
      · simpa only [theta, cUG, mem_compl_iff, mem_singleton_iff]
          using theta.map_target hzt
      · intro hh
        have heq := congrArg theta hh
        rw [theta.right_inv hzt, gPm] at heq
        exact hz heq
    · intro hx
      obtain ⟨hxq, hxn⟩ := (hsrc x).mp hx
      have hxs : x ∈ theta.source := by
        simpa only [theta, cUG, mem_compl_iff, mem_singleton_iff]
          using hxq
      refine ⟨theta x, ?_, theta.left_inv hxs⟩
      intro hh
      have hh' := congrArg theta.symm hh
      rw [theta.left_inv hxs, iJT] at hh'
      exact hxn hh'
  have ep5 : IsConnected Src := by
    rw [← addD]
    exact (isConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank]; norm_num) (0 : E3)).image theta.symm
      (theta.symm.continuousOn.mono (by
        rw [OpenPartialHomeomorph.symm_source, c36]
        exact subset_univ _))
  have hTgt : IsConnected H.target := by
    rw [← H.image_source_eq_target]
    exact ep5.image H H.continuousOn
  refine ⟨rho, H, rfl, rfl, hrd, hrid, cOs, a2N, rRi, rfl, rfl,
    hfd, gWm, hTgt, fun x _ => rRn x, fun x _ => rRo x, byU, rRp, ?_, ?_⟩
  · intro x _ hxR
    have hx : x ∈ e.source := hes.symm ▸ mem_ball_zero_iff.mpr hxR
    change f (e x) = e (B x)
    rw [hfP (e.map_source hx)]
    change e (B (e.symm (e x))) = e (B x)
    rw [e.left_inv hx]
  · intro x _ hxR
    have hx : x ∈ e.source := hes.symm ▸ mem_ball_zero_iff.mpr hxR
    change fi (e x) = e (Bi x)
    rw [e6t (e.map_source hx)]
    change e (Bi (e.symm (e x))) = e (Bi x)
    rw [e.left_inv hx]
end PoincareMT.M25.abJ
end
section
open Set Metric
open scoped Manifold ContDiff
namespace PoincareMT.M25.abJ.aY1
theorem rRy
    (hD : cgn)
    {erk rRz : aZ × ℝ → E3}
    (S1 : aY1 erk (1 / 4))
    (S2 : aY1 rRz (1 / 4))
    (dzs : bIR erk)
    (fdl : bIR rRz) :
    ∃ Z : Qa E3 E3,
      Z.source = ball 0 (S1.radial (3 / 4)) ∧
      Z.target = ball 0 (S2.radial (3 / 4)) ∧
      Qg (𝓡 3) (𝓡 3) ∞ Z Z.source ∧
      Qg (𝓡 3) (𝓡 3) ∞ Z.symm Z.target ∧
      Z 0 = 0 ∧ Z.symm 0 = 0 ∧
      (∀ (q : aZ) (t : ℝ), t ∈ Icc (1 / 2) (3 / 4) →
        Z (S1.radial t • (S1.amf q).val) =
          S2.radial t • (S2.amf q).val) ∧
      (∀ (q : aZ) (t : ℝ), t ∈ Ico (1 / 2) (3 / 4) →
        Z.symm (S2.radial t • (S2.amf q).val) =
          S1.radial t • (S1.amf q).val) ∧
      Z '' {x : E3 |
          S1.radial (1 / 2) < ‖x‖ ∧ ‖x‖ < S1.radial (3 / 4)} =
        {y : E3 |
          S2.radial (1 / 2) < ‖y‖ ∧ ‖y‖ < S2.radial (3 / 4)} ∧
      Z.symm '' {y : E3 |
          S2.radial (1 / 2) < ‖y‖ ∧ ‖y‖ < S2.radial (3 / 4)} =
        {x : E3 |
          S1.radial (1 / 2) < ‖x‖ ∧ ‖x‖ < S1.radial (3 / 4)} := by
  classical
  let d0 := S1.radial (5 / 16)
  let a0 := S1.radial (3 / 8)
  let b0 := S1.radial (1 / 2)
  let c0 := S1.radial (3 / 4)
  let R0 := S1.radial (7 / 8)
  let S0 := S2.radial (3 / 4)
  have h7n := S1.ggq dzs (by norm_num)
  have rRA := S2.ggq fdl (by norm_num)
  have kw4 : Icc (5 / 16 : ℝ) (7 / 8) ⊆ Ioo (1 / 4) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have addN : Icc (5 / 16 : ℝ) (7 / 8) ⊆ Ico (1 / 4) 1 :=
    fun _ ht => Ioo_subset_Ico_self (kw4 ht)
  obtain ⟨R1, rRB, kw5, hR1f, _, rRC, addP⟩ :=
    (S1.bjd.mono addN).rQJ
      (by norm_num) (h7n.mono kw4)
      (fun t ht => S1.kw6 dzs (by norm_num)
        (kw4 (Ioo_subset_Icc_self ht)))
  have hd : 0 < d0 := S1.bqT _ (by norm_num)
  have hda : d0 < a0 := S1.bjd (by norm_num) (by norm_num) (by norm_num)
  have hab : a0 < b0 := S1.bjd (by norm_num) (by norm_num) (by norm_num)
  have hbc : b0 < c0 := S1.bjd (by norm_num) (by norm_num) (by norm_num)
  have hcR : c0 < R0 := S1.bjd (by norm_num) (by norm_num) (by norm_num)
  have ha : 0 < a0 := hd.trans hda
  have hb : 0 < b0 := ha.trans hab
  have hc : 0 < c0 := hb.trans hbc
  have hS : 0 < S0 := S2.bqT _ (by norm_num)
  have yQ {r : ℝ} (hr : r ∈ Ioo d0 R0) : R1.symm r ∈ Ioo (1 / 4 : ℝ) 1 :=
    kw4 (Ioo_subset_Icc_self (rRB ▸ R1.map_target (kw5.symm ▸ hr)))
  let f : ℝ → ℝ := fun r => S2.radial (R1.symm r)
  have hf : ContDiffOn ℝ ∞ f (Ioo d0 R0) :=
    rRA.comp (kw5 ▸ rRC) (fun _ hr => yQ hr)
  have hfpos : ∀ r ∈ Ioo d0 R0, 0 < f r :=
    fun r hr => S2.bqT _ (Ioo_subset_Ico_self (yQ hr))
  have hfderiv : ∀ r ∈ Icc a0 c0, 0 < deriv f r := by
    intro r hr
    have hrT : r ∈ R1.target := kw5.symm ▸ ⟨hda.trans_le hr.1, hr.2.trans_lt hcR⟩
    have hx := yQ (kw5 ▸ hrT)
    have hd2 := ((rRA.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
      (by simp)).hasDerivAt
    have hdi := ((rRC.contDiffAt (R1.open_target.mem_nhds hrT)).differentiableAt
      (by simp)).hasDerivAt
    have hcomp := hd2.comp r hdi
    change HasDerivAt f
      (deriv S2.radial (R1.symm r) * deriv (R1.symm : ℝ → ℝ) r) r at hcomp
    rw [hcomp.deriv]
    exact mul_pos (S2.kw6 fdl (by norm_num) hx) (addP r hrT).1
  have hfeq (t : ℝ) (ht : t ∈ Icc (3 / 8 : ℝ) (3 / 4)) :
      f (S1.radial t) = S2.radial t := by
    have htR : t ∈ R1.source := by
      rw [rRB]
      constructor <;> linarith [ht.1, ht.2]
    have hi := R1.left_inv htR
    rw [hR1f] at hi
    exact congrArg S2.radial hi
  have hfc : f c0 = S0 := hfeq _ (by norm_num)
  obtain ⟨tau, k, a0z, bdG, kB, cWp, _, fzK, _, bSO, _,
    e4K, _, _, rRD, addQ, addR⟩ :=
    Real.rQQ hd hda hab hbc hcR hf hfpos hfderiv
  have rRE : tau.target = Ioo (-S0) S0 := by rw [bdG, hfc]
  have hnS : tau a0 < S0 := by
    have cJu : a0 ∈ tau.source := by rw [a0z]; constructor <;> linarith
    exact (rRE ▸ tau.map_source cJu).2
  obtain ⟨Q, hQs, hQt, hQf, _, hQ, hQi, hQ0, iIT, _, _, _, _, addS⟩ :=
    tau.rQT (E := E3) (R := c0) (S := S0)
      (m := a0) (n := tau a0) (k := k) hc hS ha (hab.trans hbc) rRD hnS
      a0z rRE kB cWp (fzK.mono Ioo_subset_Icc_self) bSO
      (fun r hr => addQ r ⟨(neg_nonpos.mpr ha.le).trans hr.1, hr.2⟩)
      (fun r hr => addR r ⟨(neg_nonpos.mpr rRD.le).trans hr.1, hr.2⟩)
  let iMJ := S1.amf.symm.trans S2.amf
  obtain ⟨D⟩ := hD iMJ
  obtain ⟨d, hdnorm, kw7, _, _, m6p, _, _, _⟩ :=
    D.rRF
      (a := b0 / 4) (b := b0 / 2) (by positivity) (by linarith)
  let Z := d.toHomeomorph.toOpenPartialHomeomorph.trans Q
  have hZs : Z.source = ball 0 c0 := by
    change univ ∩ d ⁻¹' Q.source = ball 0 c0
    rw [hQs]
    ext x
    simp only [mem_inter_iff, mem_univ, true_and, mem_preimage, mem_ball_zero_iff, hdnorm]
  have hZt : Z.target = ball 0 S0 := by
    change Q.target ∩ Q.symm ⁻¹' univ = ball 0 S0
    simp only [preimage_univ, inter_univ, hQt]
  have hZ : Qg (𝓡 3) (𝓡 3) ∞ Z Z.source := by
    change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => Q (d x)) Z.source
    apply hQ.contMDiffOn.comp d.contMDiff.contMDiffOn
    intro x hx
    change d x ∈ Q.source
    rw [hQs, mem_ball_zero_iff, hdnorm]
    exact mem_ball_zero_iff.mp (hZs ▸ hx)
  have hZi : Qg (𝓡 3) (𝓡 3) ∞ Z.symm Z.target := by
    change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => d.symm (Q.symm x)) Z.target
    exact d.symm.contMDiff.comp_contMDiffOn
      (hQi.contMDiffOn.mono (fun _ hx => hQt.symm ▸ hZt ▸ hx))
  have hd0 : d 0 = 0 := norm_eq_zero.mp (by rw [hdnorm, norm_zero])
  have nnP : d.symm 0 = 0 := norm_eq_zero.mp (by rw [kw7, norm_zero])
  have hZ0 : Z 0 = 0 := by change Q (d 0) = 0; rw [hd0, hQ0]
  have hZi0 : Z.symm 0 = 0 := by change d.symm (Q.symm 0) = 0; rw [iIT, nnP]
  have rRG (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
      tau (S1.radial t) = S2.radial t := by
    have htI : t ∈ Ico (1 / 4 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hr : S1.radial t ∈ Icc b0 c0 :=
      ⟨S1.bjd.monotoneOn (by norm_num) htI ht.1,
        S1.bjd.monotoneOn htI (by norm_num) ht.2⟩
    exact (e4K hr).trans (hfeq t ⟨by linarith [ht.1], ht.2⟩)
  have rRH (q : aZ) (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
      Z (S1.radial t • (S1.amf q).val) =
        S2.radial t • (S2.amf q).val := by
    have htI : t ∈ Ico (1 / 4 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hrpos := S1.bqT t htI
    have hbr : b0 ≤ S1.radial t :=
      S1.bjd.monotoneOn (by norm_num) htI ht.1
    have aTm : d (S1.radial t • (S1.amf q).val) =
        S1.radial t • (S2.amf q).val := by
      have h := m6p (S1.amf q) (S1.radial t) (by linarith)
      change d (S1.radial t • (S1.amf q).val) = S1.radial t •
        (S2.amf (S1.amf.symm (S1.amf q))).val at h
      rwa [Diffeomorph.symm_apply_apply] at h
    change Q (d (S1.radial t • (S1.amf q).val)) = _
    rw [aTm, hQf]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos,
      mem_sphere_zero_iff_norm.mp (S2.amf q).property, mul_one]
    rw [smul_smul, div_mul_cancel₀ _ hrpos.ne', rRG t ht]
  have addV (q : aZ) (t : ℝ) (ht : t ∈ Ico (1 / 2 : ℝ) (3 / 4)) :
      S1.radial t • (S1.amf q).val ∈ Z.source := by
    rw [hZs, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp (S1.amf q).property, mul_one,
      abs_of_pos (S1.bqT t ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    exact S1.bjd ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by norm_num) ht.2
  let A1 : Set E3 := {x | b0 < ‖x‖ ∧ ‖x‖ < c0}
  let A2 : Set E3 := {y | S2.radial (1 / 2) < ‖y‖ ∧ ‖y‖ < S0}
  have addW : d '' A1 = A1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [A1, mem_ofPred_eq, hdnorm] using hx
    · intro hy
      refine ⟨d.symm y, ?_, d.apply_symm_apply y⟩
      simpa only [A1, mem_ofPred_eq, kw7] using hy
  have ggr : Z '' A1 = A2 := by
    change (fun x => Q (d x)) '' A1 = A2
    rw [← image_image, addW]
    have heq := addS b0 ⟨hb.le, hbc⟩
    rw [rRG (1 / 2) (by norm_num)] at heq
    exact heq
  have iUF : A1 ⊆ Z.source := fun _ hx =>
    hZs.symm ▸ mem_ball_zero_iff.mpr hx.2
  refine ⟨Z, hZs, hZt, hZ, hZi, hZ0, hZi0, rRH, ?_, ggr, ?_⟩
  · intro q t ht
    rw [← rRH q t ⟨ht.1, ht.2.le⟩]
    exact Z.left_inv (addV q t ht)
  · change Z.symm '' A2 = A1
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := ggr.symm ▸ hx
      rw [Z.left_inv (iUF hz)]
      exact hz
    · intro x hx
      exact ⟨Z x, ggr ▸ mem_image_of_mem Z hx, Z.left_inv (iUF hx)⟩
end PoincareMT.M25.abJ.aY1
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology EuclideanSpace
universe u
namespace PoincareMT.M25.abJ.aY1
theorem adea
    {W : Type u} [TopologicalSpace W] [ChartedSpace E3 W]
    [IsManifold (𝓡 3) ∞ W]
    (a3D : Diffeomorph (𝓡 3) (𝓡 3) W E3 ∞)
    (e : OpenPartialHomeomorph (aZ × ℝ) W)
    {a b c h δ tl tm tu : ℝ}
    (S : aY1 (fun p => a3D (e (p.1, c + h * p.2))) δ)
    (D : cgm S.amf)
    (hsource : e.source = univ ×ˢ Ioo a b)
    (he : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target)
    (j6 : ∀ d ∈ Ioo a b, IsCompact (e.aJZ b d)ᶜ)
    (fyy : bIR (fun p => a3D (e (p.1, c + h * p.2))))
    (hh : 0 < h) (ha : a < c - h) (hb : c + h < b)
    (hδ : 0 ≤ δ) (hlo : δ < tl) (hlm : tl < tm) (hmu : tm < tu) (hhi : tu < 1) :
    let l := c + h * tl
    let m := c + h * tm
    let u := c + h * tu
    let rL := S.radial tl
    let rM := S.radial tm
    let χ := fun s => bAx (-u) (-m) (-s)
    ∃ (rho : OpenPartialHomeomorph ℝ ℝ) (I O : OpenPartialHomeomorph W E3),
      rho.source = Ioo l b ∧ rho.target = Ioi rL ∧
      ContDiffOn ℝ ∞ (rho : ℝ → ℝ) (Ioo (c + h * δ) b) ∧
      ContDiffOn ℝ ∞ rho.symm rho.target ∧
      EqOn (rho : ℝ → ℝ) (fun s => S.radial ((s - c) / h)) (Icc l m) ∧
      StrictMonoOn (rho : ℝ → ℝ) (Ico l b) ∧
      (∀ s ∈ Ico l b, 0 < rho s) ∧
      (∀ s ∈ Ico l b, 0 < deriv (rho : ℝ → ℝ) s) ∧
      Tendsto (rho : ℝ → ℝ) (𝓝[<] b) atTop ∧
      I.source = interior (e.aJZ b m)ᶜ ∧ I.target = ball 0 rM ∧
      (I.symm : E3 → W) = (fun z => a3D.symm (S.chart z)) ∧
      O.source = e.aJZ b l ∧ O.target = {z : E3 | rL < ‖z‖} ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ I I.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ O O.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ I.symm I.target ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ O.symm O.target ∧
      I.source ∪ O.source = univ ∧ I.target ∪ O.target = univ ∧
      EqOn (I : W → E3) O (I.source ∩ O.source) ∧
      EqOn (I.symm : E3 → W) O.symm (I.target ∩ O.target) ∧
      (∀ x : W, O x = rho (e.symm x).2 •
        (D.isotopy (χ (e.symm x).2) (e.symm x).1).1) ∧
      (∀ q : aZ, ∀ s ∈ Ico u b,
        O (e (q, s)) = rho s • (azv D.isometry q).1) := by
  let l := c + h * tl
  let m := c + h * tm
  let u := c + h * tu
  let rL := S.radial tl
  let rM := S.radial tm
  let χ : ℝ → ℝ := fun s => bAx (-u) (-m) (-s)
  have hLl : c + h * δ < l := by
    dsimp only [l]
    linarith [mul_lt_mul_of_pos_left hlo hh]
  have eFj : l < m := by
    dsimp only [l, m]
    linarith [mul_lt_mul_of_pos_left hlm hh]
  have fzL : m < u := by
    dsimp only [m, u]
    linarith [mul_lt_mul_of_pos_left hmu hh]
  have hub : u < b := by
    dsimp only [u]
    nlinarith [mul_lt_mul_of_pos_left hhi hh]
  have hmb : m < b := fzL.trans hub
  have hal : a < l := by
    dsimp only [l]
    nlinarith [mul_pos hh (hδ.trans_lt hlo)]
  have npP : tm < 1 := hmu.trans hhi
  have htl : tl ∈ Ico δ 1 := ⟨hlo.le, hlm.trans npP⟩
  have hrL : 0 < rL := S.bqT tl htl
  have kH := S.npL
    a3D.toHomeomorph e hsource j6 hh ha hb hδ (hlo.trans htl.2)
  have aC5 (t : ℝ) : (c + h * t - c) / h = t := by
    field_simp [hh.ne']
    ring
  have b0v (s : ℝ) : c + h * ((s - c) / h) = s := by
    field_simp [hh.ne']
    ring
  have aiA (s : ℝ) (hs : s ∈ Ioo l m) : (s - c) / h ∈ Ico δ tm := by
    have ht : tl < (s - c) / h := by
      apply (lt_div_iff₀ hh).mpr
      dsimp only [l] at hs
      nlinarith [hs.1]
    refine ⟨(hlo.trans ht).le, (div_lt_iff₀ hh).mpr ?_⟩
    dsimp only [m] at hs
    nlinarith [hs.2]
  obtain ⟨I, hIs, hIt, hIi, hI, adeb, _, adec, dmk, aded, gcj, adee⟩ :=
    S.add7 a3D e hsource j6 hh ha hb hδ hlo hlm npP
  obtain ⟨rho, hRs, hRt, hR, hRi, bSl, fe5, aja, gwG, dPm⟩ :=
    S.add1 fyy hδ hh hlo hlm hmu hhi hub
  have bAm : ContDiffOn ℝ ∞ (rho : ℝ → ℝ) rho.source := by
    apply hR.mono
    rw [hRs]
    exact fun s hs => ⟨hLl.trans hs.1, hs.2⟩
  have hχ : ContDiff ℝ ∞ χ :=
    (dRh (-u) (-m)).comp contDiff_neg
  have awy (s : ℝ) (hs : s ≤ m) : χ s = 1 :=
    esX (neg_lt_neg fzL) (neg_le_neg hs)
  have bsI (s : ℝ) (hs : u ≤ s) : χ s = 0 :=
    ePe (neg_lt_neg fzL) (neg_le_neg hs)
  let B := id7 D.jCf D.jCg χ hχ
  have hB (p : aZ × ℝ) : B p = (D.isotopy (χ p.2) p.1, p.2) := rfl
  have gut (q : aZ) (s : ℝ) (hs : s ≤ m) :
      B (q, s) = (S.amf q, s) := by
    rw [hB, awy s hs, D.ie6]
  have adef (w : aZ) (s : ℝ) (hs : s ≤ m) :
      B.symm (w, s) = (S.amf.symm w, s) := by
    have hi := congrArg B.symm (gut (S.amf.symm w) s hs)
    rw [B.symm_apply_apply, S.amf.apply_symm_apply] at hi
    exact hi.symm
  obtain ⟨q0, hq0⟩ := (NormedSpace.sphere_nonempty (E := E3) (x := 0) (r := 1)).mpr
    (by norm_num)
  obtain ⟨P, hPs, hPt, hPf, hPh, _, hP, hPi⟩ :=
    adcq (n := 2) (⟨q0, hq0⟩ : aZ)
      rho l b rL hRs hRt hrL bAm hRi
  let PB := B.toHomeomorph.transOpenPartialHomeomorph P
  have hPBs : PB.source = univ ×ˢ Ioo l b := by
    change B ⁻¹' P.source = univ ×ˢ Ioo l b
    rw [hPs]
    ext p
    change B p ∈ univ ×ˢ Ioo l b ↔ p ∈ univ ×ˢ Ioo l b
    rw [hB]
    rfl
  have hPBt : PB.target = {z : E3 | rL < ‖z‖} := hPt
  have hPB : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ PB PB.source :=
    hP.comp B.contMDiff.contMDiffOn (fun _ hx => hx)
  have hPBi : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ PB.symm PB.target :=
    B.symm.contMDiff.comp_contMDiffOn hPi
  let EL := e.restrOpen (univ ×ˢ Ioo l b) (isOpen_univ.prod isOpen_Ioo)
  have rRK : EL.source = univ ×ˢ Ioo l b :=
    inter_eq_right.mpr (e.g05 hsource hal)
  have rRL : EL.target = e.aJZ b l := by
    rw [← EL.image_source_eq_target, rRK]
    rfl
  have adej : EL.target ⊆ e.target := by
    rw [rRL]
    exact e.g06 hsource hal
  have hEL : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ EL EL.source :=
    he.mono inter_subset_left
  have npQ : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ EL.symm EL.target :=
    hei.mono adej
  have hmatch : EL.symm.target = PB.source := by
    change EL.source = PB.source
    rw [rRK, hPBs]
  let O := EL.symm.trans' PB hmatch
  have hOs : O.source = e.aJZ b l := rRL
  have hOt : O.target = {z : E3 | rL < ‖z‖} := hPBt
  have hO : ContMDiffOn (𝓡 3) (𝓡 3) ∞ O O.source :=
    hPB.comp npQ (fun x hx => hmatch ▸ EL.symm.map_source hx)
  have hOi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ O.symm O.target :=
    hEL.comp hPBi (fun z hz => by
      change PB.symm z ∈ EL.source
      rw [show EL.source = PB.source from hmatch]
      exact PB.map_target hz)
  have npR (x : W) : O x = rho (e.symm x).2 •
      (D.isotopy (χ (e.symm x).2) (e.symm x).1).1 := by
    change P (B (e.symm x)) = _
    rw [hPf, hB]
  have adek (z : E3) : O.symm z = e (B.symm (P.symm z)) := rfl
  have hfl : S.radial ((l - c) / h) = rL := by
    dsimp only [l, rL]
    rw [aC5]
  have hfm : S.radial ((m - c) / h) = rM := by
    dsimp only [m, rM]
    rw [aC5]
  have czw : Ioo l m ⊆ rho.source := by
    rw [hRs]
    exact fun s hs => ⟨hs.1, hs.2.trans hmb⟩
  have bYx : Icc l m ⊆ Ioo (c + h * δ) b :=
    fun s hs => ⟨hLl.trans_le hs.1, hs.2.trans_lt hmb⟩
  have adel : Icc l m ⊆ Ico l b := fun s hs => ⟨hs.1, hs.2.trans_lt hmb⟩
  obtain ⟨_, rRM⟩ := rho.adcs eFj.le czw
    (hR.continuousOn.mono bYx) (fe5.mono adel) bSl
  rw [hfl, hfm] at rRM
  have yI : EqOn (I : W → E3) O (I.source ∩ O.source) := by
    intro x hx
    rw [hOs, aded] at hx
    obtain ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩ := hx
    have hzs : (q, s) ∈ e.source := by
      rw [hsource]
      exact ⟨mem_univ _, hal.trans hs.1, hs.2.trans hmb⟩
    have hval := (adec q ((s - c) / h) (aiA s hs)).2
    rw [b0v] at hval
    rw [npR, e.left_inv hzs, awy s hs.2.le, D.ie6,
      bSl ⟨hs.1.le, hs.2.le⟩]
    exact hval
  have yQ : EqOn (I.symm : E3 → W) O.symm (I.target ∩ O.target) := by
    intro z hz
    rw [hOt, adee] at hz
    have hzP : z ∈ P.target := by
      rw [hPt]
      exact hz.1
    let p := P.symm z
    have aVM : p.2 ∈ Ioo l m := by
      change (P.symm z).2 ∈ Ioo l m
      rw [hPh]
      exact (rRM ‖z‖ hz).1
    let q := S.amf.symm p.1
    have hq : S.amf q = p.1 := S.amf.apply_symm_apply p.1
    have hvec : rho p.2 • p.1.1 = z := by
      have hv : P p = z := P.right_inv hzP
      rwa [hPf] at hv
    have ads : rho p.2 = S.radial ((p.2 - c) / h) :=
      bSl ⟨aVM.1.le, aVM.2.le⟩
    have o9 : O.symm z = e (q, p.2) := by
      rw [adek]
      change e (B.symm (p.1, p.2)) = e (q, p.2)
      rw [adef p.1 p.2 aVM.2.le]
    have ht := aiA p.2 aVM
    have ht1 : (p.2 - c) / h ∈ Ico δ 1 := ⟨ht.1, ht.2.trans npP⟩
    have lC : S.chart z = a3D (e (q, p.2)) := by
      calc
        S.chart z = S.chart (rho p.2 • p.1.1) := congrArg S.chart hvec.symm
        _ = S.chart (S.radial ((p.2 - c) / h) • (S.amf q).1) := by
          rw [hq, ads]
        _ = a3D (e (q, p.2)) := by
          simpa only [kH, one_mul, b0v] using S.cRC q ((p.2 - c) / h) ht1
    calc
      I.symm z = a3D.symm (S.chart z) := congrFun hIi z
      _ = e (q, p.2) := by rw [lC, a3D.symm_apply_apply]
      _ = O.symm z := o9.symm
  have j4 (q : aZ) (s : ℝ) (hs : s ∈ Ico u b) :
      O (e (q, s)) = rho s • (azv D.isometry q).1 := by
    have hzs : (q, s) ∈ e.source := by
      rw [hsource]
      exact ⟨mem_univ _, ((hal.trans eFj).trans fzL).trans_le hs.1, hs.2⟩
    rw [npR, e.left_inv hzs, bsI s hs.1, D.jCh]
  refine ⟨rho, I, O, hRs, hRt, hR, hRi, bSl, fe5, aja, gwG, dPm,
    hIs, hIt, hIi, hOs, hOt, hI, hO, adeb, hOi, ?_, ?_, yI, yQ,
    npR, j4⟩
  · rw [hOs]
    exact dmk
  · rw [hOt]
    exact gcj
end PoincareMT.M25.abJ.aY1
end
section
open Set
open scoped ContDiff
namespace PoincareMT.M25.abJ.aY1
theorem adfQ
    {ψ : aZ × ℝ → E3}
    (S : aY1 ψ (1 / 4))
    (hψ : bIR ψ)
    (sigma : OpenPartialHomeomorph ℝ ℝ)
    {v L c h r0 kappa : ℝ}
    (hh : 0 < h)
    (hleft : v < c - h)
    (hright : c + h < L)
    (hr0 : 0 < r0)
    (aaS : 0 < kappa)
    (hsource : sigma.source = Ioo v L)
    (htarget : sigma.target = Ioi r0)
    (oO : ContDiffOn ℝ ∞ (sigma : ℝ → ℝ) sigma.source)
    (adf0 : ∀ s ∈ sigma.source,
      0 < deriv (sigma : ℝ → ℝ) s) :
    let R := S.radial (3 / 4)
    let m := S.radial (3 / 8)
    let diL := kappa / sigma (c - h * (3 / 4))
    let kxk := kappa / sigma (c - h * (1 / 2))
    ∃ (tau : OpenPartialHomeomorph ℝ ℝ) (k : ℝ),
      0 < m ∧ m < S.radial (1 / 2) ∧
      S.radial (1 / 2) < R ∧
      0 < kxk ∧ kxk < diL ∧
      tau.source = Ioo (-R) R ∧
      tau.target = Ioo (-diL) diL ∧
      ContDiffOn ℝ ∞ (tau : ℝ → ℝ) tau.source ∧
      ContDiffOn ℝ ∞ tau.symm tau.target ∧
      ContinuousOn (tau : ℝ → ℝ) (Icc (-R) R) ∧
      StrictMonoOn (tau : ℝ → ℝ) (Icc (-R) R) ∧
      (∀ r ∈ tau.source, 0 < deriv (tau : ℝ → ℝ) r) ∧
      tau 0 = 0 ∧ tau.symm 0 = 0 ∧
      (∀ t ∈ Icc (1 / 2 : ℝ) (3 / 4),
        tau (S.radial t) = kappa / sigma (c - h * t)) ∧
      (∀ t ∈ Ico (1 / 2 : ℝ) (3 / 4),
        tau.symm (kappa / sigma (c - h * t)) = S.radial t) ∧
      (∀ r ∈ Icc (-R) R, tau (-r) = -tau r) ∧
      tau '' Ioo 0 R = Ioo 0 diL ∧
      0 < tau m ∧
      (∀ r ∈ Icc (-m) m,
        0 < 1 + k * r ^ 2 ∧
        tau r = r / Real.sqrt (1 + k * r ^ 2)) ∧
      (∀ r ∈ Icc (-(tau m)) (tau m),
        0 < 1 - k * r ^ 2 ∧
        tau.symm r = r / Real.sqrt (1 - k * r ^ 2)) ∧
      tau '' Ioo (S.radial (1 / 2)) R = Ioo kxk diL ∧
      (∀ y ∈ Ioo kxk diL,
        ∃ t ∈ Ioo (1 / 2 : ℝ) (3 / 4),
          tau.symm y = S.radial t ∧
          y = kappa / sigma (c - h * t)) := by
  classical
  let d := S.radial (5 / 16)
  let a := S.radial (3 / 8)
  let b := S.radial (1 / 2)
  let R := S.radial (3 / 4)
  let U := S.radial (7 / 8)
  have jD := S.ggq hψ (by norm_num)
  have hsub : Icc (5 / 16 : ℝ) (7 / 8) ⊆ Ioo (1 / 4 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hmono : StrictMonoOn S.radial (Icc (5 / 16 : ℝ) (7 / 8)) :=
    S.bjd.mono (fun t ht => Ioo_subset_Ico_self (hsub ht))
  obtain ⟨Rho, rSk, adf1, adf2, _, rSl, adf3⟩ :=
    hmono.rQJ (by norm_num) (jD.mono hsub)
      (fun t ht => S.kw6 hψ (by norm_num)
        (hsub ⟨ht.1.le, ht.2.le⟩))
  have hd : 0 < d := S.bqT _ (by norm_num)
  have hda : d < a := S.bjd (by norm_num) (by norm_num) (by norm_num)
  have hab : a < b := S.bjd (by norm_num) (by norm_num) (by norm_num)
  have hbR : b < R := S.bjd (by norm_num) (by norm_num) (by norm_num)
  have hRU : R < U := S.bjd (by norm_num) (by norm_num) (by norm_num)
  have ha : 0 < a := hd.trans hda
  have hb : 0 < b := ha.trans hab
  have hR : 0 < R := hb.trans hbR
  have kxl {r : ℝ} (hr : r ∈ Ioo d U) : r ∈ Rho.target := by
    simpa only [adf1, d, U] using hr
  have adf4 {r : ℝ} (hr : r ∈ Ioo d U) :
      Rho.symm r ∈ Ioo (5 / 16 : ℝ) (7 / 8) := by
    simpa only [rSk] using Rho.map_target (kxl hr)
  have adf5 (t : ℝ) (ht : t ∈ Ioo (5 / 16 : ℝ) (7 / 8)) :
      Rho.symm (S.radial t) = t := by
    simpa only [adf2] using Rho.left_inv (rSk.symm ▸ ht)
  let height : ℝ → ℝ := fun r => c - h * Rho.symm r
  have kxm {r : ℝ} (hr : r ∈ Ioo d U) : height r ∈ sigma.source := by
    have ht := adf4 hr
    have ht0 : 0 < Rho.symm r := by linarith [ht.1]
    have ht1 : Rho.symm r < 1 := by linarith [ht.2]
    rw [hsource]
    change v < c - h * Rho.symm r ∧ c - h * Rho.symm r < L
    constructor
    · have hmul := mul_lt_mul_of_pos_left ht1 hh
      linarith
    · have hmul := mul_pos hh ht0
      linarith
  have kxn {r : ℝ} (hr : r ∈ Ioo d U) : 0 < sigma (height r) := by
    have hs : r0 < sigma (height r) := by
      simpa only [htarget, mem_Ioi] using sigma.map_source (kxm hr)
    exact hr0.trans hs
  let f : ℝ → ℝ := fun r => kappa / sigma (height r)
  have hf : ContDiffOn ℝ ∞ f (Ioo d U) := by
    apply isOpen_Ioo.contDiffOn_iff.mpr
    intro r hr
    have hi : ContDiffAt ℝ ∞ (Rho.symm : ℝ → ℝ) r :=
      rSl.contDiffAt (Rho.open_target.mem_nhds (kxl hr))
    have f4d : ContDiffAt ℝ ∞ height r :=
      contDiffAt_const.sub (contDiffAt_const.mul hi)
    have hs := (oO.contDiffAt
      (sigma.open_source.mem_nhds (kxm hr))).comp r f4d
    exact contDiffAt_const.div hs (kxn hr).ne'
  have hfpos : ∀ r ∈ Ioo d U, 0 < f r :=
    fun r hr => div_pos aaS (kxn hr)
  have hfderiv : ∀ r ∈ Icc a R, 0 < deriv f r := by
    intro r hr
    have hr' : r ∈ Ioo d U := ⟨hda.trans_le hr.1, hr.2.trans_lt hRU⟩
    have hi : HasDerivAt (Rho.symm : ℝ → ℝ) (deriv (Rho.symm : ℝ → ℝ) r) r :=
      ((rSl.contDiffAt (Rho.open_target.mem_nhds (kxl hr'))).differentiableAt
        (by simp)).hasDerivAt
    have f4d : HasDerivAt height (-(h * deriv (Rho.symm : ℝ → ℝ) r)) r :=
      (hi.const_mul h).const_sub c
    have hs : HasDerivAt (fun s : ℝ => sigma (height s))
        (deriv (sigma : ℝ → ℝ) (height r) *
          (-(h * deriv (Rho.symm : ℝ → ℝ) r))) r :=
      ((oO.contDiffAt (sigma.open_source.mem_nhds
        (kxm hr'))).differentiableAt (by simp)).hasDerivAt.comp r f4d
    have aJ9 : HasDerivAt f
        (kappa * (-(deriv (sigma : ℝ → ℝ) (height r) *
          (-(h * deriv (Rho.symm : ℝ → ℝ) r))) / sigma (height r) ^ 2)) r := by
      simpa only [f, div_eq_mul_inv, Pi.inv_apply] using
        (hs.inv (kxn hr').ne').const_mul kappa
    have hneg : deriv (sigma : ℝ → ℝ) (height r) *
        (-(h * deriv (Rho.symm : ℝ → ℝ) r)) < 0 :=
      mul_neg_of_pos_of_neg (adf0 _ (kxm hr'))
        (neg_lt_zero.mpr (mul_pos hh (adf3 r (kxl hr')).1))
    rw [aJ9.deriv]
    exact mul_pos aaS (div_pos (neg_pos.mpr hneg) (sq_pos_of_pos (kxn hr')))
  have hclosed (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
      S.radial t ∈ Icc b R := by
    have ht' : t ∈ Ico (1 / 4 : ℝ) 1 := by
      constructor <;> linarith [ht.1, ht.2]
    exact ⟨S.bjd.monotoneOn (by norm_num) ht' ht.1,
      S.bjd.monotoneOn ht' (by norm_num) ht.2⟩
  have oA (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
      f (S.radial t) = kappa / sigma (c - h * t) := by
    dsimp only [f, height]
    rw [adf5 t (by constructor <;> linarith [ht.1, ht.2])]
  obtain ⟨tau, k, a0z, bdG, adf6, cWp, eOd, fzK, adf7,
    hzero, adf8, heq, hodd, kF, ham, hcenter, i6h⟩ :=
      Real.rQQ hd hda hab hbR hRU hf hfpos hfderiv
  have hmatch (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
      tau (S.radial t) = kappa / sigma (c - h * t) :=
    (heq (hclosed t ht)).trans (oA t ht)
  have hfb : f b = kappa / sigma (c - h * (1 / 2)) :=
    oA (1 / 2) (by norm_num)
  have hfR : f R = kappa / sigma (c - h * (3 / 4)) :=
    oA (3 / 4) (by norm_num)
  have cPP : tau b = kappa / sigma (c - h * (1 / 2)) :=
    hmatch (1 / 2) (by norm_num)
  have kld : tau R = kappa / sigma (c - h * (3 / 4)) :=
    hmatch (3 / 4) (by norm_num)
  have adf9 : 0 < kappa / sigma (c - h * (1 / 2)) := by
    rw [← hfb]
    exact hfpos b ⟨hda.trans hab, hbR.trans hRU⟩
  have horder : kappa / sigma (c - h * (1 / 2)) <
      kappa / sigma (c - h * (3 / 4)) := by
    rw [← cPP, ← kld]
    exact fzK ⟨by linarith, hbR.le⟩ ⟨by linarith, le_rfl⟩ hbR
  have adga (t : ℝ) (ht : t ∈ Ico (1 / 2 : ℝ) (3 / 4)) :
      tau.symm (kappa / sigma (c - h * t)) = S.radial t := by
    have ht' : t ∈ Ico (1 / 4 : ℝ) 1 := by
      constructor <;> linarith [ht.1, ht.2]
    have kB : S.radial t ∈ tau.source := by
      rw [a0z]
      exact ⟨by linarith [S.bqT t ht'],
        S.bjd ht' (by norm_num) ht.2⟩
    rw [← hmatch t ⟨ht.1, ht.2.le⟩]
    exact tau.left_inv kB
  have rSm : Icc b R ⊆ Icc (-R) R :=
    fun r hr => ⟨by linarith [hr.1], hr.2⟩
  have himage : tau '' Ioo b R =
      Ioo (kappa / sigma (c - h * (1 / 2))) (kappa / sigma (c - h * (3 / 4))) := by
    simpa only [cPP, kld] using
      (eOd.mono rSm).image_Ioo_of_strictMonoOn hbR.le (fzK.mono rSm)
  have adgb : S.radial '' Ioo (1 / 2 : ℝ) (3 / 4) = Ioo b R := by
    have hsub' : Icc (1 / 2 : ℝ) (3 / 4) ⊆ Ioo (1 / 4 : ℝ) 1 := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    exact (jD.continuousOn.mono hsub').image_Ioo_of_strictMonoOn (by norm_num)
      (S.bjd.mono (fun t ht => Ioo_subset_Ico_self (hsub' ht)))
  refine ⟨tau, k, ha, hab, hbR, adf9, horder, a0z,
    by simpa only [hfR] using bdG, adf6, cWp, eOd, fzK, adf7,
    hzero, adf8, hmatch, adga, hodd, by simpa only [hfR] using kF,
    ham, hcenter, i6h, himage, ?_⟩
  intro y hy
  obtain ⟨r, hr, hry⟩ := himage.symm ▸ hy
  obtain ⟨t, ht, htr⟩ := adgb.symm ▸ hr
  have hrs : r ∈ tau.source := by
    rw [a0z]
    exact ⟨by linarith [hr.1], hr.2⟩
  refine ⟨t, ht, ?_, ?_⟩
  · calc
      tau.symm y = r := by rw [← hry, tau.left_inv hrs]
      _ = S.radial t := htr.symm
  · calc
      y = tau r := hry.symm
      _ = tau (S.radial t) := congrArg tau htr.symm
      _ = kappa / sigma (c - h * t) := hmatch t ⟨ht.1.le, ht.2.le⟩
end PoincareMT.M25.abJ.aY1
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw.axt
private abbrev E2 := Qd Real (Fin 2)
private abbrev E3 := Qd Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "IP" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
local notation "IT" => ModelWithCorners.prod 𝓘(Real, Real) (𝓡 1)
private theorem qxM
    {ι : Type*} [Fintype ι] (c : ι → Real) {l b : Real}
    (hlb : l < b) (hc : ∀ i, c i < b) :
    ∃ a : Real, l < a ∧ a < b ∧ ∀ i, c i < a := by
  classical
  let s := insert l (Finset.univ.image c)
  have hs : s.Nonempty := ⟨l, Finset.mem_insert_self _ _⟩
  have hmax : s.max' hs < b := (Finset.max'_lt_iff s hs).mpr (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hlb
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hc i)
  obtain ⟨a, hma, hab⟩ := exists_between hmax
  refine ⟨a, (s.le_max' l (Finset.mem_insert_self _ _)).trans_lt hma, hab, ?_⟩
  intro i
  exact (s.le_max' (c i) (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))).trans_lt hma
variable {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
theorem qxA
    (ends : axt v g B C)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g) (hv : ‖v‖ = 1) :
    ∃ a δ : Real, 0 < δ ∧ ends.lowerBound < a - δ ∧
      a + δ < ends.adT - δ ∧
      (∀ i : ends.aE1, i.1.1.center < a - δ) ∧
      ∃ T : ends.aE1 → Qa (S1 × Real) S2,
        (∀ i, (T i).source = univ ×ˢ Ioo (a - δ) (ends.adT + δ)) ∧
        (∀ i, Qg IP (𝓡 2) ∞ (T i) (T i).source) ∧
        (∀ i, Qg (𝓡 2) IP ∞ (T i).symm (T i).target) ∧
        (∀ i z, T i z = (ends.lower i.1.1 i.1.2 i.2).chart z) ∧
        (∀ i q t, t ∈ Icc (a - δ) (ends.adT + δ) →
          inner Real v (g (T i (q, t))) = t) ∧
        (∀ t ∈ Icc (a - δ) (ends.adT + δ),
          Injective (fun z : ends.aE1 × S1 => T z.1 (z.2, t))) ∧
        (∀ i q t, t ∈ Icc a ends.adT → T i (q, t) ∈ ends.c3O (.inl i)) ∧
        ∃ γ : ends.aE1 → Real × S1 → (Real ∙ v)ᗮ,
          (∀ i, ContMDiff IT 𝓘(Real, (Real ∙ v)ᗮ) ∞ (γ i)) ∧
          (∀ i t, t ∈ Icc (a - δ) (ends.adT + δ) → ∀ q,
            γ i (t, q) = (Real ∙ v)ᗮ.orthogonalProjectionOnto (g (T i (q, t)))) ∧
          (∀ i t, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, (Real ∙ v)ᗮ) ∞
            (fun q => γ i (t, q))) ∧
          ∀ t, Injective (fun z : ends.aE1 × S1 => γ z.1 (t, z.2)) := by
  obtain ⟨a₀, hla, hab, akf⟩ := qxM
    (fun i : ends.aE1 => i.1.1.center) ends.eYA (fun i => i.2)
  obtain ⟨r, hr, γ₀, hγ₀, drz, aar, hemb, hinj⟩ :=
    ends.zNz hg hv
  let A (i : ends.aE1) := ends.lower i.1.1 i.1.2 i.2
  have hs (i : ends.aE1) (q : S1) : (q, ends.adT) ∈ (A i).chart.source := by
    rw [(A i).source]
    exact ⟨mem_univ _, by linarith [(A i).avI, ends.eYA],
      by linarith [(A i).avI]⟩
  obtain ⟨η, hη, hsource, aox⟩ := Saddle.af4.mu3
    (fun i => (A i).chart) hs ends.gN2
  let s := min r (min η (ends.adT - a₀))
  have hsp : 0 < s := lt_min hr (lt_min hη (sub_pos.mpr hab))
  have hsr : s ≤ r := min_le_left _ _
  have hsη : s ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hsg : s ≤ ends.adT - a₀ := (min_le_right _ _).trans (min_le_right _ _)
  let a := ends.adT - s / 2
  let δ := s / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have o8 : a₀ < a - δ := by dsimp [a, δ]; linarith
  have ko (t : Real) (ht : t ∈ Icc (a - δ) (ends.adT + δ)) :
      t - ends.adT ∈ Icc (-r) r ∧ t ∈ Icc (ends.adT - η) (ends.adT + η) := by
    dsimp [a, δ] at ht
    constructor <;> constructor <;> linarith [ht.1, ht.2]
  let U : Set (S1 × Real) := univ ×ˢ Ioo (a - δ) (ends.adT + δ)
  have hUs (i : ends.aE1) : U ⊆ (A i).chart.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    exact hsource i ⟨mem_univ _, (ko t ⟨ht.1.le, ht.2.le⟩).2⟩
  let T (i : ends.aE1) := (A i).chart.restrOpen U (isOpen_univ.prod isOpen_Ioo)
  let γ (i : ends.aE1) (z : Real × S1) := γ₀ i (z.1 - ends.adT, z.2)
  refine ⟨a, δ, hδ, hla.trans o8, ?_, fun i => (akf i).trans o8,
    T, fun i => inter_eq_right.mpr (hUs i),
    fun i => (A i).smooth.mono inter_subset_left,
    fun i => (A i).bru.mono inter_subset_left, fun _ _ => rfl, ?_, ?_, ?_,
    γ, ?_, ?_, ?_, ?_⟩
  · dsimp [a, δ]
    linarith
  · intro i q t ht
    change inner Real v (g ((ends.lower i.1.1 i.1.2 i.2).chart (q, t))) = t
    simpa only [add_sub_cancel] using aar i (t - ends.adT) (ko t ht).1 q
  · intro t ht
    exact aox t (ko t ht).2
  · intro i q t ht
    exact mem_image_of_mem (A i).chart ⟨mem_univ _,
      ((akf i).trans o8).le.trans (by linarith [ht.1]), ht.2⟩
  · intro i
    exact (hγ₀ i).comp ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd)
  · intro i t ht q
    change γ₀ i (t - ends.adT, q) = (Real ∙ v)ᗮ.orthogonalProjectionOnto
      (g ((ends.lower i.1.1 i.1.2 i.2).chart (q, t)))
    simpa only [add_sub_cancel] using drz i (t - ends.adT) (ko t ht).1 q
  · intro i t
    exact hemb i (t - ends.adT)
  · intro t
    exact hinj (t - ends.adT)
theorem qxC
    (ends : axt v g B C)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g) (hv : ‖v‖ = 1) :
    ∃ b δ : Real, 0 < δ ∧ b + δ < ends.upperBound ∧
      ends.adM + δ < b - δ ∧
      (∀ i : ends.aLu, b + δ < i.1.1.center) ∧
      ∃ T : ends.aLu → Qa (S1 × Real) S2,
        (∀ i, (T i).source = univ ×ˢ Ioo (ends.adM - δ) (b + δ)) ∧
        (∀ i, Qg IP (𝓡 2) ∞ (T i) (T i).source) ∧
        (∀ i, Qg (𝓡 2) IP ∞ (T i).symm (T i).target) ∧
        (∀ i z, T i z = (ends.upper i.1.1 i.1.2 i.2).chart z) ∧
        (∀ i q t, t ∈ Icc (ends.adM - δ) (b + δ) →
          inner Real v (g (T i (q, t))) = t) ∧
        (∀ t ∈ Icc (ends.adM - δ) (b + δ),
          Injective (fun z : ends.aLu × S1 => T z.1 (z.2, t))) ∧
        (∀ i q t, t ∈ Icc ends.adM b → T i (q, t) ∈ ends.c3O (.inr i)) ∧
        ∃ γ : ends.aLu → Real × S1 → (Real ∙ v)ᗮ,
          (∀ i, ContMDiff IT 𝓘(Real, (Real ∙ v)ᗮ) ∞ (γ i)) ∧
          (∀ i t, t ∈ Icc (ends.adM - δ) (b + δ) → ∀ q,
            γ i (t, q) = (Real ∙ v)ᗮ.orthogonalProjectionOnto (g (T i (q, t)))) ∧
          (∀ i t, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, (Real ∙ v)ᗮ) ∞
            (fun q => γ i (t, q))) ∧
          ∀ t, Injective (fun z : ends.aLu × S1 => γ z.1 (t, z.2)) := by
  obtain ⟨a₀, hla, hab, akf⟩ := qxM
    (fun i : ends.aLu => -i.1.1.center) (neg_lt_neg ends.eYB)
    (fun i => neg_lt_neg i.2)
  obtain ⟨r, hr, γ₀, hγ₀, drz, aar, hemb, hinj⟩ :=
    ends.zNA hg hv
  let A (i : ends.aLu) := ends.upper i.1.1 i.1.2 i.2
  have hs (i : ends.aLu) (q : S1) : (q, ends.adM) ∈ (A i).chart.source := by
    rw [(A i).source]
    exact ⟨mem_univ _, by linarith [(A i).reflected.avI],
      by linarith [(A i).reflected.avI, ends.eYB]⟩
  obtain ⟨η, hη, hsource, aox⟩ := Saddle.af4.mu3
    (fun i => (A i).chart) hs ends.j7V
  let s := min r (min η (-a₀ - ends.adM))
  have hsp : 0 < s := lt_min hr (lt_min hη (by linarith))
  have hsr : s ≤ r := min_le_left _ _
  have hsη : s ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hsg : s ≤ -a₀ - ends.adM := (min_le_right _ _).trans (min_le_right _ _)
  let b := ends.adM + s / 2
  let δ := s / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have o8 : b + δ < -a₀ := by dsimp [b, δ]; linarith
  have ko (t : Real) (ht : t ∈ Icc (ends.adM - δ) (b + δ)) :
      t - ends.adM ∈ Icc (-r) r ∧ t ∈ Icc (ends.adM - η) (ends.adM + η) := by
    dsimp [b, δ] at ht
    constructor <;> constructor <;> linarith [ht.1, ht.2]
  let U : Set (S1 × Real) := univ ×ˢ Ioo (ends.adM - δ) (b + δ)
  have hUs (i : ends.aLu) : U ⊆ (A i).chart.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    exact hsource i ⟨mem_univ _, (ko t ⟨ht.1.le, ht.2.le⟩).2⟩
  let T (i : ends.aLu) := (A i).chart.restrOpen U (isOpen_univ.prod isOpen_Ioo)
  let γ (i : ends.aLu) (z : Real × S1) := γ₀ i (z.1 - ends.adM, z.2)
  refine ⟨b, δ, hδ, by linarith, ?_, fun i => by linarith [akf i],
    T, fun i => inter_eq_right.mpr (hUs i),
    fun i => (A i).smooth.mono inter_subset_left,
    fun i => (A i).bru.mono inter_subset_left, fun _ _ => rfl, ?_, ?_, ?_,
    γ, ?_, ?_, ?_, ?_⟩
  · dsimp [b, δ]
    linarith
  · intro i q t ht
    change inner Real v (g ((ends.upper i.1.1 i.1.2 i.2).chart (q, t))) = t
    simpa only [add_sub_cancel] using aar i (t - ends.adM) (ko t ht).1 q
  · intro t ht
    exact aox t (ko t ht).2
  · intro i q t ht
    change (A i).chart (q, t) ∈ (A i).region
    rw [(A i).cnr]
    exact mem_image_of_mem (A i).chart ⟨mem_univ _, ht.1, by linarith [ht.2, akf i]⟩
  · intro i
    exact (hγ₀ i).comp ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd)
  · intro i t ht q
    change γ₀ i (t - ends.adM, q) = (Real ∙ v)ᗮ.orthogonalProjectionOnto
      (g ((ends.upper i.1.1 i.1.2 i.2).chart (q, t)))
    simpa only [add_sub_cancel] using drz i (t - ends.adM) (ko t ht).1 q
  · intro i t
    exact hemb i (t - ends.adM)
  · intro t
    exact hinj (t - ends.adM)
end Poincare.Manifold.kG.adw.axt
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qd Real (Fin 2)
private abbrev E3 := Qd Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
theorem zOv
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1)
    (d : Qa E2 S2) (hds : closedBall 0 1 ⊆ d.source)
    {p : S2} (hp : p ∈ d '' closedBall 0 1) {b : Real}
    (hpb : inner Real v (f p) < b)
    (fq : ∀ x ∈ sphere (0 : E2) 1, inner Real v (f (d x)) = b)
    (hunique : ∀ x ∈ d '' closedBall 0 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) x = 0 → x = p)
    (seed : S2)
    (xO : d '' closedBall 0 1 =
      closure (connectedComponentIn ((fun q => inner Real v (f q)) ⁻¹' Iio b) seed))
    (l7 : ∀ q, inner Real v (f q) = b →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) q ≠ 0)
    (e : Qa E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qg (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qg (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real v (f (e x)) = inner Real v (f p) + ‖x‖ ^ 2)
    {ε : Real} (hε : 0 < ε) (T : Qa (S1 × Real) S2)
    (hTs : T.source = univ ×ˢ Ioo (-ε) ε)
    (γ : S1 → Hemisphere.Plane v)
    (cUA : ∀ q t, t ∈ Ioo (-ε) ε →
      f (T (q, t)) = (b + t) • v + (γ q : E3))
    (hTc : range (fun q : S1 => T (q, 0)) = d '' sphere (0 : E2) 1)
    (bwA : ∀ q : S1, ∀ t ∈ Ioo (-ε) 0, T (q, t) ∈ d '' ball 0 1)
    {η : Real} (hη : 0 < η) :
    ∃ r ∈ Ioo (0 : Real) η, inner Real v (f p) + 2 * r ^ 2 < b ∧
      ∃ A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
          (Hemisphere.Plane v) (Hemisphere.Plane v) ∞,
      ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y, inner Real v (D y) = inner Real v y) ∧
        (∃ δ : Real, 0 < δ ∧ ∀ (t : Real) (x : Hemisphere.Plane v), b - δ ≤ t →
          D (t • v + (x : E3)) = t • v + (A x : E3)) ∧
        D '' (f '' (d '' closedBall 0 1)) =
          bYn v (inner Real v (f p)) r ∪
            (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
              (Icc (inner Real v (f p) + (7 * r / 8) ^ 2) b ×ˢ
                sphere (0 : Hemisphere.Plane v) r) := by
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ (fun q => inner Real v (f q)) :=
    (innerSL Real v).contMDiff.comp hf.contMDiff
  have o8 : 0 < (b - inner Real v (f p)) / 4 := by linarith
  let η' := min η (Real.sqrt ((b - inner Real v (f p)) / 4))
  have hη' : 0 < η' := lt_min hη (Real.sqrt_pos.mpr o8)
  obtain ⟨J, r, hr, _, A, D, axY, dfm, _, aDT, _, oL⟩ :=
    qxu
      hf hv d hds hp hpb fq hunique e he0 hep he hei zF
      (qxp hh d hds hp hpb fq hunique
        seed xO l7 e he0 hep zF)
      hε T hTs γ cUA hTc bwA hη'
  have qxv : r < Real.sqrt ((b - inner Real v (f p)) / 4) :=
    hr.2.trans_le (min_le_right _ _)
  have hr2 : r ^ 2 < (b - inner Real v (f p)) / 4 := by
    have hm := mul_pos (sub_pos.mpr qxv)
      (add_pos (Real.sqrt_pos.mpr o8) hr.1)
    nlinarith [Real.sq_sqrt o8.le]
  have cQ := qxw (inner Real v (f p)) r J f e D aDT
  rw [cQ] at oL
  exact ⟨r, ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩, by nlinarith,
    A, D, axY, dfm, oL⟩
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qd Real (Fin 2)
private abbrev E3 := Qd Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem Saddle.af4.zNB
    {ι : Type*} [Finite ι] {v : E3} (hv : ‖v‖ = 1) {g : S2 → E3}
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (T : ι → Qa (S1 × Real) S2)
    (hT : ∀ i, Qg Iprod (𝓡 2) ∞ (T i) (T i).source)
    (hTi : ∀ i, Qg (𝓡 2) Iprod ∞ (T i).symm (T i).target)
    (c : Real)
    (aar : ∀ i, ∃ ε : Real, 0 < ε ∧
      univ ×ˢ Icc (c - ε) (c + ε) ⊆ (T i).source ∧
      ∀ q t, t ∈ Icc (c - ε) (c + ε) → inner Real v (g (T i (q, t))) = t)
    (hinj : Injective (fun z : ι × S1 => T z.1 (z.2, c)))
    {R : Real} (hR : 0 < R) :
    ∃ r : Real, 0 < r ∧ r < R ∧
      ∃ G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ x, inner Real v (G x) = inner Real v x) ∧
        (∃ K : Set E3, IsCompact K ∧ K ⊆ {x | |inner Real v x - c| ≤ R} ∧
          ∀ x ∉ K, G x = x) ∧
        EqOn G id {x | inner Real v x = c} ∧
        ∀ i t, t ∈ Icc (-r) r → ∀ q,
          G (g (T i (q, c + t))) = g (T i (q, c)) + t • v := by
  obtain ⟨r₀, hr₀, γ, hγ, aAx, ju, hemb, aox⟩ :=
    Saddle.af4.mu4 hv hg T hT hTi c aar hinj
  let r := min r₀ (R / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hR)
  have cru : r ≤ r₀ := min_le_left _ _
  have hrR : r < R := (min_le_right r₀ (R / 2)).trans_lt (by linarith)
  have ahM {t : Real} (ht : t ∈ Icc (-r) r) : t ∈ Icc (-r₀) r₀ :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hzero : (0 : Real) ∈ Icc (-r₀) r₀ := ⟨by linarith, hr₀.le⟩
  obtain ⟨F, bph, ⟨K, hK, zNC, hfix⟩, agO, hF⟩ :=
    zGT hv c hr hrR γ hγ
      (fun i t _ => hemb i t) (fun t _ => aox t)
  refine ⟨r, hr, hrR, F.symm, ?_, ⟨K, hK, zNC, ?_⟩, ?_, ?_⟩
  · intro x
    have hh := bph (F.symm x)
    rw [F.apply_symm_apply] at hh
    exact hh.symm
  · intro x hx
    apply F.injective
    change F (F.symm x) = F x
    rw [F.apply_symm_apply, hfix x hx]
  · intro x hx
    apply F.injective
    change F (F.symm x) = F x
    rw [F.apply_symm_apply, agO hx]
    rfl
  · intro i t ht q
    apply F.injective
    change F (F.symm (g (T i (q, c + t)))) = F (g (T i (q, c)) + t • v)
    rw [F.apply_symm_apply]
    have hstart : g (T i (q, c)) = c • v + (γ i (0, q) : E3) := by
      have hh := (Poincare.Geometry.Euclidean.aDg hv).apply_symm_apply
        (g (T i (q, c)))
      change inner Real v (g (T i (q, c))) • v +
        ((Real ∙ v)ᗮ.orthogonalProjectionOnto (g (T i (q, c))) : E3) = _ at hh
      have hph := aAx i 0 hzero q
      have hht := ju i 0 hzero q
      simp only [add_zero] at hph hht
      rw [hht, ← hph] at hh
      exact hh.symm
    have j6 : (c + t) • v + (γ i (t, q) : E3) = g (T i (q, c + t)) := by
      have hh := (Poincare.Geometry.Euclidean.aDg hv).apply_symm_apply
        (g (T i (q, c + t)))
      change inner Real v (g (T i (q, c + t))) • v +
        ((Real ∙ v)ᗮ.orthogonalProjectionOnto (g (T i (q, c + t))) : E3) = _ at hh
      rw [ju i t (ahM ht) q, ← aAx i t (ahM ht) q] at hh
      exact hh
    have hsum : g (T i (q, c)) + t • v = (c + t) • v + (γ i (0, q) : E3) := by
      rw [hstart, add_smul]
      abel
    rw [hsum, hF i t ht q, j6]
namespace adw.axt
end adw.axt
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.Wall.Smoothing.Exterior.af4
open adw
private abbrev E2 := Qd Real (Fin 2)
private abbrev E3 := Qd Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "IP" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem zME
    {v : E3} {g : S2 → E3} {P : Set Real}
    {D : adw v g P} {C : Set S2} {h : S2 → Real} {a b : Real}
    (A : aUX D C h a b)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g) (haD : a ≤ D.center)
    {c : Real} (hDc : D.center < c) (hcb : c < b)
    (acP : ∀ p ∈ D.chart '' sphere (0 : E2) 1,
      h =ᶠ[𝓝 p] (fun q => inner Real v (g q))) :
    ∃ δ η : Real, 0 < δ ∧ 0 < η ∧ η < 1 ∧
      ∃ T : Qa (S1 × Real) S2,
        T.source = univ ×ˢ Ioo (D.center - δ) (c + δ) ∧
        Qg IP (𝓡 2) ∞ T T.source ∧
        Qg (𝓡 2) IP ∞ T.symm T.target ∧
        (∀ z, T z = A.chart z) ∧
        (∀ q t, t ∈ Ioo (D.center - δ) (c + δ) →
          inner Real v (g (T (q, t))) = t) ∧
        D.center + D.scale * η ∈ Ioo (D.center - δ) (c + δ) ∧
        g '' A.bGK c = D.dfk η ∪
          g '' (T '' (univ ×ˢ Icc (D.center + D.scale * η) c)) ∧
        ∀ θ ∈ Icc (0 : Real) η,
          range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
            (g (T (q, D.center + D.scale * θ)))) =
              D.aBK '' sphere (0 : Hemisphere.Plane v) 1 := by
  obtain ⟨δ, hδ, T, hTs, hT, hTi, hTA, ju, fq⟩ :=
    zMG A haD hDc hcb acP
  have hcenter : D.center ∈ Ioo (D.center - δ) (c + δ) := by
    constructor <;> linarith
  have htarget : D.chart '' sphere (0 : E2) 1 ⊆ T.target := by
    rw [← fq]
    rintro p ⟨q, rfl⟩
    apply T.map_source
    rw [hTs]
    exact ⟨mem_univ _, hcenter⟩
  obtain ⟨η, hη, hη1, coo⟩ := D.muQ hg T hTs hT hTi
    ju hcenter htarget
  have j8 : D.center + D.scale * η < D.center := by nlinarith [A.b7p]
  refine ⟨δ, η, hδ, hη, hη1, T, hTs, hT, hTi, hTA, ju,
    (coo η ⟨hη.le, le_rfl⟩).1, ?_,
    fun θ hθ => D.muR T _ (coo θ hθ).2.2⟩
  apply Subset.antisymm
  · rintro y ⟨p, hp, rfl⟩
    rcases hp with ifG | ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
    · by_cases abo : η ≤ (inner Real v (g p) - D.center) / D.scale
      · exact Or.inl ⟨D.image_closedBall ▸ mem_image_of_mem g ifG, abo⟩
      · obtain ⟨x, hx, rfl⟩ := ifG
        let θ := (inner Real v (g (D.chart x)) - D.center) / D.scale
        have hθ : θ ∈ Icc (0 : Real) η := by
          refine ⟨?_, (lt_of_not_ge abo).le⟩
          dsimp [θ]
          rw [D.bGJ x hx]
          exact D.ezO hx
        have oW : inner Real v (g (D.chart x)) = D.center + D.scale * θ := by
          dsimp [θ]
          field_simp [D.aIq]
          ring
        have muS : D.chart x ∈ range (fun q : S1 => T (q, D.center + D.scale * θ)) :=
          (coo θ hθ).2.1 ▸ ⟨mem_image_of_mem D.chart hx, oW⟩
        obtain ⟨q, hq⟩ := muS
        refine Or.inr ⟨D.chart x, ⟨(q, D.center + D.scale * θ), ?_, hq⟩, rfl⟩
        exact ⟨mem_univ _, by nlinarith [A.b7p, hθ.2],
          by nlinarith [A.b7p, hθ.1]⟩
    · refine Or.inr ⟨A.chart (q, t), ⟨(q, t), ?_, hTA (q, t)⟩, rfl⟩
      exact ⟨mem_univ _, j8.le.trans ht.1, ht.2⟩
  · rintro y (fWS | ⟨p, ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩, rfl⟩)
    · have hy := D.image_closedBall.symm ▸ fWS.1
      obtain ⟨p, hp, rfl⟩ := hy
      exact ⟨p, Or.inl hp, rfl⟩
    · refine ⟨T (q, t), ?_, rfl⟩
      by_cases htD : D.center ≤ t
      · exact Or.inr ⟨(q, t), ⟨mem_univ _, htD, ht.2⟩, (hTA (q, t)).symm⟩
      · let θ := (t - D.center) / D.scale
        have hθ : θ ∈ Icc (0 : Real) η := by
          refine ⟨div_nonneg_of_nonpos (by linarith) A.b7p.le, ?_⟩
          apply (div_le_iff_of_neg A.b7p).mpr
          linarith [ht.1]
        have heq : D.center + D.scale * θ = t := by
          dsimp [θ]
          field_simp [D.aIq]
          ring
        have muS : T (q, t) ∈ (D.chart '' closedBall 0 1) ∩
            {p : S2 | inner Real v (g p) = D.center + D.scale * θ} := by
          rw [(coo θ hθ).2.1, heq]
          exact mem_range_self q
        exact Or.inl muS.1
end Poincare.Manifold.kG.Saddle.Wall.Smoothing.Exterior.af4
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ama
open ahp
private abbrev E2 := Qd Real (Fin 2)
private abbrev E3 := Qd Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
local notation "IR2" => 𝓘(Real, Real × Real)
theorem zXa
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    {ε : Real} (hε : 0 < ε) :
    let h := fun q => inner Real (M.v : E3) (g q)
    ∃ (r w η : Real) (a b : Fin 2 → Real)
        (F : Fin 2 → OpenPartialHomeomorph (Real × Real) S2)
        (U : Fin 2 → Set (Real ∙ (M.v : E3))ᗮ),
      0 < r ∧ r < ε ∧ agC r ⊆ e.source ∧
      0 < w ∧ 0 < η ∧ η < w ∧ η < ε ∧ (∀ i, a i < b i) ∧
      (∀ i, (F i).source = Ioo (a i - w) (b i + w) ×ˢ Ioo (-w) w) ∧
      (∀ i, ContMDiffOn IR2 (𝓡 2) ∞ (F i) (F i).source) ∧
      (∀ i, ContMDiffOn (𝓡 2) IR2 ∞ (F i).symm (F i).target) ∧
      (∀ i z, z ∈ (F i).source → h (F i z) = h p + z.2) ∧
      (⋃ i, F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))) =
        (h ⁻¹' {h p}) \ e '' aiU r ∧
      Pairwise (fun i j => Disjoint (F i).target (F j).target) ∧
      (∀ i, IsOpen (U i) ∧
        (Real ∙ (M.v : E3))ᗮ.orthogonalProjectionOnto (g p) ∉ U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      (∀ i q, q ∈ (F i).target →
        (Real ∙ (M.v : E3))ᗮ.orthogonalProjectionOnto (g q) ∈ U i) ∧
      h ⁻¹' Icc (h p - η) (h p + η) ⊆ interior P.core ∧
      h ⁻¹' Icc (h p - η) (h p + η) ⊆
        e '' aiU r ∪ ⋃ i, (F i).target ∧
      (∀ i, range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
          (F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))) =
        {F i (a i, 0), F i (b i, 0)}) ∧
      ((∀ i j : Fin 2 × Fin 2,
        e (contact r i) ∈ connectedComponentIn ((h ⁻¹' {h p}) \ e '' aiU r)
          (e (contact r j)) ↔ i.1 = j.1) ∨
       (∀ i j : Fin 2 × Fin 2,
        e (contact r i) ∈ connectedComponentIn ((h ⁻¹' {h p}) \ e '' aiU r)
          (e (contact r j)) ↔ i.2 = j.2)) := by
  dsimp only
  let h := fun q => inner Real (M.v : E3) (g q)
  have bDG := M.tree.bhS hg
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real (M.v : E3)).contMDiff.comp bDG.contMDiff
  obtain ⟨r, hr, hrε, hrs, a, b, w, η₀, F, hw, _, _, _, hab, hFs,
      hF, hFi, ju, hcover, hdisjoint, rP, _, _, hpair⟩ :=
    M.zXc hg P hP adJ hp hc e he0 hep he hei zF hε
  have aSL (i : Fin 2) : p ∉ F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real)) := by
    intro hin
    have hex := hcover.subset (mem_iUnion_of_mem i hin)
    exact hex.2 (hep ▸ mem_image_of_mem e (mur hr))
  obtain ⟨d, U, G, hd, _, hGs, hG, hGi, hGF, bgb, hU, eAo,
      mxj, hGU⟩ := zMo bDG
    (mem_sphere_zero_iff_norm.mp M.v.property) p rfl a b (fun i => (hab i).le)
    hw F hFs hF hFi ju hdisjoint aSL
  have eAH : (⋃ i, G i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))) =
      (h ⁻¹' {h p}) \ e '' aiU r := by
    have aQ4 : ∀ i, (G i : (Real × Real) → S2) = F i :=
      fun i => funext (hGF i)
    simpa only [aQ4] using hcover
  let V := (e '' aiU r ∪ ⋃ i, (G i).target) ∩ interior P.core
  have hV : IsOpen V := ((e.isOpen_image_of_subset_source (drY r)
    ((bJP r).trans hrs)).union
      (isOpen_iUnion fun i => (G i).open_target)).inter isOpen_interior
  have je8 : h ⁻¹' {h p} ⊆ V := by
    intro q hq
    refine ⟨?_, M.j8M hg P hP adJ hp hc hq⟩
    by_cases dWj : q ∈ e '' aiU r
    · exact Or.inl dWj
    · right
      obtain ⟨i, ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩⟩ :=
        mem_iUnion.mp (eAH.superset ⟨hq, dWj⟩)
      have ht0 : t = 0 := ht
      subst t
      apply mem_iUnion_of_mem i
      apply (G i).map_source
      rw [hGs i]
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith, hd⟩⟩
  obtain ⟨δ, hδ, sW⟩ :=
    Poincare.Topology.f2Q hh.continuous hV je8
  let η := min δ (min d ε) / 2
  have hη : 0 < η := half_pos (lt_min hδ (lt_min hd hε))
  have hηδ : η ≤ δ := (half_le_self (le_min hδ.le (le_min hd.le hε.le))).trans
    (min_le_left _ _)
  have hηd : η < d := (half_lt_self (lt_min hδ (lt_min hd hε))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hηε : η < ε := (half_lt_self (lt_min hδ (lt_min hd hε))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have cQ : h ⁻¹' Icc (h p - η) (h p + η) ⊆ V := by
    intro q hq
    apply sW
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  refine ⟨r, d, η, a, b, G, U, hr, hrε, hrs, hd, hη, hηd, hηε, hab,
    hGs, hG, hGi, bgb, eAH, mxj, hU, eAo, hGU,
    (fun q hq => (cQ hq).2), (fun q hq => (cQ hq).1), ?_, hpair⟩
  have aQ4 : ∀ i, (G i : (Real × Real) → S2) = F i :=
    fun i => funext (hGF i)
  simpa only [aQ4] using rP
end Poincare.Manifold.kG.ama
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU.cjg
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {U M ι : Type*} [Qb U] [Qc ℝ U]
  [Qe M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
  {D : a9E step K j R Rim}
  {a b : K.space} {W : Set s.Carrier} {ε : ℝ}
  (N : cjg D a b W ε)
theorem iUh
    (hcard : ∀ q ∈ K.faces, q.card ≤ 3)
    (hW : W ∩ D.cMB ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.fixed.space) (hvJ : v ∈ interior N.support.space)
    (aom : (N.coordinates v).2 = 0) :
    v ∈ closure (N.arP.space ∩ {z | 0 < (N.coordinates z).2}) ∧
      v ∈ closure (N.arP.space ∩ {z | (N.coordinates z).2 < 0}) := by
  obtain ⟨H, a6S, bkv, _, aer, hflat⟩ :=
    N.iT0 hcard hW hv hvJ aom
  let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
  have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
  have a58 := N.arP.wY shift.toContinuousAffineMap
  let aDF := a58.afc shift.injective.injOn
  have bKh : aDF.space = shift '' N.arP.space :=
    a58.akX shift.injective.injOn
  let height : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp N.coordinates.toContinuousLinearMap
  have ju (z : V3) : height (shift z) = (N.coordinates z).2 := by
    change (N.coordinates (-v + z)).2 = (N.coordinates z).2
    rw [map_add, map_neg]
    change -(N.coordinates v).2 + (N.coordinates z).2 = (N.coordinates z).2
    rw [aom, neg_zero, zero_add]
  have ajv := eCH aDF height
    (N.coordinates.symm ((0, 0), 1))
    (by change (N.coordinates (N.coordinates.symm ((0, 0), 1))).2 = 1
        rw [N.coordinates.apply_symm_apply])
    H a6S bkv hflat (fun z hz ↦ by rw [bKh]; exact aer z hz)
  have pull (test : ℝ → Prop)
      (hcl : (0 : V3) ∈ closure (aDF.space ∩ {x | test (height x)})) :
      v ∈ closure (N.arP.space ∩ {x | test ((N.coordinates x).2)}) := by
    apply _root_.mem_closure_iff.mpr
    intro O hO hvO
    obtain ⟨z, hzO, hzK, hzt⟩ := _root_.mem_closure_iff.mp hcl (shift '' O)
      (shift.toHomeomorph.isOpenMap _ hO) ⟨v, hvO, hshift⟩
    obtain ⟨x, xQ, rfl⟩ := hzO
    have hxK : x ∈ N.arP.space :=
      shift.injective.mem_set_image.mp (bKh.subset hzK)
    have e2c : test ((N.coordinates x).2) := by
      rw [← ju x]
      exact hzt
    exact ⟨x, xQ, hxK, e2c⟩
  exact ⟨pull (fun x ↦ 0 < x) ajv.1, pull (fun x ↦ x < 0) ajv.2⟩
theorem mWA
    (hcard : ∀ q ∈ K.faces, q.card ≤ 3)
    (hW : W ∩ D.cMB ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.aH3.vertices)
    (hvJ : v ∈ interior N.support.space) (aom : (N.coordinates v).2 = 0) :
    ((N.arP.link v).space ∩ {z | (N.coordinates z).2 = 0}).ncard = 2 ∧
      (∃ z ∈ (N.arP.link v).space, 0 < (N.coordinates z).2) ∧
      ∃ z ∈ (N.arP.link v).space, (N.coordinates z).2 < 0 := by
  have hvK : v ∈ N.arP.vertices := N.cw5 hv
  have hvP : v ∈ N.fixed.space :=
    N.dJp.subset (N.aH3.vertices_subset_space hv)
  obtain ⟨H, a6S, bkv, aNc, aer, hflat⟩ :=
    N.iT0 hcard hW hvP hvJ aom
  let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
  have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
  have a58 := N.arP.wY shift.toContinuousAffineMap
  let aDF := a58.afc shift.injective.injOn
  have cIJ : aDF.faces.Finite := a58.apx shift.injective.injOn
    (N.ci7.subset N.bQ7)
  have bKh : aDF.space = shift '' N.arP.space :=
    a58.akX shift.injective.injOn
  have dt1 : (0 : V3) ∈ aDF.vertices := by
    rw [a58.aTS shift.injective.injOn]
    exact ⟨v, hvK, hshift⟩
  let height : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp N.coordinates.toContinuousLinearMap
  have ju (z : V3) : height (shift z) = (N.coordinates z).2 := by
    change (N.coordinates (-v + z)).2 = (N.coordinates z).2
    rw [map_add, map_neg]
    change -(N.coordinates v).2 + (N.coordinates z).2 = (N.coordinates z).2
    rw [aom, neg_zero, zero_add]
  have aqU (z : V3) (hz : z ∈ H.source) :
      (z ∈ aDF.space ↔ (H z).1.1 = 0) ∧ (height z = 0 ↔ (H z).2 = 0) := by
    refine ⟨?_, hflat z hz⟩
    rw [bKh]
    exact aer z hz
  have cEx := iQL aDF cIJ dt1
    height.toLinearMap H a6S bkv aNc
      (fun z hz ↦ and_congr (aqU z hz).1 (aqU z hz).2)
  have awY := eCH aDF height
    (N.coordinates.symm ((0, 0), 1))
    (by change (N.coordinates (N.coordinates.symm ((0, 0), 1))).2 = 1
        rw [N.coordinates.apply_symm_apply])
    H a6S bkv (fun z hz ↦ (aqU z hz).2) (fun z hz ↦ (aqU z hz).1)
  have ajv := aDF.f8f
    cIJ dt1 height.toLinearMap awY.1 awY.2
  have ace : (aDF.link 0).space = shift '' (N.arP.link v).space := by
    have h := a58.blI shift.injective.injOn hvK
    change (aDF.link (shift v)).space = shift '' (N.arP.link v).space at h
    simpa only [hshift] using h
  have aUI : shift '' ((N.arP.link v).space ∩
      {z | (N.coordinates z).2 = 0}) =
      (aDF.link 0).space ∩ {z | height z = 0} := by
    rw [ace]
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      exact ⟨mem_image_of_mem shift hz, (ju z).trans hz0⟩
    · rintro ⟨⟨z, hz, rfl⟩, hz0⟩
      exact ⟨z, ⟨hz, (ju z).symm.trans hz0⟩, rfl⟩
  change ((aDF.link 0).space ∩ {z | height z = 0}).ncard = 2 at cEx
  rw [← aUI, shift.injective.injOn.ncard_image] at cEx
  obtain ⟨⟨u, hu, hupos⟩, v', hv', ceM⟩ := ajv
  obtain ⟨u', hu', rfl⟩ := ace.subset hu
  obtain ⟨v'', hv'', rfl⟩ := ace.subset hv'
  exact ⟨cEx, ⟨u', hu', by
    calc
      0 < height (shift u') := hupos
      _ = (N.coordinates u').2 := ju u'⟩,
    v'', hv'', by
      calc
        (N.coordinates v'').2 = height (shift v'') := (ju v'').symm
        _ < 0 := ceM⟩
end Geometry.aaU.cjg
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E] [Qh E]
theorem abed
    (K : SimplicialComplex ℝ E)
    (C : K.lJ.pZ.ConnectedComponent)
    {t : Finset E} (ht : t ∈ K.faces)
    (nZ : (convexHull ℝ (t : Set E) ∩ (K.abX C).space).Nonempty) :
    t ∈ (K.abX C).faces := by
  obtain ⟨x, hxt, hxC⟩ := nZ
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxC
  obtain ⟨v, hvt, hvs⟩ := convexHull_nonempty_iff.mp
    ⟨x, K.inter_subset_convexHull ht hs.1 ⟨hxt, hxs⟩⟩
  have hvC : {v} ∈ (K.abX C).faces :=
    (K.abX C).down_closed hs
      (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty _)
  exact K.cc8 C hvC ht (Finset.singleton_subset_iff.mpr hvt)
theorem abee
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (C : K.lJ.pZ.ConnectedComponent)
    [Fintype (K.abX C).faces]
    {t : Finset E} (ht : t ∈ K.aaB.faces)
    (nZ : (convexHull ℝ (t : Set E) ∩ (K.abX C).space).Nonempty) :
    t ∈ (K.abX C).aaB.faces := by
  obtain ⟨s, hs, hts⟩ := K.azA.bDU t ht
  have hsC := K.abed C hs
    (nZ.mono (inter_subset_inter_left _ hts))
  let : Fintype K.aaB.faces := K.buk.fintype
  let : Fintype (K.abX C).aaB.faces :=
    (K.abX C).buk.fintype
  apply K.aaB.fvK _
    ((K.abX C).c44 (K.aqj C)) ht
  rw [(K.abX C).azA.aaN]
  exact (K.abX C).convexHull_subset_space hsC
    (hts (Finset.centroid_mem_convexHull _ (K.aaB.nonempty_of_mem_faces ht)))
theorem fvA
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (C : K.lJ.pZ.ConnectedComponent)
    [Fintype (K.abX C).faces]
    (L : SimplicialComplex ℝ E) (hLC : L ≤ K.abX C) :
    (K.abX C).ai9 L = K.ai9 L := by
  apply SimplicialComplex.ext
  ext t
  constructor
  · intro ht
    refine ⟨(K.abX C).c44
      (K.aqj C) ht.1, ?_⟩
    intro x hx
    obtain ⟨s, hs, hmark, aWL⟩ := ht.2 x hx
    exact ⟨s, hs.1, hmark, aWL⟩
  · intro ht
    have q64 (x) (hx : x ∈ t) :
        ∃ s ∈ (K.abX C).faces,
          (∃ v ∈ s, v ∈ L.vertices) ∧ s.centroid ℝ id = x := by
      obtain ⟨s, hs, hmark, aWL⟩ := ht.2 x hx
      obtain ⟨v, hvs, hvL⟩ := hmark
      exact ⟨s, K.cc8 C (hLC hvL) hs
        (Finset.singleton_subset_iff.mpr hvs), ⟨v, hvs, hvL⟩, aWL⟩
    refine ⟨K.kjX (K.aqj C) ht.1 ?_, q64⟩
    intro x hx
    obtain ⟨s, hs, _, aWL⟩ := q64 x hx
    exact ((K.abX C).cEE x).mpr
      ⟨s, hs, aWL⟩
theorem q47
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (C : K.lJ.pZ.ConnectedComponent)
    [Fintype (K.abX C).faces] (N : SimplicialComplex ℝ E) :
    ((K.abX C).aaB.auK N).space =
      (K.aaB.auK N).space ∩
        (K.abX C).space := by
  rw [(K.abX C).aaB.gSI,
    K.aaB.gSI]
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    refine ⟨mem_iUnion₂.mpr ⟨t, ⟨(K.abX C).c44
      (K.aqj C) ht.1, ht.2⟩, hxt⟩, ?_⟩
    rw [← (K.abX C).azA.aaN]
    exact (K.abX C).aaB.convexHull_subset_space ht.1 hxt
  · rintro ⟨hx, hxC⟩
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨t, ⟨K.abee C ht.1
      ⟨x, hxt, hxC⟩, ht.2⟩, hxt⟩
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem kfH
    {ι : Type*} [Finite ι] (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (S : ι → Set E) (hS : ∀ i, IsClosed (S i))
    (hdis : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hcover : (⋃ i, S i) = K.space) :
    ∃ B : ι → SimplicialComplex ℝ E,
      (∀ i, B i ≤ K) ∧ (∀ i, (B i).space = S i) ∧
      ∀ s, s ∈ K.faces ↔ ∃ i, s ∈ (B i).faces := by
  classical
  have hex (i : ι) : ∃ B : SimplicialComplex ℝ E,
      B ≤ K ∧ B.space = S i := by
    let V := ⋃ j : {j : ι // j ≠ i}, S j.val
    have hV : IsClosed V := isClosed_iUnion_of_finite (fun j ↦ hS j.val)
    have hc : S i ∪ V = K.space := by
      rw [← hcover]
      ext x
      simp only [V, mem_union, mem_iUnion, Subtype.exists]
      constructor
      · rintro (hi | ⟨j, _, hj⟩)
        · exact ⟨i, hi⟩
        · exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩
        by_cases hji : j = i
        · exact Or.inl (hji ▸ hj)
        · exact Or.inr ⟨j, hji, hj⟩
    have hi : S i ∩ V ⊆ K.vertices := by
      rintro x ⟨hx, hxV⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxV
      exact (disjoint_left.mp (hdis j.property.symm) hx hj).elim
    obtain ⟨B, hBK, hBS, _⟩ :=
      q3L K hK (S i) V (hS i) hV hc hi
    exact ⟨B, hBK, hBS⟩
  choose B hBK hBS using hex
  refine ⟨B, hBK, hBS, ?_⟩
  intro s
  constructor
  · intro hs
    let : Fintype K.faces := hK.fintype
    have hx : s.centroid ℝ id ∈ K.space :=
      K.convexHull_subset_space hs (Finset.centroid_mem_convexHull _ (K.nonempty_of_mem_faces hs))
    rw [← hcover] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    let : Fintype (B i).faces := (hK.subset (hBK i)).fintype
    exact ⟨i, K.fvK (B i) (hBK i) hs (hBS i ▸ hi)⟩
  · rintro ⟨i, hi⟩
    exact hBK i hi
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
omit [Qh E] in
theorem abdB
    {U V : Set E} {a b : E} (hU : c8 ℝ U {a, b}) (hab : a ≠ b)
    (hV : IsPreconnected V) (hVU : V ⊆ U) (ha : a ∈ V) (hb : b ∈ V) : V = U := by
  obtain ⟨e, _, hea, heb⟩ := hU.aDH hab
  let f : V → ℝ := fun x ↦ (e.symm ⟨x, hVU x.property⟩ : ℝ)
  have hf : Continuous f := continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk fun x ↦ hVU x.property))
  let : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hV
  have h0 : (0 : ℝ) ∈ range f := by
    refine ⟨⟨a, ha⟩, ?_⟩
    have he : (⟨a, hVU ha⟩ : U) = e ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hea.symm
    simp only [f, he, e.symm_apply_apply]
  have h1 : (1 : ℝ) ∈ range f := by
    refine ⟨⟨b, hb⟩, ?_⟩
    have he : (⟨b, hVU hb⟩ : U) = e ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext heb.symm
    simp only [f, he, e.symm_apply_apply]
  apply hVU.antisymm
  intro x hx
  obtain ⟨y, hy⟩ := (isPreconnected_range hf).Icc_subset h0 h1 (e.symm ⟨x, hx⟩).property
  have h := e.symm.injective (Subtype.ext hy)
  have hxy : (y : E) = x := congrArg Subtype.val h
  exact hxy ▸ y.property
theorem q6H
    (A : SimplicialComplex ℝ E) [Fintype A.faces] {v a b : E}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (ha : {v, a} ∈ A.faces) (hb : {v, b} ∈ A.faces)
    (U V : Set E)
    (hU : c8 ℝ U
      {({v, a} : Finset E).centroid ℝ id, ({v, b} : Finset E).centroid ℝ id})
    (hV : IsClosed V)
    (hcover : U ∪ V = (A.aaB.link v).space)
    (hinter : U ∩ V ⊆
      {({v, a} : Finset E).centroid ℝ id, ({v, b} : Finset E).centroid ℝ id}) :
    ∃ (n : ℕ) (p : ℕ → E), 0 < n ∧ p 0 = a ∧ p n = b ∧
      InjOn p (Icc 0 n) ∧ (∀ k ≤ n, v ≠ p k) ∧
      (∀ k < n, p k ≠ p (k + 1) ∧ {v, p k, p (k + 1)} ∈ A.faces ∧
        ({v, p k, p (k + 1)} : Finset E).card = 3 ∧
        ({v, p k, p (k + 1)} : Finset E).centroid ℝ id ∈ U) ∧
      ∀ t ∈ A.faces, t.card = 3 → v ∈ t → t.centroid ℝ id ∈ U →
        ∃ k < n, t = {v, p k, p (k + 1)} := by
  classical
  have hv : v ∈ A.vertices := A.down_closed ha (by simp) (by simp)
  let K := A.link v
  have haK : a ∈ K.vertices := by
    refine ⟨A.down_closed ha (by simp) (by simp), ?_, ha⟩
    simpa only [Finset.mem_singleton] using hva
  have hbK : b ∈ K.vertices := by
    refine ⟨A.down_closed hb (by simp) (by simp), ?_, hb⟩
    simpa only [Finset.mem_singleton] using hvb
  obtain ⟨e, _, aWL⟩ := mSY A hv
  have hca : (e ⟨a, K.vertices_subset_space haK⟩ : E) =
      ({v, a} : Finset E).centroid ℝ id := by
    simpa only [Finset.centroid_singleton, id_eq] using aWL {a} haK
  have hcb : (e ⟨b, K.vertices_subset_space hbK⟩ : E) =
      ({v, b} : Finset E).centroid ℝ id := by
    simpa only [Finset.centroid_singleton, id_eq] using aWL {b} hbK
  have rP : ({v, a} : Finset E).centroid ℝ id ≠
      ({v, b} : Finset E).centroid ℝ id := by
    intro h
    have he := e.injective (Subtype.ext (hca.trans (h.trans hcb.symm)))
    exact hab (congrArg Subtype.val he)
  obtain ⟨n, p, hn, hp0, hpn, hpi, _, hpe⟩ :=
    q3G K (bGT (Set.toFinite A.faces) v)
      e U V hU.isCompact.isClosed hV hcover hU.isConnected.isPreconnected haK hbK hab
      (hca.symm ▸ hU.1 (Or.inl rfl)) (hcb.symm ▸ hU.1 (Or.inr rfl))
      (by rwa [hca, hcb])
  have hpv (k : ℕ) (hk : k ≤ n) : p k ∈ K.vertices := by
    rcases hk.eq_or_lt with h | h
    · simpa only [h, hpn] using hbK
    · exact K.down_closed (hpe k h).1 (by simp) (by simp)
  have hvp (k : ℕ) (hk : k ≤ n) : v ≠ p k := by
    exact fun h ↦ (hpv k hk).2.1 (Finset.mem_singleton.mpr h)
  have htri (k : ℕ) (hk : k < n) : p k ≠ p (k + 1) ∧
      {v, p k, p (k + 1)} ∈ A.faces ∧
      ({v, p k, p (k + 1)} : Finset E).card = 3 ∧
      ({v, p k, p (k + 1)} : Finset E).centroid ℝ id ∈ U := by
    have hne : p k ≠ p (k + 1) := by
      intro h
      have he := hpi ⟨Nat.zero_le _, hk.le⟩ ⟨Nat.zero_le _, by omega⟩ h
      omega
    have n8 := (hpe k hk).1
    refine ⟨hne, n8.2.2, ?_, ?_⟩
    · simp [hvp k hk.le, hvp (k + 1) (by omega), hne]
    · rw [← aWL {p k, p (k + 1)} n8]
      apply (hpe k hk).2
      simpa only [Finset.coe_pair] using
        ({p k, p (k + 1)} : Finset E).centroid_mem_convexHull (Finset.insert_nonempty _ _)
  let T : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ K.faces ∧ ∃ k < n, s ⊆ {p k, p (k + 1)}}
      indep := fun hs ↦ K.indep hs.1
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
        intro r hrs hr
        obtain ⟨k, hk, hks⟩ := hs.2
        exact ⟨K.down_closed hs.1 hrs hr, k, hk, hrs.trans hks⟩
      inter_subset_convexHull := fun hs ht ↦ K.inter_subset_convexHull hs.1 ht.1 }
  have hTK : T ≤ K := fun _ hs ↦ hs.1
  let : Fintype K.faces := (bGT (Set.toFinite A.faces) v).fintype
  let : Fintype T.faces := (Set.toFinite K.faces |>.subset hTK).fintype
  have hTs : T.space = ⋃ k ∈ Iio n, convexHull ℝ ({p k, p (k + 1)} : Set E) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      obtain ⟨k, hk, hsk⟩ := hs.2
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk,
        by simpa only [Finset.coe_pair] using convexHull_mono hsk hxs⟩⟩
    · intro x hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      obtain ⟨hkn, hxk⟩ := mem_iUnion.mp hk
      exact T.convexHull_subset_space ⟨(hpe k hkn).1, k, hkn, subset_rfl⟩
        (by simpa only [Finset.coe_pair] using hxk)
  have hconn : IsPreconnected T.space := by
    rw [hTs]
    apply IsPreconnected.biUnion_of_chain ordConnected_Iio
      (fun k _ ↦ (convex_convexHull ℝ ({p k, p (k + 1)} : Set E)).isPreconnected)
    intro k _ _
    exact ⟨p (k + 1), subset_convexHull ℝ _ (Or.inr rfl),
      subset_convexHull ℝ _ (Or.inl rfl)⟩
  let g : T.space → E := fun x ↦ e ⟨x, zV hTK x.property⟩
  have hg : Continuous g := continuous_subtype_val.comp
    (e.continuous.comp (continuous_subtype_val.subtype_mk
      fun x ↦ zV hTK x.property))
  have hgU : range g ⊆ U := by
    rintro x ⟨y, rfl⟩
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp y.property
    obtain ⟨k, hk, hsk⟩ := hs.2
    exact (hpe k hk).2 _ (by simpa only [Finset.coe_pair] using convexHull_mono hsk hys)
  have haT : a ∈ T.space := by
    rw [hTs]
    exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨hn,
      hp0 ▸ subset_convexHull ℝ _ (Or.inl rfl)⟩⟩
  have hbT : b ∈ T.space := by
    rw [hTs]
    refine mem_iUnion.mpr ⟨n - 1, mem_iUnion.mpr ⟨show n - 1 < n by omega, ?_⟩⟩
    rw [Nat.sub_add_cancel hn, hpn]
    exact subset_convexHull ℝ _ (Or.inr rfl)
  let : PreconnectedSpace T.space := isPreconnected_iff_preconnectedSpace.mp hconn
  have bSN : range g = U := abdB
    hU rP (isPreconnected_range hg) hgU ⟨⟨a, haT⟩, hca⟩ ⟨⟨b, hbT⟩, hcb⟩
  refine ⟨n, p, hn, hp0, hpn, hpi, hvp, htri, ?_⟩
  intro t ht htc hvt hct
  let s := t.erase v
  have hsc : s.card = 2 := by simp only [s, Finset.card_erase_of_mem hvt, htc]
  have hs : s ∈ K.faces := by
    refine ⟨A.down_closed ht (Finset.erase_subset _ _) ?_, Finset.notMem_erase _ _, ?_⟩
    · exact Finset.card_pos.mp (by omega)
    · simpa only [s, Finset.insert_erase hvt] using ht
  have hc := aWL s hs
  rw [Finset.insert_erase hvt] at hc
  obtain ⟨x, hx⟩ := bSN.symm ▸ hct
  have he := e.injective (Subtype.ext (hx.trans hc.symm))
  have hxs : (x : E) = s.centroid ℝ id := congrArg Subtype.val he
  have hsT : s.centroid ℝ id ∈ T.space := hxs ▸ x.property
  have n8 := K.fvK T hTK hs hsT
  obtain ⟨k, hk, hsk⟩ := n8.2
  refine ⟨k, hk, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · rw [← Finset.insert_erase hvt]
    exact Finset.insert_subset_insert v hsk
  · rw [htc, (htri k hk).2.2.1]
theorem abdC
    (A L : SimplicialComplex ℝ E) [Fintype A.faces] {v a b : E}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (ha : {v, a} ∈ A.faces) (hb : {v, b} ∈ A.faces)
    (hmarked : ∀ s ∈ L.faces, v ∈ s → s.card = 2 → s = {v, a} ∨ s = {v, b})
    (U V : Set E)
    (hU : c8 ℝ U
      {({v, a} : Finset E).centroid ℝ id, ({v, b} : Finset E).centroid ℝ id})
    (hV : IsClosed V)
    (hcover : U ∪ V = (A.aaB.link v).space)
    (hinter : U ∩ V ⊆
      {({v, a} : Finset E).centroid ℝ id, ({v, b} : Finset E).centroid ℝ id})
    (C : (A.e28 L).ConnectedComponent)
    {t u : Finset E} (ht : t ∈ A.faces) (htc : t.card = 3) (hvt : v ∈ t)
    (htU : t.centroid ℝ id ∈ U)
    (hu : u ∈ A.faces) (huc : u.card = 3) (hvu : v ∈ u) (huU : u.centroid ℝ id ∈ U) :
    t ∈ (A.dJl L C).faces ↔
      u ∈ (A.dJl L C).faces := by
  classical
  obtain ⟨n, p, hn, hp0, hpn, hpi, hvp, htri, oL⟩ :=
    q6H A hva hvb hab ha hb U V hU hV hcover hinter
  let tri : ℕ → Finset E := fun k ↦ {v, p k, p (k + 1)}
  have hstep (k : ℕ) (hk : k + 1 < n) :
      tri k ∈ (A.dJl L C).faces ↔
        tri (k + 1) ∈ (A.dJl L C).faces := by
    let s : Finset E := {v, p (k + 1)}
    have hsc : s.card = 2 := Finset.card_pair (hvp _ hk.le)
    have hmark : s ∉ L.faces := by
      intro hs
      rcases hmarked s hs (by simp [s]) hsc with he | he
      all_goals
        have hmem : p (k + 1) ∈ s := by simp [s]
        rw [he] at hmem
        rcases Finset.mem_insert.mp hmem with hv | hp
        · exact hvp _ hk.le hv.symm
        · have hp := Finset.mem_singleton.mp hp
          first
          | have hi := hpi ⟨Nat.zero_le _, hk.le⟩ ⟨Nat.zero_le _, hn.le⟩
              (hp.trans hp0.symm)
            omega
          | have hi := hpi ⟨Nat.zero_le _, hk.le⟩ ⟨Nat.zero_le _, le_rfl⟩
              (hp.trans hpn.symm)
            omega
    have hs0 : s ⊆ tri k := by simp [s, tri]
    have hs1 : s ⊆ tri (k + 1) := by simp [s, tri]
    constructor
    · intro h
      exact A.q6I L C
        ((A.dJl L C).down_closed h hs0 (by simp [s])) hsc hmark
        (htri _ hk).2.1 (htri _ hk).2.2.1 hs1
    · intro h
      exact A.q6I L C
        ((A.dJl L C).down_closed h hs1 (by simp [s])) hsc hmark
        (htri k (by omega)).2.1 (htri k (by omega)).2.2.1 hs0
  have hall (k : ℕ) (hk : k < n) :
      tri 0 ∈ (A.dJl L C).faces ↔
        tri k ∈ (A.dJl L C).faces := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (hstep k hk)
  obtain ⟨i, hi, rfl⟩ := oL t ht htc hvt htU
  obtain ⟨j, hj, rfl⟩ := oL u hu huc hvu huU
  exact (hall i hi).symm.trans (hall j hj)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem abbe
    {A₀ A₁ U : Set P2} {l₀ r₀ l₁ r₁ L d : ℝ}
    (B₀ : azb l₀ r₀ A₀) (B₁ : azb l₁ r₁ A₁)
    (hU : IsPreconnected U) (hUS : U ⊆ m9 L d)
    (cAU : Disjoint U A₀) (bPu : Disjoint U A₁) :
    U ⊆ aeD L (-d) \ B₀.outer.inside ∨
    U ⊆ closure B₀.inner.inside \ B₁.outer.inside ∨
    U ⊆ closure B₁.inner.inside \ interior (aeD L d) := by
  rcases fvB B₁ hU bPu with hi₁ | ho₁
  · refine Or.inr (Or.inr fun x hx ↦ ⟨subset_closure (hi₁ hx), ?_⟩)
    intro h
    exact (not_lt_of_ge (arO.mp (hUS hx)).2)
      ((bgn L d x).mp h)
  rcases fvB B₀ hU cAU with hi₀ | ho₀
  · exact Or.inr (Or.inl fun x hx ↦ ⟨subset_closure (hi₀ hx),
      fun h ↦ ho₁ hx (subset_closure h)⟩)
  · exact Or.inl fun x hx ↦ ⟨(a0d L (-d) x).mpr
      (arO.mp (hUS hx)).1, fun h ↦ ho₀ hx (subset_closure h)⟩
theorem abbc
    {A₀ A₁ : Set P2} {l₀ r₀ l₁ r₁ L d : ℝ}
    (B₀ : azb l₀ r₀ A₀) (B₁ : azb l₁ r₁ A₁)
    (hA₀ : A₀ ⊆ {p : P2 | -d < depth L p ∧ depth L p < d})
    (hA₁ : A₁ ⊆ {p : P2 | -d < depth L p ∧ depth L p < d})
    (aZe : aeD L d ⊆ B₁.outer.inside)
    (aF5 : closure B₁.outer.inside ⊆ B₀.inner.inside)
    (hd : 0 < d) (oT : 2 * d < L) :
    ∃ (outer : Ann ≃ₜ (aeD L (-d) \ B₀.outer.inside : Set P2))
      (middle : Ann ≃ₜ (closure B₀.inner.inside \ B₁.outer.inside : Set P2))
      (inner : Ann ≃ₜ (closure B₁.inner.inside \ interior (aeD L d) : Set P2)),
      outer.f8 ∧ middle.f8 ∧ inner.f8 ∧
      (∀ z : Ann, depth 8 (z : P2) = -1 ↔ depth L (outer z : P2) = -d) ∧
      (∀ z : Ann, depth 8 (z : P2) = 1 ↔ (outer z : P2) ∈ B₀.outer.boundary ℝ) ∧
      (∀ z : Ann, depth 8 (z : P2) = -1 ↔ (middle z : P2) ∈ B₀.inner.boundary ℝ) ∧
      (∀ z : Ann, depth 8 (z : P2) = 1 ↔ (middle z : P2) ∈ B₁.outer.boundary ℝ) ∧
      (∀ z : Ann, depth 8 (z : P2) = -1 ↔ (inner z : P2) ∈ B₁.inner.boundary ℝ) ∧
      (∀ z : Ann, depth 8 (z : P2) = 1 ↔ depth L (inner z : P2) = d) ∧
      ((aeD L (-d) \ B₀.outer.inside) ∪
        (closure B₀.inner.inside \ B₁.outer.inside)) ∪
        (closure B₁.inner.inside \ interior (aeD L d)) =
          m9 L d \ (interior A₀ ∪ interior A₁) ∧
      Disjoint (aeD L (-d) \ B₀.outer.inside)
        (closure B₀.inner.inside \ B₁.outer.inside) ∧
      Disjoint (aeD L (-d) \ B₀.outer.inside)
        (closure B₁.inner.inside \ interior (aeD L d)) ∧
      Disjoint (closure B₀.inner.inside \ B₁.outer.inside)
        (closure B₁.inner.inside \ interior (aeD L d)) := by
  have h₀ : aeD L d ⊆ B₀.outer.inside :=
    aZe.trans (subset_closure.trans (aF5.trans (subset_closure.trans B₀.nested)))
  obtain ⟨outer, _, ho, _, ho0, ho1, _, _, hu₀, _⟩ :=
    kja B₀ hA₀ h₀ hd oT
  obtain ⟨_, inner, _, hi, _, _, hi0, hi1, hu₁, _⟩ :=
    kja B₁ hA₁ aZe hd oT
  have hp₁ : c8 P2 (closure B₁.outer.inside)
      (frontier (closure B₁.outer.inside)) := by
    rw [B₁.outer.bJb B₁.aN9 B₁.aOa]
    exact B₁.outer.aK1 B₁.aN9 B₁.aOa
  have hi₀ : c8 P2 (closure B₀.inner.inside)
      (frontier (closure B₀.inner.inside)) := by
    rw [B₀.inner.bJb B₀.aGu B₀.aGv]
    exact B₀.inner.aK1 B₀.aGu B₀.aGv
  have hn : closure B₁.outer.inside ⊆ interior (closure B₀.inner.inside) := by
    rwa [B₀.inner.bF3 B₀.aGu B₀.aGv]
  have fvC := dYu hp₁ hi₀ hn
    (L := 8) (d := 1) (by norm_num) (by norm_num)
  rw [B₁.outer.bF3 B₁.aN9 B₁.aOa] at fvC
  obtain ⟨middle, hm, hm0, hm1⟩ := fvC
  have agG : closure B₀.inner.inside \ B₁.outer.inside ⊆ m9 L d := by
    intro x hx
    have o9 := (ehW B₀ hA₀).2.2.1
    apply arO.mpr
    exact ⟨((bgn L (-d) x).mp
      (o9 (subset_closure (B₀.nested hx.1)))).le,
      (lt_of_not_ge fun h ↦ hx.2 (aZe ((a0d L d x).mpr h))).le⟩
  refine ⟨outer, middle, inner, ho, hm, hi, ho0, ho1, ?_, ?_, hi0, hi1, ?_, ?_, ?_, ?_⟩
  · intro z
    simpa only [B₀.inner.bJb B₀.aGu B₀.aGv] using hm0 z
  · intro z
    simpa only [B₁.outer.bJb B₁.aN9 B₁.aOa] using hm1 z
  · rw [iSH B₀] at hu₀
    rw [iSH B₁] at hu₁
    rw [iSH B₀, iSH B₁]
    ext x
    constructor
    · rintro ((hx | hx) | hx)
      · refine ⟨(hu₀.subset (Or.inl hx)).1, ?_⟩
        rintro (hh | hh)
        · exact hx.2 hh.1
        · exact hx.2 (B₀.nested (subset_closure (aF5 (subset_closure hh.1))))
      · refine ⟨agG hx, ?_⟩
        rintro (hh | hh)
        · exact hh.2 hx.1
        · exact hx.2 hh.1
      · refine ⟨(hu₁.subset (Or.inr hx)).1, ?_⟩
        rintro (hh | hh)
        · exact hh.2 (subset_closure (aF5 (subset_closure (B₁.nested hx.1))))
        · exact hh.2 hx.1
    · rintro ⟨hx, hn⟩
      have hh := arO.mp hx
      by_cases hp₀ : x ∈ B₀.outer.inside
      · have hx₀ : x ∈ closure B₀.inner.inside := by
          by_contra h
          exact hn (Or.inl ⟨hp₀, h⟩)
        by_cases hp₁ : x ∈ B₁.outer.inside
        · refine Or.inr ⟨?_, fun h ↦ (not_lt_of_ge hh.2)
            ((bgn L d x).mp h)⟩
          by_contra h
          exact hn (Or.inr ⟨hp₁, h⟩)
        · exact Or.inl (Or.inr ⟨hx₀, hp₁⟩)
      · exact Or.inl (Or.inl ⟨(a0d L (-d) x).mpr hh.1, hp₀⟩)
  · exact disjoint_left.mpr fun x hx hy ↦ hx.2 (B₀.nested hy.1)
  · exact disjoint_left.mpr fun x hx hy ↦ hx.2
      (B₀.nested (subset_closure (aF5 (subset_closure (B₁.nested hy.1)))))
  · exact disjoint_left.mpr fun x hx hy ↦ hx.2 (B₁.nested hy.1)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem q5x
    {A₀ A₁ : Set P2} {L d : ℝ}
    (B₀ : azb L d A₀) (B₁ : azb L d A₁) :
    ∃ H : closure B₀.inner.inside ≃ₜ closure B₁.inner.inside,
      H.f8 ∧
      (∀ x : closure B₀.inner.inside,
        (H x : P2) ∈ B₁.inner.boundary ℝ ↔ (x : P2) ∈ B₀.inner.boundary ℝ) ∧
      (∀ (p : m9 L d) (hp : depth L p = d),
        (H ⟨B₀.chart p, (B₀.inner.aK1
          B₀.aGu B₀.aGv).1 ((B₀.beE p).mpr hp)⟩ : P2) =
          B₁.chart p) ∧
      (∀ (p : m9 L d) (hp : depth L p = d),
        (H.symm ⟨B₁.chart p, (B₁.inner.aK1
          B₁.aGu B₁.aGv).1 ((B₁.beE p).mpr hp)⟩ : P2) =
          B₀.chart p) := by
  obtain ⟨eb, heb, _, _, p8⟩ := kji
    B₀.inner B₁.inner B₀.aGu B₀.aGv
    (b3v B₀).2 (b3v B₁).2
    B₀.chart B₁.chart B₀.bwT B₁.bwT B₀.beE B₁.beE
  have hI₀ := B₀.inner.aK1 B₀.aGu B₀.aGv
  have hI₁ := B₁.inner.aK1 B₁.aGu B₁.aGv
  obtain ⟨H, hH, hHb, bfl⟩ := hI₀.exists_extension hI₁ eb heb
  have hp (p : m9 L d) (hd : depth L p = d) :
      (H ⟨B₀.chart p, hI₀.1 ((B₀.beE p).mpr hd)⟩ : P2) = B₁.chart p :=
    (congrArg Subtype.val (hHb ⟨B₀.chart p, (B₀.beE p).mpr hd⟩)).trans
      (p8 p hd)
  refine ⟨H, hH, fun x ↦ (bfl x).symm, hp, ?_⟩
  intro p hd
  have he : H ⟨B₀.chart p, hI₀.1 ((B₀.beE p).mpr hd)⟩ =
      ⟨B₁.chart p, hI₁.1 ((B₁.beE p).mpr hd)⟩ := Subtype.ext (hp p hd)
  have he' := congrArg H.symm he
  simpa only [Homeomorph.symm_apply_apply] using (congrArg Subtype.val he').symm
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem q5z
    {S A₀ A₁ : Set P2} {L d : ℝ}
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (h₀ : closure B₀.outer.inside ⊆ S) (h₁ : closure B₁.outer.inside ⊆ S)
    (hdis : Disjoint (closure B₀.outer.inside) (closure B₁.outer.inside)) :
    let I₀ := closure B₀.inner.inside
    let I₁ := closure B₁.inner.inside
    let O := S \ (B₀.outer.inside ∪ B₁.outer.inside)
    ((I₀ ∪ A₀) ∪ (I₁ ∪ A₁)) ∪ O = S ∧
      I₀ ∩ A₀ = B₀.inner.boundary ℝ ∧ I₁ ∩ A₁ = B₁.inner.boundary ℝ ∧
      A₀ ∩ O = B₀.outer.boundary ℝ ∧ A₁ ∩ O = B₁.outer.boundary ℝ ∧
      Disjoint (I₀ ∪ A₀) (I₁ ∪ A₁) ∧ Disjoint (I₀ ∪ I₁) O ∧
      (A₀ ∪ A₁) ∩ I₀ = B₀.inner.boundary ℝ ∧
      (A₀ ∪ A₁) ∩ I₁ = B₁.inner.boundary ℝ ∧
      (A₀ ∪ A₁) ∩ O = B₀.outer.boundary ℝ ∪ B₁.outer.boundary ℝ := by
  dsimp only
  have hi₀ : closure B₀.inner.inside ⊆ closure B₀.outer.inside :=
    B₀.nested.trans subset_closure
  have hi₁ : closure B₁.inner.inside ⊆ closure B₁.outer.inside :=
    B₁.nested.trans subset_closure
  have ha₀ : A₀ ⊆ closure B₀.outer.inside := B₀.carrier.subset.trans sdiff_subset
  have ha₁ : A₁ ⊆ closure B₁.outer.inside := B₁.carrier.subset.trans sdiff_subset
  have hu₀ : closure B₀.inner.inside ∪ A₀ = closure B₀.outer.inside := by
    conv_lhs => rhs; rw [B₀.carrier]
    ext x
    constructor
    · rintro (hx | hx)
      exacts [hi₀ hx, hx.1]
    · intro hx
      by_cases hi : x ∈ B₀.inner.inside
      · exact Or.inl (subset_closure hi)
      · exact Or.inr ⟨hx, hi⟩
  have hu₁ : closure B₁.inner.inside ∪ A₁ = closure B₁.outer.inside := by
    conv_lhs => rhs; rw [B₁.carrier]
    ext x
    constructor
    · rintro (hx | hx)
      exacts [hi₁ hx, hx.1]
    · intro hx
      by_cases hi : x ∈ B₁.inner.inside
      · exact Or.inl (subset_closure hi)
      · exact Or.inr ⟨hx, hi⟩
  have hs₀ : closure B₀.inner.inside ∩ A₀ = B₀.inner.boundary ℝ := by
    conv_lhs => rhs; rw [B₀.carrier]
    rw [← B₀.inner.aDc B₀.aGu B₀.aGv,
      frontier, (B₀.inner.aP6 B₀.aGu B₀.aGv).interior_eq]
    ext x
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, hi₀ hx.1, hx.2⟩⟩
  have hs₁ : closure B₁.inner.inside ∩ A₁ = B₁.inner.boundary ℝ := by
    conv_lhs => rhs; rw [B₁.carrier]
    rw [← B₁.inner.aDc B₁.aGu B₁.aGv,
      frontier, (B₁.inner.aP6 B₁.aGu B₁.aGv).interior_eq]
    ext x
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, hi₁ hx.1, hx.2⟩⟩
  have ho₀ : A₀ ∩ (S \ (B₀.outer.inside ∪ B₁.outer.inside)) = B₀.outer.boundary ℝ := by
    rw [← B₀.outer.aDc B₀.aN9 B₀.aOa,
      frontier, (B₀.outer.aP6 B₀.aN9 B₀.aOa).interior_eq]
    ext x
    constructor
    · intro hx
      exact ⟨ha₀ hx.1, fun h ↦ hx.2.2 (Or.inl h)⟩
    · intro hx
      refine ⟨B₀.carrier.symm.subset ⟨hx.1, fun h ↦ hx.2 (B₀.nested (subset_closure h))⟩,
        h₀ hx.1, ?_⟩
      rintro (h | h)
      · exact hx.2 h
      · exact disjoint_left.mp hdis hx.1 (subset_closure h)
  have ho₁ : A₁ ∩ (S \ (B₀.outer.inside ∪ B₁.outer.inside)) = B₁.outer.boundary ℝ := by
    rw [← B₁.outer.aDc B₁.aN9 B₁.aOa,
      frontier, (B₁.outer.aP6 B₁.aN9 B₁.aOa).interior_eq]
    ext x
    constructor
    · intro hx
      exact ⟨ha₁ hx.1, fun h ↦ hx.2.2 (Or.inr h)⟩
    · intro hx
      refine ⟨B₁.carrier.symm.subset ⟨hx.1, fun h ↦ hx.2 (B₁.nested (subset_closure h))⟩,
        h₁ hx.1, ?_⟩
      rintro (h | h)
      · exact disjoint_left.mp hdis (subset_closure h) hx.1
      · exact hx.2 h
  refine ⟨?_, hs₀, hs₁, ho₀, ho₁, by rwa [hu₀, hu₁], ?_, ?_, ?_, ?_⟩
  · rw [hu₀, hu₁]
    apply Subset.antisymm (union_subset (union_subset h₀ h₁) sdiff_subset)
    intro x hx
    by_cases h : x ∈ B₀.outer.inside ∪ B₁.outer.inside
    · exact Or.inl (h.imp (fun h ↦ subset_closure h) (fun h ↦ subset_closure h))
    · exact Or.inr ⟨hx, h⟩
  · exact disjoint_left.mpr fun x hx hy ↦
      hy.2 (hx.elim (fun h ↦ Or.inl (B₀.nested h)) (fun h ↦ Or.inr (B₁.nested h)))
  · rw [union_inter_distrib_right, inter_comm A₀, hs₀,
      (hdis.symm.mono ha₁ hi₀).inter_eq, union_empty]
  · rw [union_inter_distrib_right, (hdis.mono ha₀ hi₁).inter_eq,
      empty_union, inter_comm, hs₁]
  · rw [union_inter_distrib_right, ho₀, ho₁]
theorem q5y
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A₀ A₁ : Set P2} {L d : ℝ}
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (h₀ : closure B₀.outer.inside ⊆ interior J.space)
    (h₁ : closure B₁.outer.inside ⊆ interior J.space)
    (hdis : Disjoint (closure B₀.outer.inside) (closure B₁.outer.inside)) :
    ∃ O : SimplicialComplex ℝ P2, O.faces.Finite ∧
      O.space = J.space \ (B₀.outer.inside ∪ B₁.outer.inside) ∧
      frontier J.space ⊆ O.space := by
  have hp₀ := B₀.outer.aK1 B₀.aN9 B₀.aOa
  have hp₁ := B₁.outer.aK1 B₁.aN9 B₁.aOa
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨P₀, hP₀, dun, _⟩, _⟩, _⟩ := hp₀
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨P₁, hP₁, e2U, _⟩, _⟩, _⟩ := hp₁
  obtain ⟨P, hP, hPs⟩ := P₀.a8k P₁ hP₀ hP₁
  rw [dun, e2U] at hPs
  obtain ⟨O, hO, hOs, _, _⟩ := iSS J P hJ hP
    (hPs.subset.trans (union_subset h₀ h₁))
  have aMk : interior P.space = B₀.outer.inside ∪ B₁.outer.inside := by
    rw [hPs, interior_union_of_disjoint_closure (by simpa only [closure_closure] using hdis),
      B₀.outer.bF3 B₀.aN9 B₀.aOa,
      B₁.outer.bF3 B₁.aN9 B₁.aOa]
  rw [aMk] at hOs
  refine ⟨O, hO, hOs, ?_⟩
  intro x hx
  rw [hOs]
  refine ⟨(J.adC hJ).isClosed.frontier_subset hx, ?_⟩
  rintro (h | h)
  · exact hx.2 (h₀ (subset_closure h))
  · exact hx.2 (h₁ (subset_closure h))
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem abbF
    {S A₀ A₁ : Set P2} {L d : ℝ}
    (B₀ : azb L d A₀) (B₁ : azb L d A₁)
    (hP : closure B₀.outer.inside ⊆ S)
    (ake : closure B₁.outer.inside ⊆ B₀.inner.inside) :
    (A₀ ∪ A₁) ∩ (S \ B₀.outer.inside) = B₀.outer.boundary ℝ ∧
      (A₀ ∪ A₁) ∩ closure B₁.inner.inside = B₁.inner.boundary ℝ ∧
      Disjoint A₀ A₁ := by
  have h10 : A₁ ⊆ B₀.inner.inside := fun _ hx ↦ ake (B₁.carrier.subset hx).1
  have bpA := B₀.outer.aDc B₀.aN9 B₀.aOa
  have abbQ := B₁.inner.aDc B₁.aGu B₁.aGv
  have hPI := B₀.outer.aP6 B₀.aN9 B₀.aOa
  have hII := B₁.inner.aP6 B₁.aGu B₁.aGv
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx | hx, hxS, hxP⟩
      · rw [← bpA, frontier, hPI.interior_eq]
        exact ⟨(B₀.carrier.subset hx).1, hxP⟩
      · exact (hxP (B₀.nested (subset_closure (h10 hx)))).elim
    · intro hx
      have hxF : x ∈ closure B₀.outer.inside ∧ x ∉ B₀.outer.inside := by
        simpa only [frontier, hPI.interior_eq, mem_sdiff] using bpA.symm.subset hx
      exact ⟨Or.inl ((b3v B₀).1 hx), hP hxF.1, hxF.2⟩
  · ext x
    constructor
    · rintro ⟨hx | hx, hxI⟩
      · exact ((B₀.carrier.subset hx).2
          (ake (subset_closure (B₁.nested hxI)))).elim
      · rw [← abbQ, frontier, hII.interior_eq]
        exact ⟨hxI, (B₁.carrier.subset hx).2⟩
    · intro hx
      exact ⟨Or.inr ((b3v B₁).2 hx),
        (B₁.inner.aK1 B₁.aGu B₁.aGv).1 hx⟩
  · exact disjoint_left.mpr fun x hx₀ hx₁ ↦ (B₀.carrier.subset hx₀).2 (h10 hx₁)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mU8
    {E X ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qe X] {S : Set E}
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (v : D.sample → ℝ × V3) (hvs : v ∈ s)
    {x y : E} (C : arZ e f S R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (J : ax3 (D.sample → ℝ × V3))
    (hJ : J.disk = (D.complex.m6 s).space)
    (aEF : ∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
      t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id)
    (swap : Bool)
    (hzero : ∀ j z, z ∈ J.disk → (J.coordinate j z = 0 ↔
      C.chart (D.inverse z) (aGw swap j).castSucc = 0)) :
    ∃ eta : Fin 2 → Bool, ∀ j : Fin 2,
      if eta j then
        C.chart (D.inverse (J.endpoint j.rev false)) (aGw swap j).castSucc < 0 ∧
          0 < C.chart (D.inverse (J.endpoint j.rev true)) (aGw swap j).castSucc
      else
        0 < C.chart (D.inverse (J.endpoint j.rev false)) (aGw swap j).castSucc ∧
          C.chart (D.inverse (J.endpoint j.rev true)) (aGw swap j).castSucc < 0 := by
  classical
  have hex (j : Fin 2) : ∃ b : Bool,
      if b then
        C.chart (D.inverse (J.endpoint j.rev false)) (aGw swap j).castSucc < 0 ∧
          0 < C.chart (D.inverse (J.endpoint j.rev true)) (aGw swap j).castSucc
      else
        0 < C.chart (D.inverse (J.endpoint j.rev false)) (aGw swap j).castSucc ∧
          C.chart (D.inverse (J.endpoint j.rev true)) (aGw swap j).castSucc < 0 := by
    let k := aGw swap j.rev
    let N := (D.complex.jZ v).ayT
      {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) k.castSucc = 0}
    have hNK : N ≤ D.complex.jZ v := (D.complex.jZ v).ciX _
    have hND : N ≤ D.complex := fun _ ht => (hNK ht).1
    let : Fintype N.faces := ((D.complex.jZ v).bUR _
      (SimplicialComplex.bnr D.aJU v)).fintype
    have f9B (b : Bool) : J.endpoint j.rev b ∈ N.space := by
      have haI := J.dZa j.rev b (right_mem_segment ℝ _ _)
      apply (aer k).symm.subset
      exact ⟨D.e26 hs hvs (hJ.subset haI.1),
        interior_subset (lP (D.inverse _).property), (hzero j.rev _ haI.1).mp haI.2⟩
    obtain ⟨t, ht, hst, htc, hat⟩ := aEF j.rev false
    obtain ⟨u, hu, hsu, huc, hau⟩ := aEF j.rev true
    have htN : t ∈ N.faces := D.complex.fvK N hND ht
      (hat ▸ f9B false)
    have huN : u ∈ N.faces := D.complex.fvK N hND hu
      (hau ▸ f9B true)
    have hsN : s ∈ N.faces := N.down_closed htN hst (D.axis.nonempty_of_mem_faces hs)
    have htu : t ≠ u := by
      intro he
      exact J.mU9 j.rev (hat.trans ((congrArg (fun t => t.centroid ℝ id) he).trans hau.symm))
    let r : V3 →ᴬ[ℝ] P2 := ((ContinuousLinearMap.proj k.rev.castSucc).prod
      (ContinuousLinearMap.proj (2 : Fin 3))).toContinuousAffineMap
    let ell : (D.sample → ℝ × V3) → P2 := fun z => r (C.chart (D.inverse z))
    have hell : N.n9 ell :=
      (show N.n9 (fun z => C.chart (D.inverse z)) from
        fun t ht => n8 t (hNK ht)).postcomp r
    have hNz (z : D.sample → ℝ × V3) (hz : z ∈ N.space) :
        C.chart (D.inverse z) k.castSucc = 0 := ((aer k).subset hz).2.2
    have edI : InjOn (fun z => C.chart (D.inverse z)) (D.complex.jZ v).space := by
      intro z hz w hw he
      have hzw := C.chart.injOn (hC hz) (hC hw) he
      have hzK := SimplicialComplex.zV
        (show D.complex.jZ v ≤ D.complex from fun _ ht => ht.1) hz
      have hwK := SimplicialComplex.zV
        (show D.complex.jZ v ≤ D.complex from fun _ ht => ht.1) hw
      exact (D.aTX z hzK).symm.trans ((congrArg D.graph hzw).trans (D.aTX w hwK))
    have ccn : InjOn ell N.space := by
      intro z hz w hw he
      apply edI (SimplicialComplex.zV hNK hz)
        (SimplicialComplex.zV hNK hw)
      have he0 := congrArg Prod.fst he
      have he1 := congrArg Prod.snd he
      change C.chart (D.inverse z) k.rev.castSucc = C.chart (D.inverse w) k.rev.castSucc at he0
      change C.chart (D.inverse z) 2 = C.chart (D.inverse w) 2 at he1
      have hk : k = 0 ∨ k = 1 := by omega
      have hez := (hNz z hz).trans (hNz w hw).symm
      rcases hk with hk | hk
      · ext l
        fin_cases l
        · simpa [hk] using hez
        · simpa [hk] using he0
        · exact he1
      · ext l
        fin_cases l
        · simpa [hk] using he0
        · simpa [hk] using hez
        · exact he1
    have hsign := hell.cWc ccn hsN htN huN
      (by simpa using hcard) (by simpa using htc) (by simpa using huc) hst hsu htu
      (LinearMap.fst ℝ ℝ ℝ).toAffineMap
      (by intro hz; have h := congrArg (fun L : P2 →ₗ[ℝ] ℝ => L (1, 0)) hz; norm_num at h)
      (by
        intro z hzs
        have cje := SimplicialComplex.zV hNK (N.subset_space hsN hzs)
        have hzA := (mJ z cje).mp (D.axis.subset_space hs hzs)
        change C.chart (D.inverse z) k.rev.castSucc = 0
        have hk : k = 0 ∨ k = 1 := by omega
        rcases hk with hk | hk
        · simpa [hk] using hzA.2.2
        · simpa [hk] using hzA.2.1)
    change (C.chart (D.inverse (t.centroid ℝ id)) k.rev.castSucc < 0 ∧
        0 < C.chart (D.inverse (u.centroid ℝ id)) k.rev.castSucc) ∨
      (0 < C.chart (D.inverse (t.centroid ℝ id)) k.rev.castSucc ∧
        C.chart (D.inverse (u.centroid ℝ id)) k.rev.castSucc < 0) at hsign
    have hk : k.rev = aGw swap j := by simp [k, q6l]
    rw [hk, ← hat, ← hau] at hsign
    exact hsign.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  exact Classical.axiomOfChoice hex
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry AbstractSimplicialComplex
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {L : Submodule ℤ V2} {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  {retained : aQR (Fin 1) (Fin 2) L e h}
  {d : cEK L retained}
theorem bnC.ki6 (P : bnC L retained d) :
    P.mark.vertices = (P.aia false).vertices ∪ (P.aia true).vertices := by
  ext v
  change {v} ∈ P.mark.faces ↔ {v} ∈ (P.aia false).faces ∨ {v} ∈ (P.aia true).faces
  rw [P.cV3]
  rfl
theorem bnC.q44 (P : bnC L retained d) (b : Bool) :
    ∀ s ∈ P.model.boundary.faces,
      (∀ v ∈ s, v ∈ (P.aia b).vertices) → s ∈ (P.aia b).faces := by
  intro s hs hv
  have hmark : s ∈ P.mark.faces := P.e2M s (P.model.boundary_le hs) (by
    intro v hvs
    rw [P.ki6]
    cases b
    · exact Or.inl (hv v hvs)
    · exact Or.inr (hv v hvs))
  rw [P.cV3] at hmark
  obtain ⟨v, hvs⟩ := P.model.boundary.nonempty_of_mem_faces hs
  cases b
  · rcases hmark with hm | hm
    · exact hm
    · exact (disjoint_left.mp P.disjoint
        ((P.aia false).subset_space (hv v hvs) (Finset.mem_singleton_self _))
        ((P.aia true).subset_space hm hvs)).elim
  · rcases hmark with hm | hm
    · exact (disjoint_left.mp P.disjoint ((P.aia false).subset_space hm hvs)
        ((P.aia true).subset_space (hv v hvs) (Finset.mem_singleton_self _))).elim
    · exact hm
theorem bnC.gUH (P : bnC L retained d) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    Disjoint (P.model.boundary.ai9 (P.aia false)).space
      (P.model.boundary.ai9 (P.aia true)).space := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  apply P.model.boundary.q5a
    (P.aia false) (P.aia true) ?_ P.disjoint
  intro s hs hv
  have hm := P.e2M s (P.model.boundary_le hs)
    (fun v hvs ↦ P.ki6.symm.subset (hv v hvs))
  exact P.cV3.subset hm
theorem bnC.abaX
    (P : bnC L retained d) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    ∃ (n : Bool → ℕ) (p : ∀ b, Fin (n b + 3) → (P.model.sample → ℝ × V3)),
      (∀ b, Function.Injective (p b)) ∧
      (∀ b, range (p b) = (P.aia b).vertices) ∧
      (∀ b s, s ∈ (P.aia b).faces ↔ s.Nonempty ∧
        ∃ j : Fin (n b + 3), s ⊆ {p b j, p b (finRotate (n b + 3) j)}) ∧
      ∀ b, Nonempty (cEJ P.model.boundary (P.aia b) (p b)) := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  have hR (b : Bool) : (P.aia b).faces.Finite :=
    P.model.finite.subset ((P.bwS b).trans P.model.boundary_le)
  let (b : Bool) : Fintype (P.aia b).faces := (hR b).fintype
  have d7s := fun b ↦ kiJ (P.parametrization b)
    (P.gUG b) (P.aia b) (hR b) rfl
  choose n p hpi _ hpv _ hpf _ using fun b ↦ (d7s b).2
  obtain ⟨hpure, k9, abz⟩ := P.iSC
  have cjc : ∀ s ∈ P.model.boundary.faces,
      ∃ t ∈ P.model.boundary.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, htc⟩ := hpure s hs
    exact ⟨t, ht, htc, hst⟩
  have bQO (s) (hs) (hsc : s.card = 2) := k9 s hs hsc
  simp only [SimplicialComplex.a7d] at bQO
  obtain ⟨number, sign, aBt, hcancel⟩ := P.q41
  refine ⟨n, fun b ↦ p b, hpi, hpv, hpf, ?_⟩
  intro b
  apply mSS P.model.boundary (P.aia b) (P.bwS b)
    cjc ?_ (P.q44 b) (d7s b).1 ?_ number sign aBt hcancel
    (p b) (hpi b) (hpv b) (hpf b)
  · intro s hs hsc
    simpa only [hsc] using bQO s hs hsc
  · intro v hv
    simpa only [SimplicialComplex.aYo] using abz v (P.bwS b hv)
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {L : Submodule ℤ V2} {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  {retained : aQR (Fin 1) (Fin 2) L e h}
  {d : cEK L retained}
open Classical in
theorem bnC.aba0
    (P : bnC L retained d) :
    ∃ C : P.model.boundary.lJ.pZ.ConnectedComponent,
      (∀ b, P.aia b ≤ P.model.boundary.abX C) ∧
      (P.model.boundary.abX C).aiu = 0 := by
  classical
  let K := P.model.boundary
  have hK : K.faces.Finite := P.model.finite.subset P.model.boundary_le
  obtain ⟨hpure, k9, abz⟩ := P.iSC
  obtain ⟨number, sign, aBt, hsign⟩ := P.q41
  let radial : C(K.space, Q2) :=
    ⟨fun x ↦ P.radial ⟨x,
      SimplicialComplex.zV P.model.boundary_le x.property⟩,
      P.radial.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  obtain ⟨C, hC, hcount⟩ := K.aba1 hK
    (fun s hs ↦ by obtain ⟨t, ht, hst, hc⟩ := hpure s hs; exact ⟨t, ht, hc, hst⟩)
    (by intro v hv; simpa only [← K.aYo] using abz v hv)
    (by intro s hs hc
        have h := k9 s hs hc
        rw [K.a7d, hc] at h
        exact h)
    number aBt sign hsign P.abaS radial
    P.mTz P.model.gUF.1
  refine ⟨C, ?_, hcount⟩
  intro b
  apply K.bYR (P.aia b) (K.abX C)
    (P.bwS b) (K.aqj C)
  intro x hx
  obtain ⟨u, hu⟩ := (P.parametrization b).surjective ⟨x, hx⟩
  have hv := hC b u
  change (P.parametrization b u : P.model.sample → ℝ × V3) ∈ _ at hv
  simpa only [hu] using hv
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.bY4
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qe X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
  {D : aT0 old i} {L d : ℝ}
theorem abkg (G : bY4 D L d) (j : Fin 2)
    (ake : closure (G.collar j.rev).outer.inside ⊆ (G.collar j).inner.inside) :
    (G.source 0 ∪ G.source 1) ∩ (D2 \ (G.collar j).outer.inside) =
        (G.collar j).outer.boundary ℝ ∧
      (G.source 0 ∪ G.source 1) ∩ closure (G.collar j.rev).inner.inside =
        (G.collar j.rev).inner.boundary ℝ := by
  have aqU (k : Fin 2) := _root_.dO.gVp
    (G.collar k).outer (G.collar k).inner
    (G.collar k).aN9 (G.collar k).aOa
    (G.collar k).aGu (G.collar k).aGv
    (G.eDI k).1 (G.collar k).nested
  have hsource (k : Fin 2) : G.source k ⊆ closure (G.collar k).outer.inside :=
    (G.collar k).carrier.subset.trans sdiff_subset
  have hin : closure (G.collar j.rev).inner.inside ⊆ (G.collar j).inner.inside :=
    (G.collar j.rev).nested.trans (subset_closure.trans ake)
  have hunion : G.source 0 ∪ G.source 1 = G.source j ∪ G.source j.rev := by
    fin_cases j
    · rfl
    · exact union_comm _ _
  rw [hunion]
  constructor
  · have ajN := (aqU j).2.2.1
    rw [← (G.collar j).carrier] at ajN
    ext x
    constructor
    · rintro ⟨hx | hx, ho⟩
      · exact ajN.subset ⟨hx, ho⟩
      · exact False.elim (ho.2 ((G.collar j).nested
          (subset_closure (ake (hsource j.rev hx)))))
    · intro hx
      exact ⟨Or.inl (ajN.symm.subset hx).1, (ajN.symm.subset hx).2⟩
  · have ajN := (aqU j.rev).2.1
    rw [← (G.collar j.rev).carrier] at ajN
    ext x
    constructor
    · rintro ⟨hx | hx, hi⟩
      · exact False.elim (((G.collar j).carrier.subset hx).2 (hin hi))
      · exact ajN.subset ⟨hi, hx⟩
    · intro hx
      exact ⟨Or.inr (ajN.symm.subset hx).2, (ajN.symm.subset hx).1⟩
end PoincareMT.aY.dO.bY4
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {X ι : Type*} [Qe X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
  {D : aT0 old i} {L d : ℝ}
theorem bY4.kkS (G : bY4 D L d)
    (hd : 0 < d) (j : Fin 2) :
    old.pieces (if j = 0 then i else old.mate i) ⊆
        (G.collar j).outer.inside \ closure (G.collar j).inner.inside ∧
      Disjoint (aac f D2)
        ((G.collar j).outer.boundary ℝ ∪ (G.collar j).inner.boundary ℝ) ∧
      ∀ k, k ≠ (if j = 0 then i else old.mate i) →
        Disjoint (old.pieces k)
          (closure (G.collar j).outer.inside \ (G.collar j).inner.inside) := by
  exact D.abkC j hd (G.collar j).chart
    (G.abko j) (G.fvJ j) (G.collar j).outer (G.collar j).inner
    (G.collar j).aN9 (G.collar j).aOa
    (G.collar j).aGu (G.collar j).aGv
    (G.collar j).nested (G.collar j).carrier false
    (G.collar j).dug (G.collar j).beE
theorem bY4.q9T (G : bY4 D L d)
    (j : Fin 2) : Disjoint (old.pieces (if j = 0 then i else old.mate i)) Q2 := by
  apply disjoint_left.mpr
  intro x hx hq
  obtain ⟨p, _, rfl⟩ := (G.fvJ j).symm.subset hx
  exact disjoint_left.mp sphere_disjoint_ball.symm
    (G.dhe j ((G.collar j).chart p).property) hq
theorem bY4.abkA (G : bY4 D L d)
    (hd : 0 < d) (j : Fin 2)
    (aF5 : closure (G.collar j.rev).outer.inside ⊆ (G.collar j).inner.inside) :
    let K := closure (G.collar j.rev).inner.inside ∪ (D2 \ (G.collar j).outer.inside)
    (∀ k, old.pieces k ⊆ K ∨ Disjoint (old.pieces k) K) ∧
      Disjoint (old.pieces (if j = 0 then i else old.mate i) ∪
        old.pieces (if j.rev = 0 then i else old.mate i)) K ∧
      ¬ old.pieces (if j = 0 then i else old.mate i) ⊆ K ∧
      ¬ old.pieces (if j.rev = 0 then i else old.mate i) ⊆ K ∧
      Disjoint (K ∩ aac f D2)
        (closure (G.collar j).outer.inside \ (G.collar j.rev).inner.inside) := by
  obtain ⟨hs₀, hb₀, ha₀⟩ := G.kkS hd j
  obtain ⟨hs₁, hb₁, ha₁⟩ := G.kkS hd j.rev
  exact old.abkD _ _
    (G.collar j).outer (G.collar j).inner
    (G.collar j.rev).outer (G.collar j.rev).inner
    (G.collar j).aN9 (G.collar j).aOa
    (G.collar j).aGu (G.collar j).aGv
    (G.collar j.rev).aGu (G.collar j.rev).aGv
    (G.collar j).nested (G.collar j.rev).nested aF5 hs₀ hs₁ ha₀ ha₁ hb₀ hb₁
theorem bY4.abkb (G : bY4 D L d)
    (hd : 0 < d)
    (hdis : Disjoint (closure (G.collar 0).outer.inside)
      (closure (G.collar 1).outer.inside)) :
    let K := (closure (G.collar 0).inner.inside ∪ closure (G.collar 1).inner.inside) ∪
      (D2 \ ((G.collar 0).outer.inside ∪ (G.collar 1).outer.inside))
    (∀ k, old.pieces k ⊆ K ∨ Disjoint (old.pieces k) K) ∧
      (∀ k, k ≠ i → k ≠ old.mate i → old.pieces k ⊆ K) ∧
      Disjoint (old.pieces i ∪ old.pieces (old.mate i)) K ∧
      ¬ old.pieces i ⊆ K ∧ ¬ old.pieces (old.mate i) ⊆ K ∧
      Disjoint (K ∩ aac f D2)
        ((closure (G.collar 0).outer.inside \ (G.collar 0).inner.inside) ∪
          (closure (G.collar 1).outer.inside \ (G.collar 1).inner.inside)) := by
  obtain ⟨hs₀, hb₀, ha₀⟩ := G.kkS hd 0
  obtain ⟨hs₁, hb₁, ha₁⟩ := G.kkS hd 1
  simpa only [ite_true, ite_false, Fin.isValue, zero_ne_one, one_ne_zero] using
    old.abkE i (old.mate i)
      (G.collar 0).outer (G.collar 0).inner
      (G.collar 1).outer (G.collar 1).inner
      (G.collar 0).aN9 (G.collar 0).aOa
      (G.collar 0).aGu (G.collar 0).aGv
      (G.collar 1).aN9 (G.collar 1).aOa
      (G.collar 1).aGu (G.collar 1).aGv
      (G.collar 0).nested (G.collar 1).nested hdis hs₀ hs₁ ha₀ ha₁ hb₀ hb₁
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.ax3
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] (J : ax3 E)
theorem q6k
    (mu : Fin 2 → E → ℝ) (hcont : ∀ j, Qi (mu j) J.disk)
    (hzero : ∀ j z, z ∈ J.disk → (J.coordinate j z = 0 ↔ mu j z = 0))
    (eta : Fin 2 → Bool)
    (jh : ∀ j, if eta j then
      mu j (J.endpoint j.rev false) < 0 ∧ 0 < mu j (J.endpoint j.rev true)
      else 0 < mu j (J.endpoint j.rev false) ∧ mu j (J.endpoint j.rev true) < 0)
    (j : Fin 2) (b : Bool) (z : E) (hz : z ∈ J.disk) :
    side b (J.coordinate j z) ↔ side (if eta j then b else !b) (mu j z) := by
  have kF (j : Fin 2) (b : Bool) :
      MapsTo (mu j) (J.disk ∩ {z | side b (J.coordinate j z)})
        {y | side (if eta j then b else !b) y} := by
    have hd := J.cL0 j b
    have fq : (J.disk ∩ {z | side b (J.coordinate j z)}) ∩ {z | mu j z = 0} ⊆
        (J.rim ∩ {z | side b (J.coordinate j z)}) ∪ J.axis j :=
      fun z hz => Or.inr ⟨hz.1.1, (hzero j z hz.1.1).mpr hz.2⟩
    have hw : J.endpoint j.rev b ∈ J.disk ∩ {z | side b (J.coordinate j z)} := by
      refine ⟨J.cV1.1 (J.gav j.rev b), ?_⟩
      change side b (J.coordinate j (J.endpoint j.rev b))
      simpa only [Fin.rev_rev] using
        J.gaw j.rev b _ (right_mem_segment ℝ _ _)
    have hi := jh j
    cases he : eta j <;> cases b
    · change MapsTo (mu j) _ (Ici 0)
      exact hd.eDH (mu j) ((hcont j).mono inter_subset_left)
        fq ⟨J.endpoint j.rev false, hw, (show 0 < mu j (J.endpoint j.rev false) ∧
          mu j (J.endpoint j.rev true) < 0 from by simpa [he] using hi).1⟩
    · change MapsTo (mu j) _ (Iic 0)
      exact hd.eiE (mu j) ((hcont j).mono inter_subset_left)
        fq ⟨J.endpoint j.rev true, hw, (show 0 < mu j (J.endpoint j.rev false) ∧
          mu j (J.endpoint j.rev true) < 0 from by simpa [he] using hi).2⟩
    · change MapsTo (mu j) _ (Iic 0)
      exact hd.eiE (mu j) ((hcont j).mono inter_subset_left)
        fq ⟨J.endpoint j.rev false, hw, (show mu j (J.endpoint j.rev false) < 0 ∧
          0 < mu j (J.endpoint j.rev true) from by simpa [he] using hi).1⟩
    · change MapsTo (mu j) _ (Ici 0)
      exact hd.eDH (mu j) ((hcont j).mono inter_subset_left)
        fq ⟨J.endpoint j.rev true, hw, (show mu j (J.endpoint j.rev false) < 0 ∧
          0 < mu j (J.endpoint j.rev true) from by simpa [he] using hi).2⟩
  refine ⟨fun h => kF j b ⟨hz, h⟩, ?_⟩
  intro h
  by_cases hs : side b (J.coordinate j z)
  · exact hs
  have ho : side (!b) (J.coordinate j z) := by
    cases b <;> exact le_of_lt (lt_of_not_ge hs)
  have hw := kF j (!b) ⟨hz, ho⟩
  have hnot : (if eta j then !b else !(!b)) = !(if eta j then b else !b) := by
    cases eta j <;> rfl
  change side (if eta j then !b else !(!b)) (mu j z) at hw
  rw [hnot] at hw
  have hboth (c : Bool) (x : ℝ) (ha : side c x) (hb : side (!c) x) : x = 0 := by
    cases c
    · exact le_antisymm ha hb
    · exact le_antisymm hb ha
  have hm := hboth (if eta j then b else !b) (mu j z) h hw
  have hc := (hzero j z hz).mpr hm
  cases b <;> simp [side, hc]
end PoincareMT.aY.dO.ax3
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
@[ext] structure anl where
  swap : Bool
  sign : Fin 2 → Bool
namespace anl
def index (a : anl) (j : Fin 2) : Fin 2 := aGw a.swap j
def refl : anl := ⟨false, fun _ ↦ true⟩
def trans (a b : anl) : anl :=
  ⟨Bool.xor a.swap b.swap, fun j ↦ aCH (b.sign (a.index j)) (a.sign j)⟩
def symm (a : anl) : anl :=
  ⟨a.swap, fun j ↦ a.sign (a.index j)⟩
def coordinate (j : Fin 2) (x : P2) : ℝ := if j = 0 then x.1 else x.2
noncomputable def linear (a : anl) : P2 ≃L[ℝ] P2 :=
  (bcX a.sign).trans
    (if a.swap then ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
      else ContinuousLinearEquiv.refl ℝ P2)
theorem ddV (a : anl) (x : P2) :
    a.linear x = if a.swap then
      ((if a.sign 1 then 1 else -1) * x.2, (if a.sign 0 then 1 else -1) * x.1)
    else ((if a.sign 0 then 1 else -1) * x.1, (if a.sign 1 then 1 else -1) * x.2) := by
  cases h : a.swap <;> simp [linear, h, egb]
@[simp] theorem q53 (a : anl) : a.linear (0, 0) = (0, 0) :=
  map_zero a.linear
theorem q9t (a : anl) (j : Fin 2) (x : P2) :
    coordinate (a.index j) (a.linear x) =
      (if a.sign j then 1 else -1) * coordinate j x := by
  cases hs : a.swap <;> fin_cases j <;>
    simp [coordinate, index, aGw, ddV, hs, Fin.rev]
theorem abjq (a : anl) (j : Fin 2) (x : P2) :
    coordinate (a.index j) (a.linear x) = 0 ↔ coordinate j x = 0 := by
  rw [q9t]
  cases a.sign j <;> simp
theorem abjr (a : anl) (j : Fin 2) (b : Bool) (x : P2) :
    ax3.side b (coordinate j x) ↔
      ax3.side (aCH (a.sign j) b)
        (coordinate (a.index j) (a.linear x)) := by
  rw [q9t]
  cases a.sign j <;> cases b <;>
    simp [ax3.side, aCH]
theorem abjs (a b : anl) (x : P2) :
    (a.trans b).linear x = b.linear (a.linear x) := by
  rcases a with ⟨abjt, q9u⟩
  rcases b with ⟨abju, q9v⟩
  cases abjt <;> cases abju <;>
    cases ha0 : q9u 0 <;> cases ha1 : q9u 1 <;>
    cases hb0 : q9v 0 <;> cases hb1 : q9v 1 <;>
    simp [ddV, trans, index, aGw, aCH,
      ha0, ha1, hb0, hb1, Fin.rev]
theorem q9w (a : anl) (x : P2) :
    a.linear (a.symm.linear x) = x := by
  rcases a with ⟨swap, sign⟩
  cases swap <;> cases h0 : sign 0 <;> cases h1 : sign 1 <;>
    simp [ddV, symm, index, aGw, h0, h1, Fin.rev]
theorem e2W (a : anl) (x : P2) :
    x ∈ oN ↔ a.linear x ∈ oN := by
  rw [bQK, bQK]
  cases hs : a.swap <;> cases h0 : a.sign 0 <;> cases h1 : a.sign 1 <;>
    simp [ddV, hs, h0, h1, add_comm]
noncomputable def diamond (a : anl) :
    oN ≃ₜ oN :=
  a.linear.toHomeomorph.subtype (a.e2W)
theorem iU5 (a b : anl) (x : oN) :
    (a.trans b).diamond x = b.diamond (a.diamond x) :=
  Subtype.ext (a.abjs b x)
theorem q9x (a : anl) (x : oN) :
    a.diamond (a.symm.diamond x) = x := Subtype.ext (a.q9w x)
theorem iTa
    {E : Type*} [Qb E] [Qc ℝ E]
    {s : Set E} {G : oN ≃ₜ s} (hG : G.f8)
    (a : anl) : a.diamond.f8 := by
  obtain ⟨f, ⟨K, hK, oD, _⟩, _⟩ := hG
  exact ⟨a.linear, ⟨K, hK, oD,
    K.wY a.linear.toContinuousLinearMap.toContinuousAffineMap⟩,
      fun _ ↦ rfl⟩
theorem q5V (a : anl) (x : oN) (i : Fin 2) :
    (a.diamond x : P2) ∈ alP (a.index i) ↔
      (x : P2) ∈ alP i := by
  rw [bBn _ (a.diamond x).property,
    bBn _ x.property]
  exact a.abjq i x
end anl
end PoincareMT.aY.dO
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
def bKf (a b c d : ℝ) : Set (ℝ × ℝ) :=
  ({0} ×ˢ Icc b d) ∪ (Icc a c ×ˢ {0})
private theorem aaPR {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    bKe a b ⊆ bKe c d := by
  unfold bKe cwG.aZg
  rw [uIcc_of_le ha, uIcc_of_le hb, uIcc_of_le (ha.trans hac),
    uIcc_of_le (hb.trans hbd)]
  exact union_subset_union (prod_mono Subset.rfl (Icc_subset_Icc le_rfl hbd))
    (prod_mono (Icc_subset_Icc le_rfl hac) Subset.rfl)
private theorem qWf {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hac : a < c) (hbd : b < d) :
    bKe c d \ (bKe a b \ {(0, b), (a, 0)}) = bKf a b c d := by
  ext p
  simp only [bKe, cwG.aZg, bKf,
    uIcc_of_le ha.le, uIcc_of_le hb.le, uIcc_of_le (ha.trans hac).le,
    uIcc_of_le (hb.trans hbd).le, mem_sdiff, mem_union, mem_prod,
    mem_singleton_iff, mem_Icc, mem_insert_iff]
  constructor
  · rintro ⟨h | h, hn⟩
    · left
      refine ⟨h.1, ?_, h.2.2⟩
      by_contra hlt
      apply hn
      refine ⟨Or.inl ⟨h.1, h.2.1, (lt_of_not_ge hlt).le⟩, ?_⟩
      simp only [Prod.ext_iff]
      rintro (he | he)
      · exact (lt_of_not_ge hlt).ne he.2
      · exact ha.ne (h.1.symm.trans he.1)
    · right
      refine ⟨⟨?_, h.1.2⟩, h.2⟩
      by_contra hlt
      apply hn
      refine ⟨Or.inr ⟨⟨h.1.1, (lt_of_not_ge hlt).le⟩, h.2⟩, ?_⟩
      simp only [Prod.ext_iff]
      rintro (he | he)
      · exact hb.ne (h.2.symm.trans he.2)
      · exact (lt_of_not_ge hlt).ne he.1
  · rintro (h | h)
    · refine ⟨Or.inl ⟨h.1, hb.le.trans h.2.1, h.2.2⟩, ?_⟩
      rintro ⟨hi | hi, hn⟩
      · apply hn
        exact Or.inl (Prod.ext h.1 (le_antisymm hi.2.2 h.2.1))
      · exact (hb.trans_le h.2.1).ne' hi.2
    · refine ⟨Or.inr ⟨⟨ha.le.trans h.1.1, h.1.2⟩, h.2⟩, ?_⟩
      rintro ⟨hi | hi, hn⟩
      · exact (ha.trans_le h.1.1).ne' hi.1
      · apply hn
        exact Or.inr (Prod.ext (le_antisymm hi.1.2 h.1.1) h.2)
theorem aaPS
    {a b c d : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hd : d ∈ Ioo (0 : ℝ) 1)
    {W Z : Set (ℝ × ℝ)} (hW : c8 ℝ W {(0, b), (a, 0)})
    (hZ : c8 ℝ Z {(0, d), (c, 0)})
    (bNl : W \ {(0, b), (a, 0)} ⊆ base \ frontier base)
    (ci0 : Z \ {(0, d), (c, 0)} ⊆ base \ frontier base)
    (hdis : Disjoint W Z) (hac : a < c) :
    ∃ A M D V : Set (ℝ × ℝ),
      c8 (ℝ × ℝ) A (bKe a b ∪ W) ∧
      c8 (ℝ × ℝ) M (W ∪ (Z ∪ bKf a b c d)) ∧
      c8 (ℝ × ℝ) D (Z ∪ V) ∧
      (A ∪ M) ∪ D = base ∧ A ∩ M = W ∧ M ∩ D = Z ∧ Disjoint A D ∧
      A ∩ frontier base = bKe a b ∧
      M ∩ frontier base = bKf a b c d ∧ D ∩ frontier base = V := by
  have hbd := (qWg ha hb hc hd hW hZ
    bNl ci0 hdis).2.2.mp hac
  obtain ⟨C, D, V, hV, hUV, gST, hC, hD, hCD, f7G, hCB, hDB, _, _⟩ :=
    qWc hc hd hZ ci0
  have hUsub := aaPR ha.1.le hb.1.le hac.le hbd.le
  have hWC : W ⊆ C := by
    have cUa : W ⊆ base := by
      intro x hx
      by_cases he : x ∈ ({(0, b), (a, 0)} : Set (ℝ × ℝ))
      · exact bNf.1
          (eCp ha hb ((f7B ha.1 hb.1).1 he))
      · exact (bNl ⟨hx, he⟩).1
    rcases dO.bUP hW.isConnected.isPreconnected
        hC.isCompact.isClosed hD.isCompact.isClosed (cUa.trans hCD.symm.subset)
        f7G hdis with hWC | hWD
    · exact hWC
    · have hxW : ((0 : ℝ), b) ∈ W := hW.1 (by simp)
      have hxC : ((0 : ℝ), b) ∈ C :=
        hC.1 (Or.inl (hUsub ((f7B ha.1 hb.1).1 (by simp))))
      exact False.elim (disjoint_left.mp hdis hxW (f7G.subset ⟨hxC, hWD hxW⟩))
  have hab : ((0 : ℝ), b) ≠ (a, 0) := by
    intro he
    exact ha.1.ne (congrArg Prod.fst he)
  obtain ⟨T, hT, hUT, mLN⟩ := hC.bG2
    (f7B ha.1 hb.1) (hUsub.trans subset_union_left) hab
  have hZU : Disjoint Z (bKe a b) := by
    apply disjoint_left.mpr
    intro x hxZ hxU
    have hxB := eCp ha hb hxU
    have arW : x ∈ ({(0, d), (c, 0)} : Set (ℝ × ℝ)) := by
      by_contra hn
      exact (ci0 ⟨hxZ, hn⟩).2 hxB
    rcases arW with rfl | he
    · rcases hxU with hi | hi
      · exact (not_le_of_gt hbd) ((uIcc_of_le hb.1.le ▸ hi.2).2)
      · exact hd.1.ne' hi.2
    · have he' : x = (c, 0) := mem_singleton_iff.mp he
      subst x
      rcases hxU with hi | hi
      · exact hc.1.ne' hi.1
      · exact (not_le_of_gt hac) ((uIcc_of_le ha.1.le ▸ hi.1).2)
  have hTeq : T = Z ∪ bKf a b c d := by
    have hdiff : T = (bKe c d ∪ Z) \ (bKe a b \ {(0, b), (a, 0)}) := by
      ext x
      constructor
      · intro hx
        refine ⟨hUT.subset (Or.inr hx), ?_⟩
        exact fun hn => hn.2 (mLN.subset ⟨hn.1, hx⟩)
      · rintro ⟨hx, hn⟩
        rcases hUT.symm.subset hx with hxU | hxT
        · have he : x ∈ ({(0, b), (a, 0)} : Set (ℝ × ℝ)) :=
            Classical.byContradiction (fun he => hn ⟨hxU, he⟩)
          exact hT.1 he
        · exact hxT
    rw [hdiff, union_sdiff_distrib, qWf ha.1 hb.1 hac hbd]
    have hZd : Z \ (bKe a b \ {(0, b), (a, 0)}) = Z := by
      apply Subset.antisymm sdiff_subset
      exact fun x hx => ⟨hx, fun hn => disjoint_left.mp hZU hx hn.1⟩
    rw [hZd, union_comm]
  have e1I : W \ {(0, b), (a, 0)} ⊆ C \ (bKe c d ∪ Z) := by
    intro x hx
    refine ⟨hWC hx.1, ?_⟩
    rintro (hxU | hxZ)
    · exact (bNl hx).2 (eCp hc hd hxU)
    · exact disjoint_left.mp hdis hx.1 hxZ
  obtain ⟨A, M, hA, hM, hAM, hAiM, hAq, hMq⟩ :=
    hC.ciP (f7B ha.1 hb.1) hT hW hab
      mLN.subset hUT e1I
  have hAC : A ⊆ C := subset_union_left.trans hAM.subset
  have hMC : M ⊆ C := subset_union_right.trans hAM.subset
  have hZM : Z ⊆ M := by
    intro x hx
    exact hM.1 (Or.inr (hTeq.symm.subset (Or.inl hx)))
  have hAD : Disjoint A D := by
    apply disjoint_left.mpr
    intro x hxA hxD
    have hxZ := f7G.subset ⟨hAC hxA, hxD⟩
    exact disjoint_left.mp hZU hxZ (hAq.subset ⟨hxA, Or.inr hxZ⟩)
  have hMD : M ∩ D = Z := by
    apply Subset.antisymm
    · exact fun x hx => f7G.subset ⟨hMC hx.1, hx.2⟩
    · exact fun x hx => ⟨hZM hx, (f7G.symm.subset hx).2⟩
  have hAB : A ∩ frontier base = bKe a b := by
    apply Subset.antisymm
    · intro x hx
      exact hAq.subset ⟨hx.1, Or.inl (hCB.subset ⟨hAC hx.1, hx.2⟩)⟩
    · exact fun x hx => ⟨hA.1 (Or.inl hx), eCp ha hb hx⟩
  have hMB : M ∩ frontier base = bKf a b c d := by
    have h1Q : M ∩ frontier base = T ∩ bKe c d := by
      ext x
      constructor
      · intro hx
        have hxU := hCB.subset ⟨hMC hx.1, hx.2⟩
        exact ⟨hMq.subset ⟨hx.1, Or.inl hxU⟩, hxU⟩
      · intro hx
        exact ⟨hM.1 (Or.inr hx.1), eCp hc hd hx.2⟩
    rw [h1Q]
    have hdiff : T ∩ bKe c d = bKe c d \ (bKe a b \ {(0, b), (a, 0)}) := by
      ext x
      constructor
      · rintro ⟨hxT, hxU⟩
        exact ⟨hxU, fun hn => hn.2 (mLN.subset ⟨hn.1, hxT⟩)⟩
      · rintro ⟨hxU, hn⟩
        refine ⟨?_, hxU⟩
        rcases hUT.symm.subset (Or.inl hxU) with hi | ht
        · exact hT.1 (Classical.byContradiction (fun he => hn ⟨hi, he⟩))
        · exact ht
    rw [hdiff, qWf ha.1 hb.1 hac hbd]
  exact ⟨A, M, D, V, hA, hTeq ▸ hM, hD, by rw [hAM, hCD], hAiM, hMD,
    hAD, hAB, hMB, hDB⟩
end PoincareMT.aY.bc0
end
section
open Set Geometry
namespace PoincareMT.aY
theorem qWj
    {E V κ : Type*} [Qb E] [Qc ℝ E]
    [Qb V] [Qc ℝ V]
    [FiniteDimensional ℝ E] [Finite κ] {S Q T : Set E} (B R : κ → Set E)
    (hB : ∀ k, c8 V (B k) (R k))
    (hR : ∀ k, R k = B k ∩ (Q ∪ T))
    (hcover : (⋃ k, B k) = S)
    (hinter : Pairwise fun k l => B k ∩ B l ⊆ T) :
    Nonempty (κ ≃ ConnectedComponents (S \ T : Set E)) ∧
      (∀ k x, x ∈ B k \ T → connectedComponentIn (S \ T) x = B k \ T) ∧
      (∀ k, closure (B k \ T) = B k) := by
  classical
  have hconn (k : κ) : IsConnected (B k \ T) := by
    have h := (hB k).qWk
      (show B k ∩ T ⊆ R k from fun x hx => (hR k).symm.subset ⟨hx.1, Or.inr hx.2⟩)
    have he : B k \ (B k ∩ T) = B k \ T := by ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
    rwa [he] at h
  have hclosure (k : κ) : closure (B k \ T) = B k := by
    have h := (hB k).kfP
      (show B k ∩ T ⊆ R k from fun x hx => (hR k).symm.subset ⟨hx.1, Or.inr hx.2⟩)
    have he : B k \ (B k ∩ T) = B k \ T := by ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
    rwa [he] at h
  have hsub (k : κ) : B k \ T ⊆ S \ T :=
    fun x hx => ⟨hcover.subset (mem_iUnion.mpr ⟨k, hx.1⟩), hx.2⟩
  have hcomp (k : κ) (x : E) (hx : x ∈ B k \ T) :
      connectedComponentIn (S \ T) x = B k \ T := by
    have cIG := mem_connectedComponentIn (hsub k hx)
    obtain ⟨l, hl, _⟩ := fuf B
      (fun l => (hB l).isCompact.isClosed) hcover hinter
      (isConnected_connectedComponentIn_iff.mpr (hsub k hx))
      ((connectedComponentIn_subset _ _).trans sdiff_subset)
      (disjoint_left.mpr (fun y hy hyT => (connectedComponentIn_subset _ _ hy).2 hyT))
    have hlk : l = k := by
      by_contra hn
      exact hx.2 (hinter hn ⟨hl cIG, hx.1⟩)
    subst l
    apply Subset.antisymm
    · exact fun y hy => ⟨hl hy, (connectedComponentIn_subset _ _ hy).2⟩
    · exact (hconn k).isPreconnected.subset_connectedComponentIn hx (hsub k)
  choose x hx using fun k => (hconn k).nonempty
  let point (k : κ) : (S \ T : Set E) := ⟨x k, hsub k (hx k)⟩
  let f : κ → ConnectedComponents (S \ T : Set E) := fun k => ConnectedComponents.mk (point k)
  have hcoe (x y : (S \ T : Set E)) : ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      (x : E) ∈ connectedComponentIn (S \ T) y := by
    rw [ConnectedComponents.coe_eq_coe', connectedComponentIn_eq_image y.property]
    constructor
    · exact fun h => mem_image_of_mem Subtype.val h
    · rintro ⟨z, hz, he⟩
      have hzx : z = x := Subtype.ext he
      rwa [hzx] at hz
  have hfinj : Function.Injective f := by
    intro k l he
    have hm := (hcoe (point k) (point l)).mp he
    have hm' : x k ∈ B l \ T := (hcomp l (x l) (hx l)).subset hm
    by_contra hn
    exact (hx k).2 (hinter hn ⟨(hx k).1, hm'.1⟩)
  have hfsurj : Function.Surjective f := by
    intro z
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe z
    obtain ⟨k, hyk⟩ := mem_iUnion.mp (hcover.symm.subset y.property.1)
    refine ⟨k, (hcoe (point k) y).mpr ?_⟩
    exact (hcomp k y ⟨hyk, y.property.2⟩).symm.subset (hx k)
  exact ⟨⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩⟩, hcomp, hclosure⟩
theorem aaP4
    {E ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι] {S Q : Set E}
    (hS : c8 (ℝ × ℝ) S Q)
    (D : ι → Set E) (p q : ι → E)
    (hD : ∀ i, c8 ℝ (D i) {p i, q i})
    (hpq : ∀ i, p i ≠ q i) (hsub : ∀ i, D i ⊆ S)
    (lW : ∀ i, ({p i, q i} : Set E) = D i ∩ Q)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) :
    Finite (ConnectedComponents (S \ ⋃ i, D i : Set E)) ∧
      Nat.card (ConnectedComponents (S \ ⋃ i, D i : Set E)) = Nat.card ι + 1 ∧
      ∀ x ∈ S \ ⋃ i, D i,
        c8 (ℝ × ℝ) (closure (connectedComponentIn (S \ ⋃ i, D i) x))
          (closure (connectedComponentIn (S \ ⋃ i, D i) x) ∩ (Q ∪ ⋃ i, D i)) := by
  obtain ⟨κ, hκ, B, R, hcard, hB, hR, hcover, hinter⟩ :=
    aaP3 hS D p q hD hpq hsub lW hdis
  let : Finite κ := hκ
  obtain ⟨⟨e⟩, hcomp, hclosure⟩ := qWj B R hB hR hcover hinter
  refine ⟨Finite.of_equiv κ e, (Nat.card_congr e).symm.trans hcard, ?_⟩
  intro x hx
  obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcover.symm.subset hx.1)
  rw [hcomp k x ⟨hxk, hx.2⟩, hclosure k, ← hR k]
  exact hB k
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem qOr
    {E X ι κ : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qh E] [Qe X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target)
    (ccT : Q.symm '' G.space = (⋃ i, S i) ∩
      (g '' convexHull ℝ (s : Set E)))
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (bbo : ∀ w ∈ G.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
      ∀ V : Set V3, IsOpen V → w ∈ V →
        ∃ B : Qa V3 C3,
          w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source,
            x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0)
    (C : G.lJ.pZ.ConnectedComponent)
    {n : ℕ} (L : Polygon V3 (n + 3))
    (hL : L.vH) (hLi : Function.Injective L)
    (hLC : L.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)))
    (cLL : L.boundary ℝ ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))))
    (i : κ) {m : ℕ} (R : Polygon V3 (m + 3))
    (hR : R.vH) (hRi : Function.Injective R)
    {d : Set V3} (hd : c8 P2 d (R.boundary ℝ))
    (hdS : d ⊆ sphere (0 : V3) 1)
    (aNN : (sS i).map '' R.boundary ℝ = Q.symm '' L.boundary ℝ)
    {O : Set X} (hO : IsOpen O) (hrO : Q.symm '' L.boundary ℝ ⊆ O) :
    ∃ (H : V3 →ᴬ[ℝ] ℝ) (l : ℕ) (sigma : C3 → V3),
      H.linear ≠ 0 ∧
      (∀ x, H x = 0 ↔ x ∈ affineSpan ℝ (A '' (s : Set E))) ∧
      fF sigma (oN ×ˢ Icc (0 : ℝ) (l + 3)) ∧
      MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (l + 3))
        (Q.target ∩ Q.symm ⁻¹' O) ∧
      L.boundary ℝ ⊆ interior (sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3))) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (x : C3).1 ∈ alP 0) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        Q.symm (sigma x) ∈ ⋃ j, S j ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        Q.symm (sigma x) ∈ S i ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x ∈ L.boundary ℝ ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ => sigma ((0, 0), t)) '' Icc (0 : ℝ) (l + 3) = L.boundary ℝ ∧
      (∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x = sigma y ↔ (x : C3).1 = (y : C3).1 ∧
          ((x : C3).2 = (y : C3).2 ∨
            ((x : C3).2 = 0 ∧ (y : C3).2 = l + 3) ∨
            ((y : C3).2 = 0 ∧ (x : C3).2 = l + 3))) ∧
      (∀ j, j ≠ i → Disjoint
        (Q.symm '' (sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3)))) (S j)) ∧
      (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
        H (sigma x) = 0 ↔ x.1.1 = 0) ∧
      (((∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          0 < x.1.1 → 0 < H (sigma x)) ∧
        (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          x.1.1 < 0 → H (sigma x) < 0)) ∨
       ((∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          0 < x.1.1 → H (sigma x) < 0) ∧
        (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          x.1.1 < 0 → 0 < H (sigma x)))) := by
  obtain ⟨H, U, hH, adH, hU, hTU, hzero⟩ :=
    aaql K g hgi hs hs3 Q A hmap hA
  have hTQ : convexHull ℝ (A '' (s : Set E)) ⊆ Q.target := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := (A.toAffineMap.image_convexHull (s : Set E)).symm.subset hx
    change A u ∈ Q.target
    rw [← hA hu]
    exact Q.map_source (hmap hu)
  have hLQ := cLL.trans (intrinsicInterior_subset.trans hTQ)
  let O' := O ∩ (Q.source ∩ Q ⁻¹' U)
  have hO' : IsOpen O' := hO.inter (Q.isOpen_inter_preimage hU)
  have hrO' : Q.symm '' L.boundary ℝ ⊆ O' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hrO ⟨x, hx, rfl⟩, Q.map_target (hLQ hx), ?_⟩
    change Q (Q.symm x) ∈ U
    rw [Q.right_inv (hLQ hx)]
    exact hTU (cLL hx)
  obtain ⟨l, sigma, aUT, bpw, hInt, dgf, a4l, dte, aIK,
      a5l, bYF, cDT⟩ :=
    aauM S sS hdis K g hgi hs hs3 Q hQ A
      hmap hA G hG hGT ccT hdim hinterior ayC bbo C L hL hLi
      hLC cLL i R hR hRi hd hdS aNN hO' hrO'
  have aauN : MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (l + 3)) U := by
    intro x hx
    have h := (bpw hx).2.2.2
    change Q (Q.symm (sigma x)) ∈ U at h
    rwa [Q.right_inv (bpw hx).1] at h
  have qPf : ∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
      H (sigma x) = 0 ↔ x.1.1 = 0 := by
    intro x hx
    exact (hzero _ (aauN hx)).trans
      ((dgf ⟨x, hx⟩).trans (by
        simpa using bBn x.1 hx.1 (0 : Fin 2)))
  have ha : ((0, 0), (0 : ℝ)) ∈ oN ×ˢ Icc (0 : ℝ) (l + 3) :=
    ⟨(bQK _).mpr (by norm_num), le_rfl, by positivity⟩
  have aauO : sigma ((0, 0), 0) ∈
      interior (sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3))) :=
    hInt (a5l.subset ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩)
  refine ⟨H, l, sigma, hH, adH, aUT, ?_, hInt, dgf, a4l,
    dte, aIK, a5l, bYF, cDT, qPf, ?_⟩
  · exact fun x hx => ⟨(bpw hx).1, (bpw hx).2.1⟩
  · exact qNl (by positivity) sigma aUT.continuousOn
      H hH qPf aauO
end PoincareMT.aY
end
section
universe u v
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qWD
    {E : Type u} {X : Type v} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qh E] [Qe X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    {S : Set X} (kO : Disjoint S (g '' K.vertices))
    (arx : ∀ s, a4S (Q s) S g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4) :
    ∃ (γ : Type u) (_ : Finite γ) (n : γ → ℕ) (P : ∀ i, Polygon E (n i + 3)),
      (∀ i, Function.Injective (P i) ∧ (P i).vH ∧
        (P i).boundary ℝ ⊆ intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) ∧
      Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)) ∧
      Pairwise (fun i j => Disjoint (g '' (P i).boundary ℝ) (g '' (P j).boundary ℝ)) ∧
      (⋃ i, g '' (P i).boundary ℝ) =
        S ∩ (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) := by
  classical
  obtain ⟨G, hG, hdim, hsub, aar, _, hdegree⟩ :=
    aaQz K hK g hgi Q A hmap hA kO arx ht ht4
  let : Finite G.vertices := (G.asy hG).to_subtype
  have o7 := G.fsP hdim
    (fun p => Set.nonempty_of_ncard_ne_zero (by rw [hdegree p]; omega))
  obtain ⟨n, P, hP, hunion, hdis⟩ :=
    G.lJ.pZ.f6X
      ((↑) : G.vertices → E) hdegree Subtype.val_injective
      (fun {_ _ _ _} hvw hab => G.ftf hvw hab)
  have qWE : (⋃ i, (P i).boundary ℝ) = G.space := hunion.symm.trans o7
  have hPi (i) : (P i).boundary ℝ ⊆ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) :=
    ((subset_iUnion (fun j => (P j).boundary ℝ) i).trans qWE.subset).trans hsub
  have oD : intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ⊆ K.space :=
    (intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed).trans
      (K.convexHull_subset_space ht)
  refine ⟨_, inferInstance, n, P, fun i => ⟨(hP i).1, (hP i).2.1, hPi i⟩,
    hdis, ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    have he : y = z := hgi (oD (hPi i hy)) (oD (hPi j hz)) (hyx.trans hzx.symm)
    exact disjoint_left.mp (hdis hij) hy (he.symm ▸ hz)
  · rw [← image_iUnion, qWE, aar]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem qXk
    {E X : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qh E] [Qe X] [T2Space X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X)
    (hgc : Qi g K.space) (hgi : InjOn g K.space)
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (s : K.acf 3) (hst : s.1 ⊆ t) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s.1 : Set E))) :
    ∃ W : Set X, IsOpen W ∧ g x ∈ W ∧
      ∀ y ∈ W, y ∈ g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ↔
        y ∈ g '' convexHull ℝ (s.1 : Set E) := by
  classical
  let F := {u : K.acf 3 // u.1 ⊆ t}
  let := K.bwK hK 3
  have c4U (u : F) : convexHull ℝ (u.1.1 : Set E) ⊆
      intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) := by
    apply (K.indep ht).bGV
    exact Finset.ssubset_iff_subset_ne.mpr ⟨u.2, fun heq => by
      have h := congrArg Finset.card heq
      rw [u.1.2.2,ht4] at h
      omega⟩
  have hcover : intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) =
      ⋃ u : F, convexHull ℝ (u.1.1 : Set E) := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨v,hv,hzv⟩ := ((K.indep ht).bYE
        (K.nonempty_of_mem_faces ht) z).mp hz
      have hc : (t.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv,ht4]
      have n8 := K.down_closed ht (Finset.erase_subset v t)
        (Finset.card_pos.mp (show 0 < (t.erase v).card by omega))
      exact mem_iUnion.mpr ⟨⟨⟨t.erase v,n8,hc⟩,Finset.erase_subset v t⟩,hzv⟩
    · exact iUnion_subset c4U
  have hxnot (u : F) (hu : u.1 ≠ s) : x ∉ convexHull ℝ (u.1.1 : Set E) := by
    intro hxu
    have hxs := intrinsicInterior_subset hx
    have hinter := K.inter_subset_convexHull s.2.1 u.1.2.1 ⟨hxs,hxu⟩
    have kZ : s.1 ∩ u.1.1 ⊂ s.1 := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.inter_subset_left,?_⟩
      intro h
      have hsub : s.1 ⊆ u.1.1 := by rw [←h]; exact Finset.inter_subset_right
      have heq : s.1 = u.1.1 := Finset.eq_of_subset_of_card_le hsub
        (by rw [s.2.2,u.1.2.2])
      exact hu (Subtype.ext heq.symm)
    have hxf := (K.indep s.2.1).bGV kZ
      (by simpa only [Finset.coe_inter] using hinter)
    rw [←intrinsicClosure_sdiff_intrinsicInterior] at hxf
    exact hxf.2 hx
  let bad := ⋃ u : {u : F // u.1 ≠ s}, g '' convexHull ℝ (u.1.1.1 : Set E)
  have hbad : IsClosed bad := isClosed_iUnion_of_finite fun u =>
    ((u.1.1.1.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (hgc.mono (K.convexHull_subset_space u.1.1.2.1))).isClosed
  refine ⟨badᶜ,hbad.isOpen_compl,?_,?_⟩
  · intro h
    obtain ⟨u,z,hz,hzg⟩ := mem_iUnion.mp h
    have heq := hgi (K.convexHull_subset_space u.1.1.2.1 hz)
      (K.convexHull_subset_space s.2.1 (intrinsicInterior_subset hx)) hzg
    exact hxnot u.1 u.2 (heq ▸ hz)
  · intro y hy
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨u,hzu⟩ := mem_iUnion.mp (hcover.subset hz)
      by_cases hus : u.1 = s
      · exact ⟨z,by simpa only [hus] using hzu,rfl⟩
      · exact False.elim (hy (mem_iUnion.mpr ⟨⟨u,hus⟩,z,hzu,rfl⟩))
    · intro h
      exact image_mono (c4U ⟨s,hst⟩) h
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qe X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  {T : aoJ e R j}
theorem d0l.f7X (P : d0l T)
    (p : (T.marked 2).vertices) : Nonempty (kpE P p) := by
  classical
  let E := T.index → ℝ × V3
  let q := T.ak6 {(p : E)} ∩ (T.marked 2).space
  let Q := T.ak6 {(p : E)}
  let A := T.apH {(p : E)} ∩ (T.marked 1).space
  let J := {s : Finset E // s ∈ (T.marked 2).faces ∧ 2 ≤ s.card ∧ (p : E) ∈ s}
  have f7Y : {s : Finset E | s ∈ (T.marked 2).faces ∧ 2 ≤ s.card ∧ (p : E) ∈ s}.Finite :=
    (T.aDd 2).subset (fun _ hs => hs.1)
  let : Finite J := f7Y.to_subtype
  let K := J ⊕ PLift ((p : E) ∈ (T.marked 1).space)
  let G : ((p : E) ∈ (T.marked 1).space) → rp5 P p :=
    fun hp => Classical.choice (P.iWF p hp)
  let S : K → Set E := fun i => match i with
    | .inl s => T.apH s
    | .inr _ => A
  let f : K → E × ℝ → E := fun i => match i with
    | .inl s => P.map s
    | .inr h => (G h.down).map
  have hqB : q ⊆ T.apH {(p : E)} := (T.duV p).1
  have hAQ : A ⊆ q := by
    change A ⊆ T.ak6 {(p : E)} ∩ (T.marked 2).space
    rw [T.cWy]
    exact subset_union_right
  have hstrict (s : J) : {(p : E)} ⊂ (s : Finset E) := by
    apply (Finset.singleton_subset_iff.mpr s.property.2.2).ssubset_of_ne
    intro he
    have hc := s.property.2.1
    rw [← he, Finset.card_singleton] at hc
    omega
  have htarget (s : J) : T.ad3 s ⊆ Q :=
    T.eiS p.property (hstrict s)
  have hSq (i : K) : S i ⊆ q := by
    rcases i with s | h
    · exact fun _ hx => ⟨htarget s hx.1, hx.2⟩
    · exact hAQ
  have ezR {x : E} (hxN : x ∈ (T.aiQ p).space)
      (hxF : x ∈ (T.marked 1).space) : (p : E) ∈ (T.marked 1).space :=
    T.m1t p hxN hxF
  have hcover : (⋃ i : K, S i) = q := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hSq i hi
    · intro x hx
      rw [show q = T.ak6 {(p : E)} ∩ (T.marked 2).space from rfl,
        T.iXd] at hx
      rcases hx with hx | hx
      · simp only [mem_iUnion] at hx
        obtain ⟨s, hs, hc, hp, hx⟩ := hx
        exact mem_iUnion.mpr ⟨Sum.inl ⟨s, hs, by omega, hp⟩, hx⟩
      · have hp := ezR ((T.cpR p).subset hx.1).1 hx.2
        exact mem_iUnion.mpr ⟨Sum.inr ⟨hp⟩, hx⟩
  have bNq : (⋃ i : K, S i ×ˢ I) = q ×ˢ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hcover.subset (mem_iUnion.mpr ⟨i, hi.1⟩), hi.2⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hx.1)
      exact mem_iUnion.mpr ⟨i, hi, hx.2⟩
  have iXe (s : J) {x : E} (hx : x ∈ T.apH s)
      (hxF : x ∈ (T.marked 1).space) :
      (s : Finset E) ∈ (T.marked 1).faces ∧ (s : Finset E).card = 2 ∧
        x = (s : Finset E).centroid ℝ id := by
    have hsF : (s : Finset E) ∈ (T.marked 1).faces := by
      by_contra hn
      exact (T.iW3 s.property.1 hn).subset ⟨hx, hxF⟩
    have hle := T.cE2 s.property.1
    have hlo := s.property.2.1
    have hne : (s : Finset E).card ≠ 3 :=
      fun hc => T.ei5 s.property.1 hc hsF
    have hc : (s : Finset E).card = 2 := by omega
    exact ⟨hsF, hc, (T.duT s.property.1 hc hsF).subset ⟨hx, hxF⟩⟩
  have eiT (s : J) (h : PLift ((p : E) ∈ (T.marked 1).space))
      (x : E × ℝ) (hx : x ∈ S (.inl s) ×ˢ I) (hy : x ∈ S (.inr h) ×ˢ I) :
      f (.inl s) x = f (.inr h) x := by
    obtain ⟨hsF, hc, hcenter⟩ := iXe s hx.1 hy.1.2
    have he : x = ((s : Finset E).centroid ℝ id, x.2) := Prod.ext hcenter rfl
    change P.map s x = (G h.down).map x
    rw [he]
    exact ((G h.down).dYB s s.property.1 hsF s.property.2.2 hc x.2 hx.2).symm
  have hagree (i j : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) (hy : x ∈ S j ×ˢ I) :
      f i x = f j x := by
    rcases i with s | h <;> rcases j with t | k
    · exact P.agrees s s.property.1 s.property.2.1 t t.property.1 t.property.2.1
        x ⟨⟨hx.1, hy.1⟩, hx.2⟩
    · exact eiT s k x hx hy
    · exact (eiT t h x hy hx).symm
    · rfl
  have cV6 (i : K) : fF (f i) (S i ×ˢ I) := by
    rcases i with s | h
    · exact P.afd s s.property.1 s.property.2.1
    · exact (G h.down).afd
  have iXf (i : K) : MapsTo (f i) (S i ×ˢ I) Q := by
    rcases i with s | h
    · intro x hx
      exact htarget s ((P.image_eq s s.property.1 s.property.2.1).subset ⟨x, hx, rfl⟩)
    · intro x hx
      have hF := (G h.down).image_eq.subset ⟨x, hx, rfl⟩
      exact Or.inr hF
  have iXg (i : K) (x : E) (hx : x ∈ S i) : f i (x, 0) = x := by
    rcases i with s | h
    · exact P.central s s.property.1 s.property.2.1 x hx
    · exact (G h.down).central x hx
  have iXh (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) :
      0 ≤ T.height p (f i x) ↔ 0 ≤ x.2 := by
    rcases i with s | h
    · exact P.positive s s.property.1 s.property.2.1 p s.property.2.2 x hx
    · exact (G h.down).positive x hx
  have iXi (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) :
      T.height p (f i x) ≤ 0 ↔ x.2 ≤ 0 := by
    rcases i with s | h
    · exact P.negative s s.property.1 s.property.2.1 p s.property.2.2 x hx
    · exact (G h.down).negative x hx
  have fw1 (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) :
      f i x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space := by
    rcases i with s | h
    · exact P.proper s s.property.1 s.property.2.1 x hx
    · exact iff_of_true ((G h.down).image_eq.subset ⟨x, hx, rfl⟩).2 hx.1.2
  have fw2 (s : J) (h : PLift ((p : E) ∈ (T.marked 1).space))
      (x y : E × ℝ) (hx : x ∈ S (.inl s) ×ˢ I) (hy : y ∈ S (.inr h) ×ˢ I)
      (he : f (.inl s) x = f (.inr h) y) : x = y := by
    have hyF : f (.inr h) y ∈ (T.marked 1).space :=
      ((G h.down).image_eq.subset ⟨y, hy, rfl⟩).2
    have hxF : x.1 ∈ (T.marked 1).space := (fw1 (.inl s) x hx).mp (he.symm ▸ hyF)
    have hx' : x ∈ S (.inr h) ×ˢ I := ⟨⟨hqB (hSq (.inl s) hx.1), hxF⟩, hx.2⟩
    exact (G h.down).injective hx' hy ((eiT s h x hx hx').symm.trans he)
  have iXj (i j : K) (x y : E × ℝ)
      (hx : x ∈ S i ×ˢ I) (hy : y ∈ S j ×ˢ I) (he : f i x = f j y) : x = y := by
    rcases i with s | h <;> rcases j with t | k
    · change P.map s x = P.map t y at he
      have hy0 : P.map s x ∈ T.ad3 s :=
        (P.image_eq s s.property.1 s.property.2.1).subset ⟨x, hx, rfl⟩
      have hy1 : P.map s x ∈ T.ad3 t := he.symm ▸
        (P.image_eq t t.property.1 t.property.2.1).subset ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzx⟩ :=
        (P.cEu s s.property.1 s.property.2.1
          t t.property.1 t.property.2.1).symm.subset ⟨hy0, hy1⟩
      have bcz : z = x := P.injective s s.property.1 s.property.2.1
        ⟨hz.1.1, hz.2⟩ hx hzx
      subst z
      exact P.injective t t.property.1 t.property.2.1 ⟨hz.1.2, hz.2⟩ hy
        ((P.agrees s s.property.1 s.property.2.1 t t.property.1 t.property.2.1 x hz).symm.trans he)
    · exact fw2 s k x y hx hy he
    · exact (fw2 t h y x hy hx he.symm).symm
    · exact (G h.down).injective hx hy he
  let g : E × ℝ → E := fun x => if hx : x ∈ ⋃ i : K, S i ×ˢ I then
    f (mem_iUnion.mp hx).choose x else 0
  have hvalue (i : K) (x : E × ℝ) (hx : x ∈ S i ×ˢ I) : g x = f i x := by
    have hu : x ∈ ⋃ i : K, S i ×ˢ I := mem_iUnion.mpr ⟨i, hx⟩
    dsimp only [g]
    rw [dif_pos hu]
    exact hagree _ i x (mem_iUnion.mp hu).choose_spec hx
  have abw : fF g (q ×ˢ I) := by
    rw [← bNq]
    exact fF.iUnion fun i =>
      (cV6 i).congr (fun x hx => (hvalue i x hx).symm)
  refine ⟨{
    map := g
    afd := abw
    injective := ?_
    inside := ?_
    central := ?_
    positive := ?_
    negative := ?_
    proper := ?_
    fwX := ?_
    fwY := ?_ }⟩
  · intro x hx y hy he
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    obtain ⟨k, hk⟩ := mem_iUnion.mp (bNq.symm.subset hy)
    exact iXj i k x y hi hk
      ((hvalue i x hi).symm.trans (he.trans (hvalue k y hk)))
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue i x hi]
    exact iXf i hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    exact (hvalue i (x, 0) ⟨hi, by norm_num⟩).trans (iXg i x hi)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue i x hi]
    exact iXh i x hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue i x hi]
    exact iXi i x hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue i x hi]
    exact fw1 i x hi
  · intro s hs hc hp x hx
    exact hvalue (.inl ⟨s, hs, hc, hp⟩) x hx
  · intro x hx
    have hp := ezR hx.1 hx.2
    obtain ⟨y, hy, hyx⟩ := (G hp).image_eq.symm.subset hx
    exact ⟨y, ⟨hAQ hy.1, hy.2⟩, (hvalue (.inr ⟨hp⟩) y hy).trans hyx⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
open dO.Annuli
open Classical in
theorem ab7z
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsConnected K.space) (hLK : L ≤ K)
    (gamma : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ L.space) (kN : gamma.f8)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ L.faces then 1 else 2)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (sign : Finset E → ZMod 2)
    (hcancel : ∀ t ∈ K.faces, t.card = 3 → ∀ u ∈ K.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    (x : K.space) [IsCyclic (Qf K.space x)] :
    K.aiu = 1 := by
  have hlo := K.nbk hK hconn x
  have hhi : K.aiu ≤ 1 := by
    simpa using K.f9H
      hK hpure hconn abz (fun _ : Unit => L) (fun _ => hLK)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
      (fun _ => gamma) (fun _ => kN)
      (by intro s hs hsc; simpa using fq s hs hsc)
  have hinc := cVz L (hK.subset hLK) gamma kN
  obtain ⟨J, hJ, _, eg5, q7⟩ := kjZ
    K L hK hLK hinc.2.2.1.nonempty hinc.1
  have hpJ := iTK K L J q7 hpure hinc.2.1 hinc.2.2.1.nonempty
  have heJ := mVQ K L J q7 fq hinc.2.2.2.1
  have hlJ := kj0 K L J q7 hpure hLK
    hinc.2.1 hinc.2.2.1 abz
  obtain ⟨label, sigma, agN, oO⟩ := ab7A
    K L J hK hLK q7 abz
    (by intro s hs hsc; simpa only [if_pos hs] using fq s (hLK hs) hsc)
    number aBt sign hcancel
  obtain ⟨n, hn⟩ := J.q6X hJ hpJ
    (by intro v hv; convert! hlJ v hv) heJ
    label agN sigma (by convert! oO)
  rw [hinc.2.2.2.2, sub_zero] at eg5
  omega
open Classical in
theorem ab7B
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsConnected K.space) (hLK : L ≤ K)
    (gamma : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ L.space) (kN : gamma.f8)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ L.faces then 1 else 2)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (sign : Finset E → ZMod 2)
    (hcancel : ∀ t ∈ K.faces, t.card = 3 → ∀ u ∈ K.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    (x : K.space) [IsCyclic (Qf K.space x)] :
    c8 (ℝ × ℝ) K.space L.space := by
  exact iTG K L hK hpure abz hconn
    (ab7z K L hK hpure
      abz hconn hLK gamma kN fq number aBt sign hcancel x)
    hLK gamma kN fq
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
open dO.Annuli
open Classical in
theorem ab7J
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsConnected K.space)
    (L : Bool → SimplicialComplex ℝ E) (hLK : ∀ side, L side ≤ K)
    (gamma : ∀ side, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (L side).space)
    (kN : ∀ side, (gamma side).f8)
    (hdis : Disjoint (L false).space (L true).space)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ side, s ∈ (L side).faces then 1 else 2)
    : K.aiu ≤ 0 := by
  have aKY : Pairwise (fun i j ↦ Disjoint (L i).space (L j).space) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hij rfl).elim
  simpa using K.f9H
    hK hpure hconn abz L hLK aKY gamma kN
    (by intro s hs hsc; simpa only [Bool.exists_bool] using fq s hs hsc)
open Classical in
theorem ab7K
    {E β : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Fintype β]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (L : β → SimplicialComplex ℝ E) (hLK : ∀ i, L i ≤ K)
    (hdis : Pairwise (fun i j ↦ Disjoint (L i).space (L j).space))
    (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (L i).space)
    (kN : ∀ i, (gamma i).f8)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ i, s ∈ (L i).faces then 1 else 2)
    (x : K.space) [IsCyclic (Qf K.space x)] : Nat.card β ≤ 2 := by
  have hlo := K.nbk hK hconn x
  have hhi := K.f9H
    hK hpure hconn abz L hLK hdis gamma kN k9
  omega
open Classical in
theorem ab7L
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsConnected K.space)
    (L : Bool → SimplicialComplex ℝ E) (hLK : ∀ side, L side ≤ K)
    (gamma : ∀ side, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (L side).space)
    (kN : ∀ side, (gamma side).f8)
    (hdis : Disjoint (L false).space (L true).space)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ side, s ∈ (L side).faces then 1 else 2)
    (x : K.space) [IsCyclic (Qf K.space x)] :
    ∃ A : m9 8 1 ≃ₜ K.space, A.f8 ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = -1 ↔ (A p : E) ∈ (L false).space) ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = 1 ↔ (A p : E) ∈ (L true).space) := by
  have hzero : K.aiu = 0 := le_antisymm
    (ab7J K hK hpure abz hconn L hLK
      gamma kN hdis fq)
    (K.nbk hK hconn x)
  exact mVA K hK hpure abz hconn hzero L hLK
    gamma kN hdis fq
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Geometry AbstractSimplicialComplex
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X" => lY (Fin 0) (Fin 3) L0
local notation "Q0" => afz.trans ahg
theorem ab8m :
    Nonempty (Poincare.Topology.cMY X) := by
  let E := (Fin 0 → ℝ) × (Fin 3 → ℝ)
  let lattice := afV
  let : DiscreteTopology lattice.toAddSubgroup :=
    inferInstanceAs (DiscreteTopology afV)
  let p : E →+ X :=
    (AddMonoidHom.id (Fin 0 → ℝ)).prodMap (QuotientAddGroup.mk' lattice.toAddSubgroup)
  have hq : IsCoveringMap
      (QuotientAddGroup.mk : (Fin 3 → ℝ) → ((Fin 3 → ℝ) ⧸ lattice.toAddSubgroup)) :=
    (lattice.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap
  have hp : IsLocalHomeomorph p := hq.id_prod.isLocalHomeomorph
  have hsurj : Function.Surjective p := by
    rintro ⟨x, y⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨(x, z), rfl⟩
  let a : E ≃L[ℝ] Qd ℝ (Fin 3) :=
    (LinearEquiv.ofFinrankEq _ _ (by
      simp [E, Module.finrank_prod, finrank_euclideanSpace])).toContinuousLinearEquiv
  exact p.ro0 hp hsurj a
theorem nbq :
    Nonempty (aqA X) := by
  let : T2Space X := (Q0).isEmbedding.t2Space
  let : SecondCountableTopology X := (Q0).isEmbedding.secondCountableTopology
  obtain ⟨P⟩ := ab8m
  exact jVG P
theorem ab8n
    {ι : Type*} (e : ι → Qa X E3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz E3) :
    ∃ label : ∀ i, LocallyConstant (e i).source buv,
      ∀ i j (x : X) (hi : x ∈ (e i).source) (hj : x ∈ (e j).source),
        (label j ⟨x, hj⟩).val =
          a8o e he i j ⟨x, hi, hj⟩ * (label i ⟨x, hi⟩).val := by
  let h := Q0
  let : T2Space X := h.isEmbedding.t2Space
  let : LocallyCompactSpace X := h.isOpenEmbedding.locallyCompactSpace
  obtain ⟨O⟩ := nbq
  exact iZZ O bTC e he
theorem ab8o
    {ι : Type*} (e : ι → Qa X V3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3) :
    ∃ label : ∀ i, LocallyConstant (e i).source buv,
      ∀ i j (x : X) (hi : x ∈ (e i).source) (hj : x ∈ (e j).source),
        (label j ⟨x, hj⟩).val =
          a8o e he i j ⟨x, hi, hj⟩ * (label i ⟨x, hi⟩).val := by
  let a : V3 ≃ᴬ[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousAffineEquiv
  let q (i : ι) := (e i).transHomeomorph a.toHomeomorph
  have hq := gcZ e he a
  obtain ⟨label, agN⟩ := ab8n q hq
  refine ⟨label, ?_⟩
  intro i j x hi hj
  have h := agN i j x hi hj
  rw [iZ0 e he a i j ⟨x, hi, hj⟩] at h
  exact h
open PreAbstractSimplicialComplex.afK
theorem rtd
    {E ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qh E]
    (e : ι → Qa X V3)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K A : SimplicialComplex ℝ E) (hAK : A ≤ K) (hA : A.faces.Finite)
    (g : E → X) (N : Set X) (hg : Qi g A.space)
    (hgi : InjOn g K.space) (cW : MapsTo g A.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ D : Qa X V3,
      (∀ i, (e i).symm.trans D ∈ jz V3) ∧
      MapsTo g (K.jZ p).space D.source ∧
      (K.jZ p).n9 (D ∘ g) ∧
      (D.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ D.source, y ∈ N ↔ 0 ≤ ell (D y))) :
    ∃ (number : E → ℕ) (sign : Finset E → ZMod 2), InjOn number A.vertices ∧
      ∀ t ∈ A.faces, t.card = 3 → ∀ u ∈ A.faces, u.card = 3 → t ≠ u →
        ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
          (sign t + aqM number t s) +
            (sign u + aqM number u s) = 1 := by
  let charts := {D : Qa X V3 |
    ∀ i, (e i).symm.trans D ∈ jz V3}
  let q : charts → Qa X V3 := Subtype.val
  have hq : ∀ H D, (q H).symm.trans (q D) ∈ jz V3 :=
    fun H D => e1u e hcover lV H D H.property D.property
  obtain ⟨label, agN⟩ := ab8o q hq
  let f (H : charts) : C({z : A.space | g z ∈ H.val.source}, H.val.source) :=
    ⟨fun z => ⟨g z.val, z.property⟩,
      (hg.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun z => z.val.property)).subtype_mk _⟩
  let labels (H : charts) := LocallyConstant.comap (f H) (label H)
  obtain ⟨number, sign, hsign⟩ :=
    fvq e K A hAK hA g N hgi cW ac6
      hq labels (fun H D z hH hD => agN H D (g z) hH hD)
  exact dO.gUq A number sign hsign
theorem ab8p
    {E ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qh E]
    (e : ι → Qa X V3)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    (g : E → X) (N : Set X) (hg : e5 e g K.space)
    (hgi : InjOn g K.space) (cW : MapsTo g A.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ D : Qa X V3,
      (∀ i, (e i).symm.trans D ∈ jz V3) ∧
      MapsTo g (K.jZ p).space D.source ∧
      (K.jZ p).n9 (D ∘ g) ∧
      (D.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ D.source, y ∈ N ↔ 0 ≤ ell (D y)))
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space)
    (C : A.lJ.pZ.ConnectedComponent)
    (x : (A.abX C).space)
    [IsCyclic (Qf (A.abX C).space x)] :
    Nonempty (oG e (g '' (A.abX C).space)) := by
  classical
  let h := Q0
  let : T2Space X := h.isEmbedding.t2Space
  let J := A.abX C
  have hJ : J.faces.Finite := hK.subset ((A.aqj C).trans hAK)
  let : Fintype J.vertices := (J.asy hJ).fintype
  have hJK : J ≤ K := (A.aqj C).trans hAK
  have hJs : J.space ⊆ K.space := SimplicialComplex.zV hJK
  obtain ⟨number, sign, aBt, hcancel⟩ :=
    rtd e hcover lV K J hJK hJ g N
      (hg.continuousOn.mono hJs) hgi
      (fun _ hz => cW (SimplicialComplex.zV (A.aqj C) hz))
      ac6
  have dgF : ∀ s ∈ J.faces, ∃ t ∈ J.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, htc⟩ := A.ehs C hpure s hs
    exact ⟨t, ht, htc, hst⟩
  have m80 : ∀ p ∈ J.vertices, IsConnected (J.link p).space := by
    intro p hp
    rw [← J.aYo, A.cVQ C hp]
    exact abz p (A.aqj C hp)
  have iZ1 : ∀ s ∈ J.faces, s.card = 2 →
      {t : Finset E | t ∈ J.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
    intro s hs hsc
    rw [A.cEA C hs 3]
    exact k9 s (A.aqj C hs) hsc
  have hcount := J.ro5 hJ dgF
    (A.bD4 C).isConnected (by intro p hp; convert! m80 p hp)
    iZ1 number aBt sign (by convert! hcancel) x
  rw [SimplicialComplex.dut] at hcount
  apply iXp K A hK hAK hg hgi
    hpure k9 abz C
  change Nat.card J.vertices + Nat.card (Triangle J.lJ.toPreAbstractSimplicialComplex) =
    Nat.card (Edge J.lJ.toPreAbstractSimplicialComplex) + 2
  omega
theorem ab8j
    {ι : Type*} (e : ι → Qa X V3) {N S : Set X}
    (he : j3 e N) (hN : IsCompact N) (hSne : S.Nonempty)
    (hSF : S ⊆ frontier N)
    (xO : ∀ x ∈ S, connectedComponentIn (frontier N) x = S)
    (bFz : ∀ x : S, IsCyclic (Qf S x)) :
    Nonempty (oG e S) := by
  classical
  let h := Q0
  let : T2Space X := h.isEmbedding.t2Space
  obtain ⟨x, hx⟩ := hSne
  have bg0 : N.Nonempty := ⟨x, he.closed.frontier_subset (hSF hx)⟩
  obtain ⟨s, F, K, A, aHC, g, HB, hFc, _, hK, hAK, hA, _, _, hAs,
    hH, _, hg, abw, _, _, fq, ac6, hpure, k9, abz⟩ :=
    he.eiY hN bg0
  let q : (s → ℝ × V3) → X := fun z => g z
  have hqi : InjOn q K.space := by
    intro z hz w hw hzw
    have hh : aHC.symm ⟨z, hz⟩ = aHC.symm ⟨w, hw⟩ :=
      Subtype.ext ((hg ⟨z, hz⟩).symm.trans (hzw.trans (hg ⟨w, hw⟩)))
    exact congrArg Subtype.val (aHC.symm.injective hh)
  have hqF (y : X) (hy : y ∈ N) : q (F y) = y := by
    rw [← hH ⟨y, hy⟩]
    exact (hg (aHC ⟨y, hy⟩)).trans
      (congrArg Subtype.val (aHC.symm_apply_apply ⟨y, hy⟩))
  have b6w : IsConnected S := by
    rw [← xO x hx]
    exact isConnected_connectedComponentIn_iff.mpr (hSF hx)
  have hFA : F '' S ⊆ A.space := by
    rw [hAs]
    exact image_mono hSF
  obtain ⟨D, hD⟩ := A.fvN hA
    (b6w.image F hFc.continuousOn) hFA
  let J := A.abX D
  have hJA : J ≤ A := A.aqj D
  have hJK : J ≤ K := hJA.trans hAK
  have hJs : J.space ⊆ K.space := SimplicialComplex.zV hJK
  have aCe : MapsTo q A.space (frontier N) := fun z hz =>
    (fq z (SimplicialComplex.zV hAK hz)).mpr hz
  have hxJ : F x ∈ J.space := hD (mem_image_of_mem F hx)
  have hqS : q '' J.space = S := by
    apply Subset.antisymm
    · rw [← xO x hx]
      apply ((A.bD4 D).isConnected.image q
        (abw.continuousOn.mono hJs)).isPreconnected.subset_connectedComponentIn
      · exact ⟨F x, hxJ, hqF x (he.closed.frontier_subset (hSF hx))⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact aCe (SimplicialComplex.zV hJA hz)
    · intro y hy
      exact ⟨F y, hD (mem_image_of_mem F hy), hqF y (he.closed.frontier_subset (hSF hy))⟩
  have hJ : J.faces.Finite := hA.subset hJA
  let : CompactSpace J.space := isCompact_iff_compactSpace.mp
    (J.adC hJ)
  let HC0 : J.space ≃ q '' J.space := Equiv.Set.imageOfInjOn q J.space (hqi.mono hJs)
  have fxm : Continuous HC0 := (abw.continuousOn.mono hJs).domRestrict.subtype_mk _
  let HC : J.space ≃ₜ S :=
    (HC0.toHomeomorphOfContinuousClosed fxm fxm.isClosedMap).trans (Homeomorph.setCongr hqS)
  let z : J.space := ⟨F x, hxJ⟩
  let : IsCyclic (Qf S (HC z)) := bFz (HC z)
  let : IsCyclic (Qf J.space z) :=
    isCyclic_of_injective (FundamentalGroup.map ⟨HC, HC.continuous⟩ z)
      (FundamentalGroup.dJ2 ⟨HC, HC.continuous⟩
        ⟨HC.symm, HC.symm.continuous⟩ HC.left_inv z)
  have aaW := ab8p e
    he.cover he.compatible K A hK hAK q N abw hqi aCe
    (by intro p hp; convert! ac6 p hp)
    hpure k9 (by intro p hp; convert! abz p hp) D z
  change Nonempty (oG e (q '' J.space)) at aaW
  rw [hqS] at aaW
  exact aaW
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU.bbC
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qb U] [Qc ℝ U]
  [Qe M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ A} {j : A → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : wZ.m9 8 1} {W : Set s.Carrier} {ε : ℝ}
  (N : bbC step D.endpoint R wS a b W ε)
  (aq5 : D.K.space = wZ.m9 8 1)
include aq5
theorem acyj
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    (B : SimplicialComplex ℝ V3)
    (q7 : B.faces = (fun face ↦ face.image (N.motion.map 1)) '' N.arP.faces)
    {z : V3} (hz : z ∈ B.space)
    (hzJ : z ∈ interior N.support.space) (hzpos : 0 < (N.coordinates z).1.1)
    (hz0 : (N.coordinates z).2 = 0)
    (V : Set s.Carrier) (hV : IsOpen V) (hzV : N.chart.symm z ∈ V) :
    ∃ T : Qa s.Carrier V3,
      N.chart.symm z ∈ T.source ∧ T (N.chart.symm z) = 0 ∧
      T.source ⊆ V ∩ (N.chart.source ∩ interior (s.projection ⁻¹' R)) ∧
      (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
      (step.projection ∘ step.inclusion) ⁻¹' T.source =
        (N.window.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
          (N.window.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
      (∀ y ∈ T.source, y ∈ (step.projection ∘ step.inclusion) ''
        ((N.ambient 1 ∘ D.endpoint) '' wZ.m9 8 1 ∩ N.window.left.source) ↔
          (N.coordinates (T y)).1.1 = 0) ∧
      ∀ y ∈ T.source, y ∈ (step.projection ∘ step.inclusion) ''
        ((N.ambient 1 ∘ D.endpoint) '' wZ.m9 8 1 ∩ N.window.right.source) ↔
          (N.coordinates (T y)).2 = 0 := by
  let O := (interior N.support.space ∩ (N.chart.target ∩ N.chart.symm ⁻¹' V)) ∩
    {x | 0 < (N.coordinates x).1.1}
  have hO : IsOpen O := (isOpen_interior.inter
    (N.chart.symm.isOpen_inter_preimage hV)).inter
      (isOpen_lt continuous_const N.coordinates.continuous.fst.fst)
  have hzO : z ∈ O := ⟨⟨hzJ, N.aTZ (interior_subset hzJ), hzV⟩, hzpos⟩
  obtain ⟨H, hzH, hHO, hH0, apQ, hflat, ajQ⟩ :=
    N.acyk aq5 hW B q7 z hz hzJ hzpos hz0 O hO hzO
  have hH : N.arP.n9 (N.motion.map 1) :=
    fun face hf ↦ N.bQ6 face (N.bQ7 hf)
  have a8c : B = hH.afc (N.motion.map 1).injective.injOn := by
    ext1
    exact q7.trans (hH.aq0 _).symm
  have hBs : B.space = N.motion.map 1 '' N.source.space := by
    rw [a8c, hH.akX, N.bKl]
  have f8q : (N.ambient 1 ∘ D.endpoint) '' wZ.m9 8 1 ∩
      N.window.left.source =
      D.endpoint '' wZ.m9 8 1 ∩ N.window.left.source := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      have he : N.ambient 1 (D.endpoint y) = x := hyx
      have hold : D.endpoint y = x :=
        (N.ambient 1).injective (he.trans (N.dhn 1 hx).symm)
      exact ⟨⟨y, hy, hold⟩, hx⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨⟨y, hy, N.dhn 1 hx⟩, hx⟩
  apply khl s.charts
    (step.projection ∘ step.inclusion) N.window
    ((N.ambient 1 ∘ D.endpoint) '' wZ.m9 8 1) N.chart N.coordinates
    N.support.space B.space (interior (s.projection ⁻¹' R)) V
    (fun y hy ↦ (N.bc4 hy).2) N.dZf N.aTZ
    ((N.e2Z 1).trans hBs.symm) hzJ H hzH hH0
    (fun _ hx ↦ (hHO hx).1) apQ ?_ ?_ ajQ
  · intro y hy hyH
    have hpos := (hHO hyH).2
    have hyR := (N.ksG y hy).mpr hpos.le
    have hn : y ∉ _root_.frontier (s.projection ⁻¹' R) :=
      fun h ↦ hpos.ne' ((N.nf3 y hy).mp h)
    by_contra hi
    exact hn ⟨subset_closure hyR, hi⟩
  · intro y hy hyH
    rw [f8q, N.ges y hy]
    exact (and_iff_right (hHO hyH).2.le).trans (hflat (N.chart y) hyH)
end Geometry.aaU.bbC
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU.cjy
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qb U] [Qc ℝ U]
  [Qe M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ A} {j : A → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : D.K.space} {W : Set s.Carrier} {ε : ℝ}
  (N : cjy step D.K D.endpoint R a b W ε)
theorem mWk
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    {z : V3} (hz : z ∈ N.bnE.space)
    (hzJ : z ∈ interior N.support.space) (hz0 : (N.coordinates z).2 = 0)
    (O : Set V3) (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ T : Qa V3 C3,
      z ∈ T.source ∧ T.source ⊆ O ∧ T z = 0 ∧
      k7 T T.source ∧
      (∀ x ∈ T.source, (N.coordinates x).2 = 0 ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, x ∈ N.bnE.space ↔ (T x).2 = 0 := by
  classical
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp N.coordinates.toContinuousLinearMap
  have hK : N.arP.faces.Finite := N.ci7.subset N.bQ7
  have hH : N.arP.n9 (N.motion.map 1) :=
    fun face hf ↦ N.bQ6 face (N.bQ7 hf)
  have hi : InjOn N.parameter N.arP.space :=
    N.c49.mono N.bKl.subset
  have hint (x : V3) (hx : x ∈ N.arP.space)
      (hxJ : x ∈ interior N.support.space) :
      N.parameter x ∈ interior (N.parameter '' N.arP.space) := by
    rw [N.bKl]
    exact N.fv3 x (N.bKl.subset hx) hxJ
  obtain ⟨B, _hB, hBs, hcases⟩ := mOL
    N.support N.arP N.aH3 hK N.dJp
    N.parameter N.bYV hi hint ell N.motion hH
    (fun face hf hzero ↦ (N.ehi face hf).mp hzero)
    (fun p hp hpJ hp0 ↦ (N.iUh hW hp hpJ hp0).1)
  have iUi : B.space = N.bnE.space := by
    rw [hBs, N.e3e, N.bKl]
  have ajv (v : V3) (hv : v ∈ N.arP.vertices)
      (hv0 : (N.coordinates v).2 ≠ 0) := N.signs v (N.bQ7 hv) hv0 (1 : I)
  rcases hcases z (iUi.symm.subset hz) hzJ hz0 with hv | he | hfree
  · have e3f : z ∈ N.fixed.space :=
      N.dJp.subset (N.aH3.vertices_subset_space hv)
    have hfix : N.motion.map 1 z = z := N.motion.a4Q 1 z e3f
    have hzK : z ∈ N.arP.vertices := N.cw5 hv
    obtain ⟨n, P, hPi, hP, hPs⟩ := N.iUa z hzK hzJ
    obtain ⟨hcount, hpos, hneg⟩ := N.mWA hW hv hzJ hz0
    have mWB : N.motion.map 1 z ∈ N.bnE.vertices :=
      hfix.symm ▸ N.iUe hv
    have eip : N.motion.map 1 z ∈ interior N.dJq.space := by
      rw [N.iUc, hfix]
      exact hzJ
    have iRj : (N.coordinates (N.motion.map 1 z)).2 = 0 := hfix.symm ▸ hz0
    obtain ⟨T, hzT, hTs, hTz, aw1, hflat, ajQ⟩ :=
      khv N.arP N.bnE N.dJq
        hK N.iUb N.iUd (N.motion.map 1) hH (N.motion.map 1).injective
        z mWB eip (N.iUf z hzK).1 N.coordinates iRj
        P hP hPi hPs hcount hpos hneg ajv O hO (hfix.symm ▸ hzO)
    exact ⟨T, hfix ▸ hzT, hTs, hfix ▸ hTz, aw1, hflat, ajQ⟩
  · obtain ⟨edge, he, he2, as4, hze⟩ := he
    have heK : edge ∈ N.arP.faces := N.cw5 he
    have e3f : z ∈ N.fixed.space := N.dJp.subset
      (N.aH3.convexHull_subset_space he (intrinsicInterior_subset hze))
    obtain ⟨hpos, hneg⟩ := N.iUh hW e3f hzJ hz0
    have a4o (x : V3) (hx : x ∈ edge) : N.motion.map 1 x = x :=
      N.motion.a4Q 1 x (N.dJp.subset
        (N.aH3.subset_space he hx))
    have himage : edge.image (N.motion.map 1) = edge := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        rw [a4o y hy]
        exact hy
      · intro hx
        exact Finset.mem_image.mpr ⟨x, hx, a4o x hx⟩
    let B' := hH.afc (N.motion.map 1).injective.injOn
    have eAZ : B'.space = N.bnE.space := by
      rw [hH.akX, N.e3e, N.bKl]
    obtain ⟨T, hzT, hTs, hTz, aw1, ajQ, ju⟩ :=
      khr N.arP B' hK
        (N.motion.map 1) hH (N.motion.map 1).injective rfl
        N.parameter N.bYV hi edge heK he2 ell as4
        (fun x hx ↦ by rw [a4o x hx]; exact as4 x hx) z hze
        (hint z (N.arP.convexHull_subset_space heK
          (intrinsicInterior_subset hze)) hzJ) hpos hneg ajv z
        (by rw [himage]; exact hze) O hO hzO
    obtain ⟨T', hsource, hcenter, hPL, hflat, o7⟩ := fuT
      B'.space ell T aw1 ajQ ju
    refine ⟨T', hsource.symm ▸ hzT, hsource.subset.trans hTs, hcenter z hTz,
      hPL, hflat, ?_⟩
    intro x hx
    rw [← eAZ]
    exact o7 x hx
  · obtain ⟨T, hzT, hTs, hTz, aw1, _, ajQ, ju⟩ := hfree O hO hzO
    obtain ⟨T', hsource, hcenter, hPL, hflat, o7⟩ := fuT
      B.space ell T aw1 ajQ (fun x hx ↦ (ju x hx).symm)
    refine ⟨T', hsource.symm ▸ hzT, hsource.subset.trans hTs, hcenter z hTz,
      hPL, hflat, ?_⟩
    intro x hx
    rw [← iUi]
    exact o7 x hx
end Geometry.aaU.cjy
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry PreAbstractSimplicialComplex.afK
open AbstractSimplicialComplex
namespace Geometry.SimplicialComplex
local notation "Q2" => sphere (0 : Fin 2 → ℝ) 1
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
open Classical in
theorem aciI
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (gamma : C(Q2, K.space)) (kN : ¬ gamma.Nullhomotopic) :
    K.aiu ≠ 2 := by
  intro hcount
  let : SimplyConnectedSpace K.space :=
    K.mVI hK hpure hconn
      (by intro v hv; convert! abz v hv) k9 hcount
  exact kN (PoincareMT.aY.dO.dYg gamma
    (SimplyConnectedSpace.paths_homotopic _ _))
open Classical in
theorem aciJ
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (sign : Finset E → ZMod 2)
    (hcancel : ∀ t ∈ K.faces, t.card = 3 → ∀ u ∈ K.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    (gamma : Bool → C(Q2, K.space)) (kN : ∀ b, ¬ (gamma b).Nullhomotopic)
    (hrank :
      letI : Fintype K.vertices := (K.asy hK).fintype
      let KA := K.lJ.toPreAbstractSimplicialComplex
      Module.finrank (ZMod 2) (LinearMap.ker (ak5 KA)) ≤
        Module.finrank (ZMod 2) (LinearMap.range (apR KA)) + 2) :
    ∃ C : K.lJ.pZ.ConnectedComponent,
      (∀ b u, (gamma b u : E) ∈ (K.abX C).space) ∧
        (K.abX C).aiu = 0 := by
  classical
  let : Fintype K.vertices := (K.asy hK).fintype
  let : ConnectedSpace Q2 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp) (0 : Fin 2 → ℝ) zero_le_one)
  have hcomp (b : Bool) :
      ∃ C : K.lJ.pZ.ConnectedComponent,
        ∀ u, (gamma b u : E) ∈ (K.abX C).space := by
    have hc : IsConnected (range (fun u : Q2 => (gamma b u : E))) :=
      isConnected_range (continuous_subtype_val.comp (gamma b).continuous)
    obtain ⟨C, hC⟩ := K.fvN hK hc
      (by rintro _ ⟨u, rfl⟩; exact (gamma b u).property)
    exact ⟨C, fun u => hC (mem_range_self u)⟩
  choose C hC using hcomp
  let J (b : Bool) := K.abX (C b)
  have hJ (b : Bool) : (J b).faces.Finite := hK.subset (K.aqj _)
  let (b : Bool) : Fintype (J b).vertices :=
    ((J b).asy (hJ b)).fintype
  have hp (b : Bool) : ∀ s ∈ (J b).faces,
      ∃ t ∈ (J b).faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, hc⟩ := K.ehs (C b)
      (fun s hs => by obtain ⟨t, ht, hc, hst⟩ := hpure s hs; exact ⟨t, ht, hst, hc⟩) s hs
    exact ⟨t, ht, hc, hst⟩
  have hl (b : Bool) : ∀ v ∈ (J b).vertices, IsConnected ((J b).link v).space := by
    intro v hv
    rw [← (J b).aYo, K.cVQ (C b) hv,
      K.aYo]
    exact abz v (K.aqj _ hv)
  have ht (b : Bool) : ∀ s ∈ (J b).faces, s.card = 2 →
      {t : Finset E | t ∈ (J b).faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
    intro s hs hc
    rw [K.cEA (C b) hs 3]
    exact k9 s (K.aqj _ hs) hc
  have fvO (b : Bool) : IsConnected (J b).space :=
    (K.bD4 (C b)).isConnected
  have hbound (b : Bool) :
      (J b).aiu ≤ 0 ∧
      Module.finrank (ZMod 2) (LinearMap.range
        (apR (J b).lJ.toPreAbstractSimplicialComplex)) + 2 ≤
      Module.finrank (ZMod 2) (LinearMap.ker
        (ak5 (J b).lJ.toPreAbstractSimplicialComplex)) := by
    let g : C(Q2, (J b).space) :=
      ⟨fun u => ⟨gamma b u, hC b u⟩,
        (continuous_subtype_val.comp (gamma b).continuous).subtype_mk _⟩
    have hg : ¬ g.Nullhomotopic := by
      intro hn
      let hi : C((J b).space, K.space) :=
        ContinuousMap.inclusion (zV (K.aqj (C b)))
      have heq : hi.comp g = gamma b := by ext u; rfl
      exact kN b (heq ▸ hn.comp_right hi)
    apply (J b).mVJ (hJ b) (hp b) (fvO b)
      (by intro v hv; convert! hl b v hv) (ht b) number
      (aBt.mono (fun _ hv => K.aqj _ hv)) sign
      (by intro t ht hc u hu huc htu s hsc hst hsu
          convert! hcancel t ht.1 hc u hu.1 huc htu s hsc hst hsu)
    exact (J b).aciI (hJ b) (hp b) (fvO b)
      (by intro v hv; convert! hl b v hv) (ht b) g hg
  have heq : C false = C true := by
    by_contra hne
    have hsum := K.q6P (J false) (J true)
      (K.aqj _) (K.aqj _)
      (K.c4W hne)
      (fun hs ht hst => K.cc8 _ hs ht hst)
      (fun hs ht hst => K.cc8 _ hs ht hst)
    have h0 := (hbound false).2
    have h1 := (hbound true).2
    dsimp only at hrank
    omega
  have hmono := K.q6Q (J false)
    (K.aqj _)
    (fun hs ht hst => K.cc8 _ hs ht hst)
  have hid := (J false).kjV (hJ false) (hp false)
    (fvO false) (by intro v hv; convert! hl false v hv) (ht false)
  have atw := (hbound false).1
  refine ⟨C false, ?_, ?_⟩
  · intro b u
    cases b with
    | false => exact hC false u
    | true => simpa only [heq] using hC true u
  · dsimp only at hid hrank
    change (J false).aiu = 0
    omega
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
open PoincareMT.aY.dO.Annuli
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Q" => sphere (0 : V2) 1
local notation "Last" => Set.ofPred (fun x : P2 => depth 8 x = 1)
theorem acom
    {X ι : Type*} [Qe X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (F : Bool → Set X) (hF : ∀ b, F b ⊆ frontier R)
    (hdis : Disjoint (F false) (F true))
    (xO : ∀ b y, y ∈ F b → connectedComponentIn (frontier R) y = F b)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (j : Bool → V1 × V2 → X)
    (hj : ∀ b, e5 e (j b) source)
    (hji : ∀ b, InjOn (j b) source) (hjR : ∀ b, MapsTo (j b) source R)
    (hjp : ∀ b (x : source), j b x ∈ frontier R ↔ (x : V1 × V2).1 ∈ sphere (0 : V1) 1)
    (dzD : ∀ b c (z : Q), j b (endpoint c, z) ∈ F c)
    (p : X) (hpoint : ((j false '' source) ∩ (j true '' source)) ∩ F false = {p})
    (fq : ∀ y ∈ (j false '' source) ∩ (j true '' source), y ∈ frontier R →
      ∃ C : aes e (j false '' source) (j true '' source) y true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) :
    ∃ (f g : P2 → X) (q : X),
      e5 e f Ann ∧ e5 e g Ann ∧
      InjOn f Ann ∧ InjOn g Ann ∧ MapsTo f Ann R ∧ MapsTo g Ann R ∧
      (∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann) ∧
      (∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann) ∧
      (∀ x ∈ Ann, f x ∈ F false ↔ depth 8 x = -1) ∧
      (∀ x ∈ Ann, g x ∈ F false ↔ depth 8 x = -1) ∧
      MapsTo f (Ann ∩ Last) (F true) ∧ MapsTo g (Ann ∩ Last) (F true) ∧
      ((f '' Ann) ∩ (g '' Ann)) ∩ F false = {q} ∧
      (∀ x ∈ Ann ∩ frontier Ann, f x ∈ g '' Ann →
        ∃ C : aes e (g '' Ann) (f '' Ann) (f x) true,
          (∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) ∧
          ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ frontier R ↔ (C.coordinates z).1.2 = 0) ∧
      ∀ x ∈ Ann \ frontier Ann, f x ∈ g '' Ann →
        Nonempty (aes e (g '' Ann) (f '' Ann) (f x) false) := by
  obtain ⟨K, hK, hKs⟩ := dIE
  have hcompact : IsCompact source := hKs ▸ K.adC hK
  let : CompactSpace source := isCompact_iff_compactSpace.mp hcompact
  have bQV (b : Bool) : IsEmbedding (fun x : source => j b x) :=
    ((continuousOn_iff_continuous_domRestrict.mp (hj b).continuousOn).isClosedEmbedding
      (fun x y hh => Subtype.ext (hji b x.property y.property hh))).isEmbedding
  obtain ⟨g, hg, hgi, hgR, hgp, hgm, hgu, himage, hp⟩ :=
    acc2 F hF hdis j hj bQV hjR hjp dzD p hpoint
  have kZ (b : Bool) : ∀ x ∈ Ann, g b x ∈ frontier R ↔ x ∈ frontier Ann := by
    intro x hx
    exact (hgp b ⟨x, hx⟩).trans (bzm x).symm
  have acrH : ∀ x ∈ frontier Ann, g true x ∈ g false '' Ann →
      ∃ C : aes e (g false '' Ann) (g true '' Ann) (g true x) true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2 := by
    intro x hx hxf
    have e4M := dJr.isClosed.frontier_subset hx
    rw [himage false, himage true]
    exact fq _ ⟨(himage false).subset hxf, (himage true).subset (mem_image_of_mem _ e4M)⟩
      ((kZ true x e4M).mpr hx)
  obtain ⟨k, q, hk, hki, hkR, hkp, hkm, hku, hq, hkb, kr9⟩ :=
    acrw F hcover he hF xO
      (hg false) (hg true) (hgi false) (hgi true) (hgR false) (hgR true)
      (kZ false) (kZ true) (fun x hx => hgm false ⟨x, hx⟩)
      (fun x hx => hgu false ⟨x, hx.1⟩ hx.2) p hp acrH
  exact ⟨k, g true, q, hk, hg true, hki, hgi true, hkR, hgR true, hkp, kZ true,
    hkm, (fun x hx => hgm true ⟨x, hx⟩), hku, (fun x hx => hgu true ⟨x, hx.1⟩ hx.2),
    hq, hkb, kr9⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Classical
namespace PoincareMT.aY.ash
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem acE3 (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) :
    ∃ number : E → ℕ, InjOn number L.vertices := by
  let : Fintype L.vertices := (L.asy hL).fintype
  let label : L.vertices ↪ ℕ := (Fintype.equivFin L.vertices).toEmbedding.trans
    ⟨Fin.val, Fin.val_injective⟩
  let v : L.vertices ↪ E := Function.Embedding.subtype _
  let number : E → ℕ := Function.extend v label (fun _ ↦ 0)
  have aBt (x : L.vertices) : number x = label x := v.injective.extend_apply _ _ x
  refine ⟨number, ?_⟩
  intro x hx y hy he
  have he' : label ⟨x, hx⟩ = label ⟨y, hy⟩ := by
    rw [← aBt, ← aBt]
    exact he
  exact congrArg Subtype.val (label.injective he')
theorem ngQ (i : Fin 4) (r s t : ℝ) :
    atX i (AffineMap.lineMap r s t) =
      AffineMap.lineMap (atX i r) (atX i s) t := by
  fin_cases i <;> ext <;> simp [atX, AffineMap.lineMap_apply_module] <;> ring
theorem acBS (i : Fin 4) (q r s : ℝ) (hrs : r < s) :
    atX i q ∈ openSegment ℝ (atX i r) (atX i s) ↔
      q ∈ Ioo r s := by
  rw [← openSegment_eq_Ioo hrs, openSegment_eq_image_lineMap, openSegment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, i28 i ((ngQ i r s t).trans he)⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, (ngQ i r s t).symm⟩
theorem acBR
    (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ (ℝ × ℝ))
    (F : (ℝ × ℝ) → E) (hF : L.n9 F)
    {t : Finset (ℝ × ℝ)} (ht : t ∈ L.faces)
    {T e : Finset E} (hT : T ∈ K.faces) (heT : e ⊆ T)
    (hmap : MapsTo F (convexHull ℝ (t : Set (ℝ × ℝ))) (convexHull ℝ (T : Set E)))
    {a b z : ℝ × ℝ} (ha : a ∈ t) (hb : b ∈ t)
    (hz : z ∈ openSegment ℝ a b) (hze : F z ∈ convexHull ℝ (e : Set E)) :
    F a ∈ convexHull ℝ (e : Set E) ∧ F b ∈ convexHull ℝ (e : Set E) := by
  obtain ⟨G, hG⟩ := hF t ht
  have ha' : a ∈ convexHull ℝ (t : Set (ℝ × ℝ)) := subset_convexHull ℝ _ ha
  have hb' : b ∈ convexHull ℝ (t : Set (ℝ × ℝ)) := subset_convexHull ℝ _ hb
  have hz' : z ∈ convexHull ℝ (t : Set (ℝ × ℝ)) :=
    (convex_convexHull ℝ _).segment_subset ha' hb' (openSegment_subset_segment ℝ a b hz)
  have acW : F z ∈ openSegment ℝ (F a) (F b) := by
    rw [hG hz', hG ha', hG hb']
    rw [openSegment_eq_image_lineMap] at hz ⊢
    obtain ⟨r, hr, rfl⟩ := hz
    exact ⟨r, hr, (G.toAffineMap.apply_lineMap a b r).symm⟩
  have hext := (K.indep hT).kfk heT
  exact ⟨hext.left_mem_of_mem_openSegment (hmap ha') (hmap hb') hze acW,
    hext.right_mem_of_mem_openSegment (hmap ha') (hmap hb') hze acW⟩
private theorem ktN
    {a b r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) (hs : 0 < s)
    (h : r * a + s * b = 0) : a = 0 ∧ b = 0 := by
  have hra : r * a = 0 := le_antisymm (by nlinarith [mul_nonneg hs.le hb])
    (mul_nonneg hr.le ha)
  have hsb : s * b = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hra).resolve_left hr.ne', (mul_eq_zero.mp hsb).resolve_left hs.ne'⟩
theorem acE4
    {a b z : ℝ × ℝ} (ha : a ∈ aqa.aMN 1)
    (hb : b ∈ aqa.aMN 1) (hz : z ∈ openSegment ℝ a b)
    (i : Fin 4) (q : ℝ) (hzq : z = atX i q) :
    ∃ r s : ℝ, r ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) 1 ∧
      a = atX i r ∧ b = atX i s := by
  change (0 ≤ a.1 ∧ a.1 ≤ 1) ∧ (0 ≤ a.2 ∧ a.2 ≤ 1) at ha
  change (0 ≤ b.1 ∧ b.1 ≤ 1) ∧ (0 ≤ b.2 ∧ b.2 ≤ 1) at hb
  obtain ⟨u, v, hu, hv, huv, hval⟩ := hz
  have hc1 : u * a.1 + v * b.1 = (atX i q).1 := by
    simpa using congrArg Prod.fst (hval.trans hzq)
  have hc2 : u * a.2 + v * b.2 = (atX i q).2 := by
    simpa using congrArg Prod.snd (hval.trans hzq)
  fin_cases i
  · have he := ktN ha.2.1 hb.2.1 hu hv hc2
    exact ⟨a.1, b.1, ha.1, hb.1, by ext <;> simp [atX, he.1],
      by ext <;> simp [atX, he.2]⟩
  · have hz0 : u * (1 - a.1) + v * (1 - b.1) = 0 := by
      change u * a.1 + v * b.1 = 1 at hc1
      nlinarith
    obtain ⟨he1, he2⟩ := ktN
      (sub_nonneg.mpr ha.1.2) (sub_nonneg.mpr hb.1.2) hu hv hz0
    have he1 : a.1 = 1 := by linarith
    have he2 : b.1 = 1 := by linarith
    exact ⟨a.2, b.2, ha.2, hb.2, by ext <;> simp [atX, he1],
      by ext <;> simp [atX, he2]⟩
  · have hz0 : u * (1 - a.2) + v * (1 - b.2) = 0 := by
      change u * a.2 + v * b.2 = 1 at hc2
      nlinarith
    obtain ⟨he1, he2⟩ := ktN
      (sub_nonneg.mpr ha.2.2) (sub_nonneg.mpr hb.2.2) hu hv hz0
    have he1 : a.2 = 1 := by linarith
    have he2 : b.2 = 1 := by linarith
    exact ⟨1 - a.1, 1 - b.1, ⟨by linarith [ha.1.2], by linarith [ha.1.1]⟩,
      ⟨by linarith [hb.1.2], by linarith [hb.1.1]⟩,
      by ext <;> simp [atX, he1], by ext <;> simp [atX, he2]⟩
  · have he := ktN ha.1.1 hb.1.1 hu hv hc1
    exact ⟨1 - a.2, 1 - b.2, ⟨by linarith [ha.2.2], by linarith [ha.2.1]⟩,
      ⟨by linarith [hb.2.2], by linarith [hb.2.1]⟩,
      by ext <;> simp [atX, he.1], by ext <;> simp [atX, he.2]⟩
theorem acBN
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (hL : L.faces.Finite)
    (hLs : L.space = aqa.aMN 1)
    {z : ℝ × ℝ} (hz : z ∈ frontier L.space) (hzv : z ∉ L.vertices)
    (i : Fin 4) (q : ℝ) (hzq : z = atX i q) :
    ∃ (r s : ℝ) (t : Finset (ℝ × ℝ)),
      r ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) 1 ∧ r < s ∧
      ({atX i r, atX i s} : Finset (ℝ × ℝ)) ∈
        (L.aVZ L.space).faces ∧
      z ∈ openSegment ℝ (atX i r) (atX i s) ∧
      t ∈ L.faces ∧ t.card = 3 ∧
      ({atX i r, atX i s} : Finset (ℝ × ℝ)) ⊆ t := by
  obtain ⟨a, b, t, hab, he, _, _, dAg, ht, htc, het⟩ :=
    L.acER hL hLs hz hzv
  have ha : a ∈ aqa.aMN 1 :=
    hLs ▸ L.subset_space he.1 (by simp)
  have hb : b ∈ aqa.aMN 1 :=
    hLs ▸ L.subset_space he.1 (by simp)
  obtain ⟨r, s, hr, hs, har, hbs⟩ := acE4 ha hb dAg i q hzq
  have hrs : r ≠ s := fun h ↦ hab (har.trans (h ▸ hbs.symm))
  rw [har, hbs] at he dAg het
  rcases lt_or_gt_of_ne hrs with h | h
  · exact ⟨r, s, t, hr, hs, h, he, dAg, ht, htc, het⟩
  · refine ⟨s, r, t, hs, hr, h, ?_, ?_, ht, htc, ?_⟩
    · simpa only [Finset.pair_comm] using he
    · simpa only [openSegment_symm] using dAg
    · simpa only [Finset.pair_comm] using het
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash.aLA
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
  {K : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  {P : SimpleGraph K.vertices}
  {D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex)}
  {hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P}
  {k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2}
  {hP : P ≤ K.lJ.pZ}
  [Fintype (ayD K P D)]
  {labels : ayD K P D ≃ Fin 2}
  (A : aLA K P D hD k9 hP labels)
local notation "CutSpace" => (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)
local notation "sm" => A.af8 K P D hD k9 hP labels
theorem acBW
    (i : Fin 4) (f : (ℝ × ℝ) → CutSpace)
    (asx : fF f (aqa.aMN 1))
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)
    (himage : (f ∘ atX i) '' Icc α β = A.bNM i)
    (ngP : InjOn (sm ∘ (f ∘ atX i)) (Icc α β))
    (ell : E →L[ℝ] ℝ)
    (ccn : InjOn ell (range (AffineMap.lineMap
      (((A.bands (A.aIw i).1).ends 0).val)
      (((A.bands (A.aIw i).1).ends 1).val) : ℝ → E))) :
    Qi (fun r => ell (sm (f (atX i r)))) (Icc α β) ∧
      InjOn (fun r => ell (sm (f (atX i r)))) (Icc α β) := by
  have hsub : Icc α β ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc hα.le hβ.le
  have hs := ((rDY i).continuousOn).mono hsub
  have hf := asx.continuousOn.comp hs (fun r hr => ktG i (hsub hr))
  have hcont : Continuous (fun p : CutSpace => ell (sm p)) := by
    change Continuous (fun p : CutSpace => ell p.1.1)
    fun_prop
  refine ⟨hcont.comp_continuousOn hf, ?_⟩
  have hrange (r : ℝ) (hr : r ∈ Icc α β) :
      sm (f (atX i r)) ∈ range (AffineMap.lineMap
        (((A.bands (A.aIw i).1).ends 0).val)
        (((A.bands (A.aIw i).1).ends 1).val) : ℝ → E) := by
    have hb : f (atX i r) ∈ A.bNM i :=
      himage.subset (mem_image_of_mem _ hr)
    have hp := (A.i29 i).subset (mem_image_of_mem sm hb)
    have he := rCT K _
      (A.bands (A.aIw i).1).bEn hp
    rw [openSegment_eq_image_lineMap] at he
    exact image_subset_range _ _ he
  intro r hr s hs heq
  exact ngP hr hs (ccn (hrange r hr) (hrange s hs) heq)
end PoincareMT.aY.ash.aLA
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
open Classical in
theorem acF9
    {E : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) [Fintype K.vertices]
    (hK : K.faces.Finite) (hconn : IsConnected K.space) (q : K.lJ.toPreAbstractSimplicialComplex.asf)
    (f : Qf K.space (K.buq q) →* Multiplicative (Fin 3 → ℤ))
    (hf : Function.Injective f) :
    ∃ (eval : LinearMap.ker (ak5
        K.lJ.toPreAbstractSimplicialComplex) →ₗ[ZMod 2]
          (Fin 3 → ZMod 2))
      (T : LinearMap.ker eval →ₗ[ZMod 2] LinearMap.range (apR
        K.lJ.toPreAbstractSimplicialComplex)), Function.Injective T := by
  let : ConnectedSpace K.space := isConnected_iff_connectedSpace.mp hconn
  let : LocallyPathConnectedSpace K.space := K.locallyPathConnectedSpace_of_finite hK
  let : PathConnectedSpace K.space := .of_locallyPathConnectedSpace
  let H := K.buq
  let : PathConnectedSpace K.lJ.toPreAbstractSimplicialComplex.asf :=
    H.symm.surjective.pathConnectedSpace H.symm.continuous
  let e := H.bjn q
  exact acF8 _ K.lJ.singleton_mem q
    (f.comp e.toMonoidHom) (hf.comp e.injective)
open Classical in
theorem nee
    {E : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 3)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.aaQ {v}).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (number : K.vertices ↪ ℕ)
    (sign : Triangle K.lJ.toPreAbstractSimplicialComplex → ZMod 2)
    (hcancel : ∀ t u : Triangle K.lJ.toPreAbstractSimplicialComplex,
      t ≠ u → ∀ s : Edge K.lJ.toPreAbstractSimplicialComplex,
      s.val ⊆ t.val → s.val ⊆ u.val →
        (sign t + aqM number t.val s.val) +
          (sign u + aqM number u.val s.val) = 1)
    (x : K.space) [Nontrivial (Qf K.space x)]
    (f : Qf K.space x →* Multiplicative (Fin 3 → ℤ))
    (hf : Function.Injective f) : K.aiu = 0 := by
  let : Fintype K.vertices := (K.asy hK).fintype
  let A := K.lJ.toPreAbstractSimplicialComplex
  have dIW : ∀ v ∈ K.vertices, IsConnected (K.link v).space := by
    simpa only [K.aYo] using abz
  have cjc : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, hc⟩ := hpure s hs
    exact ⟨t, ht, hc, hst⟩
  have hrank : Module.finrank (ZMod 2) (LinearMap.ker (ak5 A)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (apR A)) + 3 := by
    obtain ⟨q, rfl⟩ := K.buq.surjective x
    obtain ⟨eval, T, hT⟩ := acF9 K hK hconn q f hf
    exact acF6 eval T hT
  have aro := K.kjV hK cjc hconn dIW
    k9
  have htwo (s : Edge A) : (azV A s).card = 2 := by
    rw [K.cwO]
    exact k9 _ s.property.1 (by simpa using s.property.2)
  have acGa (v : K.vertices) :
      (K.aaQ {v.val}).lJ.pZ.Preconnected :=
    ((K.aaQ {v.val}).bns
      (K.cwM hK _) (abz v v.property)).preconnected
  have heven : Even K.aiu := by
    obtain ⟨k, hk⟩ := K.mVK hpure
      (by intro v; convert! acGa v)
      number sign (by intro t u htu s hst hsu; convert! hcancel t u htu s hst hsu) htwo
    rw [K.dut]
    refine ⟨(k : ℤ) - Nat.card (Edge A), ?_⟩
    simp only [Nat.card_eq_fintype_card, A] at hk ⊢
    omega
  have hne : K.aiu ≠ 2 := by
    intro h
    let : SimplyConnectedSpace K.space :=
      K.mVI hK cjc hconn dIW k9 h
    exact not_nontrivial (Qf K.space x) inferInstance
  have hle := K.f9H hK cjc hconn
    dIW (fun i : Empty ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim)
    (fun i ↦ i.elim) (fun i ↦ i.elim)
    (by intro s hs hc; simpa using k9 s hs hc)
  norm_num at hle
  dsimp only at aro
  obtain ⟨k, hk⟩ := heven
  dsimp [A] at hrank
  omega
end PoincareMT.aY
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M74
theorem z47 (σ : ℝ → ℝ) {a0 a b R : ℝ}
    (ha0 : 0 < a0) (ha : a0 < a) (hab : a < b) (hbR : b < R)
    (hσ : ContDiffOn ℝ ∞ σ (Ioo a0 R))
    (hpos : ∀ r ∈ Ioo a0 R, 0 < σ r)
    (hder : ∀ r ∈ Ioo a0 R, deriv σ r < 0)
    (hcont : ContinuousAt σ R) (hzero : σ R = 0) :
    ∃ (k : ℝ) (e : Qa ℝ ℝ),
      0 < k ∧ e.source = Ioo 0 R ∧ e.target = Ioi 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ r ∈ Ioo (0 : ℝ) a, e r = k * r) ∧
      (∀ r ∈ Ioo b R, e r = 1 / σ r) := by
  let g : ℝ → ℝ := fun r => 1 / σ r
  have haR : a < R := hab.trans hbR
  have j9A : a0 < R := ha.trans haR
  have hR : 0 < R := ha0.trans j9A
  have hg : ContDiffOn ℝ ∞ g (Ioo a0 R) :=
    contDiffOn_const.div hσ (fun r hr => (hpos r hr).ne')
  have hgd : ∀ r ∈ Ioo a0 R, 0 < deriv g r := by
    intro r hr
    have hd := ((hσ.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt
      (by simp)).hasDerivAt.inv (hpos r hr).ne'
    change HasDerivAt (fun t => (σ t)⁻¹) (-(deriv σ r) / (σ r) ^ 2) r at hd
    have cCG : deriv g r = -(deriv σ r) / (σ r) ^ 2 := by
      simpa only [g, one_div] using hd.deriv
    rw [cCG]
    exact div_pos (neg_pos.mpr (hder r hr)) (sq_pos_of_pos (hpos r hr))
  have hgm : StrictMonoOn g (Ioo a0 R) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo a0 R) hg.continuousOn
    intro r hr
    exact hgd r (interior_subset hr)
  have hga : 0 < g a := one_div_pos.mpr (hpos a ⟨ha, haR⟩)
  let k := g a / (2 * R)
  have hk : 0 < k := div_pos hga (mul_pos (by norm_num) hR)
  have hkR : k * R = g a / 2 := by
    dsimp only [k]
    field_simp
  have hbound : ∀ r ∈ Ico a R, k * r ≤ g r := by
    intro r hr
    calc
      k * r ≤ k * R := mul_le_mul_of_nonneg_left hr.2.le hk.le
      _ = g a / 2 := hkR
      _ ≤ g a := by linarith
      _ ≤ g r := hgm.monotoneOn ⟨ha, haR⟩ ⟨ha.trans_le hr.1, hr.2⟩ hr.1
  have gr5 : ∀ r ∈ Ico a R, 0 < deriv g r :=
    fun r hr => hgd r ⟨ha.trans_le hr.1, hr.2⟩
  let f := eAU g a0 a b k
  have hfm : StrictMonoOn f (Iio R) :=
    z46 ha hab hk hg gr5 hbound
  have hfc : ∀ r < R, ContDiffAt ℝ ∞ f r :=
    fun _ hr => qDf ha hab hg hr
  have hfd : ∀ r < R, 0 < deriv f r :=
    fun _ hr => qDg ha hab hk hg gr5 hbound hr
  have hfzero : f 0 = 0 := by
    rw [show f 0 = k * 0 from j9y g hab (ha0.trans ha).le]
    ring
  have z48 : Tendsto σ (𝓝[<] R) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [hzero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT j9A] with r hr
      exact hpos r hr
  have hlim : Tendsto g (𝓝[<] R) atTop := by
    simpa only [g, one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp z48
  have himage : f '' Ioo (0 : ℝ) R = Ioi 0 := by
    apply subset_antisymm
    · rintro y ⟨r, hr, rfl⟩
      have h := hfm hR hr.2 hr.1
      rwa [hfzero] at h
    · intro y hy
      have ae3 : ∀ᶠ r in 𝓝[<] R, r ∈ Ioo b R ∧ y < g r := by
        filter_upwards [Ioo_mem_nhdsLT hbR, hlim.eventually (eventually_gt_atTop y)] with r hr hyr
        exact ⟨hr, hyr⟩
      obtain ⟨r, hr, hyr⟩ := ae3.exists
      have hr0 : 0 < r := (ha0.trans (ha.trans hab)).trans hr.1
      have hfr : f r = g r := qDe g ha hab hr.1.le
      have hc : Qi f (Icc 0 r) := by
        intro t ht
        exact (hfc t (ht.2.trans_lt hr.2)).continuousAt.continuousWithinAt
      obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hr0.le hc
        (show y ∈ Icc (f 0) (f r) by rw [hfzero, hfr]; exact ⟨hy.le, hyr.le⟩)
      have ht0 : 0 < t := by
        apply lt_of_le_of_ne ht.1
        intro h
        have aBR : t = 0 := h.symm
        rw [aBR, hfzero] at hty
        exact (ne_of_gt hy) hty.symm
      exact ⟨t, ⟨ht0, ht.2.trans_lt hr.2⟩, hty⟩
  have hfm' : StrictMonoOn f (Ioo (0 : ℝ) R) := hfm.mono (fun _ hr => hr.2)
  let e := gPs f R hfm' himage
  have hfs : ContDiffOn ℝ ∞ f (Ioo (0 : ℝ) R) :=
    fun r hr => (hfc r hr.2).contDiffWithinAt
  refine ⟨k, e, hk, rfl, rfl, hfs, ?_, ?_, ?_⟩
  · exact z49 f R hfm' himage hfs
      (fun r hr => (hfd r hr.2).ne')
  · intro r hr
    exact j9y g hab hr.2.le
  · intro r hr
    exact qDe g ha hab hr.1.le
end PoincareMT.M74
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M74
private noncomputable def z5B (f : ℝ → ℝ) (a b c d : ℝ)
    (hm : StrictAntiOn f (Ioo a b)) (himage : f '' Ioo a b = Ioo c d) :
    Qa ℝ ℝ := by
  let F : Ioo a b → OrderDual (Ioo c d) := fun x =>
    ⟨f x.1, himage ▸ mem_image_of_mem f x.2⟩
  have hFm : StrictMono F := fun x y hxy => hm x.2 y.2 hxy
  have hFs : Function.Surjective F := by
    intro y
    obtain ⟨x, hx, hxy⟩ : y.1 ∈ f '' Ioo a b := by rw [himage]; exact y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e := hFm.orderIsoOfSurjective F hFs
  have hb : BijOn f (Ioo a b) (Ioo c d) :=
    ⟨fun x hx => himage ▸ mem_image_of_mem _ hx, hm.injOn, by
      intro y hy
      rw [← himage] at hy
      exact hy⟩
  let p := hb.toPartialEquiv f (Ioo a b) (Ioo c d)
  have hc : Qi f (Ioo a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp e.continuous
  have ho : IsOpenMap ((Ioo a b).domRestrict f) :=
    isOpen_Ioo.isOpenMap_subtype_val.comp e.toHomeomorph.isOpenMap
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict p hc ho isOpen_Ioo
end PoincareMT.M74
namespace PoincareMT.ahm
open M74 M25.abJ
variable {A : l5.{u}} (B : ahm A)
  (d : Diffeomorph (𝓡 3) (𝓡 3) A.carrier aBi ∞)
  (D : aY1 (B.bpm d) (1 / 4))
  (Ψ : cZ → cZ) (hΨ : ContDiff ℝ ∞ Ψ)
  (hleft : ∀ x ∈ ball 0 D.radius, Ψ (D.chart x) = x) (q : aZ)
private theorem iKf :
    Icc (-1 / 16 : ℝ) (1 / 16) ⊆ Ioo (-1 / 8 : ℝ) (1 / 8) := by
  intro s hs
  constructor <;> linarith [hs.1, hs.2]
include Ψ hΨ hleft q in
theorem z5C :
    B.bUF d D '' Ioo (-1 / 16 : ℝ) (1 / 16) =
      Ioo (B.bUF d D (1 / 16))
        (B.bUF d D (-1 / 16)) := by
  have hc : Qi (B.bUF d D) (Icc (-1 / 16 : ℝ) (1 / 16)) := by
    intro s hs
    exact (B.gPx d D Ψ hΨ hleft q
      (iKf hs)).continuousAt.continuousWithinAt
  exact hc.image_Ioo_of_strictAntiOn (by norm_num)
    ((B.j9K d D).mono iKf)
noncomputable def dW0 : Qa ℝ ℝ :=
  z5B (B.bUF d D) (-1 / 16) (1 / 16)
    (B.bUF d D (1 / 16)) (B.bUF d D (-1 / 16))
    ((B.j9K d D).mono
      (fun _ hs => iKf ⟨hs.1.le, hs.2.le⟩))
    (B.z5C d D Ψ hΨ hleft q)
@[simp] theorem afwC :
    (B.dW0 d D Ψ hΨ hleft q).source =
      Ioo (-1 / 16 : ℝ) (1 / 16) := rfl
@[simp] theorem afwD :
    (B.dW0 d D Ψ hΨ hleft q).target =
      Ioo (B.bUF d D (1 / 16))
        (B.bUF d D (-1 / 16)) := rfl
@[simp] theorem z5D (s : ℝ) :
    B.dW0 d D Ψ hΨ hleft q s =
      B.bUF d D s := rfl
theorem z5E :
    ContDiffOn ℝ ∞ (B.dW0 d D Ψ hΨ hleft q).symm
      (B.dW0 d D Ψ hΨ hleft q).target := by
  let e := B.dW0 d D Ψ hΨ hleft q
  intro r hr
  have hx : e.symm r ∈ Ioo (-1 / 8 : ℝ) (1 / 8) := by
    have hs : e.symm r ∈ Ioo (-1 / 16 : ℝ) (1 / 16) := e.map_target hr
    exact iKf ⟨hs.1.le, hs.2.le⟩
  have hf := B.gPx d D Ψ hΨ hleft q hx
  exact (e.contDiffAt_symm_deriv
    (B.qDD d D Ψ hΨ hleft q hx).ne hr
    (hf.differentiableAt (by simp)).hasDerivAt hf).contDiffWithinAt
theorem z5F {r : ℝ}
    (hr : r ∈ (B.dW0 d D Ψ hΨ hleft q).target) :
    deriv (B.dW0 d D Ψ hΨ hleft q).symm r < 0 := by
  let e := B.dW0 d D Ψ hΨ hleft q
  have hx : e.symm r ∈ Ioo (-1 / 8 : ℝ) (1 / 8) := by
    have hs : e.symm r ∈ Ioo (-1 / 16 : ℝ) (1 / 16) := e.map_target hr
    exact iKf ⟨hs.1.le, hs.2.le⟩
  have hf := B.gPx d D Ψ hΨ hleft q hx
  have hd := B.qDD d D Ψ hΨ hleft q hx
  have hi := e.hasDerivAt_symm hr hd.ne (hf.differentiableAt (by simp)).hasDerivAt
  rw [hi.deriv]
  exact inv_lt_zero.mpr hd
theorem z5G :
    (B.dW0 d D Ψ hΨ hleft q).symm (D.radial (1 / 2)) = 0 := by
  have h := (B.dW0 d D Ψ hΨ hleft q).left_inv
    (show (0 : ℝ) ∈ Ioo (-1 / 16 : ℝ) (1 / 16) by norm_num)
  simpa only [B.z5D d D Ψ hΨ hleft q,
    B.myN d D] using h
end PoincareMT.ahm
end
