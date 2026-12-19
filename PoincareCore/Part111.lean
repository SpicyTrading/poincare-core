/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part107
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
attribute [local instance] dfE dHm
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
variable (p : aqG.{u}.carrier)
noncomputable def dHu :
    Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞ :=
  a4P (cUN (-p.down)).toContinuousLinearEquiv
theorem aabo (z : aZ) :
    ((dHu p).symm z).val =
      (cUN (-p.down)).symm z.val := by
  rw [dHu, z80]
  change ‖(cUN (-p.down)).symm z.val‖⁻¹ •
    (cUN (-p.down)).symm z.val = _
  rw [(cUN (-p.down)).symm.norm_map,
    show ‖z.val‖ = 1 by simp, inv_one, one_smul]
theorem aabp (z : aZ) {r : ℝ} (hr : 0 < r) :
    b2W p (ULift.up (r • z.val)) =
      (bBj p).map
        ((4 / r) • cUN (-p.down) z.val) := by
  have hne : b2W p (ULift.up (r • z.val)) ≠ ULift.up (-p.down) := by
    intro heq
    have hzero := kaD p
    have hinj := (eZL p).injOn
      (Set.mem_univ (ULift.up (r • z.val))) (Set.mem_univ (ULift.up 0))
        (heq.trans hzero.symm)
    exact (smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere z)) (congrArg ULift.down hinj)
  have lC :
      (cDM (ULift.up (-p.down))
        (b2W p (ULift.up (r • z.val)))).down =
          (4 / r) • cUN (-p.down) z.val := by
    change stereographic' 3 (-p.down) ((stereographic' 3 p.down).symm (r • z.val)) = _
    simpa only [neg_neg] using qGW (-p.down) z hr
  have jU :
      cDM (ULift.up (-p.down))
        (b2W p (ULift.up (r • z.val))) =
          ULift.up ((4 / r) • cUN (-p.down) z.val) :=
    ULift.ext _ _ lC
  have hleft := gPW (ULift.up (-p.down)) hne
  rw [jU] at hleft
  exact hleft.symm
variable {a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
noncomputable def cDK : ahm aqG.{u} := by
  let e := eZJ ha ha8
  let f : cZ → aqG.{u}.carrier :=
    fun x => b2W p (ULift.up (e x))
  let g : aqG.{u}.carrier → cZ :=
    fun y => e.symm (cDM p y).down
  have hup : ContMDiff (𝓡 3) (𝓡 3) ∞
      (fun x : cZ => (ULift.up (e x) : aQM.{u}.carrier)) :=
    (dfF cZ).comp e.contMDiff
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f := (mAD p).comp hup
  have hsub : f '' Metric.ball 0 2 ⊆ ({p} : Set aqG.{u}.carrier)ᶜ := by
    rintro _ ⟨x, _, rfl⟩
    exact fse p (ULift.up (e x))
  have hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g (f '' Metric.ball 0 2) :=
    e.symm.contMDiff.comp_contMDiffOn
      ((dfG cZ).comp_contMDiffOn
        ((mAE p).mono hsub))
  have hleft : Set.LeftInvOn g f (Metric.ball 0 2) := by
    intro x _
    change e.symm (cDM p (b2W p (ULift.up (e x)))).down = x
    rw [eZL p (Set.mem_univ _)]
    exact e.symm_apply_apply x
  exact {
    map := f
    inverse := g
    agA := hf.contMDiffOn
    yF := hg
    tA := hleft
    z7 := by
      rintro _ ⟨x, hx, rfl⟩
      exact congrArg f (hleft hx)
    open_embedding := dW2 Metric.isOpen_ball
      hf.contMDiffOn hg hleft }
theorem qGX (x : cZ) :
    (cDK p ha ha8).map x =
      b2W p (ULift.up (eZJ ha ha8 x)) := rfl
theorem aabq :
    (cDK p ha ha8).closedBall =
      (dHv (ULift.up (-p.down)) (8 / 3) (by norm_num)).closedBall := by
  have himage : (cDK p ha ha8).closedBall =
      (fun x : cZ => b2W p (ULift.up x)) ''
        Metric.closedBall 0 (8 / 3) := by
    change ((fun x : cZ => b2W p (ULift.up x)) ∘
      eZJ ha ha8) '' Metric.closedBall 0 1 = _
    rw [Set.image_comp, aaa8]
  ext y
  rw [himage, kaE]
  simp only [ULift.down_up, neg_neg, ULift.up_down]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fse p _, ?_⟩
    rw [eZL p (Set.mem_univ _)]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  · rintro ⟨hy, hnorm⟩
    refine ⟨(cDM p y).down, ?_, gPW p hy⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
theorem aabr :
    (cDK p ha ha8).closedBallᶜ =
      (bBj p).map '' Metric.ball 0 (3 / 2) := by
  rw [aabq, qGY]
  norm_num <;> rfl
theorem aabs :
    (cDK p ha ha8).map '' Metric.ball 0 2 ⊆
      (dHv (ULift.up (-p.down)) 3 (by norm_num)).closedBall := by
  rintro _ ⟨x, hx, rfl⟩
  rw [qGX, kaE]
  simp only [ULift.down_up, neg_neg, ULift.up_down]
  refine ⟨fse p _, ?_⟩
  rw [eZL p (Set.mem_univ _)]
  have h := aaa6 ha ha8 hx
  change ‖eZJ ha ha8 x‖ ≤ 3
  linarith
theorem aabt :
    Disjoint ((cDK p ha ha8).map '' Metric.ball 0 2)
      ((bBj p).map '' Metric.ball 0 1) := by
  let H := dHv (ULift.up (-p.down)) 3 (by norm_num)
  have hinner : (bBj p).map '' Metric.ball 0 1 ⊆ H.closedBallᶜ := by
    change (bBj p).map '' Metric.ball 0 1 ⊆
      (dHv (ULift.up (-p.down)) 3 (by norm_num)).closedBallᶜ
    rw [qGY]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Metric.ball_subset_ball (by norm_num) hx, rfl⟩
  exact Set.disjoint_left.mpr (fun _ hy hz =>
    hinner hz (aabs p ha ha8 hy))
theorem qGT (z : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (cDK p ha ha8).map
      ((1 + s) • ((dHu p).symm z).val) =
        (bBj p).map
          (((3 / 2) * ((1 + a * s / 2) / (1 + a * s))) • z.val) := by
  have hmul : 0 < a * s := mul_pos ha hs.1
  have hnum : 0 < 1 + a * s := by linarith
  have hden : 0 < 1 + a * s / 2 := by linarith
  have hrad : 0 < (8 / 3 : ℝ) * ((1 + a * s) / (1 + a * s / 2)) :=
    mul_pos (by norm_num) (div_pos hnum hden)
  rw [qGX,
    aaba ha ha8 ((dHu p).symm z) hs,
    aabp p ((dHu p).symm z) hrad,
    aabo,
    (cUN (-p.down)).apply_symm_apply]
  congr 2
  field_simp [hnum.ne', hden.ne', show 2 + a * s ≠ 0 by linarith] <;> ring
end PoincareMT.M38
end
