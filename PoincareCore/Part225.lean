/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part222
import PoincareCore.Part221
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace aAp
variable {f : S2 -> E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem qzU {K : Set S2} (hK : IsPreconnected K)
    (acH : ∀ p ∈ K, R < |inner Real v (f p) - c|) :
    (K ⊆ S.ap9 '' ball 0 1 ∧ ∀ p ∈ K, S.ayM =ᶠ[𝓝 p] f) ∨
      (K ⊆ S.apw '' ball 0 1 ∧ ∀ p ∈ K, S.ay8 =ᶠ[𝓝 p] f) := by
  have hcover : K ⊆ S.ap9 '' ball 0 1 ∪ S.apw '' ball 0 1 := by
    intro p hp
    exact (S.zVe (acH p hp)).imp And.left And.left
  have hdis : Disjoint (S.ap9 '' ball 0 1) (S.apw '' ball 0 1) :=
    S.eeW.mono (image_mono ball_subset_closedBall)
      (image_mono ball_subset_closedBall)
  rcases hK.subset_or_subset
    (S.ap9.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans S.cDi))
    (S.apw.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans S.cDj)) hdis hcover with hM | hP
  · refine Or.inl ⟨hM, ?_⟩
    intro p hp
    apply S.zVf
    rw [S.cKX p (image_mono ball_subset_closedBall (hM hp)),
      S.ccF]
    exact acH p hp
  · refine Or.inr ⟨hP, ?_⟩
    intro p hp
    apply S.zVg
    rw [S.cKY p (image_mono ball_subset_closedBall (hP hp)),
      S.ccF]
    exact acH p hp
end aAp
namespace beu
end beu
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
open Poincare.Geometry.Euclidean
theorem zUD
    {v : E3} (b s : Real) (γ : S1 → Hemisphere.Plane v) (g : E2 → E3)
    {η r : Real} (hr : 1 < r) (hrη : r - 1 < η)
    (ad6 : ∀ q : S1, ∀ ρ : Real, |ρ - 1| < η →
      g (ρ • (q : E2)) = (b + s * brB ρ) • v + (γ q : E3))
    (q : S1) {t : Real} (ht : t ∈ Icc (brB r) 0) :
    (b + s * t) • v + (γ q : E3) ∈ g '' closedBall (0 : E2) r := by
  obtain ⟨ρ, hρ, he⟩ := zT1 hr.le ht
  refine ⟨ρ • (q : E2), ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith [hρ.1] : 0 < ρ), norm_eq_of_mem_sphere, mul_one]
    exact hρ.2
  · rw [ad6 q ρ (by rw [abs_of_nonneg (by linarith [hρ.1])]; linarith [hρ.2]), he]
theorem zUw
    {v : E3} (hv : ‖v‖ = 1) (b s d : Real) (hs : s ≠ 0) (hd : d ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (γ : S1 → Hemisphere.Plane v)
    (fq : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (g : E2 → E3) {η r : Real} (hr : 1 < r) (hrη : r - 1 < η)
    (ddh : d = s * brB r)
    (ad6 : ∀ q : S1, ∀ ρ : Real, |ρ - 1| < η →
      g (ρ • (q : E2)) = (b + s * brB ρ) • v + (γ q : E3)) :
    g '' closedBall (0 : E2) r ⊆
      (agE hv b d hd A '' ah3 v) ∪
        (g '' closedBall (0 : E2) 1) := by
  rintro _ ⟨x, hx, rfl⟩
  by_cases hx1 : ‖x‖ ≤ 1
  · exact Or.inr (mem_image_of_mem g (mem_closedBall_zero_iff.mpr hx1))
  have hxpos : 0 < ‖x‖ := by linarith
  let q : S1 := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']⟩
  have hxq : ‖x‖ • (q : E2) = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
  have hxr : ‖x‖ ∈ Icc 1 r := ⟨le_of_not_ge hx1, mem_closedBall_zero_iff.mp hx⟩
  obtain ⟨z, hz, hzq⟩ := fq.symm ▸ mem_range_self q
  have lB := iJv hr
  have nW := mwO hxpos hxr.2
  have tW : brB ‖x‖ ≤ 0 := by
    simpa using mwO (by norm_num : (0 : Real) < 1) hxr.1
  apply Or.inl
  rw [← hxq, ad6 q ‖x‖ (by
    rw [abs_of_nonneg (by linarith [hxr.1])]
    linarith [hxr.2]), ← hzq]
  have jU : (b + s * brB ‖x‖) • v + (A z : E3) =
      eAx hv A (z, b + s * brB ‖x‖) :=
    (eZf hv A (z, b + s * brB ‖x‖)).symm
  rw [jU, j8E hv b d hd A z
    (mem_sphere_zero_iff_norm.mp hz)]
  have hquot : (b + s * brB ‖x‖ - b) / d =
      brB ‖x‖ / brB r := by
    rw [ddh]
    field_simp
    ring
  rw [hquot]
  exact ⟨div_nonneg_of_nonpos tW lB.le,
    (div_le_iff_of_neg lB).mpr (by simpa using nW)⟩
theorem zUx
    {v : E3} (hv : ‖v‖ = 1) (b s d : Real) (hs : s ≠ 0) (hd : d ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (γ : S1 → Hemisphere.Plane v)
    (fq : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (g : E2 → E3) {η r : Real} (hr : 1 < r) (hrη : r - 1 < η)
    (ddh : d = s * brB r)
    (ad6 : ∀ q : S1, ∀ ρ : Real, |ρ - 1| < η →
      g (ρ • (q : E2)) = (b + s * brB ρ) • v + (γ q : E3))
    {y : E3} (hy : y ∈ agE hv b d hd A '' ah3 v)
    (gqq : (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' sphere 0 1) :
    y ∈ g '' closedBall (0 : E2) r := by
  obtain ⟨z, hz, hzy⟩ := gqq
  have jU : eAx hv A (z, inner Real v y) = y := by
    rw [eZf, hzy]
    exact (aDg hv).apply_symm_apply y
  have hnorm : (inner Real v y - b) / d ∈ Icc (0 : Real) 1 := by
    rw [← jU] at hy
    exact (j8E hv b d hd A z
      (mem_sphere_zero_iff_norm.mp hz) _).mp hy
  let t := (inner Real v y - b) / s
  have hquot : (inner Real v y - b) / d = t / brB r := by
    dsimp [t]
    rw [ddh]
    field_simp
  rw [hquot] at hnorm
  have lB := iJv hr
  have ht : t ∈ Icc (brB r) 0 :=
    ⟨by simpa using (div_le_iff_of_neg lB).mp hnorm.2,
      by simpa using (le_div_iff_of_neg lB).mp hnorm.1⟩
  obtain ⟨q, hq⟩ := fq ▸ mem_image_of_mem A hz
  have hmem := zUD b s γ g hr hrη ad6 q ht
  have a2E : b + s * t = inner Real v y := by dsimp [t]; field_simp; ring
  rw [a2E, hq] at hmem
  rwa [← eZf hv A (z, inner Real v y), jU] at hmem
end Poincare.Manifold.kG.Reverse
end
end
