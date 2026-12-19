/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part076
local notation:max "Qa" => EuclideanSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M38
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
noncomputable def iLJ
    (a : Qa ℝ (Fin 4))
    (L : Qa ℝ (Fin 3) →ₗᵢ[ℝ] Qa ℝ (Fin 4))
    (z : Qa ℝ (Fin 3)) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 4) :=
  (4 / (‖z‖ ^ 2 + 4)) • L.toContinuousLinearMap -
    (8 / (‖z‖ ^ 2 + 4) ^ 2) • (innerSL ℝ z).smulRight (L z) +
    (16 / (‖z‖ ^ 2 + 4) ^ 2) • (innerSL ℝ z).smulRight a
theorem aaix
    (a : Qa ℝ (Fin 4))
    (L : Qa ℝ (Fin 3) →ₗᵢ[ℝ] Qa ℝ (Fin 4))
    (z : Qa ℝ (Fin 3)) :
    HasFDerivAt (fun y => stereoInvFunAux a (L y)) (iLJ a L z) z := by
  have hd : ‖z‖ ^ 2 + 4 ≠ (0 : ℝ) := by positivity
  have hq := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hi := (hasFDerivAt_inv hd).comp z (hq.add_const 4)
  have hv := (L.toContinuousLinearMap.hasFDerivAt.const_smul (4 : ℝ)).add
    ((hq.sub_const 4).smul_const a)
  convert! hi.smul hv using 1
  · funext y
    change stereoInvFunAux a (L y) =
      (‖y‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • L y + (‖y‖ ^ 2 - 4) • a)
    rw [stereoInvFunAux_apply, L.norm_map]
  · ext u i
    simp only [iLJ, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      Function.comp_apply, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      LinearIsometry.coe_toContinuousLinearMap, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, smul_add, add_smul, mul_smul]
    field_simp
    <;> ring
theorem aaiy
    (a : vG)
    (L : Qa ℝ (Fin 3) →ₗᵢ[ℝ] Qa ℝ (Fin 4))
    (hL : ∀ z, inner ℝ (a : Qa ℝ (Fin 4)) (L z) = 0)
    (z u v : Qa ℝ (Fin 3)) :
    inner ℝ (iLJ a L z u) (iLJ a L z v) =
      (16 / (‖z‖ ^ 2 + 4) ^ 2) * inner ℝ u v := by
  have hd : ‖z‖ ^ 2 + 4 ≠ (0 : ℝ) := by positivity
  have hLa (w) : inner ℝ (L w) (a : Qa ℝ (Fin 4)) = 0 := by
    rw [real_inner_comm, hL]
  have haa : inner ℝ (a : Qa ℝ (Fin 4)) a = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a]
    norm_num
  simp only [iLJ, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    LinearIsometry.coe_toContinuousLinearMap, inner_add_left, inner_sub_left,
    inner_add_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    L.inner_map_map, hL, hLa, haa, real_inner_self_eq_norm_sq]
  rw [real_inner_comm z u]
  field_simp
  <;> ring
noncomputable def iLK (a : vG) :
    Qa ℝ (Fin 3) →ₗᵢ[ℝ] Qa ℝ (Fin 4) :=
  ((ℝ ∙ (a : Qa ℝ (Fin 4)))ᗮ.subtypeₗᵢ).comp
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3
      (ne_zero_of_mem_unit_sphere a)).repr.symm.toLinearIsometry
theorem aaiz (a : vG)
    (z : Qa ℝ (Fin 3)) :
    inner ℝ (a : Qa ℝ (Fin 4)) (iLK a z) = 0 := by
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((OrthonormalBasis.fromOrthogonalSpanSingleton 3
      (ne_zero_of_mem_unit_sphere a)).repr.symm z).property
theorem qIP (a : vG)
    (z : Qa ℝ (Fin 3)) :
    (blF a z : Qa ℝ (Fin 4)) =
      stereoInvFunAux (a : Qa ℝ (Fin 4)) (iLK a z) := by
  rw [blF, stereographic'_symm_apply]
  change _ = stereoInvFunAux (a : Qa ℝ (Fin 4))
    (((OrthonormalBasis.fromOrthogonalSpanSingleton 3
      (ne_zero_of_mem_unit_sphere a)).repr.symm z) : Qa ℝ (Fin 4))
  rw [stereoInvFunAux_apply, smul_add]
noncomputable def eBd (a : vG) :
    RiemannianMetric 3 (Qa ℝ (Fin 3)) :=
  cwc.atF (blF a)
    (efG a)
theorem ka7 (a : vG)
    (z u v : Qa ℝ (Fin 3)) :
    (eBd a).inner z u v =
      (16 / (‖z‖ ^ 2 + 4) ^ 2) * inner ℝ u v := by
  let f := blF a
  let inc : vG → Qa ℝ (Fin 4) := Subtype.val
  have hc : mfderiv (𝓡 3) (𝓡 4) (inc ∘ f) z =
      (mfderiv (𝓡 3) (𝓡 4) inc (f z)).comp (mfderiv (𝓡 3) (𝓡 3) f z) :=
    mfderiv_comp z ((contMDiff_coe_sphere (m := ∞) (f z)).mdifferentiableAt (by simp))
      ((efG a).contMDiff z |>.mdifferentiableAt (by simp))
  have he : inc ∘ f = fun y =>
      stereoInvFunAux (a : Qa ℝ (Fin 4)) (iLK a y) :=
    funext (qIP a)
  rw [he, mfderiv_eq_fderiv,
    (aaix a (iLK a) z).fderiv] at hc
  change cwc.inner (f z)
    (mfderiv (𝓡 3) (𝓡 3) f z u) (mfderiv (𝓡 3) (𝓡 3) f z v) = _
  rw [qIu]
  change inner ℝ
    (((mfderiv (𝓡 3) (𝓡 4) inc (f z)).comp (mfderiv (𝓡 3) (𝓡 3) f z)) u)
    (((mfderiv (𝓡 3) (𝓡 4) inc (f z)).comp (mfderiv (𝓡 3) (𝓡 3) f z)) v) = _
  rw [← hc]
  exact aaiy a (iLK a) (aaiz a) z u v
end PoincareMT.M38
end
