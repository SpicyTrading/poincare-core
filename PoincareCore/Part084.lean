/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part076
local notation:max "Qa" => EuclideanSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.M38
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
noncomputable def iLj (a : vG) :
    (ℝ ∙ (a : Qa ℝ (Fin 4)))ᗮ ≃ₗᵢ[ℝ] cZ :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere a)).repr
theorem qKn (a : vG) :
    (ℝ ∙ ((-a : vG) : Qa ℝ (Fin 4)))ᗮ =
      (ℝ ∙ (a : Qa ℝ (Fin 4)))ᗮ := by
  congr 1
  change Submodule.span ℝ {-(a : Qa ℝ (Fin 4))} =
    Submodule.span ℝ {(a : Qa ℝ (Fin 4))}
  rw [← Set.neg_singleton]
  exact Submodule.span_neg _
noncomputable def cUN (a : vG) :
    cZ ≃ₗᵢ[ℝ] cZ :=
  ((iLj (-a)).symm.trans
    (LinearIsometryEquiv.ofEq _ _ (qKn a))).trans
      (iLj a)
theorem qHO (a : vG)
    (x : cZ) (hx : x ≠ 0) :
    stereographic' 3 a ((stereographic' 3 (-a)).symm x) =
      (4 / ‖x‖ ^ 2) • cUN a x := by
  let U := iLj a
  let V := iLj (-a)
  let w := V.symm x
  let w' := LinearIsometryEquiv.ofEq _ _ (qKn a) w
  have hw : (w' : Qa ℝ (Fin 4)) = w := rfl
  have hnorm : ‖(w : Qa ℝ (Fin 4))‖ = ‖x‖ := by
    change ‖V.symm x‖ = ‖x‖
    exact V.symm.norm_map x
  have hiw : ⟪(a : Qa ℝ (Fin 4)), (w : Qa ℝ (Fin 4))⟫_ℝ = 0 := by
    rw [← hw]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w'.property
  have hia : ⟪(a : Qa ℝ (Fin 4)),
      ((-a : vG) : Qa ℝ (Fin 4))⟫_ℝ = -1 := by
    simp [real_inner_self_eq_norm_sq]
  have hpw : (ℝ ∙ (a : Qa ℝ (Fin 4)))ᗮ.orthogonalProjectionOnto
      (w : Qa ℝ (Fin 4)) = w' := by
    rw [← hw]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w'
  have hpa : (ℝ ∙ (a : Qa ℝ (Fin 4)))ᗮ.orthogonalProjectionOnto
      (((-a : vG) : Qa ℝ (Fin 4))) = 0 := by
    change (ℝ ∙ (a : Qa ℝ (Fin 4)))ᗮ.orthogonalProjectionOnto
      (-(a : Qa ℝ (Fin 4))) = 0
    rw [map_neg, Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
      neg_zero]
  have jU : (((stereographic' 3 (-a)).symm x) : Qa ℝ (Fin 4)) =
      (‖x‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (w : Qa ℝ (Fin 4)) +
        (‖x‖ ^ 2 + 4)⁻¹ • (‖x‖ ^ 2 - 4) •
          (((-a : vG) : Qa ℝ (Fin 4))) := by
    rw [stereographic'_symm_apply]
    change (‖(w : Qa ℝ (Fin 4))‖ ^ 2 + 4)⁻¹ • (4 : ℝ) •
        (w : Qa ℝ (Fin 4)) +
      (‖(w : Qa ℝ (Fin 4))‖ ^ 2 + 4)⁻¹ •
        (‖(w : Qa ℝ (Fin 4))‖ ^ 2 - 4) •
          (((-a : vG) : Qa ℝ (Fin 4))) = _
    rw [hnorm]
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hp : ‖x‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have hden : 1 - (‖x‖ ^ 2 + 4)⁻¹ * ((‖x‖ ^ 2 - 4) * (-1)) =
      (2 * ‖x‖ ^ 2) / (‖x‖ ^ 2 + 4) := by
    field_simp
    <;> ring
  have hscalar : (2 / (1 - (‖x‖ ^ 2 + 4)⁻¹ * ((‖x‖ ^ 2 - 4) * (-1)))) *
      ((‖x‖ ^ 2 + 4)⁻¹ * 4) = 4 / ‖x‖ ^ 2 := by
    rw [hden]
    field_simp
  change U ((2 / (1 - ⟪(a : Qa ℝ (Fin 4)),
      (((stereographic' 3 (-a)).symm x) : Qa ℝ (Fin 4))⟫_ℝ)) •
        (ℝ ∙ (a : Qa ℝ (Fin 4)))ᗮ.orthogonalProjectionOnto
          (((stereographic' 3 (-a)).symm x) : Qa ℝ (Fin 4))) = _
  rw [jU]
  simp only [inner_add_right, real_inner_smul_right, hiw, hia, mul_zero, zero_add,
    map_add, map_smul, hpw, hpa, smul_zero, add_zero, smul_smul]
  change (2 / (1 - (‖x‖ ^ 2 + 4)⁻¹ * (‖x‖ ^ 2 - 4) * (-1)) *
      ((‖x‖ ^ 2 + 4)⁻¹ * 4)) • U w' = (4 / ‖x‖ ^ 2) • U w'
  exact congrArg (fun r : ℝ => r • U w') (by simpa only [mul_assoc] using hscalar)
theorem qGW (a : vG)
    (z : aZ) {r : ℝ} (hr : 0 < r) :
    stereographic' 3 a ((stereographic' 3 (-a)).symm (r • z.val)) =
      (4 / r) • cUN a z.val := by
  have hz : z.val ≠ 0 := ne_zero_of_mem_unit_sphere z
  rw [qHO a _ (smul_ne_zero hr.ne' hz),
    norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    show ‖z.val‖ = 1 by simp, mul_one, map_smul, smul_smul]
  congr 1
  field_simp
end PoincareMT.M38
end
