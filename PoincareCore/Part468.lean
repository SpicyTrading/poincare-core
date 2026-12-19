/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part465
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e (i : Fin 3) : cZ := EuclideanSpace.single i 1
theorem lRD
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {r : ℝ} (hr : 0 < r) :
    D.e4 (r • e 2) (e 2) (e 2) = 2 * a0W g r := by
  let p := r • e 2
  let w : Fin 3 → ℝ :=
    ![aEZ g r, aEZ g r, ai8 g r]
  let b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) p) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb (i : Fin 3) : b i = e i := EuclideanSpace.basisFun_apply (Fin 3) ℝ i
  have acN : Matrix.of (fun i j : Fin 3 => g.inner p (b i) (b j)) =
      Matrix.diagonal w := by
    ext i j
    simp only [Matrix.of_apply, p, hb, eUk g nY]
    fin_cases i <;> fin_cases j <;> simp [e, w, Matrix.diagonal]
  have hw (i : Fin 3) : w i ≠ 0 := by
    fin_cases i
    · exact (a1W g r).ne'
    · exact (a1W g r).ne'
    · exact (az8 g r).ne'
  have hunit : IsUnit w := Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (hw i))
  have hinv (i : Fin 3) : Ring.inverse w i = (w i)⁻¹ := by
    have h := congrFun (Ring.inverse_mul_cancel w hunit) i
    rw [← one_div]
    exact (eq_div_iff (hw i)).mpr h
  obtain ⟨A, hA⟩ := D.bRY p
  have asQ : D.e4 p (e 2) (e 2) =
      ∑ j : Fin 3, (w j)⁻¹ * D.jW p (e 2) (b j) (e 2) (b j) := by
    rw [D.fmf p b A hA (e 2) (e 2), acN, Matrix.inv_diagonal]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, hinv]
  obtain ⟨_h01, h02, h12⟩ := eUj D nY hr
  have h20 := (D.d2K p (e 2) (e 0)).trans h02
  have h21 := (D.d2K p (e 2) (e 1)).trans h12
  rw [asQ]
  simp only [hb, Fin.sum_univ_three]
  erw [h20, h21]
  simp only [D.cec, mul_zero, add_zero,
    w, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [(a1W g r).ne']
  ring
theorem w8A
    (g : RiemannianMetric 3 cZ) {r : ℝ} (hr : 0 < r) :
    azz g (r • e 2) = (aUO g r)⁻¹ • e 2 := by
  have hn : ‖r • e 2‖ = r := by
    simp [norm_smul, e, abs_of_pos hr]
  simp only [azz, hn, smul_smul]
  congr 1
  field_simp [hr.ne']
theorem w8B
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) :
    D.e4 x (azz g x) (azz g x) =
      2 * a0W g ‖x‖ / ai8 g ‖x‖ := by
  have hr := norm_pos_iff.mpr hx
  let p := ‖x‖ • e 2
  have hn : ‖p‖ = ‖x‖ := by
    simp [p, norm_smul, e]
  have mJ : D.e4 p (azz g p) (azz g p) =
      2 * a0W g ‖x‖ / ai8 g ‖x‖ := by
    rw [w8A g hr]
    change M13.a9V D p ((aUO g ‖x‖)⁻¹ • e 2)
      ((aUO g ‖x‖)⁻¹ • e 2) = _
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, M13.cGF]
    rw [lRD D nY hr]
    unfold aUO
    field_simp [(Real.sqrt_pos.mpr (az8 g ‖x‖)).ne',
      (az8 g ‖x‖).ne']
    rw [Real.sq_sqrt (az8 g ‖x‖).le]
    ring
  obtain ⟨A, hA⟩ := fmm x
  let f := fmo A
  have hfx : f p = x := hA
  have hf : ame g g f 1 := by
    intro y u v
    change g.inner (aav A y)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) y u)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) y v) = _
    simpa only [one_mul] using nY A y u v
  have bvj : mfderiv (𝓡 3) (𝓡 3) f p (azz g p) = azz g x := by
    change mfderiv (𝓡 3) (𝓡 3) (aav A) p (azz g p) = _
    rw [cJG]
    simp only [azz, hn]
    change Matrix.toEuclideanLin A.1 ((‖x‖ * aUO g ‖x‖)⁻¹ • p) = _
    rw [map_smul]
    exact congrArg ((‖x‖ * aUO g ‖x‖)⁻¹ • ·) hfx
  have h := M13.cGE g g f 1 zero_lt_one hf D D p
    (azz g p) (azz g p)
  have hv : mfderiv (𝓡 3) (𝓡 3) f p (azz g p) =
      azz g (f p) := bvj.trans (congrArg (azz g) hfx).symm
  rw [hv] at h
  have he := h.trans mJ
  change (fun y => D.e4 y (azz g y) (azz g y)) (f p) = _ at he
  rw [hfx] at he
  exact he
end PoincareMT.lN.Uniqueness
end
