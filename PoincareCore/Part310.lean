/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part295
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem zAO
    (d : alJ M P p e)
    (hsize : 2 * d.r < Real.sqrt d.scale * d.aPi)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    {δ : Real} (hδ : 0 < δ) (C : Set E2) (V : Set E3)
    (amm : (d.flatten ∘ g) '' (e '' agC d.r) ⊆ V)
    (aiS : ∀ t ∈ Icc (-δ) δ, ∀ x : E2,
      Saddle.toE3 x (inner Real (M.v : E3) (g p) + t) ∈ V → x ∈ C)
    (O : Set E2) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ ρ : Real, 0 < ρ ∧ ρ ≤ d.r ∧ ρ ^ 2 ≤ δ ∧
      agC ρ ⊆ e.source ∧
      (∀ x ∈ agC ρ,
        (Real.sqrt d.scale)⁻¹ • x ∈ closedBall (0 : E2) d.aPi) ∧
      IsOpen (Saddle.toE2 ⁻¹' O) ∧
      (d.flatten ∘ g ∘ e) '' agC ρ ⊆ Saddle.toE2 ⁻¹' O := by
  let ρ := min d.r (Real.sqrt δ / 2)
  have hρ : 0 < ρ := lt_min d.r_pos (half_pos (Real.sqrt_pos.mpr hδ))
  have hρr : ρ ≤ d.r := min_le_left _ _
  have hρδ : ρ ^ 2 ≤ δ := by
    have hle : ρ ≤ Real.sqrt δ / 2 := min_le_right _ _
    have hs := Real.sq_sqrt hδ.le
    have hp := Real.sqrt_nonneg δ
    nlinarith
  have aek : agC ρ ⊆ agC d.r :=
    fun x hx => ⟨hx.1.trans hρr, hx.2.trans hρr⟩
  have hsource : agC ρ ⊆ e.source := aek.trans d.dGM
  have r8 : Continuous Saddle.toE2 := by
    apply ContDiff.continuous (n := ∞) (𝕜 := Real)
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).contDiff
  refine ⟨ρ, hρ, hρr, hρδ, hsource, ?_, hO.preimage r8, ?_⟩
  · intro x hx
    have hk := Real.sqrt_pos.mpr d.iO
    have hn : ‖x‖ ≤ 2 * d.r :=
      mem_closedBall_zero_iff.mp (eeB d.r_pos.le (aek hx))
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hk), ← div_eq_inv_mul]
    apply (div_le_iff₀ hk).mpr
    simpa only [mul_comm] using (hn.trans hsize.le)
  · rintro y ⟨x, hx, rfl⟩
    let t := -(x 0)^2 + (x 1)^2
    have h0 : (x 0)^2 ≤ ρ ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x 0)) hρ.le).mpr hx.1
    have h1 : (x 1)^2 ≤ ρ ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x 1)) hρ.le).mpr hx.2
    have ht : t ∈ Icc (-δ) δ := by
      dsimp [t]
      constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hyV : d.flatten (g (e x)) ∈ V :=
      amm (mem_image_of_mem (d.flatten ∘ g) (mem_image_of_mem e (aek hx)))
    have bL5 : d.flatten (g (e x)) 2 = inner Real (M.v : E3) (g p) + t := by
      change d.frame (d.D (g (e x))) 2 = _
      rw [d.bjF, d.brz, zF x (hsource hx)]
      dsimp [t]
      ring
    have hlift : Saddle.toE3 (Saddle.toE2 (d.flatten (g (e x))))
        (inner Real (M.v : E3) (g p) + t) = d.flatten (g (e x)) := by
      ext i
      fin_cases i <;> simp [Saddle.toE2, Saddle.toE3, bL5]
    apply hCO
    apply aiS t ht
    simpa only [comp_def, hlift] using hyV
end Poincare.Manifold.kG.akl.Terminal
end
end
