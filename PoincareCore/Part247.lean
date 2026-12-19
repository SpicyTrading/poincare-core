/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part241
import PoincareCore.Part237
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem zXo (D : adw v g B)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {a ε : Real} (hε : 0 < ε) (hεa : ε < a) (hε1 : ε < 1-a) :
    ∃ (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2)
      (T : OpenPartialHomeomorph (S1 × Real) S2),
      T.source = univ ×ˢ Ioo (-ε) ε ∧
      ContMDiffOn Iprod (𝓡 2) ∞ T T.source ∧
      ContMDiffOn (𝓡 2) Iprod ∞ T.symm T.target ∧
      (∀ q t, t ∈ Ioo (-ε) ε →
        g (T (q, t)) = (D.center+D.scale*(a+t)) • v +
          (D.aBK (J.symm (q : E2)) : E3)) ∧
      (∀ q t, t ∈ Ioo (-ε) ε → T (q, t) ∈ D.chart '' ball (0 : E2) 1) ∧
      range (fun q : S1 => T (q, 0)) =
        (D.chart '' closedBall (0 : E2) 1) ∩
          {p : S2 | (inner Real v (g p)-D.center)/D.scale = a} := by
  obtain ⟨J, F, hFs, hF, hFi, oA, htarget, lU⟩ :=
    D.mwY hg (δ := |D.scale|/2) le_rfl
  have hbound : |D.scale * (a - 1/2)| + |D.scale| * ε < |D.scale| / 2 := by
    rw [abs_mul]
    have habs : |a-1/2|+ε < (1/2 : Real) := by
      rcases le_total a (1/2 : Real) with ha | ha
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith)]
        linarith
    nlinarith [abs_pos.mpr D.aIq]
  obtain ⟨T, hTs, hT, hTi, hTF⟩ := iIA
    F hF hFi hFs (D.scale*(a-1/2)) D.scale D.aIq hε hbound
  have htF {t : Real} (ht : t ∈ Ioo (-ε) ε) :
      D.scale*(a-1/2)+D.scale*t ∈ Ioo (-(|D.scale|/2)) (|D.scale|/2) := by
    apply abs_lt.mp
    calc
      |D.scale*(a-1/2)+D.scale*t| ≤ |D.scale*(a-1/2)|+|D.scale*t| := abs_add_le _ _
      _ = |D.scale * (a-1/2)| + |D.scale| * |t| := by rw [abs_mul D.scale t]
      _ ≤ |D.scale * (a-1/2)| + |D.scale| * ε :=
        add_le_add_right (mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le (abs_nonneg _)) _
      _ < |D.scale|/2 := hbound
  have lB (t : Real) : D.center+D.scale/2+(D.scale*(a-1/2)+D.scale*t) =
      D.center+D.scale*(a+t) := by ring
  have f4e (q : S1) (t : Real) (ht : t ∈ Ioo (-ε) ε) :
      g (T (q, t)) = (D.center+D.scale*(a+t)) • v +
        (D.aBK (J.symm (q : E2)) : E3) := by
    rw [hTF, oA q _ (htF ht), lB]
  have bt2 (q : S1) (t : Real) (ht : t ∈ Ioo (-ε) ε) :
      T (q, t) ∈ D.chart '' ball (0 : E2) 1 := by
    rw [hTF]
    apply lU
    exact F.map_source (by rw [hFs]; exact ⟨mem_univ _, htF ht⟩)
  have ht0 : (0 : Real) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  refine ⟨J, T, hTs, hT, hTi, f4e, bt2, ?_⟩
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨image_mono ball_subset_closedBall (bt2 q 0 ht0), ?_⟩
    change (inner Real v (g (T (q, 0)))-D.center)/D.scale = a
    rw [f4e q 0 ht0]
    have hh : inner Real v ((D.center+D.scale*(a+0)) • v +
        (D.aBK (J.symm (q : E2)) : E3)) = D.center+D.scale*a := by
      simpa only [Poincare.Geometry.Euclidean.glm, add_zero] using
        Poincare.Geometry.Euclidean.cF8
        D.avY (D.center+D.scale*(a+0), D.aBK (J.symm (q : E2)))
    rw [hh, add_sub_cancel_left, mul_div_cancel_left₀ a D.aIq]
  · rintro ⟨hpD, aVM⟩
    have hh : inner Real v (g p) = D.center+D.scale*a := by
      have hz := (div_eq_iff D.aIq).mp aVM
      linarith
    have hpF : p ∈ F.target := by
      rw [htarget]
      refine ⟨hpD, ?_⟩
      change |inner Real v (g p)-(D.center+D.scale/2)| < |D.scale|/2
      rw [hh, show D.center+D.scale*a-(D.center+D.scale/2) = D.scale*(a-1/2) by ring]
      have := htF ht0
      simpa only [mul_zero, add_zero] using abs_lt.mpr this
    let z := F.symm p
    have hzs : z ∈ F.source := F.map_target hpF
    have cuF : z.2 = D.scale*(a-1/2) := by
      have c3b := congrArg (inner Real v) (oA z.1 z.2 (hFs ▸ hzs).2)
      have hright : F (z.1,z.2) = p := F.right_inv hpF
      rw [hright] at c3b
      have hrhs : inner Real v ((D.center+D.scale/2+z.2) • v +
          (D.aBK (J.symm (z.1 : E2)) : E3)) = D.center+D.scale/2+z.2 := by
        simpa only [Poincare.Geometry.Euclidean.glm] using
          Poincare.Geometry.Euclidean.cF8 D.avY
            (D.center+D.scale/2+z.2, D.aBK (J.symm (z.1 : E2)))
      rw [hrhs, hh] at c3b
      linarith
    refine ⟨z.1, ?_⟩
    change T (z.1, 0) = p
    rw [hTF, mul_zero, add_zero, ← cuF]
    exact F.right_inv hpF
end Poincare.Manifold.kG.adw
end
end
