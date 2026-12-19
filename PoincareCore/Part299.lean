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
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open adw Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
theorem qxb
    {v : E3} {g : S2 → E3} {B : Set Real}
    {D : adw v g B} {C : Set S2} {h : S2 → Real} {a b : Real}
    (A : aUX D C h a b)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (haD : a ≤ D.center) (hDb : D.center < b)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q)))
    {w : Real} (hw : 0 < w)
    (hconstant : ∀ t ∈ Icc (b - w) b,
      range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
        (g (A.chart (q, t)))) =
      range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
        (g (A.chart (q, b))))) :
    ∃ d u : Real, d < D.center ∧ 0 < u ∧ u < w ∧ d + u < b - u ∧
      ∃ Q : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
          (Hemisphere.Plane v) (Hemisphere.Plane v) ∞,
      ∃ S : Set E3, IsCompact S ∧
      ∃ R : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (D.aBK.trans Q.symm) '' sphere (0 : Hemisphere.Plane v) 1 =
          range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
            (g (A.chart (q, b)))) ∧
        (∀ y ∉ S, R y = y) ∧
        (∀ y, b - u / 4 ≤ inner Real v y → R y = y) ∧
        R '' (g '' A.bGK b) =
          (agE D.avY d D.scale D.aIq
            (D.aBK.trans Q.symm) '' ah3 v) ∪
          (fun x : Real × Hemisphere.Plane v => x.1 • v + (x.2 : E3)) ''
            (Icc d b ×ˢ range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
              (g (A.chart (q, b))))) := by
  obtain ⟨d, δ, hdD, hδ, T, L, hTs, hT, hTi, hTA, ju,
    a8Y, cvR, _, dqS⟩ :=
    zOc A hg haD hDb acP
  let u := min w (min (D.center - d) ((b - d) / 4)) / 2
  have hu : 0 < u := half_pos (lt_min hw
    (lt_min (sub_pos.mpr hdD) (div_pos (sub_pos.mpr (hdD.trans hDb)) (by norm_num))))
  have huw : u < w := by
    dsimp [u]
    linarith [min_le_left w (min (D.center - d) ((b - d) / 4))]
  have huD : u < D.center - d := by
    have hm := (min_le_right w (min (D.center - d) ((b - d) / 4))).trans
      (min_le_left _ _)
    dsimp [u]
    linarith
  have qxc : d + u < b - u := by
    have hm := (min_le_right w (min (D.center - d) ((b - d) / 4))).trans
      (min_le_right _ _)
    dsimp [u]
    linarith
  have hleft (t : Real) (ht : t ∈ Icc d (d + u)) :
      range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
        (g (T (q, t)))) = D.aBK '' sphere (0 : Hemisphere.Plane v) 1 :=
    a8Y t ⟨ht.1, by linarith [ht.2]⟩
  have hright (t : Real) (ht : t ∈ Icc (b - u) b) :
      range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
        (g (T (q, t)))) =
      range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
        (g (T (q, b)))) := by
    simpa only [hTA] using hconstant t ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨Q, hQ, N, _, iAD, gx5, _, zOi⟩ :=
    mvf hg D.avY hδ hu qxc
      T hTs hT hTi ju
      (fun t ht => (hleft t ht).trans (hleft d ⟨le_rfl, by linarith⟩).symm) hright
  have j72 : Q '' range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
      (g (A.chart (q, b)))) = D.aBK '' sphere (0 : Hemisphere.Plane v) 1 := by
    simpa only [hTA] using hQ.trans (hleft d ⟨le_rfl, by linarith⟩)
  have bs3 : Q.symm '' (D.aBK '' sphere (0 : Hemisphere.Plane v) 1) =
      range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
        (g (A.chart (q, b)))) := by
    rw [← j72, image_image]
    simp only [Q.symm_apply_apply, image_id']
  let J := agE D.avY 0 1 one_ne_zero Q.symm
  have j73 (t : Real) (x : Hemisphere.Plane v) :
      J (t • v + (x : E3)) = t • v + (Q.symm x : E3) := by
    have aae := (aDg D.avY).symm_apply_apply (t, x)
    have ht : inner Real v (t • v + (x : E3)) = t := congrArg Prod.fst aae
    have hx : (Hemisphere.Plane v).orthogonalProjectionOnto (t • v + (x : E3)) = x :=
      congrArg Prod.snd aae
    simp only [J, bgG, ht, hx, one_mul, zero_add]
  let lower := agE D.avY d D.scale D.aIq D.aBK ''
    ah3 v
  have epY : N '' lower = lower := by
    calc
      _ = id '' lower := by
        apply image_congr
        rintro y ⟨z, hz, rfl⟩
        apply iAD
        rw [bKP]
        have hz0 := cUy hz
        nlinarith [A.b7p]
      _ = _ := image_id _
  have zOj : J '' lower =
      agE D.avY d D.scale D.aIq
        (D.aBK.trans Q.symm) '' ah3 v := by
    rw [show lower = _ from rfl, ← image_comp]
    apply image_congr
    intro z _
    change J (agE D.avY d D.scale D.aIq D.aBK z) = _
    rw [bgG D.avY d D.scale D.aIq D.aBK,
      j73, bgG]
    rfl
  have zOk : J '' (N '' (g '' (T '' (univ ×ˢ Icc d b)))) =
      (fun x : Real × Hemisphere.Plane v => x.1 • v + (x.2 : E3)) ''
        (Icc d b ×ˢ range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
          (g (A.chart (q, b))))) := by
    rw [zOi, hleft d ⟨le_rfl, by linarith⟩, ← bs3, image_image]
    ext y
    constructor
    · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      exact ⟨(t, Q.symm x), ⟨ht, mem_image_of_mem Q.symm hx⟩, (j73 t x).symm⟩
    · rintro ⟨⟨t, _⟩, ⟨ht, x, hx, rfl⟩, rfl⟩
      exact ⟨(t, x), ⟨ht, hx⟩, j73 t x⟩
  let F := (L.trans N).trans J
  have arE (y : E3) (hy : b - u / 4 ≤ inner Real v y) : F y = y := by
    change J (N (L y)) = y
    rw [cvR y (by linarith)]
    have aae := (aDg D.avY).apply_symm_apply y
    change (inner Real v y) • v +
      ((Hemisphere.Plane v).orthogonalProjectionOnto y : E3) = y at aae
    conv_lhs => rw [← aae]
    rw [gx5 _ _ hy, j73, Q.symm_apply_apply]
    exact aae
  have esi : F '' (g '' A.bGK b) =
      (agE D.avY d D.scale D.aIq
        (D.aBK.trans Q.symm) '' ah3 v) ∪
      (fun x : Real × Hemisphere.Plane v => x.1 • v + (x.2 : E3)) ''
        (Icc d b ×ˢ range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto
          (g (A.chart (q, b))))) := by
    simp only [F, Diffeomorph.coe_trans, image_comp]
    rw [dqS, image_union, image_union, epY, zOj, zOk]
  have hK : IsCompact (g '' A.bGK b) :=
    (A.mrg haD le_rfl).image hg.contMDiff.continuous
  have hv : (innerSL Real v) v = 1 := by
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, D.avY, one_pow]
  obtain ⟨S, hS, R, hsupport, nT, hagree⟩ :=
    j63 (innerSL Real v) v hv
      (b - u / 4) F arE hK
  refine ⟨d, u, hdD, hu, huw, qxc, Q, S, hS, R, ?_, hsupport, nT,
    (image_congr hagree).trans esi⟩
  change (Q.symm ∘ D.aBK) '' sphere (0 : Hemisphere.Plane v) 1 = _
  rw [image_comp]
  exact bs3
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
