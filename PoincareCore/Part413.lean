/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part409
import PoincareCore.Part406
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : TopologicalSpace G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : ChartedSpace E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : IsManifold (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQC
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    (N : d9 (G.limit.flow.metric 0))
    (aeS : N.connection = G.limit.flow.connection 0)
    {K : Set G.limit.rS.carrier} (hK : IsCompact K) (hNK : N.carrier ⊆ K) :
    ∀ᶠ k in atTop,
      let f := bll G F R k
      let g := M13.ado
        ((F (G.subsequence k)).metric
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
      let D := M13.aol
        ((F (G.subsequence k)).connection
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
      K ⊆ G.exhaustion.space k ∧ 0 < D.aF (f N.center) ∧
        acF N.epsilon 0 (fun z v w =>
          D.aF (f N.center) *
            oP g (f ∘ N.cO) z v w) := by
  let D0 : abl := fun z v w => N.scale⁻¹ ^ 2 *
    oP (G.limit.flow.metric 0) N.cO z v w
  obtain ⟨rho, jD, sigma, oO, dqv, aC5⟩ :=
    pHu N.epsilon_pos D0 N.aj0.close
  let eta := sigma / N.scale ^ 2
  have jh : 0 < eta := div_pos oO (sq_pos_of_pos N.iO)
  filter_upwards [xQD G P F R N hK hNK jD,
    pOC G P F R hK jh] with k hj ha
  let f := bll G F R k
  let g := M13.ado
    ((F (G.subsequence k)).metric
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
    (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
  let D := M13.aol
    ((F (G.subsequence k)).connection
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
    (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
  let B : abl := fun z v w => N.scale⁻¹ ^ 2 *
    oP g (f ∘ N.cO) z v w
  let beta := N.scale ^ 2 * D.aF (f N.center)
  have hcenter : N.center ∈ K := hNK (N.abQ N.aay)
  have hscalar : |D.aF (f N.center) -
      N.connection.aF N.center| ≤ eta := by
    rw [aeS]
    exact (norm_fst_le _).trans (ha.2 N.center hcenter)
  have hnormal : N.scale ^ 2 * N.connection.aF N.center = 1 := by
    rw [N.aye, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg N.aiy.le, ← Real.sqrt_eq_rpow, inv_pow,
      Real.sq_sqrt N.aiy.le, inv_mul_cancel₀ N.aiy.ne']
  have aam : |beta - 1| ≤ sigma := by
    have heq : beta - 1 = N.scale ^ 2 *
        (D.aF (f N.center) - N.connection.aF N.center) := by
      dsimp only [beta]
      rw [mul_sub, hnormal]
    rw [heq, abs_mul, abs_of_pos (sq_pos_of_pos N.iO)]
    apply (mul_le_mul_of_nonneg_left hscalar (sq_nonneg _)).trans_eq
    dsimp only [eta]
    field_simp [N.iO.ne']
  have iu4 : 0 < beta := by
    have h := (abs_le.mp (aam.trans dqv)).1
    linarith
  have hR : 0 < D.aF (f N.center) :=
    (mul_pos_iff_of_pos_left (sq_pos_of_pos N.iO)).mp iu4
  have lZ : acF N.epsilon 0 (fun z v w => beta * B z v w) :=
    aC5 B hj.2.1 hj.2.2 beta aam
  refine ⟨hj.1, hR, lZ.congr_cylinder ?_⟩
  intro z _ v w
  change (N.scale ^ 2 * D.aF (f N.center)) *
    (N.scale⁻¹ ^ 2 * oP g (f ∘ N.cO) z v w) =
      D.aF (f N.center) * oP g (f ∘ N.cO) z v w
  field_simp [N.iO.ne']
end PoincareMT.je
end
