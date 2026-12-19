/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part233
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem qAu
    (L : List (adw v g B)) {c : Real} (hc : c ∈ B) :
    ∃ ε : Real, 0 < ε ∧
      (∀ D ∈ L, ∀ x ∈ closedBall (0 : E2) 1,
        ε < |inner Real v (D.parametrization x) - c|) ∧
      ∀ D ∈ L, ε < |D.center - c| := by
  classical
  let K : Set Real := ⋃ D ∈ L,
    (fun x : E2 => inner Real v (D.parametrization x)) '' closedBall 0 1
  have hfinite : {D : adw v g B | D ∈ L}.Finite := by
    simpa only [List.coe_toFinset] using L.toFinset.finite_toSet
  have hK : IsCompact K := hfinite.isCompact_biUnion (fun D _ =>
    (isCompact_closedBall 0 1).image
      ((innerSL Real v).continuous.comp D.da6.continuous))
  have hcK : c ∈ Kᶜ := by
    intro hmem
    obtain ⟨D, _, x, hx, hxc⟩ := mem_iUnion₂.mp hmem
    change inner Real v (D.parametrization x) = c at hxc
    exact D.gN5 x hx (hxc.symm ▸ hc)
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hcK)
  have hsep (D : adw v g B) (hD : D ∈ L)
      (x : E2) (hx : x ∈ closedBall 0 1) :
      δ / 2 < |inner Real v (D.parametrization x) - c| := by
    by_contra! hnot
    apply bxD (show inner Real v (D.parametrization x) ∈ ball c δ by
      rw [mem_ball, Real.dist_eq]
      linarith)
    exact mem_iUnion_of_mem D (mem_iUnion_of_mem hD (mem_image_of_mem _ hx))
  refine ⟨δ / 2, half_pos hδ, hsep, ?_⟩
  intro D hD
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr zero_le_one
  have h := hsep D hD x (sphere_subset_closedBall hx)
  rwa [D.dWK x hx] at h
end Poincare.Manifold.kG.adw
end
end
