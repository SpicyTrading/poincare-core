/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part214
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace Reverse
end Reverse
namespace aAp
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem j8A
    {y : E3} (hy : y ∈ range (fun p => S.D (f p)))
    (r8 : (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' closedBall 0 1)
    (ju : |inner Real v y - c| ≤ 2 * S.a) :
    (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1 := by
  let t := inner Real v y - c
  have ht : t ∈ Icc (-(2 * S.a)) (2 * S.a) := abs_le.mp ju
  obtain ⟨z, hz, hzy⟩ := r8
  have efi : y ∈
      (fun x : Hemisphere.Plane v => (c + t) • v + (S.A x : E3)) '' closedBall 0 1 := by
    refine ⟨z, hz, ?_⟩
    have heq := (Poincare.Geometry.Euclidean.aDg S.avY).apply_symm_apply y
    change inner Real v y • v +
      ((Hemisphere.Plane v).orthogonalProjectionOnto y : E3) = y at heq
    rw [← hzy] at heq
    rw [show c + t = inner Real v y by dsimp [t]; ring]
    exact heq
  obtain ⟨p, ⟨q, rfl⟩, hqy⟩ := (S.iHV t ht) ▸
    (show y ∈ ((fun x : Hemisphere.Plane v => (c + t) • v + (S.A x : E3)) ''
      closedBall 0 1) ∩ range (fun p => S.D (f p)) from ⟨efi, hy⟩)
  change S.D (f (S.T (q, t))) = y at hqy
  rw [← hqy, S.cylinder q t ⟨by linarith [ht.1, S.bgd, S.a_pos],
    by linarith [ht.2, S.bgd, S.a_pos]⟩, S.dGY]
  simp [Hemisphere.Plane,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
end aAp
end Poincare.Manifold.kG
end
end
