/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part464
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e2 : cZ := EuclideanSpace.single (2 : Fin 3) 1
variable {g : RiemannianMetric 3 cZ} (D : aO g)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
include nY
private theorem xdK
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : cZ) :
    D.e4 0 (aav A u) (aav A v) = D.e4 0 u v := by
  let F := fmo A
  have hF : ame g g F 1 := by
    intro y a b
    change g.inner (aav A y)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) y a)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) y b) = _
    simpa only [one_mul] using nY A y a b
  have h := M13.cGE g g F 1 zero_lt_one hF D D 0 u v
  let R (x a b : cZ) := D.e4 x a b
  change R (aav A 0)
    (mfderiv (𝓡 3) (𝓡 3) (aav A) 0 u)
    (mfderiv (𝓡 3) (𝓡 3) (aav A) 0 v) = R 0 u v at h
  rw [cJG] at h
  change R (Matrix.toEuclideanLin A.1 0)
    (aav A u) (aav A v) = R 0 u v at h
  rw [map_zero] at h
  exact h
private theorem xdL
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : cZ) :
    g.inner 0 (aav A u) (aav A v) = g.inner 0 u v := by
  have h := nY A 0 u v
  let B (x a b : cZ) := g.inner x a b
  change B (aav A 0)
    (mfderiv (𝓡 3) (𝓡 3) (aav A) 0 u)
    (mfderiv (𝓡 3) (𝓡 3) (aav A) 0 v) = B 0 u v at h
  rw [cJG] at h
  change B (Matrix.toEuclideanLin A.1 0)
    (aav A u) (aav A v) = B 0 u v at h
  rw [map_zero] at h
  exact h
theorem w8D (u v : cZ) :
    D.e4 0 u u * g.inner 0 v v = D.e4 0 v v * g.inner 0 u u := by
  have hdiag (w : cZ) :
      D.e4 0 w w = ‖w‖ ^ 2 * D.e4 0 e2 e2 ∧
        g.inner 0 w w = ‖w‖ ^ 2 * g.inner 0 e2 e2 := by
    obtain ⟨A, hA⟩ := fmm w
    have hR := xdK D nY A (‖w‖ • e2) (‖w‖ • e2)
    have hG := xdL nY A (‖w‖ • e2) (‖w‖ • e2)
    rw [hA] at hR hG
    constructor
    · change M13.a9V D 0 w w = _
      change M13.a9V D 0 w w =
        M13.a9V D 0 (‖w‖ • e2) (‖w‖ • e2) at hR
      rw [hR]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, M13.cGF]
      ring
    · rw [hG]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
  rw [(hdiag u).1, (hdiag v).1, (hdiag u).2, (hdiag v).2]
  ring
end PoincareMT.lN.Uniqueness
end
