/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import PoincareCore.Part304
import PoincareCore.Part328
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
private theorem qq7
    (d : alJ M P p e) (z : Real) (x : E2) (S : Set E3) :
    Saddle.toE3 (ezP d z x) z ∈ d.flatten '' S ↔
      Saddle.toE3 x z ∈ d.frame '' S := by
  rw [zAT]
  constructor
  · rintro ⟨q, hqS, hq⟩
    have hh : q = d.frame.symm (Saddle.toE3 x z) := d.D.injective (d.frame.injective hq)
    refine ⟨q, hqS, ?_⟩
    rw [hh, d.frame.apply_symm_apply]
  · rintro ⟨q, hqS, hq⟩
    refine ⟨q, hqS, ?_⟩
    change d.frame (d.D q) = d.frame (d.D (d.frame.symm (Saddle.toE3 x z)))
    rw [← hq, d.frame.symm_apply_apply]
theorem zBN
    (d : alJ M P p e) (z : Real) (x : E2) :
    ezP d z x ∈ d.A z ↔ Saddle.toE3 x z ∈ d.frame '' range g :=
  qq7 d z x _
theorem zBO
    (d : alJ M P p e) (z : Real) (x : E2) :
    ezP d z x ∈ d.B z ↔
      Saddle.toE3 x z ∈ d.frame '' (d.aa7 '' sphere (0 : E3) 1) :=
  qq7 d z x _
end Poincare.Manifold.kG.akl.Terminal
end
end
