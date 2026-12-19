/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import PoincareCore.Part116
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
open Poincare.Geometry.Euclidean
theorem qt9 (v : E3) {p q : S2}
    (h : inner Real v (p : E3) ^ 2 = inner Real v (q : E3) ^ 2) :
    aKu v p = aKu v q := by
  unfold aKu
  congr 2
  change (1 - Real.smoothTransition (4 * inner Real v (p : E3) ^ 2 - 2)) *
      (1 - inner Real v (p : E3) ^ 2) +
      Real.smoothTransition (4 * inner Real v (p : E3) ^ 2 - 2) *
        inner Real v (p : E3) ^ 2 = _
  rw [h]
  rfl
end Poincare.Manifold.kG
end
end
