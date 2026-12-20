/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
See NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part498

/-!
# Poincaré conjecture: readable statements

The two endpoints of upstream's Comparator challenge (`Comparator/Challenge.lean` in
frenzymath/PoincareConjecture), copied word for word in Mathlib-only terms and proved from the
library. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for both.
-/

set_option autoImplicit false

open scoped Manifold ContDiff

universe u

namespace PoincareCore

/-- The standard 3-sphere, the unit sphere in `ℝ⁴`. -/
abbrev ThreeSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Smooth Poincaré: a compact, simply connected smooth 3-manifold is diffeomorphic to `S³`. -/
def SmoothPoincare : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [CompactSpace M] [SimplyConnectedSpace M],
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) M ThreeSphere ∞)

/-- Topological Poincaré: a compact, simply connected topological 3-manifold is homeomorphic
to `S³`. -/
def TopologicalPoincare : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [CompactSpace M] [SimplyConnectedSpace M], Nonempty (M ≃ₜ ThreeSphere)

theorem smoothPoincare : SmoothPoincare.{u} := PoincareMT.advD PoincareMT.advM

theorem topologicalPoincare : TopologicalPoincare.{u} := PoincareMT.topologicalPoincareSkeleton

end PoincareCore
