import PoincareCore

/-! The site's R3.H2 statement, copied word for word, proved by the library. -/

def R3H2Statement : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

theorem r3h2 : R3H2Statement := PoincareMT.R3H2

#print axioms r3h2
