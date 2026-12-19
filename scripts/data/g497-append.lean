theorem PoincareMT.R3H2 :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun M _ _ _ _ _ =>
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  PoincareMT.topologicalPoincareSkeleton _
