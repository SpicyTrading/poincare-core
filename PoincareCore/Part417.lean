/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part414
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.je
local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X]
  [IsManifold (𝓡 3) ∞ X] [CompactSpace X]
  {V : aew.{u}} {J : Set ℝ}
private local instance (G : ab9 V J) :
    TopologicalSpace G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance (G : ab9 V J) :
    ChartedSpace E3 G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance (G : ab9 V J) :
    IsManifold (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQh
    (P : alX.{u}) (G : ab9 V J)
    (hcompact : IsCompact (univ : Set G.limit.rS.carrier))
    (gR : RiemannianMetric 3 X) (DR : aO gR)
    {i : X → G.limit.rS.carrier} (hi : ContMDiff (𝓡 3) (𝓡 3) ∞ i)
    (c : ℝ) (m : ℕ) {epsilon : ℝ}
    (hold : ∃ b : ℝ, b < epsilon ^ 2 ∧ ∀ x : X,
      aYV gR DR
        (fun y v => c * (G.limit.flow.metric 0).inner (i y)
          (mfderiv (𝓡 3) (𝓡 3) i y (v 0)) (mfderiv (𝓡 3) (𝓡 3) i y (v 1))) m x ≤ b) :
    ∃ bound : ℝ, bound < epsilon ^ 2 ∧ ∀ᶠ k in atTop, ∀ x : X,
      aYV gR DR
        (fYH (G.embedding k) i 0
          ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩ c) m x ≤ bound := by
  let C : r6 3 X 2 :=
    fun y v => c * (G.limit.flow.metric 0).inner (i y)
      (mfderiv (𝓡 3) (𝓡 3) i y (v 0)) (mfderiv (𝓡 3) (𝓡 3) i y (v 1))
  have hC : vX C :=
    (rH.fUG (G.limit.flow.metric 0) hi).const_mul c
  obtain ⟨b, hb, hbound⟩ := hold
  obtain ⟨eta, bound, jh, hstrict, aby⟩ :=
    xQw gR DR C hC m univ hb
      (fun x _ => hbound x)
  refine ⟨bound, hstrict, ?_⟩
  filter_upwards [xQx P G hcompact gR DR hi c m jh,
    jVs G hcompact] with k hk kL
  have hzero : 0 ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  have hB := pOB (G.embedding k) kL hi 0 hzero c
  exact fun x => aby _ hB (fun y _ => hk y) x (mem_univ x)
end PoincareMT.je
end
