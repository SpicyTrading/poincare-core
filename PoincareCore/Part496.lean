/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part495
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
theorem advM
    (M : Type u) [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [T3Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [SimplyConnectedSpace M] :
    ∃ N : aPs (M := M), Nonempty (ntt N) := by
  classical
  obtain ⟨N0⟩ := sEM (M := M)
  let A25 : aKf.{u} := Classical.choice gF0
  let P48 : btn.{u} :=
    { m11 := fOK 3
      m12 := etr 3
      m13 := cIH 3
      m31 := pBk
      m32 := pBl
      m33 := lJB
      m36 := pBv
      m43 := pUY }
  let bWT := u1v.{u}
  let ag7 := u1n (Classical.choose bWT) sG4
  let aoN := ucj.{u}
  let ari := tQf ag7.toaVC aoN
  let bAs := advN ag7.toaVC
    gl3 ari
  obtain ⟨G, L, ⟨E⟩⟩ :=
    uZ4 A25 rawLocalSurgeryTopology
      yup ywU oML
      x9i (jA3 ⟨aXQ, ⟨A25⟩⟩)
      wNx w2B
      pBv wAZ
      (ipE 3).generalized
      pUY xeK
      wAW xlc
      yhR P48
      yJo yJm wA5
      ac5I z3Q aakq x8B
      x8Q bWT ag7 aoN ari gl3 bAs
      advO advP u1z N0.data
      (advQ (M := M))
  obtain ⟨I, _hI⟩ := advJ G L E
  exact ⟨N0.data, ⟨I⟩⟩
theorem advR : Nonempty (ntw.{u}) := by
  have bnV : ggV.{u} := advD advM
  have advS : gNu.{u} :=
    advH aaku advK
      bnV advG
  exact advB bnV advS
end PoincareMT
end
