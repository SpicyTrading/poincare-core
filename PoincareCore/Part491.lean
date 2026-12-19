/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part490
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Topology ContDiff Manifold
namespace PoincareMT
open M64 M64.aES
theorem ubM
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {a b : ℝ} {F : bY n M (Icc a b)} (G : bbY F) :
    k6p G := by
  intro _hn r hr
  obtain ⟨mu, hmu, mK⟩ := otn
    (7 / 800) (r / 4) G.K0 (by norm_num) (by norm_num) (div_pos hr (by norm_num))
  refine ⟨mu / 2, half_pos hmu, ?_⟩
  intro circumference hc
  dsimp only
  intro time ht ad9 agM hp0 hp1 hg0 hg1 a5p bku uj aqn A aeW
  let P := G.product circumference hc
  let : Fact (0 < circumference) := ⟨hc⟩
  obtain ⟨Q⟩ := uwX P
  by_contra cs0
  have o8 : 0 < (3 / 4 : ℝ) * aik P.flow (fun y _ => ad9 y) time -
      aik P.flow (fun y _ => agM y) time := sub_pos.mpr (lt_of_not_ge cs0)
  let gap := (3 / 4 : ℝ) * aik P.flow (fun y _ => ad9 y) time -
    aik P.flow (fun y _ => agM y) time
  let epsilon := min (mu / 4) (gap / 4)
  have hepsilon : 0 < epsilon :=
    lt_min (div_pos hmu (by norm_num)) (div_pos o8 (by norm_num))
  obtain ⟨S⟩ := uwY P Q ht hg0 hg1 hp0 hp1
    a5p bku A hr uj aqn hepsilon
  have cQ : S.separated.minimum.area < mu := by
    have hA := S.uwZ
    have he : epsilon ≤ mu / 4 := min_le_left _ _
    linarith
  have hsec (p : Q.charts.Point) (u v : TangentSpace (𝓡 ((n + 1) + 1)) p) :
      (Q.flow.connection time).oH p u v ≤ G.K0 :=
    (le_abs_self _).trans
      (ove P Q G.nonnegative.1 G.bounds ht p u v)
  have h := uw0 S ht hr hepsilon
    (uw1 S) hsec mK cQ
  have he : epsilon ≤ gap / 4 := min_le_right _ _
  dsimp only [gap] at he
  linarith
end PoincareMT
end
end
