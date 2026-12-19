/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part392
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
noncomputable local instance afjN : NormedAddCommGroup (E3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afjO : NormedSpace ℝ (E3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afjP : NormedAddCommGroup Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afjQ : NormedSpace ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
noncomputable def iyh
    {J : Set ℝ} {L : akC.{u} J} {H : uO.{u}}
    {origin Q : ℝ} {I : Set ℝ} {W : Set L.rS.carrier}
    (e : abI H L.rS origin Q I W)
    (q : L.rS.carrier) (t c : ℝ) (phi : E3 → L.rS.carrier)
    (x : E3) : Bilin :=
  c • (nD.bJp e q t ((extChartAt (𝓡 3) q) (phi x))).bilinearComp
    (fderiv ℝ ((extChartAt (𝓡 3) q) ∘ phi) x)
    (fderiv ℝ ((extChartAt (𝓡 3) q) ∘ phi) x)
theorem pOA
    {J : Set ℝ} {L : akC.{u} J} {H : uO.{u}}
    {origin Q : ℝ} {I : Set ℝ} {W : Set L.rS.carrier}
    (e : abI H L.rS origin Q I W)
    (q : L.rS.carrier) (t c : ℝ) (ht : t ∈ I)
    {phi : E3 → L.rS.carrier} {x : E3}
    (jw : MDifferentiableAt (𝓡 3) (𝓡 3) phi x)
    (hq : phi x ∈ (extChartAt (𝓡 3) q).source) (v w : E3) :
    iyh e q t c phi x v w =
      c * e.abL t ht (phi x)
        (mfderiv (𝓡 3) (𝓡 3) phi x v) (mfderiv (𝓡 3) (𝓡 3) phi x w) := by
  exact congrArg (c * ·) (nD.jO4 e q ht jw hq v w)
section Convergence
variable (P : alX.{u}) {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : TopologicalSpace G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : ChartedSpace E3 G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : IsManifold (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
include P
theorem xQm
    (q : G.limit.rS.carrier) (t c : ℝ) (ht : t ∈ J)
    {phi : E3 → G.limit.rS.carrier} {U : Set E3} (hU : IsOpen U)
    (jw : ContMDiffOn (𝓡 3) (𝓡 3) ∞ phi U)
    (hq : MapsTo phi U (extChartAt (𝓡 3) q).source) :
    aCh
      (fun k => iyh (G.embedding k) q t c phi)
      (fun x => c • (G.limit.flow.metric t).c7 phi x) atTop U := by
  let a := (extChartAt (𝓡 3) q) ∘ phi
  have hq' : MapsTo phi U (chartAt E3 q).source := by
    simpa only [extChartAt_source] using hq
  have ha : ContDiffOn ℝ ∞ a U :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_extChartAt (x := q)).comp jw hq')
  have haU : MapsTo a U (extChartAt (𝓡 3) q).target :=
    fun x hx => (extChartAt (𝓡 3) q).map_source (hq hx)
  have hb := ix5 P G q t ht
  have hp := hb.lLo
    (aCh.constant hU ha) haU
  have hmul : ContDiff ℝ ∞ (fun B : Bilin => c • B) :=
    (ContinuousLinearMap.lsmul ℝ ℝ (E := Bilin) c).contDiff
  have abK := hp.ev6 isOpen_univ hmul.contDiffOn (fun _ _ => mem_univ _)
  apply abK.congr (fun _ _ _ => rfl)
  intro x hx
  dsimp only [Function.comp_def]
  congr 1
  ext v w
  have c9o := ((jw x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have oq : (G.limit.flow.metric t).c7
      (extChartAt (𝓡 3) q).symm (a x) = nD.bJq G.limit q t (a x) := by
    ext u v
    exact (nD.jPh (L := G.limit) q t (a x) u v).symm
  rw [oq]
  exact (nD.jO5 (L := G.limit) q t
    c9o (hq hx) v w).symm
end Convergence
end PoincareMT.je
end
