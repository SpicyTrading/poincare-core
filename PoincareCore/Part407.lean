/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part402
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open M04 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : TopologicalSpace G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : ChartedSpace E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : IsManifold (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem l2s
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    (hcompact : IsCompact (univ : Set G.limit.rS.carrier))
    (a : ℝ) (hsec : ∀ x : G.limit.rS.carrier,
      ∀ u v : TangentSpace (𝓡 3) x,
        aO.afl (G.limit.flow.metric 0) x u v →
          a < (G.limit.flow.connection 0).oH x u v)
    {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ k in atTop,
      let f := bll G F R k
      let g := M13.ado
        ((F (G.subsequence k)).metric
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
      let D := M13.aol
        ((F (G.subsequence k)).connection
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
      G.exhaustion.space k = univ ∧
        f.target = connectedComponent (f G.limit.base) ∧
        ∀ x : G.limit.rS.carrier,
          (∀ u v : TangentSpace (𝓡 3) (f x),
            a * aj1 g (f x) u v ≤ D.jW (f x) u v u v) ∧
          6 * a ≤ D.aF (f x) ∧
          |D.aF (f x) - (G.limit.flow.connection 0).aF x| < eta := by
  classical
  let : CompactSpace G.limit.rS.carrier := isCompact_univ_iff.mp hcompact
  choose W hW hbound using
    xQW G P F R a hsec jh
  obtain ⟨S, _hS, hcover⟩ := isCompact_univ.elim_nhds_subcover W (fun x _ => hW x)
  have htail := (S.eventually_all).mpr (fun x _ => hbound x)
  filter_upwards [htail, l2y G F R hcompact]
    with k hk kL
  dsimp only
  refine ⟨kL.1, kL.2 0
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
    (dU0 G k), ?_⟩
  intro x
  obtain ⟨q, hq, hx⟩ : ∃ q ∈ S, x ∈ W q := by
    simpa only [mem_iUnion, exists_prop] using hcover (mem_univ x)
  exact hk q hq x hx
end PoincareMT.je
end
