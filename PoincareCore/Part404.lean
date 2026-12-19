/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part395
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
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : TopologicalSpace G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : ChartedSpace E₃ G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : IsManifold (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQq
    (P : alX.{u}) (N : d9 (G.limit.flow.metric 0))
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹)
    {K : Set G.limit.rS.carrier} (hK : IsCompact K) (hNK : N.carrier ⊆ K)
    {rho : ℝ} (jD : 0 < rho) :
    ∀ᶠ k in atTop, K ⊆ G.exhaustion.space k ∧
      ∀ (q : aZ) (z : ℝ), z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh
              (avJ (G.embedding k) N.cO 0)
              (chartAt E₂ q) y i l -
            vh
              (oP (G.limit.flow.metric 0) N.cO)
              (chartAt E₂ q) y i l) (0, z)‖ < rho := by
  classical
  let B (k : ℕ) (q : aZ) (z : ℝ) : Prop :=
    ∀ j ≤ m, ∀ i l : Fin 3,
      ‖iteratedFDeriv ℝ j (fun y =>
        vh
            (avJ (G.embedding k) N.cO 0)
            (chartAt E₂ q) y i l -
          vh
            (oP (G.limit.flow.metric 0) N.cO)
            (chartAt E₂ q) y i l) (0, z)‖ < rho
  have hlocal (a : G.limit.rS.carrier) :
      ∃ U : Set G.limit.rS.carrier, U ∈ 𝓝 a ∧
        ∀ᶠ k in atTop, ∀ (q : aZ) (z : ℝ),
          z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → N.cO (q, z) ∈ U → B k q z := by
    let c := extChartAt (𝓡 3) a
    obtain ⟨H, hH, haH, hHt⟩ := exists_compact_subset
      (isOpen_extChartAt_target (I := 𝓡 3) a) (mem_extChartAt_target (I := 𝓡 3) a)
    let U := c.source ∩ c ⁻¹' H
    have hU : U ∈ 𝓝 a := inter_mem (extChartAt_source_mem_nhds (I := 𝓡 3) a)
      ((continuousAt_extChartAt (I := 𝓡 3) a).preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp haH))
    refine ⟨U, hU, ?_⟩
    filter_upwards [xQr G P N m hm
      a hH hHt jD] with k hk q z hz hx
    exact hk q z hz hx.1 hx.2
  choose U hU hbound using hlocal
  obtain ⟨S, _hS, hcover⟩ := hK.elim_nhds_subcover U (fun a _ => hU a)
  obtain ⟨j0, hj0⟩ := G.aoZ hK
  filter_upwards [S.eventually_all.mpr (fun a _ => hbound a), eventually_ge_atTop j0]
    with k hk hjk
  refine ⟨hj0.trans (G.exhaustion.avu hjk), ?_⟩
  intro q z hz
  obtain ⟨a, haS, hxa⟩ : ∃ a ∈ S, N.cO (q, z) ∈ U a := by
    simpa only [mem_iUnion, exists_prop] using hcover (hNK (N.a4z hz))
  exact hk a haS q z hz hxa
end PoincareMT.je
end
