/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Compactness.LocallyCompact
import PoincareCore.Part410
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.je
local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X]
  [IsManifold (𝓡 3) ∞ X]
  {V : aew.{u}} {J : Set ℝ}
private local instance (G : ab9 V J) :
    TopologicalSpace G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance (G : ab9 V J) :
    ChartedSpace E3 G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance (G : ab9 V J) :
    IsManifold (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xRg
    (P : alX.{u}) (G : ab9 V J)
    (hcompact : IsCompact (univ : Set G.limit.rS.carrier))
    (gR : RiemannianMetric 3 X) (DR : aO gR)
    {i : X → G.limit.rS.carrier} (hi : ContMDiff (𝓡 3) (𝓡 3) ∞ i)
    (c : ℝ) (m : ℕ) {eta : ℝ} (jh : 0 < eta) (x : X) :
    ∃ W : Set X, W ∈ 𝓝 x ∧ ∀ᶠ k in atTop, ∀ y ∈ W,
      (∑ j ∈ Finset.range (m + 1), gR.acp
        (DR.aaC
          (fYK G i c k) j) y ^ 2) ≤ eta := by
  let a := extChartAt (𝓡 3) x
  let q := i x
  let U := a.target ∩ a.symm ⁻¹' (i ⁻¹' (extChartAt (𝓡 3) q).source)
  have hU : IsOpen U := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x)
    (hi.continuous.isOpen_preimage _ (isOpen_extChartAt_source q))
  have hxU : a x ∈ U := by
    refine ⟨mem_extChartAt_target x, ?_⟩
    change i (a.symm (a x)) ∈ (extChartAt (𝓡 3) q).source
    rw [a.left_inv (mem_extChartAt_source x)]
    exact mem_extChartAt_source q
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ a.symm U := by
    intro y hy
    exact (contMDiffWithinAt_extChartAt_symm_target x hy.1).mono inter_subset_left
  have hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) a.symm y).IsInvertible := by
    intro y hy
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) (x := x) hy.1)
  obtain ⟨g, D, U', hU', hxU', hU'U, d7⟩ :=
    gR.eT0 a.symm hU hxU hf
      (fun y hy => (hinv y hy).injective)
  obtain ⟨K, hK, hxK, b1U⟩ := exists_compact_subset hU' hxU'
  have hbound := xRh P G hcompact gR DR hi c q g D
    hU' (hf.mono hU'U) (fun y hy => hinv y (hU'U hy))
    (fun y hy v w => congrArg (fun B : E3 →L[ℝ] E3 →L[ℝ] ℝ => B v w) (d7 y hy))
    (fun y hy => (hU'U hy).2) hK b1U m jh
  let W := a.source ∩ a ⁻¹' K
  have hW : W ∈ 𝓝 x := inter_mem (extChartAt_source_mem_nhds x)
    ((continuousAt_extChartAt x).preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hxK))
  refine ⟨W, hW, ?_⟩
  filter_upwards [hbound] with k hk y hy
  simpa only [a.left_inv hy.1] using hk (a y) hy.2
theorem xQx
    [CompactSpace X]
    (P : alX.{u}) (G : ab9 V J)
    (hcompact : IsCompact (univ : Set G.limit.rS.carrier))
    (gR : RiemannianMetric 3 X) (DR : aO gR)
    {i : X → G.limit.rS.carrier} (hi : ContMDiff (𝓡 3) (𝓡 3) ∞ i)
    (c : ℝ) (m : ℕ) {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ k in atTop, ∀ y : X,
      (∑ j ∈ Finset.range (m + 1), gR.acp
        (DR.aaC
          (fYK G i c k) j) y ^ 2) ≤ eta := by
  classical
  choose W hW hbound using
    xRg P G hcompact gR DR hi c m jh
  obtain ⟨S, _hS, hcover⟩ := isCompact_univ.elim_nhds_subcover W (fun x _ => hW x)
  have htail : ∀ᶠ k in atTop, ∀ x ∈ S, ∀ y ∈ W x,
      (∑ j ∈ Finset.range (m + 1), gR.acp
        (DR.aaC
          (fYK G i c k) j) y ^ 2) ≤ eta :=
    (S.eventually_all).mpr (fun x _ => hbound x)
  filter_upwards [htail] with k hk y
  obtain ⟨x, hx, hy⟩ : ∃ x ∈ S, y ∈ W x := by
    simpa only [mem_iUnion, exists_prop] using hcover (mem_univ y)
  exact hk x hx y hy
end PoincareMT.je
end
