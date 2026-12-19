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
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.je
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
noncomputable local instance afj6 : NormedAddCommGroup (E3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afj7 : NormedSpace ℝ (E3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance roundLocalBilinearGroup : NormedAddCommGroup Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afj8 : NormedSpace ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
variable {X : Type v} [TopologicalSpace X] [ChartedSpace E3 X]
  [IsManifold (𝓡 3) ∞ X]
  {V : aew.{u}} {J : Set ℝ}
private local instance (G : ab9 V J) :
    TopologicalSpace G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance (G : ab9 V J) :
    ChartedSpace E3 G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance (G : ab9 V J) :
    IsManifold (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
noncomputable def fYK
    (G : ab9 V J) (i : X → G.limit.rS.carrier)
    (c : ℝ) (k : ℕ) : r6 3 X 2 :=
  fun x v => fYH (G.embedding k) i 0
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩ c x v -
      c * (G.limit.flow.metric 0).inner (i x)
        (mfderiv (𝓡 3) (𝓡 3) i x (v 0)) (mfderiv (𝓡 3) (𝓡 3) i x (v 1))
theorem xRi
    (G : ab9 V J) {i : X → G.limit.rS.carrier}
    (hi : ContMDiff (𝓡 3) (𝓡 3) ∞ i) (c : ℝ) (k : ℕ)
    (hk : G.exhaustion.space k = univ) :
    vX (fYK G i c k) :=
  (pOB (G.embedding k) hk hi 0
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩ c).sub
      ((rH.fUG (G.limit.flow.metric 0) hi).const_mul c)
theorem xRh
    (P : alX.{u}) (G : ab9 V J)
    (hcompact : IsCompact (univ : Set G.limit.rS.carrier))
    (gR : RiemannianMetric 3 X) (DR : aO gR)
    {i : X → G.limit.rS.carrier} (hi : ContMDiff (𝓡 3) (𝓡 3) ∞ i)
    (c : ℝ) (q : G.limit.rS.carrier)
    (g : RiemannianMetric 3 E3) (D : aO g)
    {f : E3 → X} {U K : Set E3} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ a b : E3,
      g.inner y a b = gR.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y a)
        (mfderiv (𝓡 3) (𝓡 3) f y b))
    (hq : MapsTo (i ∘ f) U (extChartAt (𝓡 3) q).source)
    (hK : IsCompact K) (hKU : K ⊆ U) (m : ℕ)
    {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ k in atTop, ∀ x ∈ K,
      (∑ j ∈ Finset.range (m + 1), gR.acp
        (DR.aaC
          (fYK G i c k) j) (f x) ^ 2) ≤ eta := by
  have jw : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (i ∘ f) U := hi.comp_contMDiffOn hf
  have hconv := xQm P G q 0 c
    G.limit.zero_mem hU jw hq
  obtain ⟨bound, hbound, htail⟩ :=
    xQz g D hconv hK hKU m jh
  filter_upwards [htail, jVs G hcompact] with k hk kL
  have hzero : 0 ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  have hB := xQ0 (G.embedding k) kL q 0 c hzero
    hU jw hq
  have hT := xRi G hi c k kL
  intro x hx
  have yA : ∀ y ∈ U, ∀ v : Fin 2 → E3,
      iyh (G.embedding k) q 0 c (i ∘ f) y (v 0) (v 1) -
        (c • (G.limit.flow.metric 0).c7 (i ∘ f) y) (v 0) (v 1) =
      fYK G i c k (f y)
        (fun a => mfderiv (𝓡 3) (𝓡 3) f y (v a)) := by
    intro y hy v
    have hf' := ((hf y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hi' := hi.mdifferentiableAt (x := f y) (by simp)
    rw [xQZ (G.embedding k) q 0 c hzero
      hi' hf' (hq hy)]
    change _ - c * (G.limit.flow.metric 0).inner _
        (mfderiv (𝓡 3) (𝓡 3) (i ∘ f) y (v 0))
        (mfderiv (𝓡 3) (𝓡 3) (i ∘ f) y (v 1)) = _
    rw [mfderiv_comp y hi' hf']
    rfl
  have heq := xQA g D gR DR hU hf hinv d7
    hB hconv.smooth (fYK G i c k) hT yA m (hKU hx)
  exact (heq ▸ hk x hx).trans hbound.le
end PoincareMT.je
end
