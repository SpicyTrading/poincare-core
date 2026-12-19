/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part275
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private theorem zXi
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {h : X → Real} (hh : Continuous h) {c ε : Real} (hε : 0 < ε)
    (aQl : ∀ η : Real, 0 < η → η ≤ ε →
      IsPreconnected (h ⁻¹' Icc (c - η) (c + η))) :
    IsPreconnected (h ⁻¹' {c}) := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_singleton.preimage hh)]
  intro U V hU hV hcover hdis
  obtain ⟨Uo, Vo, hUo, hVo, qAD, qAE, mxk⟩ := normal_separation hU hV hdis
  let K := h '' (Uo ∪ Vo)ᶜ
  have hK : IsCompact K := (hUo.union hVo).isClosed_compl.isCompact.image hh
  have hcK : c ∈ Kᶜ := by
    rintro ⟨x, hx, hxc⟩
    exact hx ((hcover hxc).imp (fun h => qAD h) (fun h => qAE h))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hcK)
  let η := min ε (δ / 2)
  have hη : 0 < η := lt_min hε (half_pos hδ)
  have hηε : η ≤ ε := min_le_left _ _
  have hηδ : η < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have zXj : h ⁻¹' Icc (c - η) (c + η) ⊆ Uo ∪ Vo := by
    intro x hx
    by_contra hxnot
    apply hball (show h x ∈ ball c δ from ?_) (mem_image_of_mem h hxnot)
    rw [mem_ball, Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans_lt hηδ
  have ao2 : h ⁻¹' {c} ⊆ h ⁻¹' Icc (c - η) (c + η) := by
    intro x hx
    change h x = c at hx
    rw [mem_preimage, hx]
    exact ⟨by linarith, by linarith⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp (aQl η hη hηε) Uo Vo hUo hVo
      zXj (by rw [mxk.inter_eq, inter_empty]) with hleft | hright
  · left
    intro x hx
    rcases hcover hx with hxU | hxV
    · exact hxU
    · exact False.elim (Set.disjoint_left.mp mxk (hleft (ao2 hx)) (qAE hxV))
  · right
    intro x hx
    rcases hcover hx with hxU | hxV
    · exact False.elim (Set.disjoint_left.mp mxk (qAD hxU) (hright (ao2 hx)))
    · exact hxV
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace ama
variable {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
include hg hP adJ hp hc
theorem zXk :
    ∃ ε : Real, 0 < ε ∧ ∀ η : Real, 0 < η → η ≤ ε →
      IsConnected ((fun q => inner Real (M.v : E3) (g q)) ⁻¹'
        Icc (inner Real (M.v : E3) (g p) - η) (inner Real (M.v : E3) (g p) + η)) := by
  obtain ⟨ε₁, hε₁, frH⟩ := M.qAy hg P hP adJ hp hc
  obtain ⟨ε₂, hε₂, zXl, _⟩ :=
    M.qAC hg P hP adJ hp hc
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro η hη hηε
  obtain ⟨A, jG, j4⟩ := frH η hη (hηε.trans (min_le_left _ _))
  have hη₂ : η ≤ ε₂ := hηε.trans (min_le_right _ _)
  have zXm : (fun q => inner Real (M.v : E3) (g q)) ⁻¹'
      Icc (inner Real (M.v : E3) (g p) - η) (inner Real (M.v : E3) (g p) + η) ⊆ P.core := by
    intro q hq
    apply interior_subset (zXl ?_)
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have agG : A.f3a = (fun q => inner Real (M.v : E3) (g q)) ⁻¹'
      Icc (inner Real (M.v : E3) (g p) - η) (inner Real (M.v : E3) (g p) + η) := by
    ext q
    constructor
    · rintro ⟨hqC, hqh⟩
      change A.height q ∈ Icc A.adT A.adM at hqh
      rwa [jG, j4, (A.cUo q hqC).eq_of_nhds] at hqh
    · intro hq
      have hqC := zXm hq
      refine ⟨hqC, ?_⟩
      change A.height q ∈ Icc A.adT A.adM
      rwa [jG, j4, (A.cUo q hqC).eq_of_nhds]
  refine ⟨⟨p, ?_⟩, ?_⟩
  · exact ⟨by linarith, by linarith⟩
  · rw [← agG]
    exact A.zW5 (P.cKi adJ).isPreconnected P.dfq
theorem zXn :
    IsConnected {q | inner Real (M.v : E3) (g q) = inner Real (M.v : E3) (g p)} := by
  obtain ⟨ε, hε, aQl⟩ := M.zXk hg P hP adJ hp hc
  refine ⟨⟨p, rfl⟩, ?_⟩
  exact zXi
    ((innerSL Real (M.v : E3)).continuous.comp (M.tree.bhS hg).contMDiff.continuous)
    hε (fun η hη hηε => (aQl η hη hηε).isPreconnected)
theorem zXe :
    connectedComponentIn
        {q | inner Real (M.v : E3) (g q) = inner Real (M.v : E3) (g p)} p =
      {q | inner Real (M.v : E3) (g q) = inner Real (M.v : E3) (g p)} :=
  (M.zXn hg P hP adJ hp hc).isPreconnected.connectedComponentIn rfl
end ama
end Poincare.Manifold.kG
end
end
