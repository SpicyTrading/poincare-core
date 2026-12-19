/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part315
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem zQp
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hzero : ∀ z x, Φ 0 z x = x)
    (hΦ : ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2))
    (hΦinv : ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2))
    (χ : Real → Real) (hχ : ContDiff Real ∞ χ)
    (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y) :
    let d := data.toalJ
    ∃ τ : Real → Real, ContDiff Real ∞ τ ∧ EqOn τ χ d.I ∧
    ∃ L : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y, L y = d.flatten.symm
        (ayP Φ (τ (inner Real (M.v : E3) y)) (d.flatten y))) ∧
      (∀ y, inner Real (M.v : E3) (L y) = inner Real (M.v : E3) y) ∧
      (∀ D ∈ data.ends.caps, EqOn (L ∘ g) g (D.chart '' closedBall (0 : E2) 1)) ∧
      (∀ y, inner Real (M.v : E3) y ∈ d.I → L y = d.flatten.symm (H (d.flatten y))) ∧
      ∃ K : Set E3, IsCompact K ∧
        ∃ G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
          (∀ y ∉ K, G y = y) ∧ EqOn G id {y | y 2 ∈ d.I} ∧
          (∀ q : S2, G (H (d.flatten (g q))) = d.flatten (L (g q))) ∧
          ∀ i, G '' (H '' d.C i) =
            (d.flatten ∘ L ∘ g) '' aQL data.ends (data.labels i) := by
  let d := data.toalJ
  have hflat (y : E3) : d.flatten y 2 = inner Real (M.v : E3) y :=
    (data.bjF (data.D y)).trans (data.brz y)
  have mvT (y : E3) : inner Real (M.v : E3) (d.flatten.symm y) = y 2 := by
    rw [← hflat, d.flatten.apply_symm_apply]
  have hg' := M.tree.bhS hg
  obtain ⟨a, δa, hδa, _, qxz, mvr, _⟩ :=
    data.ends.qxA hg' (norm_eq_of_mem_sphere M.v)
  obtain ⟨b, δb, hδb, _, qxB, mvu, _⟩ :=
    data.ends.qxC hg' (norm_eq_of_mem_sphere M.v)
  have hcompact : IsCompact (range (d.flatten ∘ g)) :=
    isCompact_range (d.flatten.continuous.comp hg'.contMDiff.continuous)
  obtain ⟨τ, hτ, hτχ, L₀, hL₀, cow, zQq, zQr, K, hK, G,
    atp, dWG, hpoint, _⟩ :=
    zQe Φ hzero hΦ hΦinv χ hχ H hH
      (show a < data.ends.adT by linarith)
      (show data.ends.adM < b by linarith) hcompact
  let L := (d.flatten.trans L₀).trans d.flatten.symm
  have hL (y : E3) : L y = d.flatten.symm (L₀ (d.flatten y)) := rfl
  have ckH (q : S2) : G (H (d.flatten (g q))) = d.flatten (L (g q)) := by
    rw [hL, d.flatten.apply_symm_apply]
    exact hpoint _ ⟨q, rfl⟩
  refine ⟨τ, hτ, hτχ, L, ?_, ?_, ?_, ?_, K, hK, G, atp, dWG, ckH, ?_⟩
  · intro y
    change L y = d.flatten.symm
      (toE3 (Φ (τ (inner Real (M.v : E3) y)) (d.flatten y 2)
        (toE2 (d.flatten y))) (d.flatten y 2))
    rw [hL, hL₀, hflat]
  · intro y
    rw [hL, mvT, cow, hflat]
  · intro D hD q hq
    have cGh : d.flatten (g q) 2 ≤ a ∨ b ≤ d.flatten (g q) 2 := by
      rw [hflat]
      rcases data.ends.ezN D hD with nW | apz
      · left
        have hc := mvr ⟨⟨D, hD⟩, nW⟩
        have hh := (data.ends.lower D hD nW).fq1 hq
        dsimp only at hc
        linarith
      · right
        have hc := mvu ⟨⟨D, hD⟩, apz⟩
        have hh := (data.ends.upper D hD apz).reflected.fq1 hq
        change inner Real (M.v : E3) (arS D.avY (g q)) ≤ -D.center at hh
        rw [aWU] at hh
        dsimp only at hc
        linarith
    change L (g q) = g q
    rw [hL, zQq _ cGh, d.flatten.symm_apply_apply]
  · intro y hy
    rw [hL, zQr (by
      change d.flatten y 2 ∈ Icc data.ends.adT data.ends.adM
      rw [hflat]
      exact hy)]
  · intro i
    change G '' (H '' ((d.flatten ∘ g) '' _)) = _
    rw [image_image, image_image]
    exact image_congr (fun q _ => ckH q)
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
