/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part376
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem qx6 (data : ayn M P p e) :
    data.toalJ.flatten.symm '' data.toalJ.aqh =
      data.toalJ.flatten ⁻¹' data.toalJ.aqh := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [mem_preimage, Diffeomorph.apply_symm_apply] using hx
  · intro hy
    exact ⟨data.toalJ.flatten y, hy,
      data.toalJ.flatten.symm_apply_apply y⟩
theorem zP2 (data : ayn M P p e) :
    IsClosed (data.toalJ.flatten.symm ''
      data.toalJ.aqh) :=
  ((qwY data).image
    data.toalJ.flatten.symm.continuous).isClosed
theorem j8d (data : ayn M P p e) (i : Fin 3) :
    data.toalJ.flatten.symm '' data.toalJ.awq i =
      (fun q : S2 => data.toalJ.aa7 q) ''
        data.toalJ.a8e i := by
  unfold alJ.awq
  rw [image_image]
  simp only [Diffeomorph.symm_apply_apply]
theorem qx4 (data : ayn M P p e)
    (E : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) :
    Pairwise (fun i j : Fin 3 => Disjoint
      ((E ∘ g) '' aQL data.ends (data.labels i))
      ((E ∘ g) '' aQL data.ends (data.labels j))) := by
  intro i j hij
  have hd := data.dWm hij
  change Disjoint ((data.toalJ.flatten ∘ g) '' _)
    ((data.toalJ.flatten ∘ g) '' _) at hd
  apply disjoint_left.mpr
  rintro y ⟨q, hq, hqy⟩ ⟨r, hr, hry⟩
  have heq : g q = g r := E.injective (hqy.trans hry.symm)
  exact disjoint_left.mp hd ⟨q, hq, rfl⟩
    ⟨r, hr, congrArg data.toalJ.flatten heq.symm⟩
theorem qx5 (data : ayn M P p e) :
    Pairwise (fun i j : Fin 3 => Disjoint
      ((fun q : S2 => data.toalJ.aa7 q) ''
        data.toalJ.a8e i)
      ((fun q : S2 => data.toalJ.aa7 q) ''
        data.toalJ.a8e j)) := by
  intro i j hij
  rw [← j8d, ← j8d]
  exact (disjoint_image_iff data.toalJ.flatten.symm.injective).mpr
    (data.de4 hij)
theorem zP6 (data : ayn M P p e) (i : Fin 3)
    (aqD : inner Real (M.v : E3)
      (data.toalJ.aa7 (data.aZa i)) < data.ends.adT)
    {q : S2} (hq : q ∈ data.toalJ.a8e i) :
    inner Real (M.v : E3) (data.toalJ.aa7 q) ≤ data.ends.adT := by
  rcases f3V data i with ⟨_, heq⟩ | ⟨hh, _⟩
  · rw [heq] at hq
    exact connectedComponentIn_subset
      ((fun q : S2 => inner Real (M.v : E3) (data.toalJ.aa7 q)) ⁻¹'
        Iic data.ends.adT) (data.aZa i) hq
  · exact ((aqD.trans data.ends.bwz).not_gt hh).elim
theorem zP0 (data : ayn M P p e) (i : Fin 3)
    (aqD : data.ends.adM < inner Real (M.v : E3)
      (data.toalJ.aa7 (data.aZa i)))
    {q : S2} (hq : q ∈ data.toalJ.a8e i) :
    data.ends.adM ≤ inner Real (M.v : E3) (data.toalJ.aa7 q) := by
  rcases f3V data i with ⟨hh, _⟩ | ⟨_, heq⟩
  · exact ((hh.trans data.ends.bwz).not_gt aqD).elim
  · rw [heq] at hq
    exact connectedComponentIn_subset
      ((fun q : S2 => inner Real (M.v : E3) (data.toalJ.aa7 q)) ⁻¹'
        Ici data.ends.adM) (data.aZa i) hq
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
