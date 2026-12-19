/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part165
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
theorem zSh {v : E3} (hv : ‖v‖ = 1)
    {f : S2 → E3} (hf : Injective f) (K : Set S2) (b : Real) {s : Real} (hs : 0 < s)
    (γ : S1 → Hemisphere.Plane v)
    (B : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (hB : B '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (fq : ∀ q, b • v + (γ q : E3) ∈ f '' K)
    (hrange : range f = f '' K ∪
      agE hv b s hs.ne' B '' ah3 v) :
    ∀ p ∉ K, b < inner Real v (f p) := by
  intro p hp
  have hmem : f p ∈ f '' K ∪
      agE hv b s hs.ne' B '' ah3 v := by
    rw [← hrange]
    exact mem_range_self p
  rcases hmem with ⟨q, hq, he⟩ | ⟨z, hz, he⟩
  · exact (hp ((hf he) ▸ hq)).elim
  have hzh := cUy hz
  have ju : inner Real v (f p) = b + s * inner Real v z := by
    rw [← he, bKP]
  by_contra hn
  have hz0 : inner Real v z = 0 := by
    have hh := le_of_not_gt hn
    rw [ju] at hh
    nlinarith
  have hnorm : ‖(Hemisphere.Plane v).orthogonalProjectionOnto z‖ = 1 :=
    ((gOX hv (by rw [hz0]; norm_num)).mp hz).2
  have a5y : B ((Hemisphere.Plane v).orthogonalProjectionOnto z) ∈ range γ := by
    rw [← hB]
    exact ⟨_, mem_sphere_zero_iff_norm.mpr hnorm, rfl⟩
  obtain ⟨q, hq⟩ := a5y
  have hfp : f p = b • v + (γ q : E3) := by
    rw [← he, bgG, hz0, mul_zero, add_zero, ← hq]
  obtain ⟨x, hx, hxf⟩ := fq q
  have hxp : x = p := hf (hxf.trans hfp.symm)
  exact hp (hxp ▸ hx)
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Reverse
open Poincare.Geometry.Euclidean
private abbrev E3 := EuclideanSpace Real (Fin 3)
def cUD {v : E3} (hv : ‖v‖ = 1) :
    Diffeomorph 𝓘(Real, Hemisphere.Plane v × Real) (𝓡 3)
      (Hemisphere.Plane v × Real) E3 ∞ :=
  ((ContinuousLinearEquiv.prodComm Real (Hemisphere.Plane v) Real).trans
    (aDg hv)).toDiffeomorph
@[simp] theorem zU4 {v : E3} (hv : ‖v‖ = 1)
    (p : Hemisphere.Plane v × Real) :
    cUD hv p = p.2 • v + (p.1 : E3) := rfl
@[simp] theorem gO2 {v : E3} (hv : ‖v‖ = 1)
    (p : Hemisphere.Plane v × Real) : inner Real v (cUD hv p) = p.2 :=
  cF8 hv _
@[simp] theorem j8F {v : E3} (hv : ‖v‖ = 1)
    (p : Hemisphere.Plane v × Real) :
    (Hemisphere.Plane v).orthogonalProjectionOnto (cUD hv p) = p.1 := by
  rw [zU4]
  simp
def frF {v : E3} (hv : ‖v‖ = 1) : Set (Hemisphere.Plane v × Real) :=
  cUD hv ⁻¹' ah3 v
theorem zU0 {v : E3} (hv : ‖v‖ = 1) :
    IsCompact (frF hv) := by
  have hN : IsCompact (ah3 v) := by
    apply IsCompact.image
      ((isClosed_le continuous_const ((innerSL Real v).continuous.comp continuous_subtype_val)).isCompact)
    exact (gOv v).continuous.smul continuous_subtype_val
  have heq : frF hv = (cUD hv).symm '' ah3 v :=
    ((cUD hv).toEquiv.image_symm_eq_preimage _).symm
  rw [heq]
  exact hN.image (cUD hv).symm.continuous
theorem mwV {v : E3} (hv : ‖v‖ = 1)
    {p : Hemisphere.Plane v × Real} (hp : p ∈ frF hv) :
    0 ≤ p.2 ∧ p.2 ≤ 2 ∧ ‖p.1‖ ≤ 1 := by
  have hmem : cUD hv p ∈ ah3 v := hp
  have hnonneg := cUy hmem
  rw [gO2] at hnonneg
  obtain ⟨q, _, hq⟩ := hmem
  dsimp only at hq
  have ju := mtA v hv q
  rw [hq, gO2] at ju
  have r8 := iIK v hv q
  rw [hq, j8F] at r8
  exact ⟨hnonneg, (abs_le.mp ju).2, r8⟩
theorem zU1 {v : E3} (hv : ‖v‖ = 1)
    (x : Hemisphere.Plane v) {z : Real} (hz : z ∈ Icc (0 : Real) (1 / 4)) :
    (x, z) ∈ frF hv ↔ x ∈ sphere (0 : Hemisphere.Plane v) 1 := by
  change cUD hv (x, z) ∈ ah3 v ↔ _
  rw [gOX hv
    (by rw [gO2]; linarith [hz.2]),
    gO2, j8F, mem_sphere_zero_iff_norm]
  exact and_iff_right hz.1
def frE {v : E3} (hv : ‖v‖ = 1) (b s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞) :=
  (cUD hv).trans (agE hv b s hs A)
@[simp] theorem mwW {v : E3} (hv : ‖v‖ = 1) (b s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞) (p : Hemisphere.Plane v × Real) :
    frE hv b s hs A p = (b + s * p.2) • v + (A p.1 : E3) := by
  change agE hv b s hs A (cUD hv p) = _
  rw [bgG, gO2, j8F]
@[simp] theorem zU2 {v : E3} (hv : ‖v‖ = 1) (b s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞) (p : Hemisphere.Plane v × Real) :
    inner Real v (frE hv b s hs A p) = b + s * p.2 := by
  change inner Real v (agE hv b s hs A (cUD hv p)) = _
  rw [bKP, gO2]
@[simp] theorem zU3 {v : E3} (hv : ‖v‖ = 1)
    (b s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞) (p : Hemisphere.Plane v × Real) :
    (Hemisphere.Plane v).orthogonalProjectionOnto (frE hv b s hs A p) = A p.1 := by
  change (Hemisphere.Plane v).orthogonalProjectionOnto
    (agE hv b s hs A (cUD hv p)) = _
  rw [dxg, j8F]
theorem qzK {v : E3} (hv : ‖v‖ = 1) (b s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞) :
    frE hv b s hs A '' frF hv =
      agE hv b s hs A '' ah3 v := by
  change (agE hv b s hs A ∘ cUD hv) ''
    (cUD hv ⁻¹' ah3 v) = _
  have hsurj : Surjective (cUD hv : Hemisphere.Plane v × Real -> E3) :=
    (cUD hv).surjective
  rw [image_comp, hsurj.image_preimage]
end Poincare.Manifold.kG.Reverse
end
end
