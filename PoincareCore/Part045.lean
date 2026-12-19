/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import PoincareCore.Part040
import PoincareCore.Part038
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zI9
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) (p : S2)
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p = 0)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (J : E2 ≃ₗᵢ[Real] (Real ∙ v)ᗮ) :
    Bijective (fderiv Real
      (fun x => J.symm ((Real ∙ v)ᗮ.orthogonalProjectionOnto (f (e x)))) 0) := by
  let d : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 S2 ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := he
    contMDiffOn_invFun := hei }
  have c3R : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e 0 :=
    ⟨d, he0, fun _ _ => rfl⟩
  have mtH : Bijective (mfderiv (𝓡 2) (𝓡 2) e 0) :=
    (c3R.mfderivToContinuousLinearEquiv (by simp)).bijective
  let g : E2 → E3 := f ∘ e
  have hg : ContDiffAt Real ∞ g 0 :=
    ((hf.contMDiff (e 0)).comp 0 c3R.contMDiffAt).contDiffAt
  have hchain (u : E2) : fderiv Real g 0 u =
      mfderiv (𝓡 2) (𝓡 3) f p (mfderiv (𝓡 2) (𝓡 2) e 0 u) := by
    have h := mfderiv_comp 0
      ((hf.contMDiff (e 0)).mdifferentiableAt (by simp))
      (c3R.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, hep] at h
    exact congrArg (fun L : E2 →L[Real] E3 => L u) h
  have hinj : Injective (fderiv Real g 0) := by
    intro u w huw
    apply mtH.injective
    apply ccE hf p
    simpa only [hchain] using huw
  have horth (u : E2) : inner Real v (fderiv Real g 0 u) = 0 := by
    rw [hchain, ← j68 hf.contMDiff, hp]
    rfl
  have hsplit (u : E2) : fderiv Real g 0 u =
      (((Real ∙ v)ᗮ.orthogonalProjectionOnto (fderiv Real g 0 u) : (Real ∙ v)ᗮ) : E3) := by
    nth_rw 1 [← (Real ∙ v).starProjection_add_starProjection_orthogonal (fderiv Real g 0 u)]
    rw [Submodule.starProjection_unit_singleton Real hv, horth]
    simp
  have hder : HasFDerivAt
      (fun x => J.symm ((Real ∙ v)ᗮ.orthogonalProjectionOnto (f (e x))))
      (J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((Real ∙ v)ᗮ.orthogonalProjectionOnto.comp (fderiv Real g 0))) 0 :=
    J.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
      ((Real ∙ v)ᗮ.orthogonalProjectionOnto.hasFDerivAt.comp 0
        (hg.differentiableAt (by simp)).hasFDerivAt)
  rw [hder.fderiv]
  have hi : Injective (J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((Real ∙ v)ᗮ.orthogonalProjectionOnto.comp (fderiv Real g 0))) := by
    intro u w huw
    apply hinj
    rw [hsplit u, hsplit w]
    exact congrArg Subtype.val (J.symm.injective huw)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
private def eAg : E3 ≃ₗᵢ[Real] E3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 Real Real (Equiv.swap (0 : Fin 3) 2)
private theorem qvj (p : E3) (i : Fin 3) :
    eAg p i = p (Equiv.swap 0 2 i) := rfl
private theorem qvk (p : E3) : eAg (eAg p) = p := by
  ext i
  simp only [qvj, Equiv.swap_apply_self]
private theorem j7p (p : S2) : eAg p ∈ sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm, eAg.norm_map]
  exact norm_eq_of_mem_sphere p
private def mua : Diffeomorph (𝓡 2) (𝓡 2) S2 S2 ∞ where
  toFun p := ⟨eAg p, j7p p⟩
  invFun p := ⟨eAg p, j7p p⟩
  left_inv p := Subtype.ext (qvk p)
  right_inv p := Subtype.ext (qvk p)
  contMDiff_toFun :=
    (eAg.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 2))).codRestrict_sphere j7p
  contMDiff_invFun :=
    (eAg.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 2))).codRestrict_sphere j7p
private def dWA (z : Real) : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun q := q + z • EuclideanSpace.single 0 1
  invFun q := q - z • EuclideanSpace.single 0 1
  left_inv q := by simp
  right_inv q := by simp
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff
private theorem qvl (z : Real) (q : E2) :
    dWA z q 0 = z + q 0 := by
  change (q + z • EuclideanSpace.single 0 1 : E2) 0 = _
  simp [add_comm]
private theorem qvm (z : Real) (q : E2) :
    dWA z q 1 = q 1 := by
  change (q + z • EuclideanSpace.single 0 1 : E2) 1 = _
  simp
private theorem qvn (z : Real) (q : E2) :
    ‖dWA z q‖^2 = (z + q 0)^2 + (q 1)^2 := by
  rw [bBd, qvl, qvm]
private theorem zKB (z : Real) (q : E2) :
    dWA z q ∈ ball (0 : E2) 1 ↔ q ∈ bhL z := by
  rw [mem_ball_zero_iff]
  change ‖dWA z q‖ < 1 ↔ 0 < 1 - (z + q 0)^2 - (q 1)^2
  have hn := qvn z q
  constructor <;> intro h <;> nlinarith [norm_nonneg (dWA z q)]
def cUz (z : Real) : OpenPartialHomeomorph E2 S2 :=
  ((dWA z).toHomeomorph.toOpenPartialHomeomorph.trans cvX).trans
    mua.toHomeomorph.toOpenPartialHomeomorph
theorem gOB (z : Real) :
    (cUz z).source = bhL z := by
  ext q
  simp only [cUz, OpenPartialHomeomorph.trans_source, mem_inter_iff,
    mem_preimage, Homeomorph.toOpenPartialHomeomorph_source, mem_univ, true_and, and_true,
    zKC]
  exact zKB z q
theorem mtS (z : Real) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (cUz z) (cUz z).source := by
  have hi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (fun q => cvX (dWA z q))
      (cUz z).source :=
    mtP.comp (dWA z).contMDiff.contMDiffOn (fun _ hq => hq.1.2)
  exact mua.contMDiff.comp_contMDiffOn hi
theorem mtT (z : Real) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (cUz z).symm :=
  (dWA z).symm.contMDiff.comp
    (mtQ.comp mua.symm.contMDiff)
theorem j7q {z : Real} {q : E2}
    (hq : q ∈ (cUz z).source) :
    (cUz z q : E3) = vector (-(b2O z q)) (q 1) (z + q 0) := by
  have ht : dWA z q ∈ cvX.source := hq.1.2
  change eAg (cvX (dWA z q)) = _
  rw [j7r ht]
  ext i
  fin_cases i <;>
    simp [qvj, dfh, qvl, qvm,
      qvn, b2O, sub_add_eq_sub_sub, Equiv.swap_apply_def]
theorem quO {z : Real} (hz : 0 < 1 - z^2) :
    0 ∈ (cUz z).source := by
  rw [gOB]
  simpa [bhL] using hz
theorem zJ6 {z : Real} (hz : 0 < 1 - z^2) :
    (cUz z 0 : E3) = vector (-(a0b z)) 0 z := by
  rw [j7q (quO hz)]
  simp [b2O, a0b]
theorem quP {z : Real} {q : E2}
    (hq : q ∈ (cUz z).source) :
    height (cUz z q) = eAf z q := by
  have hd : q ∈ bhL z := gOB z ▸ hq
  have hr : (b2O z q)^2 = 1 - (z + q 0)^2 - (q 1)^2 :=
    Real.sq_sqrt (show 0 ≤ 1 - (z + q 0)^2 - (q 1)^2 from le_of_lt hd)
  rw [bga, j7q hq]
  simp only [c3L, drX, cKR, neg_sq]
  rw [hr]
  dsimp [eAf]
  ring
end Poincare.Manifold.kG.Saddle.Nested
end
end
