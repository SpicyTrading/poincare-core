/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Algebra.Module.Equiv
import PoincareCore.Part263
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Function
open scoped Manifold ContDiff Topology
namespace PoincareMT.M25.abJ
private instance i7g : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private noncomputable def nsl : E2 ≃L[ℝ] (ℝ × ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
noncomputable def bNU (p : aZ) :
    OpenPartialHomeomorph aZ (ℝ × ℝ) :=
  (stereographic' 2 p).trans nsl.toHomeomorph.toOpenPartialHomeomorph
@[simp] theorem ggP (p : aZ) :
    (bNU p).source = {p}ᶜ := by
  simp [bNU]
@[simp] theorem i7h (p : aZ) :
    (bNU p).target = univ := by
  simp [bNU]
theorem i7i (p : aZ) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (bNU p)
      (bNU p).source := by
  have heq : chartAt E2 (-p) = stereographic' 2 p := by
    change stereographic' 2 (- -p) = stereographic' 2 p
    rw [neg_neg]
  have hS : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (stereographic' 2 p)
      (stereographic' 2 p).source := by
    rw [← heq]
    exact contMDiffOn_chart
  simpa [bNU] using
    nsl.contDiff.contMDiff.comp_contMDiffOn hS
theorem g1u (p : aZ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (bNU p).symm := by
  have heq : chartAt E2 (-p) = stereographic' 2 p := by
    change stereographic' 2 (- -p) = stereographic' 2 p
    rw [neg_neg]
  have hS : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chartAt E2 (-p)).symm
      (chartAt E2 (-p)).target := contMDiffOn_chart_symm
  rw [heq, stereographic'_target] at hS
  have hI := contMDiffOn_univ.mp hS
  simpa [bNU] using
    hI.comp nsl.symm.contDiff.contMDiff
theorem adnA (p : aZ)
    (g : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    {U : Set aZ} (hU : IsOpen U) (hp : p ∈ U)
    (hfix : ∀ x ∈ U, g x = x) :
    ∃ (h : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (K : Set (ℝ × ℝ)), IsCompact K ∧
      (∀ y, h y = bNU p (g ((bNU p).symm y))) ∧
      (∀ y, h.symm y = bNU p (g.symm ((bNU p).symm y))) ∧
      (∀ y, y ∉ K → h y = y ∧ h.symm y = y) ∧
      (∀ x, x ≠ p → (bNU p).symm (h (bNU p x)) = g x) := by
  classical
  let T := bNU p
  have ht : T.target = univ := i7h p
  have hs : T.source = {p}ᶜ := ggP p
  have htarget (y : ℝ × ℝ) : y ∈ T.target := ht ▸ mem_univ y
  have hg : g p = p := hfix p hp
  have hgI : g.symm p = p := by
    have h := congrArg g.symm hg
    simpa only [g.symm_apply_apply] using h.symm
  have bs7 (f : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
      (hf : f p = p) : MapsTo f T.source T.source := by
    intro x hx
    simp only [hs, mem_compl_iff, mem_singleton_iff] at hx ⊢
    intro heq
    exact hx (f.injective (heq.trans hf.symm))
  have eAQ := bs7 g hg
  have rUX := bs7 g.symm hgI
  let C : (aZ → aZ) → (ℝ × ℝ) → (ℝ × ℝ) :=
    fun f y => T (f (T.symm y))
  have c0k (f k : aZ → aZ)
      (hf : MapsTo f T.source T.source) (hkf : LeftInverse k f) :
      LeftInverse (C k) (C f) := by
    intro y
    change T (k (T.symm (T (f (T.symm y))))) = y
    rw [T.left_inv (hf (T.map_target (htarget y))), hkf, T.right_inv (htarget y)]
  have bPr (f : aZ → aZ)
      (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hsf : MapsTo f T.source T.source) :
      ContDiff ℝ ∞ (C f) := by
    apply ContMDiff.contDiff
    intro y
    have hinner := hf.contMDiffAt.comp y (g1u p y)
    have o9 := (i7i p).contMDiffAt
      (T.open_source.mem_nhds (hsf (T.map_target (htarget y))))
    exact o9.comp y hinner
  let h : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) :=
    { toEquiv :=
        { toFun := C g
          invFun := C g.symm
          left_inv := c0k g g.symm eAQ g.symm_apply_apply
          right_inv := c0k g.symm g rUX g.apply_symm_apply }
      contMDiff_toFun := (bPr g g.contMDiff eAQ).contMDiff
      contMDiff_invFun := (bPr g.symm g.symm.contMDiff rUX).contMDiff }
  let K := T '' Uᶜ
  have hsub : Uᶜ ⊆ T.source := by
    intro x hx
    simp only [hs, mem_compl_iff, mem_singleton_iff]
    rintro rfl
    exact hx hp
  have hK : IsCompact K :=
    hU.isClosed_compl.isCompact.image_of_continuousOn (T.continuousOn.mono hsub)
  have rUY (y : ℝ × ℝ) (hy : y ∉ K) : h y = y := by
    have hmem : T.symm y ∈ U := by
      by_contra hn
      exact hy ⟨T.symm y, hn, T.right_inv (htarget y)⟩
    change T (g (T.symm y)) = y
    rw [hfix _ hmem, T.right_inv (htarget y)]
  refine ⟨h, K, hK, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro y hy
    refine ⟨rUY y hy, ?_⟩
    have heq := congrArg h.symm (rUY y hy)
    simpa only [h.symm_apply_apply] using heq.symm
  · intro x hx
    have hxs : x ∈ T.source := by simpa only [hs, mem_compl_iff, mem_singleton_iff]
    change T.symm (T (g (T.symm (T x)))) = g x
    rw [T.left_inv hxs, T.left_inv (eAQ hxs)]
end PoincareMT.M25.abJ
end
