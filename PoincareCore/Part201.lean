/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part192
import PoincareCore.Part193
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private abbrev Plane (v : E3) := (Real ∙ v)ᗮ
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem zTh
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {h : S2 -> Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {v : E3} (hv : ‖v‖ = 1) (ju : ∀ p, inner Real v (f p) = h p)
    (c : Real) (hc : ∀ p, h p = c -> mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (hne : (h ⁻¹' {c}).Nonempty) {R : Real} (hR : 0 < R) :
    ∃ p : S2, h p = c ∧ ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ x, inner Real v (D x) = inner Real v x) ∧
      (∀ x, inner Real v x = c -> D x = x) ∧
      (∃ K : Set E3, IsCompact K ∧ K ⊆ {x | |inner Real v x - c| ≤ R} ∧
        ∀ x ∉ K, D x = x) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun p => D (f p)) ∧
      ∃ ε : Real, 0 < ε ∧ ε < R ∧
        ∃ T : OpenPartialHomeomorph (S1 × Real) S2,
          T.source = univ ×ˢ Ioo (-ε) ε ∧
          ContMDiffOn Iprod (𝓡 2) ∞ T T.source ∧
          ContMDiffOn (𝓡 2) Iprod ∞ T.symm T.target ∧
          range (fun q : S1 => T (q, 0)) = connectedComponentIn (h ⁻¹' {c}) p ∧
          ∃ γ : S1 -> Plane v,
            _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Plane v) ∞ γ ∧
            (∀ q t, t ∈ Ioo (-ε) ε ->
              D (f (T (q, t))) = (c + t) • v + (γ q : E3)) ∧
            ∃ A : Diffeomorph 𝓘(Real, Plane v) 𝓘(Real, Plane v) (Plane v) (Plane v) ∞,
              A '' sphere (0 : Plane v) 1 = range γ ∧
              ((fun x : Plane v => c • v + (A x : E3)) '' closedBall 0 1) ∩
                range (fun p => D (f p)) =
                  (fun p => D (f p)) '' range (fun q : S1 => T (q, 0)) := by
  obtain ⟨p, hp, A, hA, a8f⟩ :=
    zIB hf hh hv ju c hc hne
  obtain ⟨ε, hε, F, hsource, hF, hFi, oW, hcenter,
    r, hr, hrε, hrR, K, hK, hKR, D, axY, eYR, aUU, eAp⟩ :=
    zIG hf hh hv ju c hc p hp
      isOpen_univ (subset_univ _) hR
  have mwI : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun p => D (f p)) := by
    apply Poincare.Geometry.Manifold.bj0
      (D.contMDiff.comp hf.contMDiff) (D.injective.comp hf.isEmbedding.injective)
    intro q
    change Injective (mfderiv (𝓡 2) (𝓡 3) (D ∘ f) q)
    rw [mfderiv_comp q (D.contMDiff.mdifferentiable (by simp) _)
      (hf.contMDiff.mdifferentiable (by simp) q)]
    exact (D.mfderivToContinuousLinearEquiv (by simp) (f q)).injective.comp
      (ccE hf q)
  let W : Set (S1 × Real) := univ ×ˢ Ioo (-r) r
  have hW : IsOpen W := isOpen_univ.prod isOpen_Ioo
  have hWF : W ⊆ F.source := by
    rw [hsource]
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  let T := F.restr W
  have bdQ : T.source = W := by
    rw [show T.source = (F.restr W).source from rfl, F.restr_source' W hW,
      inter_eq_right.mpr hWF]
  have hTF : T.source ⊆ F.source := bdQ ▸ hWF
  have dRu : T.target ⊆ F.target := by
    intro y hy
    have ht := T.map_target hy
    have heq := T.right_inv hy
    exact heq ▸ F.map_source (hTF ht)
  have hT : ContMDiffOn Iprod (𝓡 2) ∞ T T.source := hF.mono hTF
  have hTi : ContMDiffOn (𝓡 2) Iprod ∞ T.symm T.target := hFi.mono dRu
  let γ : S1 -> Plane v := fun q => (Plane v).orthogonalProjectionOnto (f (F (q, 0)))
  have hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Plane v) ∞ γ :=
    qtR hf hv ju F hsource hF hFi oW 0
      ⟨by linarith, hε⟩
  have cUp : range γ =
      (fun x => (Plane v).orthogonalProjectionOnto (f x)) ''
        connectedComponentIn (h ⁻¹' {c}) p := by
    rw [← hcenter, ← range_comp]
    rfl
  have evN (q : S1) : f (F (q, 0)) = c • v + (γ q : E3) := by
    exact Poincare.Geometry.Manifold.fCq hv
      (fun q : S1 => (ju (F (q, 0))).trans (by
        simpa using oW q 0 ⟨by linarith, hε⟩)) q
  have jUf (q : S1) : D (f (F (q, 0))) = f (F (q, 0)) :=
    eYR _ ((ju _).trans (by simpa using oW q 0 ⟨by linarith, hε⟩))
  refine ⟨p, hp, D, axY, eYR, ⟨K, hK, fun x hx => (hKR hx).1, aUU⟩,
    mwI, r, hr, hrR, T, bdQ, hT, hTi, hcenter, γ, hγ, ?_, A,
    hA.trans cUp.symm, ?_⟩
  · intro q t ht
    change D (f (F (q, t))) = _
    rw [eAp t ⟨ht.1.le, ht.2.le⟩ q, evN, add_smul]
    abel
  · ext y
    constructor
    · rintro ⟨hy, ⟨z, rfl⟩⟩
      have efi : inner Real v (D (f z)) = c := by
        obtain ⟨x, _, hx⟩ := hy
        change c • v + (A x : E3) = D (f z) at hx
        rw [← hx]
        simp [inner_add_right, inner_smul_right, hv,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (A x).property]
      have hDz : D (f z) = f z := eYR _ ((axY _).symm.trans efi)
      have hz : f z ∈ f '' connectedComponentIn (h ⁻¹' {c}) p := by
        rw [← a8f]
        exact ⟨hDz ▸ hy, mem_range_self z⟩
      obtain ⟨w, hw, hweq⟩ := hz
      refine ⟨w, hcenter.symm ▸ hw, ?_⟩
      exact congrArg D hweq
    · rintro ⟨z, ⟨q, rfl⟩, rfl⟩
      change D (f (F (q, 0))) ∈ _ ∩ range (fun p => D (f p))
      refine ⟨?_, mem_range_self _⟩
      rw [jUf]
      have hz : f (F (q, 0)) ∈ f '' connectedComponentIn (h ⁻¹' {c}) p :=
        ⟨F (q, 0), hcenter ▸ mem_range_self q, rfl⟩
      exact (a8f.symm ▸ hz).1
end Poincare.Manifold.kG
end
end
