/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part187
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : EuclideanSpace Real (Fin 2)) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private instance : Fact (Module.finrank Real (EuclideanSpace Real (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩
theorem zIG
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {h : S2 -> Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {v : E3} (hv : ‖v‖ = 1) (ju : ∀ p, inner Real v (f p) = h p)
    (c : Real) (hc : ∀ p, h p = c -> mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (p : S2) (hp : h p = c)
    {U : Set (Real ∙ v)ᗮ} (hU : IsOpen U)
    (hCU : (fun x => (Real ∙ v)ᗮ.orthogonalProjectionOnto (f x)) ''
      connectedComponentIn (h ⁻¹' {c}) p ⊆ U)
    {R : Real} (hR : 0 < R) :
    ∃ ε : Real, 0 < ε ∧ ∃ F : OpenPartialHomeomorph (S1 × Real) S2,
      F.source = univ ×ˢ Ioo (-ε) ε ∧
      ContMDiffOn Iprod (𝓡 2) ∞ F F.source ∧
      ContMDiffOn (𝓡 2) Iprod ∞ F.symm F.target ∧
      (∀ q t, t ∈ Ioo (-ε) ε -> h (F (q, t)) = c + t) ∧
      range (fun q : S1 => F (q, 0)) = connectedComponentIn (h ⁻¹' {c}) p ∧
      ∃ r : Real, 0 < r ∧ r < ε ∧ r < R ∧ ∃ K : Set E3,
        IsCompact K ∧ K ⊆ {x | |inner Real v x - c| ≤ R ∧
          (Real ∙ v)ᗮ.orthogonalProjectionOnto x ∈ U} ∧
        ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
          (∀ x, inner Real v (D x) = inner Real v x) ∧
          (∀ x, inner Real v x = c -> D x = x) ∧
          (∀ x ∉ K, D x = x) ∧
          ∀ t ∈ Icc (-r) r, ∀ q, D (f (F (q, t))) = f (F (q, 0)) + t • v := by
  obtain ⟨ε, hε, F, hsource, hF, auc, oW, agO,
    s, hs, hsε, γ, hγ, hemb, cUp, hlift⟩ :=
    qtS hf hh hv ju c hc p hp
  have hzero : ({0} : Set Real) ×ˢ (univ : Set S1) ⊆ γ ⁻¹' U := by
    rintro ⟨t, q⟩ ⟨ht, _⟩
    have ht0 : t = 0 := ht
    subst t
    exact hCU (cUp ▸ mem_range_self q)
  obtain ⟨V, W, hV, _, h0V, hSW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ
      (hU.preimage hγ.continuous) hzero
  obtain ⟨d, hd, hdV⟩ := Metric.isOpen_iff.mp hV 0 (h0V (by simp))
  let r := min s (min R d) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrs : r < s := by
    have := min_le_left s (min R d)
    dsimp [r] at *
    linarith
  have hrR : r < R := by
    have := (min_le_right s (min R d)).trans (min_le_left R d)
    dsimp [r] at *
    linarith
  have hrd : r < d := by
    have := (min_le_right s (min R d)).trans (min_le_right R d)
    dsimp [r] at *
    linarith
  have cQ (t : Real) (ht : t ∈ Icc (-r) r) : t ∈ Icc (-s) s :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htrace (t : Real) (ht : t ∈ Icc (-r) r) (q : S1) : γ (t, q) ∈ U := by
    apply hVW
    refine ⟨hdV ?_, hSW (mem_univ q)⟩
    simpa only [mem_ball, Real.dist_eq, sub_zero] using (abs_le.mpr ht).trans_lt hrd
  obtain ⟨K, hK, hKU, H, bqD, a92, auH, zIH⟩ :=
    zGD hv c hr hrR hU γ hγ
      (fun t _ => hemb t) htrace
  have zII (q : S1) : f (F (q, 0)) = c • v + (γ (0, q) : E3) := by
    simpa only [add_zero] using (hlift 0 ⟨by linarith, hs.le⟩ q).2
  refine ⟨ε, hε, F, hsource, hF, auc, oW, agO,
    r, hr, hrs.trans hsε, hrR, K, hK, hKU, H.symm, ?_, ?_, ?_, ?_⟩
  · intro x
    have heq := bqD (H.symm x)
    rw [H.apply_symm_apply] at heq
    exact heq.symm
  · intro x hx
    apply H.injective
    change H (H.symm x) = H x
    rw [H.apply_symm_apply, a92 x hx]
  · intro x hx
    apply H.injective
    change H (H.symm x) = H x
    rw [H.apply_symm_apply, auH x hx]
  · intro t ht q
    rw [(hlift t (cQ t ht) q).2, ← zIH t ht q,
      H.symm_apply_apply, zII, add_smul]
    abel
end Poincare.Manifold.kG
end
end
