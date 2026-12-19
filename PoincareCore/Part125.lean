/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part119
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev P2 := Real × E2
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem zGS
    {ι : Type*} [Finite ι] {r R : Real} (hr : 0 < r) (hrR : r < R)
    (f : ι → Real × S1 → E2)
    (hf : ∀ i, ContMDiff (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞ (f i))
    (hemb : ∀ i t, t ∈ Icc (-r) r →
      _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (fun p : S1 => f i (t, p)))
    (hdisjoint : ∀ t ∈ Icc (-r) r, Function.Injective
      (fun z : ι × S1 => f z.1 (t, z.2))) :
    ∃ F : Diffeomorph 𝓘(Real, P2) 𝓘(Real, P2) P2 P2 ∞,
      (∀ z, (F z).1 = z.1) ∧
      (∃ K : Set E2, IsCompact K ∧ ∀ z ∉ closedBall (0 : Real) R ×ˢ K, F z = z) ∧
      (∀ x : E2, F (0, x) = (0, x)) ∧
      ∀ i t, t ∈ Icc (-r) r → ∀ p : S1,
        F (t, f i (0, p)) = (t, f i (t, p)) := by
  obtain ⟨dQ, _, hs, ⟨K, hK, hfix⟩, aR1⟩ :=
    qr0 (by linarith : -r ≤ r) f hf hemb hdisjoint
  let Psi (t : Real) := (dQ 0).symm.trans (dQ t)
  have aMq : ContDiff Real ∞ (fun z : P2 => Psi z.1 z.2) :=
    hs.comp (contDiff_fst.prodMk ((dQ 0).symm.contMDiff.contDiff.comp contDiff_snd))
  have bWb (x : E2) : Psi 0 x = x := (dQ 0).apply_symm_apply x
  have eYh (t : Real) (x : E2) (hx : x ∉ K) : Psi t x = x := by
    have hsymm : (dQ 0).symm x = x := by
      apply (dQ 0).injective
      change dQ 0 ((dQ 0).symm x) = dQ 0 x
      rw [(dQ 0).apply_symm_apply, hfix 0 x hx]
    change dQ t ((dQ 0).symm x) = x
    rw [hsymm, hfix t x hx]
  obtain ⟨F, ju, hF, _, arE⟩ :=
    msL Psi aMq bWb hK eYh hr hrR
  refine ⟨F, ju, ⟨K, hK, arE⟩, ?_, ?_⟩
  · intro x
    rw [hF 0 (by simpa using hr.le), bWb]
  · intro i t ht p
    have htb : t ∈ closedBall (0 : Real) r := by
      simpa only [mem_closedBall, Real.dist_eq, sub_zero] using abs_le.mpr ht
    rw [hF t htb]
    congr 1
    change dQ t ((dQ 0).symm (f i (0, p))) = f i (t, p)
    rw [← aR1 i 0 (by constructor <;> linarith) p, (dQ 0).symm_apply_apply]
    exact aR1 i t ht p
theorem zGT
    {ι : Type*} [Finite ι] {v : E3} (hv : ‖v‖ = 1) (c : Real)
    {r R : Real} (hr : 0 < r) (hrR : r < R) (f : ι → Real × S1 → (Real ∙ v)ᗮ)
    (hf : ∀ i, ContMDiff (𝓘(Real, Real).prod (𝓡 1)) 𝓘(Real, (Real ∙ v)ᗮ) ∞ (f i))
    (hemb : ∀ i t, t ∈ Icc (-r) r → _root_.Manifold.IsSmoothEmbedding
      (𝓡 1) 𝓘(Real, (Real ∙ v)ᗮ) ∞ (fun p : S1 => f i (t, p)))
    (hdisjoint : ∀ t ∈ Icc (-r) r, Function.Injective
      (fun z : ι × S1 => f z.1 (t, z.2))) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ x, inner Real v (F x) = inner Real v x) ∧
      (∃ K : Set E3, IsCompact K ∧ K ⊆ {x | |inner Real v x - c| ≤ R} ∧
        ∀ x ∉ K, F x = x) ∧
      EqOn F id {x | inner Real v x = c} ∧
      ∀ i t, t ∈ Icc (-r) r → ∀ p : S1,
        F ((c + t) • v + (f i (0, p) : E3)) =
          (c + t) • v + (f i (t, p) : E3) := by
  let J : (Real ∙ v)ᗮ ≃ₗᵢ[Real] E2 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by
      intro heq
      simp [heq] at hv)).repr
  let g : ι → Real × S1 → E2 := fun i z => J (f i z)
  have hg (i : ι) : ContMDiff (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞ (g i) :=
    J.toContinuousLinearEquiv.contDiff.contMDiff.comp (hf i)
  have bDG (i : ι) (t : Real) (ht : t ∈ Icc (-r) r) :
      _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (fun p : S1 => g i (t, p)) := by
    have hs := (hemb i t ht).contMDiff
    apply Poincare.Geometry.Manifold.bj0
      (J.toContinuousLinearEquiv.contDiff.contMDiff.comp hs)
      (J.injective.comp (hemb i t ht).isEmbedding.injective)
    intro p
    have hJ : ContMDiff 𝓘(Real, (Real ∙ v)ᗮ) (𝓡 2) ∞ J.toContinuousLinearEquiv :=
      J.toContinuousLinearEquiv.contDiff.contMDiff
    change Function.Injective (mfderiv (𝓡 1) (𝓡 2)
      (J.toContinuousLinearEquiv ∘ (fun q => f i (t, q))) p)
    rw [mfderiv_comp p (hJ.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) p)]
    exact (J.toContinuousLinearEquiv.toDiffeomorph.mfderivToContinuousLinearEquiv
      (by simp) (f i (t, p))).injective.comp
      (((hemb i t ht).isImmersion.isImmersionAt p).drR
        (by simp))
  have ms4 (t : Real) (ht : t ∈ Icc (-r) r) :
      Function.Injective (fun z : ι × S1 => g z.1 (t, z.2)) :=
    J.injective.comp (hdisjoint t ht)
  obtain ⟨G, hGt, ⟨zGU, zGV, atp⟩, aoQ, hG⟩ :=
    zGS hr hrR g hg bDG ms4
  let K := closedBall (0 : Real) R ×ˢ zGU
  have hK : IsCompact K := (isCompact_closedBall _ _).prod zGV
  let A := ((ContinuousLinearEquiv.refl Real Real).prodCongr
    J.symm.toContinuousLinearEquiv).trans (Poincare.Geometry.Euclidean.aDg hv)
  let T : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ := {
    toEquiv := Equiv.addRight (c • v)
    contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
    contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  let D := A.toDiffeomorph.trans T
  have hD (z : Real × E2) : D z = (c + z.1) • v + (J.symm z.2 : E3) := by
    change z.1 • v + (J.symm z.2 : E3) + c • v = _
    rw [add_smul]
    abel
  have ju (z : Real × E2) : inner Real v (D z) = c + z.1 := by
    rw [hD]
    simp [inner_add_right, inner_smul_right, hv,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (J.symm z.2).property]
  let F := (D.symm.trans G).trans D
  refine ⟨F, ?_, ⟨D '' K, hK.image D.contMDiff.continuous, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    change inner Real v (D (G (D.symm x))) = inner Real v x
    rw [ju, hGt, ← ju, D.apply_symm_apply]
  · rintro _ ⟨z, hz, rfl⟩
    change |inner Real v (D z) - c| ≤ R
    rw [ju]
    simpa only [K, mem_prod, mem_closedBall, Real.dist_eq, sub_zero,
      add_sub_cancel_left] using hz.1
  · intro x hx
    have hnot : D.symm x ∉ K := by
      intro hin
      exact hx ⟨D.symm x, hin, D.apply_symm_apply x⟩
    change D (G (D.symm x)) = x
    rw [atp _ hnot, D.apply_symm_apply]
  · intro x hx
    have hzero : (D.symm x).1 = 0 := by
      have hh := ju (D.symm x)
      rw [D.apply_symm_apply, hx] at hh
      linarith
    have hz : D.symm x = (0, (D.symm x).2) := Prod.ext hzero rfl
    change D (G (D.symm x)) = x
    rw [hz, aoQ, ← hz, D.apply_symm_apply]
  · intro i t ht p
    have hDg (s : Real) : D (t, g i (s, p)) = (c + t) • v + (f i (s, p) : E3) := by
      rw [hD]
      simp [g]
    rw [← hDg 0]
    change D (G (D.symm (D (t, g i (0, p))))) = _
    rw [D.symm_apply_apply, hG i t ht p, hDg t]
end Poincare.Manifold.kG
end
end
