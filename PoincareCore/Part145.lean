/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import PoincareCore.Part136
import PoincareCore.Part139
import PoincareCore.Part137
import PoincareCore.Part140
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => IsCompact
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric IsManifold
open scoped Manifold ContDiff InnerProductSpace
namespace Poincare.Manifold.dfz
private abbrev E2 := Qb ℝ (Fin 2)
private abbrev E3 := Qb ℝ (Fin 3)
private abbrev S2 := PoincareMT.aZ
private theorem z3G (p q : S2)
    (B : (ℝ ∙ (p : E3))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (q : E3))ᗮ) :
    ∃ A : E3 ≃ₗᵢ[ℝ] E3, A (p : E3) = (q : E3) ∧
      ∀ v : (ℝ ∙ (p : E3))ᗮ, A (v : E3) = (B v : E3) := by
  have hnorm (r : S2) : ‖(r : E3)‖ = 1 := norm_eq_of_mem_sphere r
  have hself (r : S2) : inner ℝ (r : E3) (r : E3) = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hnormal (r : S2) (v : (ℝ ∙ (r : E3))ᗮ) :
      inner ℝ (r : E3) (v : E3) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have dL1 (r : S2) (v : (ℝ ∙ (r : E3))ᗮ) :
      inner ℝ (v : E3) (r : E3) = 0 := by
    rw [real_inner_comm, hnormal]
  let P := (ℝ ∙ (p : E3))ᗮ.orthogonalProjectionOnto
  have hsplit (x : E3) : inner ℝ (p : E3) x • (p : E3) + (P x : E3) = x := by
    rw [← Submodule.starProjection_unit_singleton ℝ (hnorm p)]
    exact (ℝ ∙ (p : E3)).starProjection_add_starProjection_orthogonal x
  let T : E3 →ₗ[ℝ] E3 :=
    (innerSL ℝ (p : E3)).toLinearMap.smulRight (q : E3) +
      (ℝ ∙ (q : E3))ᗮ.subtype.comp (B.toLinearMap.comp P.toLinearMap)
  have hT (x : E3) : T x = inner ℝ (p : E3) x • (q : E3) + (B (P x) : E3) := rfl
  have kIx (x y : E3) : inner ℝ (T x) (T y) = inner ℝ x y := by
    have hxy : inner ℝ x y = inner ℝ (p : E3) x * inner ℝ (p : E3) y +
        inner ℝ (P x : E3) (P y : E3) := by
      conv_lhs => rw [← hsplit x, ← hsplit y]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hself, hnormal, dL1, mul_one, mul_zero, add_zero]
      ring
    rw [hT, hT, hxy]
    have hB : inner ℝ (B (P x) : E3) (B (P y) : E3) =
        inner ℝ (P x : E3) (P y : E3) := B.inner_map_map (P x) (P y)
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hself, hnormal, dL1, mul_one, mul_zero, add_zero, hB]
    ring
  let Ti := T.isometryOfInner kIx
  have hsurj : Function.Surjective Ti :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp Ti.injective
  let A := LinearIsometryEquiv.ofSurjective Ti hsurj
  refine ⟨A, ?_, ?_⟩
  · change T (p : E3) = (q : E3)
    rw [hT, hself]
    have hPp : P (p : E3) = 0 := by
      simp [P, Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
    simp [hPp]
  · intro v
    change T (v : E3) = (B v : E3)
    rw [hT, hnormal, zero_smul, zero_add]
    exact congrArg (fun w => (B w : E3))
      ((ℝ ∙ (p : E3))ᗮ.orthogonalProjectionOnto_mem_subspace_eq_self v)
theorem z3F (p q : S2) (Q : E2 ≃ₗᵢ[ℝ] E2) :
    ∃ A : E3 ≃ₗᵢ[ℝ] E3,
      ∃ d : Diffeomorph (𝓡 2) (𝓡 2) S2 S2 ∞,
        (∀ x, (d x : E3) = A (x : E3)) ∧ d p = q ∧
        ∀ x : E2, d ((bua p).symm x) = (bua q).symm (Q x) := by
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  let U (r : S2) : (ℝ ∙ ((-r : S2) : E3))ᗮ ≃ₗᵢ[ℝ] E2 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2
      (ne_zero_of_mem_unit_sphere (-r))).repr
  let B := ((U p).trans Q).trans (U q).symm
  obtain ⟨A, hA, hAB⟩ := z3G (-p) (-q) B
  let d := Poincare.Geometry.Riemannian.akh.av0 A
  have hinv (r : S2) (x : E2) :
      ((bua r).symm x : E3) =
        (‖x‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • ((U r).symm x : E3) +
        (‖x‖ ^ 2 + 4)⁻¹ • (‖x‖ ^ 2 - 4) • ((-r : S2) : E3) := by
    simpa only [bua, U, ← Submodule.coe_norm, LinearIsometryEquiv.norm_map] using
      (stereographic'_symm_apply (-r) x)
  have lC (x : E2) :
      d ((bua p).symm x) = (bua q).symm (Q x) := by
    apply Subtype.ext
    change A ((bua p).symm x : E3) = ((bua q).symm (Q x) : E3)
    rw [hinv, hinv, Q.norm_map, map_add, map_smul, map_smul, map_smul, map_smul,
      hA, hAB]
    simp [B]
  refine ⟨A, d, fun _ => rfl, ?_, lC⟩
  simpa using lC 0
end Poincare.Manifold.dfz
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zR6
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) (p : S2)
    (hmin : IsLocalMin (fun q => inner Real v (f q)) p)
    (e : Qc E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (σ : Fin 2 → Real) (hσ : ∀ i, σ i = -1 ∨ σ i = 1)
    (zF : ∀ x ∈ e.source, inner Real v (f (e x)) =
      inner Real v (f p) + ∑ i : Fin 2, σ i * x i ^ 2)
    {η : Real} (hη : 0 < η) :
    ∃ J : E2 ≃ₗᵢ[Real] Hemisphere.Plane v, ∃ r ∈ Ioo (0 : Real) η,
      closedBall (0 : E2) r ⊆ e.source ∧
      ∃ A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
          (Hemisphere.Plane v) (Hemisphere.Plane v) ∞,
      ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y, inner Real v (D y) = inner Real v y) ∧
        (∀ (t : Real) (x : Hemisphere.Plane v),
          inner Real v (f p) + 3 * r ^ 2 / 2 ≤ t →
          D (t • v + (x : E3)) = t • v + (A x : E3)) ∧
        (∀ x ∈ closedBall (0 : E2) r,
          D (f (e x)) =
            ((Real.sqrt (b2N (‖x‖ ^ 2 / r ^ 2)))⁻¹ • J x : Hemisphere.Plane v) +
              (inner Real v (f p) + ‖x‖ ^ 2) • v) ∧
        (∀ x ∈ closedBall (0 : E2) (r / 2),
          D (f (e x)) = (J x : E3) + (inner Real v (f p) + ‖x‖ ^ 2) • v) ∧
        ∀ (q : E2) (ρ : Real), ‖q‖ = 1 → ρ ∈ Icc (3 * r / 4) r →
          D (f (e (ρ • q))) =
            (r • J q : Hemisphere.Plane v) + (inner Real v (f p) + ρ ^ 2) • v := by
  have hsign : ∀ i, σ i = 1 := f3F
    (h := fun q => inner Real v (f q)) e he0 σ hσ
    (by simpa only [hep] using zF) (by simpa only [hep] using hmin)
  have hsum (x : E2) : (∑ i : Fin 2, σ i * x i ^ 2) = ‖x‖ ^ 2 := by
    simp only [hsign, one_mul, ← EuclideanSpace.real_norm_sq_eq]
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ (fun q => inner Real v (f q)) :=
    (innerSL Real v).contMDiff.comp hf.contMDiff
  have hp := Poincare.Geometry.Manifold.b8N hh hmin
  obtain ⟨J, R, hR, hRs, A, H, bqD, iJp, hH⟩ :=
    gN4 hf hv p hp e he0 hep he hei σ zF
  let r : Real := min R η / 2
  have hr : 0 < r := half_pos (lt_min hR hη)
  have hrR : r ≤ R := by dsimp [r]; linarith [min_le_left R η]
  have hrη : r < η := by dsimp [r]; linarith [min_le_right R η]
  obtain ⟨G, bgb, mwl, hZl, zSf, mwm⟩ :=
    zJi hv (inner Real v (f p)) hr
  let D := H.trans G
  refine ⟨J, r, ⟨hr, hrη⟩, (closedBall_subset_closedBall hrR).trans hRs,
    A, D, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    exact (bgb (H y)).trans (bqD y)
  · intro t x ht
    change G (H (t • v + (x : E3))) = _
    rw [iJp]
    apply hZl
    simpa only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv,
      one_pow, mul_one,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (A x).property, add_zero] using ht
  · intro x hx
    change G (H (f (e x))) = _
    rw [hH x (closedBall_subset_closedBall hrR hx), hsum]
    simpa only [J.norm_map] using zSf (J x)
      (by simpa only [J.norm_map] using mem_closedBall_zero_iff.mp hx)
  · intro x hx
    have hxr : x ∈ closedBall (0 : E2) R :=
      closedBall_subset_closedBall (by linarith : r / 2 ≤ R) hx
    change G (H (f (e x))) = _
    rw [hH x hxr, hsum]
    apply mwl
    have hxnorm := mem_closedBall_zero_iff.mp hx
    have hJ : inner Real v (J x : E3) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (J x).property
    simp only [inner_add_right, inner_smul_right, hJ, real_inner_self_eq_norm_sq, hv,
      one_pow, mul_one, zero_add]
    nlinarith [norm_nonneg x]
  · intro q ρ hq hρ
    have aLe : 0 < ρ := by linarith [hρ.1]
    have hnorm : ‖ρ • q‖ = ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos aLe, hq, mul_one]
    have hqr : ρ • q ∈ closedBall (0 : E2) R :=
      mem_closedBall_zero_iff.mpr (by rw [hnorm]; exact hρ.2.trans hrR)
    change G (H (f (e (ρ • q)))) = _
    rw [hH _ hqr, hsum, hnorm, J.map_smul]
    exact mwm (J q) ρ (by simpa using hq) aLe
      (by nlinarith [hρ.1]) ((sq_le_sq₀ aLe.le hr.le).mpr hρ.2)
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
local notation "IR2" => 𝓘(Real, Real × Real)
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem zMh
    {g : S2 -> E3} (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {v : E3} (hv : ‖v‖ = 1) (F : Qc (Real × Real) S2)
    {a b w c r R : Real} (hw : 0 < w) (hr : 0 < r) (hrw : r < w) (hrR : r < R)
    (hsource : F.source = Ioo (a - w) (b + w) ×ˢ Ioo (-w) w)
    (hF : ContMDiffOn IR2 (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) IR2 ∞ F.symm F.target)
    (ju : ∀ z ∈ F.source, inner Real v (g (F z)) = c + z.2)
    {U : Set (Real ∙ v)ᗮ} (hU : IsOpen U)
    (aAt : ∀ q ∈ F.target, (Real ∙ v)ᗮ.orthogonalProjectionOnto (g q) ∈ U) :
    ∃ K : Set E3, Qe K ∧
      K ⊆ {x | |inner Real v x - c| ≤ R ∧
        (Real ∙ v)ᗮ.orthogonalProjectionOnto x ∈ U} ∧
      ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ x, inner Real v (D x) = inner Real v x) ∧
        (∀ x, inner Real v x = c -> D x = x) ∧
        (∀ x ∉ K, D x = x) ∧
        ∀ t ∈ Icc (-r) r, ∀ s ∈ Icc a b,
          D (g (F (s, t))) = g (F (s, 0)) + t • v := by
  let J : (Real ∙ v)ᗮ ≃ₗᵢ[Real] E2 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by
      intro heq
      simp [heq] at hv)).repr
  let q : Real × Real -> (Real ∙ v)ᗮ :=
    fun z => (Real ∙ v)ᗮ.orthogonalProjectionOnto (g (F (z.2, z.1)))
  let f : Real × Real -> E2 := fun z => J (q z)
  let W : Set (Real × Real) := Ioo (-w) w ×ˢ Ioo (a - w) (b + w)
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hswap (z : Real × Real) (hz : z ∈ W) : (z.2, z.1) ∈ F.source := by
    rw [hsource]
    exact ⟨hz.2, hz.1⟩
  have hq : ContDiffOn Real ∞ q W := by
    apply (muL hg v F hF).contDiffOn.comp
      (contDiff_snd.prodMk contDiff_fst).contDiffOn
    exact hswap
  have hf : ContDiffOn Real ∞ f W := J.contDiff.contDiffOn.comp hq (mapsTo_univ _ _)
  have hsopen (s : Real) (hs : s ∈ Icc a b) : s ∈ Ioo (a - w) (b + w) :=
    ⟨by linarith only [hw, hs.1], by linarith only [hw, hs.2]⟩
  have htopen (t : Real) (ht : t ∈ Icc (-r) r) : t ∈ Ioo (-w) w :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have afm : Icc (-r) r ×ˢ Icc a b ⊆ W :=
    fun z hz => ⟨htopen z.1 hz.1, hsopen z.2 hz.2⟩
  have ad5 (t : Real) (ht : t ∈ Icc (-r) r) :=
    zMq hg hv F hsource hF hFi
      (fun s hs t ht => ju (s, t) (hsource ▸ ⟨hs, ht⟩)) t (htopen t ht)
  have hfinj : ∀ t ∈ Icc (-r) r, InjOn (fun s => f (t, s)) (Icc a b) := by
    intro t ht s hs u hu heq
    exact (ad5 t ht).2.1 (hsopen s hs) (hsopen u hu) (J.injective heq)
  have lnK : ∀ t ∈ Icc (-r) r, ∀ s ∈ Icc a b, deriv (fun y => f (t, y)) s ≠ 0 := by
    intro t ht s hs
    have hqs : DifferentiableAt Real (fun y => q (t, y)) s :=
      ((ad5 t ht).1.contMDiffAt (isOpen_Ioo.mem_nhds (hsopen s hs))).contDiffAt.differentiableAt
        (by simp)
    have hqd : Injective (fderiv Real (fun y => q (t, y)) s) := by
      have hd := (ad5 t ht).2.2 s (hsopen s hs)
      rw [mfderiv_eq_fderiv] at hd
      change Injective (fderiv Real (fun y => q (t, y)) s) at hd
      exact hd
    have hfd : fderiv Real (fun y => f (t, y)) s =
        J.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (fderiv Real (fun y => q (t, y)) s) :=
      (J.toContinuousLinearEquiv.hasFDerivAt.comp s hqs.hasFDerivAt).fderiv
    have hi : Injective (fderiv Real (fun y => f (t, y)) s) := by
      rw [hfd]
      exact J.injective.comp hqd
    intro hz
    have h10 : (1 : Real) = 0 := hi (by simpa only [map_zero, fderiv_apply_one_eq_deriv] using hz)
    exact one_ne_zero h10
  obtain ⟨S, hS, hSU, G, hGt, aoQ, atp, hG⟩ :=
    zG2 hr hrR (J.toHomeomorph.isOpenMap _ hU)
      f hW afm hf hfinj lnK (by
        intro t ht s hs
        exact mem_image_of_mem J
          (aAt (F (s, t)) (F.map_source (hswap (t, s) (afm ⟨ht, hs⟩)))))
  let A₀ := ((ContinuousLinearEquiv.refl Real Real).prodCongr
    J.symm.toContinuousLinearEquiv).trans (Poincare.Geometry.Euclidean.aDg hv)
  let T : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ := {
    toEquiv := Equiv.addRight (c • v)
    contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
    contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  let A := A₀.toDiffeomorph.trans T
  have hA (z : Real × E2) : A z = (c + z.1) • v + (J.symm z.2 : E3) := by
    change z.1 • v + (J.symm z.2 : E3) + c • v = _
    rw [add_smul]
    abel
  have hAh (z : Real × E2) : inner Real v (A z) = c + z.1 := by
    rw [hA]
    simp [inner_add_right, inner_smul_right, hv,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (J.symm z.2).property]
  have hAp (z : Real × E2) : (Real ∙ v)ᗮ.orthogonalProjectionOnto (A z) = J.symm z.2 := by
    rw [hA, map_add, map_smul]
    have hv0 : (Real ∙ v)ᗮ.orthogonalProjectionOnto v = 0 := by
      apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
      simpa only [Submodule.orthogonal_orthogonal] using Submodule.mem_span_singleton_self v
    simp [hv0]
  have zMr (z : Real × E2) : (G.symm z).1 = z.1 := by
    have hh := hGt (G.symm z)
    rw [G.apply_symm_apply] at hh
    exact hh.symm
  have zMs (x : E2) : G.symm (0, x) = (0, x) := by
    apply G.injective
    change G (G.symm (0, x)) = G (0, x)
    rw [G.apply_symm_apply, aoQ]
  have muN (z : Real × E2) (hz : z ∉ closedBall (0 : Real) R ×ˢ S) : G.symm z = z := by
    apply G.injective
    change G (G.symm z) = G z
    rw [G.apply_symm_apply, atp z hz]
  have hGi (t : Real) (ht : t ∈ Icc (-r) r) (s : Real) (hs : s ∈ Icc a b) :
      G.symm (t, f (t, s)) = (t, f (0, s)) := by
    apply G.injective
    change G (G.symm (t, f (t, s))) = G (t, f (0, s))
    rw [G.apply_symm_apply, hG t ht s hs]
  let K := A '' (closedBall (0 : Real) R ×ˢ S)
  let D := (A.symm.trans G.symm).trans A
  refine ⟨K, ((isCompact_closedBall 0 R).prod hS).image A.contMDiff.continuous,
    ?_, D, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨z, hz, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hAh, add_sub_cancel_left]
      simpa only [mem_closedBall, Real.dist_eq, sub_zero] using hz.1
    · rw [hAp]
      obtain ⟨y, hy, heq⟩ := hSU hz.2
      change J y = z.2 at heq
      simpa only [← heq, J.symm_apply_apply] using hy
  · intro x
    change inner Real v (A (G.symm (A.symm x))) = inner Real v x
    rw [hAh, zMr, ← hAh, A.apply_symm_apply]
  · intro x hx
    have hz : (A.symm x).1 = 0 := by
      have hh := hAh (A.symm x)
      rw [A.apply_symm_apply, hx] at hh
      linarith
    change A (G.symm (A.symm x)) = x
    have hp : A.symm x = (0, (A.symm x).2) := Prod.ext hz rfl
    rw [hp, zMs, ← hp, A.apply_symm_apply]
  · intro x hx
    have hnot : A.symm x ∉ closedBall (0 : Real) R ×ˢ S := by
      intro hin
      exact hx ⟨A.symm x, hin, A.apply_symm_apply x⟩
    change A (G.symm (A.symm x)) = x
    rw [muN _ hnot, A.apply_symm_apply]
  · intro t ht s hs
    have hdecomp (x : E3) : inner Real v x • v +
        ((Real ∙ v)ᗮ.orthogonalProjectionOnto x : E3) = x :=
      (Poincare.Geometry.Euclidean.aDg hv).apply_symm_apply x
    have hAf (t u : Real) : A (t, f (u, s)) =
        (c + t) • v + ((Real ∙ v)ᗮ.orthogonalProjectionOnto (g (F (s, u))) : E3) := by
      rw [hA]
      simp only [f, q, J.symm_apply_apply]
    have hAt : A (t, f (t, s)) = g (F (s, t)) := by
      rw [hAf, ← ju (s, t) (hswap (t, s) (afm ⟨ht, hs⟩))]
      exact hdecomp _
    have hAz : c • v + ((Real ∙ v)ᗮ.orthogonalProjectionOnto (g (F (s, 0))) : E3) =
        g (F (s, 0)) := by
      have hz : (s, 0) ∈ F.source := hswap (0, s) (afm ⟨by constructor <;> linarith, hs⟩)
      have hh : inner Real v (g (F (s, 0))) = c := by simpa using ju (s, 0) hz
      rw [← hh]
      exact hdecomp _
    rw [← hAt]
    change A (G.symm (A.symm (A (t, f (t, s))))) = _
    rw [A.symm_apply_apply, hGi t ht s hs, hAf, add_smul]
    calc
      _ = (c • v + ((Real ∙ v)ᗮ.orthogonalProjectionOnto (g (F (s, 0))) : E3)) + t • v := by abel
      _ = _ := congrArg (fun x => x + t • v) hAz
end Poincare.Manifold.kG.ahp
end
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
theorem acdN
    {W B U : Set V} {a b : V} (hW : c8 ℝ W {a, b})
    (hab : a.1 < b.1) (ha : a.2 = 0) (hb : b.2 = 0)
    (hup : ∀ x ∈ W, 0 ≤ x.2) (mJ : W ∩ {x : V | x.2 = 0} = {a, b})
    (hB : c8 V B (segment ℝ a b ∪ W))
    (hU : IsOpen U) (hBU : B ⊆ U)
    (T : SimplicialComplex ℝ V) (hT : T.faces.Finite)
    (jG : ∀ x ∈ T.space, x.2 ≤ 0)
    (eEG : ∀ x ∈ T.space, x.2 = 0 → x = a ∨ x = b) :
    ∃ D : Set V, Qe D ∧ c8 V D (frontier D) ∧
      D ⊆ U ∧ B ⊆ D ∧ a ∈ frontier D ∧ b ∈ frontier D ∧
      W ⊆ D ∧ segment ℝ a b ⊆ D ∧
      W \ {a, b} ⊆ interior D ∧ segment ℝ a b \ {a, b} ⊆ interior D ∧
      D ∩ {x : V | x.2 = 0} = segment ℝ a b ∧ D ∩ T.space ⊆ {a, b} := by
  have hab' : a ≠ b := fun h => hab.ne (congrArg Prod.fst h)
  have hw : c8 ℝ (segment ℝ a b) {a, b} := by
    have hh := bNe zero_lt_one
      (ContinuousAffineMap.lineMap a b) (AffineMap.lineMap_injective ℝ hab').injOn
    simpa only [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using hh
  obtain ⟨D₀, _, _, hD₀, ha₀, hb₀, _, _, cPv, cib, fuA, kO⟩ :=
    acdu hW hab ha hb hup mJ T hT jG eEG
  have nZ : segment ℝ a b ∩ W = {a, b} := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxW⟩
      have hx0 := (bbn.ccR hab.ne).mp hx
      have hxz : x.2 = 0 := by simpa [bbn.height, ha, hb] using hx0.2
      exact mJ.subset ⟨hxW, hxz⟩
    · exact subset_inter hw.1 hW.1
  obtain ⟨F, hF, hFi, cfj, arE, mNI⟩ := qZy
    hD₀ hB hw hW hab' ha₀ hb₀
    (cib.trans (hD₀.aYn rfl).subset)
    (cPv.trans (hD₀.aYn rfl).subset) nZ hU hBU
  have himage := hD₀.image hF hFi
  have cW := himage.aGR rfl
  have hWB : W ⊆ B := subset_union_right.trans hB.1
  have hwB : segment ℝ a b ⊆ B := subset_union_left.trans hB.1
  have hBD : B ⊆ F '' D₀ := by
    intro x hx
    exact ⟨x, mNI hx, arE hx⟩
  have aBz : F '' D₀ ⊆ D₀ ∩ U := by
    rintro x ⟨y, hy, rfl⟩
    exact cfj hy
  refine ⟨F '' D₀, himage.isCompact, cW.symm ▸ himage,
    aBz.trans inter_subset_right, hBD, ?_, ?_, hWB.trans hBD, hwB.trans hBD,
    ?_, ?_, ?_, ?_⟩
  · rw [cW]
    exact ⟨a, ha₀, arE (hwB (left_mem_segment ℝ a b))⟩
  · rw [cW]
    exact ⟨b, hb₀, arE (hwB (right_mem_segment ℝ a b))⟩
  · intro x hx
    have hh := hF.ciM rfl hFi (cPv hx)
    rwa [arE (hWB hx.1)] at hh
  · intro x hx
    have hh := hF.ciM rfl hFi (cib hx)
    rwa [arE (hwB hx.1)] at hh
  · apply Subset.antisymm
    · exact fun x hx => fuA.subset ⟨(aBz hx.1).1, hx.2⟩
    · intro x hx
      exact ⟨hBD (hwB hx), (fuA.symm.subset hx).2⟩
  · exact fun x hx => kO ⟨(aBz hx.1).1, hx.2⟩
theorem acdM
    {W B U E : Set V} {a b : V} (hW : c8 ℝ W {a, b})
    (hab : a.1 < b.1) (ha : a.2 = 0) (hb : b.2 = 0)
    (hup : ∀ x ∈ W, 0 ≤ x.2) (mJ : W ∩ {x : V | x.2 = 0} = {a, b})
    (hB : c8 V B (segment ℝ a b ∪ W))
    (hU : IsOpen U) (hBU : B ⊆ U) (hE : IsClosed E) (hBE : Disjoint B E)
    (T : SimplicialComplex ℝ V) (hT : T.faces.Finite)
    (jG : ∀ x ∈ T.space, x.2 ≤ 0)
    (eEG : ∀ x ∈ T.space, x.2 = 0 → x = a ∨ x = b) :
    ∃ D : Set V, Qe D ∧ c8 V D (frontier D) ∧
      D ⊆ U ∧ B ⊆ D ∧ a ∈ frontier D ∧ b ∈ frontier D ∧
      W ⊆ D ∧ segment ℝ a b ⊆ D ∧
      W \ {a, b} ⊆ interior D ∧ segment ℝ a b \ {a, b} ⊆ interior D ∧
      D ∩ {x : V | x.2 = 0} = segment ℝ a b ∧
      D ∩ T.space ⊆ {a, b} ∧ Disjoint D E := by
  have hBO : B ⊆ U ∩ Eᶜ := fun x hx =>
    ⟨hBU hx, fun hxE => disjoint_left.mp hBE hx hxE⟩
  obtain ⟨D, hD, hball, hDU, hBD, haD, hbD, hWD, hwD, hWi, hwi, acdO, kO⟩ :=
    acdN hW hab ha hb hup mJ
      hB (hU.inter hE.isOpen_compl) hBO T hT jG eEG
  exact ⟨D, hD, hball, hDU.trans inter_subset_left, hBD, haD, hbD, hWD, hwD,
    hWi, hwi, acdO, kO, disjoint_left.mpr (fun x hx hxE => (hDU hx).2 hxE)⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
theorem acdB
    {W C : Set V} {a b : V} {c : ℝ}
    (hW : c8 ℝ W {a, b}) (hab : a ≠ b)
    (hup : ∀ x ∈ W, c ≤ x.2) (mJ : W ∩ {x | x.2 = c} = {a, b})
    (hC : Convex ℝ C) (hWC : W ⊆ C) :
    ∃ B : Set V, c8 V B (W ∪ segment ℝ a b) ∧
      Qe B ∧ B ⊆ C ∧ B ∩ {x | x.2 = c} = segment ℝ a b := by
  let A : V ≃ᴬ[ℝ] V := ContinuousAffineEquiv.constVAdd ℝ V (0, -c)
  have hA (x : V) : (A x).2 = x.2 - c := by change -c + x.2 = x.2 - c; ring
  have hpair : c8 ℝ (A '' W) {A a, A b} := by
    simpa only [ContinuousAffineEquiv.coe_toContinuousAffineMap, image_pair] using
      hW.affine_image A.toContinuousAffineMap A.injective.injOn
  have c0g : (A '' W) ∩ {x : V | x.2 = 0} = {A a, A b} := by
    apply Subset.antisymm
    · rintro y ⟨⟨x, hx, rfl⟩, hx0⟩
      change (A x).2 = 0 at hx0
      rw [hA] at hx0
      have he := mJ.subset ⟨hx, sub_eq_zero.mp hx0⟩
      exact image_pair A a b ▸ mem_image_of_mem A he
    · rintro y (rfl | rfl)
      · have hh := mJ.symm.subset (show a ∈ ({a, b} : Set V) by simp)
        refine ⟨mem_image_of_mem A hh.1, ?_⟩
        change (A a).2 = 0
        rw [hA, hh.2, sub_self]
      · have hh := mJ.symm.subset (show b ∈ ({a, b} : Set V) by simp)
        refine ⟨mem_image_of_mem A hh.1, ?_⟩
        change (A b).2 = 0
        rw [hA, hh.2, sub_self]
  obtain ⟨n, P, _, _, _, _, hB, hcompact, hbase, aor⟩ :=
    mDT hpair (fun h => hab (A.injective h))
      (by rintro y ⟨x, hx, rfl⟩; rw [hA]; exact sub_nonneg.mpr (hup x hx)) c0g
  have hBsub : closure P.inside ⊆ A '' C :=
    aor (A '' C) (hC.affine_image A.toAffineEquiv.toAffineMap) (image_mono hWC)
  have acdL : A.symm '' (A '' W) = W := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨A x, mem_image_of_mem A hx, A.symm_apply_apply x⟩
  have ncu : A.symm '' segment ℝ (A a) (A b) = segment ℝ a b := by
    simpa using image_segment ℝ A.symm.toAffineEquiv.toAffineMap (A a) (A b)
  have hball : c8 V (A.symm '' closure P.inside) (W ∪ segment ℝ a b) := by
    have hh := hB.affine_image A.symm.toContinuousAffineMap A.symm.injective.injOn
    simp only [ContinuousAffineEquiv.coe_toContinuousAffineMap] at hh
    rwa [image_union, acdL, ncu] at hh
  refine ⟨A.symm '' closure P.inside, hball, hcompact.image A.symm.continuous, ?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hBsub hy
    simpa using hz
  · apply Subset.antisymm
    · rintro x ⟨⟨y, hy, rfl⟩, hxc⟩
      have hy0 : y.2 = 0 := by
        have hh := hA (A.symm y)
        rw [A.apply_symm_apply, hxc, sub_self] at hh
        exact hh
      have hys := hbase.subset ⟨hy, hy0⟩
      exact ncu ▸ mem_image_of_mem A.symm hys
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := ncu.symm.subset hx
      have hyB := hbase.symm.subset hy
      refine ⟨mem_image_of_mem A.symm hyB.1, ?_⟩
      have hh := hA (A.symm y)
      rw [A.apply_symm_apply, show y.2 = 0 from hyB.2] at hh
      exact (sub_eq_zero.mp hh.symm)
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace wZ
theorem acbV (L d : ℝ) (i : Fin 4) : Convex ℝ (bnF L d i) := by
  have hc : Convex ℝ (trapezoid L d) := by
    let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
    let y := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
    have hc := ((convex_Icc (-d) d).affine_preimage y.toAffineMap).inter
      (((convex_Ici (0 : ℝ)).affine_preimage (x - y).toAffineMap).inter
        ((convex_Iic L).affine_preimage (x + y).toAffineMap))
    convert hc using 1 <;> try rfl
    ext p
    simp only [trapezoid, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, mem_Iic]
    change (p.2 ∈ Icc (-d) d ∧ p.2 ≤ p.1 ∧ p.1 ≤ L - p.2) ↔
      p.2 ∈ Icc (-d) d ∧ 0 ≤ p.1 - p.2 ∧ p.1 + p.2 ≤ L
    constructor <;> rintro ⟨h₀, h₁, h₂⟩ <;> exact ⟨h₀, by linarith, by linarith⟩
  rw [← i1v]
  exact hc.affine_image (bNI L i).toAffineMap
theorem acbW (L d : ℝ) (hd : 0 ≤ d) (oT : 4 * d < L) (i : Fin 4)
    (D : SimplicialComplex ℝ (ℝ × ℝ)) (hD : D.space = bnF L d i)
    (hDf : D.faces.Finite) : D.aiu = 1 := by
  apply D.f7P hDf
    (hD ▸ acbV L d i) ?_ (⊤ : AffineSubspace ℝ (ℝ × ℝ))
    (by intro x hx; trivial)
    (by rw [AffineSubspace.direction_top]
        rw [finrank_top, Module.finrank_prod]
        norm_num)
  rw [hD]
  have hreg : (bnF L d i).Nonempty := by
    rw [← i1v]
    rw [← i1w oT, ← image_comp]
    have hL : 0 ≤ L := by linarith
    obtain ⟨x, hx⟩ : (rectangle L d).Nonempty := by
      refine ⟨(0, 0), ?_⟩
      simp only [rectangle, mem_prod, mem_Icc]
      exact ⟨⟨le_rfl, hL⟩, ⟨by linarith, hd⟩⟩
    exact Set.Nonempty.image (bNI L i ∘ aZk L) ⟨x, hx⟩
  exact hD ▸ hreg
theorem acbX {a b : ℝ} (hab : a ≤ b)
    (g : ℝ →ᵃ[ℝ] (ℝ × ℝ)) (D : SimplicialComplex ℝ (ℝ × ℝ))
    (hD : D.space = g '' Icc a b) (hDf : D.faces.Finite) :
    D.aiu = 1 := by
  apply D.f7P hDf
    (hD ▸ (convex_Icc a b).affine_image g) ?_ (⊤ : AffineSubspace ℝ (ℝ × ℝ))
    (by intro x hx; trivial)
    (by rw [AffineSubspace.direction_top, finrank_top, Module.finrank_prod]; norm_num)
  rw [hD]
  exact ⟨g a, ⟨a, ⟨le_rfl, hab⟩, rfl⟩⟩
theorem acbY
    {A B : SimplicialComplex ℝ (ℝ × ℝ)}
    (hdisj : Disjoint A.space B.space) : (A ⊓ B).faces = ∅ := by
  ext s
  constructor
  · intro hs
    obtain ⟨p, hp⟩ := (A ⊓ B).nonempty_of_mem_faces hs
    have hpA : p ∈ A.space := A.convexHull_subset_space hs.1
      (subset_convexHull ℝ _ hp)
    have hpB : p ∈ B.space := B.convexHull_subset_space hs.2
      (subset_convexHull ℝ _ hp)
    exact (Set.disjoint_left.mp hdisj) hpA hpB
  · intro hs
    exact hs.elim
theorem ab7t {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    ∃ (R : SimplicialComplex ℝ (ℝ × ℝ))
      (D : Fin 4 → SimplicialComplex ℝ (ℝ × ℝ))
      (U₀₁ U₂₃ W K : SimplicialComplex ℝ (ℝ × ℝ)),
      R.faces.Finite ∧
      (∀ i, (D i).faces.Finite ∧ (D i).space = bnF L d i ∧ D i ≤ R) ∧
      U₀₁.faces = (D 0).faces ∪ (D 1).faces ∧
      U₂₃.faces = (D 2).faces ∪ (D 3).faces ∧
      W.faces = ((D 0 ⊓ D 3).faces ∪ (D 1 ⊓ D 2).faces) ∧
      K.faces = U₀₁.faces ∪ U₂₃.faces ∧
      K.space = m9 L d ∧ K.aiu = 0 := by
  obtain ⟨R, D, U₀₁, U₂₃, W, K, hR, hD, e4b, hU₂₃, hW, hK, hKs⟩ :=
    acbr hd oT
  have aa9 (i : Fin 4) : (D i).aiu = 1 :=
    acbW L d hd.le oT i (D i) (hD i).2.1 (hD i).1
  have hinter (i j : Fin 4) (hij : 2 * d < L)
      (g : ℝ →ᵃ[ℝ] (ℝ × ℝ))
      (hg : bnF L d i ∩ bnF L d j =
        g '' Icc (-d) d) :
      (D i ⊓ D j).aiu = 1 := by
    have oD : (D i ⊓ D j).space = g '' Icc (-d) d := by
      rw [c4R R (D i) (D j) (hD i).2.2 (hD j).2.2,
        (hD i).2.1, (hD j).2.1, hg]
    exact acbX (by linarith [hd]) g
      (D i ⊓ D j) oD (hR.subset (le_trans inf_le_left (hD i).2.2))
  let g₀₁ : ℝ →ᵃ[ℝ] (ℝ × ℝ) :=
    ((ContinuousAffineMap.const ℝ ℝ L - ContinuousAffineMap.id ℝ ℝ).prod
      (ContinuousAffineMap.id ℝ ℝ)).toAffineMap
  let g₂₃ : ℝ →ᵃ[ℝ] (ℝ × ℝ) :=
    ((ContinuousAffineMap.id ℝ ℝ).prod
      (ContinuousAffineMap.const ℝ ℝ L - ContinuousAffineMap.id ℝ ℝ)).toAffineMap
  let g₀₃ : ℝ →ᵃ[ℝ] (ℝ × ℝ) :=
    ((ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.id ℝ ℝ)).toAffineMap
  let g₁₂ : ℝ →ᵃ[ℝ] (ℝ × ℝ) :=
    ((ContinuousAffineMap.const ℝ ℝ L - ContinuousAffineMap.id ℝ ℝ).prod
      (ContinuousAffineMap.const ℝ ℝ L - ContinuousAffineMap.id ℝ ℝ)).toAffineMap
  have hg₀₁ : (g₀₁ : ℝ → ℝ × ℝ) = fun t => (L - t, t) := by
    funext t
    rfl
  have hg₂₃ : (g₂₃ : ℝ → ℝ × ℝ) = fun t => (t, L - t) := by
    funext t
    rfl
  have hg₀₃ : (g₀₃ : ℝ → ℝ × ℝ) = fun t => (t, t) := by
    funext t
    rfl
  have hg₁₂ : (g₁₂ : ℝ → ℝ × ℝ) = fun t => (L - t, L - t) := by
    funext t
    rfl
  have h₀₁ := hinter 0 1 (by linarith [oT]) g₀₁ (by
    rw [hg₀₁]
    simpa [bnF] using acb2 (by linarith [oT]))
  have h₂₃ := hinter 2 3 (by linarith [oT]) g₂₃ (by
    rw [hg₂₃]
    simpa [bnF] using acb3 (by linarith [oT]))
  have h₀₃ := hinter 0 3 (by linarith [oT]) g₀₃ (by
    rw [hg₀₃]
    simpa [bnF] using acb4 (by linarith [oT]))
  have h₁₂ := hinter 1 2 (by linarith [oT]) g₁₂ (by
    rw [hg₁₂]
    simpa [bnF, inter_comm] using acb5 (L := L) (d := d) (by linarith [oT]))
  have hempty (i j : Fin 4) (hij : Disjoint (bnF L d i) (bnF L d j)) :
      (D i ⊓ D j).faces = ∅ := by
    apply acbY
    rw [(hD i).2.1, (hD j).2.1]
    exact hij
  have kqC := hempty 0 2 (by
    simpa [bnF] using acb6 (by linarith [oT]))
  have nbV := hempty 1 3 (by
    simpa [bnF] using acb7 (by linarith [oT]))
  have nbW : ((D 0 ⊓ D 3) ⊓ (D 1 ⊓ D 2)).faces = ∅ := by
    ext s
    constructor
    · intro hs
      have ruv : s ∈ (D 0 ⊓ D 2).faces := ⟨hs.1.1, hs.2.2⟩
      rw [kqC] at ruv
      exact ruv.elim
    · intro hs
      exact hs.elim
  refine ⟨R, D, U₀₁, U₂₃, W, K, hR, hD, e4b, hU₂₃, hW, hK, hKs, ?_⟩
  exact rfZ K (D 0) (D 1) (D 2) (D 3)
    U₀₁ U₂₃ W (hD 0).1 (hD 1).1 (hD 2).1 (hD 3).1 e4b hU₂₃ hK hW
    (aa9 0) (aa9 1) (aa9 2) (aa9 3) h₀₁ h₂₃ h₀₃ h₁₂ kqC nbV nbW
end wZ
end
section
open Set Geometry bc6
namespace Geometry.SimplicialComplex
theorem abPO
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite)
    {C : Set ((ℝ × ℝ) × ℝ)} (hC : Qe C) (hcv : Convex ℝ C)
    (hKC : K.space = C) (hzero : (0 : (ℝ × ℝ) × ℝ) ∈ interior C)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (haC : ((0, a), 0) ∈ frontier C) (hbC : ((0, b), 0) ∈ frontier C) :
    (∀ i, c8 ℝ (arc (frontier C) i)
      {((0, a), 0), ((0, b), 0)}) ∧
    Pairwise (fun i j => arc (frontier C) i ∩ arc (frontier C) j =
      {((0, a), 0), ((0, b), 0)}) ∧
    (∀ i, c8 (ℝ × ℝ) (region (frontier C) i)
      (arc (frontier C) (false, i.2) ∪ arc (frontier C) (true, i.1))) ∧
    (∀ i, region (frontier C) i ∩ graph (frontier C) =
      arc (frontier C) (false, i.2) ∪ arc (frontier C) (true, i.1)) ∧
    Pairwise (fun i j => region (frontier C) i ∩ region (frontier C) j ⊆
      arc (frontier C) (false, i.2) ∪ arc (frontier C) (true, i.1)) ∧
    (⋃ i, region (frontier C) i) = frontier C ∧
    (⋃ i, arc (frontier C) i) = graph (frontier C) := by
  obtain ⟨abRD, abRE, ccV⟩ :=
    K.klp hK hC hcv hKC hzero ha hb haC hbC
  have mJ := hcv.klq hzero ha hb haC hbC
  refine ⟨?_, ?_, ?_, m7b _, mY5 _, klr _, rl6 _⟩
  · rintro ⟨i, j⟩
    cases i
    · exact abRD j
    · exact abRE j
  · intro i j hij
    exact (rbN (frontier C) hij).trans mJ
  · intro i
    exact ccV i.1 i.2
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem abRF
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (oD : K.space = C) (hdim : Module.finrank ℝ E = 3)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hq : q ∈ interior C) (hqA : A q = 0)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (hPC : P.boundary ℝ ⊆ frontier C)
    {a b : E} (hab : a ≠ b)
    (hzero : P.boundary ℝ ∩ {x | A x = 0} = {a, b})
    (hneg : ∃ x ∈ P.boundary ℝ, A x < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < A x) :
    ∃ arc disk : Bool × Bool → Set E,
      (∀ i, c8 ℝ (arc i) {a, b}) ∧
      Pairwise (fun i j => arc i ∩ arc j = {a, b}) ∧
      (∀ i, c8 (ℝ × ℝ) (disk i)
        (arc (false, i.2) ∪ arc (true, i.1))) ∧
      (∀ i, disk i ∩ (⋃ j, arc j) = arc (false, i.2) ∪ arc (true, i.1)) ∧
      Pairwise (fun i j => disk i ∩ disk j ⊆ ⋃ j, arc j) ∧
      (⋃ i, disk i) = frontier C ∧
      (⋃ i, arc i) = frontier C ∩ (P.boundary ℝ ∪ {x | A x = 0}) ∧
      arc (false, false) ∪ arc (false, true) = frontier C ∩ {x | A x = 0} ∧
      (∀ i : Bool, arc (true, i) =
        P.boundary ℝ ∩ {x | if i then A x ≤ 0 else 0 ≤ A x}) ∧
      ∀ i : Bool, disk (i, false) ∪ disk (i, true) =
        frontier C ∩ {x | if i then A x ≤ 0 else 0 ≤ A x} := by
  obtain ⟨arc, disk, aPM, cxh, aSZ, m6Z,
    oL, duH, ace, e4C, e4D⟩ :=
    K.rbM hK hC hcv oD hdim A hq hqA
      P hP hinj hPC hab hzero hneg hpos
  obtain ⟨kS, hpair, _⟩ :=
    kot arc disk (fun i => (aSZ i).1) m6Z
  have bj3 := abRG arc disk A
    (fun i => (aSZ i).1) ace
    (fun x hx => (e4C.subset hx).2) (fun x hx => (e4D.subset hx).2)
    hzero.subset (fun i => (aPM (true, i)).1)
  have r7 : (⋃ i, arc i) = frontier C ∩ (P.boundary ℝ ∪ {x | A x = 0}) := by
    have hsplit : (⋃ i, arc i) =
        (arc (false, false) ∪ arc (false, true)) ∪
          (arc (true, false) ∪ arc (true, true)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨⟨i, j⟩, hx⟩ := mem_iUnion.mp hx
        cases i <;> cases j
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr hx)
      · rintro ((hx | hx) | (hx | hx))
        · exact mem_iUnion.mpr ⟨(false, false), hx⟩
        · exact mem_iUnion.mpr ⟨(false, true), hx⟩
        · exact mem_iUnion.mpr ⟨(true, false), hx⟩
        · exact mem_iUnion.mpr ⟨(true, true), hx⟩
    rw [hsplit, duH, ace]
    ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨hx.1, Or.inr hx.2⟩
      · exact ⟨hPC hx, Or.inl hx⟩
    · rintro ⟨hxC, hxP | hxA⟩
      · exact Or.inr hxP
      · exact Or.inl ⟨hxC, hxA⟩
  refine ⟨arc, disk, aPM, cxh, aSZ, kS, hpair, oL,
    r7, duH, ?_, ?_⟩
  · intro i
    cases i
    · exact bj3.1
    · exact bj3.2
  · intro i
    cases i
    · exact e4C
    · exact e4D
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem rmy (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : Qe s) (hcv : Convex ℝ s)
    (hne : (interior s).Nonempty) (oD : K.space = frontier s)
    (hdim : Module.finrank ℝ E = 3) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {D : Set E} (hD : c8 (ℝ × ℝ) D (P.boundary ℝ))
    (hDs : D ⊆ frontier s)
    (hint : interior ((Subtype.val : frontier s → E) ⁻¹' D) =
      (Subtype.val : frontier s → E) ⁻¹' (D \ P.boundary ℝ))
    (hout : (frontier s \ D).Nonempty) :
    c8 (ℝ × ℝ) (frontier s \ (D \ P.boundary ℝ)) (P.boundary ℝ) := by
  let A := frontier s \ (D \ P.boundary ℝ)
  let U := frontier s \ D
  have hAS : A ⊆ frontier s := sdiff_subset
  have hUS : U ⊆ frontier s := sdiff_subset
  have hAD : (Subtype.val : frontier s → E) ⁻¹' A =
      ((Subtype.val : frontier s → E) ⁻¹' (D \ P.boundary ℝ))ᶜ := by
    ext x
    simp only [A, mem_preimage, mem_sdiff, mem_compl_iff, x.property, true_and]
  have hUD : (Subtype.val : frontier s → E) ⁻¹' U =
      ((Subtype.val : frontier s → E) ⁻¹' D)ᶜ := by
    ext x
    simp only [U, mem_preimage, mem_sdiff, mem_compl_iff, x.property, true_and]
  have hO : IsOpen ((Subtype.val : frontier s → E) ⁻¹' (D \ P.boundary ℝ)) :=
    hint ▸ isOpen_interior
  have hAc : Qe A := by
    let : CompactSpace (frontier s) := isCompact_iff_compactSpace.mp
      (hs.of_isClosed_subset isClosed_frontier hs.isClosed.frontier_subset)
    have hclosed : IsClosed ((Subtype.val : frontier s → E) ⁻¹' A) := by
      rw [hAD]
      exact hO.isClosed_compl
    have hc := hclosed.isCompact.image continuous_subtype_val
    rwa [image_preimage_eq_of_subset (by simpa using hAS)] at hc
  have abQ7 : closure ((Subtype.val : frontier s → E) ⁻¹' U) =
      (Subtype.val : frontier s → E) ⁻¹' A := by
    rw [hUD, closure_compl, hint, ← hAD]
  have h9D : closure U = A :=
    isClosed_frontier.abQ8 hUS hAS abQ7
  have abQ9 : interior ((Subtype.val : frontier s → E) ⁻¹' A) =
      (Subtype.val : frontier s → E) ⁻¹' U := by
    rw [hAD, interior_compl, hD.qZD hDs, ← hUD]
  have hbound : A \ U = P.boundary ℝ := by
    ext x
    simp only [A, U, mem_sdiff]
    have hBD := @hD.1 x
    have hDS := @hDs x
    tauto
  obtain ⟨r, hr⟩ := hD.sdiff_nonempty
  let pole : frontier s := ⟨r, hDs hr.1⟩
  have hAr : (pole : E) ∉ A := fun hx => hx.2 hr
  obtain ⟨d, q, hd, hds, hAd, _, hopen⟩ :=
    K.egh hK hs hcv hne oD
      (F := ℝ × ℝ) (by simpa [Module.finrank_prod] using hdim) pole hAc hAS hAr
  have abRa : interior ((Subtype.val : d → E) ⁻¹' A) =
      (Subtype.val : d → E) ⁻¹' U := by
    rw [abRb hds hopen hAd sdiff_subset,
      abQ9]
    rfl
  exact hd.abRc P hP hinj hAc hAd h9D abRa hbound hout
theorem gRk (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : Qe s) (hcv : Convex ℝ s)
    (hne : (interior s).Nonempty) (oD : K.space = frontier s)
    (hdim : Module.finrank ℝ E = 3) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (aFO : P.boundary ℝ ⊆ frontier s) (p : frontier s)
    (hp : (p : E) ∉ P.boundary ℝ) :
    ∃ D A : Set E, c8 (ℝ × ℝ) D (P.boundary ℝ) ∧
      c8 (ℝ × ℝ) A (P.boundary ℝ) ∧ D ∪ A = frontier s ∧
      D ∩ A = P.boundary ℝ ∧ (p : E) ∈ A \ P.boundary ℝ := by
  obtain ⟨D, hD, hDs, hpD, hint⟩ := K.abQR
    hK hs hcv hne oD hdim P hP hinj aFO p hp
  have hA := K.rmy hK hs hcv hne oD hdim
    P hP hinj hD hDs hint ⟨p, p.property, hpD⟩
  refine ⟨D, frontier s \ (D \ P.boundary ℝ), hD, hA, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_union, mem_sdiff]
    have hDS := @hDs x
    tauto
  · ext x
    simp only [mem_inter_iff, mem_sdiff]
    have hBD := @hD.1 x
    have hDS := @hDs x
    tauto
  · exact ⟨⟨p.property, fun hx => hpD hx.1⟩, hp⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E : Type*} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
noncomputable def cMS (q : E) : E ≃ᴬ[ℝ] E :=
  ContinuousAffineEquiv.constVAdd ℝ E (-q)
noncomputable def gXd (K : SimplicialComplex ℝ E) (q : E) :
    SimplicialComplex ℝ E :=
  (K.wY (cMS q).toContinuousAffineMap).afc
    (cMS q).injective.injOn
structure gb7 (K : SimplicialComplex ℝ E) (q : E) where
  auxiliary : SimplicialComplex ℝ E
  carrier : Set E
  halfspaces : Finset (E →ₗ[ℝ] ℝ)
  iYF : SimplicialComplex ℝ E
  m4h : (gXd K q).faces.Finite
  m4i : (gXd K q).space = cMS q '' K.space
  m4j : ∀ s ∈ (gXd K q).faces, s.card ≤ 3
  m4k : auxiliary.faces.Finite
  m4l : auxiliary.space = (gXd K q).space
  m4m : (0 : E) ∈ auxiliary.vertices
  pure : ∀ s ∈ auxiliary.faces, ∃ t ∈ auxiliary.faces, t.card = 3 ∧ s ⊆ t
  m4n : ∀ s ∈ auxiliary.faces, s.card = 2 →
    {t : Finset E | t ∈ auxiliary.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2
  m4o : (auxiliary.link 0).lJ.pZ.Connected
  compact : Qe carrier
  convex : Convex ℝ carrier
  knw : (0 : E) ∈ interior carrier
  m4p : Disjoint carrier (auxiliary.link 0).space
  m4q : auxiliary.space ∩ carrier = (auxiliary.jZ 0).space ∩ carrier
  m4r : ∀ s ∈ (gXd K q).faces,
    (convexHull ℝ (s : Set E) ∩ carrier).Nonempty →
      (0 : E) ∈ convexHull ℝ (s : Set E)
  m4s : halfspaces.Nonempty
  m4t : ∀ A ∈ halfspaces, A ≠ 0
  m4u : carrier = {x | ∀ A ∈ halfspaces, A x ≤ 1}
  m4v : iYF.faces.Finite
  m4w : iYF.space = frontier carrier
end PoincareMT.aY.a3B
end
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
variable {E : Type*} [Qa E] [Qd ℝ E]
  [DecidableEq E] {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
theorem aqk.e4m
    (T : aqk R D b) {s : Finset E}
    (hs : s ∈ T.disk.faces) (hsF : s ∉ T.boundary.faces) :
    let : Fintype T.ambient.faces := T.finite.fintype
    (T.ambient.m6 s).space ⊆ interior R := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.boundary.faces := (T.finite.subset T.boundary_le).fintype
  let N := T.ambient.m6 s
  let p := s.centroid ℝ id
  have hpN : p ∈ N.space := N.vertices_subset_space
    (T.ambient.blJ (T.aQa hs))
  have hdis : N.space ∩ frontier R = ∅ := by
    calc
      N.space ∩ frontier R = N.space ∩ T.boundary.space :=
        congrArg (fun S => N.space ∩ S) T.bh4.symm
      _ = (T.boundary.m6 s).space :=
        T.ambient.aQO T.boundary T.boundary_le s
      _ = ∅ := T.boundary.bh1
        (T.disk.nonempty_of_mem_faces hs) hsF
  have ab8 : N.jZ p = N :=
    T.ambient.bpt (T.aQa hs)
  have hcv : StarConvex ℝ p N.space := by
    have h := N.gWB {p} (p := p) (by
      simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff])
    simpa only [SimplicialComplex.bUL, ab8] using h
  have hpR : p ∈ R := T.dZW (T.beI.subset
    (T.disk.convexHull_subset_space hs
      (s.centroid_mem_convexHull (T.disk.nonempty_of_mem_faces hs))))
  have aMk : p ∈ interior R := by
    by_contra hp
    exact hdis.subset ⟨hpN, subset_closure hpR, hp⟩
  apply (hcv.isPathConnected hpN).isConnected.isPreconnected.aTT
    isOpen_interior
  · apply disjoint_left.mpr
    exact fun x hx hxN => hdis.subset ⟨hxN, frontier_interior_subset hx⟩
  · exact ⟨p, hpN, aMk⟩
variable [FiniteDimensional ℝ E]
theorem aqk.riB
    (T : aqk R D b) (h3 : Module.finrank ℝ E = 3)
    {s : Finset E} (hs : s ∈ T.boundary.faces) : s.card ≤ 3 := by
  have hbound : s.card ≤ 4 := by
    have h := (T.boundary.indep hs).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe, h3] using h
  by_contra hnot
  have hcard : s.card = Module.finrank ℝ E + 1 := by omega
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (s : Set E))
    (Finset.coe_nonempty.mpr (T.boundary.nonempty_of_mem_faces hs)).convexHull
  have aga := T.boundary.fwq hs hcard hx
  have bYx : IsClosed R := T.dZX ▸
    (T.region.adC (T.finite.subset T.gWV)).isClosed
  rw [T.bh4, interior_frontier bYx] at aga
  exact aga
theorem aqk.knj
    (T : aqk R D b) {s : Finset E}
    (hsD : s ∈ T.disk.faces) (hsF : s ∈ T.boundary.faces) (hscard : s.card = 2) :
    ∃ t ∈ T.boundary.faces, ∃ u ∈ T.boundary.faces,
      s ⊆ t ∧ s ⊆ u ∧ t.card = 3 ∧ u.card = 3 ∧ t ≠ u ∧
      ∀ v ∈ T.boundary.faces, s ⊆ v → v.card = 3 → v = t ∨ v = u := by
  obtain ⟨t, u, htu, heq⟩ := ncard_eq_two.mp
    (T.abFr hsD hsF hscard)
  have ht : t ∈ {v : Finset E | v ∈ T.boundary.faces ∧ v.card = 3 ∧ s ⊆ v} :=
    heq.symm.subset (Or.inl rfl)
  have hu : u ∈ {v : Finset E | v ∈ T.boundary.faces ∧ v.card = 3 ∧ s ⊆ v} :=
    heq.symm.subset (Or.inr rfl)
  exact ⟨t, ht.1, u, hu.1, ht.2.2, hu.2.2, ht.2.1, hu.2.1, htu,
    fun v hv hsv hvc => heq.subset ⟨hv, hvc, hsv⟩⟩
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qa E] [Qd ℝ E]
  [DecidableEq E] {R D : Set E} {b : Cube ≃ₜ D}
noncomputable def aqk.ad3
    (T : aqk R D b) (s : Finset E) : Set E :=
  let : Fintype T.ambient.faces := T.finite.fintype
  (T.ambient.m6 s).space ∩ R
omit [DecidableEq E] in
private theorem riR
    (K : SimplicialComplex ℝ E) [Fintype K.faces] {s : Finset E} {x : E}
    (hx : x ∈ (K.m6 s).space) :
    ∃ t ∈ K.faces, s ⊆ t ∧ x ∈ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨a, ha, hchain, hfa⟩ := (K.dhs f).mp hf.1
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
  have him (i : K.faces) (hi : i ∈ a) : i.val ⊆ m.val := by
    rcases hchain i hi m hm with h | h
    · exact h
    · exact hmax hi h
  have aWL : m.val.centroid ℝ id ∈ f := hfa.symm ▸ Finset.mem_image.mpr ⟨m, hm, rfl⟩
  obtain ⟨u, hu, hsu, hum⟩ := hf.2 _ aWL
  have m4c : (⟨u, hu⟩ : K.faces) = m := K.aGt hum
  have hum' : u = m.val := congrArg Subtype.val m4c
  refine ⟨m.val, m.property, hum' ▸ hsu, ?_⟩
  apply convexHull_min _ (convex_convexHull ℝ _) hxf
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hfa ▸ hy)
  exact convexHull_mono (him i hi)
    (i.val.centroid_mem_convexHull (K.nonempty_of_mem_faces i.property))
theorem aqk.abGN
    [FiniteDimensional ℝ E] (T : aqk R D b)
    (p : T.disk.vertices) (c : E ≃ᴬ[ℝ] V) {s : Finset E} (hps : (p : E) ∈ s)
    {x : E} (hx : x ∈ T.ad3 s) :
    ∃ u ∈ T.ambient.faces, s ⊆ u ∧ u.card = 4 ∧ x ∈ convexHull ℝ (u : Set E) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  obtain ⟨t, ht, hst, hxt⟩ := riR T.ambient hx.1
  have hpt := hst hps
  have bcP : t ∈ (T.ambient.jZ p).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem hpt] using ht⟩
  have hpS : (p : E) ∈ (T.aB3 p).chart.source := T.bKr p
    ((T.ambient.jZ p).subset_space bcP hpt)
  have hpD : (p : E) ∈ D := T.beI.subset (T.disk.vertices_subset_space p.property)
  have hpR : (p : E) ∈ R := by
    rcases (T.aB3 p).model with ⟨hi, _⟩ | ⟨hr, hd⟩
    · exact interior_subset (hi hpS)
    · exact (hr p hpS).mpr ((hd p hpS).mp hpD).1
  obtain ⟨u, hu, htu, huc⟩ := T.ambient.iYw
    T.finite ht ⟨p, subset_convexHull ℝ _ hpt, T.cWG hpR⟩
  have hdim : Module.finrank ℝ E = 3 := by
    simpa [Module.finrank_prod] using c.toAffineEquiv.linear.finrank_eq
  exact ⟨u, hu, hst.trans htu, by simpa [hdim] using huc, convexHull_mono htu hxt⟩
theorem aqk.ei2
    (T : aqk R D b) (p : T.disk.vertices)
    {s : Finset E} (hps : (p : E) ∈ s) :
    T.ad3 s ⊆ (T.aB3 p).chart.source := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  intro x hx
  obtain ⟨t, ht, hst, hxt⟩ := riR T.ambient hx.1
  have hpt := hst hps
  exact T.bKr p ((T.ambient.jZ p).convexHull_subset_space
    ⟨ht, by simpa only [Finset.insert_eq_of_mem hpt] using ht⟩ hxt)
theorem cjl.abGF
    [FiniteDimensional ℝ E] {T : aqk R D b}
    {c : E ≃ᴬ[ℝ] V} (O : cjl T c)
    (p q : T.disk.vertices) {s : Finset E} (hs : s ∈ T.disk.faces)
    (hsc : s.card = 3) (hps : (p : E) ∈ s) (hqs : (q : E) ∈ s) :
    T.ad3 s ∩ {x | 0 ≤ O.height p x} =
      T.ad3 s ∩ {x | 0 ≤ O.height q x} := by
  have hpS := T.ei2 p hps
  have hqS := T.ei2 q hqs
  have hR : T.ad3 s ⊆ R := inter_subset_right
  have hpoint (x : E) (hx : x ∈ T.ad3 s) (hxD : x ∉ D) :
      0 < O.height p x * O.height q x := by
    obtain ⟨u, hu, hsu, huc, hxu⟩ := T.abGN p c hps hx
    have hpn : ((T.aB3 p).chart x).2 ≠ 0 := by
      intro h
      apply hxD
      apply (O.height_eq_zero_iff p (hpS hx) (hR hx)).mp
      exact mul_eq_zero_of_right _ h
    have hqn : ((T.aB3 q).chart x).2 ≠ 0 := by
      intro h
      apply hxD
      apply (O.height_eq_zero_iff q (hqS hx) (hR hx)).mp
      exact mul_eq_zero_of_right _ h
    exact O.m3w p q hs hsc hps hqs hu huc hsu hxu hpn hqn
  apply O.m3u p q hR hpS hqS
  · intro x hx
    by_cases hxD : x ∈ D
    · change 0 ≤ O.height q x
      rw [(O.height_eq_zero_iff q (hqS hx.1) (hR hx.1)).mpr hxD]
    · have hprod := hpoint x hx.1 hxD
      by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hx.2 (le_of_not_ge hn))) hprod
  · intro x hx
    by_cases hxD : x ∈ D
    · change O.height q x ≤ 0
      rw [(O.height_eq_zero_iff q (hqS hx.1) (hR hx.1)).mpr hxD]
    · have hprod := hpoint x hx.1 hxD
      by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hx.2 (le_of_not_ge hn))) hprod
end PoincareMT.aY.afP
end
section
open Set Metric Geometry Filter
open scoped Topology
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)
local notation "P2" => (ℝ × ℝ)
variable {E : Type*} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
theorem aqk.iWA
    (T : aqk R D b) (p : T.disk.vertices)
    (ah0 : (p : E) ∈ frontier R) :
    c8 P2 ((T.aiQ p).space ∩ frontier R)
      (((T.aiQ p).space ∩ frontier R) ∩
        ((T.aiQ p).link p).space) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.boundary.faces := (T.finite.subset T.boundary_le).fintype
  let N := T.boundary.m6 {(p : E)}
  let H := (T.aB3 p).chart
  have hN : N.faces.Finite := T.boundary.cwl {(p : E)}
  have hNK : N ≤ T.aiQ p :=
    T.ambient.bG0 T.boundary T.boundary_le _
  have hNs : N.space = (T.aiQ p).space ∩ frontier R := by
    simpa only [aqk.aiQ, T.bh4] using
      (T.ambient.aQO
        T.boundary T.boundary_le {(p : E)}).symm
  have hpK : (p : E) ∈ T.ambient.vertices := T.aQa p.property
  have hpF : (p : E) ∈ T.boundary.vertices := by
    obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.mp
      (T.bh4.symm.subset ah0)
    exact T.boundary.ala hs
      ((T.ambient.vertex_mem_convexHull_iff hpK (T.boundary_le hs)).mp hps)
  have hpN : (p : E) ∈ N.vertices := by
    simpa only [N, Finset.centroid_singleton, id_eq] using
      T.boundary.blJ hpF
  have ab8 : N.jZ p = N := by
    simpa only [N, Finset.centroid_singleton, id_eq] using
      T.boundary.bpt hpF
  have ace : (N.link p).space = N.space ∩ ((T.aiQ p).link p).space :=
    (T.aiQ p).cEv N hNK p ab8
  obtain ⟨_, _, _, hsource, f0, hf0, _, _, _, hvalue⟩ :=
    T.dhH p
  have hNS : N.space ⊆ H.source :=
    (SimplicialComplex.zV hNK).trans hsource
  have hNF : N.space ⊆ frontier R := hNs.subset.trans inter_subset_right
  have hpH : (p : E) ∈ H.source := hNS (N.vertices_subset_space hpN)
  have kF : ∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1 := by
    rcases (T.aB3 p).model with ⟨lU, _⟩ | ⟨kF, _⟩
    · exact False.elim (ah0.2 (lU hpH))
    · exact kF
  let ell : V →L[ℝ] ℝ :=
    { toFun := fun z => z.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  let rho : V →L[ℝ] P2 :=
    { toFun := fun z => (z.1.2, z.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  let a : P2 →L[ℝ] V :=
    { toFun := fun z => ((0, z.1), z.2)
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp
      cont := by fun_prop }
  have hell : ell.toContinuousAffineMap.toAffineMap.linear ≠ 0 := by
    intro he
    have h := congrArg (fun m : V →ₗ[ℝ] ℝ => m ((1, 0), 0)) he
    change (1 : ℝ) = 0 at h
    exact one_ne_zero h
  have cW := H.aN7 ell.toContinuousAffineMap hell kF
  obtain ⟨q, hqs, _, abR, _⟩ := H.ftk
    ell.toContinuousAffineMap cW a.toContinuousAffineMap rho.toContinuousAffineMap
    (fun z => rfl) (by
      intro z hz
      change ((0, z.1.2), z.2) = z
      exact Prod.ext (Prod.ext hz.symm rfl) rfl)
    (fun _ => rfl) ⟨p, ah0⟩
  let f : E → P2 := fun x => rho (H x)
  have iX9 : N.n9 H := by
    let add : V →ᴬ[ℝ] V :=
      ContinuousAffineMap.id ℝ V + ContinuousAffineMap.const ℝ V (H p)
    have hfN : N.n9 f0 := fun s hs => hf0 s (hNK hs)
    apply (hfN.postcomp add).congr
    intro x _
    change f0 x + H p = H x
    rw [hvalue x, sub_add_cancel]
  have hf : N.n9 f := iX9.postcomp rho.toContinuousAffineMap
  have hi : InjOn f N.space := by
    intro x hx y hy hxy
    change ((H x).1.2, (H x).2) = ((H y).1.2, (H y).2) at hxy
    have amE := (cW.apply_mem_iff (hNS hx)).mpr (hNF hx)
    have hyzero := (cW.apply_mem_iff (hNS hy)).mpr (hNF hy)
    exact H.injOn (hNS hx) (hNS hy)
      (Prod.ext (Prod.ext (amE.trans hyzero.symm)
        (congrArg (fun z : P2 => z.1) hxy)) (congrArg (fun z : P2 => z.2) hxy))
  let K := T.boundary.aaB
  have hpK' : (p : E) ∈ K.vertices :=
    (T.boundary.bbp {(p : E)}) hpN
  obtain ⟨r, hr, hrN⟩ := K.b3e
    T.boundary.buk hpK'
  have btX : K.space = frontier R :=
    T.boundary.azA.aaN.trans T.bh4
  have bUJ : K.jZ p = N :=
    (T.boundary.bNp hpF).symm
  have hcont : ContinuousAt (Subtype.val : frontier R → E) ⟨p, ah0⟩ :=
    continuous_subtype_val.continuousAt
  have hnhds : (Subtype.val ⁻¹' N.space : Set (frontier R)) ∈ 𝓝 ⟨p, ah0⟩ := by
    apply Filter.mem_of_superset (hcont.preimage_mem_nhds (ball_mem_nhds (p : E) hr))
    intro x hx
    exact bUJ ▸ hrN ⟨btX.symm.subset x.property, hx⟩
  have hpq : (⟨p, ah0⟩ : frontier R) ∈ q.source := by
    rw [hqs]
    exact hpH
  have aEo : q ⟨p, ah0⟩ ∈ interior (q '' (Subtype.val ⁻¹' N.space)) :=
    mem_interior_iff_mem_nhds.mpr (q.image_mem_nhds hpq hnhds)
  have himage : q '' (Subtype.val ⁻¹' N.space) ⊆ f '' N.space := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (abR x).symm⟩
  have hint : f p ∈ interior (f '' N.space) := by
    have h := interior_mono himage aEo
    rwa [abR ⟨p, ah0⟩] at h
  let J := hf.afc hi
  have hJ : J.faces.Finite := hf.apx hi hN
  have hpJ : f p ∈ J.vertices := by
    rw [hf.aTS hi]
    exact ⟨p, hpN, rfl⟩
  have dmh : f p ∈ interior J.space := by
    rw [hf.akX hi]
    exact hint
  have bpr : (J.jZ (f p)).space = f '' N.space := by
    simpa only [ab8] using hf.df7 hi hpN
  have a2e : (J.link (f p)).space = f '' (N.link p).space :=
    hf.blI hi hpN
  have hball := J.f8D hJ hpJ dmh
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  rw [bpr, a2e] at hball
  obtain ⟨e, he, heval⟩ := (hf.afb hN).akI hi
  have abz : (N.link p).space ⊆ N.space :=
    SimplicialComplex.zV (fun _ hs => hs.1)
  have l5J : c8 P2 N.space (N.link p).space := by
    apply hball.bnm abz e he
    intro x
    rw [heval x]
    constructor
    · exact fun hx => mem_image_of_mem f hx
    · rintro ⟨y, hy, hyx⟩
      exact hi (abz hy) x.property hyx ▸ hy
  simpa only [ace, hNs] using l5J
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
variable {E : Type*} [Qa E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
private theorem abFs {α β : ℝ} (hαβ : α < β)
    (a : E) (f : ℝ → E) (hf : fF f (Icc α β))
    (hi : InjOn f (Icc α β)) :
    c8 ℝ ({a} ×ˢ Icc α β : Set (E × ℝ)) {(a, α), (a, β)} ∧
      ∃ e : ({a} ×ˢ Icc α β : Set (E × ℝ)) ≃ₜ (f '' Icc α β),
        e.f8 ∧ ∀ x, (e x : E) = f (x : E × ℝ).2 := by
  have hI := aa2 hαβ
  have hcopy := hI
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ := hcopy
  let j : ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.const ℝ ℝ a).prod (ContinuousAffineMap.id ℝ ℝ)
  have hj : fF j (Icc α β) :=
    ⟨K, hK, hKI, K.wY j⟩
  have hji : InjOn j (Icc α β) := fun _ _ _ _ h => congrArg Prod.snd h
  have brG : j '' Icc α β = ({a} ×ˢ Icc α β : Set (E × ℝ)) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨rfl, ht⟩
    · rintro ⟨hx, ht⟩
      exact ⟨x.2, ht, Prod.ext hx.symm rfl⟩
  have hpair := hI.affine_image j hji
  have aT8 : c8 ℝ ({a} ×ˢ Icc α β : Set (E × ℝ))
      {(a, α), (a, β)} := by
    rw [brG, image_pair] at hpair
    simpa only [j, ContinuousAffineMap.prod_apply, ContinuousAffineMap.coe_const,
      ContinuousAffineMap.coe_id, Function.const_apply, id_eq] using hpair
  have hex := hj.akI hji
  rw [brG] at hex
  obtain ⟨J, hJ, aPL⟩ := hex
  obtain ⟨F, hF, aos⟩ := hf.akI hi
  refine ⟨aT8, J.symm.trans F, hJ.symm.trans hF, ?_⟩
  intro x
  have hx : J ⟨(x : E × ℝ).2, x.property.2⟩ = x := by
    apply Subtype.ext
    rw [aPL]
    exact Prod.ext x.property.1.symm rfl
  change (F (J.symm x) : E) = f (x : E × ℝ).2
  have hinv : J.symm x = ⟨(x : E × ℝ).2, x.property.2⟩ := by
    exact (congrArg J.symm hx.symm).trans (J.symm_apply_apply _)
  rw [hinv, aos]
private theorem abFt {B : Set E} {a z : E}
    (hB : c8 ℝ B {a, z}) (α : ℝ) :
    ∃ e : (B ×ˢ {α} : Set (E × ℝ)) ≃ₜ B,
      e.f8 ∧ ∀ x, (e x : E) = (x : E × ℝ).1 := by
  have hcopy := hB
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKB, _⟩, _⟩, _⟩ := hcopy
  let j : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E α)
  have hj : fF j B := ⟨K, hK, hKB, K.wY j⟩
  have hji : InjOn j B := fun _ _ _ _ h => congrArg Prod.fst h
  have brG : j '' B = (B ×ˢ {α} : Set (E × ℝ)) := by
    change (fun x : E => (x, α)) '' B = B ×ˢ {α}
    exact (prod_singleton (s := B) (b := α)).symm
  have hex := hj.akI hji
  rw [brG] at hex
  obtain ⟨J, hJ, aPL⟩ := hex
  refine ⟨J.symm, hJ.symm, ?_⟩
  intro x
  have hx : J ⟨(x : E × ℝ).1, x.property.1⟩ = x := by
    apply Subtype.ext
    rw [aPL]
    exact Prod.ext rfl x.property.2.symm
  have hinv : J.symm x = ⟨(x : E × ℝ).1, x.property.1⟩ := by
    exact (congrArg J.symm hx.symm).trans (J.symm_apply_apply _)
  exact congrArg Subtype.val hinv
theorem mKT {B N Q : Set E} (a : Bool → E)
    (hB : c8 ℝ B {a false, a true}) (ha : a false ≠ a true)
    (hN : c8 (ℝ × ℝ) N (B ∪ Q))
    (hQ : c8 ℝ Q {a false, a true})
    (hBQ : B ∩ Q = {a false, a true}) {α β : ℝ} (hαβ : α < β)
    (F : Bool → ℝ → E)
    (hF : ∀ i, fF (F i) (Icc α β))
    (hi : ∀ i, InjOn (F i) (Icc α β))
    (hFa : ∀ i, F i α = a i)
    (hFQ : ∀ i, F i '' Icc α β ⊆ Q)
    (hdis : Disjoint (F false '' Icc α β) (F true '' Icc α β)) :
    ∃ H : (B ×ˢ Icc α β : Set (E × ℝ)) ≃ₜ N, H.f8 ∧
      (∀ x : B, (H ⟨((x : E), α), x.property, le_rfl, hαβ.le⟩ : E) = x) ∧
      (∀ i (t : Icc α β),
        (H ⟨(a i, (t : ℝ)), by
          refine ⟨hB.1 ?_, t.property⟩
          cases i <;> simp⟩ : E) = F i t) ∧
      (∀ x : (B ×ˢ Icc α β : Set (E × ℝ)),
        (H x : E) ∈ Q ↔ (x : E × ℝ).1 ∈ ({a false, a true} : Set E) ∨
          (x : E × ℝ).2 = β) ∧
      ∀ x : (B ×ˢ Icc α β : Set (E × ℝ)),
        (H x : E) ∈ B ↔ (x : E × ℝ).2 = α := by
  have hI := aa2 hαβ
  let A : Set (E × ℝ) := B ×ˢ {α}
  let U : Set (E × ℝ) := ({a false, a true} ×ˢ Icc α β) ∪ (B ×ˢ {β})
  let d : Bool → Set (E × ℝ) := fun i => {a i} ×ˢ Icc α β
  let D : Bool → Set E := fun i => F i '' Icc α β
  let aS : Bool → E × ℝ := fun i => (a i, α)
  let cS : Bool → E × ℝ := fun i => (a i, β)
  let C : Bool → E := fun i => F i β
  have awT := hB.m3z ha hαβ false
  change c8 ℝ A {aS false, aS true} ∧
    c8 ℝ U {aS false, aS true} ∧
    A ∪ U = ({a false, a true} ×ˢ Icc α β) ∪ (B ×ˢ {α, β}) ∧
    A ∩ U = {aS false, aS true} at awT
  have hdi (i : Bool) :
      c8 ℝ (d i) {aS i, cS i} ∧
        ∃ e : d i ≃ₜ D i, e.f8 ∧
          ∀ x, (e x : E) = F i (x : E × ℝ).2 :=
    abFs hαβ (a i) (F i) (hF i) (hi i)
  choose e he heval using fun i => (hdi i).2
  have hDi (i : Bool) : c8 ℝ (D i) {a i, C i} := by
    simpa only [D, C, image_pair, hFa i] using hI.image (hF i) (hi i)
  have hds (i : Bool) : d i ⊆ U := by
    intro x hx
    refine Or.inl ⟨?_, hx.2⟩
    cases i
    · exact Or.inl hx.1
    · exact Or.inr hx.1
  have abFu : Disjoint (d false) (d true) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact ha (hx.1.symm.trans hy.1)
  have hAC (i : Bool) : a i ≠ C i := by
    intro h
    exact hαβ.ne (hi i ⟨le_rfl, hαβ.le⟩ ⟨hαβ.le, le_rfl⟩ ((hFa i).trans h))
  obtain ⟨u, hu, qUq, _, hua⟩ :=
    c8.mYU
      d D aS cS a C awT.2.1 hQ (fun i => (hdi i).1) hDi hds hFQ
      (fun h => ha (congrArg Prod.fst h)) ha
      (fun _ h => hαβ.ne (congrArg Prod.snd h)) hAC abFu hdis e he
      (fun i => (heval i _).trans (hFa i)) (fun i => heval i _)
  obtain ⟨z, hz, aB0⟩ := abFt hB α
  have hAz (x : A) : (x : E × ℝ) ∈ U ↔ (z x : E) ∈ Q := by
    have hsource : (x : E × ℝ) ∈ U ↔
        (x : E × ℝ) ∈ ({aS false, aS true} : Set (E × ℝ)) := by
      rw [← awT.2.2.2]
      simp only [mem_inter_iff, x.property, true_and]
    have htarget : (z x : E) ∈ Q ↔ (z x : E) ∈ ({a false, a true} : Set E) := by
      rw [← hBQ]
      simp only [mem_inter_iff, (z x).property, true_and]
    rw [hsource, htarget, aB0]
    have htime : (x : E × ℝ).2 = α := x.property.2
    simp only [aS, mem_insert_iff, mem_singleton_iff, Prod.ext_iff, htime, and_true]
  have hagree (x : E × ℝ) (hxA : x ∈ A) (hxU : x ∈ U) :
      (z ⟨x, hxA⟩ : E) = u ⟨x, hxU⟩ := by
    have b29 : x ∈ ({aS false, aS true} : Set (E × ℝ)) :=
      awT.2.2.2.subset ⟨hxA, hxU⟩
    rw [aB0]
    rcases b29 with hx | hx
    · have h := hua false
      have heq : (⟨x, hxU⟩ : U) = ⟨aS false, hds false ((hdi false).1.1 (Or.inl rfl))⟩ :=
        Subtype.ext hx
      rw [heq, h]
      exact congrArg Prod.fst hx
    · have h := hua true
      have heq : (⟨x, hxU⟩ : U) = ⟨aS true, hds true ((hdi true).1.1 (Or.inl rfl))⟩ :=
        Subtype.ext hx
      rw [heq, h]
      exact congrArg Prod.fst hx
  obtain ⟨v, hv, hvA, hvU⟩ := Homeomorph.a8h z u hz hu hAz hagree
  have afm : c8 (ℝ × ℝ) (B ×ˢ Icc α β) (A ∪ U) := by
    rw [awT.2.2.1]
    exact hB.prod hI
  obtain ⟨H, hH, hHv, _⟩ := afm.exists_extension hN v hv
  have hHA (x : A) : (H ⟨x, afm.1 (Or.inl x.property)⟩ : E) = z x :=
    (congrArg Subtype.val (hHv ⟨x, Or.inl x.property⟩)).trans (hvA x)
  have hHU (x : U) : (H ⟨x, afm.1 (Or.inr x.property)⟩ : E) = u x :=
    (congrArg Subtype.val (hHv ⟨x, Or.inr x.property⟩)).trans (hvU x)
  have bso := H.aH0 z
    (fun _ hx => afm.1 (Or.inl hx)) (fun _ hx => hN.1 (Or.inl hx))
    (fun x => Subtype.ext (hHA x))
  have hUmem := H.aH0 u
    (fun _ hx => afm.1 (Or.inr hx)) (fun _ hx => hN.1 (Or.inr hx))
    (fun x => Subtype.ext (hHU x))
  refine ⟨H, hH, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hHA ⟨((x : E), α), x.property, rfl⟩).trans (aB0 _)
  · intro i t
    have h := congrArg Subtype.val (qUq i ⟨(a i, (t : ℝ)), rfl, t.property⟩)
    exact (hHU ⟨(a i, (t : ℝ)), hds i ⟨rfl, t.property⟩⟩).trans
      (h.trans (heval i _))
  · intro x
    rw [← hUmem x]
    change (((x : E × ℝ).1 ∈ {a false, a true} ∧ (x : E × ℝ).2 ∈ Icc α β) ∨
      ((x : E × ℝ).1 ∈ B ∧ (x : E × ℝ).2 = β)) ↔ _
    simp only [x.property.1, x.property.2, and_true, true_and]
  · intro x
    rw [← bso x]
    change ((x : E × ℝ).1 ∈ B ∧ (x : E × ℝ).2 = α) ↔ _
    simp only [x.property.1, true_and]
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace PoincareMT.aY.cE5
variable {X E : Type*} [TopologicalSpace X]
  [Qa E] [Qd ℝ E] [FiniteDimensional ℝ E]
  {D S : Set X} {eps : ℝ} {g : S × Ico (0 : ℝ) eps → X}
local notation "M" => (ℝ × E)
omit [Qd ℝ E] [FiniteDimensional ℝ E] in
private theorem rln (B : Qc X M)
    (hB : ∀ x ∈ B.source, x ∈ D ↔ (B x).1 ≤ 0) (x : X) (hx : x ∈ B.source) :
    x ∈ frontier D ↔ (B x).1 = 0 := by
  have hi : B.IsImage D {p | p.1 ≤ 0} := fun {y} hy => (hB y hy).symm
  have heq : frontier {p : M | p.1 ≤ 0} = {p | p.1 = 0} := by
    change frontier ((Prod.fst : M → ℝ) ⁻¹' Iic 0) = (Prod.fst : M → ℝ) ⁻¹' {0}
    rw [← isOpenMap_fst.preimage_frontier_eq_frontier_preimage continuous_fst, frontier_Iic]
  have h := hi.frontier.apply_mem_iff hx
  rw [heq] at h
  exact h.symm
theorem compatible (c d : cE5 (E := E) (D := D) g)
    (hg : ∀ p, g p ∈ D) (hinj : Function.Injective g)
    (lV : c.original.symm.trans d.original ∈ jz M) :
    c.chart.symm.trans d.chart ∈ jz M := by
  let T := c.original.symm.trans d.original
  let H := c.chart.symm.trans d.chart
  let a := ContinuousLinearMap.fst ℝ ℝ E
  let v : M := (1, 0)
  let Z : M →L[ℝ] M := ContinuousLinearMap.id ℝ M - a.smulRight v
  have hZ (p : M) : Z p = (0, p.2) := by
    apply Prod.ext <;> simp [Z, a, v]
  have hT : k7 T T.source :=
    (amL _).mp lV
  have hzero : ∀ p ∈ T.source, a p = 0 → a (T p) = 0 := by
    intro p hp hp0
    have hc := rln c.original c.knI
      (c.original.symm p) (c.original.map_target hp.1)
    rw [c.original.right_inv hp.1] at hc
    have hd := rln d.original d.knI (c.original.symm p) hp.2
    exact hd.mp (hc.mpr hp0)
  let W := Z ⁻¹' T.source
  have hW : IsOpen W := T.open_source.preimage Z.continuous
  have hTZ : k7 (T ∘ Z) W := by
    have h := hT.comp (adV Z.toContinuousAffineMap isOpen_univ)
    change k7 (T ∘ Z) (univ ∩ W) at h
    simpa only [univ_inter] using h
  have kJ : k7 (fun p => (T (Z p)).2) W := by
    have h := (adV
      (ContinuousLinearMap.snd ℝ ℝ E).toContinuousAffineMap isOpen_univ).comp hTZ
    change k7 (fun p => (T (Z p)).2)
      (W ∩ (T ∘ Z) ⁻¹' univ) at h
    simpa only [preimage_univ, inter_univ, Function.comp_def] using h
  have abH : k7
      (fun p : M => (p.1, (T (0, p.2)).2)) W := by
    apply ((adV a.toContinuousAffineMap hW).prod_mk kJ).congr
    intro p _
    change (p.1, (T (Z p)).2) = (p.1, (T (0, p.2)).2)
    rw [hZ]
  have abNA : k7
      (fun p : M => if 0 ≤ p.1 then T p else (p.1, (T (0, p.2)).2))
      (T.source ∩ W) := by
    have h := hT.abNB a v hzero
    change k7
      (fun p => if 0 ≤ p.1 then T p else a p • v + Z (T (Z p))) (T.source ∩ W) at h
    apply h.congr
    intro p _
    by_cases ht : 0 ≤ p.1
    · simp only [if_pos ht]
    · simp only [if_neg ht]
      rw [hZ, hZ]
      apply Prod.ext <;> simp [a, v]
  have hpos : k7 H (H.source ∩ {p : M | 0 < p.1}) := by
    apply (hT.mono (H.open_source.inter (isOpen_lt continuous_const continuous_fst))
      (fun p hp => (c.kn2 d hg p hp.1 hp.2.le).1)).congr
    intro p hp
    exact (c.kn2 d hg p hp.1 hp.2.le).2.symm
  have hneg : k7 H (H.source ∩ {p : M | p.1 < 0}) := by
    have hsub : H.source ∩ {p : M | p.1 < 0} ⊆ W := by
      intro p hp
      change Z p ∈ T.source
      rw [hZ]
      exact (c.m5K d hg hinj p hp.1 hp.2.le).1
    apply (abH.mono (H.open_source.inter
      (isOpen_lt continuous_fst continuous_const)) hsub).congr
    intro p hp
    exact (c.m5K d hg hinj p hp.1 hp.2.le).2.symm
  have iJ : k7 H (H.source ∩ (T.source ∩ W)) := by
    apply (abNA.mono (H.open_source.inter (T.open_source.inter hW)) inter_subset_right).congr
    intro p hp
    dsimp only
    by_cases ht : 0 ≤ p.1
    · rw [if_pos ht]
      exact (c.kn2 d hg p hp.1 ht).2.symm
    · rw [if_neg ht]
      exact (c.m5K d hg hinj p hp.1 (lt_of_not_ge ht).le).2.symm
  apply (amL _).mpr
  apply k7.locality
  intro p hp
  by_cases hp0 : 0 < p.1
  · exact ⟨{p : M | 0 < p.1}, hp0, hpos⟩
  by_cases hp1 : p.1 < 0
  · exact ⟨{p : M | p.1 < 0}, hp1, hneg⟩
  have hpzero : p.1 = 0 := le_antisymm (le_of_not_gt hp0) (le_of_not_gt hp1)
  have hpT : p ∈ T.source := (c.kn2 d hg p hp hpzero.ge).1
  refine ⟨T.source ∩ W, ⟨hpT, ?_⟩, iJ⟩
  change Z p ∈ T.source
  rw [hZ]
  have heq : (0, p.2) = p := Prod.ext hpzero.symm rfl
  rw [heq]
  exact hpT
end PoincareMT.aY.cE5
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qd ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
  [Qa F] [Qd ℝ F] [FiniteDimensional ℝ F]
theorem f8.m6w
    {s : Set E} {C : Set F} {e : s ≃ₜ frontier C} (he : e.f8)
    (hC : Qe C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : Module.finrank ℝ F = 3) (A : E →ᵃ[ℝ] ℝ) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = s ∧
      K.aTV A ∧
      (∀ t ∈ K.faces, ∃ u ∈ K.faces, u.card = 3 ∧ t ⊆ u) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {u : Finset E | u ∈ K.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      ∀ p ∈ K.vertices, IsConnected (K.link p).space := by
  have hcopy := he
  obtain ⟨_, ⟨J, hJ, hJs, _⟩, _⟩ := hcopy
  have hlocal (x : J.space) : ∃ d q : Set E,
      c8 (ℝ × ℝ) d q ∧ d ⊆ J.space ∧ (x : E) ∈ d \ q ∧
        IsOpen ((Subtype.val : J.space → E) ⁻¹' (d \ q)) := by
    obtain ⟨d, q, hd, hds, hx, hopen⟩ :=
      he.iMW hC hcv hne
        (V := ℝ × ℝ) (by simpa using hdim) ⟨x, hJs.subset x.property⟩
    refine ⟨d, q, hd, hds.trans hJs.symm.subset, hx, ?_⟩
    exact hopen.preimage (Homeomorph.setCongr hJs).continuous
  obtain ⟨K, hK, hKJ, hKA, ac6⟩ :=
    J.m57 hJ hlocal A
  have dgn : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  refine ⟨K, hK, hKJ.aaN.trans hJs, hKA, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, htu, huc⟩ := K.gRE hK ac6 t ht
    exact ⟨u, hu, by simpa only [dgn] using huc, htu⟩
  · intro t ht htc
    have ace := K.gRF hK ac6 t ht
      (htc.trans dgn.symm)
    rw [K.a7d, htc] at ace
    exact ace
  · intro p hp
    have ace := K.iQg hK ac6 {p} hp
      (by simp [dgn])
    simpa only [Geometry.SimplicialComplex.aYo] using ace
end Homeomorph
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
theorem qGf {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (e : OpenPartialHomeomorph cZ M)
    (U : TopologicalSpace.Opens cZ) (hU : Nonempty U)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target) :
    letI : Nonempty U := hU
    letI := U.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (e.subtypeRestr hU) (e.subtypeRestr hU).source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (e.subtypeRestr hU).symm (e.subtypeRestr hU).target := by
  letI : Nonempty U := hU
  letI := U.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let b := U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  constructor
  · change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (e ∘ Subtype.val) _
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hf.comp (contMDiff_isOpenEmbedding
      (I := 𝓡 3) (n := ∞) U.isOpen.isOpenEmbedding_subtypeVal).contMDiffOn (fun _ hx => hx)
  · have hrange (y : M) (hy : y ∈ (e.subtypeRestr hU).target) :
        e.symm y ∈ Set.range (Subtype.val : U → cZ) := by
      refine ⟨(e.subtypeRestr hU).symm y, ?_⟩
      exact e.subtypeRestr_symm_apply hU hy
    have hs := (contMDiffOn_isOpenEmbedding_symm (I := 𝓡 3) (n := ∞)
      U.isOpen.isOpenEmbedding_subtypeVal).comp
        (hg.mono (e.subtypeRestr_target_subset hU)) hrange
    apply hs.congr
    intro y hy
    apply Subtype.ext
    exact (e.subtypeRestr_symm_apply hU hy).trans
      (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
        (f := (Subtype.val : U → cZ))
        (h := U.isOpen.isOpenEmbedding_subtypeVal) (hrange y hy)).symm
namespace auV
variable {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
  [Nonempty (F.slice T).carrier] {i : Fin (F.event T hT).w6}
  (P : auV F T hT i)
theorem qI5 {y : azS F T hT}
    (hy : y ∈ P.aL8.target) :
    (P.aL8.symm y).val = a02 (P.cwa y.val) := by
  change ((P.eZS.subtypeRestr coF).symm y.val).val = _
  simp only [aL8, OpenPartialHomeomorph.symm_target,
    OpenPartialHomeomorph.subtypeRestr_source, OpenPartialHomeomorph.symm_source,
    Set.mem_preimage] at hy
  exact P.eZS.subtypeRestr_symm_apply coF hy
theorem aafr :
    letI : Nonempty auW := coF
    letI := auW.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ P.aL8 P.aL8.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ P.aL8.symm P.aL8.target := by
  letI : Nonempty auW := coF
  letI := auW.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  constructor
  · have hdom : Set.MapsTo (Subtype.val : auW → cZ)
        P.aL8.source P.eZS.source := by
      intro x hx
      rw [P.eZN] at hx
      exact ⟨hx, by simpa only [auW, TopologicalSpace.Opens.mem_mk,
        Metric.mem_ball, dist_zero_right] using x.property⟩
    have hs := P.qI6.comp
      (contMDiff_isOpenEmbedding (I := 𝓡 3) (n := ∞)
        auW.isOpen.isOpenEmbedding_subtypeVal).contMDiffOn hdom
    have hcoe : ContMDiffOn (𝓡 3) (𝓡 3) ∞
        (Subtype.val ∘ P.aL8) P.aL8.source :=
      hs.congr (fun x hx => P.gPM
        (by rwa [P.eZN] at hx))
    intro x hx
    exact (ContMDiffWithinAt.subtypeVal_comp_iff
      (azS F T hT) P.aL8 P.aL8.source x).mp (hcoe x hx)
  · have hdom : Set.MapsTo
        (Subtype.val : azS F T hT → (F.slice (F.event T hT).kQ).carrier)
        P.aL8.target P.eZS.target := by
      intro y hy
      rwa [P.f48] at hy
    have hs := P.qI7.comp contMDiff_subtype_val.contMDiffOn hdom
    have hrange (y : azS F T hT) (hy : y ∈ P.aL8.target) :
        a02 (P.cwa y.val) ∈
          Set.range (Subtype.val : auW → cZ) :=
      ⟨P.aL8.symm y, P.qI5 hy⟩
    have hcomp := (contMDiffOn_isOpenEmbedding_symm (I := 𝓡 3) (n := ∞)
      auW.isOpen.isOpenEmbedding_subtypeVal).comp hs hrange
    apply hcomp.congr
    intro y hy
    apply Subtype.ext
    exact (P.qI5 hy).trans
      (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
        (f := (Subtype.val : auW → cZ))
        (h := auW.isOpen.isOpenEmbedding_subtypeVal) (hrange y hy)).symm
end auV
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
noncomputable def cUM : Set (F.slice (F.event T hT).kQ).carrier :=
  ⋃ i : S, (P i.val).collar '' (Set.univ ×ˢ ({0} : Set ℝ))
theorem z98 : Qe (cUM F T hT P S) := by
  apply isCompact_iUnion
  intro i
  rw [(P i.val).eA4]
  exact z99 F T hT i.val
noncomputable def aEE :
    TopologicalSpace.Opens (F.slice (F.event T hT).kQ).carrier :=
  ⟨(cUM F T hT P S)ᶜ, (z98 F T hT P S).isClosed.isOpen_compl⟩
theorem mAi (i : Fin (F.event T hT).w6) (positive : Bool) :
    ((P i).cLh positive).target ⊆ aEE F T hT P S := by
  intro x hx hbad
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hbad
  by_cases hij : i = j.val
  · exact Set.disjoint_left.mp ((P i).z8s positive)
      hx (hij.symm ▸ hj)
  · apply Set.disjoint_left.mp ((P i).f4P (P j.val) hij)
      ((P i).mzW positive hx)
    apply Set.image_mono _ hj
    intro z hz
    exact ⟨hz.1, by simpa only [Set.mem_singleton_iff.mp hz.2] using
      (show          (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)⟩
theorem iKE (i : Fin (F.event T hT).w6) (positive : Bool) :
    Nonempty (aEE F T hT P S) := by
  refine ⟨⟨(P i).collar (bpn positive (aAq 0, 1 / 2)), ?_⟩⟩
  exact mAi F T hT P S i positive
    ⟨(aAq 0, 1 / 2), ⟨Set.mem_univ _, by norm_num⟩, rfl⟩
theorem z9O :
    (aEE F T hT P ∅ : Set (F.slice (F.event T hT).kQ).carrier) = Set.univ := by
  simp [aEE, cUM]
theorem aaab :
    cUM F T hT P Set.univ = frontier (F.event T hT).acu := by
  rw [(F.event T hT).bm0]
  ext x
  simp only [cUM, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, (P i.val).eA4 ▸ hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨i, Set.mem_univ i⟩, (P i).eA4.symm ▸ hi⟩
theorem mAo :
    (aEE F T hT P Set.univ : Set (F.slice (F.event T hT).kQ).carrier) =
      interior (F.event T hT).acu ∪ (F.event T hT).acuᶜ := by
  change (cUM F T hT P Set.univ)ᶜ = _
  rw [aaab, (F.event T hT).bq8.isClosed.frontier_eq]
  ext x
  simp only [Set.mem_compl_iff, Set.mem_diff, Set.mem_union]
  tauto
theorem z9F
    (a b : S × Bool) (hab : a ≠ b) :
    Disjoint ((P a.1.val).cLh a.2).target
      ((P b.1.val).cLh b.2).target := by
  by_cases hij : a.1.val = b.1.val
  · have heq : a.1 = b.1 := Subtype.ext hij
    have hsign : a.2 ≠ b.2 := fun h => hab (Prod.ext heq h)
    rw [hij]
    rcases a with ⟨i, pa⟩
    rcases b with ⟨j, pb⟩
    cases pa <;> cases pb
    · exact (hsign rfl).elim
    · exact (P j.val).qFk
    · exact (P j.val).qFk.symm
    · exact (hsign rfl).elim
  · exact ((P a.1.val).f4P (P b.1.val) hij).mono
      ((P a.1.val).mzW a.2)
      ((P b.1.val).mzW b.2)
noncomputable def mAp : Set (F.slice (F.event T hT).kQ).carrier :=
  ⋃ i : S, (P i.val).collar '' (Set.univ ×ˢ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
theorem aaac : IsOpen (mAp F T hT P S) := by
  apply isOpen_iUnion
  intro i
  apply (P i.val).iKz (isOpen_univ.prod isOpen_Ioo)
  intro z hz
  exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
noncomputable def f4Y : Set (F.slice (F.event T hT).kQ).carrier :=
  (mAp F T hT P S)ᶜ
theorem z9U : Qe (f4Y F T hT P S) := by
  have ht := gPG F hT (F.event T hT).ayz
    (F.event T hT).ag9.le
  letI : CompactSpace (F.slice (F.event T hT).kQ).carrier :=
    isCompact_univ_iff.mp (F.aLV _ ht)
  exact (aaac F T hT P S).isClosed_compl.isCompact
theorem z9V :
    f4Y F T hT P S ⊆ aEE F T hT P S := by
  intro x hx hbad
  obtain ⟨i, ⟨⟨z, s⟩, ⟨_, hs⟩, hmap⟩⟩ := Set.mem_iUnion.mp hbad
  have hs0 : s = 0 := hs
  subst s
  exact hx (Set.mem_iUnion.mpr
    ⟨i, (z, 0), ⟨Set.mem_univ _, by norm_num⟩, hmap⟩)
theorem z9W {x : (F.slice (F.event T hT).kQ).carrier}
    (hx : x ∈ aEE F T hT P S) (hnot : x ∉ f4Y F T hT P S) :
    ∃ i : S, ∃ positive : Bool, ∃ z : aZ, ∃ s ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (P i.val).collar (bpn positive (z, s)) = x := by
  have hW : x ∈ mAp F T hT P S := not_not.mp hnot
  obtain ⟨i, ⟨z, s⟩, ⟨_, hs⟩, hmap⟩ := Set.mem_iUnion.mp hW
  have hs0 : s ≠ 0 := by
    intro hzero
    subst s
    exact hx (Set.mem_iUnion.mpr ⟨i, (z, 0), by simp, hmap⟩)
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · refine ⟨i, false, z, -s, ⟨by linarith, by linarith [hs.1]⟩, ?_⟩
    simpa only [dW4, Bool.false_eq_true, ↓reduceIte, neg_neg] using hmap
  · refine ⟨i, true, z, s, ⟨hpos, hs.2⟩, ?_⟩
    exact hmap
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  (D : afO (M := M))
  (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
  (P : ∀ p : D.vertices, aeO D.radius (p : M))
  (region : D.vertices → Bool × Bool → D.regions)
  (caps : ∀ p, aeO.aqm (P p)
    (fun s => (chart (region p s) : M)))
  (S : ∀ p : D.aoB,
    D.aGE p.1.2 p.1.1
      (chartAt (Qb ℝ (Fin 2)) (chart p.1.1 : M)).symm
      (cut p.1.2 false) (1 - cut p.1.2 true))
  (L : ∀ p, D.aNz P region (fun R => (chart R : M)) caps p.1.2 p.1.1
    ((S p).piece (S p).asn) false (cut p.1.2 false))
  (T : ∀ p, D.aNz P region (fun R => (chart R : M)) caps p.1.2 p.1.1
    ((S p).piece (S p).asR) true (cut p.1.2 true))
  (K : ∀ p, (S p).aPD (L p).direction (T p).direction) {δ r : ℝ}
  (bands : ∀ p i, ((S p).piece i).azF ((K p).atz i) δ r r)
  (kO : ∀ p i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ, |z| < δ →
    ((K p).atz i).coordinates ((S p).piece i).parameter.open_target
      ((S p).piece i).a9X (t, z) ∉
        D.cjP region (fun R => (chart R : M)) caps p.1.1 ((S p).piece i).frame)
include kO
theorem adPQ (hr : r ≤ 1)
    (p : D.aoB) :
    (L p).ckK r ⊆
      interior (D.aZu chart cut S K bands caps region p.1.1) := by
  apply ((K p).adON (L p) (T p) hr
    (bands p (S p).asn) (kO p (S p).asn)).trans
  apply interior_mono
  apply union_subset
  · intro q hq
    exact Or.inl (mem_iUnion.mpr
      ⟨⟨(D.afi p.1.2 false, (L p).ab0), (L p).ab0_region⟩, hq⟩)
  · intro q hq
    exact Or.inr (mem_iUnion.mpr ⟨⟨⟨p, (S p).asn⟩, rfl⟩, hq⟩)
theorem adPR (hr : r ≤ 1)
    (p : D.aoB) :
    (T p).ckK r ⊆
      interior (D.aZu chart cut S K bands caps region p.1.1) := by
  apply ((K p).adOO (L p) (T p) hr
    (bands p (S p).asR) (kO p (S p).asR)).trans
  apply interior_mono
  apply union_subset
  · intro q hq
    exact Or.inl (mem_iUnion.mpr
      ⟨⟨(D.afi p.1.2 true, (T p).ab0), (T p).ab0_region⟩, hq⟩)
  · intro q hq
    exact Or.inr (mem_iUnion.mpr ⟨⟨⟨p, (S p).asR⟩, rfl⟩, hq⟩)
theorem adPS
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (hlocal : ∀ p q, q ∈ (P p).carrier →
      (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
    (aus : ∀ p i, (P p).ab0 i ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i))
    (hclosed : ∀ p i, (P p).a3F i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (j8 : ∀ a b, cut a b ∈ Ioo (0 : ℝ) 1)
    (hmatch : ∀ a b, ∃ (i j : Bool × Bool) (k : Fin 3), i ≠ j ∧ (k = 1 ∨ k = 2) ∧
      (((caps (D.afi a b)).face i).boundary k).map '' Icc (0 : ℝ) 1 =
        D.ahk a b '' Icc 0 (cut a b) ∧
      ∀ s, s = i ∨ s = j → (((caps (D.afi a b)).face s).boundary k).map 1 =
        D.ahk a b (cut a b))
    (hr : r ≤ 1) (R : D.regions) (p : D.vertices) (s : Bool × Bool)
    (terminal : Bool) (hsR : region p s = R) :
    (caps p).e64 (acU D.centers D.radius) s terminal r ⊆
      interior (D.aZu chart cut S K bands caps region R) := by
  classical
  by_cases htip : (((caps p).face s).boundary 0).map (if terminal then 1 else 0) ∈
      acU D.centers D.radius
  · have hk : (if terminal then 1 else 2 : Fin 3) = 1 ∨
        (if terminal then 1 else 2 : Fin 3) = 2 := by cases terminal <;> simp
    have r4O : (((caps p).face s).boundary (if terminal then 1 else 2)).map 1 ∈
        acU D.centers D.radius := by
      rwa [← (caps p).r4d s terminal]
    obtain ⟨e, b, hp, heq, a2U, hunique⟩ := D.adPT P caps region
      hdisjoint hlocal aus hclosed cut j8 hmatch p s (if terminal then 1 else 2) hk r4O
    have hR : R = D.biG e ∨ R = D.biH e := hsR ▸ a2U
    let a : D.aoB := ⟨(R, e), hR⟩
    subst p
    have gbD : D.ahk e b (cut e b) ∈ acU D.centers D.radius :=
      heq ▸ r4O
    cases b
    · have hcap : D.ahk e false (cut e false) ∈
          ((caps (D.afi e false)).face (L a).ab0).carrier :=
        ((caps (D.afi e false)).face (L a).ab0).aoL.frontier_subset
          (((caps (D.afi e false)).face (L a).ab0).aPE
            (L a).aZt ⟨1, by norm_num, (L a).eoM⟩)
      have aeG : (L a).ab0 = s :=
        (hunique _ _ hcap ((L a).ab0_region.trans hsR.symm)).2
      have u6 : (L a).aZt = (if terminal then 1 else 2) := by
        apply (caps (D.afi e false)).jlB s (L a).eJO hk
        simpa only [aeG] using (L a).eoM.trans heq.symm
      have if4 : decide ((L a).aZt = 1) = terminal := by
        rw [u6]
        cases terminal <;> decide
      have aap := (L a).r4c
        (acU D.centers D.radius) r gbD
      rw [aeG, if4] at aap
      rw [← aap]
      exact D.adPQ chart cut P region caps S L T K
        bands kO hr a
    · have hcap : D.ahk e true (cut e true) ∈
          ((caps (D.afi e true)).face (T a).ab0).carrier :=
        ((caps (D.afi e true)).face (T a).ab0).aoL.frontier_subset
          (((caps (D.afi e true)).face (T a).ab0).aPE
            (T a).aZt ⟨1, by norm_num, (T a).eoM⟩)
      have aeG : (T a).ab0 = s :=
        (hunique _ _ hcap ((T a).ab0_region.trans hsR.symm)).2
      have u6 : (T a).aZt = (if terminal then 1 else 2) := by
        apply (caps (D.afi e true)).jlB s (T a).eJO hk
        simpa only [aeG] using (T a).eoM.trans heq.symm
      have if4 : decide ((T a).aZt = 1) = terminal := by
        rw [u6]
        cases terminal <;> decide
      have aap := (T a).r4c
        (acU D.centers D.radius) r gbD
      rw [aeG, if4] at aap
      rw [← aap]
      exact D.adPR chart cut P region caps S L T K
        bands kO hr a
  · simp only [aeO.aqm.e64, if_neg htip]
    exact empty_subset _
end PoincareMT.Topology.Surface.afO
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
namespace ajc
variable {F : Qc Plane M} {lo : ℝ → ℝ}
  {a b ua wa ub wb ra rb : ℝ} (B : ajc F lo a b ua wa ub wb ra rb)
omit [T2Space M] in
theorem r4u (i : Fin B.interface.count) :
    m8.symm '' segment ℝ
      (B.interface.cut i.castSucc, lo (B.interface.cut i.castSucc) + B.interface.height i.castSucc)
      (B.interface.cut i.succ, lo (B.interface.cut i.succ) + B.interface.height i.succ) ⊆ F.source := by
  rintro z ⟨q, hq, rfl⟩
  let G := B.interface.aKJ B.acq B.ajT i
  rw [← G.kzl B.acq B.ajT] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  have sW : m8.symm (t, G.aur t) ∈ B.rE := by
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change (m8 (m8.symm (t, G.aur t))).1 ∈ _ ∧ _
    rw [m8.apply_symm_apply]
    exact ⟨ht, (G.c8z ht).1.le, le_rfl⟩
  have hs := (B.a2C sW).2
  change m8.symm (B.cuts.coordinates B.acq B.ajT
    (m8 (m8.symm (t, G.aur t)))) ∈ F.source at hs
  simpa only [m8.apply_symm_apply] using hs
include B in
omit [T2Space M] in
theorem adQf :
    m8.symm '' segment ℝ (a, lo a) (a + ra * ua, lo a + ra * wa) ⊆ F.source := by
  rintro z ⟨q, hq, rfl⟩
  have he : (a + ra * ua, lo a + ra * wa) = (a, lo a) + ra • (ua, wa) := by
    ext <;> simp [smul_eq_mul]
  rw [he, ← B.cuts.left.kzj (a, lo a) (ua, wa)
    B.dNY.le B.interface.ce3] at hq
  obtain ⟨h, hh, rfl⟩ := hq
  have htarget : h ∈ B.cuts.left.parameter.target := by
    rw [← B.cuts.left.nvS B.dNY.le B.interface.ce3] at hh
    obtain ⟨v, hv, rfl⟩ := hh
    exact B.cuts.left.parameter.map_source
      (B.cuts.left.ffx B.interface.ce3 hv)
  have sW : m8.symm (0, h) ∈ B.rE := by
    rw [B.a7A]
    simp only [mem_ofPred_eq, m8.apply_symm_apply]
    exact ⟨by simp, hh.1, B.c8p.symm ▸ hh.2⟩
  have hs := (B.a2C sW).2
  change m8.symm
    (B.cuts.coordinates B.acq B.ajT
      (m8 (m8.symm (0, h)))) ∈ F.source at hs
  rw [m8.apply_symm_apply, B.cuts.a33, fGp,
    B.cuts.left.eJS htarget] at hs
  exact hs
omit [T2Space M] in
theorem r4S :
    segment ℝ (B.bCg 0) (B.bCg 1) ∪
      segment ℝ (B.bCg 0) (B.bCg 2) ⊆ F.source := by
  have himage (p q : ℝ × ℝ) :
      m8.symm '' segment ℝ p q =
        segment ℝ (m8.symm p) (m8.symm q) :=
    image_segment ℝ m8.symm.toLinearMap.toAffineMap p q
  apply union_subset
  · rw [B.hwX, B.r20, ← himage]
    exact B.r4u B.agr
  · rw [B.hwX, B.r21,
      B.interface.hv7, segment_symm, ← himage]
    exact B.adQf
end ajc
namespace afO.aE6.azF
variable {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qc Plane M} {a b : ℝ}
  {G : D.aE6 e R C a b} {ua wa ub wb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  {δ ra rb : ℝ} (B : G.azF P δ ra rb)
noncomputable def bfb : AffineBasis (Fin 3) ℝ Plane :=
  a9Z
    (fun j => (m8.trans G.frame.symm) (B.faces.bCg j))
    (B.faces.bCg.ind.map'
      (m8.trans G.frame.symm).toLinearMap.toAffineMap
      (m8.trans G.frame.symm).injective)
omit [T2Space M] in
private theorem r4T :
    segment ℝ (B.bfb 0) (B.bfb 1) ∪
      segment ℝ (B.bfb 0) (B.bfb 2) =
    (m8.trans G.frame.symm) ''
      (segment ℝ (B.faces.bCg 0) (B.faces.bCg 1) ∪
        segment ℝ (B.faces.bCg 0) (B.faces.bCg 2)) := by
  rw [image_union]
  have himage (p q : Plane) :
      (m8.trans G.frame.symm) '' segment ℝ p q =
        segment ℝ ((m8.trans G.frame.symm) p)
          ((m8.trans G.frame.symm) q) :=
    image_segment ℝ (m8.trans G.frame.symm).toLinearMap.toAffineMap p q
  rw [himage, himage]
  rfl
omit [T2Space M] in
theorem kR2 :
    segment ℝ (B.bfb 0) (B.bfb 1) ∪
      segment ℝ (B.bfb 0) (B.bfb 2) ⊆ C.source := by
  rw [B.r4T]
  rintro z ⟨q, hq, rfl⟩
  exact (B.faces.r4S hq).2
omit [T2Space M] in
theorem adQg : B.faces.carrier ⊆ C.target := by
  intro y hy
  exact (B.faces.dys hy).1.1
omit [T2Space M] in
theorem adPp (T : vE)
    (hinterior : Disjoint (C '' T.tobzA.support) (interior B.faces.carrier))
    (jG : Disjoint (C '' T.tobzA.support) B.faces.akz) :
    T.tobzA.support ∩ C.symm '' (B.faces.pair B.faces.agr).upper.carrier ⊆
      segment ℝ (B.bfb 0) (B.bfb 1) ∪
        segment ℝ (B.bfb 0) (B.bfb 2) := by
  rintro z ⟨hz, y, hy, rfl⟩
  have htarget : y ∈ C.target := B.adQg
    (mem_iUnion.mpr ⟨(B.faces.agr, true), hy⟩)
  have lP : y ∈ C '' T.tobzA.support :=
    ⟨C.symm y, hz, C.right_inv htarget⟩
  obtain ⟨q, hq, hqy⟩ := B.faces.oIG
    hinterior jG ⟨lP, hy⟩
  rw [B.r4T]
  refine ⟨q, hq, ?_⟩
  rw [← hqy]
  exact (C.left_inv (B.faces.r4S hq).2).symm
end afO.aE6.azF
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface.afO
namespace aGE.aPD
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qc (Qb ℝ (Fin 2)) M} {a b : ℝ}
  {S : D.aGE e R C a b}
  {aWZ aVw : Qb ℝ (Fin 2)} (K : S.aPD aWZ aVw)
  {δ r : ℝ}
  (B : ∀ i : Fin S.count, (S.piece i).azF (K.atz i) δ r r)
def b0e (k : Fin (S.count + 1)) (u : ℝ) : M :=
  C (C.symm ((D.edge e.1 e.2).map (S.cut k)) + u • K.direction k)
omit [T2Space M] in
theorem kQN (i : Fin S.count) :
    (B i).faces.akV = K.b0e i.castSucc '' Icc (0 : ℝ) r := by
  rw [(B i).gpq (S.aAR i).le]
  simp only [b0e, Prod.eta, ContinuousLinearEquiv.symm_apply_apply]
omit [T2Space M] in
theorem jlA (i : Fin S.count) :
    (B i).faces.ajW = K.b0e i.succ '' Icc (0 : ℝ) r := by
  rw [(B i).gpr (S.aAR i).le]
  simp only [b0e, Prod.eta, ContinuousLinearEquiv.symm_apply_apply]
omit [T2Space M] in
theorem adOX (i : Fin S.count) :
    K.b0e i.castSucc 0 = (D.edge e.1 e.2).map (S.cut i.castSucc) := by
  simp only [b0e, zero_smul, add_zero]
  exact C.right_inv ((S.piece i).ghJ ((S.piece i).bEW
    ⟨le_rfl, (S.aAR i).le⟩))
omit [T2Space M] in
theorem n3P (i : Fin S.count) :
    K.b0e i.succ 0 = (D.edge e.1 e.2).map (S.cut i.succ) := by
  simp only [b0e, zero_smul, add_zero]
  exact C.right_inv ((S.piece i).ghJ ((S.piece i).bEW
    ⟨(S.aAR i).le, le_rfl⟩))
omit [T2Space M] in
theorem go3 (i : Fin S.count) :
    (B i).faces.akz = (D.edge e.1 e.2).map ''
      Icc (S.cut i.castSucc) (S.cut i.succ) := by
  simpa only [ajc.akz, d4B,
    m8.apply_symm_apply] using (S.piece i).nxW
omit [T2Space M] in
theorem kRT (i j : Fin S.count) (hij : i.succ = j.castSucc) :
    ((B i).faces.ajE true).map '' Icc (0 : ℝ) 1 =
      ((B j).faces.ajE false).map '' Icc (0 : ℝ) 1 := by
  rw [(B i).faces.aVu, (B j).faces.aVu]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [K.jlA B i, K.kQN B j, hij]
omit [T2Space M] in
theorem adOY (i j : Fin S.count) (hij : i.succ = j.castSucc)
    (aDB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < δ → |w| < δ →
        (S.piece i).strip (K.atz i) (t, z) =
          (S.piece j).strip (K.atz j) (s, w) → t = 1 ∧ s = 0) :
    (B i).faces.carrier ∩ (B j).faces.carrier ⊆ frontier (B i).faces.carrier := by
  have hright : (B i).faces.ajW = C '' segment ℝ
      (C.symm ((D.edge e.1 e.2).map (S.cut i.succ)))
      (C.symm ((D.edge e.1 e.2).map (S.cut i.succ)) + r • K.direction i.succ) := by
    simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply] using
      (B i).ho6 (S.aAR i).le
  rw [K.nwX B i j hij aDB, ← hright]
  exact fun _ h => (B i).faces.b9t (Or.inr h)
theorem n2P (i j : Fin S.count)
    (hij : i.succ = j.castSucc)
    (aDB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < δ → |w| < δ →
        (S.piece i).strip (K.atz i) (t, z) =
          (S.piece j).strip (K.atz j) (s, w) → t = 1 ∧ s = 0) :
    K.b0e i.succ '' Ioo (0 : ℝ) r ⊆
      interior ((B i).faces.carrier ∪ (B j).faces.carrier) := by
  have hi : K.b0e i.succ '' Ioo (0 : ℝ) r ⊆
      ((B i).faces.ajE true).map '' Ioo (0 : ℝ) 1 := by
    simpa only [b0e, Prod.eta, ContinuousLinearEquiv.symm_apply_apply] using
      (B i).jk4 (S.aAR i).le
  have hj : K.b0e i.succ '' Ioo (0 : ℝ) r ⊆
      ((B j).faces.ajE false).map '' Ioo (0 : ℝ) 1 := by
    simpa only [b0e, Prod.eta, ContinuousLinearEquiv.symm_apply_apply, hij] using
      (B j).jk3 (S.aAR j).le
  exact (subset_inter hi hj).trans
    ((B i).faces.jyq (B j).faces true false
      (K.kRT B i j hij)
      (K.adOY B i j hij aDB))
private theorem adOZ
    (hcancel : ∀ i j : Fin S.count, i.succ = j.castSucc →
      K.b0e i.succ '' Ioo (0 : ℝ) r ⊆ interior ((B i).faces.carrier ∪ (B j).faces.carrier))
    (htop : ∀ i : Fin S.count,
      K.b0e i.castSucc r ∈ (B i).faces.bqG ∧
      K.b0e i.succ r ∈ (B i).faces.bqG) :
    frontier (⋃ i, (B i).faces.carrier) ⊆
      (D.edge e.1 e.2).map '' Icc a b ∪ (⋃ i, (B i).faces.bqG) ∪
        (B S.asn).faces.akV ∪ (B S.asR).faces.ajW := by
  intro q cW
  obtain ⟨i, hi⟩ := mem_iUnion.mp
    (Poincare.Topology.jyr
      (fun i => (B i).faces.carrier) (fun i => (B i).faces.aoL) cW)
  have hnot (j k : Fin S.count) : q ∉ interior ((B j).faces.carrier ∪ (B k).faces.carrier) := by
    intro hq
    exact cW.2 (interior_mono (union_subset
      (subset_iUnion _ j) (subset_iUnion _ k)) hq)
  rw [(B i).faces.fF2] at hi
  rcases hi with ((jG | j4) | hleft) | hright
  · left; left; left
    rw [K.go3 B i] at jG
    exact image_mono (S.jlz i) jG
  · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, j4⟩)))
  · by_cases fO : i = S.asn
    · exact Or.inl (Or.inr (fO ▸ hleft))
    rw [K.kQN B i] at hleft
    obtain ⟨u, hu, rfl⟩ := hleft
    by_cases hu0 : u = 0
    · left; left; left
      rw [hu0, K.adOX i]
      exact ⟨S.cut i.castSucc, S.g2E i.castSucc, rfl⟩
    by_cases hur : u = r
    · left; left; right
      rw [hur]
      exact mem_iUnion.mpr ⟨i, (htop i).1⟩
    have hi0 : i.val ≠ 0 := fun h => fO (Fin.ext h)
    let j : Fin S.count := ⟨i.val - 1, by omega⟩
    have hji : j.succ = i.castSucc := by apply Fin.ext; dsimp [j]; omega
    exact False.elim (hnot j i (hcancel j i hji
      ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hur⟩, by rw [hji]⟩))
  · by_cases hlast : i = S.asR
    · exact Or.inr (hlast ▸ hright)
    rw [K.jlA B i] at hright
    obtain ⟨u, hu, rfl⟩ := hright
    by_cases hu0 : u = 0
    · left; left; left
      rw [hu0, K.n3P i]
      exact ⟨S.cut i.succ, S.g2E i.succ, rfl⟩
    by_cases hur : u = r
    · left; left; right
      rw [hur]
      exact mem_iUnion.mpr ⟨i, (htop i).2⟩
    have c0s : i.val ≠ S.count - 1 := fun h => hlast (Fin.ext h)
    let j : Fin S.count := ⟨i.val + 1, by have := i.isLt; omega⟩
    have hij : i.succ = j.castSucc := by apply Fin.ext; rfl
    exact False.elim (hnot i j (hcancel i j hij
      ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hur⟩, rfl⟩))
theorem adO0
    (aDB : ∀ (i j : Fin S.count), i.succ = j.castSucc →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ z w : ℝ, |z| < δ → |w| < δ →
          (S.piece i).strip (K.atz i) (t, z) =
            (S.piece j).strip (K.atz j) (s, w) → t = 1 ∧ s = 0) :
    frontier (⋃ i, (B i).faces.carrier) ⊆
      (D.edge e.1 e.2).map '' Icc a b ∪ (⋃ i, (B i).faces.bqG) ∪
        (B S.asn).faces.akV ∪ (B S.asR).faces.ajW := by
  apply K.adOZ B
    (fun i j hij => K.n2P B i j hij (aDB i j hij))
  intro i
  constructor
  · simpa only [b0e, Prod.eta, ContinuousLinearEquiv.symm_apply_apply] using
      (B i).adOK (S.aAR i).le
  · simpa only [b0e, Prod.eta, ContinuousLinearEquiv.symm_apply_apply] using
      (B i).adOL (S.aAR i).le
end aGE.aPD
namespace aE6.azF
universe u
end aE6.azF
end PoincareMT.Topology.Surface.afO
end
