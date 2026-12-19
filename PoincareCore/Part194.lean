/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part184
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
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
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem qy0
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) (c : Real) {ε : Real} (hε : 0 < ε)
    {τ : Real} (hτ : 0 < τ)
    (T : OpenPartialHomeomorph (S1 × Real) S2)
    (hT : ContMDiffOn Iprod (𝓡 2) ∞ T T.source)
    (hTi : ContMDiffOn (𝓡 2) Iprod ∞ T.symm T.target)
    (hsource : T.source = univ ×ˢ Ioo (-ε) ε)
    (γ : S1 -> Hemisphere.Plane v)
    (hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ)
    (a6w : ∀ p t, t ∈ Ioo (-ε) ε ->
      f (T (p, t)) = (c + t) • v + (γ p : E3))
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (fq : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (a8f :
      ((fun x : Hemisphere.Plane v => c • v + (A x : E3)) '' closedBall 0 1) ∩
        range f = f '' range (fun p : S1 => T (p, 0)))
    (e : OpenPartialHomeomorph E2 S2)
    (aMX : closedBall 0 1 ⊆ e.source)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (bEB : range (fun p : S1 => T (p, 0)) = e '' sphere (0 : E2) 1)
    (gOr : ∀ p : S1, ∀ t ∈ Ioo (-ε) 0, T (p, t) ∈ e '' ball 0 1) :
    ∃ δ : Real, 0 < δ ∧ ∀ s : Real, -δ < s → ∀ hs : s < 0,
    ∃ d : OpenPartialHomeomorph E2 S2,
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ d d.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
      closedBall 0 1 ⊆ d.source ∧
      d '' closedBall 0 1 = e '' closedBall 0 1 ∧
      d '' ball 0 1 = e '' ball 0 1 ∧
      range (fun p : S1 => T (p, 0)) = d '' sphere (0 : E2) 1 ∧
      (∀ p : S1, ∀ t ∈ Ioo (-ε) 0, T (p, t) ∈ d '' ball 0 1) ∧
      ∃ q : Diffeomorph (𝓡 1) (𝓡 1) S1 S1 ∞,
        ∃ g : E2 -> E3,
          ContDiff Real ∞ g ∧ Injective g ∧
          (∀ x, Injective (fderiv Real g x)) ∧
          (∀ p : S1, g p = f (d p) ∧ g p = c • v + (γ (q p) : E3)) ∧
          (∀ x, ‖x‖ < 1 -> inner Real v (g x) < c) ∧
          (∀ x, |inner Real v (g x) - c| < τ) ∧
          (∃ η : Real, 0 < η ∧ η < 1 ∧
            ∀ p : S1, ∀ ρ : Real, |ρ - 1| < η ->
              ρ • (p : E2) ∈ d.source ∧
              d (ρ • (p : E2)) = T (q p, s * ((1 - ρ ^ 2) / (2 * ρ))) ∧
              g (ρ • (p : E2)) = f (d (ρ • (p : E2)))) ∧
          Disjoint (g '' ball 0 1) (f '' (d '' ball 0 1)ᶜ) ∧
          g '' closedBall (0 : E2) 1 =
            Poincare.Geometry.Euclidean.agE hv c s hs.ne A ''
              ((fun p : S2 => aKu v p • (p : E3)) ''
                {p : S2 | 0 ≤ inner Real v (p : E3)}) ∧
          ∃ f' : S2 -> E3,
            _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f' ∧
            (∀ x ∈ closedBall 0 1, f' (d x) = g x) ∧
            (∀ y ∉ d '' ball 0 1, f' y = f y) ∧
            range f' = g '' closedBall 0 1 ∪ f '' (d '' ball 0 1)ᶜ := by
  have ju (p : S1) (t : Real) (ht : t ∈ Ioo (-ε) ε) :
      inner Real v (f (T (p, t))) = c + t := by
    rw [a6w p t ht]
    simp [inner_add_right, inner_smul_right, hv,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (γ p).property]
  let D := (fun x : Hemisphere.Plane v => c • v + (A x : E3)) '' closedBall 0 1
  have hD : IsCompact D := (isCompact_closedBall _ _).image
    (continuous_const.add (continuous_subtype_val.comp A.contMDiff.continuous))
  have adH : D ⊆ {y : E3 | inner Real v y = c} := by
    rintro y ⟨x, _, rfl⟩
    simp [inner_add_right, inner_smul_right, hv,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (A x).property]
  obtain ⟨δ, hδ, _, W, _, hDW, aSe⟩ := qtZ
    hf.contMDiff.continuous hf.isEmbedding.injective hv (r := ε / 2)
    (by positivity) (by linarith) T hsource rfl hD adH a8f
  refine ⟨min δ τ / 2, half_pos (lt_min hδ hτ), ?_⟩
  intro s hsδ hs
  have ca2 : 2 * |s| < min δ τ := by
    rw [abs_of_neg hs]
    linarith
  obtain ⟨d, hd, hdi, a8z, dWt, dWu, iIz, q, a, ha, ha1, exk⟩ :=
    zHA e he hei aMX hε T hT hTi hsource
      bEB gOr hs
  have cy7 : range (fun p : S1 => T (p, 0)) = d '' sphere (0 : E2) 1 := by
    rw [bEB]
    apply image_congr
    intro x hx
    exact (iIz ⟨x, hx⟩).symm
  have j8y (p : S1) (t : Real) (ht : t ∈ Ioo (-ε) 0) :
      T (p, t) ∈ d '' ball 0 1 := dWu.symm ▸ gOr p t ht
  have hγq : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞
      (γ ∘ q) := by
    apply Poincare.Geometry.Manifold.bj0
      (hγ.contMDiff.comp q.contMDiff) (hγ.isEmbedding.injective.comp q.injective)
    intro p
    rw [mfderiv_comp p (hγ.contMDiff.mdifferentiable (by simp) (q p))
      (q.contMDiff.mdifferentiable (by simp) p)]
    exact ((hγ.isImmersion.isImmersionAt (q p)).drR
      (by simp)).comp (q.mfderivToContinuousLinearEquiv (by simp) p).injective
  have zTi : A '' sphere (0 : Hemisphere.Plane v) 1 = range (γ ∘ q) := by
    rw [fq]
    convert! (q.surjective.range_comp γ).symm using 1
  obtain ⟨g, hg, hginj, cCG, fLc, b7m, ⟨b, hb, hb1, foX⟩,
    mwJ, cDv⟩ :=
    qt3 hv (γ ∘ q) hγq A zTi c s hs.ne
  have qy8 (x : E2) (hx : ‖x‖ < 1) : inner Real v (g x) < c := by
    rcases div_pos_iff.mp (b7m x hx) with h | h
    · exact (not_lt_of_ge hs.le h.2).elim
    · linarith [h.1]
  have zTj (x : E2) : |inner Real v (g x) - c| < τ := by
    exact (mwJ x).2.trans_lt (ca2.trans_le (min_le_right δ τ))
  have hdisjoint : Disjoint (g '' ball 0 1) (f '' (d '' ball 0 1)ᶜ) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨p, hp, a5m⟩
    let t := inner Real v (g x) - c
    have aOw : t < 0 := sub_neg.mpr (qy8 x (mem_ball_zero_iff.mp hx))
    have ht : t ∈ Icc (-δ) δ := by
      have jnl : |t| ≤ δ :=
        (mwJ x).2.trans (ca2.le.trans (min_le_left δ τ))
      exact abs_le.mp jnl
    obtain ⟨z, hz, r8⟩ := (mwJ x).1
    let y : E3 := c • v + (A z : E3)
    have hyD : y ∈ D := ⟨z, hz, rfl⟩
    have hdecomp : g x = y + t • v := by
      have h := (Poincare.Geometry.Euclidean.aDg hv).apply_symm_apply (g x)
      change inner Real v (g x) • v +
        ((Hemisphere.Plane v).orthogonalProjectionOnto (g x) : E3) = g x at h
      rw [← r8] at h
      rw [← h]
      dsimp [y, t]
      module
    obtain ⟨w, hw, hwy⟩ := hDW hyD
    have hcap : g x ∈ ((fun z : {y : E3 | inner Real v y = c} × Real =>
        (z.1 : E3) + z.2 • v) '' (W ×ˢ Icc (-δ) δ)) ∩ range f := by
      refine ⟨⟨(w, t), ⟨hw, ht⟩, ?_⟩, ⟨p, a5m⟩⟩
      exact (congrArg (fun a : E3 => a + t • v) hwy).trans hdecomp.symm
    obtain ⟨p', ⟨⟨q', u⟩, hu, qy9⟩, eAD⟩ := aSe hcap
    have huε : u ∈ Ioo (-ε) ε := ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
    have hut : u = t := by
      have heq := congrArg (inner Real v) eAD
      rw [← qy9, ju q' u huε] at heq
      dsimp [t]
      linarith
    apply hp
    have hpp' : p' = p := hf.isEmbedding.injective (eAD.trans a5m.symm)
    rw [← hpp', ← qy9]
    exact j8y q' u ⟨huε.1, hut ▸ aOw⟩
  let η := min a b
  have hη : 0 < η := lt_min ha hb
  have hη1 : η < 1 := (min_le_left _ _).trans_lt ha1
  have hmatch (p : S1) (ρ : Real) (hρ : |ρ - 1| < η) :
      ρ • (p : E2) ∈ d.source ∧
      d (ρ • (p : E2)) = T (q p, s * ((1 - ρ ^ 2) / (2 * ρ))) ∧
      g (ρ • (p : E2)) = f (d (ρ • (p : E2))) := by
    obtain ⟨hx, ht, aSG⟩ := exk p ρ (hρ.trans_le (min_le_left a b))
    refine ⟨hx, aSG, ?_⟩
    rw [aSG, a6w _ _ (abs_lt.mp ht), foX p ρ (hρ.trans_le (min_le_right a b))]
    rfl
  let R := 1 + η / 2
  have hR : (1 : Real) < R := by dsimp [R]; linarith
  have cQ {ρ : Real} (hlo : 1 ≤ ρ) (hhi : ρ ≤ R) : |ρ - 1| < η := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    dsimp [R] at hhi
    linarith
  have ads {x : E2} (hx : 0 < ‖x‖) :
      ‖x‖ • (bYl.direction x : E2) = x := by
    rw [bYl.f3C (norm_pos_iff.mp hx), smul_smul,
      mul_inv_cancel₀ hx.ne', one_smul]
  have bAm : closedBall (0 : E2) R ⊆ d.source := by
    intro x hx
    by_cases hx1 : ‖x‖ ≤ 1
    · exact a8z (mem_closedBall_zero_iff.mpr hx1)
    · have hpos : 0 < ‖x‖ := by linarith [lt_of_not_ge hx1]
      have hh := (hmatch (bYl.direction x) ‖x‖
        (cQ (le_of_lt (lt_of_not_ge hx1)) (mem_closedBall_zero_iff.mp hx))).1
      rwa [ads hpos] at hh
  have hagree (x : E2) (hx : 1 ≤ ‖x‖) (hxR : ‖x‖ ≤ R) : g x = f (d x) := by
    have hh := (hmatch (bYl.direction x) ‖x‖ (cQ hx hxR)).2.2
    rwa [ads (by linarith)] at hh
  obtain ⟨f', hf', zTk, zTl, j8z⟩ := zHn
    hf d hd hdi zero_lt_one hR bAm g hg hginj.injOn
      (fun x _ => cCG x) hagree hdisjoint
  refine ⟨d, hd, hdi, a8z, dWt, dWu, cy7, j8y, q, g, hg, hginj,
    cCG, ?_, qy8, zTj, ⟨η, hη, hη1, hmatch⟩, hdisjoint, cDv,
    f', hf', zTk, zTl, j8z⟩
  intro p
  refine ⟨?_, fLc p⟩
  simpa only [one_smul] using (hmatch p 1 (by simpa using hη)).2.2
end Poincare.Manifold.kG
end
end
