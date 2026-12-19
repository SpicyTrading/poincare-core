/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part126
import PoincareCore.Part124
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
open bYl
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem qtd
    (q : Diffeomorph (𝓡 1) (𝓡 1) S1 S1 ∞) :
    ∃ H : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
      H '' closedBall (0 : E2) 1 = closedBall (0 : E2) 1 ∧
      H '' ball (0 : E2) 1 = ball (0 : E2) 1 ∧
      ∃ η : Real, 0 < η ∧ η < 1 ∧
        ∀ p : S1, ∀ ρ : Real, |ρ - 1| < η ->
          H (ρ • (p : E2)) = ρ • (q p : E2) := by
  obtain ⟨G, hGq, b4Q, cvO⟩ :=
    j5t q
  let Q := q.prodCongr (Diffeomorph.refl 𝓘(Real, Real) Real (n := ∞))
  let P := ((radial.trans Q.toPartialDiffeomorph).trans radial.symm).trans
    G.symm.toPartialDiffeomorph
  have dsi (p : S1) {ρ : Real} (hρ : 0 < ρ) :
      P (ρ • (p : E2)) = G.symm (ρ • (q p : E2)) := by
    change G.symm (radial.symm (Q (radial (ρ • (p : E2))))) = _
    rw [msY p hρ]
    change G.symm ((1 + (ρ - 1)) • (q p : E2)) = _
    congr 2
    ring
  have hpP (p : S1) : (p : E2) ∈ P.source := by
    change (((p : E2) ∈ radial.source ∧ radial p ∈ Q.toPartialDiffeomorph.source) ∧
      Q (radial p) ∈ radial.target) ∧ radial.symm (Q (radial p)) ∈ univ
    rw [qte]
    exact ⟨⟨⟨ne_zero_of_mem_unit_sphere p, mem_univ _⟩,
      ⟨mem_univ _, by change (-1 : Real) < 0; norm_num⟩⟩, mem_univ _⟩
  have ba3 (p : S1) : P p = (p : E2) := by
    simpa only [one_smul, ← hGq p, G.symm_apply_apply] using dsi p zero_lt_one
  obtain ⟨k, hk, _, hkP⟩ := Poincare.acI.Interior.cYK
    (isCompact_sphere (0 : E2) 1) P.open_source (fun p hp => hpP ⟨p, hp⟩)
    P.contMDiffOn.contDiffOn
  have bML (p : S1) : k p = p := (hkP p p.property).eq_of_nhds.trans (ba3 p)
  have bB0 (p : S1) : Injective (fderiv Real k p) := by
    rw [(hkP p p.property).fderiv_eq]
    have hl := P.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (hpP p)
    have hh : Injective (mfderiv (𝓡 2) (𝓡 2) P p) :=
      (hl.mfderivToContinuousLinearEquiv (by simp)).injective
    rw [mfderiv_eq_fderiv] at hh
    convert! hh using 1
  have msZ (p : S1) :
      ∀ᶠ t in 𝓝[<] (0 : Real), ‖k ((1 + t) • (p : E2))‖ < 1 := by
    have hc : ContinuousAt (fun t : Real => (1 + t) • (p : E2)) 0 := by fun_prop
    have heq : ∀ᶠ t in 𝓝 (0 : Real), k ((1 + t) • (p : E2)) =
        P ((1 + t) • (p : E2)) := by
      exact (hkP p p.property).comp_tendsto (show
        Tendsto (fun t : Real => (1 + t) • (p : E2)) (𝓝 0) (𝓝 (p : E2)) by
          simpa using hc.tendsto)
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsLT (show (-1 : Real) < 0 by norm_num)] with t ht ht1
    rw [ht, dsi p (by linarith [ht1.1])]
    have hy : (1 + t) • (q p : E2) ∈ ball (0 : E2) 1 := by
      rw [mem_ball_zero_iff, norm_smul]
      simp only [norm_eq_of_mem_sphere, Real.norm_eq_abs, mul_one,
        abs_of_pos (by linarith [ht1.1] : 0 < 1 + t)]
      linarith [ht1.2]
    rw [← cvO] at hy
    obtain ⟨x, hx, hxe⟩ := hy
    rw [← hxe, G.symm_apply_apply]
    exact mem_ball_zero_iff.mp hx
  have hnormal (p : S1) : 0 < inner Real (p : E2) (fderiv Real k p p) :=
    ms0 hk bML bB0 msZ p
  obtain ⟨ζ, hζ, _, S, _, _, L, _, hLk, _, cok, frg⟩ :=
    j5r hk bML hnormal isOpen_univ (subset_univ _)
  let U : Set E2 := interior {x | k x = P x}
  have dG1 : sphere (0 : E2) 1 ⊆ U := by
    intro p hp
    exact mem_interior_iff_mem_nhds.mpr (hkP p hp)
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_sphere (0 : E2) 1).exists_cthickening_subset_open
    isOpen_interior dG1
  let η := min (min ζ δ) (1 / 2)
  have hη : 0 < η := lt_min (lt_min hζ hδ) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hηζ : η ≤ ζ := (min_le_left _ _).trans (min_le_left _ _)
  have hηδ : η ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨L.trans G, ?_, ?_, η, hη, hη1, ?_⟩
  · change (G ∘ L) '' closedBall 0 1 = _
    rw [image_comp, cok, b4Q]
  · change (G ∘ L) '' ball 0 1 = _
    rw [image_comp, frg, cvO]
  · intro p ρ hρ
    have aLe : 0 < ρ := by have := (abs_lt.mp (hρ.trans hη1)).1; linarith
    have hdist : dist (ρ • (p : E2)) (p : E2) = |ρ - 1| := by
      rw [dist_eq_norm, show ρ • (p : E2) - (p : E2) =
        (ρ - 1) • (p : E2) by rw [sub_smul, one_smul], norm_smul]
      simp [Real.norm_eq_abs]
    have iIx : ρ • (p : E2) ∈ cthickening δ (sphere (0 : E2) 1) :=
      mem_cthickening_of_dist_le (ρ • (p : E2)) (p : E2) δ
        (sphere (0 : E2) 1) p.property (by rw [hdist]; exact hρ.le.trans hηδ)
    have hxk : k (ρ • (p : E2)) = P (ρ • (p : E2)) :=
      show ρ • (p : E2) ∈ {x | k x = P x} from interior_subset (hδU iIx)
    change G (L (ρ • (p : E2))) = _
    rw [hLk _ (by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos aLe] using
        hρ.trans_le hηζ), hxk, dsi p aLe, G.apply_symm_apply]
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
open Poincare.Geometry.Euclidean
theorem j7c
    {v : E3} (hv : ‖v‖ = 1) (a b : Real) (hab : a ≤ b)
    (u w : Real) (hu : 0 < u) (hw : 0 < w)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 =
        (agE hv a (-u) (neg_ne_zero.mpr hu.ne') A ''
          ((fun p : S2 => aKu v p • (p : E3)) ''
            {p : S2 | 0 ≤ inner Real v (p : E3)})) ∪
        ((fun z : Real × Hemisphere.Plane v => z.1 • v + (A z.2 : E3)) ''
          (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) 1)) ∪
        (agE hv b w hw.ne' A ''
          ((fun p : S2 => aKu v p • (p : E3)) ''
            {p : S2 | 0 ≤ inner Real v (p : E3)})) := by
  let C := aDg hv
  let graph : S2 → E3 := fun p => aKu v p • (p : E3)
  let S : Set (Real × Hemisphere.Plane v) := C ⁻¹' range graph
  let N : Set (Real × Hemisphere.Plane v) := {z | z ∈ S ∧ 0 ≤ z.1}
  have ju (z : Real × Hemisphere.Plane v) : inner Real v (C z) = z.1 :=
    cF8 hv z
  have aAt (z : Real × Hemisphere.Plane v) :
      (Hemisphere.Plane v).orthogonalProjectionOnto (C z) = z.2 :=
    congrArg Prod.snd (C.symm_apply_apply z)
  have coo (t : Real) (q : Hemisphere.Plane v) (ht : |t| ≤ 1 / 4) :
      (t, q) ∈ S ↔ q ∈ sphere (0 : Hemisphere.Plane v) 1 := by
    change C (t, q) ∈ range graph ↔ _
    rw [mem_sphere_zero_iff_norm]
    have h := zI5 v hv (C (t, q))
      (by rwa [ju])
    simpa only [aAt] using h
  have hsym (t : Real) (q : Hemisphere.Plane v) :
      (t, q) ∈ S ↔ (-t, q) ∈ S := by
    have heq : (Hemisphere.Plane v).reflection (C (t, q)) = C (-t, q) := by
      change (Hemisphere.Plane v).reflection (t • v + (q : E3)) = (-t) • v + (q : E3)
      rw [map_add, map_smul, Submodule.reflection_orthogonalComplement_singleton_eq_neg,
        Submodule.reflection_mem_subspace_eq_self q.property]
      simp
    change C (t, q) ∈ range graph ↔ C (-t, q) ∈ range graph
    rw [← heq]
    exact (zI6 v (C (t, q))).symm
  have zI7 : C '' N = graph '' {p : S2 | 0 ≤ inner Real v (p : E3)} := by
    apply Subset.antisymm
    · rintro y ⟨z, ⟨hz, hz0⟩, rfl⟩
      obtain ⟨p, hp⟩ := hz
      refine ⟨p, ?_, hp⟩
      have hh : aKu v p * inner Real v (p : E3) = z.1 := by
        rw [← inner_smul_right]
        exact (congrArg (inner Real v) hp).trans (ju z)
      change 0 ≤ inner Real v (p : E3)
      nlinarith [ciu v p]
    · rintro y ⟨p, hp, rfl⟩
      refine ⟨C.symm (graph p), ⟨?_, ?_⟩, C.apply_symm_apply _⟩
      · change C (C.symm (graph p)) ∈ range graph
        rw [C.apply_symm_apply]
        exact mem_range_self p
      · change 0 ≤ inner Real v (aKu v p • (p : E3))
        rw [inner_smul_right]
        exact mul_nonneg (ciu v p).le hp
  obtain ⟨B, _, hB, _, _⟩ := qt2 v hv
  have hpre : C.symm '' (B '' sphere (0 : E3) 1) = S := by
    ext z
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      change C (C.symm (B x)) ∈ range graph
      rw [C.apply_symm_apply]
      exact ⟨⟨x, hx⟩, (hB ⟨x, hx⟩).symm⟩
    · rintro ⟨p, hp⟩
      refine ⟨B p, ⟨p, p.property, rfl⟩, ?_⟩
      rw [hB]
      change C.symm (graph p) = z
      rw [hp, C.symm_apply_apply]
  let H := dfe.mtB hab hu hw
  let P : (Real × Hemisphere.Plane v) ≃ₘ[Real] (Real × Hemisphere.Plane v) := {
    toEquiv := H.toEquiv.prodCongr A.toEquiv
    contMDiff_toFun := ((H.contDiff.comp contDiff_fst).prodMk
      (A.contDiff.comp contDiff_snd)).contMDiff
    contMDiff_invFun := ((H.symm.contDiff.comp contDiff_fst).prodMk
      (A.symm.contDiff.comp contDiff_snd)).contMDiff }
  let F := (B.trans C.symm.toDiffeomorph).trans (P.trans C.toDiffeomorph)
  let K : Real × Hemisphere.Plane v → E3 := fun z => C (z.1, A z.2)
  let V : Real × Hemisphere.Plane v → Real × Hemisphere.Plane v :=
    fun z => (dfe.dff a b u w z.1, z.2)
  have himage : F '' sphere (0 : E3) 1 = K '' (V '' S) := by
    calc
      F '' sphere (0 : E3) 1 = (C ∘ P) '' (C.symm '' (B '' sphere (0 : E3) 1)) := by
        rw [← image_comp, ← image_comp]
        rfl
      _ = (C ∘ P) '' S := by rw [hpre]
      _ = K '' (V '' S) := by rw [← image_comp]; rfl
  have jG : K '' ((fun z : Real × Hemisphere.Plane v => (a - u * z.1, z.2)) '' N) =
      agE hv a (-u) (neg_ne_zero.mpr hu.ne') A '' (C '' N) := by
    rw [← image_comp, ← image_comp]
    apply image_congr
    intro z _
    change (a - u * z.1) • v + (A z.2 : E3) =
      agE hv a (-u) (neg_ne_zero.mpr hu.ne') A (C z)
    rw [bgG, ju, aAt]
    simp [sub_eq_add_neg]
  have j4 : K '' ((fun z : Real × Hemisphere.Plane v => (b + w * z.1, z.2)) '' N) =
      agE hv b w hw.ne' A '' (C '' N) := by
    rw [← image_comp, ← image_comp]
    apply image_congr
    intro z _
    change (b + w * z.1) • v + (A z.2 : E3) =
      agE hv b w hw.ne' A (C z)
    rw [bgG, ju, aAt]
  refine ⟨F, ?_⟩
  rw [himage, show V '' S = _ from
    dfe.zI8 S
      (sphere (0 : Hemisphere.Plane v) 1) coo hsym hab hu hw _
      (dfe.j7d a b u w).continuous
      (dfe.qt8 hab hu hw).monotone
      (dfe.mtC a b u w)
      (dfe.mtD a b u w),
    image_union, image_union, jG, j4, zI7]
  rfl
end Poincare.Manifold.kG
end
end
