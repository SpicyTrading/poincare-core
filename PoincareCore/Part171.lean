/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part164
local notation:max "Qa" => ContMDiffOn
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
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : EuclideanSpace Real (Fin 3)) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem zHd
    {ε : Real} (hε : 0 < ε) (T : OpenPartialHomeomorph (S1 × Real) S2)
    (hT : Qa Iprod (𝓡 2) ∞ T T.source)
    (hTi : Qa (𝓡 2) Iprod ∞ T.symm T.target)
    (hsource : T.source = univ ×ˢ Ioo (-ε) ε) :
    ∃ a : Real, 0 < a ∧ a < ε / 4 ∧ a < 1 / 4 ∧
      ∃ d : OpenPartialHomeomorph E2 S2,
        Qa (𝓡 2) (𝓡 2) ∞ d d.source ∧
        Qa (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
        closedBall 0 (1 + 2 * a) ⊆ d.source ∧
        ∃ q : Diffeomorph (𝓡 1) (𝓡 1) S1 S1 ∞,
          (∀ p : S1, ∀ t : Real, |t| ≤ 2 * a ->
            d ((1 + t) • (p : E2)) = T (q p, t)) ∧
          ∃ ap9 apw : OpenPartialHomeomorph E2 S2,
            closedBall 0 1 ⊆ ap9.source ∧ closedBall 0 1 ⊆ apw.source ∧
            Qa (𝓡 2) (𝓡 2) ∞ ap9 ap9.source ∧
            Qa (𝓡 2) (𝓡 2) ∞ ap9.symm ap9.target ∧
            Qa (𝓡 2) (𝓡 2) ∞ apw apw.source ∧
            Qa (𝓡 2) (𝓡 2) ∞ apw.symm apw.target ∧
            ap9 '' closedBall 0 1 = d '' closedBall 0 (1 - a) ∧
            ap9 '' ball 0 1 = d '' ball 0 (1 - a) ∧
            apw '' closedBall 0 1 = (d '' ball 0 (1 + a))ᶜ ∧
            apw '' ball 0 1 = (d '' closedBall 0 (1 + a))ᶜ ∧
            ap9 '' sphere (0 : E2) 1 = range (fun p : S1 => T (p, -a)) ∧
            apw '' sphere (0 : E2) 1 = range (fun p : S1 => T (p, a)) ∧
            Disjoint (ap9 '' closedBall 0 1) (apw '' closedBall 0 1) ∧
            ap9 '' closedBall 0 1 ∪ T '' (univ ×ˢ Icc (-a) a) ∪
              apw '' closedBall 0 1 = univ ∧
            T '' (univ ×ˢ Icc (-a) a) =
              (ap9 '' ball 0 1 ∪ apw '' ball 0 1)ᶜ := by
  obtain ⟨e, aMX, he, hei, bEB, gOr⟩ :=
    zHe hε T hT hTi hsource
  obtain ⟨d, hd, hdi, a8z, _, _, _, q, η, hη, dN2, z8⟩ :=
    qtl e he hei aMX hε T hT hTi hsource
      bEB gOr
  let a := η / 8
  have ha : 0 < a := by dsimp [a]; positivity
  have haε : a < ε / 4 := by
    have := dN2.trans_le (min_le_left ε 1)
    dsimp [a]
    linarith
  have ha1 : a < (1 / 4 : Real) := by
    have := dN2.trans_le (min_le_right ε 1)
    dsimp [a]
    linarith
  have h2a : 2 * a < η := by dsimp [a]; linarith
  have aec : 0 < 1 - a := by linarith
  have aeB : 0 < 1 + a := by linarith
  have ads {x : E2} (hx : 0 < ‖x‖) :
      ‖x‖ • (bYl.direction x : E2) = x := by
    rw [bYl.f3C (norm_pos_iff.mp hx), smul_smul,
      mul_inv_cancel₀ hx.ne', one_smul]
  have aMf : closedBall (0 : E2) (1 + 2 * a) ⊆ d.source := by
    intro x hx
    by_cases hx1 : ‖x‖ ≤ 1
    · exact a8z (mem_closedBall_zero_iff.mpr hx1)
    · have hpos : 0 < ‖x‖ := by linarith [lt_of_not_ge hx1]
      have lZ : |‖x‖ - 1| < η := by
        rw [abs_of_pos (by linarith [lt_of_not_ge hx1])]
        linarith [mem_closedBall_zero_iff.mp hx]
      have hh := (z8 (bYl.direction x) ‖x‖ lZ).1
      rwa [ads hpos] at hh
  have hmatch (p : S1) (t : Real) (ht : |t| ≤ 2 * a) :
      d ((1 + t) • (p : E2)) = T (q p, t) := by
    have hh := (z8 p (1 + t) (by simpa using ht.trans_lt h2a)).2
    simpa only [add_sub_cancel_left] using hh
  have eAb {t : Real} (ht : |t| ≤ 2 * a) : 0 < 1 + t := by
    have hh := (abs_le.mp ht).1
    linarith
  have aaW (t : Real) (ht : |t| ≤ 2 * a) :
      d '' sphere (0 : E2) (1 + t) = range (fun p : S1 => T (p, t)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hnorm := mem_sphere_zero_iff_norm.mp hx
      refine ⟨q (bYl.direction x), ?_⟩
      have hh := hmatch (bYl.direction x) t ht
      rw [← hnorm, ads (hnorm.symm ▸ eAb ht)] at hh
      exact hh.symm
    · rintro ⟨p, rfl⟩
      refine ⟨(1 + t) • ((q.symm p : S1) : E2), ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (eAb ht), norm_eq_of_mem_sphere, mul_one]
      · rw [hmatch _ t ht, q.apply_symm_apply]
  have eyE : closedBall (0 : E2) (1 - a) ⊆ d.source :=
    (closedBall_subset_closedBall (by linarith)).trans aMf
  have f3D : closedBall (0 : E2) (1 + a) ⊆ d.source :=
    (closedBall_subset_closedBall (by linarith)).trans aMf
  obtain ⟨ap9, dWr, zHf, zHg, mta, qtm, zHh⟩ :=
    bBe.gOs aec d eyE hd hdi
  let D : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 S2 ∞ :=
    { d with contMDiffOn_toFun := hd, contMDiffOn_invFun := hdi }
  obtain ⟨R, E, hR, hEs, hE, hEi, dG5⟩ := j64
    aeB d (d.injOn.mono f3D)
      (fun x hx => D.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (f3D hx))
  obtain ⟨apw, dsj, zHi, zHj, zHk, _, _⟩ :=
    bBe.gOs hR E hEs hE hEi
  have o9 : apw '' closedBall 0 1 = (d '' ball 0 (1 + a))ᶜ :=
    zHk.trans dG5
  have qtn : apw '' ball 0 1 = (d '' closedBall 0 (1 + a))ᶜ := by
    rw [apw.cbD dsj o9, interior_compl,
      bBe.cnm aeB d f3D]
  have zHl : ap9 '' sphere (0 : E2) 1 = range (fun p : S1 => T (p, -a)) := by
    rw [zHh]
    convert! aaW (-a) (by rw [abs_neg, abs_of_pos ha]; linarith) using 1
  have eS5 : apw '' sphere (0 : E2) 1 = range (fun p : S1 => T (p, a)) := by
    rw [apw.bF5 dsj o9, frontier_compl,
      bBe.dcV aeB d f3D hd hdi]
    exact aaW a (by rw [abs_of_pos ha]; linarith)
  have abC : T '' (univ ×ˢ Icc (-a) a) =
      d '' (closedBall 0 (1 + a) \ ball 0 (1 - a)) := by
    ext y
    constructor
    · rintro ⟨⟨p, t⟩, ht, rfl⟩
      have hta : |t| ≤ a := abs_le.mpr ht.2
      have ht2 : |t| ≤ 2 * a := by linarith
      refine ⟨(1 + t) • ((q.symm p : S1) : E2), ⟨?_, ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (eAb ht2), norm_eq_of_mem_sphere, mul_one]
        linarith [ht.2.2]
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (eAb ht2), norm_eq_of_mem_sphere, mul_one]
        linarith [ht.2.1]
      · rw [hmatch _ t ht2, q.apply_symm_apply]
    · rintro ⟨x, ⟨bn4, a1i⟩, rfl⟩
      have hlo : 1 - a ≤ ‖x‖ := le_of_not_gt (fun hx => a1i (mem_ball_zero_iff.mpr hx))
      have hhi : ‖x‖ ≤ 1 + a := mem_closedBall_zero_iff.mp bn4
      have fes : 0 < ‖x‖ := aec.trans_le hlo
      have ht : ‖x‖ - 1 ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
      refine ⟨(q (bYl.direction x), ‖x‖ - 1), ⟨mem_univ _, ht⟩, ?_⟩
      have hh := hmatch (bYl.direction x) (‖x‖ - 1)
        ((abs_le.mpr ht).trans (by linarith))
      rw [show 1 + (‖x‖ - 1) = ‖x‖ by ring, ads fes] at hh
      exact hh.symm
  have qto : T '' (univ ×ˢ Icc (-a) a) =
      d '' closedBall 0 (1 + a) \ d '' ball 0 (1 - a) := by
    rw [abC]
    exact (d.injOn.mono f3D).image_sdiff_subset
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  have zHm : d '' closedBall 0 (1 - a) ⊆ d '' ball 0 (1 + a) :=
    image_mono (closedBall_subset_ball (by linarith))
  refine ⟨a, ha, haε, ha1, d, hd, hdi, aMf, q, hmatch, ap9, apw,
    dWr, dsj, zHf, zHg, zHi, zHj, mta, qtm, o9, qtn,
    zHl, eS5, ?_, ?_, ?_⟩
  · rw [mta, o9]
    exact disjoint_left.mpr fun y hy hny => hny (zHm hy)
  · rw [mta, o9, qto]
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ d '' ball 0 (1 + a)
    · by_cases cQ : y ∈ d '' ball 0 (1 - a)
      · exact Or.inl (Or.inl (image_mono ball_subset_closedBall cQ))
      · exact Or.inl (Or.inr ⟨image_mono ball_subset_closedBall hy, cQ⟩)
    · exact Or.inr hy
  · rw [qtm, qtn, qto]
    ext y
    simp only [mem_sdiff, mem_compl_iff, mem_union, not_or, not_not]
    exact and_comm
end Poincare.Manifold.kG
end
end
