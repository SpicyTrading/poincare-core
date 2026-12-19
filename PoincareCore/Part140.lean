/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import PoincareCore.Part131
import PoincareCore.Part132
import PoincareCore.Part133
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => DecidableEq
local notation:max "Qh" => IsCompact
local notation:max "Qi" => Continuous
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qe Real (Fin 2)
private abbrev E3 := Qe Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem qt3
    {v : E3} (hv : ‖v‖ = 1)
    (γ : S1 → Hemisphere.Plane v)
    (hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (fq : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (c s : Real) (hs : s ≠ 0) :
    ∃ g : E2 → E3,
      ContDiff Real ∞ g ∧ Injective g ∧
      (∀ x, Injective (fderiv Real g x)) ∧
      (∀ p : S1, g p = c • v + (γ p : E3)) ∧
      (∀ x, ‖x‖ < 1 → 0 < (inner Real v (g x) - c) / s) ∧
      (∃ η : Real, 0 < η ∧ η < 1 ∧
        ∀ p : S1, ∀ ρ : Real, |ρ - 1| < η →
          g (ρ • (p : E2)) =
            (c + s * ((1 - ρ ^ 2) / (2 * ρ))) • v + (γ p : E3)) ∧
      (∀ x, (Hemisphere.Plane v).orthogonalProjectionOnto (g x) ∈
        A '' closedBall 0 1 ∧ |inner Real v (g x) - c| ≤ 2 * |s|) ∧
      g '' closedBall (0 : E2) 1 =
        Poincare.Geometry.Euclidean.agE hv c s hs A ''
          ((fun p : sphere (0 : E3) 1 => aKu v p • (p : E3)) ''
            {p : sphere (0 : E3) 1 | 0 ≤ inner Real v (p : E3)}) := by
  let J : Hemisphere.Plane v ≃ₗᵢ[Real] E2 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by
      intro heq
      simp [heq] at hv)).repr
  let B := (J.symm.toContinuousLinearEquiv.toDiffeomorph.trans A).trans
    J.toContinuousLinearEquiv.toDiffeomorph
  have hJ : ContMDiff 𝓘(Real, Hemisphere.Plane v) (𝓡 2) ∞ J :=
    J.toContinuousLinearEquiv.contDiff.contMDiff
  have hemb : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (J ∘ γ) := by
    apply Poincare.Geometry.Manifold.bj0
      (hJ.comp hγ.contMDiff) (J.injective.comp hγ.isEmbedding.injective)
    intro p
    rw [mfderiv_comp p (hJ.mdifferentiable (by simp) _)
      (hγ.contMDiff.mdifferentiable (by simp) p)]
    exact (J.toContinuousLinearEquiv.toDiffeomorph.mfderivToContinuousLinearEquiv
      (by simp) (γ p)).injective.comp
      ((hγ.isImmersion.isImmersionAt p).drR (by simp))
  have j7b : B '' sphere (0 : E2) 1 = range (J ∘ γ) := by
    change (J ∘ A ∘ J.symm) '' sphere (0 : E2) 1 = _
    rw [image_comp, image_comp, J.symm.image_sphere, map_zero, fq,
      ← range_comp]
  obtain ⟨q, hq⟩ := msS (J ∘ γ) hemb B j7b
  have qt4 (p : S1) : A (J.symm (q p : E2)) = γ p := by
    apply J.injective
    exact hq p
  obtain ⟨H, l2u, de1, η, hη, _, ads⟩ :=
    qtd q
  have zI0 (p : S1) : H p = (q p : E2) := by
    simpa only [one_smul] using ads p 1 (by simpa using hη)
  let D := H.trans J.symm.toContinuousLinearEquiv.toDiffeomorph
  have iII (p : S1) : D p = J.symm (q p : E2) :=
    congrArg J.symm (zI0 p)
  have ee5 {x : E2} (hx : ‖x‖ < 1) : ‖D x‖ < 1 := by
    have hHx : H x ∈ ball (0 : E2) 1 :=
      de1 ▸ mem_image_of_mem H (mem_ball_zero_iff.mpr hx)
    change ‖J.symm (H x)‖ < 1
    simpa only [J.symm.norm_map] using mem_ball_zero_iff.mp hHx
  have dWw : D '' closedBall (0 : E2) 1 = closedBall (0 : Hemisphere.Plane v) 1 := by
    change (J.symm ∘ H) '' closedBall (0 : E2) 1 = _
    rw [image_comp, l2u, J.symm.image_closedBall, map_zero]
  obtain ⟨k, hk, hki, iIJ, hkb, hkh, hkc, bV5, eAd⟩ :=
    qt5 hv c s hs A
  let g : E2 → E3 := k ∘ D
  refine ⟨g, hk.comp D.contDiff, hki.comp D.injective, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have jqZ : Injective (fderiv Real D x) := by
      have h := (D.mfderivToContinuousLinearEquiv (by simp) x).injective
      change Injective (mfderiv (𝓡 2) 𝓘(Real, Hemisphere.Plane v) D x) at h
      simpa only [mfderiv_eq_fderiv, TangentSpace] using h
    rw [show g = k ∘ D from rfl, fderiv_comp x
      (hk.differentiable (by simp) (D x))
      (D.contDiff.differentiable (by simp) x)]
    exact (iIJ (D x)).comp jqZ
  · intro p
    change k (D p) = _
    rw [iII, hkb _ (by simp only [J.symm.norm_map, norm_eq_of_mem_sphere]), qt4]
  · intro x hx
    exact hkh (D x) (ee5 hx)
  · refine ⟨min η (1 / 4), lt_min hη (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun p ρ hρ => ?_⟩
    have hρη : |ρ - 1| < η := hρ.trans_le (min_le_left _ _)
    have zI1 : |ρ - 1| < (1 / 4 : Real) := hρ.trans_le (min_le_right _ _)
    have qt6 := abs_lt.mp zI1
    change k (J.symm (H (ρ • (p : E2)))) = _
    rw [ads p ρ hρη, map_smul, hkc _
      (by simp only [J.symm.norm_map, norm_eq_of_mem_sphere]) ρ
      (by linarith [qt6.1]) (by linarith [qt6.2]), qt4]
  · intro x
    exact bV5 (D x)
  · change (k ∘ D) '' closedBall (0 : E2) 1 = _
    rw [image_comp, dWw, eAd]
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.cob
private abbrev E2 := Qe Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private theorem zv5
    {k : E2 → E2} (hk : ContDiff Real ∞ k) (p : S1)
    (hfix : ∀ᶠ x in 𝓝 (p : E2), x ∈ sphere (0 : E2) 1 → k x = x)
    (u : E2) (hu : inner Real (p : E2) u = 0) : fderiv Real k p u = u := by
  let L : TangentSpace (𝓡 1) p →L[Real] E2 :=
    mfderiv (𝓡 1) (𝓡 2) (Subtype.val : S1 → E2) p
  have hrange : L.range = (Real ∙ (p : E2))ᗮ := by
    convert! range_mvfderiv_subtypeVal p
  have heq : k ∘ (Subtype.val : S1 → E2) =ᶠ[𝓝 p] Subtype.val := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hfix] with q hq
    exact hq q.property
  have hchain := mfderiv_comp p (hk.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_coe_sphere (n := 1) p).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp))
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at hchain
  have huL : u ∈ L.range := by
    rw [hrange, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hu
  obtain ⟨w, rfl⟩ := huL
  exact (congrArg (fun A => A w) hchain).symm
theorem zv6
    {k : E2 → E2} (hk : ContDiff Real ∞ k) (p : S1)
    (hfix : ∀ᶠ x in 𝓝 (p : E2), x ∈ sphere (0 : E2) 1 → k x = x)
    (hinj : Injective (fderiv Real k p))
    (lU : ∀ᶠ t in 𝓝[<] (0 : Real), ‖k ((1 + t) • (p : E2))‖ < 1) :
    0 < inner Real (p : E2) (fderiv Real k p p) := by
  have hkp : k p = p := (Filter.Eventually.self_of_nhds hfix) p.property
  have aak : HasDerivAt (fun t : Real => k ((1 + t) • (p : E2)))
      (fderiv Real k p p) 0 := by
    have hd := ((hasDerivAt_const (0 : Real) (1 : Real)).add (hasDerivAt_id 0)).smul_const (p : E2)
    have hk0 : HasFDerivAt k (fderiv Real k p) ((1 + (0 : Real)) • (p : E2)) := by
      simpa using (hk.differentiable (by simp) p).hasFDerivAt
    have hc := hk0.comp_hasDerivAt 0
      (show HasDerivAt (fun t : Real => (1 + t) • (p : E2)) (p : E2) 0 by simpa using hd)
    convert! hc using 1
  have hlim := aak.norm_sq.tendsto_slope_zero_left
  have hnonneg : 0 ≤ 2 * inner Real (p : E2) (fderiv Real k p p) := by
    simp only [zero_add, add_zero, one_smul, hkp, norm_eq_of_mem_sphere p, one_pow] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [lU, self_mem_nhdsWithin] with t ht aOw
    change 0 ≤ t⁻¹ * (‖k ((1 + t) • (p : E2))‖ ^ 2 - 1)
    apply mul_nonneg_of_nonpos_of_nonpos
    · exact inv_nonpos.mpr (le_of_lt aOw)
    · nlinarith [norm_nonneg (k ((1 + t) • (p : E2)))]
  have hne : inner Real (p : E2) (fderiv Real k p p) ≠ 0 := by
    intro hz
    have aks := zv5 hk p hfix
      (fderiv Real k p p) hz
    have heq : fderiv Real k p p = (p : E2) := hinj aks
    rw [heq] at hz
    simp at hz
  exact lt_of_le_of_ne (by linarith) hne.symm
theorem zv7
    (k : E2 → E2) (p : S1) {U : Set E2} (hU : IsOpen U) (hpU : (p : E2) ∈ U)
    (hk : ContDiffOn Real ∞ k U)
    (hfix : ∀ᶠ x in 𝓝 (p : E2), x ∈ sphere (0 : E2) 1 → k x = x)
    (hinj : Injective (fderiv Real k p))
    (lU : ∀ᶠ t in 𝓝[<] (0 : Real), ‖k ((1 + t) • (p : E2))‖ < 1) :
    ∃ G : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
      G '' closedBall (0 : E2) 1 = closedBall (0 : E2) 1 ∧
      G '' ball (0 : E2) 1 = ball (0 : E2) 1 ∧
      (∀ q : S1, G q = q) ∧ (G : E2 → E2) =ᶠ[𝓝 (p : E2)] k := by
  obtain ⟨k', hk', _, heq⟩ := Poincare.acI.Interior.cYK
    isCompact_singleton hU (singleton_subset_iff.mpr hpU) hk
  have iJ : k' =ᶠ[𝓝 (p : E2)] k := heq p (mem_singleton _)
  have cYt : ∀ᶠ x in 𝓝 (p : E2), x ∈ sphere (0 : E2) 1 → k' x = x := by
    filter_upwards [iJ, hfix] with x hx hfx
    exact fun hs => hx.trans (hfx hs)
  have hinj' : Injective (fderiv Real k' p) := by rw [iJ.fderiv_eq]; exact hinj
  have c82 : ∀ᶠ t in 𝓝[<] (0 : Real), ‖k' ((1 + t) • (p : E2))‖ < 1 := by
    have hc : Tendsto (fun t : Real => (1 + t) • (p : E2)) (𝓝 (0 : Real)) (𝓝 (p : E2)) := by
      have h : ContinuousAt (fun t : Real => (1 + t) • (p : E2)) 0 := by fun_prop
      simpa using h.tendsto
    filter_upwards [(iJ.comp_tendsto hc).filter_mono nhdsWithin_le_nhds, lU]
      with t ht hti
    change k' ((1 + t) • (p : E2)) = k ((1 + t) • (p : E2)) at ht
    rw [ht]
    exact hti
  obtain ⟨G, hGc, hGb, atp, cAn⟩ := zv8 k' hk' p
    cYt (zv6 hk' p cYt hinj' c82)
  exact ⟨G, hGc, hGb, atp, cAn.trans iJ⟩
end Poincare.Manifold.kG.cob
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
open bYl
private abbrev Circle := bYl.Circle
private abbrev S2 := sphere (0 : Qe Real (Fin 3)) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private def dWs (s ρ : Real) : Real := s * ((1 - ρ ^ 2) / (2 * ρ))
private theorem qtw (s : Real) : dWs s 1 = 0 := by simp [dWs]
private theorem qtx (s : Real) :
    HasDerivAt (dWs s) (-s) 1 := by
  have h := (((hasDerivAt_const (1 : Real) (1 : Real)).sub ((hasDerivAt_id 1).pow 2)).div
    ((hasDerivAt_const (1 : Real) (2 : Real)).mul (hasDerivAt_id 1)) (by norm_num)).const_mul s
  convert! h using 1
  norm_num [dWs]
theorem zHy {s : Real} (hs : s < 0) :
    ∃ G : Diffeomorph (𝓡 2) (𝓡 2) Plane Plane ∞,
      G '' closedBall 0 1 = closedBall 0 1 ∧
      G '' ball 0 1 = ball 0 1 ∧
      (∀ p : Circle, G p = p) ∧
      ∃ ζ : Real, 0 < ζ ∧ ζ < 1 ∧
        ∀ p : Circle, ∀ ρ : Real, |ρ - 1| < ζ ->
          G (ρ • (p : Plane)) = (1 + s * ((1 - ρ ^ 2) / (2 * ρ))) • (p : Plane) := by
  let k : Plane -> Plane := fun x => ((1 + dWs s ‖x‖) / ‖x‖) • x
  have hk : ContDiffOn Real ∞ k ({0}ᶜ : Set Plane) := by
    intro x hx
    have hn : ContDiffAt Real ∞ (fun x : Plane => ‖x‖) x := contDiffAt_norm Real hx
    have hd : (2 : Real) * ‖x‖ ≠ 0 := mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hx)
    exact (((contDiffAt_const.add
      (contDiffAt_const.mul ((contDiffAt_const.sub (hn.pow 2)).div
        (contDiffAt_const.mul hn) hd))).div hn (norm_ne_zero_iff.mpr hx)).smul
          contDiffAt_id).contDiffWithinAt
  have mtb (p : Circle) {ρ : Real} (hρ : 0 < ρ) :
      k (ρ • (p : Plane)) = (1 + dWs s ρ) • (p : Plane) := by
    simp only [k, norm_smul, Real.norm_eq_abs, abs_of_pos hρ,
      norm_eq_of_mem_sphere p, mul_one, smul_smul]
    rw [div_mul_cancel₀ _ hρ.ne']
  have bML (p : Circle) : k p = p := by
    simpa only [qtw, add_zero, one_smul] using mtb p zero_lt_one
  obtain ⟨g, hg, _, mtc⟩ := Poincare.acI.Interior.cYK
    (isCompact_sphere (0 : Plane) 1) isClosed_singleton.isOpen_compl
    (fun p hp => ne_zero_of_mem_unit_sphere ⟨p, hp⟩) hk
  have a5W (p : Circle) : g p = p := (mtc p p.property).eq_of_nhds.trans (bML p)
  have zHz (p : Circle) : 0 < inner Real (p : Plane) (fderiv Real g p p) := by
    have aak : HasDerivAt (fun ρ : Real => g (ρ • (p : Plane)))
        (fderiv Real g p p) 1 := by
      have hgp : HasFDerivAt g (fderiv Real g p) ((1 : Real) • (p : Plane)) := by
        simpa only [one_smul] using (hg.differentiable (by simp) p).hasFDerivAt
      have hh := hgp.comp_hasDerivAt (1 : Real) ((hasDerivAt_id (1 : Real)).smul_const (p : Plane))
      convert! hh using 1
      simp
    have lB : HasDerivAt (fun ρ : Real => (1 + dWs s ρ) • (p : Plane))
        ((-s) • (p : Plane)) 1 := by
      simpa using ((hasDerivAt_const (1 : Real) (1 : Real)).add
        (qtx s)).smul_const (p : Plane)
    have heq : (fun ρ : Real => g (ρ • (p : Plane))) =ᶠ[𝓝 1]
        (fun ρ : Real => (1 + dWs s ρ) • (p : Plane)) := by
      have hc : Tendsto (fun ρ : Real => ρ • (p : Plane)) (𝓝 1) (𝓝 (p : Plane)) := by
        simpa using (show ContinuousAt (fun ρ : Real => ρ • (p : Plane)) 1 by fun_prop).tendsto
      filter_upwards [(mtc p p.property).comp_tendsto hc,
        Ioi_mem_nhds zero_lt_one] with ρ hρ aLe
      exact hρ.trans (mtb p aLe)
    have hd : fderiv Real g p p = (-s) • (p : Plane) :=
      aak.unique (lB.congr_of_eventuallyEq heq)
    rw [hd, inner_smul_right]
    simpa using neg_pos.mpr hs
  obtain ⟨ε, hε, hε1, _, _, _, G, _, hGg, atp, b4Q, cvO⟩ :=
    j5r hg a5W zHz isOpen_univ (subset_univ _)
  have dG1 : sphere (0 : Plane) 1 ⊆ interior {x | g x = k x} := by
    intro p hp
    exact mem_interior_iff_mem_nhds.mpr (mtc p hp)
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_sphere (0 : Plane) 1).exists_cthickening_subset_open
    isOpen_interior dG1
  let ζ := min ε δ
  have hζ : 0 < ζ := lt_min hε hδ
  have hζ1 : ζ < 1 := (min_le_left _ _).trans_lt hε1
  refine ⟨G, b4Q, cvO, atp, ζ, hζ, hζ1, ?_⟩
  intro p ρ hρ
  have aLe : 0 < ρ := by
    have := (abs_lt.mp (hρ.trans hζ1)).1
    linarith
  have hdist : dist (ρ • (p : Plane)) (p : Plane) = |ρ - 1| := by
    rw [dist_eq_norm, show ρ • (p : Plane) - (p : Plane) =
      (ρ - 1) • (p : Plane) by rw [sub_smul, one_smul], norm_smul]
    simp [Real.norm_eq_abs]
  have iIx : ρ • (p : Plane) ∈ cthickening δ (sphere (0 : Plane) 1) :=
    mem_cthickening_of_dist_le (ρ • (p : Plane)) (p : Plane) δ
      (sphere (0 : Plane) 1) p.property (by
        rw [hdist]
        exact hρ.le.trans (min_le_right _ _))
  have hxg : g (ρ • (p : Plane)) = k (ρ • (p : Plane)) :=
    show ρ • (p : Plane) ∈ {x | g x = k x} from interior_subset (hδU iIx)
  rw [hGg _ (by simpa [norm_smul, Real.norm_eq_abs, abs_of_pos aLe] using
      hρ.trans_le (min_le_left ε δ)), hxg, mtb p aLe]
  rfl
theorem zHA
    (e : Qb Plane S2)
    (he : Qf (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qf (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (hsource : closedBall 0 1 ⊆ e.source)
    {ε : Real} (hε : 0 < ε) (T : Qb (Circle × Real) S2)
    (hT : Qf Iprod (𝓡 2) ∞ T T.source)
    (hTi : Qf (𝓡 2) Iprod ∞ T.symm T.target)
    (bdQ : T.source = univ ×ˢ Ioo (-ε) ε)
    (hcenter : range (fun p : Circle => T (p, 0)) = e '' sphere (0 : Plane) 1)
    (as2 : ∀ p : Circle, ∀ t ∈ Ioo (-ε) 0, T (p, t) ∈ e '' ball 0 1)
    {s : Real} (hs : s < 0) :
    ∃ d : Qb Plane S2,
      Qf (𝓡 2) (𝓡 2) ∞ d d.source ∧
      Qf (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
      closedBall 0 1 ⊆ d.source ∧
      d '' closedBall 0 1 = e '' closedBall 0 1 ∧
      d '' ball 0 1 = e '' ball 0 1 ∧
      (∀ p : Circle, d p = e p) ∧
      ∃ q : Diffeomorph (𝓡 1) (𝓡 1) Circle Circle ∞,
        ∃ η : Real, 0 < η ∧ η < 1 ∧
          ∀ p : Circle, ∀ ρ : Real, |ρ - 1| < η ->
            ρ • (p : Plane) ∈ d.source ∧
            |s * ((1 - ρ ^ 2) / (2 * ρ))| < ε ∧
            d (ρ • (p : Plane)) = T (q p, s * ((1 - ρ ^ 2) / (2 * ρ))) := by
  obtain ⟨d, hd, hdi, a8z, dWt, dWu, iIz, q, a, ha, bEX, hmatch⟩ :=
    qtl e he hei hsource hε T hT hTi bdQ hcenter as2
  obtain ⟨G, b4Q, cvO, atp, ζ, hζ, hζ1, zHB⟩ :=
    zHy hs
  obtain ⟨δ, hδ, zHC⟩ := Metric.continuousAt_iff.mp
    (qtx s).continuousAt a ha
  let η := min ζ δ
  have hη : 0 < η := lt_min hζ hδ
  have hη1 : η < 1 := (min_le_left _ _).trans_lt hζ1
  let D : PartialDiffeomorph (𝓡 2) (𝓡 2) Plane S2 ∞ :=
    { d with contMDiffOn_toFun := hd, contMDiffOn_invFun := hdi }
  let DG := G.toPartialDiffeomorph.trans D
  let d' := DG.toOpenPartialHomeomorph
  have zHD : closedBall (0 : Plane) 1 ⊆ d'.source := by
    intro x hx
    change x ∈ univ ∧ G x ∈ d.source
    exact ⟨mem_univ _, a8z (b4Q ▸ mem_image_of_mem G hx)⟩
  have qtz (x : Plane) : d' x = d (G x) := rfl
  refine ⟨d', DG.contMDiffOn, DG.symm.contMDiffOn, zHD, ?_, ?_, ?_, q, η,
    hη, hη1, ?_⟩
  · change (d ∘ G) '' closedBall 0 1 = _
    rw [image_comp, b4Q, dWt]
  · change (d ∘ G) '' ball 0 1 = _
    rw [image_comp, cvO, dWu]
  · intro p
    rw [qtz, atp, iIz]
  · intro p ρ hρ
    have lB : |dWs s ρ| < a := by
      have hh := zHC (show dist ρ 1 < δ by
        simpa only [Real.dist_eq] using hρ.trans_le (min_le_right ζ δ))
      simpa only [qtw, dist_zero_right, Real.norm_eq_abs] using hh
    have hrad : |1 + dWs s ρ - 1| < a := by simpa using lB
    obtain ⟨zHE, hvalue⟩ := hmatch p (1 + dWs s ρ) hrad
    have bsS := zHB p ρ (hρ.trans_le (min_le_left ζ δ))
    refine ⟨?_, lB.trans (bEX.trans_le (min_le_left _ _)), ?_⟩
    · change ρ • (p : Plane) ∈ univ ∧ G (ρ • (p : Plane)) ∈ d.source
      exact ⟨mem_univ _, bsS.symm ▸ zHE⟩
    · rw [qtz, bsS]
      convert! hvalue using 1
      simp only [add_sub_cancel_left, dWs]
end Poincare.Manifold.kG
end
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qa E] [Qc ℝ E] [Qg E]
private abbrev z (x : E) : E × ℝ := (x, 0)
private abbrev a (b : Bool) : E × ℝ := (0, a6a b)
omit [Qa E] [Qc ℝ E] [Qg E] in
private theorem zi : Function.Injective (z (E := E)) := fun _ _ h ↦ congrArg Prod.fst h
omit [Qc ℝ E] [Qg E] in
private theorem az (b : Bool) (x : E) : a b ≠ z x := by
  intro h
  have hs := congrArg Prod.snd h
  cases b <;> norm_num [a, z, a6a] at hs
variable (K : SimplicialComplex ℝ E) (L : Bool → SimplicialComplex ℝ E)
  (J : SimplicialComplex ℝ (E × ℝ))
  (q7 : ∀ s, s ∈ J.faces ↔
    (∃ t ∈ K.faces, s = t.image z) ∨
    ∃ b : Bool, s = {a b} ∨ ∃ t ∈ (L b).faces, s = insert (a b) (t.image z))
include q7
theorem abeA
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hLK : ∀ b, L b ≤ K)
    (dhi : ∀ b s, s ∈ (L b).faces → ∃ t ∈ (L b).faces, t.card = 2 ∧ s ⊆ t)
    (hne : ∀ b, (L b).space.Nonempty)
    (v : E) (ace : IsConnected (K.link v).space) :
    IsConnected (J.link (z v)).space := by
  let Z : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have hconv (s : Finset E) : z '' convexHull ℝ (s : Set E) =
      convexHull ℝ (s.image z : Set (E × ℝ)) := by
    have hZ : (Z.toAffineMap : E → E × ℝ) = z := by funext x; rfl
    simpa only [hZ, Finset.coe_image] using Z.toAffineMap.image_convexHull (s : Set E)
  have dgF := q69 K L J q7 hpure dhi hne
  let I := {p : Bool × E // v ≠ p.2 ∧ ({v, p.2} : Finset E) ∈ (L p.1).faces}
  let F : Option I → Set (E × ℝ)
    | none => z '' (K.link v).space
    | some p => segment ℝ (a p.val.1) (z p.val.2)
  have bUS (p : I) : p.val.2 ∈ (K.link v).vertices := by
    have u6 := hLK p.val.1 p.property.2
    exact ⟨K.down_closed u6 (by simp) (by simp), by
      simpa only [Finset.mem_singleton] using p.property.1, u6⟩
  have hbase : IsConnected (F none) := ace.image z Z.continuous.continuousOn
  have hF (i : Option I) : IsConnected (F i) := by
    cases i with
    | none => exact hbase
    | some p =>
      exact (convex_segment (a p.val.1) (z p.val.2)).isConnected
        ⟨_, left_mem_segment ℝ _ _⟩
  have nZ (i : Option I) : (F i ∩ F none).Nonempty := by
    cases i with
    | none => exact hbase.nonempty.mono (by simp)
    | some p => exact ⟨z p.val.2, right_mem_segment ℝ _ _,
        mem_image_of_mem _ ((K.link v).vertices_subset_space (bUS p))⟩
  have hconn : IsConnected (⋃ i, F i) := by
    apply IsConnected.iUnion_of_reflTransGen hF
    intro i j
    have hi : Relation.ReflTransGen (fun i j : Option I ↦ (F i ∩ F j).Nonempty) i none :=
      Relation.ReflTransGen.single (nZ i)
    exact hi.trans (Relation.ReflTransGen.single (by
      simpa only [inter_comm] using nZ j))
  have mVR : F none ⊆ (J.link (z v)).space := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    have hsJ : s.image z ∈ (J.link (z v)).faces := by
      refine ⟨(q7 _).mpr (Or.inl ⟨s, hs.1, rfl⟩), ?_, ?_⟩
      · rintro hv
        obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hv
        exact hs.2.1 (zi hwv ▸ hw)
      · apply (q7 _).mpr
        exact Or.inl ⟨insert v s, hs.2.2, (Finset.image_insert _ _ _).symm⟩
    exact (J.link (z v)).convexHull_subset_space hsJ
      ((hconv s).subset (mem_image_of_mem z hxs))
  have mVS (p : I) : F (some p) ⊆ (J.link (z v)).space := by
    have hsJ : ({a p.val.1, z p.val.2} : Finset (E × ℝ)) ∈ (J.link (z v)).faces := by
      have hvL : {p.val.2} ∈ (L p.val.1).faces :=
        (L p.val.1).down_closed p.property.2 (by simp) (by simp)
      refine ⟨(q7 _).mpr (Or.inr ⟨p.val.1, Or.inr ⟨{p.val.2}, hvL, by simp⟩⟩), ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (he | he)
        · exact az p.val.1 v he.symm
        · exact p.property.1 (zi he)
      · apply (q7 _).mpr
        refine Or.inr ⟨p.val.1, Or.inr ⟨{v, p.val.2}, p.property.2, ?_⟩⟩
        simp only [Finset.image_insert, Finset.image_singleton, Finset.insert_comm]
    simpa only [Finset.coe_pair, convexHull_pair] using
      (J.link (z v)).convexHull_subset_space hsJ
  have hcover : (J.link (z v)).space = ⋃ i, F i := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hs, hsc, hvs, hxs⟩ :=
        (J.gU8 dgF (z v) x).mp hx
      rcases (mVT K L J q7 s).mp ⟨hs, hsc⟩ with
        ⟨u, hu, huc, rfl⟩ | ⟨b, u, hu, huc, rfl⟩
      · have hvu : v ∈ u := by
          obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hvs
          exact zi hwv ▸ hw
        have he : (u.image z : Set (E × ℝ)) \ {z v} =
            ((u.erase v).image z : Set (E × ℝ)) := by
          rw [Finset.image_erase zi, Finset.coe_erase]
        rw [he, ← hconv] at hxs
        obtain ⟨y, hy, rfl⟩ := hxs
        have hyK : y ∈ (K.link v).space := by
          apply (K.gU8 hpure v y).mpr
          exact ⟨u, hu, huc, hvu, by simpa only [Finset.coe_erase] using hy⟩
        exact mem_iUnion.mpr ⟨none, mem_image_of_mem z hyK⟩
      · have hvu : v ∈ u := by
          rcases Finset.mem_insert.mp hvs with he | he
          · exact (az b v he.symm).elim
          · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp he
            exact zi hwv ▸ hw
        obtain ⟨w, hw, huw⟩ : ∃ w, v ≠ w ∧ u = {v, w} := by
          obtain ⟨w₀, w₁, hww, he⟩ := Finset.card_eq_two.mp huc
          rw [he] at hvu
          rcases Finset.mem_insert.mp hvu with hv | hv
          · exact ⟨w₁, hv ▸ hww, hv ▸ he⟩
          · have hv := Finset.mem_singleton.mp hv
            exact ⟨w₀, hv ▸ hww.symm, by simpa only [hv, Finset.pair_comm] using he⟩
        subst u
        let p : I := ⟨(b, w), hw, hu⟩
        refine mem_iUnion.mpr ⟨some p, ?_⟩
        have he : ((insert (a b) (({v, w} : Finset E).image z) : Finset (E × ℝ)) : Set (E × ℝ)) \
            {z v} = {a b, z w} := by
          ext y
          simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert,
            Finset.coe_singleton, mem_sdiff, mem_insert_iff, mem_singleton_iff]
          have mVU : z v ≠ z w := fun h ↦ hw (zi h)
          constructor
          · rintro ⟨h | h | h, hy⟩
            · exact Or.inl h
            · exact (hy h).elim
            · exact Or.inr h
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, az b v⟩
            · exact ⟨Or.inr (Or.inr rfl), mVU.symm⟩
        simpa only [he, convexHull_pair] using hxs
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      cases i with
      | none => exact mVR hi
      | some p => exact mVS p hi
  exact hcover.symm ▸ hconn
theorem abeB (hLK : ∀ b, L b ≤ K) (b : Bool) :
    (J.link (a b)).space = z '' (L b).space := by
  have bBw (c : Bool) (s : Finset E) : a c ∉ s.image z := by
    rintro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact az c x hx.symm
  have ai : Function.Injective (a (E := E)) := by
    intro c d h
    have hs := congrArg Prod.snd h
    cases c <;> cases d
    · rfl
    · norm_num [a, a6a] at hs
    · norm_num [a, a6a] at hs
    · rfl
  let Z : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have hconv (s : Finset E) : z '' convexHull ℝ (s : Set E) =
      convexHull ℝ (s.image z : Set (E × ℝ)) := by
    have hZ : (Z.toAffineMap : E → E × ℝ) = z := by funext x; rfl
    simpa only [hZ, Finset.coe_image] using Z.toAffineMap.image_convexHull (s : Set E)
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    have hcases := (q7 (insert (a b) s)).mp hs.2.2
    rcases hcases with ⟨u, hu, he⟩ | ⟨c, he | ⟨u, hu, he⟩⟩
    · exact (bBw b u (he ▸ Finset.mem_insert_self _ _)).elim
    · have hbc : b = c := ai (Finset.mem_singleton.mp (he ▸ Finset.mem_insert_self _ _))
      subst c
      obtain ⟨w, hw⟩ := J.nonempty_of_mem_faces hs.1
      have hw' : w = a b := Finset.mem_singleton.mp (he ▸ Finset.mem_insert_of_mem hw)
      exact (hs.2.1 (hw' ▸ hw)).elim
    · have hbc : b = c := by
        rcases Finset.mem_insert.mp (he ▸ Finset.mem_insert_self _ _) with h | h
        · exact ai h
        · exact (bBw b u h).elim
      subst c
      have bSy : s = u.image z := by
        have h := congrArg (fun t : Finset (E × ℝ) ↦ t.erase (a b)) he
        simpa only [Finset.erase_insert hs.2.1, Finset.erase_insert (bBw b u)] using h
      rw [bSy, ← hconv] at hxs
      obtain ⟨y, hy, rfl⟩ := hxs
      exact mem_image_of_mem z ((L b).convexHull_subset_space hu hy)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    have hsJ : s.image z ∈ (J.link (a b)).faces := by
      exact ⟨(q7 _).mpr (Or.inl ⟨s, hLK b hs, rfl⟩), bBw b s,
        (q7 _).mpr (Or.inr ⟨b, Or.inr ⟨s, hs, rfl⟩⟩)⟩
    exact (J.link (a b)).convexHull_subset_space hsJ
      ((hconv s).subset (mem_image_of_mem z hxs))
theorem abez
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hLK : ∀ b, L b ≤ K)
    (dhi : ∀ b s, s ∈ (L b).faces → ∃ t ∈ (L b).faces, t.card = 2 ∧ s ⊆ t)
    (bQU : ∀ b, IsConnected (L b).space)
    (mVV : ∀ v ∈ K.vertices, IsConnected (K.link v).space) :
    ∀ p ∈ J.vertices, IsConnected (J.link p).space := by
  intro p hp
  rcases (q7 {p}).mp hp with ⟨u, hu, he⟩ | ⟨b, he | ⟨u, hu, he⟩⟩
  · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hu
    have hpv : p = z v := (Finset.mem_singleton.mp
      (he.symm ▸ Finset.mem_image_of_mem z hv)).symm
    rw [hpv]
    exact abeA K L J q7 hpure hLK dhi
      (fun b ↦ (bQU b).nonempty) v
      (mVV v (K.down_closed hu (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)))
  · have hpv : p = a b := Finset.singleton_injective he
    rw [hpv, abeB K L J q7 hLK]
    exact (bQU b).image z (continuous_id.prodMk continuous_const).continuousOn
  · have hpa : p = a b := (Finset.mem_singleton.mp (he.symm ▸ Finset.mem_insert_self _ _)).symm
    obtain ⟨v, hv⟩ := (L b).nonempty_of_mem_faces hu
    have hpv : p = z v := (Finset.mem_singleton.mp
      (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem z hv))).symm
    exact (az b v (hpa.symm.trans hpv)).elim
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaUF
    {E ι κ : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (M W Z : ι → Set E) (L : κ → Set E) (ends : ι → Bool → κ)
    (G : ∀ i, Square ≃ₜ M i) (hG : ∀ i, (G i).f8)
    (e : ∀ k, I ≃ₜ L k)
    (kH : ∀ i b t, (G i (ag3 b t) : E) = e (ends i b) t)
    (hWsub : ∀ i, W i ⊆ M i) (eNI : ∀ i, Z i ⊆ M i)
    (hW : ∀ i p, (G i p : E) ∈ W i ↔ (p : ℝ × ℝ).2 = 0)
    (hZ : ∀ i p, (G i p : E) ∈ Z i ↔ (p : ℝ × ℝ).2 = 1)
    (kS : ∀ i k, i ≠ k → (M i ∩ M k).Nonempty →
      ∃ b c, ends i b = ends k c ∧ M i ∩ M k = L (ends i b)) :
    ∃ H : ((⋃ i, W i) ×ˢ I : Set (E × ℝ)) ≃ₜ (⋃ i, M i), H.f8 ∧
      (∀ (x : E) (hx : x ∈ ⋃ i, W i),
        (H ⟨(x,0),hx,le_rfl,zero_le_one⟩ : E) = x) ∧
      (∀ i p, (H p : E) ∈ M i ↔ (p : E × ℝ).1 ∈ W i) ∧
      (∀ p, (H p : E) ∈ (⋃ i, W i) ↔ (p : E × ℝ).2 = 0) ∧
      (∀ p, (H p : E) ∈ (⋃ i, Z i) ↔ (p : E × ℝ).2 = 1) ∧
      ∀ (j : ι) (u t : I),
        (H ⟨((G j ⟨(u,0),u.property,le_rfl,zero_le_one⟩ : E),t),
          mem_iUnion.mpr ⟨j,(hW j _).mpr rfl⟩,t.property⟩ : E) =
          G j ⟨(u,t),u.property,t.property⟩ := by
  classical
  obtain ⟨A,hA⟩ := aaTS M L ends G e kH kS
  have hover (i k : ι) (hik : i ≠ k) (hne : (M i ∩ M k).Nonempty) :
      ∃ d : I ≃ₜ (M i ∩ M k : Set E), ∀ t, A (d t) = (t : ℝ) := by
    obtain ⟨b,c,_,nZ⟩ := kS i k hik hne
    let d := (e (ends i b)).trans (Homeomorph.setCongr nZ.symm)
    refine ⟨d,?_⟩
    intro t
    change A (e (ends i b) t) = (t : ℝ)
    rw [←kH,hA]
    rfl
  have fq (i k : ι) (hik : i ≠ k) (p : Square) (hp : (G i p : E) ∈ M k) :
      (p : ℝ × ℝ).1 = 0 ∨ (p : ℝ × ℝ).1 = 1 := by
    obtain ⟨b,c,_,nZ⟩ := kS i k hik ⟨G i p,(G i p).property,hp⟩
    have hl := nZ.subset ⟨(G i p).property,hp⟩
    cases b
    · exact Or.inl ((kgg (G i) (e (ends i false)) 0
        (kH i false) p).mp hl)
    · exact Or.inr ((kgg (G i) (e (ends i true)) 1
        (kH i true) p).mp hl)
  have oW (B : ι → Set E) (z : ℝ) (hBsub : ∀ i, B i ⊆ M i)
      (hB : ∀ i p, (G i p : E) ∈ B i ↔ (p : ℝ × ℝ).2 = z) :
      (⋃ i, B i) = (⋃ i, M i) ∩ {x | A x = z} := by
    have hl (i : ι) (x : E) (hx : x ∈ M i) : x ∈ B i ↔ A x = z := by
      have hh := hB i ((G i).symm ⟨x,hx⟩)
      rw [←hA i ((G i).symm ⟨x,hx⟩)] at hh
      simpa only [(G i).apply_symm_apply] using hh
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨i,hBsub i hi⟩,(hl i x (hBsub i hi)).mp hi⟩
    · rintro ⟨hx,hz⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,(hl i x hi).mpr hz⟩
  have acR := oW W 0 hWsub hW
  have htop := oW Z 1 eNI hZ
  obtain ⟨H,hH,hHA,hHb,hHm,oA⟩ :=
    aaUM M A G hG hA hover fq
  have hsource : (((⋃ i, M i) ∩ {x | A x = 0}) ×ˢ I : Set (E × ℝ)) = (⋃ i, W i) ×ˢ I := by
    rw [acR]
  let J := (Homeomorph.setCongr hsource.symm).trans H
  refine ⟨J,hH.setCongr hsource rfl,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact hHb x (acR.subset hx)
  · intro i p
    have hz : A (p : E × ℝ).1 = 0 := (acR.subset p.property.1).2
    change (H _ : E) ∈ M i ↔ _
    rw [hHm]
    constructor
    · intro hp
      have hh := hW i ((G i).symm ⟨(p : E × ℝ).1,hp⟩)
      rw [←hA i ((G i).symm ⟨(p : E × ℝ).1,hp⟩)] at hh
      simpa only [(G i).apply_symm_apply,hz,iff_true] using hh
    · intro hp
      exact hWsub i hp
  · intro p
    have hh := Set.ext_iff.mp acR (J p : E)
    simp only [mem_inter_iff,mem_ofPred_eq,(J p).property,true_and] at hh
    exact hh.trans ((congrArg (fun t : ℝ => t = 0)
      (hHA ((Homeomorph.setCongr hsource.symm) p))).to_iff)
  · intro p
    have hh := Set.ext_iff.mp htop (J p : E)
    simp only [mem_inter_iff,mem_ofPred_eq,(J p).property,true_and] at hh
    exact hh.trans ((congrArg (fun t : ℝ => t = 1)
      (hHA ((Homeomorph.setCongr hsource.symm) p))).to_iff)
  · intro j u t
    exact oA j ⟨((G j ⟨(u,0),u.property,le_rfl,zero_le_one⟩ : E),t),
      ⟨(G j _).property,hA j _⟩,t.property⟩ u rfl
end PoincareMT.aY.aeQ
end
section
open Set
namespace Geometry
variable {E F X : Type*} [Qd X]
  {L : Set E} {K : Set F} {R : Set X}
  {Q : E → F} {c : E × ℝ → X} {d : F × ℝ → X}
theorem rtH (hR : IsClosed R)
    (hQ : MapsTo Q L K)
    (hcR : MapsTo c (L ×ˢ Icc (0 : ℝ) 1) R)
    (hdT : MapsTo d (K ×ˢ Icc (0 : ℝ) 1) (interior R)ᶜ)
    (bJs : ∀ z ∈ L ×ˢ Icc (0 : ℝ) 1, c z ∈ frontier R ↔ z.2 = 0)
    (egm : ∀ z ∈ K ×ˢ Icc (0 : ℝ) 1, d z ∈ frontier R ↔ z.2 = 0)
    (z : E × ℝ) (hz : z ∈ L ×ˢ Icc (-1 : ℝ) 1) :
    (cjt Q c d z ∈ frontier R ↔ z.2 = 0) ∧
      (cjt Q c d z ∈ R ↔ 0 ≤ z.2) ∧
      (cjt Q c d z ∈ (interior R)ᶜ ↔ z.2 ≤ 0) := by
  by_cases ht : 0 ≤ z.2
  · rw [e5d Q c d ht]
    have hzp : z ∈ L ×ˢ Icc (0 : ℝ) 1 := ⟨hz.1, ht, hz.2.2⟩
    refine ⟨bJs z hzp, ⟨fun _ => ht, fun _ => hcR hzp⟩, ?_⟩
    constructor
    · intro aec
      have hf : c z ∈ frontier R := by
        rw [hR.frontier_eq]
        exact ⟨hcR hzp, aec⟩
      exact ((bJs z hzp).mp hf).le
    · intro hle
      have hf := (bJs z hzp).mpr (le_antisymm hle ht)
      rw [hR.frontier_eq] at hf
      exact hf.2
  · simp only [cjt, if_neg ht]
    have htime : z.2 < 0 := lt_of_not_ge ht
    have hwn : (Q z.1, -z.2) ∈ K ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hQ hz.1, by linarith, by linarith [hz.2.1]⟩
    have rtI : d (Q z.1, -z.2) ∉ frontier R := by
      intro hf
      have hzero := (egm (Q z.1, -z.2) hwn).mp hf
      dsimp at hzero
      linarith
    have ab9S : d (Q z.1, -z.2) ∉ R := by
      intro hr
      apply rtI
      rw [hR.frontier_eq]
      exact ⟨hr, hdT hwn⟩
    refine ⟨⟨fun hf => False.elim (rtI hf), ?_⟩,
      ⟨fun hr => False.elim (ab9S hr), fun hle => False.elim (ht hle)⟩,
      ⟨fun _ => htime.le, fun _ => hdT hwn⟩⟩
    intro hzero
    exact False.elim (ht (hzero ▸ le_rfl))
theorem ab9T (hR : IsClosed R)
    (hQ : MapsTo Q L K) (hQi : InjOn Q L)
    (hci : InjOn c (L ×ˢ Icc (0 : ℝ) 1))
    (hdi : InjOn d (K ×ˢ Icc (0 : ℝ) 1))
    (hcR : MapsTo c (L ×ˢ Icc (0 : ℝ) 1) R)
    (hdT : MapsTo d (K ×ˢ Icc (0 : ℝ) 1) (interior R)ᶜ)
    (bJs : ∀ z ∈ L ×ˢ Icc (0 : ℝ) 1, c z ∈ frontier R ↔ z.2 = 0)
    (egm : ∀ z ∈ K ×ˢ Icc (0 : ℝ) 1, d z ∈ frontier R ↔ z.2 = 0) :
    InjOn (cjt Q c d) (L ×ˢ Icc (-1 : ℝ) 1) := by
  have kH (z : E × ℝ) (hz : z ∈ L ×ˢ Icc (-1 : ℝ) 1) :=
    (rtH hR hQ hcR hdT bJs egm z hz).2.1
  intro z hz w hw hzw
  by_cases hz0 : 0 ≤ z.2
  · have hw0 : 0 ≤ w.2 := (kH w hw).mp (hzw ▸ (kH z hz).mpr hz0)
    rw [e5d Q c d hz0, e5d Q c d hw0] at hzw
    exact hci ⟨hz.1, hz0, hz.2.2⟩ ⟨hw.1, hw0, hw.2.2⟩ hzw
  · have hw0 : ¬0 ≤ w.2 := by
      intro hw0
      apply hz0
      exact (kH z hz).mp (hzw.symm ▸ (kH w hw).mpr hw0)
    simp only [cjt, if_neg hz0, if_neg hw0] at hzw
    have gcS : (Q z.1, -z.2) ∈ K ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hQ hz.1, by linarith [lt_of_not_ge hz0], by linarith [hz.2.1]⟩
    have gcT : (Q w.1, -w.2) ∈ K ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hQ hw.1, by linarith [lt_of_not_ge hw0], by linarith [hw.2.1]⟩
    have heq : (Q z.1, -z.2) = (Q w.1, -w.2) := hdi gcS gcT hzw
    have hbase : Q z.1 = Q w.1 := congrArg Prod.fst heq
    have htime : -z.2 = -w.2 := congrArg Prod.snd heq
    exact Prod.ext (hQi hz.1 hw.1 hbase) (neg_injective htime)
end Geometry
end
section
open Set
namespace Geometry
variable {E F X : Type*} {L : Set E} {K : Set F}
  {Q : E → F} {c : E × ℝ → X} {d : F × ℝ → X}
theorem ab9y (hQ : Q '' L = K)
    (hzero : ∀ x ∈ L, c (x, 0) = d (Q x, 0)) {eps : ℝ} (oQ : 0 < eps) :
    cjt Q c d '' (L ×ˢ Ioo (-eps) eps) =
      c '' (L ×ˢ Ico 0 eps) ∪ d '' (K ×ˢ Ico 0 eps) := by
  apply Subset.antisymm
  · rintro y ⟨z, hz, rfl⟩
    by_cases ht : 0 ≤ z.2
    · exact Or.inl ⟨z, ⟨hz.1, ht, hz.2.2⟩,
        (e5d Q c d ht).symm⟩
    · refine Or.inr ⟨(Q z.1, -z.2), ?_, ?_⟩
      · exact ⟨hQ.subset ⟨z.1, hz.1, rfl⟩,
          by linarith [lt_of_not_ge ht], by linarith [hz.2.1]⟩
      · simp only [cjt, if_neg ht]
  · rintro y (hy | hy)
    · rcases hy with ⟨z, hz, hzy⟩
      refine ⟨z, ⟨hz.1, ?_, hz.2.2⟩, (e5d Q c d hz.2.1).trans hzy⟩
      linarith [hz.2.1]
    · rcases hy with ⟨w, hw, hwy⟩
      obtain ⟨x, hx, hQx⟩ := hQ.symm.subset hw.1
      have hval : cjt Q c d (x, -w.2) = d w := by
        rw [rtA Q c d hzero hx (by dsimp; linarith [hw.2.1])]
        simp only [neg_neg, hQx, Prod.mk.eta]
      refine ⟨(x, -w.2), ⟨hx, ?_, ?_⟩, hval.trans hwy⟩
      · linarith [hw.2.2]
      · linarith [hw.2.1]
theorem ab9z {U : Set X} {eps : ℝ}
    (hQ : MapsTo Q L K)
    (hc : MapsTo c (L ×ˢ Icc (0 : ℝ) eps) U)
    (hd : MapsTo d (K ×ˢ Icc (0 : ℝ) eps) U) :
    MapsTo (cjt Q c d) (L ×ˢ Icc (-eps) eps) U := by
  intro z hz
  by_cases ht : 0 ≤ z.2
  · rw [e5d Q c d ht]
    exact hc ⟨hz.1, ht, hz.2.2⟩
  · simp only [cjt, if_neg ht]
    exact hd ⟨hQ hz.1, by linarith [lt_of_not_ge ht], by linarith [hz.2.1]⟩
variable [Qd E] [Qd X] {R : Set X}
theorem ab9A
    (hR : IsClosed R) (HB : L ≃ₜ frontier R)
    (hc0 : ∀ x : L, c ((x : E), 0) = HB x)
    (hQ : Q '' L = K) (hzero : ∀ x ∈ L, c (x, 0) = d (Q x, 0))
    (hcR : MapsTo c (L ×ˢ Icc (0 : ℝ) 1) R)
    (hdT : MapsTo d (K ×ˢ Icc (0 : ℝ) 1) (interior R)ᶜ)
    {eps : ℝ} (oQ : 0 < eps) (cHe : eps ≤ 1)
    (bHx : IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (L ×ˢ Ico 0 eps))))
    (fIm : IsOpen ((Subtype.val : ((interior R)ᶜ : Set X) → X) ⁻¹'
      (d '' (K ×ˢ Ico 0 eps)))) :
    IsOpen (cjt Q c d '' (L ×ˢ Ioo (-eps) eps)) := by
  rw [ab9y hQ hzero oQ]
  have hbase (y : X) (hy : y ∈ frontier R) :
      y ∈ c '' (L ×ˢ Ico 0 eps) ∩ d '' (K ×ˢ Ico 0 eps) := by
    let x : L := HB.symm ⟨y, hy⟩
    have hvalue : c ((x : E), 0) = y :=
      (hc0 x).trans (congrArg Subtype.val (HB.apply_symm_apply ⟨y, hy⟩))
    exact ⟨⟨((x : E), 0), ⟨x.property, le_rfl, oQ⟩, hvalue⟩,
      ⟨(Q x, 0), ⟨hQ.subset ⟨x, x.property, rfl⟩, le_rfl, oQ⟩,
        (hzero x x.property).symm.trans hvalue⟩⟩
  apply ab9B hR isOpen_interior.isClosed_compl
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ R
    · exact Or.inl hx
    · exact Or.inr (fun h => hx (interior_subset h))
  · rintro y ⟨z, hz, rfl⟩
    exact hcR ⟨hz.1, hz.2.1, hz.2.2.le.trans cHe⟩
  · rintro y ⟨z, hz, rfl⟩
    exact hdT ⟨hz.1, hz.2.1, hz.2.2.le.trans cHe⟩
  · intro y hy
    apply hbase y
    rw [hR.frontier_eq]
    exact hy
  · exact bHx
  · exact fIm
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
local notation "V2" => (Fin 2 → ℝ)
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
omit [FiniteDimensional ℝ E] in
theorem ab7C
    (K B : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hBK : B ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ B.vertices) → s ∈ B.faces)
    (ac6 : ∀ p ∈ K.vertices, ∃ (a : E → V2) (V : Set V2),
      (K.jZ p).n9 a ∧ InjOn a (K.jZ p).space ∧
      IsOpen V ∧ a p ∈ V ∧
      ((V ⊆ a '' (K.jZ p).space ∧ Disjoint (K.jZ p).space B.space) ∨
        ∃ (ell : V2 →ᴬ[ℝ] ℝ) (v : V2), ell.contLinear v = 1 ∧
          V ∩ {z | 0 ≤ ell z} ⊆ a '' (K.jZ p).space ∧
          a '' (K.jZ p).space ⊆ {z | 0 ≤ ell z} ∧
          ∀ x ∈ (K.jZ p).space, x ∈ B.space ↔ ell (a x) = 0)) :
    ∀ p ∈ B.vertices, ∃ (b : E → ℝ),
      (B.jZ p).n9 b ∧ InjOn b (B.jZ p).space ∧
      b p ∈ interior (b '' (B.jZ p).space) := by
  classical
  intro p hpB
  have hpK : p ∈ K.vertices := hBK hpB
  have a7e : {p} ∈ K.faces := hpK
  have aJo : p ∈ (K.jZ p).space :=
    (K.jZ p).subset_space
      (show {p} ∈ (K.jZ p).faces from ⟨a7e, by simpa using a7e⟩)
      (Finset.mem_singleton_self p)
  have ab8 := K.f6a B hK hBK kL hpB
  have hsub : (B.jZ p).space ⊆ (K.jZ p).space := by
    rw [ab8]
    exact inter_subset_left
  have ab7D : (B.jZ p).space ⊆ B.space := by
    rw [ab8]
    exact inter_subset_right
  obtain ⟨a, V, hf, hinj, hV, hpV, hcase⟩ := ac6 p hpK
  rcases hcase with ⟨_, hdis⟩ | ⟨ell, v, hv, amm, _, hmark⟩
  · exact False.elim (disjoint_left.mp hdis aJo (B.vertices_subset_space hpB))
  · have hell : ell.toAffineMap.linear ≠ 0 := by
      intro h
      have he : ell.toAffineMap.linear v = 1 := hv
      rw [h, LinearMap.zero_apply] at he
      exact zero_ne_one he
    obtain ⟨l, r, hrl, hlr, hlzero⟩ := ell.toAffineMap.ccX
      (F := ℝ) hell (by simp)
    have hzero (x : E) (hx : x ∈ (B.jZ p).space) : ell (a x) = 0 :=
      (hmark x (hsub hx)).mp (ab7D hx)
    have hpzero : ell (a p) = 0 := (hmark p aJo).mp (B.vertices_subset_space hpB)
    have hfB : (B.jZ p).n9 a :=
      fun s hs => hf s ⟨hBK hs.1, hBK hs.2⟩
    refine ⟨r ∘ a, hfB.postcomp r, ?_, ?_⟩
    · intro x hx y hy hxy
      apply hinj (hsub hx) (hsub hy)
      have h := congrArg l hxy
      exact (hlr (hzero x hx)).symm.trans (h.trans (hlr (hzero y hy)))
    · have iJ : l ⁻¹' V ⊆ (r ∘ a) '' (B.jZ p).space := by
        intro t ht
        obtain ⟨x, hx, hax⟩ := amm ⟨ht, (show ell (l t) = 0 from hlzero t).ge⟩
        have hxB : x ∈ B.space := (hmark x hx).mpr (by rw [hax]; exact hlzero t)
        refine ⟨x, ab8.symm.subset ⟨hx, hxB⟩, ?_⟩
        change r (a x) = t
        rw [hax, hrl]
      apply interior_maximal iJ (hV.preimage l.continuous)
      change l (r (a p)) ∈ V
      rw [hlr hpzero]
      exact hpV
theorem qWa
    (K B : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hBK : B ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ B.vertices) → s ∈ B.faces)
    (ac6 : ∀ p ∈ K.vertices, ∃ (a : E → V2) (V : Set V2),
      (K.jZ p).n9 a ∧ InjOn a (K.jZ p).space ∧
      IsOpen V ∧ a p ∈ V ∧
      ((V ⊆ a '' (K.jZ p).space ∧ Disjoint (K.jZ p).space B.space) ∨
        ∃ (ell : V2 →ᴬ[ℝ] ℝ) (v : V2), ell.contLinear v = 1 ∧
          V ∩ {z | 0 ≤ ell z} ⊆ a '' (K.jZ p).space ∧
          a '' (K.jZ p).space ⊆ {z | 0 ≤ ell z} ∧
          ∀ x ∈ (K.jZ p).space, x ∈ B.space ↔ ell (a x) = 0)) :
    asa B.space :=
  B.ab7x (hK.subset hBK)
    (K.ab7C B hK hBK kL ac6)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
theorem m7S
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X V3) {R : Set X}
    (he : j3 e R) (hR : IsCompact R)
    (p : ℝ) [Fact (0 < p)] (q : C(R, AddCircle p))
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), ∀ x : R, q x = (theta : AddCircle p) →
      ∃ (d : ℝ) (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (T : OpenPartialHomeomorph X V3),
        (d : AddCircle p) = (theta : AddCircle p) ∧ ell.contLinear v = 1 ∧
        (x : X) ∈ T.source ∧ ell (T x) = 0 ∧
        (∀ i, (e i).symm.trans T ∈ jz V3) ∧
        ∀ y : R, (y : X) ∈ T.source → q y = ((ell (T y) + d : ℝ) : AddCircle p))
    (bVF : ∀ theta ∈ ({a, b} : Set ℝ), ∀ x : R,
      (x : X) ∈ frontier R → q x = (theta : AddCircle p) →
      ∃ (d : ℝ) (psi ell : V3 →ᴬ[ℝ] ℝ) (u v : V3) (T : OpenPartialHomeomorph X V3),
        (d : AddCircle p) = (theta : AddCircle p) ∧ psi.contLinear u = 1 ∧
        ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
        (x : X) ∈ T.source ∧ ell (T x) = 0 ∧ psi (T x) = 0 ∧
        (∀ i, (e i).symm.trans T ∈ jz V3) ∧
        (∀ y ∈ T.source, y ∈ R ↔ 0 ≤ psi (T y)) ∧
        (∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0) ∧
        ∀ y : R, (y : X) ∈ T.source → q y = ((ell (T y) + d : ℝ) : AddCircle p)) :
    let N : Set X := Subtype.val '' (q ⁻¹' AddCircle.nV p a b)
    j3 e N ∧ frontier N = (N ∩ frontier R) ∪
      Subtype.val '' (q ⁻¹' {(a : AddCircle p), (b : AddCircle p)}) := by
  classical
  let q' : C(R, AddCircle p) := ⟨fun x => q x - (c : AddCircle p),
    q.continuous.sub continuous_const⟩
  have zW (x : R) (t : ℝ) : q' x = ((t - c : ℝ) : AddCircle p) ↔
      q x = (t : AddCircle p) := by
    change q x - (c : AddCircle p) = ((t - c : ℝ) : AddCircle p) ↔ _
    rw [AddCircle.coe_sub, sub_left_inj]
  have gXF (x : R) (t : ℝ) : q' x = (t : AddCircle p) ↔
      q x = ((t + c : ℝ) : AddCircle p) := by
    simpa only [add_sub_cancel_right] using zW x (t + c)
  have lX (t : ℝ) (ht : t ∈ ({a - c, b - c} : Set ℝ)) :
      t + c ∈ ({a, b} : Set ℝ) := by
    rcases ht with rfl | rfl <;> simp
  have afn : q' ⁻¹' AddCircle.nV p (a - c) (b - c) =
      q ⁻¹' AddCircle.nV p a b := by
    ext x
    constructor
    · rintro ⟨t, ht, htx⟩
      exact ⟨t + c, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        ((gXF x t).mp htx.symm).symm⟩
    · rintro ⟨t, ht, htx⟩
      exact ⟨t - c, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        ((zW x t).mpr htx.symm).symm⟩
  have j6 : q' ⁻¹' {((a - c : ℝ) : AddCircle p), ((b - c : ℝ) : AddCircle p)} =
      q ⁻¹' {(a : AddCircle p), (b : AddCircle p)} := by
    ext x
    simp only [mem_preimage, mem_insert_iff, mem_singleton_iff, zW]
  have h := koY e he hR p q'
    (by linarith : 0 < a - c) (by linarith : a - c < b - c)
    (by linarith : b - c < p) ?_ ?_
  · simpa only [afn, j6] using h
  · intro theta ht x hx
    obtain ⟨d, ell, v, T, hd, hv, hxT, hz, hT, hq⟩ :=
      hreg (theta + c) (lX theta ht) x ((gXF x theta).mp hx)
    refine ⟨d - c, ell, v, T, ?_, hv, hxT, hz, hT, ?_⟩
    · rw [AddCircle.coe_sub, hd, AddCircle.coe_add, add_sub_cancel_right]
    · intro y hy
      change q y - (c : AddCircle p) = _
      rw [hq y hy, ← AddCircle.coe_sub]
      congr 1
      ring
  · intro theta ht x hxB hx
    obtain ⟨d, psi, ell, u, v, T, hd, hpu, hlv, hpv, hxT, hlx, hpx,
        hT, hTR, hTB, hq⟩ :=
      bVF (theta + c) (lX theta ht) x hxB ((gXF x theta).mp hx)
    refine ⟨d - c, psi, ell, u, v, T, ?_, hpu, hlv, hpv, hxT, hlx, hpx,
      hT, hTR, hTB, ?_⟩
    · rw [AddCircle.coe_sub, hd, AddCircle.coe_add, add_sub_cancel_right]
    · intro y hy
      change q y - (c : AddCircle p) = _
      rw [hq y hy, ← AddCircle.coe_sub]
      congr 1
      ring
end PoincareMT.aY.acr
end
section
open Set
namespace Geometry
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem eiN.f7n
    {h : Qb E E} {g : Qb F F}
    {x : E} {A : E →ᴬ[ℝ] E} (hA : eiN h x A)
    (L : E ≃ᴬ[ℝ] F) (hsource : MapsTo L h.source g.source)
    (heq : ∀ y ∈ h.source, g (L y) = L (h y)) :
    eiN g (L x)
      (L.toContinuousAffineMap.comp (A.comp L.symm.toContinuousAffineMap)) := by
  classical
  obtain ⟨K, hK, hxK, hKs, hf, t, ht, htc, hxt, htA⟩ := hA
  let hL : K.n9 (L : E → F) := K.wY L.toContinuousAffineMap
  let J := hL.afc L.injective.injOn
  have hJs : J.space = L '' K.space := hL.akX _
  have hxJ : L x ∈ interior J.space := by
    rw [hJs, show L '' K.space = L.toHomeomorph '' K.space from rfl,
      ← L.toHomeomorph.image_interior]
    exact mem_image_of_mem _ hxK
  have fOi : J.space ⊆ g.source := by
    rw [hJs]
    rintro _ ⟨y, hy, rfl⟩
    exact hsource (hKs hy)
  have hgf : J.n9 g := by
    have hc := (hL.fuV hf L.injective.injOn
      (fun _ _ => L.symm_apply_apply _)).postcomp L.toContinuousAffineMap
    apply hc.congr
    rw [hJs]
    rintro _ ⟨y, hy, rfl⟩
    change L (h (L.symm (L y))) = g (L y)
    rw [L.symm_apply_apply]
    exact (heq y (hKs hy)).symm
  have aJQ : convexHull ℝ ((t.image L : Finset F) : Set F) =
      L '' convexHull ℝ (t : Set E) := by
    rw [Finset.coe_image]
    exact (L.toAffineEquiv.toAffineMap.image_convexHull _).symm
  refine ⟨J, hL.apx _ hK, hxJ, fOi, hgf, t.image L, ?_, ?_, ?_, ?_⟩
  · change t.image L ∈ (hL.afc L.injective.injOn).faces
    rw [hL.aq0]
    exact ⟨t, ht, rfl⟩
  · rw [Finset.card_image_iff.mpr L.injective.injOn, htc,
      L.toAffineEquiv.linear.finrank_eq]
  · rw [aJQ]
    exact mem_image_of_mem _ hxt
  · rw [aJQ]
    rintro _ ⟨y, hy, rfl⟩
    change g (L y) = L (A (L.symm (L y)))
    rw [L.symm_apply_apply, heq y (hKs (K.convexHull_subset_space ht hy)), htA hy]
theorem abYt
    (h : Qb E E) (g : Qb F F)
    (hh : h ∈ jz E) (hg : g ∈ jz F)
    (L : E ≃ᴬ[ℝ] F) (hsource : MapsTo L h.source g.source)
    (heq : ∀ y ∈ h.source, g (L y) = L (h y)) (x : h.source) :
    aIV g hg ⟨L x, hsource x.property⟩ = aIV h hh x := by
  obtain ⟨A, hA⟩ := eDZ h hh x.property
  rw [e3O g hg _ (hA.f7n L hsource heq),
    e3O h hh x hA]
  congr 1
  exact LinearMap.det_conj A.toAffineMap.linear L.toAffineEquiv.linear
variable {X ι : Type*} [Qd X]
theorem gcZ
    (q : ι → Qb X E)
    (hq : ∀ i j, (q i).symm.trans (q j) ∈ jz E)
    (L : E ≃ᴬ[ℝ] F) :
    ∀ i j, ((q i).transHomeomorph L.toHomeomorph).symm.trans
      ((q j).transHomeomorph L.toHomeomorph) ∈ jz F := by
  intro i j
  apply OpenPartialHomeomorph.iYS
    id Function.injective_id (q i) (q j) (hq i j) L L
  · intro y hy
    exact ⟨hy, rfl⟩
  · intro x hx
    exact ⟨x, hx, rfl, rfl⟩
theorem iZ0
    (q : ι → Qb X E)
    (hq : ∀ i j, (q i).symm.trans (q j) ∈ jz E)
    (L : E ≃ᴬ[ℝ] F) (i j : ι)
    (x : ((q i).source ∩ (q j).source : Set X)) :
    a8o (fun k => (q k).transHomeomorph L.toHomeomorph)
      (gcZ q hq L) i j x =
        a8o q hq i j x := by
  let h := (q i).symm.trans (q j)
  let g := ((q i).transHomeomorph L.toHomeomorph).symm.trans
    ((q j).transHomeomorph L.toHomeomorph)
  have hsource : MapsTo L h.source g.source := by
    intro y hy
    change L.symm (L y) ∈ (q i).target ∧
      (q i).symm (L.symm (L y)) ∈ (q j).source
    rw [L.symm_apply_apply]
    exact hy
  have heq (y : E) (_hy : y ∈ h.source) : g (L y) = L (h y) := by
    change L (q j ((q i).symm (L.symm (L y)))) = L (q j ((q i).symm y))
    rw [L.symm_apply_apply]
  have hx : q i x ∈ h.source := by
    refine ⟨(q i).map_source x.property.1, ?_⟩
    change (q i).symm (q i x) ∈ (q j).source
    rw [(q i).left_inv x.property.1]
    exact x.property.2
  exact abYt h g (hq i j)
    (gcZ q hq L i j) L hsource heq ⟨q i x, hx⟩
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qd X] [T2Space X] [LocallyCompactSpace X]
  {e : ι → Qb X V3} {R : Set X}
private theorem i0b {h : V3 → ℝ} {U : Set V3}
    (hh : k7 h U) (c : ℝ) :
    k7 (fun x => c * h x) U := by
  simpa only [preimage_univ, inter_univ, ContinuousAffineMap.coe_smul,
    ContinuousAffineMap.coe_id, Function.comp_def, Pi.smul_apply, id_eq, smul_eq_mul] using
    (adV (c • ContinuousAffineMap.id ℝ ℝ)
      isOpen_univ).comp hh
private theorem du8 {h : V3 → ℝ} {U : Set V3}
    (hh : k7 h U) :
    k7 (fun x => -h x) U := by
  simpa only [neg_one_mul] using i0b hh (-1)
private theorem i0c {f g : V3 → ℝ} {U : Set V3}
    (hf : k7 f U) (hg : k7 g U) :
    k7 (fun x => Min.min (f x) (g x)) U := by
  exact (du8 ((du8 hf).max (du8 hg))).congr
    (fun x _ => by
      change -Max.max (-f x) (-g x) = Min.min (f x) (g x)
      rcases le_total (f x) (g x) with h | h
      · rw [max_eq_left (neg_le_neg h), min_eq_left h, neg_neg]
      · rw [max_eq_right (neg_le_neg h), min_eq_right h, neg_neg])
theorem j3.abZX (he : j3 e R) (hR : Qh R)
    {f old : X → ℝ} (hfc : Qi f) (hoc : Qi old)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (ho : ∀ i, k7 (old ∘ (e i).symm) (e i).target)
    (hpos : ∀ x ∈ R, 0 < old x ↔ 0 < f x)
    (hzero : ∀ x ∈ R, old x = 0 ↔ f x = 0) :
    ∃ g : X → ℝ, Qi g ∧
      (∀ i, k7 (g ∘ (e i).symm) (e i).target) ∧
      EqOn g old R ∧ ∀ x, (0 < g x ↔ 0 < f x) ∧
        (g x = 0 ↔ f x = 0) ∧ (g x < 0 ↔ f x < 0) := by
  have rpF (i : ι) : k7
      ((fun x => |f x|) ∘ (e i).symm) (e i).target :=
    ((hf i).max (du8 (hf i))).congr (fun _ _ => abs_eq_max_neg.symm)
  have rpG (i : ι) : k7
      ((fun x => |old x|) ∘ (e i).symm) (e i).target :=
    ((ho i).max (du8 (ho i))).congr (fun _ _ => abs_eq_max_neg.symm)
  obtain ⟨C, hC, hCf⟩ := he.gc9 hR rpF rpG
    (fun x _ => abs_nonneg (old x))
    (fun x hx hz => by rw [(hzero x hx).mp (abs_eq_zero.mp hz), abs_zero])
  obtain ⟨D, hD, hDo⟩ := he.gc9 hR rpG rpF
    (fun x _ => abs_nonneg (f x))
    (fun x hx hz => by rw [(hzero x hx).mpr (abs_eq_zero.mp hz), abs_zero])
  let a := C⁻¹
  have ha : 0 < a := inv_pos.mpr hC
  let lo := fun x => Min.min (a * f x) (D * f x)
  let hi := fun x => Max.max (a * f x) (D * f x)
  let g := fun x => Max.max (lo x) (Min.min (hi x) (old x))
  have hlh (x : X) : lo x ≤ hi x := (min_le_left _ _).trans (le_max_left _ _)
  have iyk (x : X) : lo x ≤ g x := le_max_left _ _
  have rpH (x : X) : g x ≤ hi x := max_le (hlh x) (min_le_left _ _)
  have jg (c : ℝ) : Qi (fun x => c * f x) := continuous_const.mul hfc
  refine ⟨g, ((jg a).min (jg D)).max (((jg a).max (jg D)).min hoc),
    fun i => (i0c (i0b (hf i) a) (i0b (hf i) D)).max
      (i0c ((i0b (hf i) a).max (i0b (hf i) D)) (ho i)),
    ?_, ?_⟩
  · intro x hx
    have cQ : a * |f x| ≤ |old x| := (inv_mul_le_iff₀ hC).mpr (hCf x hx)
    have abo := hDo x hx
    have hbounds : lo x ≤ old x ∧ old x ≤ hi x := by
      rcases lt_trichotomy (f x) 0 with hn | hz | hp
      · have hon : old x < 0 := by
          have hnp : ¬ 0 < old x := fun hp => (hpos x hx).mp hp |>.not_ge hn.le
          have hnz : old x ≠ 0 := fun hz => hn.ne ((hzero x hx).mp hz)
          exact lt_of_le_of_ne (le_of_not_gt hnp) hnz
        rw [abs_of_neg hn, abs_of_neg hon] at cQ abo
        exact ⟨(min_le_right _ _).trans (by nlinarith),
          (show old x ≤ a * f x by nlinarith).trans (le_max_left _ _)⟩
      · have abZY := (hzero x hx).mpr hz
        simp only [lo, hi, hz, abZY, mul_zero, min_self, max_self, le_refl, and_self]
      · rw [abs_of_pos hp, abs_of_pos ((hpos x hx).mpr hp)] at cQ abo
        exact ⟨(min_le_left _ _).trans cQ, abo.trans (le_max_right _ _)⟩
    change Max.max (lo x) (Min.min (hi x) (old x)) = old x
    rw [min_eq_right hbounds.2, max_eq_right hbounds.1]
  · intro x
    have agR : 0 < f x → 0 < g x := fun hp =>
      (lt_min (mul_pos ha hp) (mul_pos hD hp)).trans_le (iyk x)
    have bLj : f x < 0 → g x < 0 := fun hn =>
      (rpH x).trans_lt (max_lt (mul_neg_of_pos_of_neg ha hn) (mul_neg_of_pos_of_neg hD hn))
    have c2H : f x = 0 → g x = 0 := by
      intro hz
      have hl : lo x = 0 := by simp [lo, hz]
      have hh : hi x = 0 := by simp [hi, hz]
      exact le_antisymm (hh ▸ rpH x) (hl ▸ iyk x)
    rcases lt_trichotomy (f x) 0 with hn | hz | hp
    · have hgn := bLj hn
      exact ⟨iff_of_false (not_lt_of_ge hgn.le) (not_lt_of_ge hn.le),
        iff_of_false hgn.ne hn.ne, iff_of_true hgn hn⟩
    · rw [hz, c2H hz]
      simp
    · have hgp := agR hp
      exact ⟨iff_of_true hgp hp, iff_of_false hgp.ne' hp.ne',
        iff_of_false (not_lt_of_ge hgp.le) (not_lt_of_ge hp.le)⟩
theorem j3.kpy (he : j3 e R) (hR : Qh R)
    {f old : X → ℝ} (hfc : Qi f) (hoc : Qi old)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (ho : ∀ i, k7 (old ∘ (e i).symm) (e i).target)
    (hpos : ∀ x ∈ R, 0 < old x ↔ 0 < f x)
    (hzero : ∀ x ∈ R, old x = 0 ↔ f x = 0)
    {r : ℝ} (hr : 0 < r) (hbound : ∀ x ∈ R, |old x| ≤ r) :
    ∃ g : X → ℝ, Qi g ∧
      (∀ i, k7 (g ∘ (e i).symm) (e i).target) ∧
      EqOn g old R ∧ ∀ x, |g x| ≤ r ∧ (0 < g x ↔ 0 < f x) ∧
        (g x = 0 ↔ f x = 0) ∧ (g x < 0 ↔ f x < 0) := by
  obtain ⟨g, hgc, hg, heq, hs⟩ := he.abZX hR hfc hoc hf ho hpos hzero
  let G := fun x => Max.max (-r) (Min.min r (g x))
  have hc (c : ℝ) (i : ι) : k7 (fun _ : V3 => c) (e i).target :=
    adV (ContinuousAffineMap.const ℝ V3 c) (e i).open_target
  refine ⟨G, continuous_const.max (continuous_const.min hgc),
    fun i => (hc (-r) i).max (i0c (hc r i) (hg i)), ?_, ?_⟩
  · intro x hx
    have hb := abs_le.mp (hbound x hx)
    change Max.max (-r) (Min.min r (g x)) = old x
    rw [heq hx, min_eq_right hb.2, max_eq_right hb.1]
  · intro x
    have hl : -r ≤ G x := le_max_left _ _
    have hu : G x ≤ r := max_le (by linarith) (min_le_left _ _)
    have hp : 0 < G x ↔ 0 < g x := by
      change 0 < Max.max (-r) (Min.min r (g x)) ↔ 0 < g x
      simp only [lt_max_iff, lt_min_iff]
      constructor
      · rintro (h | ⟨_, h⟩)
        · linarith
        · exact h
      · exact fun h => Or.inr ⟨hr, h⟩
    have hn : G x < 0 ↔ g x < 0 := by
      change Max.max (-r) (Min.min r (g x)) < 0 ↔ g x < 0
      simp only [max_lt_iff, min_lt_iff]
      constructor
      · rintro ⟨_, h | h⟩
        · linarith
        · exact h
      · exact fun h => ⟨by linarith, Or.inr h⟩
    have hz : G x = 0 ↔ g x = 0 := by
      constructor
      · intro h
        apply le_antisymm <;> apply le_of_not_gt
        · intro hgp
          exact (hp.mpr hgp).ne' h
        · intro hgn
          exact (hn.mpr hgn).ne h
      · intro h
        simp only [G, h, min_eq_right hr.le, max_eq_right (by linarith : -r ≤ 0)]
    exact ⟨abs_le.mpr ⟨hl, hu⟩, hp.trans (hs x).1,
      hz.trans (hs x).2.1, hn.trans (hs x).2.2⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
private theorem acAk
    {F X ι J : Type*} [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [Finite J]
    (e : ι → Qb X F)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (K : J → SimplicialComplex ℝ P2) (hK : ∀ i, (K i).faces.Finite)
    {g : P2 → X} (hg : ∀ i, e5 e g (K i).space) :
    e5 e g (⋃ i, (K i).space) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  have hfinite (t : Finset J) : ∃ L : SimplicialComplex ℝ P2,
      L.faces.Finite ∧ L.space = ⋃ i ∈ t, (K i).space ∧ e5 e g L.space := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨L, hL, hLs, _⟩ := SimplicialComplex.bcW (E := P2)
        (fun i : Empty => nomatch i) (fun i => nomatch i)
      have hLe : L.space = ∅ := by simpa using hLs
      refine ⟨L, hL, by simp [hLe], ?_⟩
      rw [hLe]
      exact ⟨continuousOn_empty g, fun x => False.elim x.property⟩
    | @insert i t hi ih =>
      obtain ⟨L, hL, hLs, hgL⟩ := ih
      obtain ⟨N, hN, hNs⟩ := (K i).a8k L (hK i) hL
      refine ⟨N, hN, ?_, ?_⟩
      · simp only [hNs, hLs, Finset.mem_insert, iUnion_iUnion_eq_or_left]
      · rw [hNs]
        exact e5.cL6 he (K i) L (hK i) hL (hg i) hgL
  obtain ⟨L, _, hLs, hgL⟩ := hfinite Finset.univ
  simpa only [hLs, Finset.mem_univ, iUnion_true] using hgL
theorem acAl
    {F X ι J : Type*} [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [Finite J]
    (e : ι → Qb X F)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (K : J → SimplicialComplex ℝ P2)
    (c : J → P2 → P2) (hc : ∀ i, fF (c i) (K i).space)
    (hci : ∀ i, InjOn (c i) (K i).space)
    (f : J → P2 → X) (hf : ∀ i, e5 e (f i) (K i).space)
    (hagree : ∀ i j x, x ∈ (K i).space → ∀ y, y ∈ (K j).space →
      c i x = c j y → f i x = f j y) (x0 : X) :
    ∃ g : P2 → X,
      e5 e g (⋃ i, c i '' (K i).space) ∧
      (∀ i x, x ∈ (K i).space → g (c i x) = f i x) ∧
      g '' (⋃ i, c i '' (K i).space) = ⋃ i, f i '' (K i).space ∧
      ∀ U : Set X, (⋃ i, c i '' (K i).space) ∩ g ⁻¹' U =
        ⋃ i, c i '' ((K i).space ∩ (f i) ⁻¹' U) := by
  classical
  let g : P2 → X := fun z =>
    if h : ∃ p : Σ i, (K i).space, c p.1 p.2 = z then
      f (Classical.choose h).1 (Classical.choose h).2 else x0
  have aas (i : J) (x : P2) (hx : x ∈ (K i).space) : g (c i x) = f i x := by
    have hex : ∃ p : Σ j, (K j).space, c p.1 p.2 = c i x := ⟨⟨i, x, hx⟩, rfl⟩
    dsimp only [g]
    rw [dif_pos hex]
    exact hagree _ i _ (Classical.choose hex).2.property x hx (Classical.choose_spec hex)
  have hlocal (i : J) : ∃ L : SimplicialComplex ℝ P2,
      L.faces.Finite ∧ L.space = c i '' (K i).space ∧ e5 e g L.space := by
    obtain ⟨q, hq, hqv⟩ := (hc i).akI (hci i)
    obtain ⟨r, hr, hrv⟩ := hq.symm
    have hrn (x : (K i).space) : r (c i x) = x := by
      rw [← hqv]
      have h := hrv (q x)
      rw [q.symm_apply_apply] at h
      exact h.symm
    have hcopy := hr
    obtain ⟨L, hL, hLs, _⟩ := hcopy
    refine ⟨L, hL, hLs, ?_⟩
    have hm : MapsTo r L.space (K i).space := by
      intro z hz
      rw [← hrv ⟨z, hLs.subset hz⟩]
      exact (q.symm ⟨z, hLs.subset hz⟩).property
    have hrL : fF r L.space := hLs.symm ▸ hr
    apply ((hf i).afH L hL hrL hm).congr
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hLs.subset hz
    change f i (r (c i x)) = g (c i x)
    rw [hrn ⟨x, hx⟩, aas i x hx]
  choose L hL hLs hgL using hlocal
  refine ⟨g, ?_, aas, ?_, ?_⟩
  · simpa only [hLs] using acAk e he L hL hgL
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, y, hy, (aas i y hy).symm⟩
    · intro hz
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hz
      exact ⟨c i x, mem_iUnion.mpr ⟨i, x, hx, rfl⟩, aas i x hx⟩
  · intro U
    ext z
    constructor
    · rintro ⟨hz, hU⟩
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨i, x, ⟨hx, by simpa only [mem_preimage, aas i x hx] using hU⟩,
        rfl⟩
    · intro hz
      obtain ⟨i, x, ⟨hx, hU⟩, rfl⟩ := mem_iUnion.mp hz
      exact ⟨mem_iUnion.mpr ⟨i, x, hx, rfl⟩, by
        simpa only [mem_preimage, aas i x hx] using hU⟩
end PoincareMT.aY.dO
end
section
open Set Geometry Topology unitInterval
namespace PoincareMT.aY.dO.Annuli
local notation "I01" => Icc (0 : ℝ) 1
theorem mZA
    {V E X : Type*} [Qa V] [Qc ℝ V]
    [FiniteDimensional ℝ V] [Qa E] [Qc ℝ E]
    [Qd X] {f : V → X} {R : Set X}
    (C : Set X) (K : SimplicialComplex ℝ E) (H : C ≃ₜ K.space)
    (F : X → E) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {S : Set V} (a : I01 ≃ₜ S) (ha : a.f8)
    (hSC : MapsTo f S C) (hf : fF (F ∘ f) S)
    (hi : InjOn f S) (A B : SimplicialComplex ℝ E)
    (hA : A.space = (F ∘ f) '' S)
    (hB : ∀ z ∈ A.space, z ∈ B.space ↔ (g z : X) ∈ frontier R)
    (fq : ∀ u : I01, f (a u) ∈ frontier R ↔ u = 0 ∨ u = 1) :
    ∃ b : I01 ≃ₜ A.space, b.f8 ∧
      (∀ u : I01, (b u : E) = F (f (a u))) ∧
      (∀ u : I01, (g (b u) : X) = f (a u)) ∧
      A.space ∩ B.space = {(b 0 : E), (b 1 : E)} := by
  have hFi : InjOn (F ∘ f) S := by
    intro x hx y hy hxy
    apply hi hx hy
    have gaY : H ⟨f x, hSC hx⟩ = H ⟨f y, hSC hy⟩ := by
      apply Subtype.ext
      simpa only [hH, Function.comp_apply] using hxy
    exact congrArg Subtype.val (H.injective gaY)
  obtain ⟨q, hq, abR⟩ := hf.akI hFi
  let q' : S ≃ₜ A.space := q.trans (Homeomorph.setCongr hA.symm)
  have hq' : q'.f8 := by
    obtain ⟨t, ht, a2E⟩ := hq
    exact ⟨t, ht, a2E⟩
  let b : I01 ≃ₜ A.space := a.trans q'
  have atC (u : I01) : (b u : E) = F (f (a u)) := abR (a u)
  have hbK (u : I01) : (b u : E) ∈ K.space := by
    rw [atC, ← hH ⟨f (a u), hSC (a u).property⟩]
    exact (H ⟨f (a u), hSC (a u).property⟩).property
  have hgb (u : I01) : (g (b u) : X) = f (a u) := by
    have hh : (⟨(b u : E), hbK u⟩ : K.space) = H ⟨f (a u), hSC (a u).property⟩ :=
      Subtype.ext ((atC u).trans (hH ⟨f (a u), hSC (a u).property⟩).symm)
    rw [hg ⟨b u, hbK u⟩, hh, H.symm_apply_apply]
  refine ⟨b, ha.trans hq', atC, hgb, ?_⟩
  ext z
  constructor
  · rintro ⟨hzA, hzB⟩
    let u := b.symm ⟨z, hzA⟩
    have hu : (b u : E) = z := congrArg Subtype.val (b.apply_symm_apply ⟨z, hzA⟩)
    have huF : f (a u) ∈ frontier R := by
      rw [← hgb, hu]
      exact (hB z hzA).mp hzB
    rcases (fq u).mp huF with h0 | h1
    · exact Or.inl (hu.symm.trans (congrArg (fun v : I01 ↦ (b v : E)) h0))
    · exact Or.inr (hu.symm.trans (congrArg (fun v : I01 ↦ (b v : E)) h1))
  · rintro (rfl | rfl)
    · exact ⟨(b 0).property, (hB _ (b 0).property).mpr
        ((hgb 0).symm ▸ (fq 0).mpr (Or.inl rfl))⟩
    · exact ⟨(b 1).property, (hB _ (b 1).property).mpr
        ((hgb 1).symm ▸ (fq 1).mpr (Or.inr rfl))⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem rA6
    {S T W : Set P2} {a b : P2}
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T)) (hST : S ⊆ interior T)
    (hW : c8 ℝ W {a, b}) (hab : a ≠ b)
    (ha : a ∈ frontier T) (hb : b ∈ frontier T)
    (kZ : W \ {a, b} ⊆ interior T) (hWS : Disjoint W S) :
    ∃ D B U V : Set P2,
      c8 ℝ U {a, b} ∧ c8 ℝ V {a, b} ∧
      U ∪ V = frontier T ∧ U ∩ V = {a, b} ∧
      c8 P2 D (U ∪ W) ∧
      c8 P2 B (W ∪ V) ∧
      D ∪ B = T ∧ D ∩ B = W ∧
      D ∩ frontier T = U ∧ B ∩ frontier T = V ∧
      S ⊆ interior B ∧ Disjoint D S ∧ D ⊆ T \ S ∧
      ∀ K : Set P2, IsPreconnected K → K ⊆ T → Disjoint K W →
        (K ∩ S).Nonempty → Disjoint D K := by
  obtain ⟨U₀, V₀, hU₀, hV₀, nfP, nfQ⟩ := hT.b3g ha hb hab
  have a3J : W \ {a, b} ⊆ T \ frontier T := by
    rw [← hT.aYn rfl]
    exact kZ
  obtain ⟨D₀, B₀, hD₀, hB₀, a5N, duE, cww, rBb⟩ :=
    hT.ciP hU₀ hV₀ hW hab nfQ.subset nfP a3J
  have kH : S ⊆ D₀ ∨ S ⊆ B₀ :=
    bUP hS.isConnected.isPreconnected
      hD₀.isCompact.isClosed hB₀.isCompact.isClosed
      ((hST.trans interior_subset).trans a5N.symm.subset) duE hWS.symm
  have selected : ∃ D B U V : Set P2,
      c8 ℝ U {a, b} ∧ c8 ℝ V {a, b} ∧
      U ∪ V = frontier T ∧ U ∩ V = {a, b} ∧
      c8 P2 D (U ∪ W) ∧
      c8 P2 B (W ∪ V) ∧
      D ∪ B = T ∧ D ∩ B = W ∧
      D ∩ frontier T = U ∧ B ∩ frontier T = V ∧ S ⊆ B := by
    rcases kH with hSD | hSB
    · refine ⟨B₀, D₀, V₀, U₀, hV₀, hU₀, ?_, ?_, ?_, ?_, ?_, ?_,
        rBb, cww, hSD⟩
      · simpa only [union_comm] using nfP
      · simpa only [inter_comm] using nfQ
      · simpa only [union_comm] using hB₀
      · simpa only [union_comm] using hD₀
      · simpa only [union_comm] using a5N
      · simpa only [inter_comm] using duE
    · exact ⟨D₀, B₀, U₀, V₀, hU₀, hV₀, nfP, nfQ, hD₀, hB₀,
        a5N, duE, cww, rBb, hSB⟩
  obtain ⟨D, B, U, V, hU, hV, hUV, cpE, hD, hB, hcover, hinter,
    hDU, hBV, hSB⟩ := selected
  have e5v : S ⊆ interior B := by
    rw [hB.aYn rfl]
    intro x hx
    refine ⟨hSB hx, ?_⟩
    rintro (hxW | hxV)
    · exact disjoint_left.mp hWS hxW hx
    · exact (hBV.symm.subset hxV).2.2 (hST hx)
  have hDS : Disjoint D S := by
    refine disjoint_left.mpr ?_
    intro x hxD hxS
    exact disjoint_left.mp hWS (hinter.subset ⟨hxD, hSB hxS⟩) hxS
  refine ⟨D, B, U, V, hU, hV, hUV, cpE, hD, hB, hcover, hinter,
    hDU, hBV, e5v, hDS, ?_, ?_⟩
  · intro x hx
    exact ⟨hcover.subset (Or.inl hx), fun hxS ↦ disjoint_left.mp hDS hx hxS⟩
  · intro K hK hKT hKW nZ
    have hKB : K ⊆ B := by
      rcases bUP hK hD.isCompact.isClosed
          hB.isCompact.isClosed (hKT.trans hcover.symm.subset) hinter hKW with hKD | hKB
      · obtain ⟨x, hxK, hxS⟩ := nZ
        exact (disjoint_left.mp hDS (hKD hxK) hxS).elim
      · exact hKB
    exact disjoint_left.mpr fun x hxD hxK ↦
      disjoint_left.mp hKW hxK (hinter.subset ⟨hxD, hKB hxK⟩)
end PoincareMT.aY.dO.Annuli
end
section
open Set Topology
namespace PoincareMT.aY.dO.Annuli
theorem acu0
    {X κ : Type*} [Qd X] [Finite κ]
    {G N C : Set X} (pieces : κ → Set X)
    (hclosed : ∀ i, IsClosed (pieces i))
    (hdis : Pairwise (fun i j ↦ Disjoint (pieces i) (pieces j)))
    (hcover : ⋃ i, pieces i = G) (hconn : ∀ i, IsConnected (pieces i))
    (hN : IsClosed N) (hC : IsClosed C) (hGC : G ⊆ N ∪ C)
    (ajN : Disjoint G (N ∩ C)) (a3i : (G \ C).Nonempty) :
    Nat.card (ConnectedComponents (G ∩ C : Set X)) < Nat.card (ConnectedComponents G) := by
  let retained : Set κ := {i | pieces i ⊆ C}
  have hsub (i : κ) : pieces i ⊆ G := by
    rw [← hcover]
    exact subset_iUnion pieces i
  have oL (i : κ) : pieces i ⊆ N ∨ pieces i ⊆ C :=
    bUP (hconn i).isPreconnected hN hC
      ((hsub i).trans hGC) rfl (ajN.mono_left (hsub i))
  have e1P : ⋃ i : retained, pieces i.val = G ∩ C := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hsub i.val hi, i.property hi⟩
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hx.1)
      rcases oL i with hin | hout
      · exact (Set.disjoint_left.mp ajN hx.1 ⟨hin hi, hx.2⟩).elim
      · exact mem_iUnion.mpr ⟨⟨i, hout⟩, hi⟩
  have neL := krZ
    (fun i : retained ↦ pieces i.val) (fun i ↦ hclosed i.val)
    (fun i j hij ↦ hdis (fun h ↦ hij (Subtype.ext h))) e1P (fun i ↦ hconn i.val)
  rw [neL, krZ
    pieces hclosed hdis hcover hconn]
  have hstrict : retained ⊂ univ := by
    refine ⟨subset_univ _, ?_⟩
    intro h
    obtain ⟨x, hxG, hxC⟩ := a3i
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hxG)
    exact hxC (h (mem_univ i) hi)
  rw [Nat.card_coe_set_eq]
  simpa only [Set.ncard_univ] using Set.ncard_lt_ncard hstrict (ht := Set.toFinite _)
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry aoI
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem acpu
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {f g : P3 → X}
    (hf : e5 e f (cap 1)) (hg : e5 e g disk)
    (hfi : InjOn f (cap 1)) (hgi : InjOn g disk)
    (hagree : EqOn f g rim) (hinter : (f '' cap 1) ∩ (g '' disk) = f '' rim) :
    Nonempty (oG e ((f '' cap 1) ∪ (g '' disk))) := by
  have hcap := dtJ 1
  have aj9 := gbT
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨C, hC, hCs, _⟩, _⟩, _⟩ := dtJ 1
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨D, hD, hDs, _⟩, _⟩, _⟩ := gbT
  obtain ⟨k, hk, hkc, hkd⟩ := _root_.dO.bJ8 he C D hC hD
    (hCs.symm ▸ hf) (hDs.symm ▸ hg)
    (fun _ hx hy => hagree ((e4i one_ne_zero).subset
      ⟨hCs.subset hx, hDs.subset hy⟩))
  have i2x : EqOn k f (cap 1) := hCs ▸ hkc
  have by6 : EqOn k g disk := hDs ▸ hkd
  have aPp (x y : P3) (hx : x ∈ cap 1) (hy : y ∈ disk)
      (hxy : f x = g y) : x = y := by
    obtain ⟨z, hz, hzx⟩ := hinter.subset ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy.symm⟩⟩
    have bcz : z = x := hfi (hcap.1 hz) hx hzx
    have hzy : z = y := hgi (aj9.1 hz) hy ((hagree hz).symm.trans (hzx.trans hxy))
    exact bcz.symm.trans hzy
  have hki : InjOn k (cap 1 ∪ disk) := by
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hfi hx hy ((i2x hx).symm.trans (hxy.trans (i2x hy)))
    · exact aPp x y hx hy ((i2x hx).symm.trans (hxy.trans (by6 hy)))
    · exact (aPp y x hy hx ((i2x hy).symm.trans (hxy.symm.trans (by6 hx)))).symm
    · exact hgi hx hy ((by6 hx).symm.trans (hxy.trans (by6 hy)))
  obtain ⟨K, hK, hKs⟩ := C.a8k D hC hD
  have gYA : K.space = cap 1 ∪ disk := by rw [hKs, hCs, hDs]
  have hkK : e5 e k K.space := by
    simpa only [hKs] using hk
  obtain ⟨H, hH, _, _⟩ := hcap.ehc aj9
    (e4i one_ne_zero)
  have hcv : Convex ℝ (aqr 1) := by
    rw [cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage (ci2 1 i)
  obtain ⟨b, hb⟩ := hH.gU5
    (cMf (Or.inl rfl)) hcv (c43 (Or.inl rfl))
    (by simp [Module.finrank_prod])
  have hs := eBz K hkK (gYA.symm ▸ hki)
    gYA.symm.subset b hb
  have himage : k '' (cap 1 ∪ disk) = (f '' cap 1) ∪ (g '' disk) := by
    rw [image_union, image_congr i2x, image_congr by6]
  exact himage ▸ hs
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry Topology
namespace PoincareMT.aY
theorem acuF
    {E Z X ι : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa Z] [Qc ℝ Z] [FiniteDimensional ℝ Z]
    [Qd X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)} {R : Set X}
    (he : j3 e R) (x₀ : R)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (HB : K.space ≃ₜ frontier R)
    (c : E × ℝ → X) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hc : e5 e c (K.space ×ˢ Icc (0 : ℝ) 1))
    (hi : InjOn c (K.space ×ˢ Icc (0 : ℝ) 1))
    (hm : MapsTo c (K.space ×ˢ Icc (0 : ℝ) 1) R)
    (hb : ∀ z : K.space, c (z, 0) = HB z)
    (hp : ∀ z ∈ K.space ×ˢ Icc (0 : ℝ) 1, c z ∈ frontier R ↔ z.2 = 0)
    (G : C(R, R)) (hGi : Function.Injective G) (anu : aa8 e e G)
    (nfz : ∀ z : K.space, (G ⟨c (z, 0), hm ⟨z.property, by norm_num⟩⟩ : X) = c (z, a))
    (nfA : ∀ x : R, (G x : X) ∉ c '' (K.space ×ˢ Ico (0 : ℝ) a))
    (bOM : ∀ x : R, (G x : X) ∈ interior R)
    (A : SimplicialComplex ℝ Z) (hA : A.faces.Finite)
    (f : ℝ × Z → X) (hf : e5 e f (Icc (-1 : ℝ) 1 ×ˢ A.space))
    (hfi : InjOn f (Icc (-1 : ℝ) 1 ×ˢ A.space))
    (hfR : MapsTo f (Icc (-1 : ℝ) 1 ×ˢ A.space) R)
    (hfB : ∀ (b : Bool) z, z ∈ A.space → f (if b then 1 else -1, z) ∈ frontier R) :
    ∃ (rim : Bool → Z → E) (g : ℝ × Z → X),
      (∀ b, fF (rim b) A.space) ∧
      (∀ b, MapsTo (rim b) A.space K.space) ∧
      (∀ b z, z ∈ A.space → c (rim b z, 0) = f (if b then 1 else -1, z)) ∧
      e5 e g (Icc (-2 : ℝ) 2 ×ˢ A.space) ∧
      InjOn g (Icc (-2 : ℝ) 2 ×ˢ A.space) ∧
      MapsTo g (Icc (-2 : ℝ) 2 ×ˢ A.space) R ∧
      (∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ A.space, g z ∈ frontier R ↔ z.1 = -2 ∨ z.1 = 2) ∧
      (∀ (b : Bool) z, z ∈ A.space → g (if b then 2 else -2, z) = f (if b then 1 else -1, z)) ∧
      (g '' (Icc (-2 : ℝ) 2 ×ˢ A.space)) ∩ (c '' (K.space ×ˢ Ico (0 : ℝ) a)) =
        c '' (((rim false '' A.space) ∪ (rim true '' A.space)) ×ˢ Ico (0 : ℝ) a) := by
  have rP : ∀ b : Bool, e5 e (fun z => f (if b then 1 else -1, z)) A.space := by
    intro b
    let p : Z →ᴬ[ℝ] (ℝ × Z) :=
      (ContinuousAffineMap.const ℝ Z (if b then 1 else -1)).prod (ContinuousAffineMap.id ℝ Z)
    exact hf.afH A hA
      ((A.wY p).afb hA)
      (fun z hz => ⟨by cases b <;> norm_num, hz⟩)
  have apy : ∀ b : Bool, ∃ rim : Z → E, fF rim A.space ∧
      MapsTo rim A.space K.space ∧ ∀ z ∈ A.space, c (rim z, 0) = f (if b then 1 else -1, z) :=
    fun b => nfu he.compatible HB (by norm_num) c hc hi hb
      A hA _ (rP b) (fun z hz => hfB b z hz)
  choose rim lW bw5 gZj using apy
  let H := ej6 G
  have hH (x : R) : H x = (G x : X) := nfv G x
  have oW : ∀ b z, z ∈ A.space → H (c (rim b z, 0)) = c (rim b z, a) := by
    intro b z hz
    exact (hH ⟨c (rim b z, 0), hm ⟨bw5 b hz, by norm_num⟩⟩).trans
      (nfz ⟨rim b z, bw5 b hz⟩)
  have o8 : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ A.space, H (f z) ∉ c '' (K.space ×ˢ Ico (0 : ℝ) a) := by
    intro z hz
    rw [hH ⟨f z, hfR hz⟩]
    exact nfA _
  have hint : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ A.space, H (f z) ∈ interior R := by
    intro z hz
    rw [hH ⟨f z, hfR hz⟩]
    exact bOM _
  obtain ⟨M, hM, hMs⟩ := gel A hA (show (-1 : ℝ) < 1 by norm_num)
  have hmid : e5 e (H ∘ f) (Icc (-1 : ℝ) 1 ×ˢ A.space) :=
    hMs ▸ anu.rAA M hM x₀ f (hMs.symm ▸ hf)
      (fun _ hz => hfR (hMs.subset hz))
  have hsub : K.space ×ˢ Icc (0 : ℝ) a ⊆ K.space ×ˢ Icc (0 : ℝ) 1 :=
    fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans ha1⟩
  obtain ⟨J, hJ, hJs⟩ := K.bJ0 hK ha
  have bAO : e5 e c (K.space ×ˢ Icc (0 : ℝ) a) :=
    hJs ▸ hc.restrict_finite J hJ (hJs.subset.trans hsub)
  let g := cqb c rim H f a
  refine ⟨rim, g, lW, bw5, gZj,
    acuG he.compatible c rim A hA ha bAO
      lW bw5 H f hmid gZj oW,
    acuH c rim ha (hi.mono hsub) bw5 H
      (rAB hGi) f hfi gZj oW o8,
    acuI c rim ha (hm.mono_left hsub) bw5 H f
      (fun _ hz => interior_subset (hint _ hz)), ?_, ?_,
    acuJ c rim ha (hi.mono hsub) bw5 H f o8⟩
  · intro z hz
    exact acuK c rim ha (fun w hw => hp w (hsub hw)) bw5 H f
      (fun w hw => disjoint_interior_frontier.notMem_of_mem_left (hint w hw)) hz
  · intro b z hz
    exact (acuL c rim H f a b z).trans (gZj b z hz)
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acuQ
    {E X ι : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qd X] [T2Space X]
    (e : ι → Qb X V3) {R : Set X} (he : j3 e R)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {eps delta : ℝ} (oQ : 0 < eps) (hed : eps < delta)
    (c : E × ℝ → X)
    (apZ : e5 e c (K.space ×ˢ Icc (0 : ℝ) delta))
    (hemb : IsEmbedding (fun z : (K.space ×ˢ Icc (0 : ℝ) delta) => c z))
    (hmap : MapsTo c (K.space ×ˢ Icc (0 : ℝ) delta) R)
    (i0h : IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico (0 : ℝ) eps))))
    (kqV : IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico (0 : ℝ) delta))))
    (cW : frontier R ⊆ c '' (K.space ×ˢ Icc (0 : ℝ) eps))
    (x₀ : R) :
    ∃ G : C(R, R), Function.Injective G ∧ aa8 e e G ∧
      range (fun x => (G x : X)) = R \ (c '' (K.space ×ˢ Ico (0 : ℝ) (eps / 2))) ∧
      (∀ z : (K.space ×ˢ Icc (0 : ℝ) eps),
        (G ⟨c z, hmap ⟨z.property.1, z.property.2.1, z.property.2.2.trans hed.le⟩⟩ : X) =
          c (z.val.1, eps / 2 + z.val.2 / 2)) ∧
      ∀ x : R, (x : X) ∉ c '' (K.space ×ˢ Icc (0 : ℝ) eps) → G x = x := by
  classical
  let B := K.space ×ˢ Icc (0 : ℝ) delta
  let P := K.space ×ˢ Icc (0 : ℝ) eps
  have hPB : P ⊆ B := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hed.le⟩
  let cR : E × ℝ → R := fun z => if hz : z ∈ B then ⟨c z, hmap hz⟩ else x₀
  have hvalue (z : E × ℝ) (hz : z ∈ B) : (cR z : X) = c z := by
    simp only [cR, dif_pos hz]
  have hc : ContinuousOn cR P := IsEmbedding.subtypeVal.continuousOn_iff.mpr
    ((apZ.continuousOn.mono hPB).congr (fun z hz => hvalue z (hPB hz)))
  have hi : IsEmbedding (fun z : P => cR z) := by
    have hh := (hemb.comp (IsEmbedding.inclusion hPB)).codRestrict R (fun z => hmap (hPB z.property))
    have heq : (fun z : P => cR z) =
        (fun z : P => (⟨c z, hmap (hPB z.property)⟩ : R)) := by
      funext z
      exact Subtype.ext (hvalue z (hPB z.property))
    rw [heq]
    exact hh
  have himage (S : Set (E × ℝ)) (hSB : S ⊆ B) :
      cR '' S = (Subtype.val : R → X) ⁻¹' (c '' S) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hvalue z (hSB hz)).symm⟩
    · rintro ⟨z, hz, heq⟩
      exact ⟨z, hz, Subtype.ext ((hvalue z (hSB hz)).trans heq)⟩
  have hopen : IsOpen (cR '' (K.space ×ˢ Ico (0 : ℝ) eps)) := by
    rw [himage _ (fun z hz => hPB ⟨hz.1, hz.2.1, hz.2.2.le⟩)]
    exact i0h
  obtain ⟨G, hGi, dWN, axV, anQ⟩ :=
    acuU (K.adC hK) oQ cR hc hi hopen
  have cQ (z : P) :
      (G ⟨c z, hmap (hPB z.property)⟩ : X) = c (z.val.1, eps / 2 + z.val.2 / 2) := by
    have bgZ : cR z = (⟨c z, hmap (hPB z.property)⟩ : R) :=
      Subtype.ext (hvalue z (hPB z.property))
    have hh := congrArg Subtype.val (axV z z.property)
    rw [bgZ, hvalue _] at hh
    · exact hh
    · exact ⟨z.property.1, by constructor <;> linarith [z.property.2.1, z.property.2.2]⟩
  have hout (x : R) (hx : (x : X) ∉ c '' P) : G x = x := by
    apply anQ x
    rwa [himage P hPB]
  refine ⟨G, hGi, acuR e he K hK oQ hed c apZ
    hemb hmap kqV cW G cQ hout, ?_, cQ, hout⟩
  have guG : K.space ×ˢ Ico (0 : ℝ) (eps / 2) ⊆ B := by
    intro z hz
    exact ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  rw [himage _ guG] at dWN
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(G y).property, dWN.subset (mem_range_self y)⟩
  · intro hx
    obtain ⟨y, hy⟩ := dWN.symm.subset (show (⟨x, hx.1⟩ : R) ∉
      (Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico (0 : ℝ) (eps / 2))) from hx.2)
    exact ⟨y, congrArg Subtype.val hy⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem acuE
    {E X : Type*} {K D : Set E} {S : Set X} {a : ℝ} (ha : 0 < a)
    (c : E × ℝ → X) (hi : InjOn c (K ×ˢ Icc (0 : ℝ) a)) (hDK : D ⊆ K)
    (htrace : S ∩ c '' (K ×ˢ Ico (0 : ℝ) a) = c '' (D ×ˢ Ico (0 : ℝ) a))
    {x : E} (hx : x ∈ K) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) a) :
    c (x, t) ∈ S ↔ c (x, 0) ∈ c '' (D ×ˢ ({0} : Set ℝ)) := by
  have hxt : (x, t) ∈ K ×ˢ Icc (0 : ℝ) a := ⟨hx, ht.1, ht.2.le⟩
  have hx0 : (x, (0 : ℝ)) ∈ K ×ˢ Icc (0 : ℝ) a := ⟨hx, le_rfl, ha.le⟩
  constructor
  · intro hs
    obtain ⟨w, hw, heq⟩ := htrace.subset ⟨hs, ⟨(x, t), ⟨hx, ht⟩, rfl⟩⟩
    have he := hi ⟨hDK hw.1, hw.2.1, hw.2.2.le⟩ hxt heq
    exact ⟨(x, 0), ⟨(congrArg Prod.fst he) ▸ hw.1, rfl⟩, rfl⟩
  · rintro ⟨w, hw, heq⟩
    have hw0 : w.2 = 0 := hw.2
    have he := hi ⟨hDK hw.1, by rw [hw0]; exact ⟨le_rfl, ha.le⟩⟩ hx0 heq
    have hfst : w.1 = x := congrArg Prod.fst he
    have hxD : x ∈ D := hfst ▸ hw.1
    exact (htrace.superset ⟨(x, t), ⟨hxD, ht⟩, rfl⟩).1
theorem acuA
    {E Z V X ι : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa Z] [Qc ℝ Z] [FiniteDimensional ℝ Z]
    [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
    [Qd X] {e : ι → Qb X V}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {K : Set E} {R : Set X} (HB : K ≃ₜ frontier R) {a r : ℝ}
    (hr : 0 < r) (hra : r < a)
    (c : E × ℝ → X) (hc : e5 e c (K ×ˢ Icc (0 : ℝ) a))
    (hi : InjOn c (K ×ˢ Icc (0 : ℝ) a))
    (hbase : ∀ x : K, c (x, 0) = HB x)
    (hcR : MapsTo c (K ×ˢ Icc (0 : ℝ) a) R)
    (bJs : ∀ z ∈ K ×ˢ Icc (0 : ℝ) a, c z ∈ frontier R ↔ z.2 = 0)
    (A : SimplicialComplex ℝ Z) (hA : A.faces.Finite)
    (u : Z → X) (hu : e5 e u A.space)
    (hui : InjOn u A.space) (huB : MapsTo u A.space (frontier R)) :
    ∃ w : Z × ℝ → X,
      e5 e w (A.space ×ˢ Icc (0 : ℝ) r) ∧
      InjOn w (A.space ×ˢ Icc (0 : ℝ) r) ∧
      MapsTo w (A.space ×ˢ Icc (0 : ℝ) r) R ∧
      (∀ z ∈ A.space, w (z, 0) = u z) ∧
      (∀ z ∈ A.space ×ˢ Icc (0 : ℝ) r, w z ∈ frontier R ↔ z.2 = 0) ∧
      ∀ (S : Set X) (D : Set E), D ⊆ K →
        S ∩ c '' (K ×ˢ Ico (0 : ℝ) a) = c '' (D ×ˢ Ico (0 : ℝ) a) →
        ∀ z ∈ A.space ×ˢ Icc (0 : ℝ) r,
          w z ∈ S ↔ u z.1 ∈ c '' (D ×ˢ ({0} : Set ℝ)) := by
  obtain ⟨b, hb, hbK, atC⟩ := nfu lV HB
    (hr.trans hra).le c hc hi hbase A hA u hu huB
  obtain ⟨J, hJ, hJs⟩ := A.bJ0 hA hr
  let fst := (ContinuousLinearMap.fst ℝ Z ℝ).toContinuousAffineMap
  let snd := (ContinuousLinearMap.snd ℝ Z ℝ).toContinuousAffineMap
  have hbJ : fF (fun z : Z × ℝ => b z.1) J.space :=
    hb.comp ((J.wY fst).afb hJ)
      (fun _ hz => (hJs.subset hz).1)
  let w (z : Z × ℝ) : X := c (b z.1, z.2)
  have hm (z : Z × ℝ) (hz : z ∈ A.space ×ˢ Icc (0 : ℝ) r) :
      (b z.1, z.2) ∈ K ×ˢ Icc (0 : ℝ) a := ⟨hbK hz.1, hz.2.1, hz.2.2.trans hra.le⟩
  refine ⟨w, ?_, ?_, (fun _ hz => hcR (hm _ hz)), ?_, ?_, ?_⟩
  · rw [← hJs]
    exact hc.afH J hJ
      (hbJ.prod_mk ((J.wY snd).afb hJ))
      (fun _ hz => hm _ (hJs.subset hz))
  · intro z hz v hv heq
    have he := hi (hm _ hz) (hm _ hv) heq
    apply Prod.ext
    · apply hui hz.1 hv.1
      have he1 : b z.1 = b v.1 := congrArg Prod.fst he
      rw [← atC _ hz.1, ← atC _ hv.1, he1]
    · exact congrArg (fun q : E × ℝ => q.2) he
  · exact atC
  · intro z hz
    exact bJs _ (hm _ hz)
  · intro S D hDK htrace z hz
    exact (acuE (hr.trans hra) c hi hDK htrace (hbK hz.1)
      ⟨hz.2.1, hz.2.2.trans_lt hra⟩).trans (by rw [atC _ hz.1])
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem actU
    {E Z V X ι : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa Z] [Qc ℝ Z] [FiniteDimensional ℝ Z]
    [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
    [Qd X] {e : ι → Qb X V}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {K : Set E} {S B : Set X} (hSB : S ⊆ B)
    (hS : IsClopen ((Subtype.val : B → X) ⁻¹' S))
    (HB : K ≃ₜ B) {a : ℝ} (ha : 0 ≤ a)
    (c : E × ℝ → X) (hc : e5 e c (K ×ˢ Icc (0 : ℝ) a))
    (hi : InjOn c (K ×ˢ Icc (0 : ℝ) a))
    (hbase : ∀ x : K, c (x, 0) = HB x)
    (A : SimplicialComplex ℝ Z) (hA : A.faces.Finite)
    (F : Z → X) (hF : e5 e F A.space)
    (H : A.space ≃ₜ S) (aos : ∀ x : A.space, F x = (H x : X)) :
    ∃ (L : SimplicialComplex ℝ E) (Q : A.space ≃ₜ L.space),
      L.faces.Finite ∧ L.space ⊆ K ∧ Q.f8 ∧
      (∀ x : A.space, c (Q x, 0) = (H x : X)) ∧
      IsClopen ((Subtype.val : K → E) ⁻¹' L.space) ∧
      ∀ x : K, (x : E) ∈ L.space ↔ (HB x : X) ∈ S := by
  have hFB : MapsTo F A.space B := by
    intro x hx
    rw [aos ⟨x, hx⟩]
    exact hSB (H ⟨x, hx⟩).property
  obtain ⟨q, hq, hqK, abR⟩ := nfu
    lV HB ha c hc hi hbase A hA F hF hFB
  have hFi : InjOn F A.space := by
    intro x hx y hy hxy
    have heq : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((aos ⟨x, hx⟩).symm.trans (hxy.trans (aos ⟨y, hy⟩)))
    exact congrArg Subtype.val (H.injective heq)
  have hqi : InjOn q A.space := by
    intro x hx y hy hxy
    apply hFi hx hy
    rw [← abR x hx, ← abR y hy, hxy]
  obtain ⟨Q, hQ, bwP⟩ := hq.akI hqi
  obtain ⟨L, hL, hLs⟩ := hq.a9z
  let QL : A.space ≃ₜ L.space := Q.trans (Homeomorph.setCongr hLs.symm)
  have hQL (x : A.space) : (QL x : E) = q x := bwP x
  have hsub : L.space ⊆ K := by
    rw [hLs]
    exact image_subset_iff.mpr hqK
  have hmark (x : K) : (x : E) ∈ L.space ↔ (HB x : X) ∈ S := by
    constructor
    · intro hx
      obtain ⟨z, hz, hzx⟩ := hLs.subset hx
      have heq : (HB x : X) = H ⟨z, hz⟩ := by
        rw [← hbase x, ← hzx, abR z hz, aos ⟨z, hz⟩]
      exact heq.symm ▸ (H ⟨z, hz⟩).property
    · intro hx
      obtain ⟨z, hz⟩ := H.surjective ⟨HB x, hx⟩
      have aB0 : F z = (HB x : X) := (aos z).trans (congrArg Subtype.val hz)
      have hqx : q z = (x : E) := by
        exact congrArg Prod.fst (hi ⟨hqK z.property, le_rfl, ha⟩ ⟨x.property, le_rfl, ha⟩
          ((abR z z.property).trans (aB0.trans (hbase x).symm)))
      exact hLs.symm.subset ⟨z, z.property, hqx⟩
  have hclopen : IsClopen ((Subtype.val : K → E) ⁻¹' L.space) := by
    have heq : ((Subtype.val : K → E) ⁻¹' L.space) =
        HB ⁻¹' ((Subtype.val : B → X) ⁻¹' S) := by
      ext x
      exact hmark x
    rw [heq]
    exact hS.preimage HB.continuous
  refine ⟨L, QL, hL, hsub, ⟨q, hq, hQL⟩, ?_, hclopen, hmark⟩
  intro x
  rw [hQL, abR x x.property, aos]
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
open Classical in
structure aIt
    {E F X : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F]
    (Source : Set E) (Target : Set F) (f : E → X) (g : F → X) (rim : Set F) where
  left : SimplicialComplex ℝ E
  right : SimplicialComplex ℝ F
  afBn : left.faces.Finite
  afBo : right.faces.Finite
  rzG : left.space = {x | x ∈ Source ∧ f x ∈ g '' Target}
  bcY : right.space = {y | y ∈ Target ∧ g y ∈ f '' Source}
  matching : left.space ≃ₜ right.space
  afBp : matching.f8
  afBq : matching.symm.f8
  acpK : ∀ x : left.space, f x = g (matching x)
  dimension : ∀ b ∈ right.faces, b.card ≤ 2
  degree : ∀ v : right.vertices, (right.lJ.pZ.neighborSet v).ncard =
    if (v : F) ∈ rim then 1 else 2
  pieces : right.lJ.pZ.ConnectedComponent → Set F
  dtC : Finite right.lJ.pZ.ConnectedComponent
  afBr : ∀ C, pieces C = C.toSimpleGraph.akK (fun v => (v.val : F))
  cover : right.space = ⋃ C, pieces C
  disjoint : Pairwise (fun C D => Disjoint (pieces C) (pieces D))
  topology : ∀ C, Qh (pieces C) ∧ IsConnected (pieces C) ∧
    IsClopen ((Subtype.val : right.space → F) ⁻¹' pieces C)
  models : ∀ C, c8 ℝ (pieces C) (pieces C ∩ rim) ∨
    ∃ (n : ℕ) (P : Polygon F (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = pieces C ∧ Disjoint (pieces C) rim
  intrinsic : ConnectedComponents right.space ≃ right.lJ.pZ.ConnectedComponent
  fyH : ∀ (x : right.space) C,
    intrinsic (ConnectedComponents.mk x) = C ↔ (x : F) ∈ pieces C
  afBs : (ConnectedComponents.mk '' ((Subtype.val : right.space → F) ⁻¹' rim)).ncard =
    {C | (pieces C ∩ rim).Nonempty}.ncard
  afBt : (ConnectedComponents.mk '' ((Subtype.val : right.space → F) ⁻¹' rim))ᶜ.ncard =
    {C | Disjoint (pieces C) rim}.ncard
theorem iOv
    {E F X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ))
    (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    {f : E → X} {g : F → X}
    (hf : e5 e f K.space) (hg : e5 e g L.space)
    (hfi : InjOn f K.space) (hgi : InjOn g L.space) (Q : Set F)
    (fq : ∀ y ∈ L.space ∩ Q, g y ∈ f '' K.space →
      Nonempty (aes e (f '' K.space) (g '' L.space) (g y) true))
    (hinterior : ∀ y ∈ L.space \ Q, g y ∈ f '' K.space →
      Nonempty (aes e (f '' K.space) (g '' L.space) (g y) false)) :
    Nonempty (aIt K.space L.space f g Q) := by
  classical
  obtain ⟨A, B, H, pieces, hA, hB, hAs, hBs, hH, hHi, hHv, hc, hd,
    hfinite, aiE, hcover, hdisjoint, cuB, ayf,
    ⟨c, hcv⟩, gaB, iVh⟩ :=
    acqV he K L hK hL hf hg hfi hgi Q
      fq hinterior
  exact ⟨⟨A, B, hA, hB, hAs, hBs, H, hH, hHi, hHv, hc, hd, pieces,
    hfinite, aiE, hcover, hdisjoint, cuB, ayf,
    c, hcv, gaB, iVh⟩⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem n9.acrt
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (hK : K.faces.Finite)
    {f : (ℝ × ℝ) → V3} (hf : K.n9 f) (hfi : InjOn f K.space)
    {s : Finset (ℝ × ℝ)} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    {x : ℝ × ℝ} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set (ℝ × ℝ))))
    (hxK : x ∈ interior K.space)
    (A : V3 →ᵃ[ℝ] ℝ) (amE : A (f x) = 0)
    (hne : ∃ v ∈ s, A (f v) ≠ 0)
    {O : Set V3} (hO : IsOpen O) (hfxO : f x ∈ O) :
    ∃ H : Qb V3 C3,
      f x ∈ H.source ∧ H.source ⊆ O ∧ H (f x) = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ z ∈ H.source, z ∈ f '' K.space ↔ (H z).1.1 = 0) ∧
      ∀ z ∈ H.source, A z = (H z).2 := by
  classical
  let P := hf.afc hfi
  have hP : P.faces.Finite := hf.apx hfi hK
  have hPs : P.space = f '' K.space := hf.akX hfi
  have hbound (t : Finset V3) (ht : t ∈ P.faces) : t.card ≤ 3 := by
    rw [hf.aq0 hfi] at ht
    obtain ⟨a, ha, rfl⟩ := ht
    have hc := (K.indep ha).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    have hca : a.card ≤ 3 := by simpa only [Fintype.card_coe, Module.finrank_prod,
      Module.finrank_self, Nat.reduceAdd] using hc
    exact Finset.card_image_le.trans hca
  have hsP : s.image f ∈ P.faces :=
    (hf.aNm hfi (K.subset_space hs)).mpr hs
  have hsP2 : (s.image f).card = 2 :=
    (Finset.card_image_iff.mpr (hfi.mono (K.subset_space hs))).trans hs2
  obtain ⟨B, hB⟩ := hf s hs
  have hBi : InjOn B (convexHull ℝ (s : Set (ℝ × ℝ))) := by
    intro a ha b hb hab
    exact hfi (K.convexHull_subset_space hs ha) (K.convexHull_subset_space hs hb)
      ((hB ha).trans (hab.trans (hB hb).symm))
  have hspan := B.toAffineMap.bYI
    (convex_convexHull ℝ _) (K.nonempty_of_mem_faces hs).to_set.convexHull hBi
  have hBx : B x ∈ intrinsicInterior ℝ (B '' convexHull ℝ (s : Set (ℝ × ℝ))) := by
    change B x ∈ intrinsicInterior ℝ (B.toAffineMap '' convexHull ℝ (s : Set (ℝ × ℝ)))
    rw [B.toAffineMap.rz3 _ hspan]
    exact mem_image_of_mem B hx
  have hfx : f x ∈ intrinsicInterior ℝ (convexHull ℝ (s.image f : Set V3)) := by
    rw [Finset.coe_image, ← hf.image_convexHull hs]
    have heq : f '' convexHull ℝ (s : Set (ℝ × ℝ)) =
        B '' convexHull ℝ (s : Set (ℝ × ℝ)) := image_congr hB
    rw [heq, hB (intrinsicInterior_subset hx)]
    exact hBx
  obtain ⟨d, rim, hd, hdP, hxd, hopen⟩ :=
    (hf.afb hK).acrn hfi hxK P hPs
  have hd' := hd.blH (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  obtain ⟨H, hxH, hHO, a92, apQ, aNc, awY, ju⟩ :=
    P.qQE hP hbound hsP hsP2 A
      hfx amE (by
        obtain ⟨v, hv, hnv⟩ := hne
        exact ⟨f v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, hnv⟩)
      hd' hdP hxd hopen hO hfxO
  exact ⟨H, hxH, hHO, a92, apQ, aNc, by simpa only [hPs] using awY, ju⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.cFi
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
def block (i : Fin 8) : Set P2 := Icc (i.val : ℝ) (i.val + 1) ×ˢ I
noncomputable def shift (i : Fin 8) : P2 →ᴬ[ℝ] P2 :=
  (ContinuousAffineEquiv.constVAdd ℝ P2 (-(i.val : ℝ), 0)).toContinuousAffineMap
theorem gd6 (i : Fin 8) (p : P2) : shift i p = (p.1 - i.val, p.2) := by
  change (-(i.val : ℝ) + p.1, 0 + p.2) = (p.1 - i.val,p.2)
  simp only [sub_eq_add_neg,add_comm,add_zero]
theorem krX (i : Fin 8) : MapsTo (shift i) (block i) Rect := by
  intro p hp
  rw [gd6]
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
theorem gd3 : (⋃ i : Fin 8, block i) = Icc (0 : ℝ) 8 ×ˢ I := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have hi7 : (i.val : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact ⟨⟨(Nat.cast_nonneg i.val).trans hi.1.1, by linarith [hi.1.2]⟩, hi.2⟩
  · intro hp
    have hp' : p.1 ∈ ⋃ i : Fin 8, segment ℝ (i.val : ℝ) (i.val + 1) := by
      simpa only [mYV, Nat.cast_ofNat,show (7 : ℝ) + 1 = 8 by norm_num] using hp.1
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp'
    rw [segment_eq_Icc (by linarith : (i.val : ℝ) ≤ i.val + 1)] at hi
    exact mem_iUnion.mpr ⟨i, hi, hp.2⟩
theorem aco3
    {V X ι : Type*} [Qa V] [Qc ℝ V]
    [FiniteDimensional ℝ V] [Qd X]
    {e : ι → Qb X V}
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (f : Fin 8 → P2 → X) (hf : ∀ i, e5 e (f i) Rect)
    (ajN : ∀ i j : Fin 8, i.val + 1 = j.val →
      ∀ t ∈ I, f i (1,t) = f j (0,t)) :
    ∃ g : P2 → X, e5 e g (Icc (0 : ℝ) 8 ×ˢ I) ∧
      (∀ i p, p ∈ block i → g p = f i (p.1 - i.val,p.2)) ∧
      g '' (Icc (0 : ℝ) 8 ×ˢ I) = ⋃ i, f i '' Rect ∧
      (∀ i x, x ∈ Rect → g (x.1 + i.val,x.2) = f i x) := by
  classical
  have htri (i : Fin 8) : ∃ K : SimplicialComplex ℝ P2,
      K.faces.Finite ∧ K.space = block i := by
    have hball := (aa2 (show (i.val : ℝ) < i.val + 1 by linarith)).prod
      (aa2 (by norm_num : (0 : ℝ) < 1))
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hball
    exact ⟨K,hK,hKs⟩
  choose K hK hKs using htri
  have hPL (i : Fin 8) : e5 e (f i ∘ shift i) (K i).space :=
    (hf i).afH (K i) (hK i)
      ⟨K i,hK i,rfl,(K i).wY (shift i)⟩
      (fun _ hp => krX i (hKs i ▸ hp))
  have hagree (i j : Fin 8) (p : P2) (hi : p ∈ block i) (hj : p ∈ block j) :
      f i (shift i p) = f j (shift j p) := by
    suffices aj4 : ∀ i j : Fin 8, i < j → p ∈ block i → p ∈ block j →
        f i (shift i p) = f j (shift j p) by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact aj4 i j hij hi hj
      · rfl
      · exact (aj4 j i hji hj hi).symm
    intro i j hij hi hj
    have hn : i.val + 1 = j.val := by
      have hcast : (j.val : ℝ) ≤ i.val + 1 := hj.1.1.trans hi.1.2
      have hnat : j.val ≤ i.val + 1 := by exact_mod_cast hcast
      have hlt : i.val < j.val := hij
      omega
    have hcast : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hn.symm
    have hp : p.1 = j.val := by linarith [hi.1.2, hj.1.1]
    rw [gd6,gd6]
    have hleft : p.1 - i.val = 1 := by linarith
    have hright : p.1 - j.val = 0 := by linarith
    rw [hleft,hright]
    exact ajN i j hn p.2 hi.2
  obtain ⟨g,hg,hvalue,_,_⟩ := aco7 hcover lV K hK
    (fun i => f i ∘ shift i) (f 0 (0,0)) hPL
    (fun i j p hi hj => hagree i j p (hKs i ▸ hi) (hKs j ▸ hj))
  have hsource : (⋃ i, (K i).space) = Icc (0 : ℝ) 8 ×ˢ I := by
    simp only [hKs]
    exact gd3
  have hval (i : Fin 8) (p : P2) (hp : p ∈ block i) :
      g p = f i (p.1 - i.val,p.2) := by
    simpa only [Function.comp_apply,gd6] using hvalue i (hKs i |>.symm ▸ hp)
  have hcopy (i : Fin 8) (x : P2) (hx : x ∈ Rect) :
      g (x.1 + i.val,x.2) = f i x := by
    have hm : (x.1 + i.val,x.2) ∈ block i :=
      ⟨⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩,hx.2⟩
    simpa only [add_sub_cancel_right,Prod.mk.eta] using hval i _ hm
  refine ⟨g,hsource ▸ hg,hval,?_,hcopy⟩
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (gd3.symm ▸ hp)
    exact mem_iUnion.mpr ⟨i,shift i p,krX i hi,
      (congrArg (f i) (gd6 i p)).trans (hval i p hi).symm⟩
  · intro hy
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    have hi7 : (i.val : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact ⟨(x.1 + i.val,x.2),
      ⟨⟨by linarith [hx.1.1,Nat.cast_nonneg (α := ℝ) i.val],by linarith [hx.1.2]⟩,hx.2⟩,
      hcopy i x hx⟩
theorem rzw {X : Type*} (f : Fin 8 → P2 → X) (g : P2 → X)
    (hvalue : ∀ i p, p ∈ block i → g p = f i (p.1 - i.val,p.2))
    {t : ℝ} (ht : t ∈ I) :
    g '' (Icc (0 : ℝ) 8 ×ˢ {t}) = ⋃ i, f i '' (I ×ˢ {t}) := by
  ext y
  constructor
  · rintro ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
    change u = t at hu
    subst u
    obtain ⟨i,hi⟩ := mem_iUnion.mp (gd3.symm.subset
      (show (s,t) ∈ Icc (0 : ℝ) 8 ×ˢ I from ⟨hs,ht⟩))
    exact mem_iUnion.mpr ⟨i,(s - i.val,t),
      ⟨⟨by linarith [hi.1.1],by linarith [hi.1.2]⟩,rfl⟩,(hvalue i (s,t) hi).symm⟩
  · intro hy
    obtain ⟨i,⟨s,u⟩,⟨hs,hu⟩,rfl⟩ := mem_iUnion.mp hy
    change u = t at hu
    subst u
    have hi7 : (i.val : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    refine ⟨(s + i.val,t),⟨⟨by linarith [hs.1,Nat.cast_nonneg (α := ℝ) i.val],
      by linarith [hs.2]⟩,rfl⟩,?_⟩
    simpa only [add_sub_cancel_right] using hvalue i (s + i.val,t)
      (show (s + i.val,t) ∈ block i from ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,ht⟩)
end PoincareMT.aY.dO.Annuli.cFi
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
theorem ackE
    {Y E ι : Type*} [Qd Y]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (q : ι → Qb Y E)
    (hq : ∀ i j, (q i).symm.trans (q j) ∈ jz E)
    (b : Qb Y E) (hb : b.source = univ)
    (hqb : ∀ i, (q i).symm.trans b ∈ jz E) :
    ∃ label : ∀ i, LocallyConstant (q i).source {s : SignType // s ≠ 0},
      ∀ i j (x : Y) (hi : x ∈ (q i).source) (hj : x ∈ (q j).source),
        (label j ⟨x, hj⟩).val =
          a8o q hq i j ⟨x, hi, hj⟩ * (label i ⟨x, hi⟩).val := by
  let atlas : Option ι → Qb Y E := fun i =>
    match i with
    | none => b
    | some i => q i
  have hbb : b.symm.trans b ∈ jz E := by
    apply (jz E).mem_of_eqOnSource _ b.symm_trans_self
    exact ((closedUnderRestriction_iff_id_le (jz E)).mp
      inferInstance) (idRestrGroupoid_mem b.open_target)
  have ha : ∀ i j, (atlas i).symm.trans (atlas j) ∈ jz E := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact hbb
      | some j =>
        simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm] using (jz E).symm (hqb j)
    | some i =>
      cases j with
      | none => exact hqb i
      | some j => exact hq i j
  have ahv (x : Y) : x ∈ b.source := hb.symm ▸ mem_univ x
  let inc (i : ι) : (q i).source → ((atlas (some i)).source ∩ (atlas none).source : Set Y) :=
    fun x => ⟨x, x.property, ahv x⟩
  have hinc (i : ι) : Qi (inc i) := continuous_subtype_val.subtype_mk _
  let value (i : ι) (x : (q i).source) : SignType :=
    a8o atlas ha (some i) none (inc i x)
  have hvalue (i : ι) : IsLocallyConstant (value i) :=
    (kiO atlas ha (some i) none).comp_continuous (hinc i)
  have hnonzero (i : ι) (x : (q i).source) : value i x ≠ 0 :=
    gUr atlas ha (some i) none (inc i x)
  let label (i : ι) : LocallyConstant (q i).source {s : SignType // s ≠ 0} :=
    ⟨fun x => ⟨value i x, hnonzero i x⟩, by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro x
      exact ((hvalue i).eventually_eq x).mono fun _ h => Subtype.ext h⟩
  refine ⟨label, ?_⟩
  intro i j x hi hj
  have hc := iSn atlas ha (some i) (some j) none x
    hi hj (ahv x)
  have hc' : value j ⟨x, hj⟩ * a8o q hq i j ⟨x, hi, hj⟩ =
      value i ⟨x, hi⟩ := hc
  change value j ⟨x, hj⟩ = a8o q hq i j ⟨x, hi, hj⟩ * value i ⟨x, hi⟩
  have hn := gUr q hq i j ⟨x, hi, hj⟩
  cases hs : a8o q hq i j ⟨x, hi, hj⟩ <;>
    cases hv : value j ⟨x, hj⟩ <;> cases hw : value i ⟨x, hi⟩ <;> simp_all
end PoincareMT.aY.dO.Annuli.aqN
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.adW
local notation "V3" => (Fin 3 → ℝ)
local notation "Cube" => closedBall (0 : V3) 1
theorem nd4
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X]
    {e : ι → Qb X V3} {B S : Set X}
    (b : adW e B S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgB : MapsTo g K.space B) :
    ∃ q : E → V3, fF q K.space ∧ MapsTo q K.space Cube ∧
      EqOn (b.map ∘ q) g K.space := by
  classical
  let q : E → V3 := fun x ↦ if hx : x ∈ K.space then
    b.parametrization.symm ⟨g x,hgB hx⟩ else 0
  have bIj (x : K.space) : q x =
      (b.parametrization.symm ⟨g x,hgB x.property⟩ : V3) := by
    simp only [q,dif_pos x.property]
  have aVd : ContinuousOn q K.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp
      (b.parametrization.symm.continuous.comp (hg.continuousOn.domRestrict.subtype_mk _))).congr
        (fun x ↦ (bIj x).symm)
  have aMB : MapsTo q K.space Cube := by
    intro x hx
    rw [bIj ⟨x,hx⟩]
    exact (b.parametrization.symm ⟨g x,hgB hx⟩).property
  have heq : EqOn (b.map ∘ q) g K.space := by
    intro x hx
    change b.map (q x) = g x
    rw [bIj ⟨x,hx⟩,b.map_eq,b.parametrization.apply_symm_apply]
  have hbi : InjOn b.map Cube := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (b.isEmbedding.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  exact ⟨q,b.afd.a4T lV hbi K hK aVd aMB
    (hg.congr heq.symm),aMB,heq⟩
end PoincareMT.aY.adW
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => closedBall (0 : V3) 1
local notation "Q3" => sphere (0 : V3) 1
variable {E X ι : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qd X]
  {e : ι → Qb X V3} {C S : Set X} {M B : Set E}
theorem adW.m8i
    (b : adW e C S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hM : c8 E M B)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKB : K.space = B)
    (Hb : B ≃ₜ S) (f : E → X) (hf : e5 e f B)
    (iZE : ∀ z : B, (Hb z : X) = f z) :
    ∃ (H : M ≃ₜ C) (u : E → X), e5 e u M ∧
      (∀ z : M, u z = (H z : X)) ∧ EqOn u f B ∧
      ∀ z : M, u z ∈ S ↔ (z : E) ∈ B := by
  obtain ⟨qH, hqH, abR⟩ :=
    b.achh lV K hK hKB Hb f hf iZE
  have hC3 : c8 V3 C3 Q3 := arl
  obtain ⟨A, hA, hAb, bso⟩ := hM.exists_extension hC3 qH hqH
  obtain ⟨v, hv, atL⟩ := hA
  have aBr : MapsTo v M C3 := by
    intro x hx
    rw [← atL ⟨x, hx⟩]
    exact (A ⟨x, hx⟩).property
  let H : M ≃ₜ C := A.trans b.parametrization
  let u : E → X := b.map ∘ v
  have hvalue (z : M) : u z = (H z : X) := by
    change b.map (v z) = (b.parametrization (A z) : X)
    rw [← atL z, b.map_eq]
  have acGt := hv
  obtain ⟨J, hJ, hJM, _⟩ := acGt
  have hu : e5 e u M := by
    have h := b.afd.afH J hJ
      (hJM.symm ▸ hv) (fun _ hz => aBr (hJM.subset hz))
    exact hJM ▸ h
  refine ⟨H, u, hu, hvalue, ?_, ?_⟩
  · intro x hx
    rw [hvalue ⟨x, hM.1 hx⟩]
    change (b.parametrization (A ⟨x, hM.1 hx⟩) : X) = f x
    rw [hAb ⟨x, hx⟩]
    exact (b.map_eq ⟨qH ⟨x, hx⟩, hC3.1 (qH ⟨x, hx⟩).property⟩).symm.trans
      (abR ⟨x, hx⟩)
  · intro z
    rw [hvalue]
    exact (b.aBy (A z)).trans (bso z).symm
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.ash
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
private theorem acFv
    {f : ℝ → E} (hf : fF f (Icc 0 1))
    (hi : InjOn f (Icc 0 1)) {B : Set E} {a b : E}
    (hB : c8 ℝ B {a, b}) (hab : a ≠ b)
    (hsub : B ⊆ f '' Icc 0 1) (h0 : f 0 ∉ B) (h1 : f 1 ∉ B) :
    ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < 1 ∧
      B = f '' Icc l r ∧ ({f l, f r} : Set E) = {a, b} := by
  obtain ⟨u, hu, hfu⟩ := hsub (hB.1 (show a ∈ ({a,b} : Set E) by simp))
  obtain ⟨v, hv, hfv⟩ := hsub (hB.1 (show b ∈ ({a,b} : Set E) by simp))
  have huv : u ≠ v := fun h => hab (hfu.symm.trans (h ▸ hfv))
  have hu0 : 0 < u := by
    by_contra h
    have he : u = 0 := le_antisymm (le_of_not_gt h) hu.1
    exact h0 (he ▸ hfu.symm ▸ hB.1 (by simp))
  have hv0 : 0 < v := by
    by_contra h
    have he : v = 0 := le_antisymm (le_of_not_gt h) hv.1
    exact h0 (he ▸ hfv.symm ▸ hB.1 (by simp))
  have hu1 : u < 1 := by
    by_contra h
    have he : u = 1 := le_antisymm hu.2 (le_of_not_gt h)
    exact h1 (he ▸ hfu.symm ▸ hB.1 (by simp))
  have hv1 : v < 1 := by
    by_contra h
    have he : v = 1 := le_antisymm hv.2 (le_of_not_gt h)
    exact h1 (he ▸ hfv.symm ▸ hB.1 (by simp))
  rcases lt_or_gt_of_ne huv with huv | hvu
  · refine ⟨u, v, hu0, huv, hv1, ?_, by rw [hfu, hfv]⟩
    have hp : c8 ℝ B {f u,f v} := by rwa [hfu,hfv]
    exact hp.fwb hf hi huv
      (fun _ hx => ⟨hu.1.trans hx.1,hx.2.trans hv.2⟩) hsub
  · refine ⟨v, u, hv0, hvu, hu1, ?_, by rw [hfu,hfv,pair_comm]⟩
    have hp : c8 ℝ B {f v,f u} := by
      simpa only [hfu,hfv,pair_comm b a] using hB
    exact hp.fwb hf hi hvu
      (fun _ hx => ⟨hv.1.trans hx.1,hx.2.trans hu.2⟩) hsub
private theorem acFw (l : Fin 3 → ℝ)
    (hl : Function.Injective l) :
    ∃ σ : Fin 3 ≃ Fin 3, StrictMono (l ∘ σ) := by
  classical
  let S := Finset.univ.image l
  have hcard : S.card = 3 := by simp [S,Finset.card_image_of_injective _ hl]
  let e : Fin 3 ≃ S := Equiv.ofBijective
    (fun i => ⟨l i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun i j h => hl (congrArg Subtype.val h), by
      rintro ⟨y,hy⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i,rfl⟩⟩
  let σ := (S.orderIsoOfFin hcard).toEquiv.trans e.symm
  refine ⟨σ, ?_⟩
  have heq : l ∘ σ = S.orderEmbOfFin hcard := by
    funext i
    exact congrArg Subtype.val (e.apply_symm_apply (S.orderIsoOfFin hcard i))
  rw [heq]
  exact (S.orderEmbOfFin hcard).strictMono
structure bNN (q : Set E) (B : Fin 4 → Set E)
    (a b : Fin 4 → E) where
  map : ℝ → E
  bno : fF map (Icc 0 1)
  injective : InjOn map (Icc 0 1)
  order : Fin 3 ≃ Fin 3
  lo : Fin 3 → ℝ
  hi : Fin 3 → ℝ
  positive : ∀ i, 0 < lo i
  nondegenerate : ∀ i, lo i < hi i
  bounded : ∀ i, hi i < 1
  separated : ∀ i j, i < j → hi i < lo j
  zero : map 0 = a 0
  one : map 1 = b 0
  cover : B 0 ∪ map '' Icc 0 1 = q
  contact : B 0 ∩ map '' Icc 0 1 = {map 0,map 1}
  bridge : ∀ i, B (order i).succ = map '' Icc (lo i) (hi i)
  endpoints : ∀ i, ({map (lo i),map (hi i)} : Set E) =
    {a (order i).succ,b (order i).succ}
theorem acFo
    {d q : Set E} (hd : c8 (ℝ × ℝ) d q)
    (B : Fin 4 → Set E) (a b : Fin 4 → E)
    (hB : ∀ i, c8 ℝ (B i) {a i,b i})
    (hab : ∀ i, a i ≠ b i) (hsub : ∀ i, B i ⊆ q)
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j))) :
    Nonempty (bNN q B a b) := by
  classical
  obtain ⟨V,hV,hcover,kS⟩ := hd.bG2
    (hB 0) (hsub 0) (hab 0)
  obtain ⟨e,⟨f,hf,heval⟩,he0,he1⟩ :=
    hV.aDH (hab 0)
  have hi : InjOn f (Icc 0 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((heval ⟨x,hx⟩).trans (hxy.trans (heval ⟨y,hy⟩).symm))))
  have hfs : f '' Icc 0 1 = V := by
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact heval ⟨t,ht⟩ ▸ (e ⟨t,ht⟩).property
    · intro x hx
      refine ⟨e.symm ⟨x,hx⟩,(e.symm ⟨x,hx⟩).property,?_⟩
      exact (heval _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩))
  have hf0 : f 0 = a 0 := (heval ⟨0,by constructor <;> norm_num⟩).symm.trans he0
  have hf1 : f 1 = b 0 := (heval ⟨1,by constructor <;> norm_num⟩).symm.trans he1
  have b0R (i : Fin 3) : B i.succ ⊆ f '' Icc 0 1 := by
    rw [hfs]
    intro x hx
    have hxq := hcover.symm.subset (hsub i.succ hx)
    exact hxq.resolve_left (fun h => disjoint_left.mp
      (hdis (Fin.succ_ne_zero i)) hx h)
  have azl (i : Fin 3) : ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < 1 ∧
      B i.succ = f '' Icc l r ∧ ({f l,f r} : Set E) = {a i.succ,b i.succ} := by
    apply acFv hf hi (hB i.succ) (hab i.succ) (b0R i)
    · intro hx
      exact disjoint_left.mp (hdis (Fin.succ_ne_zero i)) hx
        (hf0.symm ▸ (hB 0).1 (by simp))
    · intro hx
      exact disjoint_left.mp (hdis (Fin.succ_ne_zero i)) hx
        (hf1.symm ▸ (hB 0).1 (by simp))
  choose l r hl hlr hr hBr j6 using azl
  have gXt : Function.Injective l := by
    intro i j he
    by_contra hij
    have hx : f (l i) ∈ B i.succ := hBr i ▸ ⟨l i,⟨le_rfl,(hlr i).le⟩,rfl⟩
    have hy : f (l j) ∈ B j.succ := hBr j ▸ ⟨l j,⟨le_rfl,(hlr j).le⟩,rfl⟩
    exact disjoint_left.mp (hdis (fun h => hij (Fin.succ_injective _ h))) hx (he ▸ hy)
  obtain ⟨σ,hσ⟩ := acFw l gXt
  have hsep (i j : Fin 3) (hij : i < j) : r (σ i) < l (σ j) := by
    by_contra h
    have nW : l (σ i) < l (σ j) := hσ hij
    have hx : f (l (σ j)) ∈ B (σ i).succ := hBr (σ i) ▸
      ⟨l (σ j),⟨nW.le,le_of_not_gt h⟩,rfl⟩
    have hy : f (l (σ j)) ∈ B (σ j).succ := hBr (σ j) ▸
      ⟨l (σ j),⟨le_rfl,(hlr (σ j)).le⟩,rfl⟩
    exact disjoint_left.mp (hdis (fun he => hij.ne
      (σ.injective (Fin.succ_injective _ he)))) hx hy
  exact ⟨⟨f,hf,hi,σ,l ∘ σ,r ∘ σ,fun i => hl (σ i),fun i => hlr (σ i),
    fun i => hr (σ i),hsep,hf0,hf1,by rwa [hfs],by rwa [hfs,hf0,hf1],
    fun i => hBr (σ i),fun i => j6 (σ i)⟩⟩
namespace bNN
variable {q : Set E} {B : Fin 4 → Set E} {a b : Fin 4 → E}
def c6e (C : bNN q B a b) : Fin 4 → ℝ :=
  ![0,C.hi 0,C.hi 1,C.hi 2]
def c6f (C : bNN q B a b) : Fin 4 → ℝ :=
  ![C.lo 0,C.lo 1,C.lo 2,1]
def gap (C : bNN q B a b) (i : Fin 4) : Set E :=
  C.map '' Icc (C.c6e i) (C.c6f i)
omit [FiniteDimensional ℝ E] in
theorem nib (C : bNN q B a b) (i : Fin 4) :
    0 ≤ C.c6e i ∧ C.c6e i < C.c6f i ∧ C.c6f i ≤ 1 := by
  have hp0 := C.positive 0
  have hp1 := C.positive 1
  have hp2 := C.positive 2
  have hn0 := C.nondegenerate 0
  have hn1 := C.nondegenerate 1
  have hn2 := C.nondegenerate 2
  have hb0 := C.bounded 0
  have hb1 := C.bounded 1
  have hb2 := C.bounded 2
  have dh2 := C.separated 0 1 (by decide)
  have goC := C.separated 1 2 (by decide)
  fin_cases i <;> dsimp [c6e,c6f] <;>
    constructor <;> first | (constructor <;> linarith) | linarith
omit [FiniteDimensional ℝ E] in
theorem eEV (C : bNN q B a b) (i : Fin 4) :
    Icc (C.c6e i) (C.c6f i) ⊆ Icc (0 : ℝ) 1 := by
  intro t ht
  have h := C.nib i
  exact ⟨h.1.trans ht.1,ht.2.trans h.2.2⟩
theorem acFx (C : bNN q B a b) (i : Fin 4) :
    c8 ℝ (C.gap i) {C.map (C.c6e i),C.map (C.c6f i)} := by
  simpa only [gap,image_pair] using
    (aa2 (C.nib i).2.1).aqT
      C.bno (C.eEV i) C.injective
theorem acCe (C : bNN q B a b) (i : Fin 4) :
    C.map (C.c6e i) ≠ C.map (C.c6f i) := by
  have h := C.nib i
  exact fun he => h.2.1.ne (C.injective
    (C.eEV i ⟨le_rfl,h.2.1.le⟩)
    (C.eEV i ⟨h.2.1.le,le_rfl⟩) he)
theorem geJ (C : bNN q B a b) (i : Fin 4) :
    C.gap i ⊆ q := by
  intro x hx
  exact C.cover.subset (Or.inr (image_mono (C.eEV i) hx))
theorem nh4 (C : bNN q B a b) :
    {x | (∃ i, x ∈ B i) ∨ ∃ i, x ∈ C.gap i} = q := by
  apply Subset.antisymm
  · rintro x (⟨i,hi⟩ | ⟨i,hi⟩)
    · cases i using Fin.cases with
      | zero => exact C.cover.subset (Or.inl hi)
      | succ i =>
        have hb := C.bridge (C.order.symm i)
        rw [C.order.apply_symm_apply] at hb
        obtain ⟨t,ht,rfl⟩ := hb ▸ hi
        exact C.cover.subset (Or.inr ⟨t,⟨(C.positive _).le.trans ht.1,
          ht.2.trans (C.bounded _).le⟩,rfl⟩)
    · exact C.geJ i hi
  · intro x hx
    rcases C.cover.symm.subset hx with h0 | ⟨t,ht,rfl⟩
    · exact Or.inl ⟨0,h0⟩
    by_cases h0 : t ≤ C.lo 0
    · exact Or.inr ⟨0,t,⟨ht.1,h0⟩,rfl⟩
    by_cases h1 : t ≤ C.hi 0
    · exact Or.inl ⟨(C.order 0).succ,(C.bridge 0).symm ▸
        ⟨t,⟨(le_of_not_ge h0),h1⟩,rfl⟩⟩
    by_cases h2 : t ≤ C.lo 1
    · exact Or.inr ⟨1,t,⟨le_of_not_ge h1,h2⟩,rfl⟩
    by_cases h3 : t ≤ C.hi 1
    · exact Or.inl ⟨(C.order 1).succ,(C.bridge 1).symm ▸
        ⟨t,⟨le_of_not_ge h2,h3⟩,rfl⟩⟩
    by_cases h4 : t ≤ C.lo 2
    · exact Or.inr ⟨2,t,⟨le_of_not_ge h3,h4⟩,rfl⟩
    by_cases h5 : t ≤ C.hi 2
    · exact Or.inl ⟨(C.order 2).succ,(C.bridge 2).symm ▸
        ⟨t,⟨le_of_not_ge h4,h5⟩,rfl⟩⟩
    · exact Or.inr ⟨3,t,⟨le_of_not_ge h5,ht.2⟩,rfl⟩
theorem ngU (C : bNN q B a b) :
    Pairwise (fun i j => Disjoint (C.gap i) (C.gap j)) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro x ⟨s,hs,hsx⟩ ⟨t,ht,htx⟩
  have heq := C.injective (C.eEV i hs)
    (C.eEV j ht) (hsx.trans htx.symm)
  subst t
  have hn0 := C.nondegenerate 0
  have hn1 := C.nondegenerate 1
  have hn2 := C.nondegenerate 2
  have dh2 := C.separated 0 1 (by decide)
  have goC := C.separated 1 2 (by decide)
  fin_cases i <;> fin_cases j <;>
    dsimp [c6e,c6f] at hs ht <;>
    first | exact (hij rfl).elim | linarith [hs.1,hs.2,ht.1,ht.2]
omit [FiniteDimensional ℝ E] in
private theorem nic (C : bNN q B a b)
    (i : Fin 4) (j : Fin 3) (t : ℝ) :
    (t ∈ Icc (C.c6e i) (C.c6f i) ∧ t ∈ Icc (C.lo j) (C.hi j)) ↔
      (i.val = j.val ∧ t = C.lo j) ∨ (i.val = j.val + 1 ∧ t = C.hi j) := by
  have hp0 := C.positive 0
  have hn0 := C.nondegenerate 0
  have hn1 := C.nondegenerate 1
  have hn2 := C.nondegenerate 2
  have hb2 := C.bounded 2
  have dh2 := C.separated 0 1 (by decide)
  have goC := C.separated 1 2 (by decide)
  fin_cases i <;> fin_cases j <;> dsimp [c6e,c6f] <;>
    norm_num only [mem_Icc] <;> aesop (add safe (by linarith))
theorem acFy (C : bNN q B a b)
    (i : Fin 4) (j : Fin 3) (x : E) :
    x ∈ C.gap i ∩ B (C.order j).succ ↔
      (i.val = j.val ∧ x = C.map (C.lo j)) ∨
      (i.val = j.val + 1 ∧ x = C.map (C.hi j)) := by
  rw [C.bridge j]
  constructor
  · rintro ⟨⟨s,hs,hsx⟩,⟨t,ht,htx⟩⟩
    have heq := C.injective (C.eEV i hs)
      ⟨(C.positive j).le.trans ht.1,ht.2.trans (C.bounded j).le⟩
      (hsx.trans htx.symm)
    subst t
    rcases (C.nic i j s).mp ⟨hs,ht⟩ with ⟨hij,rfl⟩ | ⟨hij,rfl⟩
    · exact Or.inl ⟨hij,hsx.symm⟩
    · exact Or.inr ⟨hij,hsx.symm⟩
  · rintro (⟨hij,rfl⟩ | ⟨hij,rfl⟩)
    · have h := (C.nic i j (C.lo j)).mpr (Or.inl ⟨hij,rfl⟩)
      exact ⟨⟨_,h.1,rfl⟩,⟨_,h.2,rfl⟩⟩
    · have h := (C.nic i j (C.hi j)).mpr (Or.inr ⟨hij,rfl⟩)
      exact ⟨⟨_,h.1,rfl⟩,⟨_,h.2,rfl⟩⟩
omit [FiniteDimensional ℝ E] in
private theorem rEC (C : bNN q B a b)
    (i : Fin 4) : (0 : ℝ) ∈ Icc (C.c6e i) (C.c6f i) ↔ i = 0 := by
  have hp0 := C.positive 0
  have hp1 := C.positive 1
  have hp2 := C.positive 2
  have hn0 := C.nondegenerate 0
  have hn1 := C.nondegenerate 1
  have hn2 := C.nondegenerate 2
  fin_cases i <;> dsimp [c6e,c6f] <;>
    norm_num only [mem_Icc] <;> aesop (add safe (by linarith))
omit [FiniteDimensional ℝ E] in
private theorem rED (C : bNN q B a b)
    (i : Fin 4) : (1 : ℝ) ∈ Icc (C.c6e i) (C.c6f i) ↔ i = 3 := by
  have hb0 := C.bounded 0
  have hb1 := C.bounded 1
  have hb2 := C.bounded 2
  have hn0 := C.nondegenerate 0
  have hn1 := C.nondegenerate 1
  have hn2 := C.nondegenerate 2
  fin_cases i <;> dsimp [c6e,c6f] <;>
    norm_num only [mem_Icc] <;> aesop (add safe (by linarith))
theorem acFz (C : bNN q B a b)
    (i : Fin 4) (x : E) :
    x ∈ C.gap i ∩ B 0 ↔ (i = 0 ∧ x = a 0) ∨ (i = 3 ∧ x = b 0) := by
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hB⟩
    have hm := C.contact.subset ⟨hB,⟨t,C.eEV i ht,rfl⟩⟩
    rcases hm with he | he
    · have ht0 := C.injective (C.eEV i ht) (by norm_num) he
      subst t
      exact Or.inl ⟨(C.rEC i).mp ht,C.zero⟩
    · have ht1 := C.injective (C.eEV i ht) (by norm_num) he
      subst t
      exact Or.inr ⟨(C.rED i).mp ht,C.one⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have hm : C.map 0 ∈ B 0 := (C.contact.symm.subset (by simp)).1
      exact ⟨⟨0,(C.rEC 0).mpr rfl,C.zero⟩,C.zero ▸ hm⟩
    · have hm : C.map 1 ∈ B 0 := (C.contact.symm.subset (by simp)).1
      exact ⟨⟨1,(C.rED 3).mpr rfl,C.one⟩,C.one ▸ hm⟩
def cqd (C : bNN q B a b) : Fin 4 ≃ Fin 4 where
  toFun := Fin.cases 0 (fun j => (C.order j).succ)
  invFun := Fin.cases 0 (fun j => (C.order.symm j).succ)
  left_inv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp
  right_inv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp
def cXe (C : bNN q B a b) : Fin 4 → E :=
  ![b 0,C.map (C.lo 0),C.map (C.lo 1),C.map (C.lo 2)]
def cXd (C : bNN q B a b) : Fin 4 → E :=
  ![a 0,C.map (C.hi 0),C.map (C.hi 1),C.map (C.hi 2)]
omit [FiniteDimensional ℝ E] in
theorem ktw (C : bNN q B a b) (i : Fin 4) :
    ({C.cXe i,C.cXd i} : Set E) =
      {a (C.cqd i),b (C.cqd i)} := by
  fin_cases i
  · exact pair_comm _ _
  · exact C.endpoints 0
  · exact C.endpoints 1
  · exact C.endpoints 2
theorem fyS (C : bNN q B a b)
    (i : Fin 4) : c8 ℝ (C.gap i)
      {C.cXd i,C.cXe (i+1)} := by
  have h := C.acFx i
  fin_cases i <;> simpa [c6e,c6f,cXe,cXd,C.zero,C.one] using h
theorem nh7 (C : bNN q B a b)
    (i j : Fin 4) (x : E) :
    x ∈ C.gap i ∩ B (C.cqd j) ↔
      (i = j ∧ x = C.cXd j) ∨
      (j = i+1 ∧ x = C.cXe j) := by
  cases j using Fin.cases with
  | zero =>
    rw [show C.cqd 0 = 0 from rfl,C.acFz]
    fin_cases i <;> simp [cXe,cXd]
  | succ j =>
    rw [show C.cqd j.succ = (C.order j).succ from rfl,C.acFy]
    fin_cases i <;> fin_cases j <;> simp [cXe,cXd,or_comm]
end bNN
end PoincareMT.aY.ash
end
section
open Set Geometry Topology unitInterval
namespace PoincareMT.aY.br8
local notation "V3" => (Fin 3 → ℝ)
private theorem acdU
    {X ι : Type*} [Qd X]
    {e : ι → Qb X V3} {R D : Set X}
    (he : j3 e R) (hD : IsClosed D) (cW : frontier R ⊆ D)
    (G : C(R, R)) (hfix : ∀ x : R, (x : X) ∉ D → G x = x) :
    aIT e e G ((Subtype.val : R → X) ⁻¹' Dᶜ) := by
  exact rvb he hD cW G hfix
theorem rvc
    {E X ι : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qd X] [T2Space X]
    (e : ι → Qb X V3) {R : Set X} (he : j3 e R)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {eps delta : ℝ} (oQ : 0 < eps) (hed : eps < delta)
    (c : E × ℝ → X)
    (apZ : e5 e c (K.space ×ˢ Icc (0 : ℝ) delta))
    (hemb : IsEmbedding (fun z : (K.space ×ˢ Icc (0 : ℝ) delta) => c z))
    (hmap : MapsTo c (K.space ×ˢ Icc (0 : ℝ) delta) R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico (0 : ℝ) delta))))
    (cW : frontier R ⊆ c '' (K.space ×ˢ Icc (0 : ℝ) eps))
    (G : C(R, R))
    (m : (K.space ×ˢ Icc (0 : ℝ) eps) ≃ₜ (K.space ×ˢ Icc (0 : ℝ) eps))
    (hm : m.f8)
    (cQ : ∀ z : (K.space ×ˢ Icc (0 : ℝ) eps),
      (G ⟨c z, hmap ⟨z.property.1, z.property.2.1, z.property.2.2.trans hed.le⟩⟩ : X) = c (m z))
    (hout : ∀ x : R, (x : X) ∉ c '' (K.space ×ˢ Icc (0 : ℝ) eps) → G x = x) :
    aa8 e e G := by
  classical
  let P := K.space ×ˢ Icc (0 : ℝ) eps
  let B := K.space ×ˢ Icc (0 : ℝ) delta
  let D := c '' P
  have hPB : P ⊆ B := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hed.le⟩
  have hD : IsClosed D := (((K.adC hK).prod isCompact_Icc).image_of_continuousOn
    (apZ.continuousOn.mono hPB)).isClosed
  obtain ⟨f, hf, aEP, hfv⟩ := acdV
    K hK oQ hed.le c hemb hmap G m hm cQ hout
  obtain ⟨J, hJ, hJs⟩ := K.bJ0 hK (oQ.trans hed)
  have hcomp := apZ.afH J hJ (hJs.symm ▸ hf) (hJs.symm ▸ aEP)
  have hU := acdU he hD cW G hout
  apply ejj (E := E × ℝ) e e G hU
  intro x hx
  have hxD : (x : X) ∈ D := not_not.mp hx
  let q (z : E × ℝ) : R := if hz : z ∈ B then ⟨c z, hmap hz⟩ else x
  have abR (z : E × ℝ) (hz : z ∈ B) : (q z : X) = c z := by
    simp only [q, dif_pos hz]
  have akv : e5 e (fun z => (q z : X)) J.space :=
    (hJs.symm ▸ apZ).congr (fun z hz => (abR z (hJs.subset hz)).symm)
  have hq : ContinuousOn q J.space := IsEmbedding.subtypeVal.continuousOn_iff.mpr akv.continuousOn
  have hi : IsEmbedding (fun z : J.space => q z) := by
    have hi0 := hemb.comp (Homeomorph.setCongr hJs).isEmbedding
    have hEq : (fun z : J.space => q z) =
        (fun z : J.space => (⟨c z, hmap (hJs.subset z.property)⟩ : R)) := by
      funext z
      exact Subtype.ext (abR z (hJs.subset z.property))
    rw [hEq]
    exact hi0.codRestrict R (fun z => hmap (hJs.subset z.property))
  let W : Set R := (Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico (0 : ℝ) delta))
  have b7D : W ⊆ range (fun z : J.space => q z) := by
    rintro y ⟨z, hz, hzy⟩
    have hzB : z ∈ B := ⟨hz.1, hz.2.1, hz.2.2.le⟩
    exact ⟨⟨z, hJs.symm.subset hzB⟩, Subtype.ext ((abR z hzB).trans hzy)⟩
  have hxW : x ∈ W := by
    obtain ⟨z, hz, hzx⟩ := hxD
    exact ⟨z, ⟨hz.1, hz.2.1, hz.2.2.trans_lt hed⟩, hzx⟩
  obtain ⟨z, hzx⟩ := b7D hxW
  have hnhds : range (fun z : J.space => q z) ∈ 𝓝 x :=
    Filter.mem_of_superset (hopen.mem_nhds hxW) b7D
  have hgq : e5 e (fun z => (G (q z) : X)) J.space :=
    hcomp.congr (by
      intro z hz
      have hzB := hJs.subset hz
      change c (f z) = _
      rw [hfv ⟨z, hzB⟩]
      exact congrArg (fun y : R => (G y : X)) (Subtype.ext (abR z hzB).symm))
  exact ⟨J, q, z, hJ, hq, hi, hzx, hnhds, akv, hgq⟩
end PoincareMT.aY.br8
end
section
open Set Geometry Geometry.SimplicialComplex
namespace wZ
theorem acbr {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) :
    ∃ (R : SimplicialComplex ℝ (ℝ × ℝ))
      (D : Fin 4 → SimplicialComplex ℝ (ℝ × ℝ))
      (U₀₁ U₂₃ W K : SimplicialComplex ℝ (ℝ × ℝ)),
      R.faces.Finite ∧
      (∀ i, (D i).faces.Finite ∧ (D i).space = bnF L d i ∧ D i ≤ R) ∧
      U₀₁.faces = (D 0).faces ∪ (D 1).faces ∧
      U₂₃.faces = (D 2).faces ∪ (D 3).faces ∧
      W.faces = ((D 0 ⊓ D 3).faces ∪ (D 1 ⊓ D 2).faces) ∧
      K.faces = U₀₁.faces ∪ U₂₃.faces ∧
      K.space = m9 L d := by
  classical
  have leZ : 2 * d < L := by linarith
  choose e he using gai hd oT
  choose f hf hfv using fun i => (he i).1
  have himage (i : Fin 4) : f i '' rectangle L d = bnF L d i := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hfv i ⟨x, hx⟩]
      exact (e i ⟨x, hx⟩).property
    · intro hy
      let x := (e i).symm ⟨y, hy⟩
      refine ⟨x, ?_, ?_⟩
      · exact x.property
      · rw [← hfv i x]
        exact congrArg Subtype.val ((e i).apply_symm_apply ⟨y, hy⟩)
  have bgY (i : Fin 4) :
      ∃ C : SimplicialComplex ℝ (ℝ × ℝ), C.faces.Finite ∧
        C.space = bnF L d i := by
    obtain ⟨C, hC, hCs⟩ := (hf i).a9z
    exact ⟨C, hC, hCs.trans (himage i)⟩
  choose C hC hCs using bgY
  obtain ⟨K₀, hK₀, aw5, _⟩ :=
    Geometry.SimplicialComplex.bcW C hC
  have hCK : ∀ i, (C i).space ⊆ K₀.space := by
    intro i
    rw [aw5]
    exact subset_iUnion (fun j => (C j).space) i
  obtain ⟨R, D, hR, _, hD⟩ :=
    K₀.b27 hK₀ C hC hCK
  have agh {C₁ C₂ : SimplicialComplex ℝ (ℝ × ℝ)}
      (hC₁ : C₁ ≤ R) (hC₂ : C₂ ≤ R) {s t : Finset (ℝ × ℝ)}
      (hs : s ∈ C₁.faces) (ht : t ∈ C₂.faces) :
      convexHull ℝ (s : Set (ℝ × ℝ)) ∩ convexHull ℝ (t : Set (ℝ × ℝ)) ⊆
        convexHull ℝ ((s : Set (ℝ × ℝ)) ∩ t) := by
    exact R.inter_subset_convexHull (hC₁ hs) (hC₂ ht)
  let A : Fin 2 → SimplicialComplex ℝ (ℝ × ℝ) := ![D 0, D 1]
  have acbs : ∀ i j, ∀ s ∈ (A i).faces, ∀ t ∈ (A j).faces,
      convexHull ℝ (s : Set (ℝ × ℝ)) ∩ convexHull ℝ (t : Set (ℝ × ℝ)) ⊆
        convexHull ℝ ((s : Set (ℝ × ℝ)) ∩ t) := by
    intro i j s hs t ht
    fin_cases i <;> fin_cases j <;>
      exact agh (hD _).1 (hD _).1 hs ht
  let B : Fin 2 → SimplicialComplex ℝ (ℝ × ℝ) := ![D 2, D 3]
  have dtD : ∀ i j, ∀ s ∈ (B i).faces, ∀ t ∈ (B j).faces,
      convexHull ℝ (s : Set (ℝ × ℝ)) ∩ convexHull ℝ (t : Set (ℝ × ℝ)) ⊆
        convexHull ℝ ((s : Set (ℝ × ℝ)) ∩ t) := by
    intro i j s hs t ht
    fin_cases i <;> fin_cases j <;>
      exact agh (hD _).1 (hD _).1 hs ht
  let C' : Fin 2 → SimplicialComplex ℝ (ℝ × ℝ) :=
    ![D 0 ⊓ D 3, D 1 ⊓ D 2]
  have acbt : ∀ i j, ∀ s ∈ (C' i).faces, ∀ t ∈ (C' j).faces,
      convexHull ℝ (s : Set (ℝ × ℝ)) ∩ convexHull ℝ (t : Set (ℝ × ℝ)) ⊆
        convexHull ℝ ((s : Set (ℝ × ℝ)) ∩ t) := by
    intro i j s hs t ht
    fin_cases i <;> fin_cases j <;>
      exact agh (le_trans inf_le_left (hD _).1)
        (le_trans inf_le_left (hD _).1) hs ht
  let U₀₁ := c4y A acbs
  let U₂₃ := c4y B dtD
  let W := c4y C' acbt
  have kqz : U₀₁ ≤ R := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    fin_cases i
    · exact (hD 0).1 hi
    · exact (hD 1).1 hi
  have kqA : U₂₃ ≤ R := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    fin_cases i
    · exact (hD 2).1 hi
    · exact (hD 3).1 hi
  let E : Fin 2 → SimplicialComplex ℝ (ℝ × ℝ) := ![U₀₁, U₂₃]
  have acbu : ∀ i j, ∀ s ∈ (E i).faces, ∀ t ∈ (E j).faces,
      convexHull ℝ (s : Set (ℝ × ℝ)) ∩ convexHull ℝ (t : Set (ℝ × ℝ)) ⊆
        convexHull ℝ ((s : Set (ℝ × ℝ)) ∩ t) := by
    intro i j s hs t ht
    fin_cases i <;> fin_cases j
    · exact agh kqz kqz hs ht
    · exact agh kqz kqA hs ht
    · exact agh kqA kqz hs ht
    · exact agh kqA kqA hs ht
  let K := c4y E acbu
  have acbv : R.faces.Finite := hR
  have ruf (i : Fin 4) : (D i).faces.Finite ∧
      (D i).space = bnF L d i ∧ D i ≤ R := by
    exact ⟨hR.subset (hD i).1, (hD i).2.1.trans (hCs i), (hD i).1⟩
  refine ⟨R, D, U₀₁, U₂₃, W, K, acbv, ruf, ?_, ?_, ?_, ?_, ?_⟩
  · ext s
    simp [U₀₁, A, kqB, Fin.exists_fin_succ]
  · ext s
    simp [U₂₃, B, kqB, Fin.exists_fin_succ]
  · ext s
    simp [W, C', kqB, Fin.exists_fin_succ]
  · ext s
    simp [K, E, kqB, Fin.exists_fin_succ]
  · have oD : K.space = ⋃ i : Fin 4, (D i).space := by
      ext x
      simp [K, E, U₀₁, U₂₃, A, B, eBK,
        Fin.exists_fin_succ, or_assoc]
    rw [oD]
    simp only [(ruf _).2.1]
    ext x
    simpa [bnF, Fin.exists_fin_succ, or_assoc] using
      Set.ext_iff.mp (gaj (L := L) (d := d) hd.le leZ) x
end wZ
end
section
open Set Geometry
universe u
namespace PoincareMT.aY
variable {M : Type u} [Qd M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (Qe ℝ (Fin 3)) M]
theorem abTi
    (P : dsW (M := M))
    (hlocal : OpenPartialHomeomorph.fxM
      (M := M) (E := Qe ℝ (Fin 3))) :
    gQy P := by
  classical
  let : Qg (Qe ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨s, K, hK, ac6, ⟨e⟩⟩ :=
    ChartedSpace.abTj hlocal
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  refine abS4 P K hK ?_ ?_ ?_ ?_ e
  · simpa only [hdim] using K.abTk hK ac6
  · intro t ht htcard
    apply K.abTl hK ac6 t ht
    rw [htcard, hdim]
    norm_num
  · intro t ht htcard
    apply K.abTm hK ac6 t ht
    exact htcard.trans hdim.symm
  · intro p hp
    obtain ⟨a, hinj, hint⟩ := ac6 p hp
    exact ⟨a, (K.ags {p}).wY a, hinj, ⟨a p, hint⟩⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
theorem klp
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite)
    {C : Set ((ℝ × ℝ) × ℝ)} (hC : Qh C) (hcv : Convex ℝ C)
    (hKC : K.space = C) (hzero : (0 : (ℝ × ℝ) × ℝ) ∈ interior C)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (haC : ((0, a), 0) ∈ frontier C) (hbC : ((0, b), 0) ∈ frontier C) :
    (∀ i : Bool, c8 ℝ
      (frontier C ∩ {x | x.1.1 = 0 ∧ (if i then x.2 ≤ 0 else 0 ≤ x.2)})
      {((0, a), 0), ((0, b), 0)}) ∧
    (∀ i : Bool, c8 ℝ
      (frontier C ∩ {x | x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1)})
      {((0, a), 0), ((0, b), 0)}) ∧
    ∀ i j : Bool, c8 (ℝ × ℝ)
      (frontier C ∩ {x | (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1) ∧
        (if j then x.2 ≤ 0 else 0 ≤ x.2)})
      ((frontier C ∩ {x | x.1.1 = 0 ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)}) ∪
        (frontier C ∩ {x | x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1)})) := by
  let A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let B : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  let R := frontier C ∩ {x | A x = 0}
  let T := frontier C ∩ {x | B x = 0}
  let marks : Set ((ℝ × ℝ) × ℝ) := {((0, a), 0), ((0, b), 0)}
  have hab : (((0, a), 0) : (ℝ × ℝ) × ℝ) ≠ ((0, b), 0) := by
    intro heq
    have hab' : a = b := congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2) heq
    exact (ha.trans hb).ne hab'
  obtain ⟨p₀, q₀, hp₀, hq₀, hBp₀, hAp₀, hBq₀, qSi⟩ :=
    hC.gXx hcv hzero B (-A)
      (v := ((-1, 0), 0)) rfl (by norm_num [A])
  obtain ⟨p₁, q₁, hp₁, hq₁, hBp₁, hAp₁, hBq₁, qSj⟩ :=
    hC.gXx hcv hzero B A
      (v := ((1, 0), 0)) rfl (by norm_num [A])
  obtain ⟨p₂, q₂, hp₂, hq₂, hAp₂, hBp₂, hAq₂, hBq₂⟩ :=
    hC.gXx hcv hzero A (-B)
      (v := ((0, 0), -1)) rfl (by norm_num [B])
  obtain ⟨p₃, q₃, hp₃, hq₃, hAp₃, hBp₃, hAq₃, hBq₃⟩ :=
    hC.gXx hcv hzero A B
      (v := ((0, 0), 1)) rfl (by norm_num [B])
  have koB : ∃ x ∈ R, B x < 0 :=
    ⟨p₂, ⟨hp₂, hAp₂⟩, neg_pos.mp hBp₂⟩
  have aja : ∃ x ∈ R, 0 < B x := ⟨p₃, ⟨hp₃, hAp₃⟩, hBp₃⟩
  have bwA : ∃ x ∈ T, A x < 0 :=
    ⟨p₀, ⟨hp₀, hBp₀⟩, neg_pos.mp hAp₀⟩
  have aIi : ∃ x ∈ T, 0 < A x := ⟨p₁, ⟨hp₁, hBp₁⟩, hAp₁⟩
  have mJ := hcv.klq hzero ha hb haC hbC
  have aFu : R ∩ {x | B x = 0} = marks := by
    change R ∩ {x | B x = 0} = {((0, a), 0), ((0, b), 0)}
    rw [← mJ]
    ext x
    change ((x ∈ frontier C ∧ x.1.1 = 0) ∧ x.2 = 0) ↔
      (x ∈ frontier C ∧ x.1.1 = 0 ∧ x.2 = 0)
    exact and_assoc
  have aGz : T ∩ {x | A x = 0} = marks := by
    change T ∩ {x | A x = 0} = {((0, a), 0), ((0, b), 0)}
    rw [← mJ]
    ext x
    change ((x ∈ frontier C ∧ x.2 = 0) ∧ x.1.1 = 0) ↔
      (x ∈ frontier C ∧ x.1.1 = 0 ∧ x.2 = 0)
    exact ⟨fun hx => ⟨hx.1.1, hx.2, hx.1.2⟩,
      fun hx => ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩⟩
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) =
      Module.finrank ℝ (ℝ × ℝ) + 1 := by simp [Module.finrank_prod]
  have a8C : c8 (ℝ × ℝ) (frontier C ∩ {x | 0 ≤ A x}) R :=
    K.ciR hK hC hcv hKC A.toAffineMap
      ⟨q₀, hq₀, neg_pos.mp qSi⟩ ⟨0, hzero, A.map_zero⟩ hdim
  have c1j : c8 (ℝ × ℝ) (frontier C ∩ {x | A x ≤ 0}) R := by
    have hcap := K.ciR hK hC hcv hKC
      (-A).toAffineMap (F := ℝ × ℝ)
      ⟨q₁, hq₁, neg_neg_of_pos qSj⟩ ⟨0, hzero, (-A).map_zero⟩ hdim
    simpa only [R, LinearMap.coe_toAffineMap, LinearMap.neg_apply,
      neg_nonneg, neg_eq_zero] using hcap
  have cSX : c8 (ℝ × ℝ) (frontier C ∩ {x | 0 ≤ B x}) T :=
    K.ciR hK hC hcv hKC B.toAffineMap
      ⟨q₂, hq₂, neg_pos.mp hBq₂⟩ ⟨0, hzero, B.map_zero⟩ hdim
  have hRa : ((0, a), 0) ∈ R := (aFu.symm.subset (by simp [marks])).1
  have hRb : ((0, b), 0) ∈ R := (aFu.symm.subset (by simp [marks])).1
  obtain ⟨U, V, hU, hV, hUV, _⟩ := a8C.b3g hRa hRb hab
  have koC := gUm hU hV hUV B
    B.continuous_of_finiteDimensional.continuousOn aFu koB aja
  have hTa : ((0, a), 0) ∈ T := (aGz.symm.subset (by simp [marks])).1
  have hTb : ((0, b), 0) ∈ T := (aGz.symm.subset (by simp [marks])).1
  obtain ⟨U', V', hU', hV', hUV', _⟩ := cSX.b3g hTa hTb hab
  have koD := gUm hU' hV' hUV' A
    A.continuous_of_finiteDimensional.continuousOn aGz bwA aIi
  let H (i : Bool) := frontier C ∩ {x | if i then A x ≤ 0 else 0 ≤ A x}
  let W (i : Bool) := T ∩ {x | if i then A x ≤ 0 else 0 ≤ A x}
  have hH (i : Bool) : c8 (ℝ × ℝ) (H i) R := by
    cases i
    · exact a8C
    · exact c1j
  have hW (i : Bool) : c8 ℝ (W i) marks := by
    cases i
    · exact koD.2
    · exact koD.1
  have hHW (i : Bool) : H i ∩ {x | B x = 0} = W i := by
    ext x
    change ((x ∈ frontier C ∧ (if i then A x ≤ 0 else 0 ≤ A x)) ∧ B x = 0) ↔
      ((x ∈ frontier C ∧ B x = 0) ∧ (if i then A x ≤ 0 else 0 ≤ A x))
    exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩,
      fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩
  have ahw (i : Bool) := (hH i).mSK B
    B.continuous_of_finiteDimensional.continuousOn (hW i) hab (hHW i)
    aFu koC.1 koC.2 koB aja
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i
    · simpa [R, A, B, inter_assoc, ← ofPred_and] using koC.2
    · simpa [R, A, B, inter_assoc, ← ofPred_and] using koC.1
  · intro i
    cases i
    · simpa [T, A, B, inter_assoc, ← ofPred_and] using koD.2
    · simpa [T, A, B, inter_assoc, ← ofPred_and] using koD.1
  · intro i j
    cases j
    · simpa [H, W, R, T, A, B, inter_assoc, ← ofPred_and, union_comm] using (ahw i).2
    · simpa [H, W, R, T, A, B, inter_assoc, ← ofPred_and] using (ahw i).1
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem rbM (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {C : Set E} (hC : Qh C) (hcv : Convex ℝ C)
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
      Pairwise (fun i j => disk i ∩ disk j ⊆ arc (false, i.2) ∪ arc (true, i.1)) ∧
      (⋃ i, disk i) = frontier C ∧
      arc (false, false) ∪ arc (false, true) = frontier C ∩ {x | A x = 0} ∧
      arc (true, false) ∪ arc (true, true) = P.boundary ℝ ∧
      disk (false, false) ∪ disk (false, true) = frontier C ∩ {x | 0 ≤ A x} ∧
      disk (true, false) ∪ disk (true, true) = frontier C ∩ {x | A x ≤ 0} := by
  obtain ⟨U, V, d₀₀, d₀₁, d₁₀, d₁₁, hU, hV, hUV, cpE,
      h₀₀, h₀₁, h₁₀, h₁₁, e4C, e4D, koE, koF,
      _, _, _, _, cMW, iPL, rmw, jov, oL⟩ :=
    K.abQ4 hK hC hcv oD hdim A hq hqA
      P hP hinj hPC hab hzero hneg hpos
  let eEh := P.boundary ℝ ∩ {x | 0 ≤ A x}
  let eEi := P.boundary ℝ ∩ {x | A x ≤ 0}
  obtain ⟨e4E, bx1⟩ := P.kk4 hP hinj A
    A.continuous_of_finiteDimensional.continuousOn hab hzero hneg hpos
  have rmx : eEh ∩ eEi = {a, b} := by
    apply Subset.antisymm
    · intro x hx
      exact hzero.subset ⟨hx.1.1, le_antisymm hx.2.2 hx.1.2⟩
    · exact fun x hx => ⟨bx1.1 hx, e4E.1 hx⟩
  have mD {T W : Set E}
      (hT : c8 ℝ T {a, b}) (hW : c8 ℝ W {a, b})
      (hTR : T ⊆ frontier C ∩ {x | A x = 0}) (hWP : W ⊆ P.boundary ℝ) :
      T ∩ W = {a, b} := by
    apply Subset.antisymm
    · exact fun x hx => hzero.subset ⟨hWP hx.2, (hTR hx.1).2⟩
    · exact fun x hx => ⟨hT.1 hx, hW.1 hx⟩
  have dlc : U ∩ eEh = {a, b} :=
    mD hU bx1 (subset_union_left.trans hUV.subset) inter_subset_left
  have cox : U ∩ eEi = {a, b} :=
    mD hU e4E (subset_union_left.trans hUV.subset) inter_subset_left
  have bB7 : V ∩ eEh = {a, b} :=
    mD hV bx1 (subset_union_right.trans hUV.subset) inter_subset_left
  have cYE : V ∩ eEi = {a, b} :=
    mD hV e4E (subset_union_right.trans hUV.subset) inter_subset_left
  let arc : Bool × Bool → Set E := fun i => match i with
    | (false, false) => U
    | (false, true) => V
    | (true, false) => eEh
    | (true, true) => eEi
  let disk : Bool × Bool → Set E := fun i => match i with
    | (false, false) => d₀₀
    | (false, true) => d₀₁
    | (true, false) => d₁₀
    | (true, true) => d₁₁
  have aPM (i : Bool × Bool) : c8 ℝ (arc i) {a, b} := by
    rcases i with ⟨i, j⟩
    cases i <;> cases j
    · exact hU
    · exact hV
    · exact bx1
    · exact e4E
  have cxh : Pairwise (fun i j => arc i ∩ arc j = {a, b}) := by
    intro i j hij
    rcases i with ⟨i₀, i₁⟩
    rcases j with ⟨j₀, j₁⟩
    cases i₀ <;> cases i₁ <;> cases j₀ <;> cases j₁
    all_goals first
      | exact (hij rfl).elim
      | exact cpE
      | exact (inter_comm V U).trans cpE
      | exact dlc
      | exact (inter_comm eEh U).trans dlc
      | exact cox
      | exact (inter_comm eEi U).trans cox
      | exact bB7
      | exact (inter_comm eEh V).trans bB7
      | exact cYE
      | exact (inter_comm eEi V).trans cYE
      | exact rmx
      | exact (inter_comm eEi eEh).trans rmx
  have aSZ (i : Bool × Bool) : c8 (ℝ × ℝ) (disk i)
      (arc (false, i.2) ∪ arc (true, i.1)) := by
    rcases i with ⟨i, j⟩
    cases i <;> cases j
    · exact h₀₀
    · simpa only [arc, disk, union_comm] using h₀₁
    · exact h₁₀
    · simpa only [arc, disk, union_comm] using h₁₁
  have m6Z : Pairwise (fun i j =>
      disk i ∩ disk j ⊆ arc (false, i.2) ∪ arc (true, i.1)) := by
    intro i j hij
    have hmarks : ({a, b} : Set E) ⊆ arc (false, i.2) ∪ arc (true, i.1) :=
      (aPM (false, i.2)).1.trans subset_union_left
    rcases i with ⟨i₀, i₁⟩
    rcases j with ⟨j₀, j₁⟩
    cases i₀ <;> cases i₁ <;> cases j₀ <;> cases j₁
    all_goals first
      | exact (hij rfl).elim
      | exact koE.subset.trans subset_union_right
      | exact ((inter_comm d₀₁ d₀₀).trans koE).subset.trans subset_union_right
      | exact koF.subset.trans subset_union_right
      | exact ((inter_comm d₁₁ d₁₀).trans koF).subset.trans subset_union_right
      | exact cMW.subset.trans subset_union_left
      | exact ((inter_comm d₁₀ d₀₀).trans cMW).subset.trans subset_union_left
      | exact iPL.subset.trans subset_union_left
      | exact ((inter_comm d₁₁ d₀₁).trans iPL).subset.trans subset_union_left
      | exact rmw.subset.trans hmarks
      | exact ((inter_comm d₁₁ d₀₀).trans rmw).subset.trans hmarks
      | exact jov.subset.trans hmarks
      | exact ((inter_comm d₁₀ d₀₁).trans jov).subset.trans hmarks
  have abQ5 : (⋃ i, disk i) = frontier C := by
    rw [← oL]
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
  have abQ6 : eEh ∪ eEi = P.boundary ℝ := by
    ext x
    constructor
    · exact fun hx => hx.elim And.left And.left
    · intro hx
      rcases le_total 0 (A x) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  exact ⟨arc, disk, aPM, cxh, aSZ, m6Z,
    abQ5, hUV, abQ6, e4C, e4D⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abQR (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : Qh s) (hcv : Convex ℝ s)
    (hne : (interior s).Nonempty) (oD : K.space = frontier s)
    (hdim : Module.finrank ℝ E = 3) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (aFO : P.boundary ℝ ⊆ frontier s) (p : frontier s)
    (hp : (p : E) ∉ P.boundary ℝ) :
    ∃ D : Set E, c8 (ℝ × ℝ) D (P.boundary ℝ) ∧
      D ⊆ frontier s ∧ (p : E) ∉ D ∧
      interior ((Subtype.val : frontier s → E) ⁻¹' D) =
        (Subtype.val : frontier s → E) ⁻¹' (D \ P.boundary ℝ) := by
  obtain ⟨d, q, hd, hds, hPd, hpd, hopen⟩ :=
    K.egh hK hs hcv
      hne oD (F := ℝ × ℝ) (by simpa [Module.finrank_prod] using hdim)
      p P.bJ6 aFO hp
  obtain ⟨D, hD, hDd, hint⟩ := hd.abQS P hP hinj hPd
  refine ⟨D, hD, hDd.trans (sdiff_subset.trans hds), fun hx => hpd (hDd hx).1, ?_⟩
  exact rmu hds (hDd.trans sdiff_subset)
    sdiff_subset hopen (sdiff_subset.trans hDd) sdiff_subset hint
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E V : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa V] [Qc ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ}
theorem abIn
    (P : Polygon V (n + 3)) (hP : P.vH)
    (bOZ : Function.Injective P) (hdim : Module.finrank ℝ E = 2)
    {r tau c : ℝ} (hr : 0 < r) (kB : 0 < tau)
    {T S : Set V} (A : V → ℝ)
    (h : (E × ℝ) ≃ᴬ[ℝ] V) (hh : ∀ p, A (h p) = c + p.2)
    (G : (P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r) :
      Set (V × (ℝ × ℝ))) ≃ₜ T) (hG : G.f8)
    (bgb : ∀ p, A (G p) = c + (p : V × (ℝ × ℝ)).2.1)
    (e4h : ∀ p, (G p : V) ∈ S ↔ (p : V × (ℝ × ℝ)).2.2 = 0)
    (cUC : ∀ p : (P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r) :
      Set (V × (ℝ × ℝ))), (p : V × (ℝ × ℝ)).2 = 0 →
        (G p : V) = (p : V × (ℝ × ℝ)).1)
    (sW : S ∩ {x | |A x - c| ≤ tau} ⊆ T)
    {d : Set E} (hd : Qh d) :
    ∃ epsilon : ℝ, epsilon ∈ Ioo 0 (min r tau) ∧
      ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ Convex ℝ K.space ∧
        d ⊆ interior K.space ∧
        (∀ v ∈ P.boundary ℝ, (h.symm v).1 ∈ interior K.space) ∧
        ∃ e : (K.space ×ˢ Icc (-epsilon) epsilon : Set (E × ℝ)) ≃ₜ
            (K.space ×ˢ Icc (-epsilon) epsilon),
          e.f8 ∧
          (∀ p, (e p : E × ℝ).2 = (p : E × ℝ).2) ∧
          (∀ p : (K.space ×ˢ Icc (-epsilon) epsilon : Set (E × ℝ)),
            (p : E × ℝ).2 = 0 → e p = p) ∧
          (∀ p, (e p : E × ℝ) ∈ h ⁻¹' S ↔
            (p : E × ℝ).1 ∈ (fun v : V => (h.symm v).1) '' P.boundary ℝ) ∧
          (h ⁻¹' S) ∩ {p | p.2 ∈ Icc (-epsilon) epsilon} ⊆
            K.space ×ˢ Icc (-epsilon) epsilon := by
  obtain ⟨g, hg, ag6⟩ := hG
  let F : V × (ℝ × ℝ) → E × ℝ := h.symm ∘ g
  have hF : fF F
      (P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r)) :=
    hg.postcomp h.symm.toContinuousAffineMap
  have awv : InjOn F (P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r)) := by
    intro p hp q hq heq
    have hgeq : g p = g q := h.symm.injective heq
    have hGpq : G ⟨p, hp⟩ = G ⟨q, hq⟩ :=
      Subtype.ext ((ag6 ⟨p, hp⟩).trans (hgeq.trans (ag6 ⟨q, hq⟩).symm))
    exact congrArg Subtype.val (G.injective hGpq)
  have bph : ∀ p ∈ P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r),
      (F p).2 = p.2.1 := by
    intro p hp
    have ht := hh (h.symm (g p))
    rw [h.apply_symm_apply, ← ag6 ⟨p, hp⟩] at ht
    change (h.symm (g p)).2 = p.2.1
    rw [← ag6 ⟨p, hp⟩]
    exact add_left_cancel (ht.symm.trans (bgb ⟨p, hp⟩))
  have j8s : ∀ p ∈ P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r),
      F p ∈ h ⁻¹' S ↔ p.2.2 = 0 := by
    intro p hp
    change h (h.symm (g p)) ∈ S ↔ p.2.2 = 0
    rw [h.apply_symm_apply, ← ag6 ⟨p, hp⟩]
    exact e4h ⟨p, hp⟩
  have brA : (h ⁻¹' S) ∩ {p | p.2 ∈ Icc (-tau) tau} ⊆
      F '' (P.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r)) := by
    intro y hy
    have hyT : h y ∈ T := sW ⟨hy.1, by
      change |A (h y) - c| ≤ tau
      rw [hh, add_sub_cancel_left]
      exact abs_le.mpr hy.2⟩
    refine ⟨G.symm ⟨h y, hyT⟩, (G.symm ⟨h y, hyT⟩).property, ?_⟩
    change h.symm (g (G.symm ⟨h y, hyT⟩)) = y
    rw [← ag6, G.apply_symm_apply, h.symm_apply_apply]
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  have fxF (v : V) (hv : v ∈ P.boundary ℝ) : F (v, (0, 0)) = h.symm v := by
    change h.symm (g (v, (0, 0))) = h.symm v
    rw [← ag6 ⟨(v, (0, 0)), hv, hzero, hzero⟩, cUC _ rfl]
  obtain ⟨epsilon, hepsilon, K, hK, m4z, hdK, cg1,
    e, he, a5D, iYK, eyi⟩ :=
    abHF P hP bOZ hdim
      hr kB F hF awv bph hd
  have bxZ : epsilon ≤ r := (hepsilon.2.trans_le (min_le_left _ _)).le
  have gWS : epsilon ≤ tau := (hepsilon.2.trans_le (min_le_right _ _)).le
  obtain ⟨adi, m4D⟩ := abEp hr.le bxZ gWS
    F bph j8s brA (fun v hv => interior_subset (cg1 v hv))
    e a5D eyi
  have bgX : (fun v => (F (v, (0, 0))).1) '' P.boundary ℝ =
      (fun v : V => (h.symm v).1) '' P.boundary ℝ := by
    apply image_congr
    intro v hv
    exact congrArg Prod.fst (fxF v hv)
  refine ⟨epsilon, hepsilon, K, hK, m4z, hdK, ?_,
    e, he, a5D, iYK, ?_, m4D⟩
  · intro v hv
    simpa only [fxF v hv] using cg1 v hv
  · simpa only [bgX] using adi
end PoincareMT.aY.a3B
end
section
open Set Geometry
namespace Homeomorph
variable {E F V : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
theorem f8.iMW
    {s : Set E} {C : Set F} {e : s ≃ₜ frontier C} (he : e.f8)
    (hC : Qh C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ V + 1) (x : s) :
    ∃ d q : Set E, c8 V d q ∧ d ⊆ s ∧ (x : E) ∈ d \ q ∧
      IsOpen ((Subtype.val : s → E) ⁻¹' (d \ q)) := by
  have htri := he.symm
  obtain ⟨_, ⟨K, hK, hKC, _⟩, _⟩ := htri
  obtain ⟨p, hpx⟩ := hC.riK hcv hne (e x)
  have dZZ : (p : F) ∉ ({(e x : F)} : Set F) :=
    fun h => hpx (Subtype.ext (mem_singleton_iff.mp h))
  obtain ⟨D, Q, hD, hDC, kno, _, hopen⟩ :=
    K.egh hK hC hcv hne hKC
      hdim p (isCompact_singleton (x := (e x : F)))
      (singleton_subset_iff.mpr (e x).property) dZZ
  have hcopy := he
  obtain ⟨f, _, hf⟩ := hcopy
  let d := s ∩ f ⁻¹' D
  let q := s ∩ f ⁻¹' Q
  have hd : c8 V d q := he.dHT hD hDC hf
  have hx : (x : E) ∈ d \ q := by
    have hx' := kno (mem_singleton (e x : F))
    refine ⟨⟨x.property, ?_⟩, ?_⟩
    · change f x ∈ D
      rw [← hf]
      exact hx'.1
    · intro hxq
      apply hx'.2
      rw [hf x]
      exact hxq.2
  refine ⟨d, q, hd, inter_subset_left, hx, ?_⟩
  have heq : (Subtype.val : s → E) ⁻¹' (d \ q) =
      e ⁻¹' ((Subtype.val : frontier C → F) ⁻¹' (D \ Q)) := by
    ext y
    change (((y : E) ∈ s ∧ f y ∈ D) ∧ ¬ ((y : E) ∈ s ∧ f y ∈ Q)) ↔
      ((e y : F) ∈ D ∧ (e y : F) ∉ Q)
    simp only [y.property, true_and, hf]
  rw [heq]
  exact hopen.preimage e.continuous
end Homeomorph
end
section
open Set Metric Geometry Filter
open scoped Topology
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)
local notation "P2" => (ℝ × ℝ)
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qg E] {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
theorem aqk.gWY
    (T : aqk R D b) (p : T.disk.vertices)
    (ah0 : (p : E) ∈ frontier R) :
    ∃ f : E → P2, (T.boundary.jZ p).n9 f ∧
      InjOn f (T.boundary.jZ p).space ∧
      f p ∈ interior (f '' (T.boundary.jZ p).space) ∧
      ∀ x, f x = (((T.aB3 p).chart x).1.2, ((T.aB3 p).chart x).2) := by
  classical
  let H := (T.aB3 p).chart
  let S := T.boundary.jZ p
  have hpK : (p : E) ∈ T.ambient.vertices := T.aQa p.property
  have rhW : {(p : E)} ∈ T.ambient.faces := hpK
  have hpH : (p : E) ∈ H.source := T.bKr p
    ((T.ambient.jZ p).vertices_subset_space
      ⟨rhW, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
        using rhW⟩)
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
      apply Prod.ext
      · exact Prod.ext hz.symm rfl
      · rfl)
    (fun _ => rfl) ⟨p, ah0⟩
  have hSS : S.space ⊆ H.source := by
    apply Subset.trans ?_ (T.bKr p)
    exact SimplicialComplex.zV
      (fun s hs => ⟨T.boundary_le hs.1, T.boundary_le hs.2⟩)
  have hSF : S.space ⊆ frontier R :=
    (SimplicialComplex.zV
      (show S ≤ T.boundary from fun s hs => hs.1)).trans T.bh4.subset
  let f : E → P2 := fun x => rho (H x)
  have hf : S.n9 f :=
    (show S.n9 H from fun s hs =>
      T.bBx p s ⟨T.boundary_le hs.1, T.boundary_le hs.2⟩).postcomp
        rho.toContinuousAffineMap
  have hfi : InjOn f S.space := by
    intro x hx y hy hxy
    change ((H x).1.2, (H x).2) = ((H y).1.2, (H y).2) at hxy
    have amE := (cW.apply_mem_iff (hSS hx)).mpr (hSF hx)
    have hyzero := (cW.apply_mem_iff (hSS hy)).mpr (hSF hy)
    apply H.injOn (hSS hx) (hSS hy)
    apply Prod.ext
    · apply Prod.ext
      · exact amE.trans hyzero.symm
      · exact congrArg (fun z : P2 => z.1) hxy
    · exact congrArg (fun z : P2 => z.2) hxy
  have hpF : (p : E) ∈ T.boundary.vertices := by
    obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.mp
      (T.bh4.symm.subset ah0)
    have mNA := (T.ambient.vertex_mem_convexHull_iff hpK (T.boundary_le hs)).mp hps
    exact T.boundary.ala hs mNA
  obtain ⟨r, hr, hrS⟩ := T.boundary.b3e
    (T.finite.subset T.boundary_le) hpF
  have hcont : ContinuousAt (Subtype.val : frontier R → E) ⟨p, ah0⟩ :=
    continuous_subtype_val.continuousAt
  have hN : (Subtype.val ⁻¹' S.space : Set (frontier R)) ∈ 𝓝 ⟨p, ah0⟩ := by
    apply Filter.mem_of_superset
      (hcont.preimage_mem_nhds (ball_mem_nhds (p : E) hr))
    intro x hx
    exact hrS ⟨T.bh4.symm.subset x.property, hx⟩
  have hpq : (⟨p, ah0⟩ : frontier R) ∈ q.source := by
    rw [hqs]
    exact hpH
  have aEo : q ⟨p, ah0⟩ ∈ interior (q '' (Subtype.val ⁻¹' S.space)) :=
    mem_interior_iff_mem_nhds.mpr (q.image_mem_nhds hpq hN)
  have himage : q '' (Subtype.val ⁻¹' S.space) ⊆ f '' S.space := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (abR x).symm⟩
  refine ⟨f, hf, hfi, ?_, fun _ => rfl⟩
  have hint := interior_mono himage aEo
  rwa [abR ⟨p, ah0⟩] at hint
variable [FiniteDimensional ℝ E]
theorem aqk.abFr
    (T : aqk R D b) {s : Finset E}
    (hsD : s ∈ T.disk.faces) (hsF : s ∈ T.boundary.faces) (hscard : s.card = 2) :
    {t : Finset E | t ∈ T.boundary.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
  classical
  obtain ⟨p, hps⟩ := T.disk.nonempty_of_mem_faces hsD
  have hpD := T.disk.ala hsD hps
  have hpF := T.boundary.ala hsF hps
  have ah0 := T.bh4.subset (T.boundary.vertices_subset_space hpF)
  obtain ⟨f, hf, hi, hint, _⟩ := T.gWY ⟨p, hpD⟩ ah0
  let S := T.boundary.jZ p
  have hsS : s ∈ S.faces := ⟨hsF, by simpa only [Finset.insert_eq_of_mem hps] using hsF⟩
  let J := hf.afc hi
  have hJ := hf.apx hi (SimplicialComplex.bnr
    (T.finite.subset T.boundary_le) p)
  have hsJ : s.image f ∈ J.faces := by
    rw [hf.aq0]
    exact ⟨s, hsS, rfl⟩
  have dH3 : (s.image f).card = Module.finrank ℝ P2 := by
    simpa [hscard] using Finset.card_image_iff.mpr (hi.mono (S.subset_space hsS))
  have aMk : f p ∈ interior J.space := by
    rw [hf.akX]
    exact hint
  have hcount := J.coY hJ hsJ dH3
    ⟨f p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), aMk⟩
  rw [hf.bYK hi hsS] at hcount
  have ace : S.aaQ s = T.boundary.aaQ s := by
    simpa only [SimplicialComplex.bUL] using
      T.boundary.coZ (Finset.singleton_subset_iff.mpr hps)
  rw [ace, T.boundary.a7d, hscard] at hcount
  exact hcount
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qg E] {R D : Set E} {b : Cube ≃ₜ D}
structure cjl
    (T : aqk R D b) (c : E ≃ᴬ[ℝ] V) where
  weight : T.disk.vertices → ℝ
  nonzero : ∀ p, weight p ≠ 0
  alignment : ∀ (p : T.disk.vertices) (s u : Finset E), s ∈ T.disk.faces →
    s.card = 3 → (p : E) ∈ s → u ∈ T.ambient.faces → u.card = 4 → s ⊆ u →
    ∀ (P : V2 →ᴬ[ℝ] E), Function.Injective P →
      (∀ x ∈ convexHull ℝ (s : Set E), P (T.inverse x) = x) →
      ∀ w ∈ convexHull ℝ (u : Set E), ((T.aB3 p).chart w).2 ≠ 0 →
        0 < dhI (c.toAffineEquiv.toAffineMap.comp P.toAffineMap) (c w) *
          (weight p * ((T.aB3 p).chart w).2)
theorem aqk.abFe
    [FiniteDimensional ℝ E] (T : aqk R D b)
    (hb : b.f8) (c : E ≃ᴬ[ℝ] V) :
    Nonempty (cjl T c) := by
  classical
  choose δ hδ aRQ using fun p => T.abFf hb p c
  exact ⟨⟨δ, hδ, aRQ⟩⟩
variable {T : aqk R D b} {c : E ≃ᴬ[ℝ] V}
noncomputable def cjl.height
    (O : cjl T c) (p : T.disk.vertices) (x : E) : ℝ :=
  O.weight p * ((T.aB3 p).chart x).2
theorem cjl.height_eq_zero_iff
    (O : cjl T c) (p : T.disk.vertices)
    {x : E} (hx : x ∈ (T.aB3 p).chart.source) (hxR : x ∈ R) :
    O.height p x = 0 ↔ x ∈ D := by
  rw [cjl.height, mul_eq_zero, or_iff_right (O.nonzero p)]
  rcases (T.aB3 p).model with ⟨_, adH⟩ | ⟨wD, adH⟩
  · exact (adH x hx).symm
  · have hR := (wD x hx).mp hxR
    exact ⟨fun h => (adH x hx).mpr ⟨hR, h⟩,
      fun h => ((adH x hx).mp h).2⟩
theorem cjl.erF
    (O : cjl T c) (p : T.disk.vertices) :
    ContinuousOn (O.height p) (T.aB3 p).chart.source :=
  continuousOn_const.mul ((T.aB3 p).chart.continuousOn_toFun.snd)
theorem cjl.m3w
    [FiniteDimensional ℝ E] (O : cjl T c)
    (p q : T.disk.vertices) {s u : Finset E} (hs : s ∈ T.disk.faces)
    (hsc : s.card = 3) (hps : (p : E) ∈ s) (hqs : (q : E) ∈ s)
    (hu : u ∈ T.ambient.faces) (huc : u.card = 4) (hsu : s ⊆ u)
    {w : E} (hw : w ∈ convexHull ℝ (u : Set E))
    (hp : ((T.aB3 p).chart w).2 ≠ 0) (hq : ((T.aB3 q).chart w).2 ≠ 0) :
    0 < O.height p w * O.height q w := by
  obtain ⟨P, hPi, hP, _, _⟩ := T.rhQ hs hsc
  have h1 := O.alignment p s u hs hsc hps hu huc hsu P hPi hP w hw hp
  have h2 := O.alignment q s u hs hsc hqs hu huc hsu P hPi hP w hw hq
  let n := dhI (c.toAffineEquiv.toAffineMap.comp P.toAffineMap) (c w)
  have hn : n ≠ 0 := by
    intro hn
    change 0 < n * O.height p w at h1
    rw [hn, zero_mul] at h1
    exact lt_irrefl _ h1
  have hpos : 0 < (n * n) * (O.height p w * O.height q w) := by
    have h := mul_pos h1 h2
    change 0 < (n * O.height p w) * (n * O.height q w) at h
    convert h using 1; ring
  exact (mul_pos_iff_of_pos_left (mul_self_pos.mpr hn)).mp hpos
theorem cjl.rhO
    [FiniteDimensional ℝ E]
    {F : Type*} [Qa F] [Qc ℝ F]
    (O : cjl T c) (p q : T.disk.vertices)
    {B Q : Set E} (hB : c8 F B Q)
    (hBR : B ⊆ R) (hBS : B ⊆ (T.aB3 q).chart.source)
    (hBD : B ∩ D ⊆ Q)
    {s u : Finset E} (hs : s ∈ T.disk.faces) (hsc : s.card = 3)
    (hps : (p : E) ∈ s) (hqs : (q : E) ∈ s)
    (hu : u ∈ T.ambient.faces) (huc : u.card = 4) (hsu : s ⊆ u)
    {w : E} (hwB : w ∈ B) (hw : w ∈ convexHull ℝ (u : Set E))
    (hp : 0 < O.height p w) (hwD : w ∉ D) :
    MapsTo (O.height q) B (Ici 0) := by
  have hp0 : ((T.aB3 p).chart w).2 ≠ 0 := by
    intro h
    change 0 < O.weight p * ((T.aB3 p).chart w).2 at hp
    rw [h, mul_zero] at hp
    exact lt_irrefl _ hp
  have hq0 : ((T.aB3 q).chart w).2 ≠ 0 := by
    intro h
    apply hwD
    apply (O.height_eq_zero_iff q (hBS hwB) (hBR hwB)).mp
    exact mul_eq_zero_of_right _ h
  have hpos := O.m3w p q hs hsc hps hqs hu huc hsu hw hp0 hq0
  have hqpos : 0 < O.height q w := (mul_pos_iff_of_pos_left hp).mp hpos
  apply hB.eDH (O.height q)
    ((O.erF q).mono hBS)
  · intro x hx
    exact hBD ⟨hx.1, (O.height_eq_zero_iff q (hBS hx.1) (hBR hx.1)).mp hx.2⟩
  · exact ⟨w, hwB, hqpos⟩
theorem cjl.rhP
    [FiniteDimensional ℝ E]
    {F : Type*} [Qa F] [Qc ℝ F]
    (O : cjl T c) (p q : T.disk.vertices)
    {B Q : Set E} (hB : c8 F B Q)
    (hBR : B ⊆ R) (hBS : B ⊆ (T.aB3 q).chart.source)
    (hBD : B ∩ D ⊆ Q)
    {s u : Finset E} (hs : s ∈ T.disk.faces) (hsc : s.card = 3)
    (hps : (p : E) ∈ s) (hqs : (q : E) ∈ s)
    (hu : u ∈ T.ambient.faces) (huc : u.card = 4) (hsu : s ⊆ u)
    {w : E} (hwB : w ∈ B) (hw : w ∈ convexHull ℝ (u : Set E))
    (hp : O.height p w < 0) (hwD : w ∉ D) :
    MapsTo (O.height q) B (Iic 0) := by
  have hp0 : ((T.aB3 p).chart w).2 ≠ 0 := by
    intro h
    change O.weight p * ((T.aB3 p).chart w).2 < 0 at hp
    rw [h, mul_zero] at hp
    exact lt_irrefl _ hp
  have hq0 : ((T.aB3 q).chart w).2 ≠ 0 := by
    intro h
    apply hwD
    apply (O.height_eq_zero_iff q (hBS hwB) (hBR hwB)).mp
    exact mul_eq_zero_of_right _ h
  have hpos := O.m3w p q hs hsc hps hqs hu huc hsu hw hp0 hq0
  have dxX : O.height q w < 0 := by
    by_contra hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hp.le (le_of_not_gt hn))) hpos
  apply hB.eiE (O.height q)
    ((O.erF q).mono hBS)
  · intro x hx
    exact hBD ⟨hx.1, (O.height_eq_zero_iff q (hBS hx.1) (hBR hx.1)).mp hx.2⟩
  · exact ⟨w, hwB, dxX⟩
theorem cjl.m3u
    (O : cjl T c) (p q : T.disk.vertices)
    {S : Set E} (hSR : S ⊆ R)
    (hSp : S ⊆ (T.aB3 p).chart.source) (hSq : S ⊆ (T.aB3 q).chart.source)
    (hpos : MapsTo (O.height q) (S ∩ {x | 0 ≤ O.height p x}) (Ici 0))
    (hneg : MapsTo (O.height q) (S ∩ {x | O.height p x ≤ 0}) (Iic 0)) :
    S ∩ {x | 0 ≤ O.height p x} = S ∩ {x | 0 ≤ O.height q x} := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨hx.1, hpos hx⟩
  · rintro x ⟨hxS, hxq⟩
    refine ⟨hxS, ?_⟩
    by_contra hn
    have hxp : O.height p x < 0 := lt_of_not_ge hn
    have hzq : O.height q x = 0 := le_antisymm (hneg ⟨hxS, hxp.le⟩) hxq
    have hxD := (O.height_eq_zero_iff q (hSq hxS) (hSR hxS)).mp hzq
    have hzp := (O.height_eq_zero_iff p (hSp hxS) (hSR hxS)).mpr hxD
    rw [hzp] at hxp
    exact lt_irrefl _ hxp
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
private theorem abGG {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ∃ r : ℝ → ℝ, fF r I ∧ StrictMonoOn r I ∧ r '' I = J ∧
      r 0 = θ ∧ r (-1) = 0 ∧ r 1 = 1 := by
  let r : ℝ → ℝ := fun t => if t ≤ 0 then θ * (t + 1) else θ + (1 - θ) * t
  let l : ℝ →ᴬ[ℝ] ℝ := θ •
    (ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ 1)
  let u : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ θ +
    (1 - θ) • ContinuousAffineMap.id ℝ ℝ
  have abGH : fF r (Icc (-1 : ℝ) 0) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
      aa2 (show (-1 : ℝ) < 0 by norm_num)
    apply (show fF l (Icc (-1 : ℝ) 0) from
      ⟨K, hK, hKs, K.wY l⟩).congr
    intro x hx
    change θ * (x + 1) = r x
    simp only [r, if_pos hx.2]
  have abGI : fF r J := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
      aa2 (show (0 : ℝ) < 1 by norm_num)
    apply (show fF u J from
      ⟨K, hK, hKs, K.wY u⟩).congr
    intro x hx
    change θ + (1 - θ) * x = r x
    by_cases h : x ≤ 0
    · have hx0 : x = 0 := le_antisymm h hx.1
      simp only [r, hx0, zero_add, mul_one, mul_zero, add_zero, le_refl, if_true]
    · simp only [r, if_neg h]
  have hcover : Icc (-1 : ℝ) 0 ∪ J = I := by
    ext x
    simp only [mem_union, mem_Icc]
    constructor
    · rintro (h | h) <;> constructor <;> linarith
    · intro h
      exact (le_total x 0).elim (fun ht => Or.inl ⟨h.1, ht⟩) (fun ht => Or.inr ⟨ht, h.2⟩)
  have hPL : fF r I := by
    rw [← hcover]
    exact bJZ abGH abGI
  have hmono : StrictMonoOn r I := by
    intro x _ y _ hxy
    dsimp only [r]
    split_ifs with hx hy hy
    · nlinarith [mul_pos hθ.1 (sub_pos.mpr hxy)]
    · have hy0 : 0 < y := lt_of_not_ge hy
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ.1.le hx,
        mul_pos (sub_pos.mpr hθ.2) hy0]
    · exact False.elim (hx (hxy.le.trans hy))
    · nlinarith [mul_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hxy)]
  have hzero : r 0 = θ := by simp [r]
  have aec : r (-1) = 0 := by norm_num [r]
  have aeB : r 1 = 1 := by norm_num [r]
  have himage : r '' I = J := by
    have h := hPL.continuousOn.image_Icc_of_monotoneOn
      (show (-1 : ℝ) ≤ 1 by norm_num) hmono.monotoneOn
    simpa only [aec, aeB] using h
  exact ⟨r, hPL, hmono, himage, hzero, aec, aeB⟩
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem riL {N : Set E} {cn cs cp : E}
    (hN : c8 ℝ N {cn, cp}) (f : E → ℝ)
    (hf : ContinuousOn f N) (hzero : N ∩ {x | f x = 0} = {cs})
    (hn : f cn < 0) (hp : 0 < f cp) :
    ∃ F : ℝ → E, fF F I ∧ InjOn F I ∧ F '' I = N ∧
      F 0 = cs ∧ F (-1) = cn ∧ F 1 = cp ∧
      (∀ t ∈ I, 0 ≤ f (F t) ↔ 0 ≤ t) ∧
      ∀ t ∈ I, f (F t) ≤ 0 ↔ t ≤ 0 := by
  have hcs : cs ∈ N := (hzero.symm.subset rfl).1
  have m3S : f cs = 0 := (hzero.symm.subset rfl).2
  have hncp : cn ≠ cp := by intro h; rw [h] at hn; exact (not_lt_of_ge hp.le hn)
  obtain ⟨e, he, he0, he1⟩ := hN.aDH hncp
  obtain ⟨g, hg, heval⟩ := he
  have hgi : InjOn g J := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((heval ⟨x, hx⟩).trans (hxy.trans (heval ⟨y, hy⟩).symm))))
  have ax9 : g '' J = N := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact (heval ⟨t, ht⟩) ▸ (e ⟨t, ht⟩).property
    · intro x hx
      refine ⟨e.symm ⟨x, hx⟩, (e.symm ⟨x, hx⟩).property, ?_⟩
      exact (heval _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))
  have hg0 : g 0 = cn := (heval ⟨0, by norm_num⟩).symm.trans he0
  have hg1 : g 1 = cp := (heval ⟨1, by norm_num⟩).symm.trans he1
  let θ : ℝ := e.symm ⟨cs, hcs⟩
  have hθ : θ ∈ J := (e.symm ⟨cs, hcs⟩).property
  have hgθ : g θ = cs :=
    (heval _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨cs, hcs⟩))
  have riM : 0 < θ := by
    by_contra h
    have ht : θ = 0 := le_antisymm (le_of_not_gt h) hθ.1
    have heq : cn = cs := hg0.symm.trans (ht ▸ hgθ)
    rw [heq, m3S] at hn
    exact lt_irrefl _ hn
  have bBK : θ < 1 := by
    by_contra h
    have ht : θ = 1 := le_antisymm hθ.2 (le_of_not_gt h)
    have heq : cp = cs := hg1.symm.trans (ht ▸ hgθ)
    rw [heq, m3S] at hp
    exact lt_irrefl _ hp
  have hleft : Icc 0 θ ⊆ J := fun _ hx => ⟨hx.1, hx.2.trans hθ.2⟩
  have hright : Icc θ 1 ⊆ J := fun _ hx => ⟨hθ.1.trans hx.1, hx.2⟩
  have riN : c8 ℝ (g '' Icc 0 θ) {cn, cs} := by
    simpa only [image_pair, hg0, hgθ] using
      (aa2 riM).aqT hg hleft hgi
  have riO : c8 ℝ (g '' Icc θ 1) {cs, cp} := by
    simpa only [image_pair, hgθ, hg1] using
      (aa2 bBK).aqT hg hright hgi
  have gb2 : g '' Icc 0 θ ⊆ N := (image_mono hleft).trans ax9.subset
  have gb3 : g '' Icc θ 1 ⊆ N := (image_mono hright).trans ax9.subset
  have riP : MapsTo f (g '' Icc 0 θ) (Iic 0) := by
    apply riN.eiE f (hf.mono gb2)
    · exact fun x hx => Or.inr (hzero.subset ⟨gb2 hx.1, hx.2⟩)
    · exact ⟨cn, riN.1 (Or.inl rfl), hn⟩
  have riQ : MapsTo f (g '' Icc θ 1) (Ici 0) := by
    apply riO.eDH f (hf.mono gb3)
    · exact fun x hx => Or.inl (hzero.subset ⟨gb3 hx.1, hx.2⟩)
    · exact ⟨cp, riO.1 (Or.inr rfl), hp⟩
  have aLD (t : ℝ) (ht : t ∈ J) : f (g t) = 0 ↔ t = θ := by
    constructor
    · intro hz
      have heq : g t = cs := hzero.subset ⟨ax9.subset ⟨t, ht, rfl⟩, hz⟩
      exact hgi ht hθ (heq.trans hgθ.symm)
    · rintro rfl
      rw [hgθ, m3S]
  have cRw (t : ℝ) (ht : t ∈ J) : 0 ≤ f (g t) ↔ θ ≤ t := by
    constructor
    · intro h
      by_contra hnle
      have hlt : t < θ := lt_of_not_ge hnle
      have hneg : f (g t) ≤ 0 := riP ⟨t, ⟨ht.1, hlt.le⟩, rfl⟩
      exact hlt.ne ((aLD t ht).mp (le_antisymm hneg h))
    · intro h
      exact riQ ⟨t, ⟨h, ht.2⟩, rfl⟩
  have cE3 (t : ℝ) (ht : t ∈ J) : f (g t) ≤ 0 ↔ t ≤ θ := by
    constructor
    · intro h
      by_contra hnle
      have hlt : θ < t := lt_of_not_ge hnle
      have hpos : 0 ≤ f (g t) := riQ ⟨t, ⟨hlt.le, ht.2⟩, rfl⟩
      exact hlt.ne' ((aLD t ht).mp (le_antisymm h hpos))
    · intro h
      exact riP ⟨t, ⟨ht.1, h⟩, rfl⟩
  obtain ⟨r, hr, cOs, aNN, hr0, hrn, hrp⟩ :=
    abGG ⟨riM, bBK⟩
  have hrJ : MapsTo r I J := fun t ht => aNN.subset ⟨t, ht, rfl⟩
  have h0 : (0 : ℝ) ∈ I := by norm_num
  refine ⟨g ∘ r, hg.comp hr hrJ, hgi.comp cOs.injOn hrJ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, aNN, ax9]
  · exact (congrArg g hr0).trans hgθ
  · exact (congrArg g hrn).trans hg0
  · exact (congrArg g hrp).trans hg1
  · intro t ht
    change 0 ≤ f (g (r t)) ↔ 0 ≤ t
    rw [cRw (r t) (hrJ ht), ← hr0]
    constructor
    · intro h
      by_contra hnle
      exact not_lt_of_ge h (cOs ht h0 (lt_of_not_ge hnle))
    · exact fun h => cOs.monotoneOn h0 ht h
  · intro t ht
    change f (g (r t)) ≤ 0 ↔ t ≤ 0
    rw [cE3 (r t) (hrJ ht), ← hr0]
    constructor
    · intro h
      by_contra hnle
      exact not_lt_of_ge h (cOs h0 ht (lt_of_not_ge hnle))
    · exact fun h => cOs.monotoneOn ht h0 h
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qg E] {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
theorem aqk.m3I
    (T : aqk R D b) (p : T.disk.vertices)
    (ah0 : (p : E) ∉ frontier R) :
    (T.aiQ p).space ⊆ interior R := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.boundary.faces := (T.finite.subset T.boundary_le).fintype
  let N := T.aiQ p
  obtain ⟨_, hpN, ab8, hsource, _⟩ := T.dhH p
  have oD : N.space ∩ frontier R = ∅ := by
    have hnot : {(p : E)} ∉ T.boundary.faces := by
      intro hp
      exact ah0 (T.bh4.subset (T.boundary.vertices_subset_space hp))
    calc
      N.space ∩ frontier R = N.space ∩ T.boundary.space :=
        congrArg (fun S => N.space ∩ S) T.bh4.symm
      _ = (T.boundary.m6 {(p : E)}).space :=
        T.ambient.aQO
          T.boundary T.boundary_le {(p : E)}
      _ = ∅ := T.boundary.bh1
        (Finset.singleton_nonempty _) hnot
  have abGl : N.ags {(p : E)} = N.jZ p := by
    ext s
    change (s ∈ N.faces ∧ {(p : E)} ∪ s ∈ N.faces) ↔
      (s ∈ N.faces ∧ insert (p : E) s ∈ N.faces)
    rw [Finset.singleton_union]
  have hconv : StarConvex ℝ (p : E) N.space := by
    have m3d : N.jZ p = N := ab8
    have h := N.gWB {(p : E)} (p := (p : E)) (by
      simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff])
    simpa only [abGl, m3d] using h
  have hpS : (p : E) ∈ N.space := N.vertices_subset_space hpN
  have cTv := hsource hpS
  have hpD := T.beI.subset (T.disk.vertices_subset_space p.property)
  have hpR : (p : E) ∈ R := by
    rcases (T.aB3 p).model with ⟨lU, _⟩ | ⟨wD, aj9⟩
    · exact interior_subset (lU cTv)
    · exact (wD p cTv).mpr ((aj9 p cTv).mp hpD).1
  have aMk : (p : E) ∈ interior R := by
    by_contra hnot
    exact ah0 ⟨subset_closure hpR, hnot⟩
  apply (hconv.isPathConnected hpS).isConnected.isPreconnected.aTT
    isOpen_interior
  · apply Set.disjoint_left.mpr
    intro x ag8 hxN
    exact oD.subset ⟨hxN, frontier_interior_subset ag8⟩
  · exact ⟨p, hpS, aMk⟩
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace PoincareMT.aY.cE5
variable {X E F : Type*} [Qd X]
  [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
  {D S : Set X} {eps : ℝ} {g : S × Ico (0 : ℝ) eps → X}
theorem abJK (c : cE5 (E := E) (D := D) g)
    (a q : (ℝ × E) ≃ᴬ[ℝ] F) (f : Qb X F)
    (lV : (c.original.transHomeomorph a.toHomeomorph).symm.trans f ∈
      jz F)
    (hD : IsClosed D) (hg : ∀ p, g p ∈ D) :
    (c.chart.transHomeomorph q.toHomeomorph).symm.trans
      (f.restrOpen Dᶜ hD.isOpen_compl) ∈ jz F := by
  let B := c.original.transHomeomorph a.toHomeomorph
  let H := c.chart.transHomeomorph q.toHomeomorph
  let T := B.symm.trans f
  let Hf := H.symm.trans (f.restrOpen Dᶜ hD.isOpen_compl)
  let k : F →ᴬ[ℝ] F := a.toContinuousAffineMap.comp q.symm.toContinuousAffineMap
  have hT : k7 T T.source :=
    (amL _).mp lV
  have hpoint (p : F) (hp : p ∈ Hf.source) :
      k p ∈ T.source ∧ T (k p) = Hf p := by
    have hpq : q.symm p ∈ c.chart.target := hp.1
    have hx : c.chart.symm (q.symm p) ∈ c.chart.source := c.chart.map_target hpq
    have hxnot : c.chart.symm (q.symm p) ∉ D := hp.2.2
    have ht : 0 ≤ (q.symm p).1 := by
      by_contra hn
      apply hxnot
      apply (c.side hg _ hx).mpr
      rw [c.chart.right_inv hpq]
      exact (lt_of_not_ge hn).le
    have hinv := c.knJ (q.symm p) hpq ht
    have hpB : q.symm p ∈ c.original.target := c.rectangle (c.target.subset hpq)
    have aVs : B.symm (k p) = c.original.symm (q.symm p) := by
      change c.original.symm (a.symm (a (q.symm p))) = _
      rw [a.symm_apply_apply]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change a.symm (a (q.symm p)) ∈ c.original.target
      rw [a.symm_apply_apply]
      exact hpB
    · change B.symm (k p) ∈ f.source
      rw [aVs, ← hinv]
      exact hp.2.1
    · change f (B.symm (k p)) = f (c.chart.symm (q.symm p))
      rw [aVs, hinv]
  have hpre := hT.comp (adV k isOpen_univ)
  apply (amL _).mpr
  apply (hpre.mono Hf.open_source (fun p hp => ⟨mem_univ _, (hpoint p hp).1⟩)).congr
  intro p hp
  exact (hpoint p hp).2
end PoincareMT.aY.cE5
end
section
open Set
namespace PoincareMT.aY.cE5
variable {X E : Type*} [Qd X] [Qa E]
  {D S : Set X} {eps : ℝ} {g : S × Ico (0 : ℝ) eps → X}
  (c d : cE5 (E := E) (D := D) g)
theorem kn2 (hg : ∀ p, g p ∈ D)
    (p : ℝ × E) (hp : p ∈ (c.chart.symm.trans d.chart).source) (ht : 0 ≤ p.1) :
    p ∈ (c.original.symm.trans d.original).source ∧
      (c.chart.symm.trans d.chart) p = (c.original.symm.trans d.original) p := by
  let x := c.chart.symm p
  let q := d.chart x
  have hx : x ∈ c.chart.source := c.chart.map_target hp.1
  have hxnot : x ∉ interior D := by
    intro hxD
    have h := (c.m4T hg x hx).mp hxD
    change (c.chart (c.chart.symm p)).1 < 0 at h
    rw [c.chart.right_inv hp.1] at h
    exact not_lt_of_ge ht h
  have hq : q ∈ d.chart.target := d.chart.map_source hp.2
  have hqt : 0 ≤ q.1 := le_of_not_gt fun h => hxnot ((d.m4T hg x hp.2).mpr h)
  obtain ⟨hxB, hcp⟩ := c.rjJ p hp.1 ht
  obtain ⟨hxB', hdq⟩ := d.rjJ q hq hqt
  have hqx : d.chart.symm q = x := d.chart.left_inv hp.2
  rw [hqx] at hxB' hdq
  have bO3 := c.knJ p hp.1 ht
  refine ⟨⟨c.rectangle (c.target.subset hp.1), ?_⟩, ?_⟩
  · change c.original.symm p ∈ d.original.source
    rw [← bO3]
    exact hxB'
  · change q = d.original (c.original.symm p)
    rw [← bO3]
    exact hdq.symm
theorem m5K (hg : ∀ p, g p ∈ D) (hinj : Function.Injective g)
    (p : ℝ × E) (hp : p ∈ (c.chart.symm.trans d.chart).source) (ht : p.1 ≤ 0) :
    (0, p.2) ∈ (c.original.symm.trans d.original).source ∧
      (c.chart.symm.trans d.chart) p =
        (p.1, ((c.original.symm.trans d.original) (0, p.2)).2) := by
  let x := c.chart.symm p
  let q := d.chart x
  have hx : x ∈ c.chart.source := c.chart.map_target hp.1
  have hxD : x ∈ D := by
    apply (c.side hg x hx).mpr
    change (c.chart (c.chart.symm p)).1 ≤ 0
    rw [c.chart.right_inv hp.1]
    exact ht
  have hqt : q.1 ≤ 0 := (d.side hg x hp.2).mp hxD
  have hq : q ∈ d.chart.target := d.chart.map_source hp.2
  obtain ⟨tc, htc, _, hcx⟩ := c.knG p hp.1 ht
  obtain ⟨td, htd, _, hdx⟩ := d.knG q hq hqt
  have hqx : d.chart.symm q = x := d.chart.left_inv hp.2
  rw [hqx] at hdx
  have hpair : (c.boundary.symm p.2, tc) = (d.boundary.symm q.2, td) :=
    hinj (hcx.symm.trans hdx)
  have hbase : c.boundary.symm p.2 = d.boundary.symm q.2 := congrArg Prod.fst hpair
  have ahb : (tc : ℝ) = (td : ℝ) := congrArg (fun u => (u.2 : ℝ)) hpair
  rw [htc, htd] at ahb
  have fO : q.1 = p.1 := (neg_injective ahb).symm
  have m5L : p.2 ∈ c.boundary.target :=
    c.m4S (c.target.subset hp.1).2
  have m5M : q.2 ∈ d.boundary.target :=
    d.m4S (d.target.subset hq).2
  have hpzero : (0, p.2) ∈ c.original.target := by
    rw [c.knH] at m5L
    exact m5L
  have ajO : (0, q.2) ∈ d.original.target := by
    rw [d.knH] at m5M
    exact m5M
  have hzero : c.original.symm (0, p.2) = d.original.symm (0, q.2) := by
    rw [← c.knF p.2 m5L, ← d.knF q.2 m5M, hbase]
  have hT : (c.original.symm.trans d.original) (0, p.2) = (0, q.2) := by
    change d.original (c.original.symm (0, p.2)) = (0, q.2)
    rw [hzero, d.original.right_inv ajO]
  refine ⟨⟨hpzero, ?_⟩, ?_⟩
  · change c.original.symm (0, p.2) ∈ d.original.source
    rw [hzero]
    exact d.original.map_target ajO
  · change q = (p.1, ((c.original.symm.trans d.original) (0, p.2)).2)
    rw [hT]
    exact Prod.ext fO rfl
end PoincareMT.aY.cE5
end
section
open Set Geometry
namespace PoincareMT.aY.cE5
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "M" => (ℝ × V2)
variable {X ι : Type*} [Qd X]
  {D S : Set X} {eps : ℝ} {g : S × Ico (0 : ℝ) eps → X}
theorem abI3 (c : cE5 (E := V2) (D := D) g)
    {e : ι → Qb X V3} (s : oG e S)
    (a q : M ≃ᴬ[ℝ] V3) (C : Qb X V3)
    (lV : ∀ i, (e i).symm.trans
      (c.original.transHomeomorph a.toHomeomorph) ∈ jz V3)
    (hg : ∀ p, g p ∈ D) (hC : C.source = interior D)
    (ad6 : ∀ p, C (g p) =
      cjm ((s.parametrization.symm p.1 : V3), (p.2 : ℝ))) :
    (c.chart.transHomeomorph q.toHomeomorph).symm.trans C ∈ jz V3 := by
  let B := c.original.transHomeomorph a.toHomeomorph
  let H := c.chart.transHomeomorph q.toHomeomorph
  let Z : M →L[ℝ] M :=
    (0 : M →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ V2)
  let z : V3 →ᴬ[ℝ] V3 := a.toContinuousAffineMap.comp
    (Z.toContinuousAffineMap.comp q.symm.toContinuousAffineMap)
  let depth : V3 →ᴬ[ℝ] ℝ :=
    (-(ContinuousLinearMap.fst ℝ ℝ V2).toContinuousAffineMap).comp q.symm.toContinuousAffineMap
  have hzt : MapsTo z (H.symm.trans C).source B.target := by
    intro p hp
    have hpq : q.symm p ∈ c.chart.target := hp.1
    have hz : (q.symm p).2 ∈ c.arn := (c.target.subset hpq).2
    change a.symm (a (0, (q.symm p).2)) ∈ c.original.target
    rw [a.symm_apply_apply]
    exact c.rectangle ⟨⟨neg_lt_zero.mpr c.radius_pos, c.radius_pos⟩, hz⟩
  have aVs (p : V3) : B.symm (z p) = c.original.symm (0, (q.symm p).2) := by
    change c.original.symm (a.symm (a (0, (q.symm p).2))) = _
    rw [a.symm_apply_apply]
  have hpoint (p : V3) (hp : p ∈ (H.symm.trans C).source) :
      B.symm (z p) = (c.boundary.symm (q.symm p).2 : X) := by
    rw [aVs]
    exact (c.knF _ (c.m4S
      (c.target.subset hp.1).2)).symm
  have himage : ∀ p ∈ (H.symm.trans C).source, B.symm (z p) ∈ S := by
    intro p hp
    rw [hpoint p hp]
    exact (c.boundary.symm (q.symm p).2).property
  apply s.abI4 B H C lV z depth hzt himage
  intro p hp
  have hpq : q.symm p ∈ c.chart.target := hp.1
  have hxD : c.chart.symm (q.symm p) ∈ interior D := hC.subset hp.2
  have abH : (q.symm p).1 < 0 := by
    have h := (c.m4T hg _ (c.chart.map_target hpq)).mp hxD
    rw [c.chart.right_inv hpq] at h
    exact h
  obtain ⟨t, ht, _, hval⟩ := c.knG (q.symm p) hpq abH.le
  have hs : (⟨B.symm (z p), himage p hp⟩ : S) = c.boundary.symm (q.symm p).2 :=
    Subtype.ext (hpoint p hp)
  change C (c.chart.symm (q.symm p)) =
    cjm ((s.parametrization.symm ⟨B.symm (z p), himage p hp⟩ : V3), depth p)
  rw [hval, ad6, hs]
  apply congrArg cjm
  apply Prod.ext
  · rfl
  · exact ht
end PoincareMT.aY.cE5
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
def auW : TopologicalSpace.Opens cZ :=
  ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
theorem coF : Nonempty auW :=
  ⟨⟨0, by simp [auW]⟩⟩
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier]
def azS :
    TopologicalSpace.Opens (F.slice (F.event T hT).kQ).carrier :=
  ⟨(F.event T hT).acuᶜ, (F.event T hT).bq8.isClosed.isOpen_compl⟩
namespace auV
variable {F T hT} {i : Fin (F.event T hT).w6}
  (P : auV F T hT i)
include P in
theorem mB9 : Nonempty (azS F T hT) := by
  refine ⟨⟨P.collar (aAq 0, 1 / 2), ?_⟩⟩
  exact P.gPY
    ⟨(aAq 0, 1 / 2), ⟨Set.mem_univ _, by norm_num⟩, rfl⟩
noncomputable def aL8 :
    Qb auW (azS F T hT) :=
  ((P.eZS.subtypeRestr coF).symm.subtypeRestr
    P.mB9).symm
theorem eZN :
    P.aL8.source = {x : auW | 1 < ‖x.val‖} := by
  rw [aL8, qFT _ _ _ _ _
    P.gPY]
  ext x
  change (1 < ‖x.val‖ ∧ ‖x.val‖ < 2) ↔ 1 < ‖x.val‖
  exact and_iff_left (by simpa only [auW, TopologicalSpace.Opens.mem_mk,
    Metric.mem_ball, dist_zero_right] using x.property)
theorem f48 :
    P.aL8.target =
      Subtype.val ⁻¹' (P.collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  change ((P.eZS.subtypeRestr coF).symm.subtypeRestr
    P.mB9).source = _
  rw [OpenPartialHomeomorph.subtypeRestr_source, OpenPartialHomeomorph.symm_source]
  rw [mAj P.eZS auW coF]
  · rfl
  · intro x hx
    exact (Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hx.2))
theorem gPM {x : auW} (hx : 1 < ‖x.val‖) :
    (P.aL8 x).val = P.collar (bud x.val) := by
  have hsrc : x ∈ P.aL8.source := by rwa [P.eZN]
  exact (P.eZS.subtypeRestr coF).symm.subtypeRestr_symm_apply
    P.mB9 hsrc
theorem qJ7 :
    IsClosed {q : auW × azS F T hT |
      q.1 ∈ P.aL8.source ∧ P.aL8 q.1 = q.2} := by
  have heq : {q : auW × azS F T hT |
      q.1 ∈ P.aL8.source ∧ P.aL8 q.1 = q.2} =
        {q : auW × azS F T hT |
          1 < ‖q.1.val‖ ∧ P.collar (bud q.1.val) = q.2.val} := by
    ext q
    rw [Set.mem_setOf_eq, P.eZN]
    change (1 < ‖q.1.val‖ ∧ P.aL8 q.1 = q.2) ↔ _
    constructor
    · rintro ⟨hx, hxy⟩
      exact ⟨hx, (P.gPM hx).symm.trans (congrArg Subtype.val hxy)⟩
    · rintro ⟨hx, hxy⟩
      exact ⟨hx, Subtype.ext ((P.gPM hx).trans hxy)⟩
  rw [heq]
  exact P.aahr
theorem qI8 {j : Fin (F.event T hT).w6}
    (Q : auV F T hT j) (hij : i ≠ j) :
    Disjoint P.aL8.target Q.aL8.target := by
  rw [P.f48, Q.f48]
  exact (P.f4P Q hij).mono
    (Set.image_mono coB) (Set.image_mono coB)
      |>.preimage Subtype.val
end auV
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
noncomputable def bpn (positive : Bool) :
    Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ where
  toFun := fun z => (z.1, if positive then z.2 else -z.2)
  invFun := fun z => (z.1, if positive then z.2 else -z.2)
  left_inv := by intro z; cases positive <;> simp
  right_inv := by intro z; cases positive <;> simp
  contMDiff_toFun := by
    cases positive
    · exact contMDiff_fst.prodMk contMDiff_snd.neg
    · exact contMDiff_id
  contMDiff_invFun := by
    cases positive
    · exact contMDiff_fst.prodMk contMDiff_snd.neg
    · exact contMDiff_id
@[simp] theorem dW4 (positive : Bool) (z : e8) :
    bpn positive z = (z.1, if positive then z.2 else -z.2) := rfl
@[simp] theorem mzT (positive : Bool) (z : e8) :
    bpn positive (bpn positive z) = z := by
  cases positive <;> simp only [dW4, Bool.false_eq_true,
    ↓reduceIte, neg_neg, Prod.mk.eta]
@[simp] theorem z8q (positive : Bool) (z : aZ) :
    bpn positive (z, 0) = (z, 0) := by
  cases positive <;> simp only [dW4, Bool.false_eq_true,
    ↓reduceIte, neg_zero]
theorem dW5 (positive : Bool) (z : e8) :
    bpn positive z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 ↔
      z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := by
  cases positive <;> simp only [dW4, Bool.false_eq_true,
    ↓reduceIte, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioo]
  · constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
theorem z8r :
    Disjoint (bpn false '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1))
      (bpn true '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
  have h := congrArg Prod.snd heq
  change w.2 = -z.2 at h
  linarith [hz.2.1, hw.2.1]
namespace auV
variable {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
  [Nonempty (F.slice T).carrier] {i : Fin (F.event T hT).w6}
  (P : auV F T hT i)
theorem qFi (positive : Bool) :
    Qf (𝓡 3) (𝓡 3) ∞
      (P.collar ∘ bpn positive ∘ bud)
      {x : cZ | 1 < ‖x‖ ∧ ‖x‖ < 2} := by
  apply (fr5 F T hT i P.anr P.bQE P.ccL).comp
    ((bpn positive).contMDiff.comp_contMDiffOn
      (mzU.mono ?_)) ?_
  · intro x hx
    exact norm_pos_iff.mp (zero_lt_one.trans hx.1)
  · intro x hx
    exact (dW5 positive _).mpr
      (coB (f4R hx))
theorem qFj (positive : Bool) :
    Qf (𝓡 3) (𝓡 3) ∞
      (a02 ∘ bpn positive ∘ P.cwa)
      ((P.collar ∘ bpn positive) ''
        (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  apply mzV.comp_contMDiffOn
    ((bpn positive).contMDiff.comp_contMDiffOn
      ((iKy F T hT i P.anr P.bQE
        P.ccL).mono ?_))
  rintro _ ⟨z, hz, rfl⟩
  exact Set.mem_image_of_mem P.collar
    ((dW5 positive z).mpr (coB hz))
noncomputable def cLh (positive : Bool) :
    Qb cZ (F.slice (F.event T hT).kQ).carrier where
  toFun := P.collar ∘ bpn positive ∘ bud
  invFun := a02 ∘ bpn positive ∘ P.cwa
  source := {x | 1 < ‖x‖ ∧ ‖x‖ < 2}
  target := (P.collar ∘ bpn positive) '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)
  map_source' := fun x hx => Set.mem_image_of_mem _ (f4R hx)
  map_target' := by
    rintro _ ⟨z, hz, rfl⟩
    have kL := (dW5 positive z).mpr (coB hz)
    have hinv := P.b7v.left_inv kL
    change P.cwa (P.collar (bpn positive z)) = _ at hinv
    simp only [Function.comp_apply, hinv, mzT]
    exact eA5 hz
  left_inv' := by
    intro x hx
    have kL := (dW5 positive _).mpr
      (coB (f4R hx))
    have hinv := P.b7v.left_inv kL
    change P.cwa (P.collar (bpn positive (bud x))) = _
      at hinv
    simp only [Function.comp_apply, hinv, mzT, kah]
  right_inv' := by
    rintro _ ⟨z, hz, rfl⟩
    have kL := (dW5 positive z).mpr (coB hz)
    have hinv := P.b7v.left_inv kL
    change P.cwa (P.collar (bpn positive z)) = _ at hinv
    simp only [Function.comp_apply, hinv, mzT,
      gPL hz]
  continuousOn_toFun := P.qFi positive |>.continuousOn
  continuousOn_invFun := P.qFj positive |>.continuousOn
  open_source := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  open_target := by
    rw [Set.image_comp]
    apply P.iKz
      ((bpn positive).toHomeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
    rintro _ ⟨z, hz, rfl⟩
    exact (dW5 positive z).mpr (coB hz)
theorem mzW (positive : Bool) :
    (P.cLh positive).target ⊆
      P.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  rintro _ ⟨z, hz, rfl⟩
  exact Set.mem_image_of_mem P.collar
    ((dW5 positive z).mpr (coB hz))
theorem z8s (positive : Bool) :
    Disjoint (P.cLh positive).target
      (P.collar '' (Set.univ ×ˢ ({0} : Set ℝ))) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ ⟨⟨w, s⟩, ⟨_, hs⟩, heq⟩
  have hs0 : s = 0 := hs
  subst s
  have he := P.b7v.injOn
    (show (w, 0) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 by simp)
    ((dW5 positive z).mpr (coB hz)) heq
  have h := congrArg Prod.snd he
  cases positive <;> simp only [dW4, Bool.false_eq_true,
    ↓reduceIte] at h <;> linarith [hz.2.1]
theorem qFk :
    Disjoint (P.cLh false).target (P.cLh true).target := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
  have he := P.b7v.injOn
    ((dW5 true w).mpr (coB hw))
    ((dW5 false z).mpr (coB hz)) heq
  exact Set.disjoint_left.mp z8r
    (Set.mem_image_of_mem _ hz) ⟨w, hw, he⟩
end auV
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.M38
theorem aaaF
    {M : Type*} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M]
    [LocallyPathConnectedSpace M]
    (c : OpenPartialHomeomorph e8 M)
    {δ : ℝ} (hδ : 0 < δ) (hcs : c.source = univ ×ˢ Ioo (-δ) δ) :
    let S := range (fun z : aZ => c (z, 0))
    ∃ A B : Set M,
      IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = Sᶜ ∧ frontier A = S ∧ frontier B = S ∧
      c '' (univ ×ˢ Ioo (-δ) 0) ⊆ A ∧
      c '' (univ ×ˢ Ioo 0 δ) ⊆ B := by
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := cZ)
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)
  let j : (aZ × Ioo (-δ) δ) ≃ₜ c.target :=
    ((Homeomorph.Set.prod (univ : Set aZ) (Ioo (-δ) δ)).trans
      ((Homeomorph.Set.univ aZ).prodCongr (Homeomorph.refl _))).symm.trans
        ((Homeomorph.setCongr hcs.symm).trans c.toHomeomorphSourceTarget)
  obtain ⟨A, B, hA, hB, hcA, hcB, hd, hcover, hfA, hfB, hn, hp⟩ :=
    Poincare.Topology.fkq hδ c.open_target j
  refine ⟨A, B, hA, hB, hcA, hcB, hd, hcover, hfA, hfB, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hn ⟨(z.1, ⟨z.2, hz.2.1, hz.2.2.trans hδ⟩), hz.2.2, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hp ⟨(z.1, ⟨z.2, (neg_lt_zero.mpr hδ).trans hz.2.1, hz.2.2⟩), hz.2.1, rfl⟩
theorem aaaD
    {M : Type*} [Qd M]
    {A B : Set M} (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B)
    (c : Qb e8 M)
    {δ : ℝ} (hδ : 0 < δ) (hcs : c.source = univ ×ˢ Ioo (-δ) δ)
    (hfB : frontier B = range (fun z : aZ => c (z, 0)))
    (hn : c '' (univ ×ˢ Ioo (-δ) 0) ⊆ A)
    (hp : c '' (univ ×ˢ Ioo 0 δ) ⊆ B) :
    interior (closure B) = B ∧
      frontier (closure B) = range (fun z : aZ => c (z, 0)) ∧
      ∀ y ∈ c.target, y ∈ closure B ↔ 0 ≤ (c.symm y).2 := by
  have hcl : closure B ⊆ Aᶜ := closure_minimal (disjoint_right.mp hd) hA.isClosed_compl
  have hzero (z : aZ) : (z, (0 : ℝ)) ∈ c.source :=
    hcs.symm ▸ ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩
  have kH (y : M) (hy : y ∈ c.target) :
      y ∈ closure B ↔ 0 ≤ (c.symm y).2 := by
    have hz := hcs ▸ c.map_target hy
    constructor
    · intro cAJ
      by_contra ht
      exact hcl cAJ (hn ⟨c.symm y,
        ⟨mem_univ _, hz.2.1, lt_of_not_ge ht⟩, c.right_inv hy⟩)
    · intro ht
      rcases lt_or_eq_of_le ht with ht | ht
      · exact subset_closure (hp ⟨c.symm y,
          ⟨mem_univ _, ht, hz.2.2⟩, c.right_inv hy⟩)
      · have hz0 : c.symm y = ((c.symm y).1, 0) := Prod.ext rfl ht.symm
        have hf : c ((c.symm y).1, 0) ∈ frontier B := hfB.symm ▸ mem_range_self _
        rw [← hz0, c.right_inv hy] at hf
        exact frontier_subset_closure hf
  have hi : interior (closure B) = B := by
    apply Subset.antisymm _ hB.subset_interior_closure
    intro y hy
    by_contra hyB
    have hyf : y ∈ frontier B := hB.frontier_eq.symm ▸ ⟨interior_subset hy, hyB⟩
    obtain ⟨z, rfl⟩ := hfB.subset hyf
    have himage : c.symm.IsImage (closure B) (univ ×ˢ Ici (0 : ℝ)) := by
      intro w hw
      simpa only [mem_prod, mem_univ, true_and, mem_Ici] using (kH w hw).symm
    have hpos := (himage.interior (c.map_source (hzero z))).mpr hy
    rw [c.left_inv (hzero z)] at hpos
    simp only [interior_prod_eq, interior_univ, interior_Ici, mem_prod,
      mem_univ, true_and, mem_Ioi, lt_self_iff_false] at hpos
  refine ⟨hi, ?_, kH⟩
  rw [isClosed_closure.frontier_eq, hi, ← hB.frontier_eq, hfB]
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface
namespace afO.aE6
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [ChartedSpace (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qb (Qe ℝ (Fin 2)) M} {a b : ℝ}
  (G : D.aE6 e R C a b) {ua wa ub wb : ℝ}
  (Q : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb)
omit [T2Space M] in
theorem kQJ (hab : a ≤ b) {u : ℝ} (hu : u ∈ Q.left.parameter.source) :
    G.strip Q (0, Q.left.parameter u) =
      C (C.symm ((D.edge e.1 e.2).map a) + u • G.frame.symm (ua, wa)) := by
  have hbase : G.frame.symm (G.parameter a, G.lower (G.parameter a)) =
      C.symm ((D.edge e.1 e.2).map a) := by
    have h := congrArg G.frame.symm (G.cYV a
      (G.bEW (left_mem_Icc.mpr hab)))
    simpa only [G.frame.symm_apply_apply] using h.symm
  rw [G.nxT]
  simp only [zero_mul, add_zero]
  change C (G.frame.symm (Q.left.horizontal (Q.left.parameter u),
    G.lower (Q.left.horizontal (Q.left.parameter u)) + Q.left.parameter u)) = _
  rw [Q.left.c8C hu, Q.left.map_eq]
  have hpair : (G.parameter a + u * ua,
      G.lower (G.parameter a + u * ua) +
        cPs G.lower (G.parameter a) ua wa u) =
      (G.parameter a, G.lower (G.parameter a)) + u • (ua, wa) := by
    ext <;> simp [cPs, smul_eq_mul]
  rw [hpair, map_add, map_smul, hbase]
omit [T2Space M] in
theorem kQK (hab : a ≤ b) {u : ℝ} (hu : u ∈ Q.right.parameter.source) :
    G.strip Q (1, Q.right.parameter u) =
      C (C.symm ((D.edge e.1 e.2).map b) + u • G.frame.symm (ub, wb)) := by
  have hbase : G.frame.symm (G.parameter b, G.lower (G.parameter b)) =
      C.symm ((D.edge e.1 e.2).map b) := by
    have h := congrArg G.frame.symm (G.cYV b
      (G.bEW (right_mem_Icc.mpr hab)))
    simpa only [G.frame.symm_apply_apply] using h.symm
  rw [G.nxT]
  have hx (z : ℝ) : Q.A z + (Q.B z - Q.A z) = Q.B z := by ring
  simp only [one_mul, hx]
  change C (G.frame.symm (Q.right.horizontal (Q.right.parameter u),
    G.lower (Q.right.horizontal (Q.right.parameter u)) + Q.right.parameter u)) = _
  rw [Q.right.c8C hu, Q.right.map_eq]
  have hpair : (G.parameter b + u * ub,
      G.lower (G.parameter b + u * ub) +
        cPs G.lower (G.parameter b) ub wb u) =
      (G.parameter b, G.lower (G.parameter b)) + u • (ub, wb) := by
    ext <;> simp [cPs, smul_eq_mul]
  rw [hpair, map_add, map_smul, hbase]
namespace azF
variable {G Q} {δ ra rb : ℝ} (F : G.azF Q δ ra rb)
omit [T2Space M] in
theorem jk3 (hab : a ≤ b) :
    (fun u : ℝ => C (C.symm ((D.edge e.1 e.2).map a) +
      u • G.frame.symm (ua, wa))) '' Ioo 0 ra ⊆
        (F.faces.ajE false).map '' Ioo (0 : ℝ) 1 := by
  rintro q ⟨u, hu, rfl⟩
  have hus := Q.left.ffx F.ce3 (Ioo_subset_Icc_self hu)
  have hz0 : 0 < Q.left.parameter u := by
    simpa only [Q.left.dQF] using Q.left.strictMono Q.left.dNV hus hu.1
  have hzr : Q.left.parameter u < F.faces.height 0 := by
    rw [F.c8p]
    exact Q.left.strictMono hus F.ce3 hu.2
  have hh := F.faces.height_pos (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  refine ⟨Q.left.parameter u / F.faces.height 0,
    ⟨div_pos hz0 hh, (div_lt_one hh).mpr hzr⟩, ?_⟩
  rw [F.faces.bSf]
  change F.faces.coordinates (m8.symm
    (0, Q.left.parameter u / F.faces.height 0 * F.faces.height 0)) = _
  rw [div_mul_cancel₀ _ hh.ne', F.bLe]
  exact G.kQJ Q hab hus
omit [T2Space M] in
theorem jk4 (hab : a ≤ b) :
    (fun u : ℝ => C (C.symm ((D.edge e.1 e.2).map b) +
      u • G.frame.symm (ub, wb))) '' Ioo 0 rb ⊆
        (F.faces.ajE true).map '' Ioo (0 : ℝ) 1 := by
  rintro q ⟨u, hu, rfl⟩
  have hus := Q.right.ffx F.ce2 (Ioo_subset_Icc_self hu)
  have hz0 : 0 < Q.right.parameter u := by
    simpa only [Q.right.dQF] using Q.right.strictMono Q.right.dNV hus hu.1
  have hzr : Q.right.parameter u < F.faces.height 1 := by
    rw [F.crF]
    exact Q.right.strictMono hus F.ce2 hu.2
  have hh := F.faces.height_pos (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  refine ⟨Q.right.parameter u / F.faces.height 1,
    ⟨div_pos hz0 hh, (div_lt_one hh).mpr hzr⟩, ?_⟩
  rw [F.faces.bSf]
  change F.faces.coordinates (m8.symm
    (1, Q.right.parameter u / F.faces.height 1 * F.faces.height 1)) = _
  rw [div_mul_cancel₀ _ hh.ne', F.bLe]
  exact G.kQK Q hab hus
omit [T2Space M] in
theorem adOK (hab : a ≤ b) :
    C (C.symm ((D.edge e.1 e.2).map a) + ra • G.frame.symm (ua, wa)) ∈
      F.faces.bqG := by
  rw [← F.faces.dNJ]
  refine ⟨0, by norm_num, ?_⟩
  change F.faces.coordinates (m8.symm (0, F.faces.height 0)) = _
  rw [F.bLe, F.c8p]
  exact G.kQJ Q hab F.ce3
omit [T2Space M] in
theorem adOL (hab : a ≤ b) :
    C (C.symm ((D.edge e.1 e.2).map b) + rb • G.frame.symm (ub, wb)) ∈
      F.faces.bqG := by
  rw [← F.faces.dNJ]
  refine ⟨1, by norm_num, ?_⟩
  change F.faces.coordinates (m8.symm (1, F.faces.height 1)) = _
  rw [F.bLe, F.crF]
  exact G.kQK Q hab F.ce2
end azF
end afO.aE6
namespace aeO.aqm
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [ChartedSpace (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {radius : M → ℝ} {p : M} {P : aeO radius p}
  {x : Bool × Bool → M} (B : aqm P x)
  {F : Qb (Qe ℝ (Fin 2)) M}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (rE : ajc F lo a b ua wa ub wb ra rb)
theorem kQs (i : Bool × Bool) (right : Bool)
    {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hpoint : ((B.face i).boundary 0).map t = (rE.ajE right).map u)
    (aLO : (rE.ajE right).map '' Icc (0 : ℝ) 1 ⊆
      ((B.face i).boundary 0).map '' Icc (0 : ℝ) 1)
    (hdisjoint : Disjoint (interior (B.face i).carrier) (interior rE.carrier)) :
    ((B.face i).boundary 0).map t ∈ interior ((B.face i).carrier ∪ rE.carrier) := by
  let other := ⋃ j : {j : Fin 3 // j ≠ 0}, ((B.face i).boundary j).map '' Icc (0 : ℝ) 1
  have abZ : Qh other := isCompact_iUnion (fun j =>
    isCompact_Icc.image_of_continuousOn ((B.face i).boundary j).smooth.continuousOn)
  have hnot : ((B.face i).boundary 0).map t ∉ other := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact ffl (B.face i) (B.coordinates i)
      (Poincare.Topology.Plane.Triangles.afS B.iO)
      (B.aVt i) (B.amf i) (Ne.symm j.property) ht hj
  obtain ⟨N, hN, huN, aXc⟩ := rE.jyn right hu
  have l7 : closure (interior (B.face i).carrier) = (B.face i).carrier := by
    rw [B.aCZ]
    exact ckN (B.coordinates i)
      (Poincare.Topology.Plane.Triangles.afS B.iO) (B.aVt i)
  have lC : ((B.face i).boundary 0).map '' Icc (0 : ℝ) 1 ⊆
      (chartAt (Qe ℝ (Fin 2)) (B.face i).chart).source :=
    ((B.face i).aPE 0).trans
      ((B.face i).aoL.frontier_subset.trans (B.face i).cGO)
  apply ((B.face i).boundary 0).gvM (B.face i).chart
    (B.bH3 i 0) lC ((B.face i).jxE 0)
    (B.face i).aoL rE.aoL l7 rE.cPj
    hdisjoint ht
    ((B.face i).aoL.frontier_subset
      ((B.face i).aPE 0 ⟨t, Ioo_subset_Icc_self ht, rfl⟩))
    (hpoint ▸ rE.aoL.frontier_subset
      (rE.cPt right ⟨u, Ioo_subset_Icc_self hu, rfl⟩))
    ((abZ.isClosed.isOpen_compl.inter hN).mem_nhds ⟨hnot, hpoint ▸ huN⟩)
  · rintro q ⟨hqN, aCe⟩
    rw [(B.face i).bLg] at aCe
    obtain ⟨j, hj⟩ := mem_iUnion.mp aCe
    by_cases hj0 : j = 0
    · simpa only [hj0] using hj
    · exact False.elim (hqN.1 (mem_iUnion.mpr ⟨⟨j, hj0⟩, hj⟩))
  · exact fun q hq => aLO (aXc ⟨hq.1.2, hq.2⟩)
end aeO.aqm
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [ChartedSpace (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {D : afO (M := M)}
  {P : ∀ p : D.vertices, aeO D.radius (p : M)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → M}
  {B : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
  {e : D.ajr} {R : D.regions}
namespace aNz
variable {a b : ℝ}
  {G : D.aE6 e R (chartAt (Qe ℝ (Fin 2)) (chart R)).symm a b}
  {terminal : Bool} {trim : ℝ} (E : D.aNz P region chart B e R G terminal trim)
def ckK (r : ℝ) : Set M :=
  (fun u : ℝ => (chartAt (Qe ℝ (Fin 2)) (chart R)).symm
    (chartAt (Qe ℝ (Fin 2)) (chart R) (D.ahk e terminal trim) +
      u • E.direction)) '' Ioo 0 r
omit [T2Space M] in
theorem goY {r : ℝ} (hr : r ≤ 1) :
    E.be8 r ⊆
      (((B (D.afi e terminal)).face E.ab0).boundary 0).map '' Icc (0 : ℝ) 1 := by
  rintro q ⟨u, hu, rfl⟩
  refine ⟨if E.aZt = 1 then 1 - u else u, ?_, (E.ckL u).symm⟩
  split_ifs <;> constructor <;> linarith [hu.1, hu.2]
omit [T2Space M] in
theorem fbn {r : ℝ} (hr : r ≤ 1) :
    E.ckK r ⊆
      (((B (D.afi e terminal)).face E.ab0).boundary 0).map '' Ioo (0 : ℝ) 1 := by
  rintro q ⟨u, hu, rfl⟩
  refine ⟨if E.aZt = 1 then 1 - u else u, ?_, (E.ckL u).symm⟩
  split_ifs <;> constructor <;> linarith [hu.1, hu.2]
theorem r4c (K : Set M) (r : ℝ)
    (hK : D.ahk e terminal trim ∈ K) :
    E.ckK r = (B (D.afi e terminal)).e64 K E.ab0
      (decide (E.aZt = 1)) r := by
  have hk : (if decide (E.aZt = 1) then 1 else 2 : Fin 3) = E.aZt := by
    rcases E.eJO with h | h <;> simp [h]
  have htip : (((B (D.afi e terminal)).face E.ab0).boundary 0).map
      (if decide (E.aZt = 1) then 1 else 0) = D.ahk e terminal trim := by
    rw [(B (D.afi e terminal)).r4d, hk]
    exact E.eoM
  rw [(B (D.afi e terminal)).adOM K E.ab0
    (decide (E.aZt = 1)) r (htip.symm ▸ hK)]
  simp only [ckK, E.ab0_region, ← E.direction_eq, E.gpf]
end aNz
namespace aE6.azF
variable {a b ua wa ub wb δ ra rb : ℝ}
  {G : D.aE6 e R (chartAt (Qe ℝ (Fin 2)) (chart R)).symm a b}
  {Q : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  (F : G.azF Q δ ra rb)
omit [T2Space M] in
theorem r4e (p : D.vertices) (s : Bool × Bool)
    (hs : region p s = R)
    (kO : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ, |z| < δ →
      Q.coordinates G.parameter.open_target G.a9X (t, z) ∉
        D.cjP region chart B R G.frame) :
    Disjoint (interior ((B p).face s).carrier) (interior F.faces.carrier) := by
  apply disjoint_left.mpr
  intro q hcap sW
  have hrY : q ∈ D.aYG B region R :=
    mem_iUnion.mpr ⟨⟨(p, s), hs⟩, interior_subset hcap⟩
  have ahw := F.r4f kO ⟨interior_subset sW, hrY⟩
  apply disjoint_left.mp disjoint_interior_frontier sW
  rcases ahw with hleft | hright
  · exact F.faces.b9t (Or.inl (Or.inr hleft))
  · exact F.faces.b9t (Or.inr hright)
end aE6.azF
namespace aGE
variable {cut : D.ajr → Bool → ℝ}
  {S : D.aGE e R
    (chartAt (Qe ℝ (Fin 2)) (chart R)).symm (cut e false) (1 - cut e true)}
  (L : D.aNz P region chart B e R (S.piece S.asn) false (cut e false))
  (T : D.aNz P region chart B e R (S.piece S.asR) true (cut e true))
  (K : S.aPD L.direction T.direction)
theorem aPD.adON {r δ : ℝ} (hr : r ≤ 1)
    (F : (S.piece S.asn).azF (K.atz S.asn) δ r r)
    (kO : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ, |z| < δ →
      (K.atz S.asn).coordinates (S.piece S.asn).parameter.open_target
        (S.piece S.asn).a9X (t, z) ∉
          D.cjP region chart B R (S.piece S.asn).frame) :
    L.ckK r ⊆
      interior (((B (D.afi e false)).face L.ab0).carrier ∪ F.faces.carrier) := by
  have j8 : F.faces.akV = L.be8 r := by
    simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
      OpenPartialHomeomorph.symm_symm, S.ceY, S.aJ7, K.first,
      aNz.be8, ahk, Bool.false_eq_true, ite_false] using
      F.gpq (S.aAR S.asn).le
  have hopen : L.ckK r ⊆ (F.faces.ajE false).map '' Ioo (0 : ℝ) 1 := by
    simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
      OpenPartialHomeomorph.symm_symm, S.ceY, S.aJ7, K.first,
      aNz.ckK, ahk, Bool.false_eq_true, ite_false] using
      F.jk3 (S.aAR S.asn).le
  intro q hq
  obtain ⟨t, ht, htq⟩ := L.fbn hr hq
  obtain ⟨u, hu, huq⟩ := hopen hq
  rw [← htq]
  apply (B (D.afi e false)).kQs F.faces L.ab0 false
    ht hu (htq.trans huq.symm) ?_
      (F.r4e _ _ L.ab0_region kO)
  rw [F.faces.aVu]
  simpa only [Bool.false_eq_true, ite_false, j8] using L.goY hr
theorem aPD.adOO {r δ : ℝ} (hr : r ≤ 1)
    (F : (S.piece S.asR).azF (K.atz S.asR) δ r r)
    (kO : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ, |z| < δ →
      (K.atz S.asR).coordinates (S.piece S.asR).parameter.open_target
        (S.piece S.asR).a9X (t, z) ∉
          D.cjP region chart B R (S.piece S.asR).frame) :
    T.ckK r ⊆
      interior (((B (D.afi e true)).face T.ab0).carrier ∪ F.faces.carrier) := by
  have j8 : F.faces.ajW = T.be8 r := by
    simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
      OpenPartialHomeomorph.symm_symm, S.b9r, S.aId, K.last,
      aNz.be8, ahk, ite_true] using
      F.gpr (S.aAR S.asR).le
  have hopen : T.ckK r ⊆ (F.faces.ajE true).map '' Ioo (0 : ℝ) 1 := by
    simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
      OpenPartialHomeomorph.symm_symm, S.b9r, S.aId, K.last,
      aNz.ckK, ahk, ite_true] using
      F.jk4 (S.aAR S.asR).le
  intro q hq
  obtain ⟨t, ht, htq⟩ := T.fbn hr hq
  obtain ⟨u, hu, huq⟩ := hopen hq
  rw [← htq]
  apply (B (D.afi e true)).kQs F.faces T.ab0 true
    ht hu (htq.trans huq.symm) ?_
      (F.r4e _ _ T.ab0_region kO)
  rw [F.faces.aVu]
  simpa only [ite_true, j8] using T.goY hr
end aGE
end afO
end PoincareMT.Topology.Surface
end
