/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import PoincareCore.Part149
import PoincareCore.Part148
local notation:max "Qa" => ContMDiffOn
local notation:max "Qb" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem qzy
    {v : E3} (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (B L : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (cap retained : Set E3) (b h : Real)
    (fq : B '' sphere (0 : E3) 1 = cap ∪ retained)
    (hcap : cap ⊆ L '' sphere (0 : E3) 1)
    (hbound : ∀ y ∈ L '' closedBall (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1 ∧
      |inner Real v y - b| ≤ h)
    (aSe : ∀ y ∈ retained,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1 →
      |inner Real v y - b| ≤ h →
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' sphere 0 1) :
    L '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1 ∨
      (B '' closedBall (0 : E3) 1) ∩ (L '' closedBall (0 : E3) 1) =
        (B '' sphere (0 : E3) 1) ∩ (L '' sphere (0 : E3) 1) := by
  apply zTS B.toHomeomorph L.toHomeomorph
  apply disjoint_left.mpr
  intro y hyL hyB
  have qzC := (image_mono ball_subset_closedBall) hyL
  have r8 := mvI A L.toHomeomorph
    (fun z hz => (hbound z hz).1) hyL
  change y ∈ B '' sphere (0 : E3) 1 at hyB
  rw [fq] at hyB
  rcases hyB with bqO | zUr
  · obtain ⟨x, hx, hxy⟩ := hcap bqO
    obtain ⟨z, hz, hzy⟩ := hyL
    have hxz : x = z := L.injective (hxy.trans hzy.symm)
    rw [hxz] at hx
    exact (ne_of_lt (mem_ball_zero_iff.mp hz)) (mem_sphere_zero_iff_norm.mp hx)
  · have agL := aSe y zUr (hbound y qzC).1 (hbound y qzC).2
    obtain ⟨x, hx, hxy⟩ := r8
    obtain ⟨z, hz, hzy⟩ := agL
    have hxz : x = z := A.injective (hxy.trans hzy.symm)
    rw [hxz] at hx
    exact (ne_of_lt (mem_ball_zero_iff.mp hx)) (mem_sphere_zero_iff_norm.mp hz)
theorem zUs
    (B L : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (m n : E2 → S2) {x : E2} (hx : x ∈ ball 0 1)
    (hml : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ m x)
    (hnl : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ n x)
    (hmark : ∀ z ∈ closedBall (0 : E2) 1, B (m z : E3) = L (n z : E3))
    (qzD : L '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1 ∨
      (B '' closedBall (0 : E3) 1) ∩ (L '' closedBall (0 : E3) 1) =
        (fun z => B (m z : E3)) '' closedBall (0 : E2) 1)
    {C : Set E3} (hp : B (m x : E3) ∈ closure C)
    (hCB : C ⊆ (B '' closedBall (0 : E3) 1)ᶜ)
    (hCL : C ⊆ (L '' ball (0 : E3) 1)ᶜ) :
    L '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1 := by
  rcases qzD with hin | nZ
  · exact hin
  obtain ⟨W, hW, hpW, kH⟩ :=
    Rounding.iIE.zH4 B L m n hx hml hnl hmark nZ
  obtain ⟨y, hyW, hyC⟩ := mem_closure_iff.mp hp W hW hpW
  have hyB : y ∈ B '' closedBall (0 : E3) 1 :=
    (kH.symm ▸ (show y ∈ W ∩ (L '' ball (0 : E3) 1)ᶜ from ⟨hyW, hCL hyC⟩)).2
  exact False.elim (hCB hyC hyB)
theorem qzz
    (B L : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (g : E2 → E3) (hg : ContDiff Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 1 < r)
    (bBg : g '' closedBall (0 : E2) r ⊆ B '' sphere (0 : E3) 1)
    (dfp : g '' closedBall (0 : E2) r ⊆ L '' sphere (0 : E3) 1)
    (qzD : L '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1 ∨
      (B '' closedBall (0 : E3) 1) ∩ (L '' closedBall (0 : E3) 1) =
        g '' closedBall (0 : E2) r)
    {C : Set E3} {p : E3} (hp : p ∈ g '' closedBall (0 : E2) 1)
    (a4g : p ∈ closure C)
    (hCB : C ⊆ (B '' closedBall (0 : E3) 1)ᶜ)
    (hCL : C ⊆ (L '' ball (0 : E3) 1)ᶜ)
    (p0 : S2) :
    L '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1 := by
  obtain ⟨m, hmi, hml, hm, cou⟩ := frs B g hg hgi hgd
    (zero_lt_one.trans hr) bBg p0
  obtain ⟨n, hni, hnl, hn, _⟩ := frs L g hg hgi hgd
    (zero_lt_one.trans hr) dfp p0
  obtain ⟨z, hz, rfl⟩ := hp
  let x : E2 := r⁻¹ • z
  have hx : x ∈ ball (0 : E2) 1 := by
    rw [mem_ball_zero_iff]
    change ‖r⁻¹ • z‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (zero_lt_one.trans hr))]
    calc
      r⁻¹ * ‖z‖ ≤ r⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz)
          (inv_nonneg.mpr (zero_lt_one.trans hr).le)
      _ < 1 := by simpa using (inv_lt_one₀ (zero_lt_one.trans hr)).mpr hr
  have hrx : r • x = z := by
    dsimp [x]
    rw [smul_smul, mul_inv_cancel₀ (zero_lt_one.trans hr).ne', one_smul]
  have hmp : B (m x : E3) = g z := by rw [hm x (ball_subset_closedBall hx), hrx]
  apply zUs B L m n hx
    (hml x (ball_subset_closedBall hx)) (hnl x (ball_subset_closedBall hx))
      (fun y hy => (hm y hy).trans (hn y hy).symm)
  · rwa [cou]
  · rwa [hmp]
  · exact hCB
  · exact hCL
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
open Set Metric Function IsManifold
open scoped Manifold ContDiff Pointwise
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
private theorem zG8
    {R : Real} (hR : 0 < R) (e : Qb E2 S2)
    (hsource : closedBall 0 R ⊆ e.source)
    (he : Qa (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qa (𝓡 2) (𝓡 2) ∞ e.symm e.target) :
    ∃ d : Qb E2 S2,
      closedBall 0 1 ⊆ d.source ∧
      Qa (𝓡 2) (𝓡 2) ∞ d d.source ∧
      Qa (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
      d '' closedBall 0 1 = e '' closedBall 0 R := by
  let L : E2 ≃L[Real] E2 :=
    (LinearEquiv.smulOfNeZero Real E2 R hR.ne').toContinuousLinearEquiv
  have hL : L '' closedBall (0 : E2) 1 = closedBall 0 R := by
    change (fun x : E2 => R • x) '' closedBall 0 1 = _
    rw [image_smul, _root_.smul_closedBall' hR.ne', smul_zero, Real.norm_eq_abs,
      abs_of_pos hR, mul_one]
  let d := L.toHomeomorph.toOpenPartialHomeomorph.trans e
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨mem_univ _, hsource (hL ▸ mem_image_of_mem L hx)⟩
  · exact he.comp L.contDiff.contMDiff.contMDiffOn (fun _ hx => hx.2)
  · exact L.symm.contDiff.contMDiff.comp_contMDiffOn
      (hei.mono (fun _ hx => hx.1))
  · change (e ∘ L) '' closedBall 0 1 = _
    rw [image_comp, hL]
private theorem zG9
    (e : Qb E2 S2) (hs : closedBall 0 1 ⊆ e.source) :
    closure (e '' ball 0 1) = e '' closedBall 0 1 := by
  have hK : IsCompact (e '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn (e.continuousOn.mono hs)
  apply Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) hK.isClosed)
  have hcont : ContinuousOn e (closure (ball (0 : E2) 1)) := by
    rw [closure_ball _ (by norm_num : (1 : Real) ≠ 0)]
    exact e.continuousOn.mono hs
  simpa only [closure_ball _ (by norm_num : (1 : Real) ≠ 0)] using hcont.image_closure
theorem zHa
    {f : S1 -> S2} {p : S2} (hp : p ∉ range f)
    (A : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (fq : A '' sphere (0 : E2) 1 = range (stereographic' 2 p ∘ f)) :
    ∃ e₀ e₁ : Qb E2 S2,
      (∀ x, e₀ x = (stereographic' 2 p).symm (A x)) ∧
      closedBall 0 1 ⊆ e₀.source ∧ closedBall 0 1 ⊆ e₁.source ∧
      Qa (𝓡 2) (𝓡 2) ∞ e₀ e₀.source ∧
      Qa (𝓡 2) (𝓡 2) ∞ e₀.symm e₀.target ∧
      Qa (𝓡 2) (𝓡 2) ∞ e₁ e₁.source ∧
      Qa (𝓡 2) (𝓡 2) ∞ e₁.symm e₁.target ∧
      e₀ '' sphere (0 : E2) 1 = range f ∧
      e₁ '' sphere (0 : E2) 1 = range f ∧
      e₁ '' closedBall 0 1 = (e₀ '' ball 0 1)ᶜ ∧
      Disjoint (e₀ '' ball 0 1) (e₁ '' ball 0 1) ∧
      e₀ '' closedBall 0 1 ∪ e₁ '' closedBall 0 1 = univ ∧
      e₀ '' closedBall 0 1 ∩ e₁ '' closedBall 0 1 = range f := by
  let s := stereographic' 2 p
  have hs : s ∈ maximalAtlas (𝓡 2) ∞ S2 :=
    IsManifold.subset_maximalAtlas ⟨p, rfl⟩
  have hsi : ContMDiff (𝓡 2) (𝓡 2) ∞ s.symm := by
    rw [← contMDiffOn_univ]
    simpa only [s, stereographic'_target] using contMDiffOn_symm_of_mem_maximalAtlas hs
  let e₀ := A.toHomeomorph.toOpenPartialHomeomorph.trans s.symm
  have hs₀ : e₀.source = univ := by
    simp [e₀, s, stereographic'_target]
  have cKW : closedBall (0 : E2) 1 ⊆ e₀.source := by rw [hs₀]; exact subset_univ _
  have he₀ : Qa (𝓡 2) (𝓡 2) ∞ e₀ e₀.source :=
    (hsi.comp A.contMDiff).contMDiffOn
  have drr : Qa (𝓡 2) (𝓡 2) ∞ e₀.symm e₀.target :=
    A.symm.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hs).mono (fun _ hx => hx.1))
  have hloc (x : E2) : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e₀ x := by
    let d : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 S2 ∞ :=
      { toPartialEquiv := e₀.toPartialEquiv
        open_source := e₀.open_source
        open_target := e₀.open_target
        contMDiffOn_toFun := he₀
        contMDiffOn_invFun := drr }
    exact d.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (by change x ∈ e₀.source; rw [hs₀]; trivial)
  have ms9 : e₀ '' sphere (0 : E2) 1 = range f := by
    change (s.symm ∘ A) '' sphere (0 : E2) 1 = _
    rw [image_comp, fq, ← range_comp]
    apply congrArg range
    funext q
    apply s.left_inv
    rw [stereographic'_source]
    exact fun heq => hp ⟨q, heq⟩
  obtain ⟨R, e, hR, hse, he, hei, hcomp⟩ :=
    j64 (by norm_num : (0 : Real) < 1) e₀
      (e₀.injOn.mono cKW) (fun x _ => hloc x)
  obtain ⟨e₁, ezS, he₁, ckT, hnorm⟩ := zG8 hR e hse he hei
  have glk : e₁ '' closedBall 0 1 = (e₀ '' ball 0 1)ᶜ := hnorm.trans hcomp
  have qtk := zG9 e₀ cKW
  have frh := e₀.cbD cKW rfl
  have dG4 := e₁.cbD ezS rfl
  have aJg := e₀.bF5 cKW rfl
  have ctT := e₁.bF5 ezS rfl
  have aEU : IsOpen (e₀ '' ball 0 1) :=
    e₀.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans cKW)
  have hK₀ : IsClosed (e₀ '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn (e₀.continuousOn.mono cKW)).isClosed
  have zHb : frontier (e₀ '' ball 0 1) = range f := by
    rw [aEU.frontier_eq, qtk, frh, ← hK₀.frontier_eq, ← aJg, ms9]
  have zHc : e₁ '' sphere (0 : E2) 1 = range f := by
    rw [ctT, glk, frontier_compl, zHb]
  have bkR : e₁ '' ball 0 1 = (e₀ '' closedBall 0 1)ᶜ := by
    rw [dG4, glk, interior_compl, qtk]
  refine ⟨e₀, e₁, (fun _ => rfl), cKW, ezS, he₀, drr, he₁, ckT,
    ms9, zHc, glk, ?_, ?_, ?_⟩
  · rw [bkR]
    exact disjoint_left.mpr fun x hx hx' => hx' ((image_mono ball_subset_closedBall) hx)
  · rw [glk]
    ext x
    constructor
    · exact fun _ => mem_univ _
    · intro _
      by_cases hx : x ∈ e₀ '' ball 0 1
      · exact Or.inl ((image_mono ball_subset_closedBall) hx)
      · exact Or.inr hx
  · rw [glk]
    change e₀ '' closedBall 0 1 \ e₀ '' ball 0 1 = range f
    rw [frh, ← hK₀.frontier_eq, ← aJg, ms9]
end Poincare.Manifold.kG
end
end
