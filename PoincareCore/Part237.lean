/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.EMetricSpace.Paracompact
import PoincareCore.Part235
import PoincareCore.Part233
import PoincareCore.Part234
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => IsCompact
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => Continuous
local notation:max "Qg" => MetricSpace
local notation:max "Qh" => EuclideanSpace
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => DecidableEq
local notation:max "Qk" => FundamentalGroup
local notation:max "Ql" => PreconnectedSpace
local notation:max "Qm" => DiscreteTopology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E3 := Qh Real (Fin 3)
theorem qxN
    {v : E3} {b c : Real} (hbc : b < c)
    (Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    {rE : Set E3} {R : Real} (hR : 0 < R)
    (kO : ∀ y ∈ rE, inner Real v y ≤ b + 2 * R →
      (Hemisphere.Plane v).orthogonalProjectionOnto (Q y) ∉ A '' ball 0 1) :
    ∃ w : Real, 0 < w ∧ w ≤ R ∧ b + 2 * w < c ∧
      ∀ y ∈ rE ∪ {y | c ≤ inner Real v y}, inner Real v y ≤ b + 2 * w →
        (Hemisphere.Plane v).orthogonalProjectionOnto (Q y) ∉ A '' ball 0 1 := by
  let w := min R ((c - b) / 4)
  have hw : 0 < w := lt_min hR (by positivity)
  have hwR : w ≤ R := min_le_left _ _
  have hwc : b + 2 * w < c := by
    have hh : w ≤ (c - b) / 4 := min_le_right _ _
    linarith
  refine ⟨w, hw, hwR, hwc, ?_⟩
  intro y hy hh
  rcases hy with hy | hy
  · exact kO y hy (by linarith)
  · exact (hwc.not_ge (hy.trans hh)).elim
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw
open Poincare.Geometry.Euclidean
private abbrev E1 := Qh Real (Fin 1)
private abbrev E2 := Qh Real (Fin 2)
private abbrev E3 := Qh Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E2 = 1+1) := ⟨by simp⟩
private instance : ConnectedSpace S1 := isConnected_iff_connectedSpace.mp
  (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) (0 : E2) zero_le_one)
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem ezO (D : adw v g B)
    {x : E2} (hx : x ∈ closedBall (0 : E2) 1) :
    0 ≤ (inner Real v (D.parametrization x)-D.center)/D.scale := by
  have hm := D.range_eq ▸ mem_image_of_mem D.parametrization hx
  obtain ⟨y, hy, hxy⟩ := hm
  rw [← hxy, bKP, add_sub_cancel_left,
    mul_div_cancel_left₀ _ D.aIq]
  exact cUy hy
theorem mw3 (D : adw v g B) :
    (D.parametrization '' closedBall (0 : E2) 1) ∩
      {y : E3 | inner Real v y = D.center} =
        (fun x : Hemisphere.Plane v => D.center • v + (D.aBK x : E3)) ''
          sphere (0 : Hemisphere.Plane v) 1 := by
  rw [D.range_eq]
  simpa only [ah3, mul_zero, add_zero] using
    eY7 D.avY D.center D.scale D.aIq D.aBK
      (show (0 : Real) ∈ Ico 0 1 by norm_num)
theorem zVY (D : adw v g B) :
    D.parametrization '' sphere (0 : E2) 1 =
      (fun x : Hemisphere.Plane v => D.center • v + (D.aBK x : E3)) ''
        sphere (0 : Hemisphere.Plane v) 1 := by
  let J : Hemisphere.Plane v ≃ₗᵢ[Real] E2 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by
      intro heq
      simpa [heq] using D.avY)).repr
  let γ : S1 → E3 := fun q => D.parametrization q
  have hγ : ContMDiff (𝓡 1) (𝓡 3) ∞ γ :=
    D.da6.contMDiff.comp (contMDiff_coe_sphere (n := 1))
  have ju (q : S1) : inner Real v (γ q) = D.center := D.dWK q q.property
  have cQW (q : S1) : Injective (mfderiv (𝓡 1) (𝓡 3) γ q) := by
    change Injective (mfderiv (𝓡 1) (𝓡 3)
      (D.parametrization ∘ (Subtype.val : S1 → E2)) q)
    rw [mfderiv_comp q
      ((D.da6.contMDiff (q : E2)).mdifferentiableAt (by simp))
      (((contMDiff_coe_sphere (n := 1) (m := ∞)) q).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    apply (D.iJy q).comp
    convert! injective_mvfderiv_subtypeVal_sphere q
  let Q : S1 → E2 := fun q => J (D.aBK.symm
    ((Hemisphere.Plane v).orthogonalProjectionOnto (γ q)))
  have hQ : ContMDiff (𝓡 1) (𝓡 2) ∞ Q :=
    J.toContinuousLinearEquiv.contDiff.contMDiff.comp
      (D.aBK.symm.contMDiff.comp
        ((Hemisphere.Plane v).orthogonalProjectionOnto.contMDiff.comp hγ))
  have c3d (q : S1) : Q q ∈ sphere (0 : E2) 1 := by
    have hm : γ q ∈ (fun x : Hemisphere.Plane v =>
        D.center • v + (D.aBK x : E3)) '' sphere (0 : Hemisphere.Plane v) 1 := by
      rw [← D.mw3]
      exact ⟨mem_image_of_mem D.parametrization (sphere_subset_closedBall q.property), ju q⟩
    obtain ⟨z, hz, hzq⟩ := hm
    have hQq : Q q = J z := by
      change J (D.aBK.symm ((Hemisphere.Plane v).orthogonalProjectionOnto (γ q))) = _
      rw [← hzq]
      simp [Hemisphere.Plane,
        Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
    rw [hQq, mem_sphere_zero_iff_norm, J.norm_map]
    exact mem_sphere_zero_iff_norm.mp hz
  let C : S1 → S1 := fun q => ⟨Q q, c3d q⟩
  have hC : ContMDiff (𝓡 1) (𝓡 1) ∞ C := hQ.codRestrict_sphere c3d
  let L : S1 → E3 := fun q => D.center • v + (D.aBK (J.symm (q : E2)) : E3)
  have hL : ContMDiff (𝓡 1) (𝓡 3) ∞ L :=
    contMDiff_const.add ((Hemisphere.Plane v).subtypeL.contMDiff.comp
      (D.aBK.contMDiff.comp (J.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
        (contMDiff_coe_sphere (n := 1)))))
  have xg : γ = L ∘ C := by
    funext q
    change γ q = D.center • v + (D.aBK (J.symm
      (J (D.aBK.symm ((Hemisphere.Plane v).orthogonalProjectionOnto (γ q))))) : E3)
    rw [J.symm_apply_apply, D.aBK.apply_symm_apply]
    exact Poincare.Geometry.Manifold.fCq D.avY ju q
  have hbij (q : S1) : Bijective (mfderiv (𝓡 1) (𝓡 1) C q) := by
    have hchain := mfderiv_comp q ((hL (C q)).mdifferentiableAt (by simp))
      ((hC q).mdifferentiableAt (by simp))
    rw [← xg] at hchain
    have hinj : Injective (mfderiv (𝓡 1) (𝓡 1) C q) := by
      intro u w huw
      apply cQW q
      rw [hchain]
      exact congrArg (mfderiv (𝓡 1) (𝓡 3) L (C q)) huw
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := E1) (V₂ := E1) (f := (mfderiv (𝓡 1) (𝓡 1) C q).toLinearMap) rfl).mp hinj⟩
  have hsurj := Poincare.Geometry.Manifold.nL7 hC hbij
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    rw [← D.mw3]
    exact ⟨mem_image_of_mem D.parametrization (sphere_subset_closedBall hx), D.dWK x hx⟩
  · rintro y ⟨z, hz, rfl⟩
    let q : S1 := ⟨J z, by simpa only [mem_sphere_zero_iff_norm, J.norm_map] using hz⟩
    obtain ⟨p, hp⟩ := hsurj q
    refine ⟨(p : E2), p.property, ?_⟩
    change γ p = _
    rw [xg]
    change L (C p) = _
    rw [hp]
    change D.center • v + (D.aBK (J.symm (J z)) : E3) = _
    rw [J.symm_apply_apply]
theorem mw4 (D : adw v g B)
    {x : E2} (hx : x ∈ closedBall (0 : E2) 1) :
    (inner Real v (D.parametrization x)-D.center)/D.scale = 0 ↔
      x ∈ sphere (0 : E2) 1 := by
  constructor
  · intro hz
    have hh : inner Real v (D.parametrization x) = D.center := by
      have := (div_eq_zero_iff).mp hz
      exact sub_eq_zero.mp (this.resolve_right D.aIq)
    have hm : D.parametrization x ∈ D.parametrization '' sphere (0 : E2) 1 := by
      rw [D.zVY, ← D.mw3]
      exact ⟨mem_image_of_mem D.parametrization hx, hh⟩
    obtain ⟨y, hy, hxy⟩ := hm
    exact D.iJx hxy ▸ hy
  · intro hxS
    rw [D.dWK x hxS, sub_self, zero_div]
theorem zVZ (D : adw v g B)
    {x : E2} (hx : x ∈ ball (0 : E2) 1) :
    0 < (inner Real v (D.parametrization x)-D.center)/D.scale := by
  apply lt_of_le_of_ne (D.ezO (ball_subset_closedBall hx))
  intro hz
  have hS := (D.mw4 (ball_subset_closedBall hx)).mp hz.symm
  have hn := mem_sphere_zero_iff_norm.mp hS
  have hlt := mem_ball_zero_iff.mp hx
  linarith
theorem f4a (D : adw v g B)
    {p : S2} (hp : p ∈ D.chart '' ball (0 : E2) 1) :
    0 < (inner Real v (g p)-D.center)/D.scale := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [D.bGJ x (ball_subset_closedBall hx)]
  exact D.zVZ hx
end Poincare.Manifold.kG.adw
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qh Real (Fin 2)
private abbrev E3 := Qh Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
open Poincare.Geometry.Euclidean
namespace Reverse
theorem qzr
    {v : E3} (hv : ‖v‖ = 1) (b s : Real) (hs : s ≠ 0)
    (γ : S1 → Hemisphere.Plane v)
    (hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (fq : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (C Y : Set E3)
    (lP : C = agE hv b s hs A ''
      ((fun p : S2 => aKu v p • (p : E3)) ''
        {p : S2 | 0 ≤ inner Real v (p : E3)}))
    (hCY : C ⊆ Y)
    (zUa : ∀ q : S1, ∀ t ∈ Icc (-(1 / 4 : Real)) 0,
      (b + s * t) • v + (γ q : E3) ∈ Y) :
    ∃ (g : E2 → E3) (r η : Real),
      ContDiff Real ∞ g ∧ Injective g ∧
      (∀ x, Injective (fderiv Real g x)) ∧
      1 < r ∧ r < 5 / 4 ∧ r - 1 < η ∧
      g '' closedBall (0 : E2) 1 = C ∧
      g '' closedBall (0 : E2) r ⊆ Y ∧
      ∀ q : S1, ∀ ρ : Real, |ρ - 1| < η →
        g (ρ • (q : E2)) = (b + s * brB ρ) • v + (γ q : E3) := by
  obtain ⟨g, hg, hgi, hgd, _, _, ⟨η, hη, _, ad6⟩, _, hrange⟩ :=
    qt3 hv γ hγ A fq b s hs
  let r := 1 + min η (1 / 4) / 2
  have hmin : 0 < min η (1 / 4) := lt_min hη (by norm_num)
  have hr : 1 < r := by dsimp [r]; linarith
  have hr' : r < 5 / 4 := by dsimp [r]; linarith [min_le_right η (1 / 4)]
  have hrη : r - 1 < η := by dsimp [r]; linarith [min_le_left η (1 / 4)]
  have hcap : g '' closedBall (0 : E2) 1 = C := hrange.trans lP.symm
  refine ⟨g, r, η, hg, hgi, hgd, hr, hr', hrη, hcap, ?_, ad6⟩
  rintro y ⟨x, hx, rfl⟩
  by_cases hx1 : ‖x‖ ≤ 1
  · exact hCY (hcap ▸ mem_image_of_mem g (mem_closedBall_zero_iff.mpr hx1))
  have hxpos : 0 < ‖x‖ := by linarith
  let q : S1 := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']⟩
  have hqx : ‖x‖ • (q : E2) = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
  have hxη : |‖x‖ - 1| < η := by
    rw [abs_of_nonneg (by linarith : 0 ≤ ‖x‖ - 1)]
    linarith [mem_closedBall_zero_iff.mp hx]
  rw [← hqx, ad6 q ‖x‖ hxη]
  exact zUa q _ (qzh (by linarith)
    ((mem_closedBall_zero_iff.mp hx).trans hr'.le))
end Reverse
namespace aAp
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem zUb :
    ∃ (g : E2 → E3) (r η : Real),
      ContDiff Real ∞ g ∧ Injective g ∧
      (∀ x, Injective (fderiv Real g x)) ∧
      1 < r ∧ r < 5 / 4 ∧ r - 1 < η ∧
      g '' closedBall (0 : E2) 1 = S.aKt '' closedBall 0 1 ∧
      g '' closedBall (0 : E2) r ⊆ range S.ayM ∧
      ∀ q : S1, ∀ ρ : Real, |ρ - 1| < η →
        g (ρ • (q : E2)) =
          (c - S.a + S.s * Reverse.brB ρ) • v + (S.γ q : E3) := by
  apply Reverse.qzr S.avY (c - S.a) S.s
    S.s_pos.ne' S.γ S.iHW S.A S.dGY _ _ S.frb
  · rw [S.ez2]
    exact subset_union_left
  · intro q t ht
    have nW : -S.ε < -S.a + S.s * t := by
      have hmul := mul_le_mul_of_nonneg_left ht.1 S.s_pos.le
      linarith [S.bgd, S.ccG, S.a_pos]
    have j8 : -S.a + S.s * t ≤ -S.a := by
      have := mul_nonpos_of_nonneg_of_nonpos S.s_pos.le ht.2
      linarith
    refine ⟨S.T (q, -S.a + S.s * t), ?_⟩
    rw [S.cKX _ (S.qzp q nW j8),
      S.cylinder q _ ⟨nW, by linarith [S.a_pos, S.ε_pos]⟩]
    congr 2
    ring
theorem zUc :
    ∃ (g : E2 → E3) (r η : Real),
      ContDiff Real ∞ g ∧ Injective g ∧
      (∀ x, Injective (fderiv Real g x)) ∧
      1 < r ∧ r < 5 / 4 ∧ r - 1 < η ∧
      g '' closedBall (0 : E2) 1 = S.aKs '' closedBall 0 1 ∧
      g '' closedBall (0 : E2) r ⊆ range S.ay8 ∧
      ∀ q : S1, ∀ ρ : Real, |ρ - 1| < η →
        g (ρ • (q : E2)) =
          (c + S.a + (-S.s) * Reverse.brB ρ) • v + (S.γ q : E3) := by
  apply Reverse.qzr S.avY (c + S.a) (-S.s)
    (neg_ne_zero.mpr S.s_pos.ne') S.γ S.iHW S.A S.dGY _ _ S.frc
  · rw [S.ez3]
    exact subset_union_left
  · intro q t ht
    have tW : S.a + (-S.s) * t < S.ε := by
      have hmul := mul_le_mul_of_nonneg_left ht.1 S.s_pos.le
      linarith [S.bgd, S.ccG, S.a_pos]
    have j8 : S.a ≤ S.a + (-S.s) * t := by
      have := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr S.s_pos.le) ht.2
      linarith
    refine ⟨S.T (q, S.a + (-S.s) * t), ?_⟩
    rw [S.cKY _ (S.qzq q tW j8),
      S.cylinder q _ ⟨by linarith [S.a_pos, S.ε_pos], tW⟩]
    congr 2
    ring
end aAp
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.aAp
private abbrev E2 := Qh Real (Fin 2)
private abbrev E3 := Qh Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem zUj
    (B L D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hB : B '' sphere (0 : E3) 1 = range S.ayM)
    (kO : Disjoint (B '' closedBall (0 : E3) 1) (range S.ay8))
    (hDB : D '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1)
    (ake : L '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1)
    (g : E2 → E3) (hg : ContDiff Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 1 < r)
    (lP : g '' closedBall (0 : E2) 1 = S.aKt '' closedBall 0 1)
    (hsub : g '' closedBall (0 : E2) r ⊆ range S.ayM)
    (hfix : ∀ y ∈ g '' closedBall (0 : E2) r, D y = y) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' range S.ayM = L '' sphere (0 : E3) 1 ∧
      (∀ y ∈ S.aKt '' closedBall (0 : E2) 1, F y = y) ∧
      (∀ y ∈ (fun p => S.D (f p)) '' (S.T '' (univ ×ˢ Icc (-S.a) S.a)), F y = y) ∧
      ∀ y ∈ range S.ay8, F y = y := by
  let C := ((fun p => S.D (f p)) '' (S.T '' (univ ×ˢ Icc (-S.a) S.a))) ∪ range S.ay8
  have hC : IsClosed C := S.qzw.isClosed.union
    (isCompact_range S.fqY.contMDiff.continuous).isClosed
  have hBC : (B '' closedBall (0 : E3) 1) ∩ C ⊆ g '' closedBall (0 : E2) 1 := by
    rw [lP]
    rintro y ⟨hyB, mwQ | b7s⟩
    · exact S.zUk B hB kO ⟨hyB, mwQ⟩
    · exact False.elim (disjoint_left.mp kO hyB b7s)
  obtain ⟨F, hFC, bxR, hFB⟩ := Reverse.qzt
    B D (by rw [hDB]; exact ake) g hg hgi hgd hr (hB.symm ▸ hsub) hfix hC hBC
      ⟨v, mem_sphere_zero_iff_norm.mpr S.avY⟩
  have bpQ : F '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1 :=
    hFB.trans hDB
  refine ⟨F, ?_, lP ▸ bxR, fun y hy => hFC y (Or.inl hy),
    fun y hy => hFC y (Or.inr hy)⟩
  rw [← hB]
  exact Reverse.iI1 F B L bpQ
theorem zUl
    (B L D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hB : B '' sphere (0 : E3) 1 = range S.ay8)
    (kO : Disjoint (B '' closedBall (0 : E3) 1) (range S.ayM))
    (hDB : D '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1)
    (ake : L '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1)
    (g : E2 → E3) (hg : ContDiff Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 1 < r)
    (lP : g '' closedBall (0 : E2) 1 = S.aKs '' closedBall 0 1)
    (hsub : g '' closedBall (0 : E2) r ⊆ range S.ay8)
    (hfix : ∀ y ∈ g '' closedBall (0 : E2) r, D y = y) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' range S.ay8 = L '' sphere (0 : E3) 1 ∧
      (∀ y ∈ S.aKs '' closedBall (0 : E2) 1, F y = y) ∧
      (∀ y ∈ (fun p => S.D (f p)) '' (S.T '' (univ ×ˢ Icc (-S.a) S.a)), F y = y) ∧
      ∀ y ∈ range S.ayM, F y = y := by
  let C := ((fun p => S.D (f p)) '' (S.T '' (univ ×ˢ Icc (-S.a) S.a))) ∪ range S.ayM
  have hC : IsClosed C := S.qzw.isClosed.union
    (isCompact_range S.fqX.contMDiff.continuous).isClosed
  have hBC : (B '' closedBall (0 : E3) 1) ∩ C ⊆ g '' closedBall (0 : E2) 1 := by
    rw [lP]
    rintro y ⟨hyB, mwQ | b7s⟩
    · exact S.zUm B hB kO ⟨hyB, mwQ⟩
    · exact False.elim (disjoint_left.mp kO hyB b7s)
  obtain ⟨F, hFC, bxR, hFB⟩ := Reverse.qzt
    B D (by rw [hDB]; exact ake) g hg hgi hgd hr (hB.symm ▸ hsub) hfix hC hBC
      ⟨v, mem_sphere_zero_iff_norm.mpr S.avY⟩
  have bpQ : F '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1 :=
    hFB.trans hDB
  refine ⟨F, ?_, lP ▸ bxR, fun y hy => hFC y (Or.inl hy),
    fun y hy => hFC y (Or.inr hy)⟩
  rw [← hB]
  exact Reverse.iI1 F B L bpQ
end Poincare.Manifold.kG.aAp
end
end
section
open Set Metric unitInterval NormedSpace
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "D" => closedBall (0 : V2) 1
private noncomputable def cxc (r : ℝ) : I := projIcc 0 1 zero_le_one r
private theorem m0T : Qf cxc := continuous_projIcc (h := zero_le_one)
private theorem m0U {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    cxc r = ⟨r, hr⟩ := projIcc_of_mem zero_le_one hr
private theorem m0V : cxc 0 = 0 := by
  exact Subtype.ext (congrArg Subtype.val (m0U ⟨le_rfl, zero_le_one⟩))
private theorem rd0 : cxc 1 = 1 := by
  exact Subtype.ext (congrArg Subtype.val (m0U ⟨zero_le_one, le_rfl⟩))
theorem abu9
    {X : Type*} [Qb X] {N Y F : Set X}
    (gamma : C(Q, F)) (g : C(D, Y)) (A B : C(I × Q, Y))
    (hA0 : ∀ u : Q, (A (0, u) : X) = (gamma u : X))
    (hAB : ∀ u : Q, A (1, u) = B (0, u))
    (hB1 : ∀ u : Q, B (1, u) = g ⟨u, sphere_subset_closedBall u.property⟩)
    (hg : ∀ x : D, (g x : X) ∈ interior N)
    (hA : ∀ (t : I) (u : Q), 0 < (t : ℝ) → (A (t, u) : X) ∈ interior N)
    (hB : ∀ (t : I) (u : Q), (B (t, u) : X) ∈ interior N) :
    ∃ f : C(D, Y),
      (∀ u : Q, (f ⟨u, sphere_subset_closedBall u.property⟩ : X) = (gamma u : X)) ∧
      (∀ x : D, (x : V2) ∈ interior D → (f x : X) ∈ interior N) ∧
      (∀ (r : I) (u : Q), (r : ℝ) ≤ 1 / 3 →
        f (a07 V2 (r, u)) =
          g (a07 V2 (cxc (3 * (r : ℝ)), u))) ∧
      (∀ (r : I) (u : Q), 1 / 3 < (r : ℝ) → (r : ℝ) ≤ 2 / 3 →
        f (a07 V2 (r, u)) = B (cxc (2 - 3 * (r : ℝ)), u)) ∧
      ∀ (r : I) (u : Q), 2 / 3 < (r : ℝ) →
        f (a07 V2 (r, u)) = A (cxc (3 - 3 * (r : ℝ)), u) := by
  classical
  let inner : C(I × Q, Y) := g.comp ((a07 V2).comp
    ⟨fun z => (cxc (3 * (z.1 : ℝ)), z.2), by
      exact (m0T.comp (by fun_prop)).prodMk continuous_snd⟩)
  let mid : C(I × Q, Y) := B.comp
    ⟨fun z => (cxc (2 - 3 * (z.1 : ℝ)), z.2), by
      exact (m0T.comp (by fun_prop)).prodMk continuous_snd⟩
  let outer : C(I × Q, Y) := A.comp
    ⟨fun z => (cxc (3 - 3 * (z.1 : ℝ)), z.2), by
      exact (m0T.comp (by fun_prop)).prodMk continuous_snd⟩
  have hmid (z : I × Q) (hz : (z.1 : ℝ) = 2 / 3) : mid z = outer z := by
    change B (cxc (2 - 3 * (z.1 : ℝ)), z.2) =
      A (cxc (3 - 3 * (z.1 : ℝ)), z.2)
    rw [hz]
    norm_num only at *
    simpa only [m0V, rd0] using (hAB z.2).symm
  let ann : C(I × Q, Y) := ⟨fun z =>
    if (z.1 : ℝ) ≤ 2 / 3 then mid z else outer z,
    mid.continuous.if_le outer.continuous (by fun_prop) continuous_const hmid⟩
  have hinner (z : I × Q) (hz : (z.1 : ℝ) = 1 / 3) : inner z = ann z := by
    have eeh : (z.1 : ℝ) ≤ 2 / 3 := by rw [hz]; norm_num
    change g (a07 V2 (cxc (3 * (z.1 : ℝ)), z.2)) =
      if (z.1 : ℝ) ≤ 2 / 3 then mid z else outer z
    rw [if_pos eeh]
    change g (a07 V2 (cxc (3 * (z.1 : ℝ)), z.2)) =
      B (cxc (2 - 3 * (z.1 : ℝ)), z.2)
    rw [hz]
    norm_num only
    rw [rd0]
    simpa [a07] using (hB1 z.2).symm
  let radial : C(I × Q, Y) := ⟨fun z =>
    if (z.1 : ℝ) ≤ 1 / 3 then inner z else ann z,
    inner.continuous.if_le ann.continuous (by fun_prop) continuous_const hinner⟩
  have xg : Function.FactorsThrough radial (a07 V2) := by
    intro z w hzw
    obtain ⟨hr, hz | hu⟩ := (gWs V2 z w).mp hzw
    · have hw : w.1 = 0 := hr ▸ hz
      change (if (z.1 : ℝ) ≤ 1 / 3 then inner z else ann z) =
        if (w.1 : ℝ) ≤ 1 / 3 then inner w else ann w
      rw [if_pos (by rw [hz]; norm_num), if_pos (by rw [hw]; norm_num)]
      change g (a07 V2 (cxc (3 * (z.1 : ℝ)), z.2)) =
        g (a07 V2 (cxc (3 * (w.1 : ℝ)), w.2))
      simp [hz, hw, m0V, a07]
    · exact congrArg radial (Prod.ext hr hu)
  let f := (iWi V2).lift radial xg
  have hf (z : I × Q) : f (a07 V2 z) = radial z :=
    congrArg (fun k : C(I × Q, Y) => k z)
      ((iWi V2).lift_comp radial xg)
  have agO (r : I) (u : Q) (hr : (r : ℝ) ≤ 1 / 3) :
      f (a07 V2 (r, u)) =
        g (a07 V2 (cxc (3 * (r : ℝ)), u)) := by
    rw [hf]
    exact if_pos hr
  have agG (r : I) (u : Q) (hr : 1 / 3 < (r : ℝ)) (hr' : (r : ℝ) ≤ 2 / 3) :
      f (a07 V2 (r, u)) = B (cxc (2 - 3 * (r : ℝ)), u) := by
    rw [hf]
    change (if (r : ℝ) ≤ 1 / 3 then _ else if (r : ℝ) ≤ 2 / 3 then _ else _) = _
    rw [if_neg (not_le.mpr hr), if_pos hr']
    rfl
  have o9 (r : I) (u : Q) (hr : 2 / 3 < (r : ℝ)) :
      f (a07 V2 (r, u)) = A (cxc (3 - 3 * (r : ℝ)), u) := by
    rw [hf]
    change (if (r : ℝ) ≤ 1 / 3 then _ else if (r : ℝ) ≤ 2 / 3 then _ else _) = _
    rw [if_neg (by linarith), if_neg (not_le.mpr hr)]
    rfl
  refine ⟨f, ?_, ?_, agO, agG, o9⟩
  · intro u
    have hu : a07 V2 (1, u) = ⟨u, sphere_subset_closedBall u.property⟩ :=
      Subtype.ext (one_smul ℝ (u : V2))
    rw [← hu, o9 1 u (by norm_num)]
    simpa [m0V] using hA0 u
  · intro x hx
    obtain ⟨⟨r, u⟩, rfl⟩ := gbk V2 x
    have hr : (r : ℝ) < 1 := by
      rw [interior_closedBall _ one_ne_zero, mem_ball, dist_zero_right,
        iWj] at hx
      exact hx
    by_cases hri : (r : ℝ) ≤ 1 / 3
    · rw [agO r u hri]
      exact hg _
    · by_cases hrm : (r : ℝ) ≤ 2 / 3
      · rw [agG r u (lt_of_not_ge hri) hrm]
        exact hB _ _
      · rw [o9 r u (lt_of_not_ge hrm)]
        apply hA
        have ht : 3 - 3 * (r : ℝ) ∈ Icc (0 : ℝ) 1 := by
          constructor <;> linarith
        rw [m0U ht]
        change 0 < 3 - 3 * (r : ℝ)
        linarith
theorem j3.abva
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {N Y F : Set X}
    (hN : j3 e N) (j8 : Y ∩ frontier N = F)
    (gamma : C(Q, F)) (g : C(D, Y)) (A B : C(I × Q, Y))
    (hA0 : ∀ u : Q, (A (0, u) : X) = (gamma u : X))
    (hAB : ∀ u : Q, A (1, u) = B (0, u))
    (hB1 : ∀ u : Q, B (1, u) = g ⟨u, sphere_subset_closedBall u.property⟩)
    (kO : ∀ z : D, (g z : X) ∉ F)
    (hA : ∀ (t : I) (u : Q), 0 < (t : ℝ) → (A (t, u) : X) ∈ interior N)
    (hB : ∀ (t : I) (u : Q), (B (t, u) : X) ∈ interior N) :
    ∃ f : C(D, Y),
      (∀ u : Q, (f ⟨u, sphere_subset_closedBall u.property⟩ : X) = (gamma u : X)) ∧
      (∀ z : D, (f z : X) ∈ N) ∧
      (∀ z : D, (z : V2) ∈ interior D → (f z : X) ∈ interior N) ∧
      ∀ z : D, (f z : X) ∈ F ↔ (z : V2) ∈ Q := by
  let : Ql D :=
    Subtype.preconnectedSpace (convex_closedBall (0 : V2) 1).isPreconnected
  have hconn : IsPreconnected (_root_.Set.range (fun z : D => (g z : X))) :=
    isPreconnected_range (continuous_subtype_val.comp g.continuous)
  have hcover : _root_.Set.range (fun z : D => (g z : X)) ⊆ interior N ∪ Nᶜ := by
    rintro _ ⟨z, rfl⟩
    by_cases hz : (g z : X) ∈ N
    · exact Or.inl ((mem_interior_iff_notMem_frontier hz).mpr
        (fun h => kO z (j8 ▸ ⟨(g z).property, h⟩)))
    · exact Or.inr hz
  have hdisjoint : Disjoint (interior N) Nᶜ :=
    Set.disjoint_left.mpr (fun _ hi hc => hc (interior_subset hi))
  have hg : ∀ z : D, (g z : X) ∈ interior N := by
    rcases hconn.subset_or_subset isOpen_interior hN.closed.isOpen_compl
        hdisjoint hcover with hi | hc
    · exact fun z => hi (mem_range_self z)
    · let u : Q := dO.ajf
      have hin := hB 1 u
      rw [hB1 u] at hin
      exact False.elim (hc (mem_range_self _) (interior_subset hin))
  obtain ⟨f, hf, hfi, _⟩ := abu9 gamma g A B
    hA0 hAB hB1 hg hA hB
  have fwL {z : D} (hz : (z : V2) ∉ Q) : (z : V2) ∈ interior D := by
    rw [interior_closedBall _ one_ne_zero]
    exact lt_of_le_of_ne z.property hz
  have lW {z : D} (hz : (z : V2) ∈ Q) : (f z : X) ∈ F := by
    rw [hf ⟨z, hz⟩]
    exact (gamma ⟨z, hz⟩).property
  refine ⟨f, hf, ?_, hfi, ?_⟩
  · intro z
    by_cases hz : (z : V2) ∈ Q
    · exact hN.closed.frontier_subset ((j8.symm ▸ lW hz).2)
    · exact interior_subset (hfi z (fwL hz))
  · intro z
    refine ⟨?_, lW⟩
    intro hzF
    by_contra hz
    exact Set.disjoint_left.mp disjoint_interior_frontier (hfi z (fwL hz))
      ((j8.symm ▸ hzF).2)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abxn
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {R L P : Set X}
    (hR : j3 e R) (beF : IsConnected R) (j6 : bKn R)
    (hL : j3 e L) (hLc : Qd L) (bQU : IsConnected L) (hLR : L ⊆ R)
    (hP : IsClosed P) (hPR : P ⊆ R) (hBP : frontier R ⊆ P)
    (aHb : (Subtype.val : R → X) ⁻¹' P ⊆
      interior ((Subtype.val : R → X) ⁻¹' L))
    (hcompl : IsConnected (((Subtype.val : R → X) ⁻¹' L)ᶜ))
    (S : κ → Set X) (hS : ∀ i, Nonempty (oG e (S i)))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (aVG : ∀ i, S i ⊆ interior R)
    (cW : frontier L = frontier R ∪ ⋃ i, S i)
    (a b : κ) (hab : a ≠ b) :
    ∃ (cpS : Set X) (m : ℕ) (bnq : Fin m → Set X),
      0 < m ∧ m < Nat.card κ ∧ Qd cpS ∧ IsConnected cpS ∧
      L ⊆ cpS ∧ cpS ⊆ R ∧ j3 e cpS ∧
      (∀ i, Nonempty (oG e (bnq i))) ∧
      (Pairwise fun i j => Disjoint (bnq i) (bnq j)) ∧
      (∀ i, bnq i ⊆ interior R) ∧
      frontier cpS = frontier R ∪ ⋃ i, bnq i ∧
      frontier ((Subtype.val : R → X) ⁻¹' cpS) =
        (Subtype.val : R → X) ⁻¹' (⋃ i, bnq i) ∧
      IsConnected (((Subtype.val : R → X) ⁻¹' cpS)ᶜ) ∧
      (Subtype.val : R → X) ⁻¹' P ⊆ interior ((Subtype.val : R → X) ⁻¹' cpS) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let gWC := {i : κ // i ≠ a ∧ i ≠ b}
  let F : Set X := ⋃ i : gWC, S i.val
  let pair : Fin 2 → Set X := Fin.cases (S a) (fun _ => S b)
  have csS : IsClosed F :=
    isClosed_iUnion_of_finite fun i : gWC =>
      (Classical.choice (hS i.val)).dHK.1.isClosed
  have bzV : F ⊆ interior R := iUnion_subset fun i : gWC => aVG i.val
  have hpair (i : Fin 2) : Nonempty (oG e (pair i)) := by
    fin_cases i
    · exact hS a
    · exact hS b
  have abxy (i : Fin 2) : pair i ⊆ interior R := by
    fin_cases i
    · exact aVG a
    · exact aVG b
  have abxz : Pairwise fun i j => Disjoint (pair i) (pair j) := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact False.elim (hij rfl)
      · exact hdisjoint hab
    · fin_cases j
      · exact (hdisjoint hab).symm
      · exact False.elim (hij rfl)
  have hFa : Disjoint F (S a) := by
    apply disjoint_left.mpr
    intro x hxF hxa
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxF
    exact disjoint_left.mp (hdisjoint i.property.1) hi hxa
  have hFb : Disjoint F (S b) := by
    apply disjoint_left.mpr
    intro x hxF hxb
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxF
    exact disjoint_left.mp (hdisjoint i.property.2) hi hxb
  have daT (i : Fin 2) : Disjoint F (pair i) := by
    fin_cases i
    · exact hFa
    · exact hFb
  have hunion : (⋃ i, S i) = F ∪ (S a ∪ S b) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      by_cases hia : i = a
      · exact Or.inr (Or.inl (hia ▸ hi))
      by_cases hib : i = b
      · exact Or.inr (Or.inr (hib ▸ hi))
      exact Or.inl (mem_iUnion.mpr ⟨⟨i, hia, hib⟩, hi⟩)
    · rintro (hxF | hxa | hxb)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hxF
        exact mem_iUnion.mpr ⟨i.val, hi⟩
      · exact mem_iUnion.mpr ⟨a, hxa⟩
      · exact mem_iUnion.mpr ⟨b, hxb⟩
  have arA : frontier L = (frontier R ∪ F) ∪ (pair 0 ∪ pair 1) := by
    change frontier L = (frontier R ∪ F) ∪ (S a ∪ S b)
    rw [cW, hunion, union_assoc]
  obtain ⟨K, T, hKc, a89, hLK, hKR, _, hK, hT, bO7, hFT, hfr, hrel, cVb, _⟩ :=
    hR.abxg hL hLc bQU hLR hP hPR hBP
      aHb hcompl csS bzV pair (fun i => Classical.choice (hpair i))
      abxy abxz daT arA
  let New := Option gWC
  let S' : New → Set X
    | none => T
    | some i => S i.val
  have hS' (i : New) : Nonempty (oG e (S' i)) := by
    cases i with
    | none => exact hT
    | some i => exact hS i.val
  have reZ (i : New) : S' i ⊆ interior R := by
    cases i with
    | none => exact bO7
    | some i => exact aVG i.val
  have re0 : Pairwise fun i j => Disjoint (S' i) (S' j) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j => exact hFT.symm.mono subset_rfl (subset_iUnion (fun i : gWC => S i.val) j)
    | some i =>
      cases j with
      | none => exact hFT.mono (subset_iUnion (fun j : gWC => S j.val) i) subset_rfl
      | some j =>
        exact hdisjoint (fun h => hij (congrArg some (Subtype.ext h)))
  have re1 : (⋃ i, S' i) = F ∪ T := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      cases i with
      | none => exact Or.inr hi
      | some i => exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
    · rintro (hxF | hxT)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hxF
        exact mem_iUnion.mpr ⟨some i, hi⟩
      · exact mem_iUnion.mpr ⟨none, hxT⟩
  have aHS : frontier K = frontier R ∪ ⋃ i, S' i := by
    rw [re1]
    exact hfr
  have abxA : frontier ((Subtype.val : R → X) ⁻¹' K) =
      (Subtype.val : R → X) ⁻¹' (⋃ i, S' i) := by
    rw [re1]
    exact hrel
  let m1L : New → κ
    | none => a
    | some i => i.val
  have hinj : Function.Injective m1L := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact False.elim (j.property.1 hij.symm)
    | some i =>
      cases j with
      | none => exact False.elim (i.property.1 hij)
      | some j => exact congrArg some (Subtype.ext hij)
  have aso : b ∉ range m1L := by
    rintro ⟨i, hi⟩
    cases i with
    | none => exact hab hi
    | some i => exact i.property.2 hi
  have hcard : Nat.card New < Nat.card κ := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_of_notMem m1L hinj aso
  obtain ⟨cpS, m, pick, hm, hbound, m1C, m1D, abxB, m1E,
    m1F, m1G, m1H, m1I, m1J⟩ :=
    reU hR beF j6 hK hKc a89 hKR
      S' hS' re0 reZ aHS abxA hBP cVb
  exact ⟨cpS, m, fun i => S' (pick i), hm, hbound.trans_lt hcard,
    m1C, m1D, hLK.trans abxB, m1E, m1F, fun i => hS' (pick i),
    fun _ _ hij => re0 (fun h => hij (pick.injective h)),
    fun i => reZ (pick i), m1G, m1H, m1I, m1J⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
namespace uY
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {L : Set X} {j : V2 → X}
def adB (P : uY e L j) (b : Bool) : Set X :=
  P.map '' (D ×ˢ {if b then (1 / 2 : ℝ) else -(1 / 2)})
def aw0 (P : uY e L j) (b : Bool) : Set X :=
  P.map '' (Q ×ˢ {if b then (1 / 2 : ℝ) else -(1 / 2)})
theorem b7z (b : Bool) :
    D ×ˢ {if b then (1 / 2 : ℝ) else -(1 / 2)} ⊆ D ×ˢ Icc (-1 : ℝ) 1 := by
  rintro z ⟨hz, ht⟩
  refine ⟨hz, ?_⟩
  have heq : z.2 = if b then (1 / 2 : ℝ) else -(1 / 2) := ht
  rw [heq]
  cases b <;> norm_num
theorem qL0 (P : uY e L j) (b : Bool) :
    Qd (P.adB b) :=
  ((isCompact_closedBall (0 : V2) 1).prod isCompact_singleton).image_of_continuousOn
    (P.polyhedral.continuousOn.mono (b7z b))
theorem bYy (P : uY e L j) (b : Bool) :
    IsConnected (P.adB b) :=
  ((isConnected_closedBall (x := (0 : V2)) zero_le_one).prod isConnected_singleton).image
    P.map (P.polyhedral.continuousOn.mono (b7z b))
theorem dXq (P : uY e L j) (b : Bool) :
    Disjoint (P.adB b) (P.adB (!b)) := by
  apply disjoint_left.mpr
  rintro x ⟨z, hz, hx⟩ ⟨w, hw, hy⟩
  have hzw := P.injective (b7z b hz) (b7z (!b) hw)
    (hx.trans hy.symm)
  have ht : z.2 = if b then (1 / 2 : ℝ) else -(1 / 2) := hz.2
  have hu : w.2 = if !b then (1 / 2 : ℝ) else -(1 / 2) := hw.2
  have hh := congrArg Prod.snd hzw
  rw [ht, hu] at hh
  cases b <;> norm_num at hh
theorem cwi (P : uY e L j) (b : Bool) :
    P.aw0 b ⊆ P.adB b :=
  image_mono (prod_mono sphere_subset_closedBall subset_rfl)
theorem aZb (P : uY e L j) :
    P.agy = P.adB false ∪ P.adB true := by
  simp only [agy, adB, Bool.false_eq_true, ↓reduceIte]
  rw [← image_union, ← prod_union]
  rfl
theorem b7y (P : uY e L j) :
    P.agy ⊆ P.wR := by
  rintro x ⟨z, hz, rfl⟩
  refine ⟨z, ⟨hz.1, ?_⟩, rfl⟩
  have ht : z.2 = -(1 / 2 : ℝ) ∨ z.2 = 1 / 2 := hz.2
  rcases ht with ht | ht <;> rw [ht] <;> norm_num
theorem rfL (P : uY e L j)
    {F anW : Set X} (hnew : anW = (F \ P.acw) ∪ P.agy) :
    anW ∩ P.wR = P.agy := by
  apply Subset.antisymm
  · rintro x ⟨hx, ⟨z, hz, rfl⟩⟩
    rcases hnew.subset hx with hold | j6
    · have ht : z.2 = -(1 / 2 : ℝ) ∨ z.2 = 1 / 2 := by
        by_contra h
        push Not at h
        exact hold.2 ⟨z, ⟨hz.1,
          lt_of_le_of_ne hz.2.1 h.1.symm, lt_of_le_of_ne hz.2.2 h.2⟩, rfl⟩
      exact ⟨z, ⟨hz.1, ht⟩, rfl⟩
    · exact j6
  · intro x hx
    exact ⟨hnew.symm.subset (Or.inr hx), P.b7y hx⟩
theorem rfW (P : uY e L j)
    {U F : Set X} (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U) (b : Bool) :
    P.aw0 b ⊆ F := by
  rintro x ⟨z, hz, rfl⟩
  have ht : z.2 = if b then (1 / 2 : ℝ) else -(1 / 2) := hz.2
  apply (P.eD4 j8 cQ z ?_).mpr hz.1
  refine ⟨sphere_subset_closedBall hz.1, ?_⟩
  rw [ht]
  cases b <;> norm_num
theorem abzk (P : uY e L j)
    {U F anW S : Set X} (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (hnew : anW = (F \ P.acw) ∪ P.agy)
    (hS : S ⊆ anW) (b : Bool) (atY : Disjoint S (P.adB (!b))) :
    S \ (P.adB b \ P.aw0 b) ⊆ F := by
  intro x hx
  have adJ : P.agy = P.adB b ∪ P.adB (!b) := by
    rw [P.aZb]
    cases b <;> simp [union_comm]
  rcases hnew.subset (hS hx.1) with hold | hcap
  · exact hold.1
  · rcases adJ.subset hcap with abzK | abZ
    · have lW : x ∈ P.aw0 b := by
        by_contra h
        exact hx.2 ⟨abzK, h⟩
      exact P.rfW j8 cQ b lW
    · exact False.elim (disjoint_left.mp atY hx.1 abZ)
end uY
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem uY.abzm
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {L U F : Set X} {j : V2 → X}
    (P : uY e L j) (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (rim : C(Q, F)) (lW : ∀ u : Q, (rim u : X) = j u)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1)
    (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
    ∃ (bUW : C(Q, F)) (H : rim.Homotopy bUW),
      (∀ u : Q, (bUW u : X) = P.map (u, s)) ∧
      (∀ z : unitInterval × Q, (H z : X) = P.map (z.2, (z.1 : ℝ) * s)) ∧
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (dO.acZ.map bUW.continuous)) ≠ 1 := by
  have hPF := P.eD4 j8 cQ
  have hprod (z : unitInterval × Q) :
      ((z.2 : V2), (z.1 : ℝ) * s) ∈ D ×ˢ Icc (-1 : ℝ) 1 := by
    refine ⟨sphere_subset_closedBall z.2.property, ?_, ?_⟩ <;>
      nlinarith [z.1.property.1, z.1.property.2, hs.1, hs.2,
        mul_nonneg z.1.property.1 (sub_nonneg.mpr hs.2),
        mul_nonneg z.1.property.1 (sub_nonneg.mpr hs.1)]
  let sweep : C(unitInterval × Q, F) :=
    ⟨fun z => ⟨P.map (z.2, (z.1 : ℝ) * s),
      (hPF _ (hprod z)).mpr z.2.property⟩,
      (P.polyhedral.continuousOn.comp_continuous
        (by fun_prop) hprod).subtype_mk _⟩
  let bUW : C(Q, F) := sweep.comp ⟨fun u => (1, u), by fun_prop⟩
  have hcap (u : Q) : (bUW u : X) = P.map (u, s) := by
    change P.map (u, (1 : ℝ) * s) = _
    rw [one_mul]
  let H : rim.Homotopy bUW :=
    { toContinuousMap := sweep
      map_zero_left := by
        intro u
        apply Subtype.ext
        change P.map (u, (0 : ℝ) * s) = (rim u : X)
        rw [zero_mul, P.central u (sphere_subset_closedBall u.property), lW]
      map_one_left := fun _ => rfl }
  refine ⟨bUW, H, hcap, fun _ => rfl, ?_⟩
  intro aag
  apply anv
  exact Path.Homotopic.Quotient.eq.mpr
    (H.re7 dO.acZ (Path.Homotopic.Quotient.exact aag))
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {L U F : Set X} {j : V2 → X}
theorem iXI (P : uY e L j)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U) :
    F ∩ P.wR = P.map '' (Q ×ˢ J) := by
  ext y
  constructor
  · rintro ⟨hy, z, hz, rfl⟩
    have aP5 : z ∈ D ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    exact ⟨z, ⟨(P.eD4 j8 cQ z aP5).mp hy, hz.2⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have aP5 : z ∈ D ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨sphere_subset_closedBall hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    exact ⟨(P.eD4 j8 cQ z aP5).mpr hz.1,
      z, ⟨sphere_subset_closedBall hz.1, hz.2⟩, rfl⟩
theorem abzP (P : uY e L j)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U) :
    Qd (F ∩ P.wR) := by
  rw [P.iXI j8 cQ]
  apply ((isCompact_sphere (0 : V2) 1).prod isCompact_Icc).image_of_continuousOn
  apply P.polyhedral.continuousOn.mono
  intro z hz
  exact ⟨sphere_subset_closedBall hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
theorem abzQ (P : uY e L j)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U) :
    IsConnected (F ∩ P.wR) := by
  rw [P.iXI j8 cQ]
  apply ((isConnected_sphere (by simp) (0 : V2) zero_le_one).prod
    (isConnected_Icc (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2))).image
  apply P.polyhedral.continuousOn.mono
  intro z hz
  exact ⟨sphere_subset_closedBall hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
theorem abzR (P : uY e L j)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U) :
    j '' Q ⊆ F ∩ P.wR := by
  rw [P.iXI j8 cQ]
  rintro y ⟨z, hz, rfl⟩
  exact ⟨(z, 0), ⟨hz, by norm_num⟩, P.central z (sphere_subset_closedBall hz)⟩
theorem aby7 (P : uY e L j)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    {n : ℕ} (S : Fin n → Set X) (hcover : (⋃ i, S i) = F)
    (aqt : ∀ i, ∀ y ∈ S i, connectedComponentIn F y = S i)
    (hdisjoint : Pairwise fun i k => Disjoint (S i) (S k)) :
    ∃ c : Fin n,
      Qd (F ∩ P.wR) ∧ IsConnected (F ∩ P.wR) ∧
      (F ∩ P.wR).Nonempty ∧ F ∩ P.wR ⊆ S c ∧
      (∀ i, F ∩ P.wR ⊆ S i ↔ c = i) ∧
      (∀ i, i ≠ c → Disjoint (S i) P.wR) ∧
      j '' Q ⊆ S c ∧ ∀ u : Q, connectedComponentIn F (j u) = S c := by
  have hconn := P.abzQ j8 cQ
  obtain ⟨y, hy⟩ := hconn.nonempty
  obtain ⟨c, hcy⟩ := mem_iUnion.mp (hcover.symm.subset hy.1)
  have hsub : F ∩ P.wR ⊆ S c :=
    (hconn.isPreconnected.subset_connectedComponentIn hy inter_subset_left).trans
      (aqt c y hcy).subset
  have lW : j '' Q ⊆ S c :=
    (P.abzR j8 cQ).trans hsub
  refine ⟨c, P.abzP j8 cQ,
    hconn, hconn.nonempty, hsub, ?_, ?_, lW, ?_⟩
  · intro i
    constructor
    · intro hi
      by_contra hne
      exact disjoint_left.mp (hdisjoint hne) (hsub hy) (hi hy)
    · intro hi
      exact hi ▸ hsub
  · intro i hic
    apply disjoint_left.mpr
    intro z hzi dP9
    have hzF : z ∈ F := hcover.subset (mem_iUnion.mpr ⟨i, hzi⟩)
    exact disjoint_left.mp (hdisjoint hic) hzi (hsub ⟨hzF, dP9⟩)
  · intro u
    exact aqt c (j u) (lW ⟨u, u.property, rfl⟩)
end PoincareMT.aY.uY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abzS
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {K H L Y F : Set X}
    (hK : j3 e K) (hH : j3 e H) (hKH : K ⊆ interior H)
    (hL : L = H ∩ (interior K)ᶜ) (j8 : Y ∩ frontier K = F) :
    (interior H ∩ Y) ∩ frontier L = F := by
  obtain ⟨hext, eiX⟩ := hK.compl_interior
  have fq : frontier (interior K)ᶜ ⊆ interior H := by
    rw [eiX]
    exact hK.closed.frontier_subset.trans hKH
  have cW : frontier L = frontier K ∪ (frontier H ∩ (interior K)ᶜ) := by
    rw [hL, Set.f5F hH.closed hext.closed
      fq, eiX]
  have hFH : F ⊆ interior H :=
    j8.symm.subset.trans (inter_subset_right.trans (hK.closed.frontier_subset.trans hKH))
  exact rfR j8 hFH cW
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "T" => Icc (-1 : ℝ) 1
theorem uY.iXD
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {K F Y : Set X} {j : V2 → X}
    (P : uY e K j) (hFY : F ⊆ Y) (hPY : MapsTo P.map (D ×ˢ T) Y) :
    F ∪ P.wR ⊆ Y := by
  rintro x (hx | ⟨z, hz, rfl⟩)
  · exact hFY hx
  · exact hPY ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
theorem uY.abzC
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {K F Y : Set X} {j : V2 → X}
    (P : uY e K j) (hF : Qd F)
    (hPF : ∀ z ∈ D ×ˢ T, P.map z ∈ F ↔ z.1 ∈ Q)
    (ahi : IsOpen ((Subtype.val : F → X) ⁻¹'
      (P.map '' (Q ×ˢ Ioo (-(3 / 4 : ℝ)) (3 / 4)))))
    (hFY : F ⊆ Y) (hPY : MapsTo P.map (D ×ˢ T) Y)
    (fga : ∀ (x : F) (p : Path x x),
      (p.map (ContinuousMap.inclusion hFY).continuous).Homotopic
        (Path.refl ((ContinuousMap.inclusion hFY) x)))
    (x : (F ∪ P.wR : Set X)) (p : Path x x) :
    (p.map (ContinuousMap.inclusion (P.iXD hFY hPY)).continuous).Homotopic
      (Path.refl ((ContinuousMap.inclusion (P.iXD hFY hPY)) x)) := by
  let Z := F ∪ P.wR
  let core := P.map '' (closedBall (0 : V2) (1 / 2) ×ˢ J)
  let rE := P.map '' (Q ×ˢ Ioo (-(3 / 4 : ℝ)) (3 / 4))
  let U : Set Z := (Subtype.val : Z → X) ⁻¹' coreᶜ
  let V : Set Z := (Subtype.val : Z → X) ⁻¹' (P.wR ∪ rE)
  let Us := Z \ core
  let f : C(Z, Y) := ContinuousMap.inclusion (P.iXD hFY hPY)
  obtain ⟨hU, hV, hcover, _, _⟩ := P.abzu hF hPF ahi
  have htop : ContractibleSpace V ∧ IsPathConnected (U ∩ V) := by
    have hc : P.map '' bzq.cover = P.wR ∪ rE := by
      simp only [bzq.cover, bzq.block, bzq.arn,
        image_union, neg_div, uY.wR, rE]
    have lP : P.map '' bzq.core = core := by
      simp only [bzq.core, core, neg_div]
    have ht := P.abzv hPF
    dsimp only at ht
    rw [hc, lP] at ht
    exact ht
  letI : ContractibleSpace V := htop.1
  have hVp : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨r, H, _, _⟩ := abzD P F hF hPF
  let HY := (ContinuousMap.Homotopy.refl f).comp H
  have m2h (a : Z) (q : Path a a) (hq : ∀ t, q t ∈ U) :
      (q.map f.continuous).Homotopic (Path.refl (f a)) := by
    have ha : (a : X) ∉ core := by simpa only [Path.source, U, mem_preimage, mem_compl_iff] using hq 0
    let aU : Us := ⟨a, a.property, ha⟩
    let qU : Path aU aU := {
      toFun := fun t => ⟨q t, (q t).property, hq t⟩
      continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (fun z : Z => (z : X)) q.source)
      target' := Subtype.ext (congrArg (fun z : Z => (z : X)) q.target) }
    have hlast := fga (r aU) (qU.map r.continuous)
    have hlast' : (qU.map (f.comp
        ((ContinuousMap.inclusion (subset_union_left : F ⊆ Z)).comp r)).continuous).Homotopic
        (Path.refl ((f.comp
          ((ContinuousMap.inclusion (subset_union_left : F ⊆ Z)).comp r)) aU)) := by
      exact hlast
    have h := HY.re7 qU hlast'
    exact h
  have iXE (a : Z) (q : Path a a) (hq : ∀ t, q t ∈ V) :
      (q.map f.continuous).Homotopic (Path.refl (f a)) := by
    let aV : V := ⟨a, by simpa using hq 0⟩
    let qV : Path aV aV := {
      toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
    have h := SimplyConnectedSpace.paths_homotopic qV (Path.refl aV)
    let incl : C(V, Y) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
    exact h.map incl
  exact VanKampen.abzF f U V hU hV hcover
    hVp htop.2 m2h iXE x p
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {U V M ι : Type*} [Qc U] [Qe ℝ U]
  [Qc V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ V} {j : V → t.Carrier} {R : Set M} {boundary : Set V}
namespace a9E
variable (D : a9E step K j R boundary)
theorem mWC
    (hcard : ∀ a ∈ K.faces, a.card ≤ 3)
    (i : Fin D.length) (old : (D.prior i.val).faces)
    {a b : Finset V3} (ha : a ∈ (D.motions i).aJV.faces)
    (ha0 : a ∉ (D.motions i).aH3.faces)
    (hb : b ∈ ((D.motions i).targets old).faces)
    (ha3 : a.card = 3) (hb3 : b.card = 3)
    (hspan : affineSpan ℝ
      ((D.motions i).coordinates.map 1 '' (a : Set V3) ∪ (b : Set V3)) = ⊤)
    {p : V3} (hpa : p ∈ intrinsicInterior ℝ
      (convexHull ℝ ((D.motions i).coordinates.map 1 '' (a : Set V3))))
    (hpb : p ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set V3)))
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : Qa V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ z ∈ H.source,
        z ∈ (D.motions i).coordinates.map 1 '' (D.motions i).aJV.space ↔
          (H z).2 = 0) ∧
      ∀ z ∈ H.source, z ∈ ((D.motions i).targets old).space ↔ (H z).1.1 = 0 := by
  classical
  let m := D.motions i
  let F := m.coordinates.map 1
  have hF : m.aJV.n9 F := fun c hc ↦ m.bQ6 c (m.cw6 hc)
  let A := hF.afc F.injective.injOn
  have hAf : A.faces.Finite := hF.apx F.injective.injOn
    (m.duy.subset m.cw6)
  have hAs : A.space = F '' m.aJV.space := hF.akX F.injective.injOn
  have hAa : a.image F ∈ A.faces := by
    rw [hF.aq0 F.injective.injOn]
    exact ⟨a, ha, rfl⟩
  have c7n : (a.image F).card = 3 := (Finset.card_image_of_injective _ F.injective).trans ha3
  have n8 : D.face i ∈ D.source.faces := (D.cMC.subset ⟨i, rfl⟩).1
  obtain ⟨_, _, _, _, hfree⟩ := m.e3a D.a9B n8
    (D.fkX i) (D.states i.val).bnz (D.aP8 i).fuQ
    (D.aP8 i).finite_support (D.aP8 i).aTZ
  have dpe : ∀ c ∈ A.faces, a.image F ⊆ c → c = a.image F := by
    intro c hc hac
    rw [hF.aq0 F.injective.injOn] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    have had : a ⊆ d := (Finset.image_subset_image_iff F.injective).mp hac
    have hd0 : d ∉ m.aH3.faces := by
      intro hd0
      exact ha0 (m.aH3.down_closed hd0 had (m.aJV.nonempty_of_mem_faces ha))
    have hd3 := (hfree d hd hd0).2.trans (D.fvQ hcard n8)
    have heq : a = d := Finset.eq_of_subset_of_card_le had (by omega)
    exact congrArg (fun d : Finset V3 ↦ d.image F) heq.symm
  have cRM : ∀ c ∈ (m.targets old).faces, b ⊆ c → c = b := by
    intro c hc hbc
    have hc3 := (m.eDw old c hc).trans
      (D.fvQ hcard (D.fvU i.val old.property))
    exact (Finset.eq_of_subset_of_card_le hbc (by omega)).symm
  have mWD : affineSpan ℝ ((a.image F : Set V3) ∪ (b : Set V3)) = ⊤ := by
    simpa only [Finset.coe_image] using hspan
  have hpa' : p ∈ intrinsicInterior ℝ (convexHull ℝ (a.image F : Set V3)) := by
    simpa only [Finset.coe_image] using hpa
  obtain ⟨H, hpH, hHO, hH0, hH, hHi, hHA, hHB⟩ :=
    A.mWE (by simp) (m.targets old)
      hAf (m.cMA old) hAa hb c7n hb3 dpe cRM mWD hpa' hpb hO hpO
  refine ⟨H, hpH, hHO, hH0, hH, hHi, ?_, hHB⟩
  intro z hz
  rw [← hAs]
  exact hHA z hz
end a9E
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qc U] [Qe ℝ U]
  [Qc V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ V} {j : V → t.Carrier} {R : Set M} {boundary : Set V}
namespace a9E
variable (D : a9E step K j R boundary)
def endpoint : V → t.Carrier := (D.states D.length).map
def projected : V → s.Carrier := (step.projection ∘ step.inclusion) ∘ D.endpoint
omit [FiniteDimensional ℝ V] in
theorem iTS : e5 t.charts D.endpoint K.space := by
  change e5 t.charts (D.states D.length).map K.space
  rw [← D.subdivision.aaN]
  exact (D.states D.length).bnz
omit [FiniteDimensional ℝ V] in
theorem eDx : IsEmbedding (fun x : K.space ↦ D.endpoint x) :=
  (D.states D.length).embedding.comp (Homeomorph.setCongr D.subdivision.aaN.symm).isEmbedding
omit [FiniteDimensional ℝ V] in
theorem iTN : EqOn D.endpoint j boundary :=
  (D.q7l D.length le_rfl).mono D.gVb
omit [FiniteDimensional ℝ V] in
theorem mV1 : EqOn D.projected ((step.projection ∘ step.inclusion) ∘ j) boundary :=
  fun _ hx ↦ congrArg (step.projection ∘ step.inclusion) (D.iTN hx)
omit [FiniteDimensional ℝ V] in
theorem iTT : MapsTo D.projected K.space (s.projection ⁻¹' R) := by
  intro x hx
  have h := (D.states D.length).region (D.subdivision.aaN.symm.subset hx)
  change t.projection (D.endpoint x) ∈ R at h
  change s.projection (step.projection (step.inclusion (D.endpoint x))) ∈ R
  rwa [← step.bKi]
omit [FiniteDimensional ℝ V] in
theorem e3c : ∀ x ∈ K.space,
    D.projected x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ boundary := by
  intro x hx
  have h := (D.states D.length).proper x (D.subdivision.aaN.symm.subset hx)
  rw [step.frontier_preimage R] at h
  exact h
theorem abeW (hK : K.faces.Finite)
    (hb : Qd boundary) (lW : InjOn (t.projection ∘ j) boundary) :
    ∃ (O : Set s.Carrier) (ε : ℝ),
      IsOpen O ∧ D.projected '' boundary ⊆ O ∧ 0 < ε ∧
      cthickening ε boundary ⊆ (aac D.projected K.space)ᶜ ∧
      K.space ∩ D.projected ⁻¹' O = K.space \ aac D.projected K.space ∧
      ∀ x ∈ K.space, x ∈ cthickening ε boundary →
        ∀ y ∈ K.space, D.projected x = D.projected y → x = y := by
  have hbK : boundary ⊆ K.space := D.gVb.trans
    ((SimplicialComplex.zV D.iTU).trans D.subdivision.aaN.subset)
  have kZ : ∀ x ∈ K.space,
      D.endpoint x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ boundary := by
    intro x hx
    exact (D.states D.length).proper x (D.subdivision.aaN.symm.subset hx)
  have b3k : InjOn (t.projection ∘ D.endpoint) boundary := by
    intro x hx y hy hxy
    apply lW hx hy
    change t.projection (j x) = t.projection (j y)
    change t.projection (D.endpoint x) = t.projection (D.endpoint y) at hxy
    rwa [D.iTN hx, D.iTN hy] at hxy
  obtain ⟨G, O, ε, _, hGs, _, _, _, hO, hbO, hε, ad6, hpre, _, af9⟩ :=
    step.mV3 K hK D.iTS D.eDx
      boundary hb hbK R kZ b3k
  rw [hGs] at ad6 hpre
  exact ⟨O, ε, hO, hbO, hε, ad6, hpre, af9⟩
end a9E
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem iSJ
    {E Y X ι : Type*} [Qb E] [Qb Y]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : E → X} {g : Y → X}
    {S U : Set E} {T V : Set Y} {R : Set X}
    (hS : Qd S) (hT : Qd T) (hUS : U ⊆ S) (hVT : V ⊆ T)
    (hU : IsOpen ((Subtype.val : S → E) ⁻¹' U))
    (hV : IsOpen ((Subtype.val : T → Y) ⁻¹' V))
    (hf : Qi f S) (hg : Qi g T)
    (H : U ≃ₜ V) (aas : ∀ x : U, g (H x) = f x)
    (p : aac f S → aac f S)
    (hunique : ∀ (x : aac f S) (y : E), y ∈ S →
      f x = f y → (x : E) ≠ y → y = (p x : E))
    (an4 : aac g T ⊆ V)
    (mD : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x ≠ y →
      Nonempty (arZ e f S R x y)) :
    ∀ x ∈ T, ∀ y ∈ T, g x = g y → x ≠ y →
      Nonempty (arZ e g T R x y) := by
  intro x hx y hy hxy hne
  have hxV : x ∈ V := an4 ⟨hx, y, hy, hxy, hne⟩
  have hyV : y ∈ V := an4 ⟨hy, x, hx, hxy.symm, Ne.symm hne⟩
  let a : U := H.symm ⟨x, hxV⟩
  let b : U := H.symm ⟨y, hyV⟩
  have ha : (H a : Y) = x := congrArg Subtype.val (H.apply_symm_apply _)
  have hb : (H b : Y) = y := congrArg Subtype.val (H.apply_symm_apply _)
  have hab : f a = f b := by
    rw [← aas a, ← aas b, ha, hb]
    exact hxy
  have habne : (a : E) ≠ b := by
    intro hh
    have heq := congrArg (fun z : U ↦ (H z : Y)) (Subtype.ext hh)
    exact hne (ha.symm.trans (heq.trans hb))
  obtain ⟨C⟩ := mD a (hUS a.property) b (hUS b.property) hab habne
  obtain ⟨C', _⟩ := C.abbm hS hT hUS hVT hU hV hf hg H aas
    p hunique an4 a b hab habne univ isOpen_univ (mem_univ _)
  rw [ha, hb] at C'
  exact ⟨C'⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open PoincareMT.aY.dO.aef
open dO
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem anM.mVr
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R)
    (hf : e5 e f D2) (he : j3 e R)
    (hin : MapsTo f D2 R) (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    {L d b : ℝ} (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (τ : (P2 × ℝ) → X) (hτ : e5 e τ (aSs L d))
    (abD : ∀ z ∈ aSs L d, ∀ w ∈ aSs L d,
      τ z = τ w ↔ z = w ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0))))
    (hτR : τ '' aSs L d ⊆ interior R)
    {T : Set V2} (hT : T ⊆ interior D2)
    (c : m9 L d ≃ₜ T) (hc : c.f8)
    (hsource : ∀ s ∈ Icc 0 (4 * L), ∀ u : Icc (-d) d,
      f (c ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
        _root_.dO.ax1 hd oT _ u⟩) =
        if s ≤ 2 * L then τ ((u, u), s) else τ ((u, -u), s - 2 * L))
    (aHl : D2 ∩ f ⁻¹' (τ '' aSs L d) = T)
    (i : old.Index) (htrace : T ∩ aac f D2 = old.pieces i)
    (mJ : ∀ p : m9 L d, (c p : V2) ∈ old.pieces i ↔ depth L p = 0) :
    ∃ g : V2 → X, e5 e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      aQS g D2 Q2 ≤ aQS f D2 Q2 ∧
      aTY g D2 Q2 < aTY f D2 Q2 ∧
      Nonempty (anM e g R) := by
  have hL : 0 < L := by linarith
  have hdim : Module.finrank ℝ P2 = Module.finrank ℝ V2 := by simp
  obtain ⟨g, hg, bDG, ax9, q90, _⟩ :=
    _root_.dO.q6C e he.compatible
      hd oT hb hbd τ hτ abD
  obtain ⟨q, hq, abR⟩ := hc.symm
  have aMB : MapsTo q T (m9 L d) := by
    intro x hx
    rw [← abR ⟨x, hx⟩]
    exact (c.symm ⟨x, hx⟩).property
  obtain ⟨A, hA, hAs, bG5⟩ := hq
  have ha : e5 e (g ∘ q) A.space :=
    hg.afH A hA ⟨A, hA, rfl, bG5⟩ (hAs.symm ▸ aMB)
  have haj : InjOn (g ∘ q) A.space := by
    intro x hx y hy hxy
    have heq : q x = q y := congrArg Subtype.val
      (bDG.injective (a₁ := ⟨q x, aMB (hAs.subset hx)⟩)
        (a₂ := ⟨q y, aMB (hAs.subset hy)⟩) hxy)
    rw [← abR ⟨x, hAs.subset hx⟩, ← abR ⟨y, hAs.subset hy⟩] at heq
    exact congrArg Subtype.val (c.symm.injective (Subtype.ext heq))
  have aM5 : (g ∘ q) '' A.space ⊆ τ '' aSs L d := by
    rintro _ ⟨x, hx, rfl⟩
    exact ax9 ⟨q x, aMB (hAs.subset hx), rfl⟩
  have haR : MapsTo (g ∘ q) A.space (interior R) :=
    fun x hx ↦ hτR (aM5 ⟨x, hx, rfl⟩)
  obtain ⟨J, hJ, hJs⟩ := SimplicialComplex.eBB
    (0 : V2) (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨K, hK, hKs, hcover, ajN⟩ :=
    _root_.dO.iSS J A hJ hA
      (by rw [hJs, hAs]; exact hT)
  rw [hJs] at hKs hcover
  have hAQ : Disjoint A.space Q2 := by
    apply disjoint_left.mpr
    intro x hx hxQ
    have aga := hT (hAs.subset hx)
    rw [interior_closedBall _ one_ne_zero] at aga
    exact ne_of_lt (mem_ball.mp aga) (mem_sphere.mp hxQ)
  have hagree : ∀ x ∈ K.space, x ∈ A.space → f x = (g ∘ q) x := by
    intro x hxK hxA
    have ag8 : x ∈ frontier T := hAs ▸ ajN.subset ⟨hxK, hxA⟩
    let p := c.symm ⟨x, hAs.subset hxA⟩
    have hcp : (c p : V2) = x := congrArg Subtype.val (c.apply_symm_apply _)
    have ah0 : (p : P2) ∈ frontier (m9 L d) :=
      (hc.mVs hdim p).mp (hcp.symm ▸ ag8)
    have iTD := (dhg hd (by linarith) p.property).mp ah0
    obtain ⟨s, hs, hsp⟩ := a4R hd oT p
    have mVt : f x = if s ≤ 2 * L then τ ((depth L p, depth L p), s)
        else τ ((depth L p, -depth L p), s - 2 * L) := by
      have hh := hsource s hs ⟨depth L p, arO.mp p.property⟩
      have hpp : (⟨aen L hL ((s : AddCircle (4 * L)), depth L p),
          _root_.dO.ax1 hd oT _
            ⟨depth L p, arO.mp p.property⟩⟩ : m9 L d) = p :=
        Subtype.ext hsp.symm
      simpa only [hpp, hcp] using hh
    change f x = g (q x)
    rw [← abR ⟨x, hAs.subset hxA⟩]
    change f x = g p
    rw [hsp, mVt]
    rcases (abs_eq hd.le).mp iTD with hp | hp
    · rw [hp]
      exact (q90 s hs).2.symm
    · rw [hp]
      simpa only [neg_neg] using (q90 s hs).1.symm
  have mD : ∀ x ∈ A.space, ∀ y ∈ K.space, (g ∘ q) x = f y → x = y := by
    intro x hx y hy hxy
    have hyD : y ∈ D2 := hcover.subset (Or.inl hy)
    have mVu : f y ∈ τ '' aSs L d :=
      hxy ▸ aM5 ⟨x, hx, rfl⟩
    have hyT : y ∈ T := aHl.subset ⟨hyD, mVu⟩
    exact haj hx (hAs.symm.subset hyT) (hxy.trans (hagree y hy (hAs.symm.subset hyT)))
  have a3i : Disjoint K.space (old.pieces i) := by
    apply disjoint_left.mpr
    intro x hxK hxi
    have hxT : x ∈ T := (htrace.symm.subset hxi).1
    let p := c.symm ⟨x, hxT⟩
    have hcp : (c p : V2) = x := congrArg Subtype.val (c.apply_symm_apply _)
    have hpzero := (mJ p).mp (hcp.symm ▸ hxi)
    have aMk : (p : P2) ∈ interior (m9 L d) := by
      rw [dYt (by linarith)]
      change -d < depth L p ∧ depth L p < d
      rw [hpzero]
      exact ⟨by linarith, hd⟩
    have aga : x ∈ interior T := hcp ▸ (hc.mVw hdim p).mpr aMk
    exact (hKs.subset hxK).2 (hAs.symm ▸ aga)
  obtain ⟨out, hout, _, _, iVi, fq, kZ, _, hbc, hic, model⟩ :=
    old.abkr hf he hin cW K A hK hA hcover hAQ
      (g ∘ q) ha haR haj hagree mD i (by rw [hAs]; exact htrace) a3i
  exact ⟨out, hout, iVi, fq, kZ, hbc, hic, model⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
structure anD
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) (i : old.Index) where
  sample : Finset (f '' old.pieces i)
  graph : X → (sample → ℝ × V3)
  core : Set X
  complex : SimplicialComplex ℝ (sample → ℝ × V3)
  axis : SimplicialComplex ℝ (sample → ℝ × V3)
  dZr : SimplicialComplex ℝ (sample → ℝ × V3)
  source : SimplicialComplex ℝ V2
  homeomorph : core ≃ₜ complex.space
  inverse : (sample → ℝ × V3) → core
  charts : f '' old.pieces i → Qa X V3
  b6I : Qd core
  bEi : f '' old.pieces i ⊆ interior core
  b7Y : Qf graph
  bgq : ∀ x ∈ core, ∀ y : X, graph x = graph y → x = y
  aJU : complex.faces.Finite
  aKw : axis ≤ complex
  f9j : ∀ t ∈ complex.faces, (∀ v ∈ t, v ∈ axis.vertices) → t ∈ axis.faces
  mUA : complex.space = graph '' core
  cw2 : axis.space = (graph ∘ f) '' old.pieces i
  bnB : ∀ x : core, (homeomorph x : sample → ℝ × V3) = graph x
  aU4 : ∀ z : complex.space, (inverse z : X) = (homeomorph.symm z : X)
  bbs : e5 e (fun z ↦ (inverse z : X)) complex.space
  f9k : fF (graph ∘ f) (old.pieces i)
  eDm : ∀ y, (y : X) ∈ (charts y).source
  eDn : ∀ y k, (e k).symm.trans (charts y) ∈ jz V3
  dJb : ∀ y z, z ∈ (charts y).source →
    (z ∈ f '' old.pieces i ↔ z ∈ R ∧ charts y z 0 = 0 ∧ charts y z 1 = 0)
  iTe : ∀ z : f '' old.pieces i, ∃ (x y : V2) (D : aU6 e f R x y),
    f x = z ∧ (charts z : X → V3) = D.chart ∧ (charts z).source ⊆ D.chart.source
  dJc : ∀ p ∈ axis.vertices, ∃ y : f '' old.pieces i,
    MapsTo (fun z ↦ (inverse z : X)) (complex.jZ p).space (charts y).source ∧
    (complex.jZ p).n9 (fun z ↦ charts y (inverse z))
  q9y : dZr ≤ complex
  q9z : ∀ t ∈ complex.faces, (∀ v ∈ t, v ∈ dZr.vertices) →
    t ∈ dZr.faces
  a9B : source.faces.Finite
  ayU : source.space = D2 ∩ f ⁻¹' core
  dY8 : fF (graph ∘ f) source.space
  e2Z : dZr.space = (graph ∘ f) '' source.space
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
theorem anM.kjx [T2Space X]
    (old : anM e f R) (hf : e5 e f D2)
    (he : j3 e R) (i : old.Index)
    {W : Set X} (hW : IsOpen W) (hAW : f '' old.pieces i ⊆ W) :
    ∃ D : anD old i, D.core ⊆ W ∧
      ∀ y, (D.charts y).source ⊆ W := by
  obtain ⟨P, hP, hPs, _⟩ := (old.models i).q9F
  obtain ⟨s, F, C, K, A, H, g, B, hC, hAC, hCW, hFc, hsep, hK, hAK, kL,
    hKs, hAs, hH, hg, abw, hF, hB, ab8, z8, S, T, hSK, iUx,
    hT, hTs, aw1, hSs⟩ :=
    old.mUB hf he i P hP hPs hW hAW
  exact ⟨{
    sample := s, graph := F, core := C, complex := K, axis := A, dZr := S,
    source := T, homeomorph := H, inverse := g, charts := B,
    b6I := hC, bEi := hAC, b7Y := hFc,
    bgq := hsep, aJU := hK, aKw := hAK, f9j := kL,
    mUA := hKs, cw2 := hAs, bnB := hH,
    aU4 := hg, bbs := abw, f9k := hF,
    eDm := fun y => (hB y).1, eDn := fun y => (hB y).2.2.1,
    dJb := fun y => (hB y).2.2.2, iTe := z8, dJc := ab8,
    q9y := hSK, q9z := iUx, a9B := hT,
    ayU := hTs, dY8 := aw1, e2Z := hSs }, hCW,
    fun y => (hB y).2.1⟩
theorem anD.aTX (D : anD old i)
    (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) : D.graph (D.inverse z) = z := by
  rw [← D.bnB]
  have heq : D.inverse z = D.homeomorph.symm ⟨z, hz⟩ := Subtype.ext (D.aU4 ⟨z, hz⟩)
  rw [heq, D.homeomorph.apply_symm_apply]
theorem anD.q9n (D : anD old i)
    (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) :
    z ∈ D.dZr.space ↔ (D.inverse z : X) ∈ f '' D2 := by
  rw [D.e2Z]
  constructor
  · rintro ⟨x, hx, hfx⟩
    have hx' := D.ayU.subset hx
    refine ⟨x, hx'.1, ?_⟩
    exact D.bgq (f x) hx'.2 (D.inverse z)
      (hfx.trans (D.aTX z hz).symm)
  · rintro ⟨x, hx, hfx⟩
    refine ⟨x, D.ayU.symm.subset ⟨hx, ?_⟩, ?_⟩
    · change f x ∈ D.core
      rw [hfx]
      exact (D.inverse z).property
    · change D.graph (f x) = z
      rw [hfx, D.aTX z hz]
theorem aU6.q9o
    {x y : V2} (C : aU6 e f R x y)
    (z : X) (hz : z ∈ C.chart.source) :
    z ∈ f '' D2 ↔ z ∈ R ∧ (C.chart z 0 = 0 ∨ C.chart z 1 = 0) := by
  have h : z ∈ f '' D2 ↔ z ∈ f '' C.left ∪ f '' C.right := by
    constructor
    · rintro ⟨a, ha, haz⟩
      have ha' := C.aS1.subset ⟨ha, by change f a ∈ C.chart.source; rwa [haz]⟩
      exact ha'.elim (fun hL => Or.inl ⟨a, hL, haz⟩) (fun hR => Or.inr ⟨a, hR, haz⟩)
    · rintro (⟨a, ha, haz⟩ | ⟨a, ha, haz⟩)
      · exact ⟨a, C.b7Z ha, haz⟩
      · exact ⟨a, C.b70 ha, haz⟩
  rw [h, mem_union, C.blR z hz, C.blS z hz]
  tauto
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
theorem anM.mUl
    (M : anM e f R)
    (hf : e5 e f D2) (lU : MapsTo f D2 R)
    (afW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : M.Index) (hself : M.mate i = i)
    {E : Type*} [Qc E] [Qe ℝ E]
    (F : X → E) (hF : fF (F ∘ f) (M.pieces i))
    (hFi : InjOn F (f '' M.pieces i)) :
    ∃ (N : ℕ) (Q : Polygon E (N + 3)), Function.Injective Q ∧
      Q.vH ∧ Q.boundary ℝ = (F ∘ f) '' M.pieces i := by
  obtain ⟨a, b, U, V, alpha, beta, _, _, _, hcover, _, aal, _, _, _, _, _, _, _,
    abD, himage, _⟩ := M.mUm hf lU afW i hself
  obtain ⟨l, hl, bfw⟩ := aal
  have hU : U ⊆ M.pieces i := subset_union_left.trans hcover.subset
  have f9l : MapsTo l (Icc (0 : ℝ) 1) (M.pieces i) := by
    intro t ht
    rw [← bfw ⟨t, ht⟩]
    exact hU (alpha ⟨t, ht⟩).property
  have iMA : fF ((F ∘ f) ∘ l) (Icc (0 : ℝ) 1) :=
    hF.comp hl f9l
  have mUn : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ((F ∘ f) ∘ l) x = ((F ∘ f) ∘ l) y ↔
        x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
    intro x hx y hy
    have mUo : F (f (l x)) = F (f (l y)) ↔ f (l x) = f (l y) :=
      ⟨fun h => hFi (mem_image_of_mem f (f9l hx))
        (mem_image_of_mem f (f9l hy)) h, congrArg F⟩
    change F (f (l x)) = F (f (l y)) ↔ _
    rw [mUo, ← bfw ⟨x, hx⟩, ← bfw ⟨y, hy⟩, abD]
    simp only [Subtype.ext_iff]
    rfl
  obtain ⟨N, Q, hQi, hQs, hQb⟩ := mD5 iMA mUn
  refine ⟨N, Q, hQi, hQs, hQb.trans ?_⟩
  have e2Y : l '' Icc (0 : ℝ) 1 = U := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [← bfw ⟨t, ht⟩]
      exact (alpha ⟨t, ht⟩).property
    · intro hx
      refine ⟨alpha.symm ⟨x, hx⟩, (alpha.symm ⟨x, hx⟩).property, ?_⟩
      rw [← bfw, alpha.apply_symm_apply]
  rw [image_comp (F ∘ f) l, e2Y, image_comp F f, himage, image_comp F f]
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
theorem aT0.q9L
    (D : aT0 old i) :
    D2 ∩ f ⁻¹' D.core = (D.clips 0).space ∪ (D.clips 1).space := by
  rw [(D.bbw 0).2.1, (D.bbw 1).2.1]
  ext x
  constructor
  · rintro ⟨hx, hfx⟩
    rcases D.b3s x hx (D.bem hfx) with h0 | h1
    · exact Or.inl ⟨h0, hfx⟩
    · exact Or.inr ⟨h1, hfx⟩
  · rintro (h0 | h1)
    · exact ⟨D.ayI 0 h0.1, h0.2⟩
    · exact ⟨D.ayI 1 h1.1, h1.2⟩
theorem aT0.abjE
    (D : aT0 old i) :
    ∃ u : ∀ j : Fin 2, (D.marks (.inr j.castSucc)).space ≃ₜ (D.clips j.castSucc).space,
      (∀ j : Fin 2, (u j).f8 ∧ (u j).symm.f8) ∧
      (∀ (j : Fin 2) (z : (D.marks (.inr j.castSucc)).space),
        f (u j z) = (D.inverse z : X)) ∧
      (∀ (j : Fin 2) (z : (D.marks (.inr j.castSucc)).space), D.graph (f (u j z)) = z) ∧
      (∀ (j : Fin 2) (x : (D.clips j.castSucc).space),
        ((u j).symm x : D.sample → ℝ × V3) = D.graph (f x)) ∧
      (∀ (j : Fin 2) (z : (D.marks (.inr j.castSucc)).space) (x : V2),
        x ∈ (D.source j.castSucc).space → f x = (D.inverse z : X) → x = (u j z : V2)) ∧
      D2 ∩ f ⁻¹' D.core = (D.clips 0).space ∪ (D.clips 1).space := by
  have hinj (j : Fin 2) : InjOn f (D.source j.castSucc).space := by
    have hem : IsEmbedding (fun x : (D.source j.castSucc).space ↦ f x) := by
      fin_cases j
      · exact D.brY
      · exact D.brZ
    intro x hx y hy hxy
    exact congrArg Subtype.val (hem.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  obtain ⟨u, hPL, hvalue, r7, yQ, hunique⟩ :=
    kk2 D.core D.complex D.graph D.homeomorph
      D.inverse D.bnB D.aU4 D.bgq
      (fun j : Fin 2 ↦ D.source j.castSucc) (fun j : Fin 2 ↦ D.clips j.castSucc)
      (fun j : Fin 2 ↦ D.marks (.inr j.castSucc)) (fun _ ↦ f) hinj
      (fun j ↦ (D.bbw j.castSucc).2.1)
      (fun j ↦ (D.bbw j.castSucc).2.2.1)
      (fun j ↦ (D.bbw j.castSucc).2.2.2)
      (fun j ↦ (D.bh6 (.inr j.castSucc)).1)
  exact ⟨u, hPL, hvalue, r7, yQ, hunique, D.q9L⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
omit [T2Space X] in
theorem aT0.aTX (D : aT0 old i)
    (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) : D.graph (D.inverse z) = z := by
  rw [D.aU4 ⟨z, hz⟩, ← D.bnB, D.homeomorph.apply_symm_apply]
omit [T2Space X] in
theorem aT0.bRa (D : aT0 old i)
    {Z : Set X} {L : Set (D.sample → ℝ × V3)}
    (hL : L = D.graph '' (D.core ∩ Z))
    (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) :
    z ∈ L ↔ (D.inverse z : X) ∈ Z := by
  rw [hL]
  constructor
  · rintro ⟨x, hx, hval⟩
    have heq := D.bgq x hx.1 (D.inverse z)
      (hval.trans (D.aTX z hz).symm)
    exact heq ▸ hx.2
  · intro hx
    exact ⟨D.inverse z, ⟨(D.inverse z).property, hx⟩, D.aTX z hz⟩
omit [T2Space X] in
theorem aT0.e3s (D : aT0 old i) :
    (D.clips 2).space = old.pieces i := by
  rw [(D.bbw 2).2.1, D.dJx]
  exact inter_eq_left.mpr (fun x hx ↦ show f x ∈ D.core from
    interior_subset (D.bEi ⟨x, hx, rfl⟩))
theorem aT0.mZx
    (D : aT0 old i) (hf : e5 e f D2)
    (hin : MapsTo f D2 R) (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (hball : c8 ℝ (old.pieces i) (old.pieces i ∩ Q2)) :
    ∃ (a : I01 ≃ₜ old.pieces i) (b : I01 ≃ₜ (D.marks (.inr 2)).space),
      a.f8 ∧ b.f8 ∧
      (∀ u : I01, (b u : D.sample → ℝ × V3) = D.graph (f (a u))) ∧
      (∀ u : I01, (D.inverse (b u) : X) = f (a u)) ∧
      (D.marks (.inr 2)).space ∩ (D.marks (.inl true)).space =
        {(b 0 : D.sample → ℝ × V3), (b 1 : D.sample → ℝ × V3)} := by
  obtain ⟨_, a, _, arc, ha, _, _, _, _, _, _, e3G, _, rP, _⟩ :=
    old.kkH hf hin cW i hball
  have hSC : MapsTo f (old.pieces i) D.core :=
    fun x hx ↦ interior_subset (D.bEi ⟨x, hx, rfl⟩)
  have hPL : fF (D.graph ∘ f) (old.pieces i) := by
    simpa only [D.e3s] using (D.bbw 2).2.2.1
  have hA : (D.marks (.inr 2)).space = (D.graph ∘ f) '' old.pieces i :=
    (D.bbw 2).2.2.2.symm.trans
      (congrArg (fun S : Set V2 ↦ (D.graph ∘ f) '' S) D.e3s)
  have hB (z : D.sample → ℝ × V3) (hz : z ∈ (D.marks (.inr 2)).space) :
      z ∈ (D.marks (.inl true)).space ↔ (D.inverse z : X) ∈ frontier R :=
    D.bRa D.dJy z
      (SimplicialComplex.zV (D.bh6 (.inr 2)).1 hz)
  have fq (u : I01) : f (a u) ∈ frontier R ↔ u = 0 ∨ u = 1 := by
    rw [← (e3G u).1]
    exact rP u
  obtain ⟨b, hb, atC, hgb, kS⟩ := mZA D.core D.complex
    D.homeomorph D.graph D.inverse D.bnB D.aU4 a ha hSC hPL
      (old.ehY i D.gam) (D.marks (.inr 2)) (D.marks (.inl true))
        hA hB fq
  exact ⟨a, b, ha, hb, atC, hgb, kS⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
set_option maxHeartbeats 1600000 in
theorem khv
    (K aFk brX : SimplicialComplex ℝ V3)
    (hK : K.faces.Finite) (eCJ : brX.faces.Finite) (hKN : aFk ≤ brX)
    (H : V3 → V3) (hH : K.n9 H) (hHi : Function.Injective H)
    (v : V3) (hwN : H v ∈ aFk.vertices) (cib : H v ∈ interior brX.space)
    (mO3 : (aFk.link (H v)).space = H '' (K.link v).space)
    (c : V3 ≃L[ℝ] C3) (ara : (c (H v)).2 = 0)
    {n : ℕ} (gTD : Polygon V3 (n + 3))
    (mO5 : gTD.vH) (mO4 : Function.Injective gTD)
    (mO6 : gTD.boundary ℝ = (K.link v).space)
    (aUI : ((K.link v).space ∩ {z | (c z).2 = 0}).ncard = 2)
    (hpos : ∃ x ∈ (K.link v).space, 0 < (c x).2)
    (hneg : ∃ x ∈ (K.link v).space, (c x).2 < 0)
    (ajv : ∀ x ∈ K.vertices, (c x).2 ≠ 0 →
      (0 < (c (H x)).2 ↔ 0 < (c x).2) ∧ ((c (H x)).2 < 0 ↔ (c x).2 < 0))
    (O : Set V3) (hO : IsOpen O) (hwO : H v ∈ O) :
    ∃ T : Qa V3 C3,
      H v ∈ T.source ∧ T.source ⊆ O ∧ T (H v) = 0 ∧
      k7 T T.source ∧
      (∀ x ∈ T.source, (c x).2 = 0 ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, x ∈ aFk.space ↔ (T x).2 = 0 := by
  classical
  have f8g : aFk.faces.Finite := eCJ.subset hKN
  have hwA : H v ∈ brX.vertices := hKN hwN
  let E : V3 ≃ᴬ[ℝ] C3 :=
    c.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
      (ContinuousAffineEquiv.constVAdd ℝ C3 (-c (H v)))
  have hEv : E (H v) = 0 := by
    change -c (H v) + c (H v) = 0
    exact neg_add_cancel _
  have aRv (x : V3) : (E x).2 = (c x).2 := by
    change -(c (H v)).2 + (c x).2 = (c x).2
    rw [ara, neg_zero, zero_add]
  let A : V3 →ᵃ[ℝ] ℝ := ((LinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toLinearMap).toAffineMap
  let B : C3 →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
  let f₁ : V3 → C3 := E ∘ H
  have hf₁ : (K.link v).n9 f₁ := by
    intro face n8
    obtain ⟨a, ha⟩ := hH face n8.1
    exact ⟨E.toContinuousAffineMap.comp a, fun x hx => congrArg E (ha hx)⟩
  have hfi : Function.Injective f₁ := E.injective.comp hHi
  have mo (x : V3) (hx : x ∈ (K.link v).vertices) (hp : 0 < A x) :
      0 < B (f₁ x) := by
    change 0 < (E (H x)).2
    rw [aRv]
    exact ((ajv x hx.1 hp.ne').1).mpr hp
  have abH (x : V3) (hx : x ∈ (K.link v).vertices) (hn : A x < 0) :
      B (f₁ x) < 0 := by
    change (E (H x)).2 < 0
    rw [aRv]
    exact ((ajv x hx.1 hn.ne).2).mpr hn
  obtain ⟨m, bi7, a₀, b₀, hPi, hP, aZv, hab₀, a35, _, _, _⟩ :=
    q0H (K.link v) (bGT hK v)
      gTD mO5 mO4 mO6 hf₁ hfi.injOn A B mo abH aUI hneg hpos
  have iQS (A : V3 →ᵃ[ℝ] ℝ) (B : C3 →ᵃ[ℝ] ℝ)
      (hsign : ∀ x ∈ (K.link v).vertices, 0 < A x → 0 < B (f₁ x))
      (hpoint : ∃ x ∈ (K.link v).space, 0 < A x) :
      ∃ y ∈ bi7.boundary ℝ, 0 < B y := by
    obtain ⟨x, hx, hxpos⟩ := hpoint
    obtain ⟨face, n8, aGG⟩ := mem_space_iff.mp hx
    have hex : ∃ u ∈ face, 0 < A u := by
      by_contra h
      push Not at h
      have hbound : convexHull ℝ (face : Set V3) ⊆ {z | A z ≤ 0} :=
        convexHull_min h ((convex_Iic (0 : ℝ)).affine_preimage A)
      exact hxpos.not_ge (hbound aGG)
    obtain ⟨u, hu, hupos⟩ := hex
    have huK := (K.link v).ala n8 hu
    refine ⟨f₁ u, aZv.symm.subset ?_, hsign u huK hupos⟩
    exact mem_image_of_mem f₁ ((K.link v).vertices_subset_space huK)
  have hPpos : ∃ x ∈ bi7.boundary ℝ, x.2 > 0 := iQS A B mo hpos
  have mO7 : ∃ x ∈ bi7.boundary ℝ, x.2 < 0 := by
    have bW3 : ∃ x ∈ (K.link v).space, A x < 0 := hneg
    obtain ⟨x, hx, hxn⟩ := iQS (-A) (-B)
      (fun x hx hp => neg_pos.mpr (abH x hx (neg_pos.mp hp)))
      (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using bW3)
    refine ⟨x, hx, ?_⟩
    change 0 < -x.2 at hxn
    exact neg_pos.mp hxn
  have hEA := brX.wY E.toContinuousAffineMap
  have hEN := aFk.wY E.toContinuousAffineMap
  let Ambient := hEA.afc E.injective.injOn
  let Branch := hEN.afc E.injective.injOn
  have iQT : Ambient.faces.Finite := hEA.apx E.injective.injOn eCJ
  have mO8 : Branch.faces.Finite := hEN.apx E.injective.injOn f8g
  have mO9 : Ambient.space = E '' brX.space := hEA.akX _
  have mPa : Branch.space = E '' aFk.space := hEN.akX _
  have hBA : Branch ≤ Ambient := by
    have mPb : Branch.faces = (fun face => face.image E) '' aFk.faces :=
      hEN.aq0 E.injective.injOn
    have mPc : Ambient.faces = (fun face => face.image E) '' brX.faces :=
      hEA.aq0 E.injective.injOn
    intro face n8
    change face ∈ Branch.faces at n8
    change face ∈ Ambient.faces
    rw [mPb] at n8
    rw [mPc]
    obtain ⟨u, hu, rfl⟩ := n8
    exact ⟨u, hKN hu, rfl⟩
  have f8h : (0 : C3) ∈ Ambient.vertices := by
    have heq : Ambient.vertices = E '' brX.vertices :=
      hEA.aTS E.injective.injOn
    exact heq.symm.subset ⟨H v, hwA, hEv⟩
  have bx7 : (0 : C3) ∈ Branch.vertices := by
    have heq : Branch.vertices = E '' aFk.vertices :=
      hEN.aTS E.injective.injOn
    exact heq.symm.subset ⟨H v, hwN, hEv⟩
  have hintA : (0 : C3) ∈ interior Ambient.space := by
    rw [mO9]
    change (0 : C3) ∈ interior (E.toHomeomorph '' brX.space)
    rw [← E.toHomeomorph.image_interior]
    exact ⟨H v, cib, hEv⟩
  have ccS : bi7.boundary ℝ = (Branch.link 0).space := by
    have h := hEN.blI E.injective.injOn hwN
    change (Branch.link (E (H v))).space = E '' (aFk.link (H v)).space at h
    rw [hEv, mO3, image_image] at h
    exact aZv.trans h.symm
  have mPd : bi7.boundary ℝ ⊆ (Ambient.link 0).space := by
    rw [ccS]
    apply zV
    intro face n8
    exact ⟨hBA n8.1, n8.2.1, hBA n8.2.2⟩
  obtain ⟨C, g, h, boundary, _hC, _hcv, _hC0, hh, _hboundary,
    hhg, aLD, _hbase, _hray, _hrim, hflat, _hside, hcone⟩ :=
    mHJ Ambient iQT f8h hintA bi7 hP hPi
      mPd hab₀ a35 mO7 hPpos
  obtain ⟨χ, iQU, _hχtarget, hχ, _hχinv, _hχfinite, _hχifinite, iQV, _hχival⟩ :=
    hh.ftn rfl
  have dXS : (0 : C3) ∈ interior (Ambient.jZ 0).space := by
    obtain ⟨d, hd, iJ⟩ := Ambient.b3e iQT f8h
    apply interior_maximal (fun x hx => iJ ⟨interior_subset hx.1, hx.2⟩)
      (isOpen_interior.inter isOpen_ball)
    exact ⟨hintA, mem_ball_self hd⟩
  have bsI : (0 : C3) ∈ χ.source := iQU.symm.subset dXS
  have fPT : χ 0 = 0 :=
    (iQV ⟨0, interior_subset dXS⟩).trans ((hhg _).trans aLD)
  obtain ⟨d, hd, iJ⟩ := Branch.b3e mO8 bx7
  have mPe : (Branch.jZ 0).space = convexJoin ℝ {0} (bi7.boundary ℝ) := by
    have hne : (Branch.link 0).space.Nonempty :=
      ⟨a₀, ccS.subset (a35.symm.subset (by simp)).1⟩
    rw [ccS, ← fsy Branch bx7]
    exact (Branch.link 0).coL
      (fun _ hs => cLt hs) Branch.ciF hne
  let V := O
  have hV : IsOpen V := hO
  have hvV : H v ∈ V := hwO
  let O' := ball (0 : C3) d ∩ E '' V
  have hO' : IsOpen O' := isOpen_ball.inter (E.toHomeomorph.isOpenMap _ hV)
  let a8y := E.toHomeomorph.toOpenPartialHomeomorph.trans (χ.restrOpen O' hO')
  have mPf : H v ∈ a8y.source := by
    refine ⟨mem_univ _, ?_, ?_, mem_image_of_mem E hvV⟩
    · change E (H v) ∈ χ.source
      rw [hEv]
      exact bsI
    · change E (H v) ∈ ball 0 d
      rw [hEv]
      exact mem_ball_self hd
  have mPg : k7 a8y a8y.source :=
    (hχ.comp (adV E.toContinuousAffineMap isOpen_univ)).mono
      a8y.open_source (fun _ hx => ⟨hx.1, hx.2.1⟩)
  have hlocal (x : V3) (hx : x ∈ a8y.source) :
      x ∈ V ∧ ((c x).2 = 0 ↔ (a8y x).1.1 = 0) ∧
        (x ∈ aFk.space ↔ (a8y x).2 = 0) := by
    have hxV : x ∈ V := by
      obtain ⟨y, hy, heq⟩ := hx.2.2.2
      exact E.injective heq ▸ hy
    have ciO : E x ∈ (Ambient.jZ 0).space :=
      interior_subset (iQU.subset hx.2.1)
    have hvalue : a8y x = h ⟨E x, ciO⟩ := iQV ⟨E x, ciO⟩
    have a5y : E x ∈ Branch.space ↔ x ∈ aFk.space := by
      rw [mPa]
      exact E.injective.mem_set_image
    have egr : E x ∈ Branch.space ↔ E x ∈ (Branch.jZ 0).space :=
      ⟨fun h => iJ ⟨h, hx.2.2.1⟩,
        fun h => zV
          (show Branch.jZ 0 ≤ Branch from fun _ hs => hs.1) h⟩
    refine ⟨hxV, ?_, ?_⟩
    · rw [← aRv, hvalue]
      exact hflat ⟨E x, ciO⟩
    · rw [← a5y, egr, mPe, hvalue]
      exact hcone ⟨E x, ciO⟩
  refine ⟨a8y, mPf, fun x hx => (hlocal x hx).1, ?_, mPg, ?_, ?_⟩
  · change χ (E (H v)) = 0
    rw [hEv, fPT]
  · exact fun x hx => (hlocal x hx).2.1
  · exact fun x hx => (hlocal x hx).2.2
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {R wS : Set M}
  {base : wS} {aEH : Subgroup (Qk wS base)}
structure bny (step : Step s t)
    (old : aSq t R wS base aEH) where
  initial : aSq t R wS base aEH
  eta : old.rim.Homotopy initial.rim
  K : SimplicialComplex ℝ V2
  A : SimplicialComplex ℝ V2
  aFh : initial.aFh = old.aFh.trans (eta.evalAt ajf)
  a9B : K.faces.Finite
  ayU : K.space = D2
  khm : A.faces.Finite
  iQ1 : A ≤ K
  bh4 : A.space = Q2
  length : ℕ
  order : Fin length → K.faces
  previous : ℕ → SimplicialComplex ℝ V2
  boundary : Fin length → Bool
  b3o : Fin length → Qa t.Carrier V3
  bYW : Fin length → Qa s.Carrier V3
  carrier : Fin length → SimplicialComplex ℝ V3
  window : K.faces → Set t.Carrier
  states : ℕ → e2h t K window R wS
  motions : ∀ i : Fin length, bBs step K (previous i.val)
    (previous (i.val + 1)) (states i.val).map (b3o i) (bYW i)
    (carrier i) window R wS (boundary i)
  khn : Function.Bijective order
  kho : ∀ i k, (order k).val ⊂ (order i).val → k < i
  mPt : ∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces
  eCL : ∀ k, previous k ≤ K ∧
    (previous k).faces = {a | ∃ i : Fin length, i.val < k ∧ (order i).val = a}
  gTG : ∀ i : Fin length, (previous (i.val + 1)).space =
    (previous i.val).space ∪ convexHull ℝ ((order i).val : Set V2)
  gTH : ∀ i, boundary i = true ↔ (order i).val ∈ A.faces
  fuQ : ∀ i k,
    (t.charts k).symm.trans (b3o i) ∈ jz V3
  gTI : ∀ i k,
    (s.charts k).symm.trans (bYW i) ∈ jz V3
  f8m : ∀ i z,
    b3o i z = bYW i (step.projection (step.inclusion z))
  gTJ : ∀ i, MapsTo (step.projection ∘ step.inclusion)
    (b3o i).source (bYW i).source
  bwm : ∀ i, window (order i) ⊆ (b3o i).source
  khp : (states 0).map = old.map
  dYI : initial.map = (states length).map
  transitions : ∀ i : Fin length,
    (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map
  stable : ∀ i k, i ≤ k → k ≤ length →
    EqOn (states k).map (states i).map (previous i).space
  khq : ∀ a : K.faces,
    InjOn ((step.projection ∘ step.inclusion) ∘ initial.map)
      (convexHull ℝ (a.val : Set V2))
  relation : SimplicialComplex ℝ (V2 × V2)
  locus : SimplicialComplex ℝ V2
  first : relation.space ≃ₜ locus.space
  exceptional : Set (V2 × V2)
  q0M : relation.faces.Finite
  q0N : locus.faces.Finite
  e2e : relation.space = {z | z.1 ∈ D2 ∧ z.2 ∈ D2 ∧
    step.projection (step.inclusion (initial.map z.1)) =
      step.projection (step.inclusion (initial.map z.2)) ∧ z.1 ≠ z.2}
  q0O : locus.space = {x | x ∈ D2 ∧ ∃ y ∈ D2, x ≠ y ∧
    step.projection (step.inclusion (initial.map x)) =
      step.projection (step.inclusion (initial.map y))}
  q0P : ∀ a ∈ relation.faces, a.card ≤ 2
  q0Q : ∀ a ∈ locus.faces, a.card ≤ 2
  q0R : first.f8
  q0S : first.symm.f8
  e2i : ∀ z : relation.space, (first z : V2) = z.val.1
  iQF : exceptional.Finite
  iQX : exceptional = {z | z ∈ relation.space ∧
    ∃ a ∈ K.faces, a.card ≤ 2 ∧
      (z.1 ∈ convexHull ℝ (a : Set V2) ∨ z.2 ∈ convexHull ℝ (a : Set V2))}
  crossings : ∀ a b : D2, a ≠ b →
    step.projection (step.inclusion (initial.map a)) =
      step.projection (step.inclusion (initial.map b)) →
    ((a : V2), (b : V2)) ∉ exceptional →
    ∀ W : Set s.Carrier, IsOpen W →
      step.projection (step.inclusion (initial.map a)) ∈ W →
      ∃ (a' b' : D2) (w : a3z (step.projection ∘ step.inclusion))
        (c : V3 ≃L[ℝ] C3) (T : Qa s.Carrier V3),
        ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧
        initial.map a' ∈ w.left.source ∧ initial.map b' ∈ w.right.source ∧
        step.projection (step.inclusion (initial.map a)) ∈ T.source ∧
        T.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ w.target) ∧
        T (step.projection (step.inclusion (initial.map a))) = 0 ∧
        (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
        (∀ k, (t.charts k).symm.trans (w.left.trans T) ∈ jz V3 ∧
          (t.charts k).symm.trans (w.right.trans T) ∈ jz V3) ∧
        (step.projection ∘ step.inclusion) ⁻¹' T.source =
          (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
            (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
        (∀ y ∈ T.source, y ∈ (step.projection ∘ step.inclusion) ''
          (initial.map '' D2 ∩ w.left.source) ↔ (c (T y)).2 = 0) ∧
        ∀ y ∈ T.source, y ∈ (step.projection ∘ step.inclusion) ''
          (initial.map '' D2 ∩ w.right.source) ↔ (c (T y)).1.1 = 0
theorem Step.aa1H (step : Step s t)
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    (old : aSq t R wS base aEH) :
    Nonempty (bny step old) := by
  obtain ⟨initial, eta, K, A, abf, hK, hKs, hA, hAK, hAs,
    n, order, P, boundary, Q, B, J, U, states, motions,
    horder, aeP, zW, hP, hsucc, fq, hQ, hB, hval, hmaps, hUQ,
    hstart, j6, adx, aBd, hcell,
    Z, G, first, E, hZ, hG, hZs, hGs, aa1I, dtg,
    fO, yQ, dt2, hE, hEs, mD⟩ :=
    step.aa1J he hF hopen old
  exact ⟨⟨initial, eta, K, A, abf, hK, hKs, hA, hAK, hAs,
    n, order, P, boundary, Q, B, J, U, states, motions,
    horder, aeP, zW, hP, hsucc, fq, hQ, hB, hval, hmaps, hUQ,
    hstart, j6, adx, aBd, hcell,
    Z, G, first, E, hZ, hG, hZs, hGs, aa1I, dtg,
    fO, yQ, dt2, hE, hEs, mD⟩⟩
noncomputable def Step.aa1u (step : Step s t)
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    (old : aSq t R wS base aEH) : bny step old :=
  Classical.choice (step.aa1H he hF hopen old)
end Geometry.aaU
end
section
set_option maxHeartbeats 1800000
open Set Geometry Geometry.dgc
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
theorem aaLj
    {X ι κ : Type*} [MetricSpace X] [Fintype κ] [DecidableEq κ]
    {e : ι → OpenPartialHomeomorph X V3} {R U : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : IsCompact R) (he : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (hU : IsOpen U) (hSU : ∀ i, S i ⊆ U) :
    ∃ (t₀ : κ → Finset R)
      (N : ∀ i, SimplicialComplex ℝ (t₀ i → ℝ × V3))
      (HB : ∀ i, (N i).space ≃ₜ S i)
      (c : ∀ i, (t₀ i → ℝ × V3) × ℝ → X) (δ : κ → ℝ)
      (d : ∀ i, Bool → (t₀ i → ℝ × V3) × ℝ → X),
      let Q := R \ ⋃ i, c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2))
      let B : κ × Bool → Set X := fun b => c b.1 '' ((N b.1).space ×ˢ
        ({if b.2 then δ b.1 / 2 else -(δ b.1 / 2)} : Set ℝ))
      ∃ (PB : ∀ b, (N b.1).space ≃ₜ B b)
        (_sB : ∀ b, oG e (B b))
        (t : Finset Q) (F : X → (t → ℝ × V3))
        (K L : SimplicialComplex ℝ (t → ℝ × V3)) (H : Q ≃ₜ K.space)
        (C : SimplicialComplex ℝ ((t → ℝ × V3) × ((κ × Bool) → ℝ))),
        (∀ i, (N i).faces.Finite ∧
          e5 e (c i) ((N i).space ×ˢ J) ∧
          Topology.IsEmbedding (fun z : ((N i).space ×ˢ J :
            Set ((t₀ i → ℝ × V3) × ℝ)) => c i z) ∧
          (∀ x : (N i).space, c i ((x : t₀ i → ℝ × V3), 0) = HB i x) ∧
          0 < δ i ∧ δ i ≤ 1 / 2 ∧
          MapsTo (c i) ((N i).space ×ˢ Icc (-δ i) (δ i)) (U ∩ interior R)) ∧
        (∀ i, IsOpen (c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2)))) ∧
        Pairwise (fun i j => Disjoint
          (c i '' ((N i).space ×ˢ Icc (-(δ i / 2)) (δ i / 2)))
          (c j '' ((N j).space ×ˢ Icc (-(δ j / 2)) (δ j / 2)))) ∧
        (∀ i b x r, d i b (x, r) = c i (x,
          if b then δ i / 2 + (δ i - δ i / 2) * r
          else -(δ i / 2 + (δ i - δ i / 2) * r))) ∧
        (∀ b (x : (N b.1).space), (PB b x : X) =
          c b.1 ((x : t₀ b.1 → ℝ × V3),
            if b.2 then δ b.1 / 2 else -(δ b.1 / 2))) ∧
        IsCompact Q ∧ j3 e Q ∧
        frontier Q = frontier R ∪ ⋃ b, B b ∧
        Pairwise (fun b a => Disjoint (B b) (B a)) ∧
        (⋃ b, B b) ⊆ U ∩ interior R ∧
        (Continuous F ∧
          (∀ j, k7 (F ∘ (e j).symm) (e j).target) ∧
          InjOn F Q ∧ K.faces.Finite ∧ L ≤ K ∧ L.faces.Finite ∧
          K.space = F '' Q ∧ L.space = F '' frontier Q ∧
          (∀ x : Q, (H x : t → ℝ × V3) = F x) ∧
          (∀ z : K.space, F (H.symm z) = (z : t → ℝ × V3)) ∧
          (∀ x : Q, (H x : t → ℝ × V3) ∈ L.space ↔ (x : X) ∈ frontier Q) ∧
          (∀ x ∈ Q, ∃ (j : ι) (V : Set X) (a : (t → ℝ × V3) →ᴬ[ℝ] V3),
            IsOpen V ∧ x ∈ V ∧ V ⊆ (e j).source ∧ EqOn (a ∘ F) (e j) V) ∧
          (∀ i, F '' B i ⊆ L.space) ∧
          (∀ i, ∃ Q : B i ≃ₜ (lift '' (F '' B i) : Set ((t → ℝ × V3) × ((κ × Bool) → ℝ))),
            ∀ x : B i, (Q x : (t → ℝ × V3) × ((κ × Bool) → ℝ)) = lift (F x)) ∧
          (∀ i, c8 V3 (cap i (F '' B i)) (lift '' (F '' B i))) ∧
          (∀ i, cap i (F '' B i) ∩ lift '' K.space = lift '' (F '' B i)) ∧
          Pairwise (fun i j => Disjoint (cap i (F '' B i)) (cap j (F '' B j))) ∧
          C.faces.Finite ∧ C.space = lift '' K.space ∪ ⋃ i, cap i (F '' B i)) ∧
        IsCompact (lift '' K.space : Set ((t → ℝ × V3) × ((κ × Bool) → ℝ))) ∧
        ∀ b, ∃ (g : ((t → ℝ × V3) × ((κ × Bool) → ℝ)) × ℝ →
              (t → ℝ × V3) × ((κ × Bool) → ℝ))
          (G : ((lift '' (F '' B b)) ×ˢ I :
              Set (((t → ℝ × V3) × ((κ × Bool) → ℝ)) × ℝ)) ≃ₜ
            g '' ((lift '' (F '' B b)) ×ˢ I)),
          G.f8 ∧
          (∀ z, (G z : (t → ℝ × V3) × ((κ × Bool) → ℝ)) = g z) ∧
          MapsTo g ((lift '' (F '' B b)) ×ˢ I) (lift '' K.space) ∧
          (∀ x ∈ lift '' (F '' B b), g (x, 0) = x) ∧
          (∀ z ∈ (lift '' (F '' B b)) ×ˢ I, g z ∈ lift '' (F '' B b) ↔ z.2 = 0) ∧
          (∀ (x : (N b.1).space) (r : I),
            g (lift (F (PB b x)), (r : ℝ)) =
              lift (F (d b.1 b.2 ((x : t₀ b.1 → ℝ × V3), (r : ℝ))))) ∧
          ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
            IsOpen ((Subtype.val :
                (lift '' K.space : Set ((t → ℝ × V3) × ((κ × Bool) → ℝ))) →
                  (t → ℝ × V3) × ((κ × Bool) → ℝ)) ⁻¹'
              (g '' ((lift '' (F '' B b)) ×ˢ Ico 0 η))) := by
  classical
  obtain ⟨t₀, F₀, N, HB, c, δ, f5C, oq, mDb,
      d, hd, bGq, akn, mDA⟩ :=
    aanB S sS hdis hR he hSR hU hSU
  let ε : κ → ℝ := fun i => δ i / 2
  let O : κ → Set X := fun i => c i '' ((N i).space ×ˢ Ioo (-ε i) (ε i))
  let Cs : κ → Set X := fun i => c i '' ((N i).space ×ˢ Icc (-ε i) (ε i))
  let level : κ × Bool → ℝ := fun b => if b.2 then ε b.1 else -ε b.1
  let B : κ × Bool → Set X := fun b => c b.1 '' ((N b.1).space ×ˢ ({level b} : Set ℝ))
  have oT (i : κ) : 0 < ε i ∧ ε i ≤ 1 / 4 ∧ ε i < δ i ∧ δ i ≤ 1 := by
    obtain ⟨_, _, _, _, _, _, hd, hds, _⟩ := oq i
    dsimp [ε]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have a1J (i : κ) : ε i ≤ 1 := by linarith [(oT i).2.1]
  have cQ (i : κ) :
      (N i).space ×ˢ Icc (-ε i) (ε i) ⊆ (N i).space ×ˢ Icc (-δ i) (δ i) := by
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    exact ⟨hx, by constructor <;> linarith [hr.1, hr.2, (oT i).2.2.1]⟩
  have coP : Pairwise (fun i j => Disjoint (Cs i) (Cs j)) := by
    intro i j hij
    exact (mDb hij).mono (image_mono (cQ i)) (image_mono (cQ j))
  have oW (b : κ × Bool) : level b ∈ J := by
    rcases b with ⟨i, b⟩
    cases b <;> simp only [level, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [(oT i).1, a1J i]
  have mDc (b : κ × Bool) : level b ∈ Icc (-ε b.1) (ε b.1) := by
    rcases b with ⟨i, b⟩
    cases b <;> simp only [level, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [(oT i).1]
  have hBsub (b : κ × Bool) : B b ⊆ Cs b.1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz.1, (show z.2 = level b from hz.2) ▸ mDc b⟩, rfl⟩
  have bpj : ∀ i, IsOpen (O i) ∧ IsCompact (Cs i) ∧ closure (O i) = Cs i ∧
      frontier (O i) = B (i, false) ∪ B (i, true) := by
    intro i
    obtain ⟨hN, hPL, hc, _, _, _, _, _, _, ho⟩ := oq i
    have hA := (N i).adC hN
    have hopen := ho (ε i) (oT i).1 (oT i).2.2.1.le
    have hsub : (N i).space ×ˢ Icc (-ε i) (ε i) ⊆ (N i).space ×ˢ J := by
      rintro ⟨x, r⟩ ⟨hx, hr⟩
      exact ⟨hx, by constructor <;> linarith [hr.1, hr.2, a1J i]⟩
    exact ⟨hopen, (hA.prod isCompact_Icc).image_of_continuousOn (hPL.continuousOn.mono hsub),
      hPL.continuousOn.eBr hA (oT i).1 (a1J i),
      hc.iL3 hA (oT i).1 (a1J i) hopen⟩
  have eBs (i : κ) : Cs i ⊆ U ∩ interior R := by
    obtain ⟨_, _, _, _, _, _, _, _, hi, _⟩ := oq i
    rintro _ ⟨z, hz, rfl⟩
    exact hi (cQ i hz)
  have kbP (i : κ) : closure (O i) ⊆ interior R := by
    rw [(bpj i).2.2.1]
    exact fun _ hx => (eBs i hx).2
  have kbQ : Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j))) := by
    intro i j hij
    simpa only [(bpj i).2.2.1, (bpj j).2.2.1] using coP hij
  have cOi (b : κ × Bool) : Nonempty (oG e (B b)) := by
    obtain ⟨_, hF, hFi, hNs⟩ := f5C b.1
    obtain ⟨_, hPL, hc, _⟩ := oq b.1
    obtain ⟨q, _⟩ := (sS b.1).gQG (F₀ b.1) hF
      (hFi.mono ((hSR b.1).trans interior_subset)) hNs (c b.1) hPL hc (oW b)
    exact ⟨q⟩
  let sB : ∀ b, oG e (B b) := fun b => Classical.choice (cOi b)
  have hmarked : ∀ b : κ × Bool, ∃ Pb : (N b.1).space ≃ₜ B b,
      ∀ x, (Pb x : X) = c b.1 ((x : t₀ b.1 → ℝ × V3), level b) := by
    intro b
    obtain ⟨hN, _, hc, _⟩ := oq b.1
    obtain ⟨P, hP, _⟩ := qLz
      ((N b.1).adC hN) (c b.1) hc (oW b)
    exact ⟨P, hP⟩
  choose PB hPB using hmarked
  have kbR : Pairwise (fun b d => Disjoint (B b) (B d)) := by
    intro b d hbd
    by_cases hi : b.1 = d.1
    · rcases b with ⟨i, b⟩
      rcases d with ⟨j, d⟩
      change i = j at hi
      subst j
      obtain ⟨_, _, hc, _⟩ := oq i
      have hl : level (i, b) ≠ level (i, d) := by
        cases b <;> cases d
        · exact False.elim (hbd rfl)
        · dsimp [level]
          linarith [(oT i).1]
        · dsimp [level]
          linarith [(oT i).1]
        · exact False.elim (hbd rfl)
      exact mC8 (c i) hc (oW (i, b)) (oW (i, d)) hl
    · exact (coP hi).mono (hBsub b) (hBsub d)
  have efX : (⋃ i, frontier (O i)) = ⋃ b, B b := by
    simp only [(bpj _).2.2.2]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rcases hi with hi | hi
      · exact mem_iUnion.mpr ⟨(i, false), hi⟩
      · exact mem_iUnion.mpr ⟨(i, true), hi⟩
    · intro hx
      obtain ⟨⟨i, b⟩, hi⟩ := mem_iUnion.mp hx
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      cases b
      · exact Or.inl hi
      · exact Or.inr hi
  let Q := R \ ⋃ i, O i
  have bd0 : frontier Q = frontier R ∪ ⋃ b, B b := by
    have h := (cU4 hR (fun i => (bpj i).1)
      kbP kbQ).2.2.1
    simpa only [efX] using h
  have aCk (b : κ × Bool) : B b ⊆ frontier Q := by
    intro x hx
    rw [bd0]
    exact Or.inr (mem_iUnion.mpr ⟨b, hx⟩)
  obtain ⟨t, F, K, L, H, C, adJ⟩ :=
    aaLa bGq akn B sB aCk kbR
  have aaLs := adJ
  obtain ⟨hFc, hF, hFi, hK, hLK, hL, hKs, hLs, hHF, hFH,
    hbound, r8, hBL, hmark, hball, hinter, e1D, hC, hCs⟩ := adJ
  refine ⟨t₀, N, HB, c, δ, d, PB, sB, t, F, K, L, H, C, ?_,
    (fun i => (bpj i).1),coP,hd,hPB,
    bGq, akn, bd0, kbR, ?_, aaLs, ?_, ?_⟩
  · intro i
    obtain ⟨hN, hPL, hc, _, hc0, _, hδ, aqC, abP, _⟩ := oq i
    exact ⟨hN, hPL, hc, hc0, hδ, aqC, abP⟩
  · intro x hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hx
    exact eBs b.1 (hBsub b hb)
  · exact (K.adC hK).image
      (show Continuous (lift : (t → ℝ × V3) →
        (t → ℝ × V3) × ((κ × Bool) → ℝ)) from continuous_id.prodMk continuous_const)
  · intro b
    obtain ⟨hPL, hemb, hmap, _, hbase, _, hopen⟩ := mDA b.1 b.2
    have hinj : InjOn (d b.1 b.2) ((N b.1).space ×ˢ I) := by
      intro x hx y hy hxy
      exact congrArg Subtype.val (hemb.injective
        (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
    exact aaLt
      (N b.1) (oq b.1).1 (d b.1 b.2) hPL hinj hmap (PB b)
      (fun x => (hbase (x : t₀ b.1 → ℝ × V3)).trans (hPB b x).symm)
      F hF hFi K hK H hHF (by norm_num : (1 : ℝ) / 2 ≤ 1)
      (fun η hη eKr => hopen η hη (by linarith))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aapM
    (P : Fin 3 → SimplicialComplex ℝ V3) (hP : ∀ i, (P i).faces.Finite)
    (A : Set V3) (p : Fin 2 → V3) (hPa : (P 2).space = A)
    (hd : c8 ℝ A {p 0, p 1}) (hpne : p 0 ≠ p 1)
    (W : Set V3) (hW : IsOpen W) (hAW : A ⊆ W)
    (aZ6 : ∀ x ∈ W, x ∈ A ↔ x ∈ (P 0).space ∧ x ∈ (P 1).space)
    (B : Fin 2 → Qa V3 V3)
    (hB : ∀ i, B i ∈ jz V3)
    (hpB : ∀ i, p i ∈ (B i).source) (hBp : ∀ i, B i (p i) = 0)
    (adp : ∀ i x, x ∈ (B i).source →
      (x ∈ (P 0).space ↔ B i x 0 = 0 ∧ 0 ≤ B i x 2))
    (aaW : ∀ i x, x ∈ (B i).source → (x ∈ (P 1).space ↔ B i x 1 = 0))
    (C : ↥(A \ {p 0, p 1}) → Qa V3 V3)
    (hC : ∀ q, C q ∈ jz V3)
    (hqC : ∀ q, (q : V3) ∈ (C q).source)
    (mD : ∀ q (i : Fin 2) x, x ∈ (C q).source →
      (x ∈ (P i.castSucc).space ↔ C q x i.castSucc = 0)) :
    ∃ (R : Set V3) (K : SimplicialComplex ℝ V3)
      (M : Sum Bool (Fin 3) → SimplicialComplex ℝ V3)
      (E : Fin 2 → Qa V3 V3)
      (V : Fin 2 → Set V3) (G : A → Qa V3 V3),
      IsClosed R ∧ A ⊆ R ∧ A ∩ frontier R = {p 0, p 1} ∧
      A \ {p 0, p 1} ⊆ interior R ∧
      K.faces.Finite ∧ A ⊆ interior K.space ∧ K.space ⊆ W ∧
      K.space ⊆ (⋃ i, V i) ∪ interior R ∧
      (∀ i, E i ∈ jz V3 ∧ p i ∈ (E i).source ∧
        (E i).source ⊆ W ∧ E i (p i) = 0) ∧
      Pairwise (fun i j => Disjoint (E i).source (E j).source) ∧
      (∀ i x, x ∈ (E i).source →
        (x ∈ (P 0).space ↔ E i x 0 = 0 ∧ 0 ≤ E i x 2)) ∧
      (∀ i x, x ∈ (E i).source → (x ∈ (P 1).space ↔ E i x 1 = 0)) ∧
      (∀ i, IsOpen (V i) ∧ p i ∈ V i ∧ V i ⊆ (E i).source ∩ W ∧
        (∀ x ∈ V i, x ∈ R ↔ 0 ≤ E i x 2) ∧
        (∀ x ∈ V i, x ∈ frontier R ↔ E i x 2 = 0)) ∧
      (∀ i, M i ≤ K ∧ (M i).faces.Finite ∧
        ∀ f ∈ K.faces, (∀ v ∈ f, v ∈ (M i).vertices) → f ∈ (M i).faces) ∧
      (M (.inl false)).space = K.space ∩ R ∧
      (M (.inl true)).space = K.space ∩ frontier R ∧
      (∀ i, (M (.inr i)).space = K.space ∩ R ∩ (P i).space) ∧
      (M (.inr 2)).space = A ∧
      (∀ i : Fin 2, (M (.inr i.castSucc)).space = K.space ∩ (R ∩ (P i.castSucc).space)) ∧
      (∀ q, (q : V3) ∈ (G q).source ∧ (G q).source ⊆ W ∧
        G q ∈ jz V3 ∧
        (∀ x ∈ (G q).source, x ∈ A ↔ x ∈ R ∧ G q x 0 = 0 ∧ G q x 1 = 0) ∧
        (∀ (i : Fin 2) x, x ∈ (G q).source →
          (x ∈ R ∩ (P i.castSucc).space ↔ x ∈ R ∧ G q x i.castSucc = 0)) ∧
        ((G q).source ⊆ interior R ∨
          (∀ x ∈ (G q).source, x ∈ R ↔ 0 ≤ G q x 2) ∧
          (∀ x ∈ (G q).source, x ∈ frontier R ↔ G q x 2 = 0))) := by
  let D : Fin 2 → Set V3 := fun i => (P i.castSucc).space
  have hpA (i : Fin 2) : p i ∈ A := hd.1 (by fin_cases i <;> simp)
  obtain ⟨E, hE, hdis, mJ, kcp, c1Y⟩ :=
    aapN A D p hpne W hW (fun i => hAW (hpA i))
      aZ6 B hB hpB hBp adp aaW
  obtain ⟨R, K, M, V, hR, hAR, hAF, hAI, hK, hAK, hKW, hKV,
    hV, hM, hreg, hfr, hsource⟩ :=
    aapO E (fun i => (hE i).1) p
      (fun i => (hE i).2.1) (fun i => (hE i).2.2.2) hdis A hd.isCompact
      mJ hW hAW P hP
  obtain ⟨G, hG⟩ := aapP A R D p W hW hAW hAR aZ6
    E (fun i => (hE i).1) V (fun i => (hV i).1) (fun i => (hV i).2.1)
    (fun i x hx => ((hV i).2.2.1 hx).1)
    (fun i => (hV i).2.2.2.1) (fun i => (hV i).2.2.2.2)
    kcp c1Y hAI C hC hqC mD
  have afn : (M (.inr 2)).space = A := by
    rw [hsource 2, hPa]
    apply inter_eq_right.mpr
    exact fun x hx => ⟨interior_subset (hAK hx), hAR hx⟩
  refine ⟨R, K, M, E, V, G, hR, hAR, hAF, hAI, hK, hAK, hKW, hKV,
    hE, hdis, kcp, c1Y, hV, hM, hreg, hfr, hsource, afn, ?_, hG⟩
  intro i
  rw [hsource i.castSucc, inter_assoc]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem aaX4
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (B : Bool → Set X)
    (hclosed : ∀ b, IsClosed (B b)) (hdis : Disjoint (B false) (B true))
    (cW : P.map '' (Q ×ˢ Icc (-1 : ℝ) 1) ⊆ B false ∪ B true) :
    ∃ b : Bool,
      P.map '' (Q ×ˢ Icc (-1 : ℝ) 1) ⊆ B b ∧
      (∀ d, P.map '' (Q ×ˢ J) ⊆ B d ↔ d = b) ∧
      ∃ x : Q, P.map ((x : V2),(3 / 4 : ℝ)) ∈ B b ∧
        P.map ((x : V2),(3 / 4 : ℝ)) ∉ P.map '' (Q ×ˢ J) := by
  have kL : Q ×ˢ Icc (-1 : ℝ) 1 ⊆ D ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono sphere_subset_closedBall subset_rfl
  have hconn : IsConnected (P.map '' (Q ×ˢ Icc (-1 : ℝ) 1)) :=
    ((isConnected_sphere (by simp) (0 : V2) zero_le_one).prod
      (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))).image _
        (P.polyhedral.continuousOn.mono kL)
  have ayR : ∃ b, P.map '' (Q ×ˢ Icc (-1 : ℝ) 1) ⊆ B b := by
    by_cases h0 : P.map '' (Q ×ˢ Icc (-1 : ℝ) 1) ⊆ B false
    · exact ⟨false,h0⟩
    · refine ⟨true,?_⟩
      by_contra h1
      obtain ⟨x,hx,hx0⟩ := Set.not_subset.mp h0
      obtain ⟨y,hy,hy1⟩ := Set.not_subset.mp h1
      have hx1 := (cW hx).resolve_left hx0
      have hy0 := (cW hy).resolve_right hy1
      obtain ⟨z,_,hz0,hz1⟩ := isPreconnected_closed_iff.mp hconn.isPreconnected
        (B false) (B true) (hclosed false) (hclosed true) cW
        ⟨y,hy,hy0⟩ ⟨x,hx,hx1⟩
      exact disjoint_left.mp hdis hz0 hz1
  obtain ⟨b,hb⟩ := ayR
  obtain ⟨x,hx⟩ := (isConnected_sphere (by simp) (0 : V2) zero_le_one).nonempty
  have hxD : x ∈ D := sphere_subset_closedBall hx
  have cQ : Q ×ˢ J ⊆ Q ×ˢ Icc (-1 : ℝ) 1 := by
    rintro z ⟨hz,ht⟩
    exact ⟨hz,by linarith [ht.1],by linarith [ht.2]⟩
  have hx0 : P.map (x,0) ∈ P.map '' (Q ×ˢ J) :=
    ⟨(x,0),⟨hx,by norm_num⟩,rfl⟩
  refine ⟨b,hb,?_,⟨x,hx⟩,hb ⟨(x,3/4),⟨hx,by norm_num⟩,rfl⟩,?_⟩
  · intro d
    constructor
    · intro hd
      by_contra hne
      have hB := hb ((image_mono cQ) hx0)
      have hD := hd hx0
      cases b <;> cases d
      · exact hne rfl
      · exact disjoint_left.mp hdis hB hD
      · exact disjoint_left.mp hdis hD hB
      · exact hne rfl
    · rintro rfl
      exact (image_mono cQ).trans hb
  · rintro ⟨z,hz,heq⟩
    have hzi := kL (cQ hz)
    have hxi : (x,(3 / 4 : ℝ)) ∈ D ×ˢ Icc (-1 : ℝ) 1 := ⟨hxD,by norm_num⟩
    have ht := congrArg Prod.snd (P.injective hzi hxi heq)
    dsimp at ht
    linarith [hz.2.2]
theorem aaX5
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R H K : Set X} {j : V2 → X}
    (P : uY e R j) (B : Bool → Set X)
    (hclosed : ∀ b, IsClosed (B b)) (hdis : Disjoint (B false) (B true))
    (hR : R = H ∩ (interior K)ᶜ) (hK : frontier K = B false ∪ B true)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) (interior H)) :
    ∃ b : Bool,
      P.map '' (Q ×ˢ Icc (-1 : ℝ) 1) ⊆ B b ∧
      (∀ d, P.map '' (Q ×ˢ J) ⊆ B d ↔ d = b) ∧
      ∃ x : Q, P.map ((x : V2),(3 / 4 : ℝ)) ∈ B b ∧
        P.map ((x : V2),(3 / 4 : ℝ)) ∉ P.map '' (Q ×ˢ J) := by
  apply P.aaX4 B hclosed hdis
  rintro _ ⟨z,hz,rfl⟩
  have aP5 : z ∈ D ×ˢ Icc (-1 : ℝ) 1 := ⟨sphere_subset_closedBall hz.1,hz.2⟩
  have cW := (P.proper z aP5).mpr hz.1
  have arA := (congrArg frontier hR).subset cW
  rcases frontier_inter_subset H (interior K)ᶜ arA with hH | hK'
  · exact False.elim (hH.1.2 (cQ aP5))
  · apply hK.subset
    apply frontier_interior_subset
    simpa only [frontier_compl] using hK'.2
end PoincareMT.aY.uY
end
section
open Set Metric Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
local notation "Cube" => closedBall (0 : V3) 1
theorem aaY7 {ι : Type*}
    (S : ι → Set V4) (e : ∀ i, S i ≃ₜ frontier Cube)
    (he : ∀ i, (e i).f8) (hSS : ∀ i, S i ⊆ Sphere)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {U : Set Sphere} (hU : IsConnected U)
    (aso : ∀ i, Disjoint U ((Subtype.val : Sphere → V4) ⁻¹' S i))
    (aph : ∀ i, (Subtype.val : Sphere → V4) ⁻¹' S i ⊆ closure U) :
    ∃ B : ι → Set V4,
      (∀ i, c8 V3 (B i) (S i) ∧ B i ⊆ Sphere ∧
        IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (B i \ S i)) ∧
        c8 V3 (Sphere \ (B i \ S i)) (S i)) ∧
      (∀ i, Disjoint ((Subtype.val : Sphere → V4) ⁻¹' B i) U) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (Subtype.val : Sphere → V4) '' closure U ⊆ Sphere \ ⋃ i, B i \ S i := by
  classical
  obtain ⟨p, hp⟩ := hU.nonempty
  have hpS (i : ι) : (p : V4) ∉ S i := fun hi => disjoint_left.mp (aso i) hp hi
  choose B hB hBS hpB hBo hBc using fun i =>
    aaYg (e i) (he i) (hSS i) p p.property (hpS i)
  have bGO (i : ι) : IsClosed ((Subtype.val : Sphere → V4) ⁻¹' B i) :=
    (hB i).isCompact.isClosed.preimage continuous_subtype_val
  have cDu (i : ι) : IsPreconnected ((Subtype.val : Sphere → V4) ⁻¹' B i) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset (by simpa using hBS i)]
    exact (hB i).isConnected.isPreconnected
  have gTp (i : ι) : Disjoint ((Subtype.val : Sphere → V4) ⁻¹' B i) U := by
    rcases hU.isPreconnected.qZQ
      (bGO i) (hBo i) (aso i) with hin | hout
    · exact False.elim (hpB i (hin hp).1)
    · exact disjoint_left.mpr fun _ hb hu => hout hu hb
  have hrne (i : ι) : ((Subtype.val : Sphere → V4) ⁻¹' S i).Nonempty := by
    have hh := (e i).eBv (isCompact_closedBall _ _)
      (convex_closedBall _ _) ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
      (by simp)
    obtain ⟨x, hx⟩ := hh.nonempty
    exact ⟨⟨x, hSS i hx⟩, hx⟩
  have avM := aaYA
    (fun i => (Subtype.val : Sphere → V4) ⁻¹' B i)
    (fun i => (Subtype.val : Sphere → V4) ⁻¹' S i)
    bGO cDu hBo (fun i => preimage_mono (hB i).1) hrne aph
    (fun i => (gTp i).mono_left sdiff_subset)
    (fun _ _ hij => (hdis hij).preimage Subtype.val)
  refine ⟨B, fun i => ⟨hB i, hBS i, hBo i, hBc i⟩, gTp, ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    exact disjoint_left.mp (avM hij)
      (show (⟨x, hBS i hi⟩ : Sphere) ∈ (Subtype.val : Sphere → V4) ⁻¹' B i from hi) hj
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.property, ?_⟩
    intro hh
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    exact qZR (hBo i)
      ((gTp i).mono_left sdiff_subset) hx hi
end Set
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem bUI
    {E M X ι : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qc M] [Qe ℝ M] [FiniteDimensional ℝ M]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {D bd Z : Set E} {f : E → X}
    (hD : c8 M D bd) (v : M ≃L[ℝ] V3)
    (hf : e5 e f Z) (hDZ : D ⊆ Z) (hfi : InjOn f Z) :
    Nonempty (adW e (f '' D) (f '' bd)) := by
  obtain ⟨H,hH,fq⟩ := hD.aXz v
  obtain ⟨g,hg,hgeq⟩ := hH.symm
  have aQG : MapsTo g (closedBall (0 : V3) 1) D := by
    intro x hx
    rw [← hgeq ⟨x,hx⟩]
    exact (H.symm ⟨x,hx⟩).property
  have hPL : e5 e (f ∘ g) (closedBall (0 : V3) 1) := by
    obtain ⟨K,hK,hKs,q7⟩ := hg
    rw [← hKs]
    exact hf.afH K hK ⟨K,hK,rfl,q7⟩
      (fun x hx => hDZ (aQG (hKs.subset hx)))
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  let G : D ≃ₜ (f '' D) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn f D (hfi.mono hDZ))
    ((hf.continuousOn.mono hDZ).domRestrict.subtype_mk _)
  refine ⟨{
    aoY := image_mono hD.1
    parametrization := H.symm.trans G
    map := f ∘ g
    map_eq := fun x => congrArg f (hgeq x).symm
    afd := hPL
    aBy := ?_
  }⟩
  intro x
  change f (H.symm x) ∈ f '' bd ↔ (x : V3) ∈ sphere 0 1
  have hmem : f (H.symm x) ∈ f '' bd ↔ (H.symm x : E) ∈ bd := by
    constructor
    · rintro ⟨y,hy,heq⟩
      exact hfi (hDZ (hD.1 hy)) (hDZ (H.symm x).property) heq ▸ hy
    · exact fun hx => ⟨H.symm x,hx,rfl⟩
  rw [hmem,fq,H.apply_symm_apply,frontier_closedBall _ one_ne_zero]
end PoincareMT.aY
end
section
open Set Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
theorem aaLq
    {E ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (R : Set E) (a r : ι → Set V4)
    (ha : ∀ j, c8 V3 (a j) (r j))
    (haS : ∀ j, a j ⊆ sphere)
    (hopen : ∀ j, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (a j \ r j)))
    (hdis : Pairwise fun j k => Disjoint (a j) (a k)) (i : ι)
    (C : R ≃ₜ (sphere \ ⋃ j, a j \ r j : Set V4)) (hC : C.f8)
    (q : ι → Set E) (hqR : ∀ j, q j ⊆ R)
    (hmark : ∀ j (x : R), (x : E) ∈ q j ↔ (C x : V4) ∈ r j)
    (D : {j : ι // j ≠ i} → Set E)
    (hD : ∀ j, c8 V3 (D j) (q j))
    (kS : ∀ j, D j ∩ R = q j)
    (bbj : Pairwise fun j k => Disjoint (D j) (D k)) :
    ∃ H : (R ∪ ⋃ j, D j : Set E) ≃ₜ (sphere \ (a i \ r i) : Set V4),
      H.f8 ∧
      (∀ x : R, (H ⟨x, Or.inl x.property⟩ : V4) = C x) ∧
      (∀ x : (R ∪ ⋃ j, D j : Set E), (x : E) ∈ q i ↔ (H x : V4) ∈ r i) ∧
      c8 V3 (R ∪ ⋃ j, D j) (q i) := by
  classical
  let J := {j : ι // j ≠ i}
  let P : Set V4 := sphere \ ⋃ j, a j \ r j
  have aOl := kgT a r ha haS hopen hdis i
  have hrP (j : ι) : r j ⊆ P := aOl.2.2.2 j
  have haP (j : ι) : a j ∩ P = r j := by
    apply Subset.antisymm
    · intro x hx
      by_contra hxr
      exact hx.2.2 (mem_iUnion.mpr ⟨j, hx.1, hxr⟩)
    · exact fun x hx => ⟨(ha j).1 hx, hrP j hx⟩
  have hext (j : J) : ∃ e : D j ≃ₜ a j, e.f8 ∧
      (∀ x : q j, (e ⟨x, (hD j).1 x.property⟩ : V4) =
        C ⟨x, hqR j x.property⟩) ∧
      ∀ x : D j, (x : E) ∈ q j ↔ (e x : V4) ∈ r j := by
    have hcopy := hD j
    have cVf := hC
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKD, _⟩, _⟩, _⟩ := hcopy
    obtain ⟨_, ⟨L, hL, hLR, _⟩, _⟩ := cVf
    obtain ⟨T, hT, hTq⟩ := K.a2f L hK hL
    rw [hKD, hLR, kS j] at hTq
    let b := C.aqz (hqR j) (hrP j) (hmark j)
    have hb : b.f8 := hC.aqz (hqR j) (hrP j) (hmark j) T hT hTq
    obtain ⟨e, he, aas, hmem⟩ := (hD j).exists_extension (ha j) b hb
    exact ⟨e, he, fun x => congrArg Subtype.val (aas x), hmem⟩
  choose e he kgW frQ using hext
  let S : Option J → Set E := fun j => j.elim R D
  let T : Option J → Set V4 := fun j => j.elim P (fun j => a j)
  let f : ∀ j, S j ≃ₜ T j := fun j => match j with
    | none => C
    | some j => e j
  have hf (j : Option J) : (f j).f8 := by
    cases j with
    | none => exact hC
    | some j => exact he j
  have hbase (j : J) (x : R) : (x : E) ∈ D j ↔ (C x : V4) ∈ a j := by
    have hleft : (x : E) ∈ D j ↔ (x : E) ∈ q j := by
      rw [← kS j]
      simp only [mem_inter_iff, x.property, and_true]
    have hright : (C x : V4) ∈ a j ↔ (C x : V4) ∈ r j := by
      exact ⟨fun hx => (haP j).subset ⟨hx, (C x).property⟩, fun hx => (ha j).1 hx⟩
    exact hleft.trans ((hmark j x).trans hright.symm)
  have hcap (j : J) (x : D j) : (x : E) ∈ R ↔ (e j x : V4) ∈ P := by
    have hleft : (x : E) ∈ R ↔ (x : E) ∈ q j := by
      rw [← kS j]
      simp only [mem_inter_iff, x.property, true_and]
    have hright : (e j x : V4) ∈ P ↔ (e j x : V4) ∈ r j := by
      rw [← haP j]
      simp only [mem_inter_iff, (e j x).property, true_and]
    exact hleft.trans ((frQ j x).trans hright.symm)
  have adq (j k : Option J) (x : S j) :
      (x : E) ∈ S k ↔ (f j x : V4) ∈ T k := by
    cases j with
    | none =>
      cases k with
      | none => exact iff_of_true x.property (C x).property
      | some k => exact hbase k x
    | some j =>
      cases k with
      | none => exact hcap j x
      | some k =>
        by_cases hjk : j = k
        · subst k
          exact iff_of_true x.property (e j x).property
        · exact iff_of_false
            (fun hx => disjoint_left.mp (bbj hjk) x.property hx)
            (fun hx => disjoint_left.mp (hdis (Subtype.val_injective.ne hjk))
              (e j x).property hx)
  have hagree (j k : Option J) (x : E) (hj : x ∈ S j) (hk : x ∈ S k) :
      (f j ⟨x, hj⟩ : V4) = f k ⟨x, hk⟩ := by
    cases j with
    | none =>
      cases k with
      | none => rfl
      | some k => exact (kgW k ⟨x, (kS k).subset ⟨hk, hj⟩⟩).symm
    | some j =>
      cases k with
      | none => exact kgW j ⟨x, (kS j).subset ⟨hj, hk⟩⟩
      | some k =>
        by_cases hjk : j = k
        · subst k; rfl
        · exact (disjoint_left.mp (bbj hjk) hj hk).elim
  obtain ⟨U, hU, kgU⟩ := Homeomorph.cwF S T f hf adq hagree
  have hS : (⋃ j, S j) = R ∪ ⋃ j, D j := by
    ext x
    simp [S, Option.exists, J]
  have hT : (⋃ j, T j) = sphere \ (a i \ r i) := by
    have hTU : (⋃ j, T j) = P ∪ ⋃ j : J, a j := by
      ext x
      simp [T, Option.exists]
    rw [hTU]
    apply Subset.antisymm
    · intro x hx
      rcases hx with hx | hx
      · exact ⟨hx.1, fun hi => hx.2 (mem_iUnion.mpr ⟨i, hi⟩)⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact (aOl.2.1 j hj).1
    · intro x hx
      by_cases hp : x ∈ P
      · exact Or.inl hp
      · have hh : x ∈ ⋃ j, a j \ r j := by
          by_contra hn
          exact hp ⟨hx.1, hn⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp hh
        have hji : j ≠ i := by rintro rfl; exact hx.2 hj
        exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hj.1⟩)
  let H := (Homeomorph.setCongr hS.symm).trans (U.trans (Homeomorph.setCongr hT))
  have hH : H.f8 := hU.setCongr hS hT
  have aas (x : R) : (H ⟨x, Or.inl x.property⟩ : V4) = C x := kgU none x
  have hqi : q i ⊆ R ∪ ⋃ j, D j := (hqR i).trans subset_union_left
  have hri : r i ⊆ sphere \ (a i \ r i) := aOl.1.1
  let b := C.aqz (hqR i) (hrP i) (hmark i)
  have fq (x : (R ∪ ⋃ j, D j : Set E)) :
      (x : E) ∈ q i ↔ (H x : V4) ∈ r i :=
    H.aH0 b hqi hri (fun y => Subtype.ext (aas ⟨y, hqR i y.property⟩)) x
  exact ⟨H, hH, aas, fq, aOl.1.bnm hqi H hH fq⟩
end Set
end
section
open Set Metric Geometry Geometry.aSp
namespace Set
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
theorem c8.mDt
    {E : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] {d r : Set E}
    (hd : c8 V2 d r) : IsConnected r := by
  obtain ⟨c, _, hcr⟩ := hd.aXz (ContinuousLinearEquiv.refl ℝ V2)
  let cb := c.aqz hd.1 isClosed_closedBall.frontier_subset hcr
  exact cb.eBv
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ (by simp)
theorem IsConnected.cDW
    {X ι : Type*} [Qb X] [Finite ι] {s : Set X}
    (hs : IsConnected s) (a : ι → Set X) (ha : ∀ i, IsClosed (a i))
    (hdis : Pairwise fun i j => Disjoint (a i) (a j))
    (hsa : s ⊆ ⋃ i, a i) : ∃! i, s ⊆ a i := by
  classical
  obtain ⟨x, hx⟩ := hs.nonempty
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hsa hx)
  have hsep : Disjoint (a i) (⋃ j : {j : ι // j ≠ i}, a j) := by
    apply disjoint_left.mpr
    intro y hyi hy
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (hdis j.property) hyj hyi
  have hcover : s ⊆ a i ∪ ⋃ j : {j : ι // j ≠ i}, a j := by
    intro y hy
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (hsa hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hyj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hyj⟩)
  have hsub : s ⊆ a i := by
    have h := isPreconnected_iff_subset_of_disjoint_closed.mp hs.isPreconnected
      (a i) (⋃ j : {j : ι // j ≠ i}, a j) (ha i)
      (isClosed_iUnion_of_finite fun j => ha j) hcover
      (by rw [hsep.inter_eq, inter_empty])
    rcases h with h | h
    · exact h
    · exact False.elim (disjoint_left.mp hsep hxi (h hx))
  refine ⟨i, hsub, ?_⟩
  intro j hj
  by_contra hji
  exact disjoint_left.mp (hdis hji) (hj hx) hxi
end Set
end
section
open Set Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
open PoincareMT.aY.a57
theorem qZT
    {V W E F : Type*}
    [Qc V] [Qe ℝ V] [FiniteDimensional ℝ V]
    [Qc W] [Qe ℝ W] [FiniteDimensional ℝ W]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qe ℝ F] [FiniteDimensional ℝ F]
    {B S d q : Set E} {T R D Q : Set F}
    (hB : c8 V B S) (hT : c8 W T R)
    (hV : Module.finrank ℝ V = 3) (hW : Module.finrank ℝ W = 3)
    (hd : c8 P2 d q) (hD : c8 P2 D Q)
    (hds : d ⊆ S) (hDR : D ⊆ R)
    (hout : (S \ d).Nonempty) (hOut : (R \ D).Nonempty)
    (e : d ≃ₜ D) (he : e.f8)
    (heq : ∀ x : d, (x : E) ∈ q ↔ (e x : F) ∈ Q) :
    ∃ H : B ≃ₜ T, H.f8 ∧
      (∀ x : d, (H ⟨x, hB.1 (hds x.property)⟩ : F) = e x) ∧
      (∀ x : B, (x : E) ∈ S ↔ (H x : F) ∈ R) ∧
      (∀ x : B, (x : E) ∈ d ↔ (H x : F) ∈ D) := by
  have hb := hB.cc1 hV hd hds hout
  have hC := hT.cc1 hW hD hDR hOut
  have hsrc : (S \ (d \ q)) ∪ d = S := by
    ext x
    have hx := @hds x
    simp only [mem_union, mem_sdiff]
    tauto
  have aKg : (R \ (D \ Q)) ∪ D = R := by
    ext x
    have hx := @hDR x
    simp only [mem_union, mem_sdiff]
    tauto
  have hi : (S \ (d \ q)) ∩ d = q := by
    ext x
    have hx := @hds x
    have hq := @hd.1 x
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  have hI : (R \ (D \ Q)) ∩ D = Q := by
    ext x
    have hx := @hDR x
    have hq := @hD.1 x
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  obtain ⟨G, hG, aas, _, bza⟩ :=
    hb.dgR hC hi hI e he heq
  let eb := (Homeomorph.setCongr hsrc.symm).trans
    (G.trans (Homeomorph.setCongr aKg))
  have heb : eb.f8 := hG.setCongr hsrc aKg
  obtain ⟨H, hH, hHb, hHS⟩ := hB.exists_extension hT eb heb
  have hHd (x : d) : H ⟨x, hB.1 (hds x.property)⟩ =
      ⟨e x, hT.1 (hDR (e x).property)⟩ := by
    apply Subtype.ext
    exact (congrArg (fun y : T => (y : F)) (hHb ⟨x, hds x.property⟩)).trans
      (congrArg (fun y : ((R \ (D \ Q)) ∪ D : Set F) => (y : F)) (aas x))
  exact ⟨H, hH, fun x => congrArg Subtype.val (hHd x), hHS,
    H.aH0 e (hds.trans hB.1) (hDR.trans hT.1) hHd⟩
theorem aaYD {ι : Type*}
    (a r : ι → Set V4) (ha : ∀ i, c8 V3 (a i) (r i))
    (haS : ∀ i, a i ⊆ sphere)
    (hopen : ∀ i, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (a i \ r i)))
    (hdis : Pairwise fun i j => Disjoint (a i) (a j)) (i : ι)
    {d q : Set V4} (hd : c8 P2 d q)
    (hdr : d ⊆ r i) (hout : (r i \ d).Nonempty) :
    let B := sphere \ (a i \ r i)
    let S := (rE (-1) 0 ∪ aA7 (-1)) ∪ aA7 0
    ∃ (f : V4 → P3) (H : B ≃ₜ bUX (-1) 0), H.f8 ∧
      fF f B ∧ InjOn f B ∧
      (∀ x : B, (H x : P3) = f x) ∧
      (∀ x : B, (x : V4) ∈ r i ↔ (H x : P3) ∈ S) ∧
      (∀ x : B, (x : V4) ∈ d ↔ (H x : P3) ∈ aA7 0) ∧
      (∀ j : {j : ι // j ≠ i},
        c8 V3 (f '' a j) (f '' r j) ∧
        f '' a j ⊆ bUX (-1) 0 \ S) ∧
      Pairwise (fun j k : {j : ι // j ≠ i} => Disjoint (f '' a j) (f '' a k)) ∧
      f '' (sphere \ ⋃ j, a j \ r j) =
        bUX (-1) 0 \ ⋃ j : {j : ι // j ≠ i}, (f '' a j) \ (f '' r j) ∧
      (∀ j (x : B), (x : V4) ∈ r j ↔ (H x : P3) ∈ f '' r j) ∧
      ∀ x : B, (x : V4) ∈ q ↔ (H x : P3) ∈ bzh 0 := by
  dsimp only
  let B := sphere \ (a i \ r i)
  let S := (rE (-1) 0 ∪ aA7 (-1)) ∪ aA7 0
  obtain ⟨hB, abZ, cJI, apy⟩ :=
    kgT a r ha haS hopen hdis i
  have hT := dIA (by norm_num : (-1 : ℝ) < 0)
  have aFL := e13 0
  obtain ⟨e, he, heq⟩ := hd.buh aFL
  have hOut : (S \ aA7 0).Nonempty := by
    refine ⟨((0, 0), -1), Or.inl (Or.inr ?_), ?_⟩
    · norm_num [aA7, alF.base]
    · intro hx
      have hh : (-1 : ℝ) = 0 := hx.2
      norm_num at hh
  obtain ⟨H, hH, aas, hHS, hHd⟩ := qZT hB hT
    (by simp) (by simp [Module.finrank_prod]) hd aFL hdr subset_union_right
    hout hOut e he heq
  have cVx := hH
  obtain ⟨f, hf, hval⟩ := cVx
  have hfi : InjOn f B := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective
      (Subtype.ext ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have hmarked (c : Set V4) (hc : c ⊆ B) (x : B) :
      (x : V4) ∈ c ↔ (H x : P3) ∈ f '' c := by
    rw [hval]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      exact hfi (hc hy) x.property hyx ▸ hy
  have hrB (j : ι) : r j ⊆ B := fun x hx =>
    ⟨(apy j hx).1, fun h => (apy j hx).2 (mem_iUnion.mpr ⟨i, h⟩)⟩
  have bYw (j : {j : ι // j ≠ i}) :
      c8 V3 (f '' a j) (f '' r j) ∧
        f '' a j ⊆ bUX (-1) 0 \ S := by
    refine ⟨(ha j).aqT hf ((abZ j).trans sdiff_subset) hfi, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hfx := hval ⟨x, (abZ j hx).1⟩
    refine ⟨hfx ▸ (H ⟨x, (abZ j hx).1⟩).property, ?_⟩
    intro hs
    exact (abZ j hx).2 ((hHS ⟨x, (abZ j hx).1⟩).mpr (hfx.symm ▸ hs))
  have hHq (x : B) : (x : V4) ∈ q ↔ (H x : P3) ∈ bzh 0 := by
    by_cases hx : (x : V4) ∈ d
    · rw [aas ⟨x, hx⟩]
      exact heq ⟨x, hx⟩
    · constructor
      · exact fun hq => False.elim (hx (hd.1 hq))
      · exact fun hq => False.elim (hx ((hHd x).mpr (aFL.1 hq)))
  refine ⟨f, H, hH, hf, hfi, hval, hHS, hHd, bYw, ?_, ?_,
    (fun j x => hmarked (r j) (hrB j) x), hHq⟩
  · intro j k hjk
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
    have hxz := hfi (abZ j hx).1 (abZ k hz).1 (hxy.trans hzy.symm)
    exact disjoint_left.mp (hdis (Subtype.val_injective.ne hjk)) hx (hxz.symm ▸ hz)
  · rw [← cJI]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨(hval ⟨x, hx.1⟩) ▸ (H ⟨x, hx.1⟩).property, ?_⟩
      intro hh
      obtain ⟨j, ⟨y, hy, hyx⟩, hnr⟩ := mem_iUnion.mp hh
      have hyx' := hfi (abZ j hy).1 hx.1 hyx
      exact hx.2 (mem_iUnion.mpr ⟨j, hyx' ▸ hy, fun hr => hnr ⟨x, hr, rfl⟩⟩)
    · intro y hy
      let x := H.symm ⟨y, hy.1⟩
      have hxy : f x = y := (hval x).symm.trans (congrArg Subtype.val (H.apply_symm_apply _))
      refine ⟨x, ⟨x.property, ?_⟩, hxy⟩
      intro hh
      obtain ⟨j, hja, hjr⟩ := mem_iUnion.mp hh
      apply hy.2
      refine mem_iUnion.mpr ⟨j, ⟨x, hja, hxy⟩, ?_⟩
      rintro ⟨z, hz, hzy⟩
      exact hjr (hfi (hrB j hz) x.property (hzy.trans hxy.symm) ▸ hz)
end Set
end
section
open Set Geometry Filter
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem apP.aauu
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qj E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {s a : Finset E}
    (h : apP e S K g a)
    (sS : oG e S) (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (has : a ⊆ s) (ha2 : a.card = 2)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    {y : X} (hy : y ∈ S ∩ (g '' convexHull ℝ (a : Set E)))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite) (hyG : Q y ∈ G.vertices)
    (hlocal : ∀ᶠ x in 𝓝 (Q y), x ∈ G.space ↔
      x ∈ Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' (s : Set E))) :
    (G.lJ.pZ.neighborSet ⟨Q y, hyG⟩).ncard = 1 := by
  exact h.qQr sS.mEM hs hs3
    has ha2 hgi hSV hy Q hQ A hmap hA G hG hyG hlocal
end PoincareMT.aY
end
section
open Set Geometry Filter
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem apP.aasW
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qj E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {p q w : E}
    (h : apP e S K g {p, q})
    (sS : oG e S)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces)
    {y : X} (hy : y ∈ S ∩ (g '' segment ℝ p q))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ ({w, p, q} : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ ({w, p, q} : Set E))) :
    ∃ U : Set V3, IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      ∀ x ∈ (Q '' (S ∩ Q.source) ∩
          intrinsicInterior ℝ (convexHull ℝ (A '' ({w, p, q} : Set E)))) ∩ U,
        ∃ u v : V3, u ≠ x ∧ v ≠ x ∧ segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
          ∀ᶠ a in 𝓝 x,
            a ∈ Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' ({w, p, q} : Set E)) ↔
              a ∈ segment ℝ x u ∪ segment ℝ x v := by
  exact h.qQs sS.mEM hgi hSV
    hpq hwp hwq ht hy Q hQ A hmap hA
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
structure eBo {X ι : Type*} [Qb X]
    (e : ι → Qa X V3) (R S O : Set X) (B : Bool → Set X) where
  parameters : Finset R
  complex : SimplicialComplex ℝ (parameters → ℝ × V3)
  finite : complex.faces.Finite
  parametrization : complex.space ≃ₜ S
  map : (parameters → ℝ × V3) × ℝ → X
  width : ℝ
  anr : 0 < width
  dXv : width ≤ 1 / 4
  pl : e5 e map (complex.space ×ˢ Icc (-1 : ℝ) 1)
  embedding : Topology.IsEmbedding
    (fun z : (complex.space ×ˢ Icc (-1 : ℝ) 1 : Set ((parameters → ℝ × V3) × ℝ)) => map z)
  center : ∀ x : complex.space, map ((x : parameters → ℝ × V3), 0) = parametrization x
  mDj : O = map '' (complex.space ×ˢ Ioo (-width) width)
  mDk : closure O = map '' (complex.space ×ˢ Icc (-width) width)
  isOpen : IsOpen O
  closedInterior : map '' (complex.space ×ˢ Icc (-width) width) ⊆ interior R
  iL7 : ∀ b, B b = map '' (complex.space ×ˢ {if b then width else -width})
  qLM : ∀ b, S ≃ₜ B b
  aal8 : ∀ b (x : S), (qLM b x : X) =
    map (((parametrization.symm x : complex.space) : parameters → ℝ × V3),
      if b then width else -width)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "Disk" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : P2) 1
theorem oG.aalu
    {X ι : Type*} [Qg X]
    {e : ι → Qa X V3} {R S U : Set X}
    (s : oG e S) (hR : Qd R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hU : IsOpen U) (hSU : S ⊆ U)
    (j : P2 → X) (hj : Qi j Disk)
    (kZ : ∀ z ∈ Disk, j z ∈ S ↔ z ∈ Rim) :
    ∃ (t : Finset R) (N : SimplicialComplex ℝ (t → ℝ × V3))
      (C : (t → ℝ × V3) × ℝ → X) (K B : Set X),
      N.faces.Finite ∧ e5 e C (N.space ×ˢ I) ∧
      InjOn C (N.space ×ˢ I) ∧
      K = C '' (N.space ×ˢ J) ∧
      S = C '' (N.space ×ˢ ({1 / 2} : Set ℝ)) ∧
      B = C '' (N.space ×ˢ ({-(1 / 2)} : Set ℝ)) ∧
      Qd K ∧ j3 e K ∧ K ⊆ U ∩ interior R ∧
      Nonempty (oG e B) ∧ Disjoint B S ∧
      frontier K = B ∪ S ∧ K ∩ (j '' Disk) = j '' Rim ∧
      ∃ (c : (t → ℝ × V3) × ℝ → X) (ε : ℝ) (positive : Bool),
        e5 e c (N.space ×ˢ I) ∧ InjOn c (N.space ×ˢ I) ∧
        0 < ε ∧ ε ≤ 1 / 4 ∧ IsConnected N.space ∧
        S = c '' (N.space ×ˢ ({0} : Set ℝ)) ∧
        MapsTo c (N.space ×ˢ Icc (-ε) ε) (U ∩ interior R) ∧
        IsOpen (c '' (N.space ×ˢ Ioo (-ε) ε)) ∧
        K = c '' (N.space ×ˢ (if positive then Icc (-ε) 0 else Icc 0 ε)) ∧
        interior K = c '' (N.space ×ˢ (if positive then Ioo (-ε) 0 else Ioo 0 ε)) ∧
        ∃ F : X → (t → ℝ × V3),
          (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
          InjOn F S ∧ N.space = F '' S := by
  classical
  obtain ⟨t,F,N,HB,c,ε,positive,_,hF,hFi,hNF,hN,hc,hci,hc0,_,hε,au7,
      cQ,hopen,kS⟩ :=
    s.qLs hR he hSR hU hSU j hj kZ
  let E := t → ℝ × V3
  let a : ℝ := if positive then -ε else 0
  let b : ℝ := if positive then 0 else ε
  have ha : -1 < a := by cases positive <;> dsimp [a] <;> linarith
  have hab : a < b := by cases positive <;> dsimp [a,b] <;> linarith
  have hb : b < 1 := by cases positive <;> dsimp [b] <;> linarith
  have fsG : Icc a b ⊆ Icc (-ε) ε := by
    cases positive <;> dsimp [a,b] <;> exact Icc_subset_Icc (by linarith) (by linarith)
  have hO : IsOpen (c '' (N.space ×ˢ Ioo a b)) :=
    qLt hci (by linarith : ε ≤ 1)
      (by
        intro u hu
        cases positive <;> dsimp [a,b] at hu <;> constructor <;> linarith [hu.1,hu.2])
      (hopen ε hε le_rfl)
  obtain ⟨hK,aRw,hKi,hB,hdis,cW⟩ := s.mCZ
    he.compatible he.cover F hF (hFi.mono (hSR.trans interior_subset)) hNF
    (N.adC hN) c hc hci ha hab hb hO
  let K := c '' (N.space ×ˢ Icc a b)
  let B := c '' (N.space ×ˢ {if positive then -ε else ε})
  have hzero : c '' (N.space ×ˢ ({0} : Set ℝ)) = S := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      have ht0 : z.2 = 0 := hz.2
      have hv : c (z.1,0) ∈ S := (hc0 ⟨z.1,hz.1⟩).symm ▸ (HB ⟨z.1,hz.1⟩).property
      simpa only [←ht0] using hv
    · intro x hx
      refine ⟨((HB.symm ⟨x,hx⟩ : E),0),⟨(HB.symm ⟨x,hx⟩).property,rfl⟩,?_⟩
      exact (hc0 _).trans (congrArg Subtype.val (HB.apply_symm_apply ⟨x,hx⟩))
  have hB' : Nonempty (oG e B) := by
    cases positive
    · exact hB true
    · exact hB false
  have hBS : Disjoint B S := by
    cases positive
    · simpa only [a,b,B,Bool.false_eq_true,reduceIte,hzero] using hdis.symm
    · simpa only [a,b,B,Bool.false_eq_true,reduceIte,hzero] using hdis
  have arA : frontier K = B ∪ S := by
    cases positive <;>
      simpa only [K,a,b,B,Bool.false_eq_true,reduceIte,hzero,union_comm] using cW
  have dVr : InjOn c (N.space ×ˢ I) := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (hci.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) hzw)
  obtain ⟨C,hC,hCi,hCK,hCS,hCB⟩ := qLu N hN c hc dVr hε au7 positive
  refine ⟨t,N,C,K,B,hN,hC,hCi,?_,(hCS.trans hzero).symm,hCB.symm,hK,aRw,
    ?_,hB',hBS,arA,?_,?_⟩
  · cases positive <;> simpa only [K,a,b,Bool.false_eq_true,reduceIte] using hCK.symm
  · rintro x ⟨z,hz,rfl⟩
    exact cQ ⟨hz.1,fsG hz.2⟩
  · cases positive <;> simpa only [K,a,b,Bool.false_eq_true,reduceIte] using kS
  · have hNc : IsConnected N.space := isConnected_iff_connectedSpace.mpr
      (HB.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp s.isConnected))
    refine ⟨c,ε,positive,hc,dVr,hε,au7,hNc,hzero.symm,cQ,hopen ε hε le_rfl,?_,?_,
      F,hF,hFi.mono (hSR.trans interior_subset),hNF⟩
    · cases positive <;> rfl
    · cases positive <;> simpa only [K,a,b,Bool.false_eq_true,reduceIte] using hKi
theorem oG.aalv
    {X ι E : Type*} [Qg X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R S U : Set X} {d q : Set E}
    (s : oG e S) (hR : Qd R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hU : IsOpen U) (hSU : S ⊆ U)
    (hd : c8 P2 d q) (j : E → X) (hj : Qi j d)
    (kZ : ∀ z ∈ d, j z ∈ S ↔ z ∈ q) :
    ∃ (t : Finset R) (N : SimplicialComplex ℝ (t → ℝ × V3))
      (C : (t → ℝ × V3) × ℝ → X) (K B : Set X),
      N.faces.Finite ∧ e5 e C (N.space ×ˢ I) ∧ InjOn C (N.space ×ˢ I) ∧
      K = C '' (N.space ×ˢ J) ∧ S = C '' (N.space ×ˢ ({1 / 2} : Set ℝ)) ∧
      B = C '' (N.space ×ˢ ({-(1 / 2)} : Set ℝ)) ∧
      Qd K ∧ j3 e K ∧ K ⊆ U ∩ interior R ∧
      Nonempty (oG e B) ∧ Disjoint B S ∧
      frontier K = B ∪ S ∧ K ∩ (j '' d) = j '' q ∧
      ∃ (c : (t → ℝ × V3) × ℝ → X) (ε : ℝ) (positive : Bool),
        e5 e c (N.space ×ˢ I) ∧ InjOn c (N.space ×ˢ I) ∧
        0 < ε ∧ ε ≤ 1 / 4 ∧ IsConnected N.space ∧
        S = c '' (N.space ×ˢ ({0} : Set ℝ)) ∧
        MapsTo c (N.space ×ˢ Icc (-ε) ε) (U ∩ interior R) ∧
        IsOpen (c '' (N.space ×ˢ Ioo (-ε) ε)) ∧
        K = c '' (N.space ×ˢ (if positive then Icc (-ε) 0 else Icc 0 ε)) ∧
        interior K = c '' (N.space ×ˢ (if positive then Ioo (-ε) 0 else Ioo 0 ε)) ∧
        ∃ F : X → (t → ℝ × V3),
          (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
          InjOn F S ∧ N.space = F '' S := by
  classical
  have aSZ : c8 P2 Disk Rim := by
    have h := alF.b22 (by norm_num : (0 : ℝ) < 1)
    have heq : alF.base 1 = Disk := by
      ext x
      simp only [alF.base,mem_prod,mem_Icc,mem_closedBall,
        dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
    have hb := h.aGR rfl
    rw [heq,frontier_closedBall _ one_ne_zero] at hb
    rwa [heq,←hb] at h
  obtain ⟨H,hH,hHr⟩ := hd.buh aSZ
  obtain ⟨f,hf,hHf⟩ := hH.symm
  have hfd : MapsTo f Disk d := fun z hz =>
    (hHf ⟨z,hz⟩) ▸ (H.symm ⟨z,hz⟩).property
  have a3J (z : P2) (hz : z ∈ Disk) : j (f z) ∈ S ↔ z ∈ Rim := by
    rw [kZ _ (hfd hz),←hHf ⟨z,hz⟩]
    simpa only [H.apply_symm_apply] using hHr (H.symm ⟨z,hz⟩)
  have mC0 : f '' Disk = d := by
    apply Subset.antisymm (image_subset_iff.mpr hfd)
    intro z hz
    refine ⟨H ⟨z,hz⟩,(H ⟨z,hz⟩).property,?_⟩
    rw [←hHf,H.symm_apply_apply]
  have mC1 : f '' Rim = q := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      have hh := hHr (H.symm ⟨z,sphere_subset_closedBall hz⟩)
      rw [H.apply_symm_apply] at hh
      simpa only [hHf] using hh.mpr hz
    · intro z hz
      refine ⟨H ⟨z,hd.1 hz⟩,(hHr ⟨z,hd.1 hz⟩).mp hz,?_⟩
      rw [←hHf,H.symm_apply_apply]
  obtain ⟨t,N,C,K,B,hN,hC,hCi,hCK,hCS,hCB,hK,aRw,hKU,hB,hBS,cW,kS,z8⟩ :=
    s.aalu hR he hSR hU hSU (j ∘ f)
      (hj.comp hf.continuousOn hfd) a3J
  refine ⟨t,N,C,K,B,hN,hC,hCi,hCK,hCS,hCB,hK,aRw,hKU,hB,hBS,cW,?_,z8⟩
  simpa only [image_comp,mC0,mC1] using kS
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "Disk" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : P2) 1
theorem oG.aamX
    {X ι T : Type*} [Qg X]
    [Qb T] [CompactSpace T] [Ql T]
    {e : ι → Qa X V3} {R S U : Set X}
    (s : oG e S) (hR : Qd R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hU : IsOpen U) (hSU : S ⊆ U)
    (j : P2 × T → X) (hj : Qf (fun z : Disk × T => j (z.1,z.2)))
    (kZ : ∀ z ∈ Disk, ∀ t : T, j (z,t) ∈ S ↔ z ∈ Rim) :
    ∃ (t : Finset R) (N : SimplicialComplex ℝ (t → ℝ × V3))
      (C : (t → ℝ × V3) × ℝ → X) (K B : Set X),
      N.faces.Finite ∧ e5 e C (N.space ×ˢ I) ∧
      InjOn C (N.space ×ˢ I) ∧
      K = C '' (N.space ×ˢ J) ∧
      S = C '' (N.space ×ˢ ({1 / 2} : Set ℝ)) ∧
      B = C '' (N.space ×ˢ ({-(1 / 2)} : Set ℝ)) ∧
      Qd K ∧ j3 e K ∧ K ⊆ U ∩ interior R ∧
      Nonempty (oG e B) ∧ Disjoint B S ∧
      frontier K = B ∪ S ∧ K ∩ (j '' (Disk ×ˢ (univ : Set T))) = j '' (Rim ×ˢ (univ : Set T)) ∧
      ∃ (c : (t → ℝ × V3) × ℝ → X) (ε : ℝ) (positive : Bool),
        e5 e c (N.space ×ˢ I) ∧ InjOn c (N.space ×ˢ I) ∧
        0 < ε ∧ ε ≤ 1 / 4 ∧ IsConnected N.space ∧
        S = c '' (N.space ×ˢ ({0} : Set ℝ)) ∧
        MapsTo c (N.space ×ˢ Icc (-ε) ε) (U ∩ interior R) ∧
        IsOpen (c '' (N.space ×ˢ Ioo (-ε) ε)) ∧
        K = c '' (N.space ×ˢ (if positive then Icc (-ε) 0 else Icc 0 ε)) ∧
        interior K = c '' (N.space ×ˢ (if positive then Ioo (-ε) 0 else Ioo 0 ε)) ∧
        ∃ F : X → (t → ℝ × V3),
          (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
          InjOn F S ∧ N.space = F '' S := by
  classical
  obtain ⟨t,F,N,HB,c,ε,positive,_,hF,hFi,hNF,hN,hc,hci,hc0,_,hε,au7,
      cQ,hopen,kS⟩ :=
    s.aamY hR he hSR hU hSU j hj kZ
  let E := t → ℝ × V3
  let a : ℝ := if positive then -ε else 0
  let b : ℝ := if positive then 0 else ε
  have ha : -1 < a := by cases positive <;> dsimp [a] <;> linarith
  have hab : a < b := by cases positive <;> dsimp [a,b] <;> linarith
  have hb : b < 1 := by cases positive <;> dsimp [b] <;> linarith
  have fsG : Icc a b ⊆ Icc (-ε) ε := by
    cases positive <;> dsimp [a,b] <;> exact Icc_subset_Icc (by linarith) (by linarith)
  have hO : IsOpen (c '' (N.space ×ˢ Ioo a b)) :=
    qLt hci (by linarith : ε ≤ 1)
      (by
        intro u hu
        cases positive <;> dsimp [a,b] at hu <;> constructor <;> linarith [hu.1,hu.2])
      (hopen ε hε le_rfl)
  obtain ⟨hK,aRw,hKi,hB,hdis,cW⟩ := s.mCZ
    he.compatible he.cover F hF (hFi.mono (hSR.trans interior_subset)) hNF
    (N.adC hN) c hc hci ha hab hb hO
  let K := c '' (N.space ×ˢ Icc a b)
  let B := c '' (N.space ×ˢ {if positive then -ε else ε})
  have hzero : c '' (N.space ×ˢ ({0} : Set ℝ)) = S := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      have ht0 : z.2 = 0 := hz.2
      have hv : c (z.1,0) ∈ S := (hc0 ⟨z.1,hz.1⟩).symm ▸ (HB ⟨z.1,hz.1⟩).property
      simpa only [←ht0] using hv
    · intro x hx
      refine ⟨((HB.symm ⟨x,hx⟩ : E),0),⟨(HB.symm ⟨x,hx⟩).property,rfl⟩,?_⟩
      exact (hc0 _).trans (congrArg Subtype.val (HB.apply_symm_apply ⟨x,hx⟩))
  have hB' : Nonempty (oG e B) := by
    cases positive
    · exact hB true
    · exact hB false
  have hBS : Disjoint B S := by
    cases positive
    · simpa only [a,b,B,Bool.false_eq_true,reduceIte,hzero] using hdis.symm
    · simpa only [a,b,B,Bool.false_eq_true,reduceIte,hzero] using hdis
  have arA : frontier K = B ∪ S := by
    cases positive <;>
      simpa only [K,a,b,B,Bool.false_eq_true,reduceIte,hzero,union_comm] using cW
  have dVr : InjOn c (N.space ×ˢ I) := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (hci.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) hzw)
  obtain ⟨C,hC,hCi,hCK,hCS,hCB⟩ := qLu N hN c hc dVr hε au7 positive
  refine ⟨t,N,C,K,B,hN,hC,hCi,?_,(hCS.trans hzero).symm,hCB.symm,hK,aRw,
    ?_,hB',hBS,arA,?_,?_⟩
  · cases positive <;> simpa only [K,a,b,Bool.false_eq_true,reduceIte] using hCK.symm
  · rintro x ⟨z,hz,rfl⟩
    exact cQ ⟨hz.1,fsG hz.2⟩
  · cases positive <;> simpa only [K,a,b,Bool.false_eq_true,reduceIte] using kS
  · have hNc : IsConnected N.space := isConnected_iff_connectedSpace.mpr
      (HB.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp s.isConnected))
    refine ⟨c,ε,positive,hc,dVr,hε,au7,hNc,hzero.symm,cQ,hopen ε hε le_rfl,?_,?_,
      F,hF,hFi.mono (hSR.trans interior_subset),hNF⟩
    · cases positive <;> rfl
    · cases positive <;> simpa only [K,a,b,Bool.false_eq_true,reduceIte] using hKi
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aamf
    {X ι κ : Type*} [Qg X] [Finite κ]
    {e : ι → Qa X V3} {R U : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : Qd R) (he : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (hU : IsOpen U) (hSU : ∀ i, S i ⊆ U) :
    ∃ (Q : Set X) (B : κ × Bool → Set X) (H : ∀ b, S b.1 ≃ₜ B b)
      (_sB : ∀ b, oG e (B b)) (O : κ → Set X)
      (D : ConnectedComponents Q → Set X) (owner : κ × Bool → ConnectedComponents Q),
      Finite (ConnectedComponents Q) ∧
      Q = R \ ⋃ i, O i ∧ Qd Q ∧ j3 e Q ∧
      (∀ i, IsOpen (O i) ∧ Qd (closure (O i)) ∧
        IsConnected (closure (O i)) ∧ closure (O i) ⊆ U ∩ interior R) ∧
      Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j))) ∧
      (∀ i, closure (O i) ∩ Q = B (i, false) ∪ B (i, true)) ∧
      (⋃ i, closure (O i)) ∪ Q = R ∧ Q \ U = R \ U ∧
      Pairwise (fun b d => Disjoint (B b) (B d)) ∧
      (∀ c, Qd (D c) ∧ j3 e (D c) ∧ IsConnected (D c) ∧ D c ⊆ Q ∧
        frontier (D c) = (D c ∩ frontier R) ∪ ⋃ b ∈ {b | owner b = c}, B b) ∧
      Pairwise (fun c d => Disjoint (D c) (D d)) ∧ (⋃ c, D c) = Q ∧
      (∀ b c, B b ⊆ D c ↔ owner b = c) ∧
      (∀ b c, owner b ≠ c → Disjoint (B b) (D c)) ∧
      (∀ x : Q, D (ConnectedComponents.mk x) = connectedComponentIn Q x) ∧
      (∀ i d, closure (O i) ∩ D d =
        ⋃ b ∈ {b : Bool | owner (i, b) = d}, B (i, b)) ∧
      ∃ W : ∀ i, (S i × unitInterval) ≃ₜ closure (O i),
        (∀ i x, (W i (x, 0) : X) = H (i, false) x ∧
          (W i (x, 1) : X) = H (i, true) x) ∧
        (∀ i x, (W i (x, ⟨(1 / 2 : ℝ), by norm_num⟩) : X) = x) := by
  classical
  obtain ⟨t, N, HB, c, ε, Q, B, H, sB, aqP, iL6, _, anh, avM,
    _, aoW, hQ, akn, _, hQf, hCQ, _, hcover, _, _, abY, _⟩ :=
    qLD S sS hdis hR he hSR hU hSU
  let O : κ → Set X := fun i => c i '' ((N i).space ×ˢ Ioo (-ε i) (ε i))
  have hclosure (i : κ) :
      closure (O i) = c i '' ((N i).space ×ˢ Icc (-ε i) (ε i)) :=
    (aqP i).2.2.2.2.2.2.2.2.1
  have aCk (b : κ × Bool) : B b ⊆ frontier Q := by
    rw [hQf]
    exact fun _ hx => Or.inr (mem_iUnion.mpr ⟨b, hx⟩)
  have qL5 {T : Set X} (s : oG e T) : IsConnected T := by
    let f := s.parametrization.symm.trans
      (Homeomorph.setCongr (frontier_closedBall (0 : V3) one_ne_zero).symm)
    exact f.eBv (isCompact_closedBall _ _)
      (convex_closedBall _ _) ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
      (by simp)
  obtain ⟨hfinite, D, owner, hD, bbj, cft, ayR, kO, adD⟩ :=
    kbT hQ akn B (fun b => qL5 (sB b)) aCk
  refine ⟨Q, B, H, sB, O, D, owner, hfinite, aoW, hQ, akn, ?_, ?_, ?_, ?_,
    abY, avM, ?_, bbj, cft, ayR, kO, adD, ?_, ?_⟩
  · intro i
    obtain ⟨_, hPL, _, _, hε, hεle, ho, hc, _, hi⟩ := aqP i
    have hN : IsConnected (N i).space := isConnected_iff_connectedSpace.mpr
      ((HB i).connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp (qL5 (sS i))))
    have hprod := hN.prod (isConnected_Icc (show -ε i ≤ ε i by linarith))
    have hconn : IsConnected (closure (O i)) := by
      rw [hclosure]
      apply hprod.image
      apply hPL.continuousOn.mono
      rintro ⟨x, r⟩ ⟨hx, hr⟩
      exact ⟨hx, by constructor <;> linarith [hr.1, hr.2]⟩
    exact ⟨ho, (hclosure i).symm ▸ hc, hconn, (hclosure i).symm ▸ hi⟩
  · intro i j hij
    simpa only [hclosure] using iL6 hij
  · intro i
    simpa only [hclosure] using hCQ i
  · simpa only [hclosure] using hcover
  · intro d
    refine ⟨(hD d).1, (hD d).2.1, (hD d).2.2.1, (hD d).2.2.2.1, ?_⟩
    rw [(hD d).2.2.2.2, hQf, inter_union_distrib_left]
    congr 1
    ext x
    constructor
    · rintro ⟨hxD, hxB⟩
      obtain ⟨b, hb⟩ := mem_iUnion.mp hxB
      have hbd : owner b = d := by
        by_contra h
        exact disjoint_left.mp (kO b d h) hb hxD
      exact mem_iUnion₂.mpr ⟨b, hbd, hb⟩
    · intro hx
      obtain ⟨b, hbd, hb⟩ := mem_iUnion₂.mp hx
      exact ⟨(ayR b d).mpr hbd hb, mem_iUnion.mpr ⟨b, hb⟩⟩
  · intro i d
    have hi : closure (O i) ∩ Q = B (i, false) ∪ B (i, true) := by
      simpa only [hclosure] using hCQ i
    ext x
    constructor
    · rintro ⟨hxC, hxD⟩
      have hxB := hi.subset ⟨hxC, (hD d).2.2.2.1 hxD⟩
      have hb : ∃ b : Bool, x ∈ B (i, b) := by
        rcases hxB with hb | hb
        · exact ⟨false, hb⟩
        · exact ⟨true, hb⟩
      obtain ⟨b, hb⟩ := hb
      have hbd : owner (i, b) = d := by
        by_contra h
        exact disjoint_left.mp (kO (i, b) d h) hb hxD
      exact mem_iUnion₂.mpr ⟨b, hbd, hb⟩
    · intro hx
      obtain ⟨b, hbd, hb⟩ := mem_iUnion₂.mp hx
      refine ⟨?_, (ayR (i, b) d).mpr hbd hb⟩
      apply (hi.symm.subset _).1
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
  · have hprod (i : κ) :
        ∃ W : (S i × unitInterval) ≃ₜ closure (O i),
          (∀ x, (W (x, 0) : X) = H (i, false) x ∧
            (W (x, 1) : X) = H (i, true) x) ∧
          (∀ x, (W (x, ⟨(1 / 2 : ℝ), by norm_num⟩) : X) = x) := by
      obtain ⟨hN, hPL, hinj, hcenter, hε, hεle, _⟩ := aqP i
      have hi : InjOn (c i) ((N i).space ×ˢ Icc (-1 : ℝ) 1) := by
        intro x hx y hy hxy
        exact congrArg Subtype.val (hinj.injective
          (show (c i) (⟨x, hx⟩ : ((N i).space ×ˢ Icc (-1 : ℝ) 1 : Set _)) =
            (c i) (⟨y, hy⟩ : ((N i).space ×ˢ Icc (-1 : ℝ) 1 : Set _)) from hxy))
      obtain ⟨W₀, hW₀⟩ := qL4
        ((N i).adC hN) (c i) hPL.continuousOn hi hε
        (show ε i ≤ 1 by linarith)
      let W : (S i × unitInterval) ≃ₜ closure (O i) :=
        (((HB i).symm.prodCongr (Homeomorph.refl unitInterval)).trans W₀).trans
          (Homeomorph.setCongr (hclosure i).symm)
      have hval (z : S i × unitInterval) :
          (W z : X) = c i (((HB i).symm z.1 : t i → ℝ × V3),
            (2 * (z.2 : ℝ) - 1) * ε i) := hW₀ _
      refine ⟨W, ?_, ?_⟩
      · intro x
        constructor <;> rw [hval, anh] <;> norm_num
      · intro x
        rw [hval]
        norm_num only [zero_mul]
        rw [hcenter]
        exact congrArg Subtype.val ((HB i).apply_symm_apply x)
    choose W hW hcenter using hprod
    exact ⟨W, hW, hcenter⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem adW.aaq6
    {X ι : Type*} [Qg X] [Ql X]
    {e : ι → Qa X V3} {D B R U : Set X}
    (b : adW e D B) (hR : Qd R) (he : j3 e R)
    (hDR : D ⊆ interior R) (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ (F : X ≃ₜ X) (C : Set X), Qd C ∧ EqOn F id Cᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧ MapsTo F D U := by
  obtain ⟨Q,hDQ,_,hQT,hQ⟩ :=
    b.kcC hR he hDR isOpen_univ (subset_univ D)
  obtain ⟨q,hq⟩ := hUne
  obtain ⟨P,C₁,hC₁,ba3,hPp,hP,hPi⟩ :=
    aaqN e he.cover he.compatible (Q.symm 0) q
  let S := (P ⁻¹' U)ᶜ
  have hS : IsClosed S := (hU.preimage P.continuous).isClosed_compl
  have hcenter : Q.symm 0 ∉ S := by
    change ¬P (Q.symm 0) ∉ U
    rw [hPp]
    exact not_not.mpr hq
  obtain ⟨G,C₂,hC₂,_,atp,hG,hGi,aSe⟩ :=
    qNV hS b.isCompact he.compatible
      Q hQT hQ hDQ hcenter
  have muN : EqOn G.symm id C₂ᶜ := by
    intro x hx
    apply G.injective
    change G (G.symm x) = G x
    rw [G.apply_symm_apply]
    exact (atp hx).symm
  refine ⟨G.symm.trans P,C₂ ∪ C₁,hC₂.union hC₁,?_,
    b3b e he.cover G.symm P hGi hP,
    b3b e he.cover P.symm G hPi hG,?_⟩
  · intro x hx
    change P (G.symm x) = x
    rw [muN (fun h => hx (Or.inl h))]
    exact ba3 (fun h => hx (Or.inr h))
  · intro x hx
    have hnot : G.symm x ∉ S := by
      intro h
      exact disjoint_left.mp aSe ⟨G.symm x,h,G.apply_symm_apply x⟩ hx
    exact not_not.mp hnot
theorem aaqS
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [Qm L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    (hindex : Fintype.card ι = 0) (he : j3 e (p7 ι κ L))
    {D U : Set (lY ι κ L)}
    (bD : aiV ι κ L e D) (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ (F : lY ι κ L ≃ₜ lY ι κ L)
      (C : Set (lY ι κ L)), Qd C ∧ EqOn F id Cᶜ ∧
      F '' p7 ι κ L = p7 ι κ L ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧ MapsTo F D U := by
  let : IsEmpty ι := Fintype.card_eq_zero_iff.mp hindex
  have hquot : IsConnected (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup)) := by
    have h := (isConnected_univ : IsConnected (univ : Set (κ → ℝ))).image
      (QuotientAddGroup.mk : (κ → ℝ) → ((κ → ℝ) ⧸ L.toAddSubgroup))
      QuotientAddGroup.continuous_mk.continuousOn
    simpa only [image_univ,range_eq_univ.mpr QuotientAddGroup.mk_surjective] using h
  let : Ql (lY ι κ L) := ⟨by
    simpa only [univ_prod_univ] using
      (isConnected_univ : IsConnected (univ : Set (ι → ℝ))).prod hquot |>.isPreconnected⟩
  have hR : p7 ι κ L = univ := by
    ext x
    have hx : x.1 = 0 := Subsingleton.elim _ _
    simp [p7,hx]
  have hDR : D ⊆ interior (p7 ι κ L) := by
    rw [hR,interior_univ]
    exact subset_univ D
  obtain ⟨F,C,hC,hfix,hF,hFi,hFD⟩ := bD.ball.aaq6
    (bDR ι κ L) he hDR hU hUne
  refine ⟨F,C,hC,hfix,?_,hF,hFi,hFD⟩
  rw [hR,image_univ,F.surjective.range_eq]
end PoincareMT.aY
end
section
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem aiV.qVv
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qm L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L)) (hpos : 0 < Fintype.card ι) :
    ∃ (s : Finset (p7 ι κ L))
      (F : lY ι κ L → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : p7 ι κ L ≃ₜ K.space)
      (g : (s → ℝ × V3) → p7 ι κ L)
      (J B : SimplicialComplex ℝ (s → ℝ × V3)),
      Qf F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      InjOn F (p7 ι κ L) ∧ K.faces.Finite ∧
      (∀ i, A i ≤ K ∧ (A i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A i).vertices) → t ∈ (A i).faces) ∧
      K.space = F '' p7 ι κ L ∧
      (A 0).space = F '' frontier (p7 ι κ L) ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x, (H x : s → ℝ × V3) = F x) ∧ Qi g K.space ∧
      (∀ z : K.space, (g z : lY ι κ L) = (H.symm z : _)) ∧
      e5 e (fun z => (g z : lY ι κ L)) K.space ∧
      c8 V3 (A 1).space (A 2).space ∧
      (∀ t ∈ (A 0).faces, ∃ u ∈ (A 0).faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 →
        {u : Finset (s → ℝ × V3) | u ∈ (A 0).faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      (∀ p ∈ (A 0).vertices, IsConnected ((A 0).aaQ {p}).space) ∧
      J = A 0 ⊓ A 2 ∧ J ≤ A 0 ∧ J ≤ A 2 ∧ J.faces.Finite ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ J.vertices) → t ∈ J.faces) ∧
      J.space = F '' (D ∩ frontier (p7 ι κ L)) ∧
      J.space = F '' aCn ι κ L (3 / 2) ∧
      (∀ t ∈ J.faces, ∃ u ∈ J.faces, u.card = 3 ∧ t ⊆ u) ∧
      (∀ t ∈ J.faces, t.card = 2 →
        {u : Finset (s → ℝ × V3) | u ∈ J.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard =
          if t ∈ B.faces then 1 else 2) ∧
      B = J ⊓ (A 0).auK J ∧ B ≤ J ∧ B.faces.Finite ∧
      (∀ t ∈ B.faces, t.card ≤ 2) ∧
      B.space = F '' (awr ι κ L ''
        (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2))) := by
  classical
  let R := p7 ι κ L
  obtain ⟨s, F, K, A, H, g, hFc, hF, hK, hA, hKs, hA0, hA1, hA2,
      hH, hgc, hg, abw, ac6⟩ := qMJ
    (bDR ι κ L) he b.a0c b.ball
  have hinj : InjOn F R := by
    intro x hx y hy hxy
    have hh : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((hH ⟨x, hx⟩).trans (hxy.trans (hH ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective hh)
  have fq (z : s → ℝ × V3) (hz : z ∈ K.space) :
      (g z : lY ι κ L) ∈ frontier R ↔ z ∈ (A 0).space := by
    rw [hA0]
    exact bUK H F g hH hg he.closed.frontier_subset ⟨z, hz⟩
  obtain ⟨hpure, k9, abz⟩ := dtL
    K (A 0) hK (hA 0).1 he.closed.frontier_subset H g hg fq
    (fun p hp => by
      obtain ⟨C, hmap, _, n8, ayi⟩ := ac6 p hp
      exact ⟨C, hmap, n8, ayi⟩)
  have hball : c8 V3 (A 1).space (A 2).space := by
    rw [hA1, hA2]
    exact b.ball.e0b b.a0c F hF hinj
  have aKZ (t : Finset (s → ℝ × V3)) (ht : t ∈ (A 0).faces) (htc : t.card = 2) :
      {u : Finset (s → ℝ × V3) | u ∈ (A 0).faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2 := by
    have hc : ((A 0).aaQ t).vertices.ncard =
        {u : Finset (s → ℝ × V3) | u ∈ (A 0).faces ∧ u.card = 3 ∧ t ⊆ u}.ncard := by
      simpa only [htc] using (A 0).a7d t
    exact hc.symm.trans (k9 t ht htc)
  have hmark : D ∩ frontier R = aCn ι κ L (3 / 2) := by
    rcases b.position with ⟨hzero, _⟩ | ⟨_, _, _, _, _, hmark⟩
    · omega
    · exact hmark
  let J := A 0 ⊓ A 2
  have hJs : J.space = F '' (D ∩ frontier R) := by
    rw [K.c4R (A 0) (A 2) (hA 0).1 (hA 2).1, hA0, hA2]
    apply Subset.antisymm
    · rintro z ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
      have hyx' : y = x := hinj (b.a0c (b.ball.aoY hy))
        (he.closed.frontier_subset hx) hyx
      exact ⟨x, ⟨b.ball.aoY (hyx' ▸ hy), hx⟩, rfl⟩
    · rintro z ⟨x, hx, rfl⟩
      have hxd := (b.ball.ftK b.a0c).symm.subset hx
      exact ⟨⟨x, hx.2, rfl⟩, x, hxd.1, rfl⟩
  have a5X : J.space = F '' aCn ι κ L (3 / 2) := by
    rw [hJs, hmark]
  have dYm := b.aaNE he hpos (A 0) J F hFc hinj hA0 a5X
  have qVw : ∀ t ∈ (A 0).faces, ∃ u ∈ (A 0).faces, u.card = 3 ∧ t ⊆ u := by
    intro t ht
    obtain ⟨u, hu, htu, huc⟩ := hpure t ht
    exact ⟨u, hu, huc, htu⟩
  have dgF := (A 0).qVs J (hA 0).2.1 inf_le_left qVw dYm
  let B := J ⊓ (A 0).auK J
  have hJ : J.faces.Finite := (hA 0).2.1.subset inf_le_left
  have hB : B.faces.Finite := hJ.subset inf_le_left
  have hBs : B.space = F '' (awr ι κ L ''
      (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2))) :=
    b.aaM3 he hpos (A 0) J (hA 0).2.1 inf_le_left
      F hFc hinj hA0 a5X
  refine ⟨s, F, K, A, H, g, J, B, hFc, hF, hinj, hK, hA, hKs, hA0, hA1, hA2,
    hH, hgc, hg, abw, hball, hpure, aKZ, abz, rfl, inf_le_left, inf_le_right,
    hJ, ?_, hJs, a5X, dgF, ?_, rfl, inf_le_left, hB, ?_, hBs⟩
  · intro t ht htv
    exact ⟨(hA 0).2.2 t ht (fun v hv => (htv v hv).1),
      (hA 2).2.2 t ht (fun v hv => (htv v hv).2)⟩
  · intro t ht htc
    exact (A 0).aaNC J (hA 0).2.1 inf_le_left
      qVw aKZ dYm ht htc
  · exact (A 0).aaNH J (fun t ht => by
      obtain ⟨u, _, htu, huc⟩ := hpure t ht
      exact (Finset.card_le_card htu).trans_eq huc)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem adW.aaOB
    {X ι : Type*} [Qg X]
    {e : ι → Qa X V3} {D B R S : Set X}
    (b : adW e D B) (hR : Qd R) (he : j3 e R)
    (hDR : D ⊆ R) (s : oG e S) :
    ∃ (Q : Qa X V3)
      (J P T : SimplicialComplex ℝ V3),
      D ⊆ Q.source ∧
      (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
      J.faces.Finite ∧ Convex ℝ J.space ∧ J.space ⊆ Q.target ∧
      Q '' D ⊆ interior J.space ∧
      P.faces.Finite ∧ P.space = Q '' (S ∩ Q.source) ∩ J.space ∧
      (∀ a ∈ P.faces, a.card ≤ 3) ∧
      (∀ x ∈ J.space, Q.symm x ∈ S ↔ x ∈ P.space) ∧
      T.faces.Finite ∧ T.space = Q '' B ∧ T.space ⊆ interior J.space ∧
      (∀ a ∈ T.faces, a.card ≤ 3) := by
  obtain ⟨N,hN,hRN,heN⟩ := he.mDa hR
  obtain ⟨Q,hDQ,_,hQt,hQ⟩ := b.kcC hN heN
    (hDR.trans hRN) isOpen_univ (subset_univ D)
  have hD : Qd D := isCompact_iff_compactSpace.mpr b.parametrization.compactSpace
  have hQD : Qd (Q '' D) := hD.image_of_continuousOn (Q.continuousOn.mono hDQ)
  have hQDb : Q '' D ⊆ ball (0 : V3) 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact hQt ▸ Q.map_source (hDQ hx)
  obtain ⟨r,⟨hr,hr1⟩,hDr⟩ := exists_pos_lt_subset_ball zero_lt_one hQD.isClosed hQDb
  obtain ⟨J,hJ,hJs⟩ := SimplicialComplex.eBB (0 : V3) hr.le
  have hJQ : J.space ⊆ Q.target := by
    rw [hJs,hQt]
    exact closedBall_subset_ball hr1
  have hDJ : Q '' D ⊆ interior J.space := by
    rw [hJs]
    exact hDr.trans ball_subset_interior_closedBall
  obtain ⟨P,hP,hPs,hPc,hlocal⟩ := s.dHM Q hQ J hJ hJQ
  obtain ⟨sb⟩ := b.dYb
  obtain ⟨T,hT,hTs,hTc,_⟩ := sb.dHM Q hQ J hJ hJQ
  have eBX : T.space = Q '' B := by
    rw [hTs,inter_eq_left.mpr (b.aoY.trans hDQ)]
    exact inter_eq_left.mpr ((image_mono b.aoY).trans
      (hDJ.trans interior_subset))
  exact ⟨Q,J,P,T,hDQ,hQ,hJ,hJs.symm ▸ convex_closedBall _ _,hJQ,hDJ,
    hP,hPs,hPc,hlocal,hT,eBX,eBX.symm ▸
      (image_mono b.aoY).trans hDJ,hTc⟩
theorem adW.aaFD
    {X ι : Type*} [Qg X]
    {e : ι → Qa X V3} {D B R S : Set X}
    (b : adW e D B) (hR : Qd R) (he : j3 e R)
    (hDR : D ⊆ R) (s : oG e S) (hSR : S ⊆ interior R) :
    ∃ (Q : Qa X V3) (dQ : X ≃ₜ X)
      (G : SimplicialComplex ℝ V3),
      D ⊆ Q.source ∧
      (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
      EqOn dQ id (interior R)ᶜ ∧
      (∀ i j, (e i).symm.trans (dQ.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (dQ.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (oG e (dQ '' S)) ∧ dQ '' S ⊆ interior R ∧
      G.faces.Finite ∧ G.space = Q '' (dQ '' S ∩ B) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      (∀ v : G.vertices, (G.lJ.pZ.neighborSet v).ncard = 2) ∧
      ∀ w ∈ G.space, ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ C : Qa V3 ((ℝ × ℝ) × ℝ),
          w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧ C w = 0 ∧
          k7 C C.source ∧
          k7 C.symm C.target ∧
          (∀ x ∈ C.source, Q.symm x ∈ dQ '' S ↔ (C x).2 = 0) ∧
          ∀ x ∈ C.source, Q.symm x ∈ B ↔ (C x).1.1 = 0 := by
  classical
  obtain ⟨Q,J,P,T,hDQ,hQ,hJ,hcv,hJQ,hDJ,hP,hPs,hPc,hlocal,hT,hTs,hTJ,hTc⟩ :=
    b.aaOB hR he hDR s
  let C := J.aVZ J.space
  have hC : C.faces.Finite := J.a8i _ hJ
  have hne : (interior J.space).Nonempty := by
    have a90 : D.Nonempty := by
      let z : closedBall (0 : V3) 1 := ⟨0,mem_closedBall_self zero_le_one⟩
      exact ⟨b.parametrization z,(b.parametrization z).property⟩
    obtain ⟨x,hx⟩ := a90
    exact ⟨Q x,hDJ (mem_image_of_mem Q hx)⟩
  have hCs : C.space = frontier J.space := J.a8j
    (J.adC hJ).isClosed hcv hne rfl
  obtain ⟨P0,hP0,bgh⟩ := P.a2f C hP hC
  rw [hCs] at bgh
  have hPJ : P.space ⊆ J.space := hPs.subset.trans inter_subset_right
  have qVO : P0.space ⊆ P.space := bgh.subset.trans inter_subset_left
  have hd : Disjoint P0.space T.space := by
    apply disjoint_left.mpr
    intro x hx hxT
    exact (bgh.subset hx).2.2 (hTJ hxT)
  let Z := Q '' ((interior R)ᶜ ∩ Q.symm '' J.space)
  have ko : Qd (Q.symm '' J.space) :=
    (J.adC hJ).image_of_continuousOn (Q.symm.continuousOn.mono hJQ)
  have qVP : (interior R)ᶜ ∩ Q.symm '' J.space ⊆ Q.source := by
    rintro _ ⟨_,z,hz,rfl⟩
    exact Q.map_target (hJQ hz)
  have hZ : IsClosed Z := ((ko.inter_left isOpen_interior.isClosed_compl).image_of_continuousOn
    (Q.continuousOn.mono qVP)).isClosed
  have iJ : ∀ x : P.space, (x : V3) ∈ Z →
      (Subtype.val ⁻¹' P0.space : Set P.space) ∈ nhds x := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hx
    have hyS : y ∈ S := by
      have hh := (hlocal x (hPJ x.property)).mpr x.property
      rw [←hxy,Q.left_inv (qVP hy)] at hh
      exact hh
    exact False.elim (hy.1 (hSR hyS))
  obtain ⟨H,A,hA,hAs,hAc,hpos,crn,u6,axW,hHZ,hHU⟩ :=
    SimplicialComplex.aaoq (by simp)
      J P P0 T hJ hP hP0 hT hcv qVO hPJ bgh.symm.subset hZ iJ hPc
      (hd.mono_right T.vertices_subset_space)
      (fun t ht _ => by
        rw [(hd.mono_right (T.convexHull_subset_space ht)).inter_eq]
        exact finite_empty) (by norm_num : (0:ℝ)<1)
  obtain ⟨dQ,jU,hout,_,aaV,bYB,himage⟩ :=
    mDW e he.compatible Q hQ J hJ hJQ
      (qVO.trans hPJ) H S P.space hlocal
  have hfix : EqOn dQ id (interior R)ᶜ := by
    intro x hx
    by_cases hxW : x ∈ Q.symm '' J.space
    · obtain ⟨z,hz,rfl⟩ := hxW
      rw [jU z (hJQ hz)]
      have hzZ : z ∈ Z := ⟨Q.symm z,⟨hx,⟨z,hz,rfl⟩⟩,Q.right_inv (hJQ hz)⟩
      rw [hHZ 1 hzZ]
      rfl
    · exact hout hxW
  obtain ⟨G,hG,hGs,hGc⟩ :=
    SimplicialComplex.aaOD (by simp)
      A T hA hT hAc hTc (Z:=P0.space) ∅ (by simp)
      (fun x hx => False.elim (disjoint_left.mp hd hx.1 hx.2)) hpos
  have dbh : dQ '' S ⊆ interior R := by
    rintro _ ⟨x,hx,rfl⟩
    by_contra hn
    have hh : dQ x = x := dQ.injective (hfix hn)
    exact hn (hh.symm ▸ hSR hx)
  have hdegree (v : G.vertices) :
      (G.lJ.pZ.neighborSet v).ncard = 2 := by
    apply SimplicialComplex.aaOE
      A T G hA hT hG hAc hTc hGc hGs hd hpos
    · intro w hw
      exact s.qN7 Q hQ J P A hJ hJQ hP hPs
        H hAs hw.1 (hTJ hw.2)
    · intro w hw
      obtain ⟨sb⟩ := b.dYb
      have f7x : T.space = Q '' (B ∩ Q.source) ∩ J.space := by
        rw [inter_eq_left.mpr (b.aoY.trans hDQ),←hTs]
        exact (inter_eq_left.mpr (hTJ.trans interior_subset)).symm
      exact sb.f56 Q hQ J T hJ hJQ hT f7x hw.2 (hTJ hw.2)
  refine ⟨Q,dQ,G,hDQ,hQ,hfix,aaV,bYB,s.cDU dQ he.cover aaV,
    dbh,hG,?_,hGc,hdegree,?_⟩
  · rw [hGs,hTs]
    ext z
    constructor
    · rintro ⟨hzA,x,hxB,hxz⟩
      have hzJ : z ∈ J.space := interior_subset (hTJ (hTs.symm ▸ ⟨x,hxB,hxz⟩))
      refine ⟨x,⟨?_,hxB⟩,hxz⟩
      have hh := (himage z hzJ).mpr (hAs ▸ hzA)
      rw [←hxz,Q.left_inv (hDQ (b.aoY hxB))] at hh
      exact hh
    · rintro ⟨x,⟨hxS,hxB⟩,rfl⟩
      have hxJ := interior_subset (hDJ (mem_image_of_mem Q (b.aoY hxB)))
      refine ⟨?_,⟨x,hxB,rfl⟩⟩
      rw [hAs]
      apply (himage (Q x) hxJ).mp
      simpa only [Q.left_inv (hDQ (b.aoY hxB))] using hxS
  · intro w hw O hO hwO
    have gSO := hGs.subset hw
    have aaOF := s.qN7 Q hQ J P A hJ hJQ hP hPs
      H hAs gSO.1 (hTJ gSO.2)
    obtain ⟨sb⟩ := b.dYb
    have f7x : T.space = Q '' (B ∩ Q.source) ∩ J.space := by
      rw [inter_eq_left.mpr (b.aoY.trans hDQ),←hTs]
      exact (inter_eq_left.mpr (hTJ.trans interior_subset)).symm
    have mLu := sb.f56 Q hQ J T hJ hJQ hT f7x
      gSO.2 (hTJ gSO.2)
    obtain ⟨C,hwC,hCO,hCw,hC,hCi,hCA,hCT⟩ :=
      A.aaOG T hA hT hAc hTc hd hpos gSO
        aaOF mLu (hO.inter isOpen_interior) ⟨hwO,hTJ gSO.2⟩
    refine ⟨C,hwC,fun x hx => ⟨(hCO hx).1,hJQ (interior_subset (hCO hx).2)⟩,
      hCw,hC,hCi,?_,?_⟩
    · intro x hx
      exact ((himage x (interior_subset (hCO hx).2)).trans
        (Set.ext_iff.mp hAs x).symm).trans (hCA x hx)
    · intro x hx
      have hxQ := hJQ (interior_subset (hCO hx).2)
      have hmem : Q.symm x ∈ B ↔ x ∈ T.space := by
        rw [hTs]
        constructor
        · intro hh
          exact ⟨Q.symm x,hh,Q.right_inv hxQ⟩
        · rintro ⟨y,hy,hxy⟩
          rw [←hxy,Q.left_inv (hDQ (b.aoY hy))]
          exact hy
      exact hmem.trans (hCT x hx)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "CY" => sphere (0 : Fin 2 → ℝ) 1
theorem oG.aaDr
    {X α κ : Type*} [Qg X] [Fintype κ]
    {e : α → Qa X V3} {S : Set X}
    (s : oG e S)
    (L : Submodule ℤ (κ → ℝ)) [Qm L]
    {A qA W : Set P2} {f : P2 → X}
    (hA : c8 P2 A qA)
    (hf : Qi f A) (hfi : InjOn f A)
    (hWA : W ⊆ A) (hW : IsConnected W)
    (kS : f '' A ∩ S = f '' W)
    (q : C(X,(κ → ℝ) ⧸ L.toAddSubgroup))
    {End Z B : Set X} (F : C(End,(κ → ℝ) ⧸ L.toAddSubgroup))
    (hFi : Function.Injective F)
    (dgv : F.Homotopic (q.comp ⟨Subtype.val,continuous_subtype_val⟩))
    (hZE : Z ⊆ End) (hZS : Z ⊆ S ∪ f '' A)
    (H : (CY × unitInterval) ≃ₜ B) (hBE : B ⊆ End)
    (lP : ∀ y, (H (y,1) : X) ∈ Z)
    (v : C(CY,κ → ℝ)) (hvn : ∀ y, ‖v y‖ = (3/2 : ℝ))
    (hFB : ∀ z, F ⟨H z,hBE (H z).property⟩ =
      QuotientAddGroup.mk ((1 - (z.2 : ℝ)/2) • v z.1)) :
    ∃ J : C(Z,κ → ℝ), Function.Injective J ∧
      (∀ x : Z, QuotientAddGroup.mk (J x) = F ⟨x,hZE x.property⟩) ∧
      (∀ y, J ⟨H (y,1),lP y⟩ = (1/2 : ℝ) • v y) ∧
      ∀ y, ‖J ⟨H (y,1),lP y⟩‖ = (3/4 : ℝ) := by
  let : ConnectedSpace CY := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [←Module.finrank_eq_rank];simp) (0 : Fin 2 → ℝ) zero_le_one)
  let : Nonempty CY := (NormedSpace.sphere_nonempty.mpr zero_le_one :
    (sphere (0 : Fin 2 → ℝ) 1).Nonempty).to_subtype
  obtain ⟨J,hJi,hJ⟩ := s.aaIR L hA hf hfi hWA hW kS
    q F hFi dgv hZE hZS
  let FZ : C(Z,(κ → ℝ) ⧸ L.toAddSubgroup) :=
    F.comp ⟨Set.inclusion hZE,continuous_inclusion _⟩
  let c : C(CY,Z) := ⟨fun y => ⟨H (y,1),lP y⟩,
    (continuous_subtype_val.comp (H.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  let mKi : C(CY,κ → ℝ) := ⟨fun y => (1/2 : ℝ) • v y,by fun_prop⟩
  have hv (y : CY) : QuotientAddGroup.mk (mKi y) = FZ (c y) := by
    convert (hFB (y,1)).symm using 1 <;> norm_num [mKi,FZ,c]
  obtain ⟨K,hKi,hK,hKv⟩ := qR8 L FZ J hJi hJ c mKi hv
  refine ⟨K,hKi,hK,hKv,?_⟩
  intro y
  change ‖K (c y)‖ = _
  rw [hKv]
  change ‖(1/2 : ℝ) • v y‖ = _
  rw [norm_smul,Real.norm_eq_abs,hvn]
  norm_num
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aaDu
    {X Y : Type*} [Qb X] [CompactSpace X]
    [Qb Y] [T2Space Y]
    (F : C(X,Y)) (hi : Function.Injective F)
    {U : Set Y} (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hsub : closure U ⊆ range F) :
    ∃ O : Set X, IsOpen O ∧ Qd (closure O) ∧ IsSimplyConnected O ∧
      F '' O = U ∧ F '' closure O = closure U ∧
      F '' frontier O = frontier U ∧ ∀ x, x ∈ O ↔ F x ∈ U := by
  let O := F ⁻¹' U
  have ho : IsOpen O := hU.preimage F.continuous
  have himage : F '' O = U := image_preimage_eq_of_subset (subset_closure.trans hsub)
  have hemb := F.continuous.isClosedEmbedding hi
  have hcl : F '' closure O = closure U := by
    rw [←hemb.closure_image_eq,himage]
  let f : O → U := fun x => ⟨F x,x.property⟩
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,hxy⟩ := himage.symm.subset y.property
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  have hfemb : Topology.IsEmbedding f := by
    exact (hemb.isEmbedding.comp (.subtypeVal)).codRestrict U (fun x => x.property)
  let H : O ≃ₜ U := hfemb.toHomeomorphOfSurjective hfs
  let : SimplyConnectedSpace U := hsc
  refine ⟨O,ho,isClosed_closure.isCompact,H.toHomotopyEquiv.simplyConnectedSpace,
    himage,hcl,?_,fun _ => Iff.rfl⟩
  rw [ho.frontier_eq,hU.frontier_eq,Set.image_sdiff hi,himage,hcl]
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Circle" => sphere (0 : Plane) 1
theorem aaFd
    {Y : Type*} [AddCommGroup Y] [Qb Y] [T2Space Y]
    (p : Plane →+ Y) (hp : IsCoveringMap p)
    (gamma delta : C(Circle,Plane))
    (kN : Function.Injective gamma) (hdelta : Function.Injective delta)
    (hpi : InjOn p (range gamma ∪ range delta))
    {T W C0 C1 : Set Plane} (hT : IsPreconnected T)
    (kO : Disjoint (p '' (range gamma ∪ range delta)) (p '' T))
    (hg : range gamma = W ∪ C0) (hd : range delta = W ∪ C1)
    (hC0 : C0 ⊆ closure T) (hC1 : C1 ⊆ closure T)
    (cpc : (range gamma ∩ closure T).Nonempty)
    (cLV : (range delta ∩ closure T).Nonempty)
    (hdiff : range gamma ≠ range delta) :
    ∃ U : Set Plane, IsOpen U ∧ IsConnected U ∧ Qd (closure U) ∧
      IsSimplyConnected U ∧ interior (closure U) = U ∧
      (frontier U = range gamma ∨ frontier U = range delta) ∧
      InjOn p (closure U) ∧ Disjoint (p '' closure U) (p '' T) ∧
      IsOpen (p '' U) ∧ IsSimplyConnected (p '' U) ∧
      closure (p '' U) = p '' closure U ∧
      frontier (p '' U) = p '' frontier U := by
  have ctg : Disjoint T (range gamma) := by
    apply disjoint_left.mpr
    intro x hx hg
    exact disjoint_left.mp kO (mem_image_of_mem p (Or.inl hg)) (mem_image_of_mem p hx)
  have c0o : Disjoint T (range delta) := by
    apply disjoint_left.mpr
    intro x hx hd
    exact disjoint_left.mp kO (mem_image_of_mem p (Or.inr hd)) (mem_image_of_mem p hx)
  obtain ⟨U,hU,hUc,hK,hsc,hreg,cW,hdis⟩ :=
    aaFe kN hdelta hT ctg c0o
      hg hd hC0 hC1 hdiff
  have hfs : frontier U ⊆ range gamma ∪ range delta := by
    rcases cW with hh | hh
    · exact hh ▸ subset_union_left
    · exact hh ▸ subset_union_right
  let : ConnectedSpace Circle := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [←Module.finrank_eq_rank,finrank_euclideanSpace_fin];norm_num)
      (0 : Plane) zero_le_one)
  have hfc : IsConnected (frontier U) := by
    rcases cW with hh | hh
    · exact hh ▸ isConnected_range gamma.continuous
    · exact hh ▸ isConnected_range delta.continuous
  have hKi : InjOn p (closure U) := kcE
    p hU (hK.isBounded.subset subset_closure) hUc hfc (hpi.mono hfs)
  have hmark : (frontier U ∩ closure T).Nonempty := by
    rcases cW with hh | hh
    · exact hh ▸ cpc
    · exact hh ▸ cLV
  have aaFf := aaFg p hU hT hKi hdis
    (kO.mono_left (image_mono hfs)) hmark
  have hlocal := hp.isLocalHomeomorph
  have hopen : IsOpen (p '' U) := hlocal.isOpenMap _ hU
  have hcl : closure (p '' U) = p '' closure U :=
    (image_closure_of_isCompact hK hp.continuous.continuousOn).symm
  refine ⟨U,hU,hUc,hK,hsc,hreg,cW,hKi,aaFf,hopen,?_,hcl,?_⟩
  · let q : U → Y := fun x => p x
    have hq : IsLocalHomeomorph q :=
      hlocal.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have hqi : Function.Injective q := fun x y hh =>
      Subtype.ext (hKi (subset_closure x.property) (subset_closure y.property) hh)
    have hrange : range q = p '' U := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩; exact ⟨x,x.property,rfl⟩
      · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
    let H : U ≃ₜ (p '' U) :=
      (hq.isOpenEmbedding_of_injective hqi).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hrange)
    let : SimplyConnectedSpace U := hsc
    exact H.symm.toHomotopyEquiv.simplyConnectedSpace
  · rw [hopen.frontier_eq,hcl,←hKi.image_sdiff_subset subset_closure,←hU.frontier_eq]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aarM
    (P : Fin 2 → SimplicialComplex ℝ V3) (G : SimplicialComplex ℝ V3)
    (hG : G.faces.Finite) (hdim : ∀ s ∈ G.faces, s.card ≤ 2)
    (cGG : ∀ v : G.vertices, (G.lJ.pZ.neighborSet v).Nonempty)
    (hGs : G.space = (P 1).space ∩ (P 0).space)
    (C : G.lJ.pZ.ConnectedComponent)
    (p : Fin 2 → V3)
    (hd : c8 ℝ (C.toSimpleGraph.akK (fun v => (v.val : V3)))
      {p 0, p 1})
    (cW : C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
      intrinsicFrontier ℝ (P 0).space = {p 0, p 1})
    {W : Set V3} (hW : IsOpen W)
    (hdW : C.toSimpleGraph.akK (fun v => (v.val : V3)) ⊆ W)
    (hinterior : ∀ w ∈ G.space ∩ intrinsicInterior ℝ (P 0).space,
      ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ B : OpenPartialHomeomorph V3 C3,
          w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
          k7 B B.source ∧ k7 B.symm B.target ∧
          (∀ x ∈ B.source, x ∈ (P 1).space ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ (P 0).space ↔ (B x).1.1 = 0)
    (fq : ∀ w ∈ G.space ∩ intrinsicFrontier ℝ (P 0).space,
      ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ B : OpenPartialHomeomorph V3 V3,
          B ∈ jz V3 ∧ w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
          (∀ x ∈ B.source, x ∈ (P 1).space ↔ B x 1 = 0) ∧
          ∀ x ∈ B.source, x ∈ (P 0).space ↔ B x 0 = 0 ∧ 0 ≤ B x 2) :
    let d := C.toSimpleGraph.akK (fun v => (v.val : V3))
    ∃ (U : Set V3) (B : Fin 2 → OpenPartialHomeomorph V3 V3)
      (Q : ↥(d \ {p 0, p 1}) → OpenPartialHomeomorph V3 V3),
      IsOpen U ∧ d ⊆ U ∧ U ⊆ W ∧
      (∀ x ∈ U, x ∈ d ↔ x ∈ (P 0).space ∧ x ∈ (P 1).space) ∧
      (∀ i, B i ∈ jz V3) ∧
      (∀ i, p i ∈ (B i).source) ∧ (∀ i, (B i).source ⊆ U) ∧
      (∀ i, B i (p i) = 0) ∧
      (∀ i x, x ∈ (B i).source → (x ∈ (P 0).space ↔ B i x 0 = 0 ∧ 0 ≤ B i x 2)) ∧
      (∀ i x, x ∈ (B i).source → (x ∈ (P 1).space ↔ B i x 1 = 0)) ∧
      (∀ q, Q q ∈ jz V3) ∧
      (∀ q, (q : V3) ∈ (Q q).source) ∧ (∀ q, (Q q).source ⊆ U) ∧
      (∀ q, Q q q = 0) ∧
      ∀ q i x, x ∈ (Q q).source → (x ∈ (P i).space ↔ Q q x i.castSucc = 0) := by
  classical
  let d := C.toSimpleGraph.akK (fun v => (v.val : V3))
  have hdG : d ⊆ G.space := by
    rintro x ⟨v, w, hvw, hx⟩
    exact (G.fsP hdim cGG).subset
      ⟨v.val, w.val, hvw, hx⟩
  obtain ⟨U₀, hU₀, hdU₀, hGU₀⟩ := G.qOb hG hdim cGG C
  let U := U₀ ∩ W
  have hU : IsOpen U := hU₀.inter hW
  have hdU : d ⊆ U := fun x hx => ⟨hdU₀ hx, hdW hx⟩
  have aZ6 (x : V3) (hx : x ∈ U) : x ∈ d ↔ x ∈ (P 0).space ∧ x ∈ (P 1).space := by
    constructor
    · intro hxd
      exact ((hGs.subset (hdG hxd))).symm
    · intro hxP
      exact hGU₀.subset ⟨hGs.symm.subset hxP.symm, hx.1⟩
  have ah0 (i : Fin 2) : p i ∈ d ∩ intrinsicFrontier ℝ (P 0).space :=
    cW.symm.subset (by fin_cases i <;> simp)
  have hpd (i : Fin 2) : p i ∈ d := hd.1 (by fin_cases i <;> simp)
  have ao4 (i : Fin 2) : ∃ B : OpenPartialHomeomorph V3 V3,
      B ∈ jz V3 ∧ p i ∈ B.source ∧ B.source ⊆ U ∧ B (p i) = 0 ∧
      (∀ x ∈ B.source, x ∈ (P 1).space ↔ B x 1 = 0) ∧
      ∀ x ∈ B.source, x ∈ (P 0).space ↔ B x 0 = 0 ∧ 0 ≤ B x 2 :=
    fq (p i) ⟨hdG (hpd i), (ah0 i).2⟩ U hU (hdU (hpd i))
  choose B hB hpB hBU hBp cBq mEH using ao4
  have l7 (q : ↥(d \ {p 0, p 1})) :
      (q : V3) ∈ G.space ∩ intrinsicInterior ℝ (P 0).space := by
    refine ⟨hdG q.property.1, ?_⟩
    by_contra hnot
    apply q.property.2
    apply cW.subset
    refine ⟨q.property.1, ?_⟩
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    exact ⟨subset_intrinsicClosure (hGs.subset (hdG q.property.1)).2, hnot⟩
  have hinter (q : ↥(d \ {p 0, p 1})) :
      ∃ Q : OpenPartialHomeomorph V3 V3,
        Q ∈ jz V3 ∧ (q : V3) ∈ Q.source ∧ Q.source ⊆ U ∧ Q q = 0 ∧
        ∀ i x, x ∈ Q.source → (x ∈ (P i).space ↔ Q x i.castSucc = 0) := by
    obtain ⟨D, hqD, hDU, hDq, hD, hDi, fZe, aarP⟩ :=
      hinterior q (l7 q) U hU (hdU q.property.1)
    obtain ⟨Q, hQ, hqQ, hs, hQq, mD⟩ := qNs
      D hD hDi hqD hDq (fun i => (P i).space) aarP fZe
    exact ⟨Q, hQ, hqQ, hs.subset.trans hDU, hQq, mD⟩
  choose Q hQ hqQ hQU hQq mD using hinter
  exact ⟨U, B, Q, hU, hdU, inter_subset_right, aZ6,
    hB, hpB, hBU, hBp, mEH, cBq, hQ, hqQ, hQU, hQq, mD⟩
end PoincareMT.aY
end
section
open Set Geometry Module
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem aaun
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qj E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {s a : Finset E}
    (sS : oG e S) (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (has : a ⊆ s) (ha2 : a.card = 2)
    (h : apP e S K g a)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {y : X} (hy : y ∈ S ∩ (g '' convexHull ℝ (a : Set E))) :
    ∃ (U : Set V3) (L : Finset (AffineSubspace ℝ V3)),
      IsOpen U ∧ Q y ∈ U ∧
      (∀ B ∈ L, finrank ℝ B.direction ≤ 1) ∧
      ∀ x ∈ (Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' (s : Set E))) ∩ U,
        ∃ B ∈ L, x ∈ B := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp ha2
  obtain ⟨w, hw, rfl⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨has, by rw [Finset.card_pair hpq, hs3]⟩
  have hwp : w ≠ p := fun he => hw (he.symm ▸ Finset.mem_insert_self _ _)
  have hwq : w ≠ q := fun he => hw (he.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _))
  simp only [Finset.coe_insert, Finset.coe_singleton] at hmap hA ⊢
  have hy' : y ∈ S ∩ (g '' segment ℝ p q) := by
    simpa only [Finset.coe_pair, convexHull_pair] using hy
  obtain ⟨U, L, hU, hyU, _, hL, hcover⟩ :=
    h.aauo sS hgi hSV hpq hwp hwq
      hs hy' Q hQ A hmap hA
  exact ⟨U, L, hU, hyU, hL, hcover⟩
theorem mFc
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (Q : Qa X V3) (i : κ) {y : X}
    (hy : y ∈ S i) (hyQ : y ∈ Q.source) :
    ∃ U : Set V3, IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      ∀ x ∈ U, x ∈ Q '' ((⋃ j, S j) ∩ Q.source) ↔
        x ∈ Q '' (S i ∩ Q.source) := by
  obtain ⟨O, hO, iLV, hOi, _⟩ := eZ1 S sS hdis i
  refine ⟨Q.target ∩ Q.symm ⁻¹' O, Q.isOpen_inter_preimage_symm hO,
    ⟨Q.map_source hyQ, ?_⟩, inter_subset_left, ?_⟩
  · simpa only [mem_preimage, Q.left_inv hyQ] using iLV hy
  · intro x hx
    constructor
    · rintro ⟨z, ⟨hzS, hzQ⟩, hzx⟩
      have hzO : z ∈ O := by
        have h := hx.2
        change Q.symm x ∈ O at h
        rwa [← hzx, Q.left_inv hzQ] at h
      exact ⟨z, ⟨hOi.subset ⟨hzO, hzS⟩, hzQ⟩, hzx⟩
    · rintro ⟨z, ⟨hzS, hzQ⟩, hzx⟩
      exact ⟨z, ⟨mem_iUnion.mpr ⟨i, hzS⟩, hzQ⟩, hzx⟩
private theorem aaup
    {E X ι κ : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qj E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {K : SimplicialComplex ℝ E} {g : E → X} {s a : Finset E}
    (hs : s ∈ K.faces) (hs3 : s.card = 3) (has : a ⊆ s) (ha2 : a.card = 2)
    (h : ∀ i, apP e (S i) K g a)
    (hgi : InjOn g K.space) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {y : X} (hy : y ∈ (⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))) :
    ∃ (U : Set V3) (L : Finset (AffineSubspace ℝ V3)),
      IsOpen U ∧ Q y ∈ U ∧
      (∀ B ∈ L, finrank ℝ B.direction ≤ 1) ∧
      ∀ x ∈ (Q '' ((⋃ i, S i) ∩ Q.source) ∩ convexHull ℝ (A '' (s : Set E))) ∩ U,
        ∃ B ∈ L, x ∈ B := by
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hy.1
  have hyQ : y ∈ Q.source := by
    obtain ⟨z, hz, rfl⟩ := hy.2
    exact hmap (convexHull_mono has hz)
  obtain ⟨O, hO, hyO, _, hOi⟩ := mFc S sS hdis Q i hyi hyQ
  obtain ⟨U, L, hU, hyU, hL, hcover⟩ := aaun
    (sS i) hs hs3 has ha2 (h i) hgi (hSV.mono_left (subset_iUnion S i))
    Q hQ A hmap hA ⟨hyi, hy.2⟩
  refine ⟨U ∩ O, L, hU.inter hO, ⟨hyU, hyO⟩, hL, ?_⟩
  rintro x ⟨⟨hxS, hxt⟩, hxU, xQ⟩
  exact hcover x ⟨⟨(hOi x xQ).mp hxS, hxt⟩, hxU⟩
theorem aasZ
    {E X ι κ : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qj E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) (K : SimplicialComplex ℝ E) (g : E → X)
    (hgi : InjOn g K.space) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (alO : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i, ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      apP e (S i) K g a)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E))) :
    ∃ (t : Finset V3) (T J P : SimplicialComplex ℝ V3) (Z : Set V3),
      t = s.image A ∧ t.card = 3 ∧ T.faces.Finite ∧ t ∈ T.faces ∧
      T.space = convexHull ℝ (t : Set V3) ∧
      J.faces.Finite ∧ Convex ℝ J.space ∧ T.space ⊆ interior J.space ∧
      J.space ⊆ Q.target ∧ P.faces.Finite ∧
      P.space = Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space ∧
      (∀ a ∈ P.faces, a.card ≤ 3) ∧ Disjoint P.space T.vertices ∧
      (∀ a ∈ T.faces, a.card = 2 → (P.space ∩ convexHull ℝ (a : Set V3)).Finite) ∧
      Z = (⋃ a ∈ T.faces, ⋃ (_ : a.card = 2), convexHull ℝ (a : Set V3)) ∪
        frontier J.space ∧ IsClosed Z ∧ frontier J.space ⊆ Z ∧
      (∀ x ∈ P.space ∩ Z ∩ convexHull ℝ (t : Set V3),
        ∃ U : Set V3, IsOpen U ∧ x ∈ U ∧
          ∃ L : Finset (AffineSubspace ℝ V3),
            (∀ B ∈ L, finrank ℝ B.direction ≤ 1) ∧
            ∀ y ∈ P.space ∩ convexHull ℝ (t : Set V3) ∩ U, ∃ B ∈ L, y ∈ B) := by
  classical
  let K₀ : SimplicialComplex ℝ E :=
    { faces := {a | a ∈ K.faces ∧ a ⊆ s}
      indep := fun ha => K.indep ha.1
      isRelLowerSet_faces := by
        intro a ha
        exact ⟨K.nonempty_of_mem_faces ha.1, fun b hba hb =>
          ⟨K.down_closed ha.1 hba hb, hba.trans ha.2⟩⟩
      inter_subset_convexHull := fun ha hb => K.inter_subset_convexHull ha.1 hb.1 }
  have hK₀ : K₀.faces.Finite := s.powerset.finite_toSet.subset
    (fun _ ha => Finset.mem_powerset.mpr ha.2)
  have hs₀ : s ∈ K₀.faces := ⟨hs, Finset.Subset.rfl⟩
  have aw5 : K₀.space = convexHull ℝ (s : Set E) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := SimplicialComplex.mem_space_iff.mp hx
      exact convexHull_mono ha.2 hxa
    · exact K₀.convexHull_subset_space hs₀
  have hAi : InjOn A K₀.space := by
    intro x hx y hy hxy
    have hx' := aw5.subset hx
    have hy' := aw5.subset hy
    apply hgi (K.convexHull_subset_space hs hx') (K.convexHull_subset_space hs hy')
    exact Q.injOn (hmap hx') (hmap hy') ((hA hx').trans (hxy.trans (hA hy').symm))
  have hf : K₀.n9 A := K₀.wY A
  let T := hf.afc hAi
  let t := s.image A
  have hT : T.faces.Finite := hf.apx hAi hK₀
  have ht : t ∈ T.faces := (hf.aNm hAi (K₀.subset_space hs₀)).mpr hs₀
  have ht3 : t.card = 3 := (Finset.card_image_iff.mpr (hAi.mono (K₀.subset_space hs₀))).trans hs3
  have hTs : T.space = convexHull ℝ (t : Set V3) := by
    rw [hf.akX hAi, aw5]
    dsimp only [t]
    rw [Finset.coe_image]
    exact hf.image_convexHull hs₀
  have hTQ : T.space ⊆ Q.target := by
    rw [hf.akX hAi, aw5]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hA hx]
    exact Q.map_source (hmap hx)
  obtain ⟨J, hJ, hcv, hTJ, hJQ⟩ :=
    (T.adC hT).qPa
      (hTs.symm ▸ convex_convexHull ℝ (t : Set V3)) Q.open_target hTQ
  obtain ⟨P, hP, hPs, hPc, _, _⟩ :=
    f6k S sS hdis Q hQ J hJ hJQ
  have aar (a : Finset E) (ha : a ∈ K₀.faces) :
      Q '' ((⋃ i, S i) ∩ Q.source) ∩ convexHull ℝ (a.image A : Set V3) =
        Q '' ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))) := by
    have has : convexHull ℝ (a : Set E) ⊆ convexHull ℝ (s : Set E) := convexHull_mono ha.2
    rw [Finset.coe_image, ← hf.image_convexHull ha]
    ext x
    constructor
    · rintro ⟨⟨y, ⟨hyS, hyQ⟩, hyx⟩, u, hu, hux⟩
      have huy : g u = y := Q.injOn (hmap (has hu)) hyQ
        ((hA (has hu)).trans (hux.trans hyx.symm))
      exact ⟨y, ⟨hyS, u, hu, huy⟩, hyx⟩
    · rintro ⟨y, ⟨hyS, u, hu, huy⟩, hyx⟩
      exact ⟨⟨y, ⟨hyS, huy ▸ hmap (has hu)⟩, hyx⟩,
        u, hu, (hA (has hu)).symm.trans (by change Q (g u) = x; rw [huy, hyx])⟩
  have hPv : Disjoint P.space T.vertices := by
    apply disjoint_left.mpr
    intro x hxP hxT
    rw [hf.aTS hAi] at hxT
    obtain ⟨v, hv, rfl⟩ := hxT
    have hvK : v ∈ K.vertices := hv.1
    have f4l : v ∈ convexHull ℝ (s : Set E) :=
      aw5.subset (K₀.vertices_subset_space hv)
    obtain ⟨y, ⟨hyS, hyQ⟩, hyA⟩ := (hPs.subset hxP).1
    have iNw : y = g v := Q.injOn hyQ (hmap f4l)
      (hyA.trans (hA f4l).symm)
    exact disjoint_left.mp hSV (iNw ▸ hyS) (mem_image_of_mem g hvK)
  have mFW (a : Finset V3) (ha : a ∈ T.faces) (ha2 : a.card = 2) :
      (P.space ∩ convexHull ℝ (a : Set V3)).Finite := by
    rw [hf.aq0 hAi] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have hb2 : b.card = 2 := by
      rwa [Finset.card_image_iff.mpr (hAi.mono (K₀.subset_space hb))] at ha2
    apply ((alO b hb.1 hb.2 hb2).image Q).subset
    intro x hx
    exact (aar b hb).subset ⟨(hPs.subset hx.1).1, hx.2⟩
  let B : Set V3 := ⋃ a ∈ T.faces, ⋃ (_ : a.card = 2), convexHull ℝ (a : Set V3)
  have hBc : IsClosed B := by
    apply hT.isClosed_biUnion
    intro a _
    exact isClosed_iUnion_of_finite (fun _ => (a.finite_toSet.isCompact_convexHull ℝ).isClosed)
  let Z := B ∪ frontier J.space
  refine ⟨t, T, J, P, Z, rfl, ht3, hT, ht, hTs, hJ, hcv, hTJ, hJQ,
    hP, hPs, hPc, hPv, mFW, rfl, hBc.union isClosed_frontier, subset_union_right, ?_⟩
  rintro x ⟨⟨hxP, hxZ⟩, hxt⟩
  have hxB : x ∈ B := hxZ.resolve_right (fun ag8 => ag8.2 (hTJ (hTs.symm.subset hxt)))
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hxB
  obtain ⟨ha2, hxa⟩ := mem_iUnion.mp hxa
  rw [hf.aq0 hAi] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have hb2 : b.card = 2 := by
    rwa [Finset.card_image_iff.mpr (hAi.mono (K₀.subset_space hb))] at ha2
  obtain ⟨y, hy, hyx⟩ := (aar b hb).subset ⟨(hPs.subset hxP).1, hxa⟩
  obtain ⟨U, L, hU, hyU, hL, hcover⟩ := aaup
    S sS hdis hs hs3 hb.2 hb2 (fun i => k9 i b hb.1 hb.2 hb2) hgi hSV Q hQ A hmap hA hy
  refine ⟨U, hU, hyx ▸ hyU, L, hL, ?_⟩
  rintro z ⟨⟨hzP, hzt⟩, hzU⟩
  apply hcover z ⟨⟨(hPs.subset hzP).1, ?_⟩, hzU⟩
  simpa only [t, Finset.coe_image] using hzt
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
variable {ι : Type*} {e : ι → Qa X V3} {j : V2 → X}
  (P : uY e R j) {a : ℝ}
theorem acgZ (ha : 0 < a)
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t)) :
    frontier R ∩ P.acw =
      aFE '' (Q ×ˢ Ioo (-(a / 2)) (a / 2)) := by
  rw [P.rnY]
  have hI : Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ I :=
    fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z.1, a * z.2), ⟨hz.1, ?_, ?_⟩, (hmark _ hz.1 _ (hI hz.2)).symm⟩
    · nlinarith [mul_lt_mul_of_pos_left hz.2.1 ha]
    · nlinarith [mul_lt_mul_of_pos_left hz.2.2 ha]
  · rintro ⟨z, hz, rfl⟩
    have ht : z.2 / a ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
      constructor
      · apply (lt_div_iff₀ ha).mpr
        linarith [hz.2.1]
      · apply (div_lt_iff₀ ha).mpr
        linarith [hz.2.2]
    refine ⟨(z.1, z.2 / a), ⟨hz.1, ht⟩, ?_⟩
    rw [hmark _ hz.1 _ (hI ht), mul_div_cancel₀ _ ha.ne']
theorem rwk
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t)) :
    (∀ z ∈ Q, P.map (z, (1 / 2 : ℝ)) =
      aFE (z, a / 2)) ∧
    (∀ z ∈ Q, P.map (z, -(1 / 2 : ℝ)) =
      aFE (z, p - a / 2)) := by
  constructor
  · intro z hz
    simpa only [mul_one_div] using hmark z hz (1 / 2) (by norm_num)
  · intro z hz
    rw [acg0]
    simpa only [mul_neg, mul_one_div] using hmark z hz (-(1 / 2)) (by norm_num)
theorem rwl (ha : 0 < a) (acg1 : a ≤ 1 / 2)
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t)) :
    aFE '' (Q ×ˢ Icc (a / 2) (p - a / 2)) =
      frontier R \ P.acw := by
  rw [nc7 (by linarith : 0 < a / 2)
    (by norm_num at acg1 ⊢; linarith : a / 2 < p / 2)]
  rw [← P.acgZ ha hmark]
  ext y
  simp only [mem_sdiff, mem_inter_iff]
  tauto
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
variable {E X ι : Type*} [Qc E] [Qe ℝ E]
  [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem ab09 (P : uY e R j)
    (cW : frontier P.vY = (frontier R \ P.acw) ∪ P.agy)
    (sph : oG e (frontier P.vY))
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ frontier P.vY) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (lU : MapsTo c (L.space ×ˢ I) P.vY)
    (hbase : ∀ z : L.space, c ((z : E), 0) = HB z)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {Db : Set X}
    (b : adW e Db (c '' (L.space ×ˢ {ε}))) (ejI : Db ⊆ R)
    (cxk : c '' (L.space ×ˢ {ε}) ⊆ interior P.vY) :
    Db ⊆ P.vY \ (c '' (L.space ×ˢ Ico 0 ε)) := by
  have hinj : InjOn c (L.space ×ˢ I) := by
    intro z hz w hw heq
    have h : (⟨z, hz⟩ : (L.space ×ˢ I : Set (E × ℝ))) = ⟨w, hw⟩ := hi.injective heq
    exact congrArg Subtype.val h
  obtain ⟨_, _, _, _, oW, hBU⟩ := nbC
    (L.adC hL) HB c hc.continuousOn hinj lU hbase hε hε1
  have bQU : IsConnected L.space := isConnected_iff_connectedSpace.mpr
    (HB.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp sph.isConnected))
  have dhF : IsConnected (c '' (L.space ×ˢ Ico 0 ε)) := by
    apply (bQU.prod (isConnected_Ico hε)).image c
    apply hc.continuousOn.mono
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.le.trans hε1⟩
  have kO : Disjoint (c '' (L.space ×ˢ Ico 0 ε)) (frontier Db) := by
    rw [b.frontier_eq, ← oW]
    exact disjoint_left.mpr (fun _ hxU hx => hx.2 hxU)
  have hDbK := P.rqv b ejI cxk
  have ab9Y : Db ⊆ interior R :=
    b.subset_interior ejI (cxk.trans (interior_mono (show P.vY ⊆ R from
      sdiff_subset)))
  obtain ⟨x, aLX, hxR⟩ := P.rts.2
  have hxK : x ∈ frontier P.vY := by
    rw [cW]
    exact Or.inr aLX
  have hxU := hBU hxK
  have hxB : x ∉ Db := fun h => hxR.2 (ab9Y h)
  intro y hyB
  refine ⟨hDbK hyB, ?_⟩
  intro hyU
  exact hxB ((dhF.isPreconnected.e1s kO hxU hyU).mpr hyB)
end PoincareMT.aY.uY
end
section
open Set Metric Geometry wZ
open PoincareMT.aY.dO
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 1 (1 / 8 : ℝ)
theorem cc0.ab2j
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R : Set X}
    (M : cc0 e R)
    {T : Set (M.vertices → ℝ × V3)} (c : Ann ≃ₜ T) (hc : c.f8)
    (hT : T ⊆ M.boundary.space)
    (j : V2 → (M.vertices → ℝ × V3)) (hj : fF j D2)
    (hi : InjOn j D2) (hjK : MapsTo j D2 M.complex.space)
    (rim : C(Q2, T)) (hjb : ∀ x : Q2, j x = (rim x : M.vertices → ℝ × V3))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map rim.continuous)) ≠ 1)
    (ahb : ∀ x : Q2, depth 1 (c.symm (rim x)) ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8 : ℝ)) :
    ∃ D : Set (M.vertices → ℝ × V3),
      c8 V2 D
        (b7U c (frontier (_root_.dO.aeD 1 0))) ∧
      D ⊆ M.complex.space ∧ D ∩ M.boundary.space =
        b7U c (frontier (_root_.dO.aeD 1 0)) := by
  obtain ⟨n, P, hP, hPi, _, aeF, hinner, o9⟩ :=
    ab2k c hc j hj hi rim hjb anv ahb
  obtain ⟨a₀, a₁, ha₀, ha₁, hA₀, hA₁, ehv, ehw, ehx, ehy⟩ :=
    q1z P hP hPi
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : 4 * (1 / 8 : ℝ) < 1)
      hinner o9
  have hB : c8 P2 (j '' D2) (b7U c (P.boundary ℝ)) := by
    rw [aeF]
    exact ((arl (ι := Fin 2)).image hj hi).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨b₀, hb₀, _, _, iSd⟩ := kiF c hc hA₀ a₀ ha₀
  obtain ⟨b₁, hb₁, _, _, iSe⟩ := kiF c hc hA₁ a₁ ha₁
  obtain ⟨D, hD, hDK, cW⟩ := M.mSI
    hB (image_subset_iff.mpr hjK) b₀ b₁ hb₀ hb₁
    ((kiE c _).trans hT)
    ((kiE c _).trans hT)
    ((iSd 1).trans (congrArg (b7U c) ehv))
    ((iSe 1).trans (congrArg (b7U c) ehw))
    ((iSd (-1)).trans (congrArg (b7U c) ehx))
    ((iSe (-1)).trans (congrArg (b7U c) ehy))
  exact ⟨D, hD.blH (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm, hDK, cW⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem m3Q
    (p : (T.marked 2).vertices) {s t : Finset (T.index → ℝ × V3)}
    (hps : (p : T.index → ℝ × V3) ∈ s) (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 2) (ht : t ∈ (T.marked 2).faces) (htcard : t.card = 3)
    (hst : s ⊆ t) :
    ∃ u ∈ T.ambient.faces, ∃ v ∈ T.ambient.faces,
      t ⊆ u ∧ t ⊆ v ∧ u.card = 4 ∧ v.card = 4 ∧
      u.centroid ℝ id ∈ T.ak6 s ∧
      v.centroid ℝ id ∈ T.ak6 s ∧
      T.height p (u.centroid ℝ id) < 0 ∧ 0 < T.height p (v.centroid ℝ id) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let ell : C3 →ₗ[ℝ] ℝ :=
    T.weight (T.aS5 p) • LinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have h := congrArg (fun m : C3 →ₗ[ℝ] ℝ => m ((0, 0), 1)) he
    apply T.fyh (T.aS5 p)
    change T.weight (T.aS5 p) * 1 = 0 at h
    simpa only [mul_one] using h
  have bcP : t ∈ (T.ambient.jZ p).faces := by
    refine ⟨T.arG 2 ht, ?_⟩
    simpa only [Finset.insert_eq_of_mem (hst hps)] using (T.arG 2 ht)
  have hzero : ∀ x ∈ t, ell (T.chart (T.aS5 p) (T.inverse x)) = 0 := by
    intro x hx
    change T.height p x = 0
    have hxD := (T.marked 2).subset_space ht hx
    exact (T.height_eq_zero_iff p ((T.ambient.jZ p).subset_space bcP hx)
      (T.fyk hxD)).mpr hxD
  obtain ⟨u, hu, v, hv, htu, htv, huc, hvc, huQ, hvQ, hun, hvp⟩ :=
    T.gbu p hps hs hscard (T.arG 2 ht) htcard hst
      ell.toAffineMap hell hzero
  have wD {w : Finset (T.index → ℝ × V3)}
      (hw : w ∈ T.ambient.faces) (htw : t ⊆ w) :
      w.centroid ℝ id ∈ (T.marked 0).space :=
    (T.marked 0).convexHull_subset_space
      (T.kpF ht htcard hw htw)
      (w.centroid_mem_convexHull (T.ambient.nonempty_of_mem_faces hw))
  exact ⟨u, hu, v, hv, htu, htv, huc, hvc,
    Or.inl ⟨huQ, wD hu htu⟩, Or.inl ⟨hvQ, wD hv htv⟩, hun, hvp⟩
end PoincareMT.aY.aoJ
end
section
open Set
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
noncomputable def bda (h : C(X0, X0)) : C(H0, H0) :=
  ⟨fun x => afz (h (afz.symm x)),
    afz.continuous.comp
      (h.continuous.comp afz.symm.continuous)⟩
theorem bRj (h : C(X0, X0)) :
    q5 (bda h) = h := by
  apply ContinuousMap.ext
  intro x
  change afz.symm (afz
    (h (afz.symm (afz x)))) = h x
  rw [afz.symm_apply_apply,
    afz.symm_apply_apply]
theorem dKb (h : C(X0, X0)) :
    acD (Fin 0) (Fin 3) L0 (bda h) =
      bNH h := by
  rw [← i0C, bRj]
noncomputable def cdv (phi : C(H0, H0))
    (G : C(unitInterval × X0, X0))
    (hzero : ∀ y : X0, G (0, y) = q5 phi y) :
    phi.HomotopyRel
      (bda ⟨fun y => G (1, y),
        G.continuous.comp (continuous_const.prodMk continuous_id)⟩) B0 where
  toFun z := afz (G (z.1, afz.symm z.2))
  continuous_toFun := afz.continuous.comp
    (G.continuous.comp (continuous_fst.prodMk
      (afz.symm.continuous.comp continuous_snd)))
  map_zero_left x := by
    change afz (G (0, afz.symm x)) = phi x
    rw [hzero]
    change afz (afz.symm
      (phi (afz (afz.symm x)))) = phi x
    rw [afz.apply_symm_apply,
      afz.apply_symm_apply]
  map_one_left _ := rfl
  prop' := by
    intro _ x hx
    rw [acas] at hx
    exact False.elim hx
theorem acat (phi : C(H0, H0))
    (G : C(unitInterval × X0, X0))
    (hzero : ∀ y : X0, G (0, y) = q5 phi y)
    (t : unitInterval) (x : H0) :
    cdv phi G hzero (t, x) =
      afz (G (t, afz.symm x)) := rfl
theorem abZ7 (phi : C(H0, H0))
    (G : C(unitInterval × X0, X0))
    (hzero : ∀ y : X0, G (0, y) = q5 phi y)
    {U : Set X0}
    (nT : ∀ (t : unitInterval) (y : X0), y ∉ U →
      G (t, y) = q5 phi y)
    (t : unitInterval) (x : H0) (hx : x ∉ afz '' U) :
    cdv phi G hzero (t, x) = phi x := by
  have hy : afz.symm x ∉ U := by
    intro hy
    exact hx ⟨afz.symm x, hy,
      afz.apply_symm_apply x⟩
  rw [acat, nT t _ hy]
  change afz (afz.symm
    (phi (afz (afz.symm x)))) = phi x
  rw [afz.apply_symm_apply,
    afz.apply_symm_apply]
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab8J
    (phi : C(H0, H0)) (R : Set X0) (theta : C0)
    (hcover : IsCoveringMap (bnJ phi (frontier R) theta))
    (x : ↥(frontier R ∩ wM phi ⁻¹' {theta})) :
    Nontrivial (Qk
      (frontier R ∩ wM phi ⁻¹' {theta} : Set X0) x) := by
  let S := frontier R ∩ wM phi ⁻¹' {theta}
  have hS : IsClosed S := isClosed_frontier.inter
    (isClosed_singleton.preimage (wM phi).continuous)
  let : CompactSpace S := isCompact_iff_compactSpace.mp
    (a09.of_isClosed_subset hS (subset_univ _))
  let : Infinite (Qk C0 (bnJ phi (frontier R) theta x)) :=
    (acr.gcR p (by norm_num) _).toEquiv.infinite_iff.mpr
      inferInstance
  exact hcover.ab8K x
theorem ab8L
    (phi : C(H0, H0)) {R : Set X0} (hR : IsClosed R) (theta : C0)
    (hcover : IsCoveringMap (bnJ phi (frontier R) theta)) :
    let hsub : frontier R ∩ wM phi ⁻¹' {theta} ⊆
        R ∩ wM phi ⁻¹' {theta} :=
      inter_subset_inter_left _ hR.frontier_subset
    ∀ x : ↥(frontier R ∩ wM phi ⁻¹' {theta}),
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hsub) x) ∧
      Nontrivial (FundamentalGroup (R ∩ wM phi ⁻¹' {theta} : Set X0)
        (Set.inclusion hsub x)) := by
  intro hsub x
  have hinj : Function.Injective (FundamentalGroup.map
      ((bnJ phi R theta).comp (ContinuousMap.inclusion hsub)) x) :=
    hcover.injective_path_homotopic_map x x
  rw [FundamentalGroup.map_comp] at hinj
  have hi : Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hsub) x) :=
    Function.Injective.of_comp hinj
  let : Nontrivial (FundamentalGroup
      (frontier R ∩ wM phi ⁻¹' {theta} : Set X0) x) :=
    ab8J phi R theta hcover x
  exact ⟨hi, hi.nontrivial⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
local notation "C" => dO.axd
theorem nbv
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {j : (ℝ × ℝ) → X0} (hj : e5 e j Ann)
    {theta : C0} {alpha beta : ℝ}
    (zW : ∀ z : Circle,
      (Q0 (q5 phi (j (dO.ab3 false z)))).1.2 = theta)
    (jG : ∀ z : Circle,
      (Q0 (q5 phi (j (dO.ab3 false z)))).2 =
        (alpha : C0))
    (D : Ann ≃ₜ Ann) (hD : D.f8) :
    ∃ q : (ℝ × ℝ) → X0, e5 d q Ann ∧
      ∀ x : Ann, q x = (Q0).symm
        (((Q0 (q5 phi
          (j (dO.ab3 false ((C).symm (D x)).2)))).1.1, theta),
          (((beta - alpha) * (((C).symm (D x)).1 : ℝ) + alpha : ℝ) : C0)) := by
  classical
  let rE := rectangle (4 * (8 : ℝ)) 1
  obtain ⟨K, hK, hKs, _⟩ := cpr
    (L := 8) (d := 1) (by norm_num) (by norm_num)
  let lower : (ℝ × ℝ) →ᴬ[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap.prod
      (ContinuousAffineMap.const ℝ (ℝ × ℝ) (-1))
  have mYX : fF lower rE :=
    ⟨K, hK, hKs, K.wY lower⟩
  let rim : (ℝ × ℝ) → ℝ × ℝ := fun z =>
    dO.ab3 false (z.1 : Circle)
  have lW : fF rim rE := by
    have h := (cpr
      (L := 8) (d := 1) (by norm_num) (by norm_num)).comp mYX (by
        intro z hz
        exact ⟨hz.1, by change -1 ≤ -1 ∧ (-1 : ℝ) ≤ 1; norm_num⟩)
    apply h.congr
    intro z hz
    exact (bBr (L := 8) (t := -1) (s := z.1)
      (by norm_num) (by norm_num) hz.1).symm
  have bw5 : fF rim K.space := by simpa only [hKs] using lW
  have blP := hj.afH K hK bw5
    (fun z _ => (dO.ab3 false (z.1 : Circle)).property)
  have hY := jw.cWY K hK blP
  let w : (ℝ × ℝ) →ᴬ[ℝ] ℝ := ((beta - alpha) / 2) •
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (ℝ × ℝ) 1)
  let Y : (ℝ × ℝ) → X0 := fun z =>
    q5 phi (j (rim z))
  let strip : (ℝ × ℝ) → X0 := fun z => bzv (w z, Y z)
  have aa9 : e5 d strip rE := by
    have hw : fF w K.space :=
      ⟨K, hK, rfl, K.wY w⟩
    change e5 d
      (fun z => bzv (w z, Y z)) (rectangle (4 * (8 : ℝ)) 1)
    simpa only [Y, rim, Function.comp_def, hKs] using
      hd.m9q hY hw
  let a : Circle × Icc (-1 : ℝ) 1 → X0 := fun z =>
    (Q0).symm
      (((Q0 (q5 phi (j (dO.ab3 false z.1)))).1.1,
        theta), (((beta - alpha) * ((z.2 : ℝ) + 1) / 2 + alpha : ℝ) : C0))
  have ha (s : ℝ) (_hs : s ∈ Icc 0 (4 * (8 : ℝ))) (u : Icc (-1 : ℝ) 1) :
      a ((s : Circle), u) = strip (s, u) := by
    apply (Q0).injective
    rw [Homeomorph.apply_symm_apply]
    rw [fyi]
    apply Prod.ext
    · exact Prod.ext rfl (zW (s : Circle)).symm
    · change (((beta - alpha) * ((u : ℝ) + 1) / 2 + alpha : ℝ) : C0) =
        (Q0 (Y (s, u))).2 + ((w (s, u) : ℝ) : C0)
      rw [show (Q0 (Y (s, u))).2 = (alpha : C0) from jG (s : Circle)]
      rw [← AddCircle.coe_add]
      congr 1
      change (beta - alpha) * ((u : ℝ) + 1) / 2 + alpha =
        alpha + (beta - alpha) / 2 * ((u : ℝ) + 1)
      ring
  obtain ⟨E, q₀, hE, hq₀, hqE, _, _⟩ :=
    _root_.dO.gah jw.ciT.compatible
      (by norm_num : (0 : ℝ) < 1) (by norm_num : 4 * (1 : ℝ) < 8) strip aa9 a ha
  have hqC (y : unitInterval × Circle) : q₀ ((C) y) =
      (Q0).symm
        (((Q0 (q5 phi (j (dO.ab3 false y.2)))).1.1,
          theta), (((beta - alpha) * (y.1 : ℝ) + alpha : ℝ) : C0)) := by
    let u : Icc (-1 : ℝ) 1 := ⟨2 * (y.1 : ℝ) - 1, by
      constructor <;> linarith [y.1.property.1, y.1.property.2]⟩
    have hpoint : (C) y = E (y.2, u) := by
      apply Subtype.ext
      rw [hE, dO.cWT]
      rfl
    rw [hpoint, hqE]
    dsimp only [a]
    congr 2
    change (((beta - alpha) * ((2 * (y.1 : ℝ) - 1) + 1) / 2 + alpha : ℝ) : C0) = _
    congr 1
    ring
  obtain ⟨fD, hfD, kqn⟩ := hD
  obtain ⟨J, hJ, hJs⟩ := _root_.dO.c4T
    (by norm_num : (0 : ℝ) < 1) (by norm_num : 4 * (1 : ℝ) < 8)
  have hmap : MapsTo fD J.space Ann := by
    intro x hx
    rw [← kqn ⟨x, hJs.subset hx⟩]
    exact (D ⟨x, hJs.subset hx⟩).property
  have hcomp := hq₀.afH J hJ
    (show fF fD J.space from hJs ▸ hfD) hmap
  refine ⟨q₀ ∘ fD, hJs ▸ hcomp, ?_⟩
  intro x
  rw [Function.comp_apply, ← kqn x]
  have h := hqC ((C).symm (D x))
  rwa [Homeomorph.apply_symm_apply] at h
theorem ab9b
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {j : (ℝ × ℝ) → X0} (hj : e5 e j Ann)
    {theta : C0} {alpha beta : ℝ} (reverse : Bool)
    (zW : ∀ z : Circle,
      (Q0 (q5 phi (j (dO.ab3 false z)))).1.2 = theta)
    (jG : ∀ z : Circle,
      (Q0 (q5 phi (j (dO.ab3 false z)))).2 =
        ((if reverse then beta else alpha : ℝ) : C0))
    (D : Ann ≃ₜ Ann) (hD : D.f8) :
    ∃ q : (ℝ × ℝ) → X0, e5 d q Ann ∧
      ∀ x : Ann, q x = (Q0).symm
        (((Q0 (q5 phi
          (j (dO.ab3 false ((C).symm (D x)).2)))).1.1, theta),
          (((beta - alpha) *
            (if reverse then 1 - (((C).symm (D x)).1 : ℝ)
              else (((C).symm (D x)).1 : ℝ)) + alpha : ℝ) : C0)) := by
  cases reverse
  · exact nbv hd jw hj zW jG D hD
  · obtain ⟨q, hq, abR⟩ := nbv
      (alpha := beta) (beta := alpha) hd jw hj zW jG D hD
    refine ⟨q, hq, fun x => (abR x).trans ?_⟩
    congr 2
    change (((alpha - beta) * (((C).symm (D x)).1 : ℝ) + beta : ℝ) : C0) =
      (((beta - alpha) * (1 - (((C).symm (D x)).1 : ℝ)) + alpha : ℝ) : C0)
    congr 1
    ring
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
local notation "I" => Icc (0 : ℝ) 1
theorem ab8U
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {j : (ℝ × ℝ) → X0} (hj : e5 e j Ann)
    {theta : C0} {alpha : ℝ}
    (zW : ∀ z : Ann, (Q0 (q5 phi (j z))).1.2 = theta)
    (jG : ∀ z : Circle,
      (Q0 (q5 phi (j (dO.ab3 false z)))).2 =
        (alpha : C0))
    (hcover : IsCoveringMap (fun z : Circle =>
      (Q0 (q5 phi (j (dO.ab3 false z)))).1.1))
    (cdu : Circle ≃ₜ Circle)
    (hhom : (ContinuousMap.id Circle).Homotopy (cdu : C(Circle, Circle)))
    (hlift : ∀ z : Circle,
      (Q0 (q5 phi (j (dO.ab3 false (cdu z))))).1.1 =
        (Q0 (q5 phi (j (dO.ab3 true z)))).1.1) :
    ∃ A : Ann ≃ₜ Ann, A.f8 ∧
      (∀ z : Circle, A (dO.ab3 false z) = dO.ab3 false z) ∧
      (∀ z : Circle, A (dO.ab3 true z) = dO.ab3 true (cdu z)) := by
  let q : Bool → Circle ≃ₜ Circle := fun b => if b then cdu else Homeomorph.refl Circle
  have hq : ∀ b, fF (fun s : ℝ =>
      aen 8 (by norm_num) (q b ((32 * s : ℝ) : Circle), if b then 1 else -1)) I := by
    intro b
    cases b
    · simpa [q, dO.ab3] using dO.fyv false
    · have h := ab8V hd jw hj
        zW jG hcover cdu hlift true
      simpa [q] using h
  have hqhom : (⟨q false, (q false).continuous⟩ : C(Circle, Circle)).Homotopy
      ⟨q true, (q true).continuous⟩ := by
    convert hhom using 1 <;> ext z <;> rfl
  obtain ⟨A, hA, eAw⟩ := dO.kiW q hqhom hq
  refine ⟨A, hA, ?_, ?_⟩
  · simpa [q] using eAw false
  · simpa [q] using eAw true
end PoincareMT.aY
end
section
namespace PoincareMT.aY
noncomputable def cW0 {X : Type*} [Qb X] {x : X}
    (alpha : Path x x) : ℕ → Path x x
  | 0 => Path.refl x
  | n + 1 => alpha.trans (cW0 alpha n)
theorem rs0 {X : Type*} [TopologicalSpace X] {x : X}
    (alpha : Path x x) (n : ℕ) :
    let a : FundamentalGroup X x := Path.Homotopic.Quotient.mk alpha
    a ^ n = Path.Homotopic.Quotient.mk (cW0 alpha n) := by
  dsimp only
  induction n with
  | zero => rfl
  | succ n hn =>
    rw [cW0, Path.Homotopic.Quotient.mk_trans, pow_succ, hn]
    rfl
theorem rq7
    {E₀ E₁ R : Type*} [Qb E₀] [Qb E₁]
    [Qb R]
    (i₀ : C(E₀, R)) (i₁ : C(E₁, R)) (x₀ : E₀) (x₁ : E₁)
    (k : Path (i₀ x₀) (i₁ x₁))
    (hc : (FundamentalGroup.map i₀ x₀).range.Commensurable
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath k.symm).toMonoidHom).comp
        (FundamentalGroup.map i₁ x₁)).range)
    (alpha : Path x₀ x₀) :
    ∃ n : ℕ, 0 < n ∧ ∃ beta : Path x₁ x₁,
      ((cW0 alpha n).map i₀.continuous).Homotopic
        (k.trans ((beta.map i₁.continuous).trans k.symm)) := by
  let a : Qk E₀ x₀ := Path.Homotopic.Quotient.mk alpha
  let f := FundamentalGroup.map i₀ x₀
  let g := ((FundamentalGroup.fundamentalGroupMulEquivOfPath k.symm).toMonoidHom).comp
    (FundamentalGroup.map i₁ x₁)
  obtain ⟨n, hn, _, cv9⟩ :=
    Subgroup.exists_pow_mem_of_relIndex_ne_zero hc.2 (show f a ∈ f.range from ⟨a, rfl⟩)
  obtain ⟨b, hb⟩ := cv9.1
  obtain ⟨beta, aam⟩ := Path.Homotopic.Quotient.mk_surjective b
  refine ⟨n, hn, beta, Path.Homotopic.Quotient.exact ?_⟩
  have alR : f (a ^ n) = g (Path.Homotopic.Quotient.mk beta) := by
    rw [aam, map_pow]
    exact hb.symm
  rw [Path.Homotopic.Quotient.mk_map, ← rs0]
  change f (a ^ n) = _
  rw [alR, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_symm]
  change (Path.Homotopic.Quotient.mk k.symm.symm).trans
    ((Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk beta) i₁).trans
      (Path.Homotopic.Quotient.mk k.symm)) = _
  rw [Path.symm_symm, Path.Homotopic.Quotient.mk_symm]
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
theorem ab7u
    {X ι : Type*} [Qb X] [T2Space X] [CompactSpace X]
    (e : ι → Qa X V3)
    {R : Set X} (heR : j3 e R)
    {j : (ℝ × ℝ) → X} (hj : e5 e j Ann)
    (hji : Topology.IsEmbedding (fun x : Ann => j x))
    (lW : ∀ x : Ann,
      depth 8 (x : ℝ × ℝ) = -1 ∨ depth 8 (x : ℝ × ℝ) = 1 ↔ j x ∈ frontier R)
    (w : (ℝ × ℝ) → V3) (hw : fF w Ann)
    (hw1 : ∀ x ∈ Ann, w x 1 = 0)
    (ara : ∀ x : Ann,
      depth 8 (x : ℝ × ℝ) = -1 ∨ depth 8 (x : ℝ × ℝ) = 1 → w x = 0)
    (U : Set X) (hU : IsOpen U) (hjU : ∀ x : Ann, j x ∈ U) :
    ∃ W : C(X, V3),
      (∀ i, k7 (W ∘ (e i).symm) (e i).target) ∧
      (∀ x : Ann, W (j x) = w x) ∧
      (∀ x ∈ frontier R, W x = 0) ∧ (∀ x, W x 1 = 0) ∧
      (∀ x, x ∉ U → W x = 0) := by
  classical
  obtain ⟨s, F, K, _, H, hFc, akw, hK, _, _, hKs, _, hHF, _, _⟩ :=
    OpenPartialHomeomorph.dXB e heR.compatible
      heR.cover (N := univ) isCompact_univ (by simp)
  let E := s → ℝ × V3
  have hFK (x : X) : F x ∈ K.space := hKs.symm.subset ⟨x, mem_univ _, rfl⟩
  have hFi : Function.Injective F := by
    intro x y hxy
    have gaY : H ⟨x, mem_univ _⟩ = H ⟨y, mem_univ _⟩ :=
      Subtype.ext ((hHF ⟨x, mem_univ _⟩).trans (hxy.trans (hHF ⟨y, mem_univ _⟩).symm))
    exact congrArg Subtype.val (H.injective gaY)
  obtain ⟨O₀, hO₀, i0P⟩ :=
    (hFc.isClosedEmbedding hFi).isEmbedding.isInducing.isOpen_iff.mp hU
  obtain ⟨_, Q, _, _, _, hQ, _, hQs, _, _⟩ :=
    OpenPartialHomeomorph.egO e heR.cover hFc akw
      (isCompact_univ.of_isClosed_subset heR.closed (subset_univ R)) hFi.injOn heR.halfspace
  have e47 := hw
  obtain ⟨J, hJ, hJs, _⟩ := e47
  have hjJ : e5 e j J.space := hJs ▸ hj
  have hf : fF (F ∘ j) Ann := by
    simpa only [hJs] using hjJ.aQN J hJ akw
  have hfi : InjOn (F ∘ j) Ann := by
    intro x hx y hy heq
    exact congrArg Subtype.val (hji.injective
      (show (fun x : Ann => j x) ⟨x, hx⟩ = (fun x : Ann => j x) ⟨y, hy⟩ from hFi heq))
  obtain ⟨B, hB, a2K⟩ := hf.akI hfi
  obtain ⟨inv, hinv, gdu⟩ := hB.symm
  let S : Set E := (F ∘ j) '' Ann
  have naA : MapsTo inv S Ann := by
    intro y hy
    rw [← gdu ⟨y, hy⟩]
    exact (B.symm ⟨y, hy⟩).property
  have i0Q (x : Ann) : inv (F (j x)) = x := by
    have h := gdu (B x)
    rw [B.symm_apply_apply, a2K] at h
    exact h.symm
  let v : E → V3 := S.indicator (w ∘ inv)
  have hvS : fF v S :=
    (hw.comp hinv naA).congr (fun x hx => (indicator_of_mem hx _).symm)
  have hvQ (y : E) (hy : y ∈ Q.space) : v y = 0 := by
    by_cases hyS : y ∈ S
    · obtain ⟨x, hx, hxy⟩ := hyS
      obtain ⟨z, hz, hzy⟩ := hQs.subset hy
      have hjx : j x = z := hFi (hxy.trans hzy.symm)
      have aLw := (lW ⟨x, hx⟩).mpr (hjx ▸ hz)
      rw [show y = F (j x) from hxy.symm]
      dsimp only [v]
      rw [indicator_of_mem (show F (j x) ∈ S from ⟨x, hx, rfl⟩)]
      change w (inv (F (j x))) = 0
      rw [i0Q ⟨x, hx⟩]
      exact ara ⟨x, hx⟩ aLw
    · exact indicator_of_notMem hyS _
  have naB : fF v Q.space :=
    (Q.wY (ContinuousAffineMap.const ℝ E (0 : V3))).afb hQ
      |>.congr (fun x hx => (hvQ x hx).symm)
  have hSK : S ∪ Q.space ⊆ K.space := by
    rintro y (⟨x, _, rfl⟩ | hy)
    · exact hFK (j x)
    · obtain ⟨x, _, rfl⟩ := hQs.subset hy
      exact hFK x
  have dXG : S ⊆ O₀ := by
    rintro _ ⟨x, hx, rfl⟩
    change j x ∈ F ⁻¹' O₀
    rw [i0P]
    exact hjU ⟨x, hx⟩
  obtain ⟨g, hg, hgv, naC, _⟩ :=
    (bJZ hvS naB).iZn
      K hK hSK hvS.isCompact (fun x _ hx => indicator_of_notMem hx _) hO₀ dXG
  obtain ⟨g', O, hO, hKO, gdv, gdw⟩ := hg.dYf
  have i0R : Qf (g' ∘ F) :=
    gdv.continuousOn.comp_continuous hFc (fun x => hKO (hFK x))
  have i0S (i : ι) : k7 ((g' ∘ F) ∘ (e i).symm) (e i).target := by
    have hh := gdv.comp (akw i)
    apply (hh.mono (e i).open_target (fun x hx => ⟨hx, hKO (hFK _)⟩)).congr
    intro x hx
    rfl
  let W : C(X, V3) := ⟨fun x => ![g' (F x) 0, 0, g' (F x) 2], by
    apply continuous_pi
    intro k
    fin_cases k
    · change Continuous (fun x => g' (F x) 0)
      exact (continuous_apply 0).comp i0R
    · exact continuous_const
    · change Continuous (fun x => g' (F x) 2)
      exact (continuous_apply 2).comp i0R⟩
  have hbase (x : Ann) : g' (F (j x)) = w x := by
    rw [gdw (hFK _), hgv (Or.inl (show F (j x) ∈ S from ⟨x, x.property, rfl⟩))]
    dsimp only [v]
    rw [indicator_of_mem (show F (j x) ∈ S from ⟨x, x.property, rfl⟩)]
    change w (inv (F (j x))) = w x
    rw [i0Q x]
  have cW (x : X) (hx : x ∈ frontier R) : g' (F x) = 0 := by
    have i0T : F x ∈ Q.space := hQs.symm.subset ⟨x, hx, rfl⟩
    rw [gdw (hFK x), hgv (Or.inr i0T), hvQ _ i0T]
  refine ⟨W, ?_, ?_, ?_, (fun _ => rfl), ?_⟩
  · intro i
    apply k7.pi (e i).open_target
    intro k
    fin_cases k
    · have hh := (adV
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).toContinuousAffineMap
        isOpen_univ).comp (i0S i)
      rw [preimage_univ, inter_univ] at hh
      exact hh.congr (fun _ _ => rfl)
    · exact adV (ContinuousAffineMap.const ℝ V3 (0 : ℝ))
        (e i).open_target
    · have hh := (adV
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).toContinuousAffineMap
        isOpen_univ).comp (i0S i)
      rw [preimage_univ, inter_univ] at hh
      exact hh.congr (fun _ _ => rfl)
  · intro x
    change ![g' (F (j x)) 0, 0, g' (F (j x)) 2] = w x
    rw [hbase]
    ext k
    fin_cases k
    · rfl
    · exact (hw1 x x.property).symm
    · rfl
  · intro x hx
    change ![g' (F x) 0, 0, g' (F x) 2] = 0
    rw [cW x hx]
    ext k
    fin_cases k <;> rfl
  · intro x hx
    have hFx : F x ∉ O₀ := by
      change x ∉ F ⁻¹' O₀
      rwa [i0P]
    change ![g' (F x) 0, 0, g' (F x) 2] = 0
    rw [gdw (hFK x), naC _ hFx]
    ext k
    fin_cases k <;> rfl
private theorem naD
    {f g : V3 → V3} {U : Set V3} (hf : k7 f U)
    (hg : Qi g U) (ao3 : ∀ x ∈ U, g x = f x ∨ g x = 0) :
    k7 g U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  have hzero : fF (fun _ : V3 => (0 : V3)) K.space :=
    (K.wY (ContinuousAffineMap.const ℝ V3 (0 : V3))).afb hK
  obtain ⟨J, hJ, hJK, hgJ⟩ := (hfK.afb hK).kp8
    hzero (hg.mono hKU) (fun y hy => ao3 y (hKU hy))
  exact ⟨J, hJ, hJK.symm ▸ hxK, hJK ▸ hKU, hgJ⟩
theorem ab7e
    {X ι : Type*} [Qb X] [T2Space X] [CompactSpace X]
    (e : ι → Qa X V3)
    {R : Set X} (heR : j3 e R)
    {j : (ℝ × ℝ) → X} (hj : e5 e j Ann)
    (hji : Topology.IsEmbedding (fun x : Ann => j x))
    (hjR : MapsTo j Ann R)
    (lW : ∀ x : Ann,
      depth 8 (x : ℝ × ℝ) = -1 ∨ depth 8 (x : ℝ × ℝ) = 1 ↔ j x ∈ frontier R)
    (w : (ℝ × ℝ) → V3) (hw : fF w Ann)
    (hw1 : ∀ x ∈ Ann, w x 1 = 0)
    (ara : ∀ x : Ann,
      depth 8 (x : ℝ × ℝ) = -1 ∨ depth 8 (x : ℝ × ℝ) = 1 → w x = 0)
    (U : Set X) (hU : IsOpen U) (hjU : ∀ x : Ann, j x ∈ U) :
    ∃ W : C(X, V3),
      (∀ i, k7 (W ∘ (e i).symm) (e i).target) ∧
      (∀ x : Ann, W (j x) = w x) ∧
      (∀ x ∈ frontier R, W x = 0) ∧ (∀ x, W x 1 = 0) ∧
      (∀ x, x ∉ R → W x = 0) ∧ (∀ x, x ∉ U → W x = 0) := by
  classical
  obtain ⟨W, cU5, cUa, cvq, hW1, naE⟩ :=
    ab7u e heR hj hji lW
      w hw hw1 ara U hU hjU
  let V : C(X, V3) := ⟨R.piecewise W (fun _ => 0),
    Continuous.piecewise cvq W.continuous continuous_const⟩
  have e48 (x : X) : V x = W x ∨ V x = 0 := by
    by_cases hx : x ∈ R
    · exact Or.inl (piecewise_eq_of_mem R W (fun _ => 0) hx)
    · exact Or.inr (piecewise_eq_of_notMem R W (fun _ => 0) hx)
  refine ⟨V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact naD (cU5 i)
      (V.continuous.comp_continuousOn (e i).continuousOn_symm)
      (fun x _ => e48 ((e i).symm x))
  · intro x
    change R.piecewise W (fun _ => 0) (j x) = w x
    rw [piecewise_eq_of_mem R W (fun _ => 0) (hjR x.property), cUa x]
  · intro x hx
    exact (e48 x).elim (fun h => h.trans (cvq x hx)) id
  · intro x
    exact (e48 x).elim (fun h => (congrFun h 1).trans (hW1 x)) (fun h => congrFun h 1)
  · intro x hx
    exact piecewise_eq_of_notMem R W (fun _ => 0) hx
  · intro x hx
    exact (e48 x).elim (fun h => h.trans (naE x hx)) id
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
def bEk {ι : Type*}
    (e : ι → Qa X0 V3) (R : Set X0)
    (phi : C(H0, H0)) (theta : C0) : Prop :=
  let q : C(R, C0) := (wM phi).comp
    ⟨Subtype.val, continuous_subtype_val⟩
  (∀ x : R, q x = theta →
    ∃ (a : ℝ) (ell : V3 →ᴬ[ℝ] ℝ) (v : V3)
      (T : Qa X0 V3),
      (a : C0) = theta ∧ ell.contLinear v = 1 ∧
      (x : X0) ∈ T.source ∧ ell (T x) = 0 ∧
      (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      (∀ y : R, (y : X0) ∈ T.source → q y = ((ell (T y) + a : ℝ) : C0)) ∧
      ∀ y : R, (y : X0) ∈ T.source → (q y = theta ↔ ell (T y) = 0)) ∧
  ∀ x : R, (x : X0) ∈ frontier R → q x = theta →
    ∃ (a : ℝ) (psi ell : V3 →ᴬ[ℝ] ℝ) (u v : V3)
      (T : Qa X0 V3),
      (a : C0) = theta ∧ psi.contLinear u = 1 ∧
      ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
      (x : X0) ∈ T.source ∧ ell (T x) = 0 ∧ psi (T x) = 0 ∧
      (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      (∀ y ∈ T.source, y ∈ R ↔ 0 ≤ psi (T y)) ∧
      (∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0) ∧
      (∀ y : R, (y : X0) ∈ T.source → q y = ((ell (T y) + a : ℝ) : C0)) ∧
      ∀ y : R, (y : X0) ∈ T.source → (q y = theta ↔ ell (T y) = 0)
end PoincareMT.aY
end
section
open Set Geometry amA
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem ab5d
    {X ι : Type*} [Qg X] (e : ι → Qa X V3)
    {N R S U : Set X} (hN : Qd N) (he : j3 e N)
    (hS : IsClosed S) (hU : IsClosed U)
    (cW : frontier N = (N ∩ frontier R) ∪ (S ∪ U))
    (hdis : Disjoint S U) (hne : (S ∩ frontier R).Nonempty)
    (aij : ∀ x ∈ S ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : Qa X V3),
        psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
        x ∈ G.source ∧
        (∀ y ∈ G.source, y ∈ N ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ N ∩ frontier R ↔ psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ S ↔ psi (G y) = 0 ∧ lambda (G y) ≤ 0) :
    ∃ V : Set S, IsOpen V ∧
      ∃ c : (↥(S ∩ frontier R) × Ico (0 : ℝ) 1) ≃ₜ V,
        ∀ x, (c (aeM x) : S) = Set.inclusion inter_subset_left x := by
  have hSF : S ⊆ frontier N := fun _ hx => cW.symm.subset (Or.inr (Or.inl hx))
  have hSN : S ⊆ N := hSF.trans he.closed.frontier_subset
  let P : Set (frontier N) := Subtype.val ⁻¹' S
  let O : Set (frontier N) := Subtype.val ⁻¹' ((N ∩ frontier R) ∪ U)
  have hPc : IsClosed P := hS.preimage continuous_subtype_val
  have hOc : IsClosed O :=
    ((he.closed.inter isClosed_frontier).union hU).preimage continuous_subtype_val
  have hcover : P ∪ O = univ := by
    apply eq_univ_of_forall
    intro x
    have hx := cW.subset x.property
    change (x : X) ∈ S ∨ (x : X) ∈ (N ∩ frontier R) ∪ U
    rcases hx with hx | hx | hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inl hx
    · exact Or.inr (Or.inr hx)
  have lW (x : frontier N) : x ∈ P ∩ O ↔ (x : X) ∈ S ∩ frontier R := by
    change ((x : X) ∈ S ∧ ((x : X) ∈ N ∩ frontier R ∨ (x : X) ∈ U)) ↔ _
    constructor
    · rintro ⟨hx, hold | abZ⟩
      · exact ⟨hx, hold.2⟩
      · exact (disjoint_left.mp hdis hx abZ).elim
    · intro hx
      exact ⟨hx.1, Or.inl ⟨hSN hx.1, hx.2⟩⟩
  have hcompact : Qd (P ∩ O) := by
    rw [show P ∩ O = (Subtype.val : frontier N → X) ⁻¹' (S ∩ frontier R) from Set.ext lW]
    apply Topology.IsInducing.subtypeVal.isCompact_preimage'
      ((hN.of_isClosed_subset hS hSN).inter_right isClosed_frontier)
    simpa only [Subtype.range_coe] using inter_subset_left.trans hSF
  have hne' : (P ∩ O).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hSF hx.1⟩, (lW _).mpr hx⟩
  have hlocal (x : ↥(P ∩ O)) :
      ∃ T : Qa (frontier N) (ℝ × ℝ), (x : frontier N) ∈ T.source ∧
        (∀ y ∈ T.source, y ∈ P ↔ 0 ≤ (T y).2) ∧
        ∀ y ∈ T.source, y ∈ O ↔ (T y).2 ≤ 0 := by
    have aLw := (lW x.val).mp x.property
    obtain ⟨psi, lambda, w, z, G, hpw, hpz, hlz, hxG, hGN, hGO, hGS⟩ :=
      aij x.val.val aLw
    let G' := G.restr Uᶜ
    have dJo : G'.source = G.source ∩ Uᶜ := G.restr_source' Uᶜ hU.isOpen_compl
    have gcQ : x.val.val ∈ G'.source := by
      rw [dJo]
      exact ⟨hxG, fun h => disjoint_left.mp hdis aLw.1 h⟩
    have hN' (y : X) (hy : y ∈ G'.source) : y ∈ N ↔ 0 ≤ psi (G' y) :=
      hGN y (dJo.subset hy).1
    have hS' (y : X) (hy : y ∈ G'.source) :
        y ∈ S ↔ psi (G' y) = 0 ∧ lambda (G' y) ≤ 0 := hGS y (dJo.subset hy).1
    have hO' (y : X) (hy : y ∈ G'.source) :
        y ∈ (N ∩ frontier R) ∪ U ↔ psi (G' y) = 0 ∧ 0 ≤ lambda (G' y) := by
      rw [mem_union, or_iff_left (dJo.subset hy).2]
      exact hGO y (dJo.subset hy).1
    obtain ⟨T, hxT, hTS, hTO, _⟩ := acr.rnA
      G' psi lambda w z hpw hpz hlz hN' hS' hO' x.val gcQ
    exact ⟨T, hxT, hTS, hTO⟩
  obtain ⟨fq, _, A, hpos, _⟩ :=
    acr.m8e
      hPc hOc hcover hcompact hne' hlocal
  let d0b : ↥(S ∩ frontier R) ≃ₜ ↥(P ∩ O) :=
    { toFun := fun x => ⟨⟨x.val, hSF x.property.1⟩, (lW _).mpr x.property⟩
      invFun := fun x => ⟨x.val.val, (lW x.val).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let rim := d0b.trans (Homeomorph.setCongr fq.symm)
  let phase : P ≃ₜ S :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, hSF x.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let positive : A.positive ≃ₜ S := (Homeomorph.setCongr hpos).trans phase
  let V : Set S := positive '' A.dhw
  let c : (↥(S ∩ frontier R) × Ico (0 : ℝ) 1) ≃ₜ V :=
    ((rim.prodCongr (Homeomorph.refl _)).trans A.dZH).trans
      (positive.image A.dhw)
  refine ⟨V, positive.isOpenMap _ A.dZI, c, ?_⟩
  intro x
  apply Subtype.ext
  change (((A.dZH (aeM (rim x)) : A.positive) : frontier N) : X) = (x : X)
  exact congrArg (fun y : frontier N => (y : X)) (A.fwC (rim x))
private theorem ab5e
    {X Y : Type*} [Qb X] [T2Space X] [Qb Y]
    {B V : Set X} (hB : Qd B) (hne : B.Nonempty) (hV : IsOpen V)
    (H : (B × Ico (0 : ℝ) 1) ≃ₜ V)
    (hbase : ∀ x : B, (H (aeM x) : X) = (x : X))
    (f : C(X, Y))
    (aNB : ∀ (x : ↥Bᶜ) (gamma : Qk ↥Bᶜ x),
      FundamentalGroup.map (f.comp ⟨Subtype.val, continuous_subtype_val⟩) x gamma = 1 →
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Bᶜ, X)) x gamma = 1) :
    ∀ x : X, Function.Injective (FundamentalGroup.map f x) := by
  classical
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let : Zero B := ⟨hne.to_subtype.some⟩
  let tau : ℝ → ℝ := fun t => min (1 / 2) (max 0 t)
  have kB (t : ℝ) : tau t ∈ Ico (0 : ℝ) 1 :=
    ⟨le_min (by norm_num) (le_max_left _ _), (min_le_left _ _).trans_lt (by norm_num)⟩
  have eOd : Qf tau := continuous_const.min (continuous_const.max continuous_id)
  have e4K (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : tau t = t := by
    dsimp only [tau]
    rw [max_eq_right ht.1, min_eq_right ht.2]
  let c : B × ℝ → X := fun z => H (z.1, ⟨tau z.2, kB z.2⟩)
  have hc : Qf c := continuous_subtype_val.comp (H.continuous.comp
    (continuous_fst.prodMk ((eOd.comp continuous_snd).subtype_mk _)))
  have hi : Topology.IsEmbedding
      (fun z : (univ ×ˢ Icc (0 : ℝ) (1 / 2) : Set (B × ℝ)) => c z) := by
    let : CompactSpace (univ ×ˢ Icc (0 : ℝ) (1 / 2) : Set (B × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    refine ((hc.comp continuous_subtype_val).isClosedEmbedding ?_).isEmbedding
    intro z w hzw
    have hh := H.injective (Subtype.ext hzw)
    have fO := congrArg (fun q : B × Ico (0 : ℝ) 1 => q.1) hh
    have kJ := congrArg (fun q : B × Ico (0 : ℝ) 1 => (q.2 : ℝ)) hh
    change tau z.val.2 = tau w.val.2 at kJ
    rw [e4K _ z.property.2, e4K _ w.property.2] at kJ
    exact Subtype.ext (Prod.ext fO kJ)
  let fH : B × Ico (0 : ℝ) 1 → X := fun z => H z
  let W : Set (B × Ico (0 : ℝ) 1) := {z | (z.2 : ℝ) < 1 / 2}
  have hW : IsOpen W := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hfH : Topology.IsOpenEmbedding fH := hV.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
  have hopen : IsOpen (c '' (univ ×ˢ Ico (0 : ℝ) (1 / 2))) := by
    have himage : c '' (univ ×ˢ Ico (0 : ℝ) (1 / 2)) = fH '' W := by
      apply Subset.antisymm
      · rintro y ⟨z, hz, rfl⟩
        refine ⟨(z.1, ⟨tau z.2, kB z.2⟩), ?_, rfl⟩
        change tau z.2 < 1 / 2
        rw [e4K _ ⟨hz.2.1, hz.2.2.le⟩]
        exact hz.2.2
      · rintro y ⟨z, hz, rfl⟩
        refine ⟨(z.1, z.2), ⟨mem_univ _, z.2.property.1, hz⟩, ?_⟩
        change (H (z.1, ⟨tau z.2, _⟩) : X) = H z
        apply congrArg Subtype.val
        apply congrArg H
        exact Prod.ext rfl (Subtype.ext (e4K _ ⟨z.2.property.1, hz.le⟩))
    rw [himage]
    exact hfH.isOpenMap _ hW
  have hzero : c '' (univ ×ˢ ({0} : Set ℝ)) = B := by
    have cSI (z : B) : c (z, 0) = (z : X) := by
      have ht0 : tau 0 = 0 := e4K _ ⟨le_rfl, by norm_num⟩
      simpa only [c, ht0, aeM] using hbase z
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨_, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      rw [ht0, cSI]
      exact z.property
    · intro hx
      exact ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, rfl⟩, cSI ⟨x, hx⟩⟩
  have h := Poincare.Topology.rr3
    (isCompact_univ : IsCompact (univ : Set B)) (by norm_num : (0 : ℝ) < 1 / 2)
    c hc.continuousOn hi hopen f
  rw [hzero] at h
  exact h aNB
theorem ab5f
    {X ι : Type*} [Qg X] (e : ι → Qa X V3)
    {N R S U : Set X} (hN : Qd N) (he : j3 e N)
    (hS : IsClosed S) (hU : IsClosed U)
    (cW : frontier N = (N ∩ frontier R) ∪ (S ∪ U))
    (hdis : Disjoint S U)
    (aij : ∀ x ∈ S ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : Qa X V3),
        psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
        x ∈ G.source ∧
        (∀ y ∈ G.source, y ∈ N ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ N ∩ frontier R ↔ psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ S ↔ psi (G y) = 0 ∧ lambda (G y) ≤ 0)
    (hMN : S \ frontier R ⊆ N)
    (aNB : ∀ (x : ↥(S \ frontier R)) (gamma : Qk ↥(S \ frontier R) x),
      FundamentalGroup.map (ContinuousMap.inclusion hMN) x gamma = 1 →
        FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset : S \ frontier R ⊆ S))
          x gamma = 1) :
    ∃ hSN : S ⊆ N, ∀ x : S,
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x) := by
  classical
  have hSF : S ⊆ frontier N := fun _ hx => cW.symm.subset (Or.inr (Or.inl hx))
  have hSN : S ⊆ N := hSF.trans he.closed.frontier_subset
  let f : C(S, N) := ContinuousMap.inclusion hSN
  let M := S \ frontier R
  refine ⟨hSN, ?_⟩
  by_cases hne : (S ∩ frontier R).Nonempty
  · let B : Set S := Subtype.val ⁻¹' frontier R
    let : CompactSpace S := isCompact_iff_compactSpace.mp (hN.of_isClosed_subset hS hSN)
    have hB : Qd B := (isClosed_frontier.preimage continuous_subtype_val).isCompact
    have bu2 : B.Nonempty := by
      obtain ⟨x, hx, hxF⟩ := hne
      exact ⟨⟨x, hx⟩, hxF⟩
    obtain ⟨V, hV, H, hbase⟩ := ab5d
      e hN he hS hU cW hdis hne aij
    let rim : B ≃ₜ ↥(S ∩ frontier R) :=
      { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let c := (rim.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1))).trans H
    have b7N (x : B) : (c (aeM x) : S) = (x : S) := by
      exact hbase (rim x)
    let incl : C(↥Bᶜ, S) := ⟨Subtype.val, continuous_subtype_val⟩
    let m : C(↥Bᶜ, M) :=
      ⟨fun z => ⟨z.val.val, z.val.property, z.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    apply ab5e hB bu2 hV c b7N f
    intro x gamma hg
    have eU2 : FundamentalGroup.map (ContinuousMap.inclusion hMN)
        (m x) (FundamentalGroup.map m x gamma) = 1 := by
      rw [← MonoidHom.comp_apply, ← FundamentalGroup.map_comp]
      exact hg
    have gdx := aNB (m x) (FundamentalGroup.map m x gamma) eU2
    rw [← MonoidHom.comp_apply, ← FundamentalGroup.map_comp] at gdx
    exact gdx
  · have hoff (x : S) : (x : X) ∉ frontier R := fun hx => hne ⟨x, x.property, hx⟩
    let j : C(S, M) := ⟨fun x => ⟨x, x.property, hoff x⟩, continuous_subtype_val.subtype_mk _⟩
    intro x
    apply (injective_iff_map_eq_one (FundamentalGroup.map f x)).mpr
    intro gamma hg
    have eU2 : FundamentalGroup.map (ContinuousMap.inclusion hMN)
        (j x) (FundamentalGroup.map j x gamma) = 1 := by
      rw [← MonoidHom.comp_apply, ← FundamentalGroup.map_comp]
      exact hg
    have gdx := aNB (j x) (FundamentalGroup.map j x gamma) eU2
    rw [← MonoidHom.comp_apply, ← FundamentalGroup.map_comp] at gdx
    change FundamentalGroup.map (ContinuousMap.id S) x gamma = 1 at gdx
    rw [FundamentalGroup.map_id] at gdx
    exact gdx
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V0" => (Fin 0 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
theorem bBy (phi : C(H0, H0)) (x : X0) :
    aau phi x =
      ((afz.trans ahg)
        (q5 phi x)).1.1 := by
  change _ = (ahg (afz
    (afz.symm (phi (afz x))))).1.1
  rw [afz.apply_symm_apply]
  rfl
theorem ab3X (phi : C(H0, H0)) (x : R0) :
    aau phi (x : X0) =
      (ahg (afz
        (acD (Fin 0) (Fin 3) L0 phi x : X0))).1.1 := by
  let q := aoO (Fin 0) (Fin 3) L0
  change (ahg (phi (afz x))).1.1 = _
  rw [gdk, gdk]
  change (ahg (phi (q x))).1.1 =
    (ahg (q (q.symm (phi (q x))))).1.1
  rw [q.apply_symm_apply]
theorem rrh {ι κ : Type*}
    (e : ι → Qa X0 V3)
    (d : κ → Qa X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (x : X0) :
    ∃ (i : ι) (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
      K.faces.Finite ∧ x ∈ (e i).source ∧
      e i x ∈ interior K.space ∧ K.space ⊆ (e i).target ∧
      K.n9 w ∧
      ∀ z ∈ K.space, aau phi ((e i).symm z) = (w z : C0) := by
  let xR : R0 := ⟨x, by rw [br7]; trivial⟩
  obtain ⟨i, j, K, V, F, _, hV, hxV, _, hVi, hVK, hKt, _, hF, oA⟩ :=
    jw.coordinates xR (mem_univ xR)
  have czw : IsOpen R0 := by rw [br7]; exact isOpen_univ
  let U : Set X0 := (Subtype.val : R0 → X0) '' V
  have hU : IsOpen U := czw.isOpenMap_subtype_val V hV
  have ebW : U ⊆ (e i).source := by
    rintro y ⟨z, hz, rfl⟩
    exact hVi hz
  have hUK : (e i) '' U ⊆ K.space := by
    rintro z ⟨y, ⟨yR, hyR, rfl⟩, rfl⟩
    exact hVK ⟨yR, hyR, rfl⟩
  have aIa : e i x ∈ (e i) '' U := ⟨x, ⟨xR, hxV, rfl⟩, rfl⟩
  have hxK : e i x ∈ interior K.space :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset
        (((e i).isOpen_image_of_subset_source hU ebW).mem_nhds aIa) hUK)
  obtain ⟨a, ha⟩ := hd.cMT j
  let lam : V3 →ᴬ[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (0 : Fin 3) : V3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ V0 V3)).toContinuousAffineMap.comp a.toContinuousAffineMap
  obtain ⟨J, hJ, hJK, hw⟩ := hF.postcomp lam
  refine ⟨i, J, lam ∘ F, hJ, hVi hxV, ?_, ?_, hw, ?_⟩
  · simpa only [hJK] using hxK
  · exact hJK.subset.trans hKt
  · intro z hz
    have hzK : z ∈ K.space := hJK.subset hz
    let y : R0 := ⟨(e i).symm z, by rw [br7]; trivial⟩
    have hyi : (y : X0) ∈ (e i).source := (e i).map_target (hKt hzK)
    have hiy : e i (y : X0) = z := (e i).right_inv (hKt hzK)
    obtain ⟨hys, heq⟩ := oA y hyi (by simpa only [hiy] using hzK)
    rw [hiy] at heq
    have hFt : F z ∈ (d j).target := heq.symm ▸ (d j).map_source hys
    have adD :
        (acD (Fin 0) (Fin 3) L0 phi y : X0) =
          ((a (F z)).1, QuotientAddGroup.mk (a (F z)).2) := by
      calc
        (acD (Fin 0) (Fin 3) L0 phi y : X0) =
            (d j).symm (d j (acD (Fin 0) (Fin 3) L0 phi y)) :=
          ((d j).left_inv hys).symm
        _ = (d j).symm (F z) := congrArg (d j).symm heq.symm
        _ = ((a (F z)).1, QuotientAddGroup.mk (a (F z)).2) := ha (F z) hFt
    change aau phi (y : X0) = ((lam (F z) : ℝ) : C0)
    rw [ab3X, adD]
    rfl
theorem rrg
    {X ι : Type*} [Qb X] (e : ι → Qa X V3)
    (period : ℝ) (q : C(X, AddCircle period)) (x : X)
    (hlift : ∃ (i : ι) (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
      K.faces.Finite ∧ x ∈ (e i).source ∧ e i x ∈ interior K.space ∧
      K.space ⊆ (e i).target ∧ K.n9 w ∧
      ∀ z ∈ K.space, q ((e i).symm z) = (w z : AddCircle period))
    (G : Qa X V3)
    (hG : ∀ i, (e i).symm.trans G ∈ jz V3) (hxG : x ∈ G.source) :
    ∃ (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
      K.faces.Finite ∧ G x ∈ interior K.space ∧ K.space ⊆ G.target ∧
      K.n9 w ∧
      ∀ y ∈ G.source, G y ∈ K.space → q y = (w (G y) : AddCircle period) := by
  obtain ⟨i, K, w, hK, hxi, hxK, _, hw, hq⟩ := hlift
  let Q := G.symm.trans (e i)
  have hQ : k7 Q Q.source := by
    have hinv := ((aTW V3 _).mp (hG i)).2
    change k7 ((e i).symm.trans G).symm
      ((e i).symm.trans G).symm.source at hinv
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using hinv
  have i0E : k7 w (interior K.space) :=
    (hw.afb hK).c4Q
      isOpen_interior (Subset.refl _)
  have hxQ : G x ∈ Q.source ∩ Q ⁻¹' interior K.space := by
    refine ⟨⟨G.map_source hxG, ?_⟩, ?_⟩
    · change G.symm (G x) ∈ (e i).source
      rwa [G.left_inv hxG]
    · change e i (G.symm (G x)) ∈ interior K.space
      rwa [G.left_inv hxG]
  obtain ⟨J, hJ, hxJ, hJU, hfJ⟩ := (i0E.comp hQ) (G x) hxQ
  refine ⟨J, w ∘ Q, hJ, hxJ, fun z hz => (hJU hz).1.1, hfJ, ?_⟩
  intro y hyG hyJ
  have hyi : y ∈ (e i).source := by
    have h := (hJU hyJ).1.2
    change G.symm (G y) ∈ (e i).source at h
    rwa [G.left_inv hyG] at h
  have hyK : e i y ∈ K.space := by
    have h := interior_subset (hJU hyJ).2
    change e i (G.symm (G y)) ∈ K.space at h
    rwa [G.left_inv hyG] at h
  have h := hq (e i y) hyK
  rw [(e i).left_inv hyi] at h
  change q y = (w (e i (G.symm (G y))) : AddCircle period)
  rwa [G.left_inv hyG]
theorem ab3Y {ι κ : Type*}
    (e : ι → Qa X0 V3) (d : κ → Qa X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d) (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (x : X0) (G : Qa X0 V3)
    (hG : ∀ i, (e i).symm.trans G ∈ jz V3) (hxG : x ∈ G.source) :
    ∃ (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
      K.faces.Finite ∧ G x ∈ interior K.space ∧ K.space ⊆ G.target ∧
      K.n9 w ∧
      ∀ y ∈ G.source, G y ∈ K.space → aau phi y = (w (G y) : C0) :=
  rrg e _ (aau phi) x
    (rrh e d hd phi jw x) G hG hxG
end PoincareMT.aY
end
section
open Set Geometry Topology Poincare.Topology
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private theorem ab2R {E X : Type*} (c : E × ℝ → X)
    (K : Set E) (I : Set ℝ) (hI : ∀ t ∈ I, -t ∈ I) :
    (fun z : E × ℝ => c (z.1, -z.2)) '' (K ×ˢ I) = c '' (K ×ˢ I) := by
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    exact ⟨(z, -t), ⟨hz, hI t ht⟩, rfl⟩
  · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    exact ⟨(z, -t), ⟨hz, hI t ht⟩, by simp⟩
theorem rqE
    {E : Type*} [TopologicalSpace E]
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {alpha beta : ℝ} (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < p)
    (K : Bool → Set E) (hK : ∀ s, IsCompact (K s))
    {rho : ℝ} (jD : 0 < rho) (c : Bool → E × ℝ → X0)
    (hi : ∀ s, IsEmbedding (fun z : (K s ×ˢ Icc (-rho) rho : Set (E × ℝ)) => c s z))
    (hopen : ∀ s eps, 0 < eps → eps ≤ rho → IsOpen (c s '' (K s ×ˢ Ioo (-eps) eps)))
    (H : ∀ s, K s ≃ₜ
      (rG phi ⁻¹' {if s then (beta : C0) else (alpha : C0)} : Set X0))
    (hzero : ∀ s (x : K s), c s (x, 0) = H s x)
    (g : ∀ s, C(K s, C0 × C0)) (hg : ∀ s, IsCoveringMap (g s))
    (ad7 : ∀ s (x : K s) t, t ∈ Icc (-rho) rho →
      Q0 (q5 phi (c s (x, t))) =
        (g s x, (if s then (beta : C0) else (alpha : C0)) +
          (((if s then -1 else 1) * t : ℝ) : C0)))
    (cW : ∀ side : Bool,
      frontier (rG phi ⁻¹' AddCircle.nV p
        (if side then beta else alpha) (if side then alpha + p else beta)) =
          rG phi ⁻¹' {(alpha : C0), (beta : C0)}) :
    ∃ r : ℝ, 0 < r ∧ r ≤ rho ∧
      ∀ side : Bool,
        let R := rG phi ⁻¹' AddCircle.nV p
          (if side then beta else alpha) (if side then alpha + p else beta)
        let B := Sum.inl '' K false ∪ Sum.inr '' K true
        ∃ (collar : (E ⊕ E) × ℝ → X0) (cover : C(B, C0 × C0)),
          IsCompact B ∧ B.Nonempty ∧ ContinuousOn collar (B ×ˢ Icc (-r) r) ∧
          IsEmbedding (fun z : (B ×ˢ Icc (-r) r : Set ((E ⊕ E) × ℝ)) => collar z) ∧
          IsOpen (collar '' (B ×ˢ Ioo (-r) r)) ∧
          collar '' (B ×ˢ ({0} : Set ℝ)) = frontier R ∧
          (∀ z ∈ B ×ˢ Icc (-r) r, collar z ∈ R ↔ 0 ≤ z.2) ∧
          IsCoveringMap cover ∧
          ∀ x : B, ∀ t ∈ Icc (-r) r,
            (Q0 (q5 phi (collar (x, t)))).1 = cover x := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  have hleft (z : E × ℝ) (hz : z ∈ K false ×ˢ Icc (-rho) rho) :
      rG phi (c false z) = ((alpha + z.2 : ℝ) : C0) := by
    have h := congrArg Prod.snd (ad7 false ⟨z.1, hz.1⟩ z.2 hz.2)
    simpa only [bw3, Bool.false_eq_true, if_false, one_mul,
      Prod.snd, AddCircle.coe_add] using h
  have hright (z : E × ℝ) (hz : z ∈ K true ×ˢ Icc (-rho) rho) :
      rG phi (c true z) = ((beta - z.2 : ℝ) : C0) := by
    have h := congrArg Prod.snd (ad7 true ⟨z.1, hz.1⟩ z.2 hz.2)
    simpa only [bw3, if_true, neg_one_mul, Prod.snd,
      sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg] using h
  obtain ⟨r, hr, a2A, hra, eHC, hrpb, hsub, hdis, kH⟩ :=
    m9U p (rG phi) K c
      jD ha hab hb hleft hright
  have hne (s : Bool) : (K s).Nonempty := by
    obtain ⟨x, hx⟩ := d0o phi F
      (if s then (beta : C0) else (alpha : C0))
    exact ⟨(H s).symm ⟨x, hx⟩, ((H s).symm ⟨x, hx⟩).property⟩
  have bIw (s : Bool) : c s '' (K s ×ˢ ({0} : Set ℝ)) =
      rG phi ⁻¹' {if s then (beta : C0) else (alpha : C0)} := by
    exact (ab2S phi F K
      (fun s => if s then (beta : C0) else (alpha : C0)) H c hzero (cW false)).2.1 s
  refine ⟨r, hr, a2A, ?_⟩
  intro side R B
  let c' (s : Bool) (z : E × ℝ) := c s (z.1, if side then -z.2 else z.2)
  have hneg (t : ℝ) (ht : t ∈ Icc (-r) r) : -t ∈ Icc (-r) r := by
    constructor <;> linarith [ht.1, ht.2]
  have htime (t : ℝ) (ht : t ∈ Icc (-r) r) :
      (if side then -t else t) ∈ Icc (-rho) rho := by
    cases side <;> dsimp <;> constructor <;> linarith [ht.1, ht.2]
  have himage (s : Bool) (I : Set ℝ) (hI : ∀ t ∈ I, -t ∈ I) :
      c' s '' (K s ×ˢ I) = c s '' (K s ×ˢ I) := by
    cases side
    · rfl
    · exact ab2R (c s) (K s) I hI
  have hi' (s : Bool) : IsEmbedding
      (fun z : (K s ×ˢ Icc (-r) r : Set (E × ℝ)) => c' s z) := by
    let flip : (E × ℝ) ≃ₜ (E × ℝ) :=
      { toFun := fun z => (z.1, -z.2)
        invFun := fun z => (z.1, -z.2)
        left_inv := by intro z; simp
        right_inv := by intro z; simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    cases side
    · exact (hi s).comp (IsEmbedding.inclusion (hsub s))
    · exact (hi s).comp ((flip.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict
        (K s ×ˢ Icc (-rho) rho) (fun z => ⟨z.property.1, htime z.val.2 z.property.2⟩))
  have ho' (s : Bool) : IsOpen (c' s '' (K s ×ˢ Ioo (-r) r)) := by
    rw [himage s _ (by intro t ht; constructor <;> linarith [ht.1, ht.2])]
    exact hopen s r hr a2A
  have aKY : Disjoint (c' false '' (K false ×ˢ Icc (-r) r))
      (c' true '' (K true ×ˢ Icc (-r) r)) := by
    rw [himage false _ hneg, himage true _ hneg]
    exact hdis
  have hz' : c' false '' (K false ×ˢ ({0} : Set ℝ)) ∪
      c' true '' (K true ×ˢ ({0} : Set ℝ)) = frontier R := by
    rw [himage false _ (by simp), himage true _ (by simp), bIw false, bIw true]
    rw [cW side]
    ext x
    simp
  have bCC (s : Bool) (z : E × ℝ) (hz : z ∈ K s ×ˢ Icc (-r) r) :
      c' s z ∈ R ↔ 0 ≤ z.2 := by
    cases side
    · exact kH s z hz
    · change rG phi (c s (z.1, -z.2)) ∈
        AddCircle.nV p beta (alpha + p) ↔ _
      have ht : -z.2 ∈ Icc (-rho) rho := htime z.2 hz.2
      cases s
      · rw [hleft (z.1, -z.2) ⟨hz.1, ht⟩]
        have heq : ((alpha + -z.2 : ℝ) : C0) = ((alpha + p - z.2 : ℝ) : C0) := by
          rw [show alpha + p - z.2 = (alpha + -z.2) + p by ring, AddCircle.coe_add_period]
        rw [heq, AddCircle.ejx p
          (c := (alpha + beta) / 2) (by linarith) (by linarith)
          (by constructor <;> linarith [hz.2.1, hz.2.2])]
        constructor
        · intro h; linarith [h.2]
        · intro h; constructor <;> linarith [hz.2.1, hz.2.2]
      · rw [hright (z.1, -z.2) ⟨hz.1, ht⟩]
        rw [AddCircle.ejx p
          (c := (alpha + beta) / 2) (by linarith) (by linarith)
          (by constructor <;> linarith [hz.2.1, hz.2.2])]
        constructor
        · intro h; linarith [h.1]
        · intro h; constructor <;> linarith [hz.2.1, hz.2.2]
  have cOF (s : Bool) (x : K s) (t : ℝ) (ht : t ∈ Icc (-r) r) :
      (Q0 (q5 phi (c' s (x, t)))).1 = g s x :=
    congrArg Prod.fst (ad7 s x _ (htime t ht))
  obtain ⟨cover, hB, bu2, hcB, hiB, hoB, hzB, hsB, hgB, hpB⟩ :=
    ab2U phi (hK false) (hK true)
      (Or.inl (hne false)) hr (c' false) (c' true) (hi' false) (hi' true) aKY
      (ho' false) (ho' true) hz' (bCC false) (bCC true)
      (g false) (hg false) (g true) (hg true) (cOF false) (cOF true)
  exact ⟨gYg (c' false) (c' true), cover, hB, bu2,
    hcB, hiB, hoB, hzB, hsB, hgB, hpB⟩
end PoincareMT.aY
end
section
open Set amA
namespace PoincareMT.aY.acr
theorem abVc
    {X : Type*} [Qg X] {N M : Set X}
    (hN : IsClosed N) (hM : IsClosed M) (hcover : N ∪ M = univ)
    (hcompact : Qd (N ∩ M)) (hne : (N ∩ M).Nonempty)
    (cE8 : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) N,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_left a)
    (cWQ : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) M,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_right a) :
    ∃ C : cMM (N ∩ M), C.positive = N ∧ C.negative = M := by
  let : CompactSpace ↥(N ∩ M) := isCompact_iff_compactSpace.mp hcompact
  let : Nonempty ↥(N ∩ M) := hne.to_subtype
  obtain ⟨Up, hUp, _, cp, hcp⟩ := e3L
    (Set.inclusion (inter_subset_left : N ∩ M ⊆ N))
    (Set.inclusion_injective _) cE8
  obtain ⟨Um, hUm, _, cm, hcm⟩ := e3L
    (Set.inclusion (inter_subset_right : N ∩ M ⊆ M))
    (Set.inclusion_injective _) cWQ
  let C : cMM (N ∩ M) :=
    { neighborhood := univ
      positive := N
      negative := M
      iVV := isOpen_univ
      base_subset := subset_univ _
      union_eq := hcover
      inter_eq := rfl
      gWf := hN.preimage continuous_subtype_val
      gWg := hM.preimage continuous_subtype_val
      dhw := Up
      eiK := Um
      dZI := hUp
      eDS := hUm
      dZH := cp
      fwD := cm
      fwC := fun x => congrArg (Subtype.val : N → X) (hcp x)
      gWe := fun x => congrArg (Subtype.val : M → X) (hcm x) }
  exact ⟨C, rfl, rfl⟩
theorem abVd
    {X : Type*} [Qb X] {N M : Set X}
    (hN : IsClosed N) (hM : IsClosed M) (hcover : N ∪ M = univ)
    (C : cMM (N ∩ M)) (hpos : C.positive = N) :
    frontier N = N ∩ M ∧ M = (interior N)ᶜ := by
  have hcomp : Mᶜ ⊆ N := by
    intro x hx
    exact ((Set.ext_iff.mp hcover x).mpr (mem_univ x)).resolve_right hx
  have abH : range (eDR C.cMN) ⊆ Nᶜ := by
    rintro y ⟨z, rfl⟩ hy
    have ht := (C.kl9
      (z.1, ⟨z.2.val, z.2.property.1, lt_trans z.2.property.2 (by norm_num)⟩)).mp
        (hpos.symm.subset hy)
    exact (not_le_of_gt z.2.property.2) ht
  have cW : frontier N = N ∩ M := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨hN.frontier_subset hx, ?_⟩
      by_contra hxM
      exact hx.2 (interior_mono hcomp (hM.isOpen_compl.interior_eq.symm ▸ hxM))
    · intro x hx
      have hc := closure_mono abH
        (mZ3 C.cMN
          C.ga5 hx)
      rw [closure_compl] at hc
      rw [frontier, hN.closure_eq]
      exact ⟨hx.1, hc⟩
  refine ⟨cW, ?_⟩
  ext x
  constructor
  · intro hxM aga
    exact (cW.symm.subset ⟨interior_subset aga, hxM⟩).2 aga
  · intro hx
    by_contra hxM
    exact hx (interior_mono hcomp (hM.isOpen_compl.interior_eq.symm ▸ hxM))
theorem rnI
    {X : Type*} [Qg X] {N M : Set X}
    (hN : IsClosed N) (hM : IsClosed M) (hcover : N ∪ M = univ)
    (hcompact : Qd (N ∩ M)) (hne : (N ∩ M).Nonempty)
    (cE8 : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) N,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_left a)
    (cWQ : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) M,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_right a) :
    frontier N = N ∩ M ∧ M = (interior N)ᶜ ∧ Nonempty (dvf N) := by
  obtain ⟨C, hpos, hneg⟩ := abVc
    hN hM hcover hcompact hne cE8 cWQ
  obtain ⟨cW, abZ⟩ := abVd hN hM hcover C hpos
  have ad6 : ∃ U : Set X, IsOpen U ∧
      ∃ H : (frontier N × Ioo (-1 : ℝ) 1) ≃ₜ U,
        (∀ x, (H (aT1 x) : X) = (x : X)) ∧
        (∀ z, (H z : X) ∈ N ↔ 0 ≤ (z.2 : ℝ)) ∧
        (∀ z, (H z : X) ∈ (interior N)ᶜ ↔ (z.2 : ℝ) ≤ 0) ∧
        ∀ z, (H z : X) ∈ frontier N ↔ (z.2 : ℝ) = 0 := by
    rw [cW]
    refine ⟨C.cxb, C.klF, C.cMN,
      C.ga5, ?_, ?_, C.iWn⟩
    · simpa only [hpos] using C.kl9
    · simpa only [hneg, abZ] using C.rea
  obtain ⟨U, hU, H, hbase, hp, hm, hz⟩ := ad6
  exact ⟨cW, abZ, rnJ hN
    (cW.symm ▸ hcompact) (cW.symm ▸ hne) hU H hbase hp hm hz⟩
theorem abVe
    {X : Type*} [Qg X] {N M : Set X}
    (hN : IsClosed N) (hM : IsClosed M) (hcover : N ∪ M = univ)
    (hcompact : Qd (N ∩ M)) (hne : (N ∩ M).Nonempty)
    (cE8 : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) N,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_left a)
    (cWQ : ∀ x : ↥(N ∩ M),
      ∃ c : Qa (↥(N ∩ M) × Ico (0 : ℝ) 1) M,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_right a)
    (dvg : ∀ x : ↥(N ∩ M), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x))
    (d0a : ∀ x : ↥(N ∩ M), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) x)) :
    ∀ T ∈ ({N, M} : Set (Set X)), ∀ x : T,
      Function.Injective (FundamentalGroup.map (VanKampen.inclusion T) x) := by
  obtain ⟨cW, abZ, ⟨C⟩⟩ :=
    rnI
      hN hM hcover hcompact hne cE8 cWQ
  have hpi : ∀ T ∈ ({N, (interior N)ᶜ} : Set (Set X)),
      ∃ hFT : frontier N ⊆ T, ∀ x : frontier N,
        Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hFT) x) := by
    rw [cW, ← abZ]
    intro T hT
    rcases hT with rfl | rfl
    · exact ⟨inter_subset_left, dvg⟩
    · exact ⟨inter_subset_right, d0a⟩
  simpa only [abZ] using C.m71 hN hpi
end PoincareMT.aY.acr
end
section
open Set amA
namespace PoincareMT.aY.acr
private noncomputable def d0c (s : unitInterval) (u : ℝ) : ℝ :=
  u + (s : ℝ) * max 0 (1 / 2 - |u|) / 2
private theorem rnM (s : unitInterval) {u : ℝ} (hu : 1 / 2 ≤ |u|) :
    d0c s u = u := by
  rw [d0c, max_eq_left (by linarith : 1 / 2 - |u| ≤ 0)]
  simp
private theorem abVv (s : unitInterval) {u : ℝ}
    (hu : u ∈ Ioo (-1 : ℝ) 1) : d0c s u ∈ Ioo (-1 : ℝ) 1 := by
  by_cases h : 1 / 2 ≤ |u|
  · simpa only [rnM s h] using hu
  · have habs : |u| < 1 / 2 := lt_of_not_ge h
    have hb : 0 ≤ 1 / 2 - |u| := by linarith
    have hm := mul_nonneg s.property.1 hb
    have hm' := mul_le_mul_of_nonneg_right s.property.2 hb
    rw [d0c, max_eq_right hb]
    constructor
    · linarith [hu.1]
    · linarith [le_abs_self u]
private theorem m8d (s : unitInterval) (u : ℝ) : u ≤ d0c s u := by
  have h := mul_nonneg s.property.1 (le_max_left 0 (1 / 2 - |u|))
  dsimp [d0c]
  linarith
private theorem abVw {u : ℝ} (hu : 0 ≤ u) :
    0 < d0c 1 u := by
  rcases eq_or_lt_of_le hu with h | h
  · subst u
    norm_num [d0c]
  · exact h.trans_le (m8d 1 u)
theorem qV7
    {X : Type*} [Qb X] [T2Space X] {S U : Set X}
    (hS : IsClosed S) (hcompact : Qd (frontier S)) (hU : IsOpen U)
    (H : (frontier S × Ioo (-1 : ℝ) 1) ≃ₜ U)
    (hbase : ∀ x, (H (aT1 x) : X) = (x : X))
    (hpos : ∀ z, (H z : X) ∈ S ↔ 0 ≤ (z.2 : ℝ))
    (hneg : ∀ z, (H z : X) ∈ (interior S)ᶜ ↔ (z.2 : ℝ) ≤ 0) :
    ∃ D : C(unitInterval × X, X),
      (∀ x, D (0, x) = x) ∧
      (∀ t, MapsTo (fun x => D (t, x)) S S) ∧
      (∀ t, MapsTo (fun x => D (t, x)) (interior S) (interior S)) ∧
      MapsTo (fun x => D (1, x)) S (interior S) := by
  classical
  let E := ↥(frontier S)
  let : CompactSpace E := isCompact_iff_compactSpace.mp hcompact
  let J := Icc (-(1 / 2) : ℝ) (1 / 2)
  let f : E × J → X := fun z => H (z.1, ⟨z.2, by
    constructor <;> linarith [z.2.property.1, z.2.property.2]⟩)
  have hf : Qf f := continuous_subtype_val.comp (H.continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
  let A : Set X := range f
  have hAc : Qd A := isCompact_range hf
  have hAU : A ⊆ U := by
    rintro x ⟨z, rfl⟩
    exact (H _).property
  let k : A → E × Ioo (-1 : ℝ) 1 := fun x => H.symm ⟨x, hAU x.property⟩
  have hk : Qf k := H.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have aCY (x : A) : (H (k x) : X) = x := by
    exact congrArg Subtype.val (H.apply_symm_apply ⟨x, hAU x.property⟩)
  have hint (z : E × Ioo (-1 : ℝ) 1) :
      (H z : X) ∈ interior S ↔ 0 < (z.2 : ℝ) := by
    have h := not_congr (hneg z)
    simpa only [mem_compl_iff, not_not, not_le] using h
  let q : unitInterval × A → E × Ioo (-1 : ℝ) 1 := fun z =>
    ((k z.2).1, ⟨d0c z.1 (k z.2).2, abVv z.1 (k z.2).2.property⟩)
  have hq : Qf q := by
    have hs : Qf (fun z : unitInterval × A => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hu : Qf (fun z : unitInterval × A => ((k z.2).2 : ℝ)) :=
      continuous_subtype_val.comp (hk.comp continuous_snd).snd
    exact ((hk.comp continuous_snd).fst.prodMk
      ((hu.add ((hs.mul (continuous_const.max (continuous_const.sub hu.abs))).div_const 2)).subtype_mk _))
  let G : C(unitInterval × A, X) :=
    ⟨fun z => H (q z), continuous_subtype_val.comp (H.continuous.comp hq)⟩
  let P : C(unitInterval × X, X) := ⟨Prod.snd, continuous_snd⟩
  have cW (s : unitInterval) (x : A) (hx : (x : X) ∈ frontier A) :
      G (s, x) = P (s, x) := by
    have habs : 1 / 2 ≤ |((k x).2 : ℝ)| := by
      by_contra h
      have hlt := lt_of_not_ge h
      let V : Set (E × Ioo (-1 : ℝ) 1) := {z | |(z.2 : ℝ)| < 1 / 2}
      have hV : IsOpen V := isOpen_lt
        (continuous_subtype_val.comp continuous_snd).abs continuous_const
      let g : E × Ioo (-1 : ℝ) 1 → X := fun z => H z
      have hg : Topology.IsOpenEmbedding g :=
        hU.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
      have hVA : g '' V ⊆ A := by
        rintro y ⟨z, hz, rfl⟩
        have hz' := abs_lt.mp (show |(z.2 : ℝ)| < 1 / 2 from hz)
        refine ⟨(z.1, ⟨z.2, ⟨hz'.1.le, hz'.2.le⟩⟩), ?_⟩
        rfl
      have hxV : (x : X) ∈ g '' V := ⟨k x, hlt, aCY x⟩
      exact hx.2 ((hg.isOpenMap V hV).subset_interior_iff.mpr hVA hxV)
    change (H ((k x).1, ⟨d0c s (k x).2, _⟩) : X) = x
    trans (H (k x) : X)
    · apply congrArg (fun z => (H z : X))
      exact Prod.ext rfl (Subtype.ext (rnM s habs))
    · exact aCY x
  obtain ⟨D, hinner, o9⟩ :=
    ContinuousMap.e4J hAc.isClosed G P cW
  have hzero (x : X) : D (0, x) = x := by
    by_cases hx : x ∈ A
    · rw [hinner 0 ⟨x, hx⟩]
      change (H ((k ⟨x, hx⟩).1, ⟨d0c 0 (k ⟨x, hx⟩).2, _⟩) : X) = x
      trans (H (k ⟨x, hx⟩) : X)
      · apply congrArg (fun z => (H z : X))
        exact Prod.ext rfl (Subtype.ext (by simp [d0c]))
      · exact aCY ⟨x, hx⟩
    · exact o9 0 x (fun h => hx (interior_subset h))
  have hpres (s : unitInterval) : MapsTo (fun x => D (s, x)) S S := by
    intro x hxS
    change D (s, x) ∈ S
    by_cases hx : x ∈ A
    · rw [hinner s ⟨x, hx⟩]
      apply (hpos (q (s, ⟨x, hx⟩))).mpr
      have hu : 0 ≤ ((k ⟨x, hx⟩).2 : ℝ) :=
        (hpos (k ⟨x, hx⟩)).mp ((aCY ⟨x, hx⟩).symm ▸ hxS)
      exact hu.trans (m8d s _)
    · rw [o9 s x (fun h => hx (interior_subset h))]
      exact hxS
  have f7z (s : unitInterval) :
      MapsTo (fun x => D (s, x)) (interior S) (interior S) := by
    intro x hxS
    change D (s, x) ∈ interior S
    by_cases hx : x ∈ A
    · rw [hinner s ⟨x, hx⟩]
      apply (hint (q (s, ⟨x, hx⟩))).mpr
      have hu : 0 < ((k ⟨x, hx⟩).2 : ℝ) :=
        (hint (k ⟨x, hx⟩)).mp ((aCY ⟨x, hx⟩).symm ▸ hxS)
      exact hu.trans_le (m8d s _)
    · rw [o9 s x (fun h => hx (interior_subset h))]
      exact hxS
  refine ⟨D, hzero, hpres, f7z, ?_⟩
  intro x hxS
  change D (1, x) ∈ interior S
  by_cases hx : x ∈ A
  · rw [hinner 1 ⟨x, hx⟩]
    apply (hint (q (1, ⟨x, hx⟩))).mpr
    apply abVw
    exact (hpos (k ⟨x, hx⟩)).mp ((aCY ⟨x, hx⟩).symm ▸ hxS)
  · rw [o9 1 x (fun h => hx (interior_subset h))]
    change x ∈ interior S
    by_contra aga
    have hxF : x ∈ frontier S := by
      rw [frontier, hS.closure_eq]
      exact ⟨hxS, aga⟩
    apply hx
    refine ⟨(⟨x, hxF⟩, ⟨0, by constructor <;> norm_num [J]⟩), ?_⟩
    exact hbase ⟨x, hxF⟩
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "W" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {N : Set X} {j : V2 → X}
theorem rn3 (P : uY e N j)
    (s : ℝ) {t : ℝ} (ht : t ∈ I) :
    e5 e (fun z : W => P.map (z.1, t)) (D ×ˢ ({s} : Set ℝ)) := by
  obtain ⟨K, hK, hKS⟩ := fuF s
  let A : W →ᴬ[ℝ] W :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
      (ContinuousAffineMap.const ℝ W t)
  have hA : fF A K.space :=
    ⟨K, hK, rfl, K.wY A⟩
  have hmap : MapsTo A K.space (D ×ˢ I) := fun _ hz => ⟨(hKS.subset hz).1, ht⟩
  have h := P.polyhedral.afH K hK hA hmap
  change e5 e (fun z : W => P.map (z.1, t)) K.space at h
  exact hKS ▸ h
theorem abVX (P : uY e N j)
    (he : j3 e N) (q : W → X) {l u : ℝ} (hlu : l < u)
    (jG : ∀ z ∈ Q, q (z, l) = P.map (z, (1 / 2 : ℝ)))
    (j4 : ∀ z ∈ Q, q (z, u) = P.map (z, -(1 / 2 : ℝ)))
    (hq : e5 e q (Q ×ˢ Icc l u)) :
    e5 e (P.cxj q l u) (aWM l u) := by
  let f := P.cxj q l u
  have hl : e5 e f (D ×ˢ ({l} : Set ℝ)) :=
    (P.rn3 l (t := 1 / 2) (by norm_num)).congr (by
      intro z hz
      have hz' : z = (z.1, l) := Prod.ext rfl hz.2
      change P.map (z.1, (1 / 2 : ℝ)) = P.cxj q l u z
      rw [hz', P.ejl])
  have hu : e5 e f (D ×ˢ ({u} : Set ℝ)) :=
    (P.rn3 u (t := -(1 / 2)) (by norm_num)).congr (by
      intro z hz
      have hz' : z = (z.1, u) := Prod.ext rfl hz.2
      change P.map (z.1, -(1 / 2 : ℝ)) = P.cxj q l u z
      rw [hz', P.ejm q hlu])
  have ayS : e5 e f (Q ×ˢ Icc l u) :=
    hq.congr (fun z hz => (P.fx2 q hlu jG j4 z hz.1).symm)
  have hS : aWM l u =
      (Q ×ˢ Icc l u) ∪ ((D ×ˢ ({l} : Set ℝ)) ∪ (D ×ˢ ({u} : Set ℝ))) := by
    ext z
    simp only [aWM, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  have hcl : IsClosed (D ×ˢ ({l} : Set ℝ)) := isClosed_closedBall.prod isClosed_singleton
  have hcu : IsClosed (D ×ˢ ({u} : Set ℝ)) := isClosed_closedBall.prod isClosed_singleton
  have hc : Qi f (aWM l u) := by
    rw [hS]
    exact ayS.continuousOn.union_of_isClosed
      (hl.continuousOn.union_of_isClosed hu.continuousOn hcl hcu)
      (isClosed_sphere.prod isClosed_Icc) (hcl.union hcu)
  obtain ⟨K, hK, hKS⟩ := fuG hlu
  obtain ⟨J0, hJ0, dvi⟩ := dvh hlu
  obtain ⟨J1, hJ1, ejo⟩ := fuF l
  obtain ⟨J2, hJ2, ejp⟩ := fuF u
  let J : Option Bool → SimplicialComplex ℝ W
    | none => J0
    | some false => J1
    | some true => J2
  have hJ (i : Option Bool) : (J i).faces.Finite := by
    rcases i with _ | b
    · exact hJ0
    · cases b
      · exact hJ1
      · exact hJ2
  have hPL (i : Option Bool) : e5 e f (J i).space := by
    rcases i with _ | b
    · exact dvi.symm ▸ ayS
    · cases b
      · exact ejo.symm ▸ hl
      · exact ejp.symm ▸ hu
  have hcover : K.space ⊆ ⋃ i, (J i).space := by
    intro z hz
    rcases hS.subset (hKS.subset hz) with ayS | hl | hu
    · exact mem_iUnion.mpr ⟨none, dvi.symm.subset ayS⟩
    · exact mem_iUnion.mpr ⟨some false, ejo.symm.subset hl⟩
    · exact mem_iUnion.mpr ⟨some true, ejp.symm.subset hu⟩
  exact hKS ▸ dJD he.cover he.compatible K hK J hJ
    (hKS.symm ▸ hc) hPL hcover
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
def v7 (phi : C(H, H)) (theta : C) : Set X :=
  Subtype.val '' {x : R | aZi phi (aoO (Fin 1) (Fin 2) L x) = theta}
theorem bw0 (phi : C(H, H)) (theta : C) :
    v7 phi theta ⊆ R := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property
theorem beJ (phi : C(H, H)) (theta : C) (x : R) :
    (x : X) ∈ v7 phi theta ↔
      aZi phi (aoO (Fin 1) (Fin 2) L x) = theta := by
  constructor
  · rintro ⟨y, hy, heq⟩
    exact (Subtype.ext heq : y = x) ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.ab9m (P : uY e R j)
    (hR : Qd R) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw)) :
    closure (interior P.vY) = P.vY := by
  obtain ⟨hK, hint, _, adq, _, _⟩ := P.a9y hR hopen
  have hC : IsClosed P.wR :=
    (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed
  apply Subset.antisymm
  · exact closure_minimal interior_subset hK.isClosed
  · intro x hx
    by_cases hxC : x ∈ P.wR
    · exact P.ab9n hR hopen (adq.subset ⟨hxC, hx⟩)
    · have hxR : x ∈ R := hx.1
      have an3 : x ∈ closure (interior R) := he.aJn.symm.subset hxR
      have hset : P.wRᶜ ∩ interior R = interior P.vY := by
        rw [hint]
        ext y
        exact and_comm
      rw [← hset]
      exact hC.isOpen_compl.inter_closure ⟨hxC, an3⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.cdw
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
open Classical in
theorem acBw {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 4 * 16)
    (he0 : j3 e ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b))
    (boM : frontier ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b) =
      (rG phi) ⁻¹' {(a : C0), (b : C0)}) :
        let f := q5 phi
        let Q := afz.trans ahg
        let q := rG phi
        let R := q ⁻¹' AddCircle.nV (4 * 16) a b
        let S := q ⁻¹' {(a : C0), (b : C0)}
        IsCompact (q ⁻¹' {(a : C0)}) ∧ (q ⁻¹' {(a : C0)}).Nonempty ∧
        IsCompact (q ⁻¹' {(b : C0)}) ∧ (q ⁻¹' {(b : C0)}).Nonempty ∧
        Disjoint (q ⁻¹' {(a : C0)}) (q ⁻¹' {(b : C0)}) ∧
        IsCompact R ∧ j3 e R ∧ frontier R = S ∧
        IsCompact (interior R)ᶜ ∧ j3 e (interior R)ᶜ ∧
        frontier (interior R)ᶜ = S ∧
        (interior R).Nonempty ∧ (interior (interior R)ᶜ).Nonempty ∧
        ∀ U : Set X0, IsOpen U → S ⊆ U →
          ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
            (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X0),
            L.faces.Finite ∧
            e5 e c (L.space ×ˢ Icc (-1 : ℝ) 1) ∧
            Topology.IsEmbedding
              (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
            (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
            (∀ z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)),
              (c z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
              (c z ∈ R ↔ 0 ≤ (z : (s → ℝ × V3) × ℝ).2) ∧
              (c z ∈ (interior R)ᶜ ↔ (z : (s → ℝ × V3) × ℝ).2 ≤ 0)) ∧
            ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
              MapsTo c (L.space ×ˢ Icc (-delta) delta) U ∧
              (∀ eps : ℝ, 0 < eps → eps ≤ delta →
                IsOpen (c '' (L.space ×ˢ Ioo (-eps) eps))) ∧
              ∀ r : ℝ, 0 < r → 2 * r < delta →
                ∃ (D : C(unitInterval × X0, X0)) (w : C(unitInterval × X0, ℝ))
                  (G : C(unitInterval × X0, X0)),
                  (∀ y : X0, D (0, y) = y) ∧
                  (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                    z ∈ L.space ×ˢ Icc (-delta) delta →
                    D (t, c z) = c (z.1, aH4.move r t z.2)) ∧
                  (∀ (t : unitInterval) (y : X0),
                    y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → D (t, y) = y) ∧
                  (∀ (t : unitInterval) (y : X0), y ∈ S → D (t, y) = y) ∧
                  (∀ (t : unitInterval) (y : X0), y ∉ U → D (t, y) = y) ∧
                  (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                    D (t, c (x, 0)) = c (x, 0)) ∧
                  (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                    z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → D (t, c z) = c z) ∧
                  (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                    D (1, c z) = c (z.1, 0)) ∧
                  (∀ y : X0, w (0, y) = 0) ∧
                  (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                    z ∈ L.space ×ˢ Icc (-delta) delta →
                    w (t, c z) = (t : ℝ) * (if q (c (z.1, 0)) = (a : C0) then 1 else -1) *
                      aH4.displacement r z.2) ∧
                  (∀ (t : unitInterval) (y : X0),
                    y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → w (t, y) = 0) ∧
                  (∀ (t : unitInterval) (y : X0), y ∈ S → w (t, y) = 0) ∧
                  (∀ (t : unitInterval) (y : X0), y ∉ U → w (t, y) = 0) ∧
                  (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                    w (t, c (x, 0)) = 0) ∧
                  (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                    z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → w (t, c z) = 0) ∧
                  (∀ (t : unitInterval) (y : X0), |w (t, y)| ≤ r) ∧
                  (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                    (q (c (z.1, 0)) = (a : C0) → w (1, c z) = z.2) ∧
                    (q (c (z.1, 0)) = (b : C0) → w (1, c z) = -z.2)) ∧
                  (∀ (t : unitInterval) (y : X0),
                    G (t, y) = bzv (w (t, y), f (D (t, y)))) ∧
                  (∀ y : X0, G (0, y) = f y) ∧
                  (∀ (t : unitInterval) (y : X0), y ∈ S → G (t, y) = f y) ∧
                  (∀ (t : unitInterval) (y : X0), y ∉ U → G (t, y) = f y) ∧
                  (∀ (t : unitInterval) (y : X0),
                    y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → G (t, y) = f y) ∧
                  ∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                    Q (G (1, c z)) = ((Q (f (c (z.1, 0)))).1,
                      q (c (z.1, 0)) +
                        (((if q (c (z.1, 0)) = (a : C0) then 1 else -1) * z.2 : ℝ) : C0)) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let f := q5 phi
  let Q := afz.trans ahg
  let q := rG phi
  obtain ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, acg⟩ :=
    acBx e d hd phi jw F a b ha hab hb he0 boM
  have habq : (a : C0) ≠ (b : C0) := by
    intro heq
    obtain ⟨y, hy⟩ := hna
    have hya : q y = (a : C0) := hy
    have hyb : y ∈ q ⁻¹' {(b : C0)} := hya.trans heq
    exact disjoint_left.mp hdisjoint hy hyb
  refine ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, ?_⟩
  intro U hU hSU
  obtain ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hopen, hsource⟩ := acg U hU hSU
  refine ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hopen, ?_⟩
  intro r hr oT
  obtain ⟨D, asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX⟩ :=
    hsource r hr oT
  have b9Q : delta ≤ 1 := by linarith
  have hsub : L.space ×ˢ Icc (-delta) delta ⊆ L.space ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, (neg_le_neg b9Q).trans hz.2.1, hz.2.2.trans b9Q⟩
  have cQ : Topology.IsEmbedding
      (fun z : (L.space ×ˢ Icc (-delta) delta : Set ((s → ℝ × V3) × ℝ)) => c z) :=
    hi.comp (Topology.IsEmbedding.inclusion hsub)
  have zW : ∀ x ∈ L.space, q (c (x, 0)) ∈ ({(a : C0), (b : C0)} : Set C0) := by
    intro x hx
    have hzero : c (x, 0) = (HB ⟨x, hx⟩ : X0) := hbase ⟨x, hx⟩
    rw [hzero]
    exact cW.subset (HB ⟨x, hx⟩).property
  obtain ⟨w, ara, cM9, aZh, cLD, cMH, a8M, cyn⟩ :=
    aH4.acaf L hL hr oT c
      (hc.continuousOn.mono hsub) cQ (hopen delta hdelta le_rfl)
      q (a : C0) (b : C0) habq zW
  have hwS (t : unitInterval) (y : X0)
      (hy : y ∈ q ⁻¹' {(a : C0), (b : C0)}) : w (t, y) = 0 := by
    have auv := cW.symm.subset hy
    let x : L.space := HB.symm ⟨y, auv⟩
    have hcy : c ((x : s → ℝ × V3), 0) = y :=
      (hbase x).trans (congrArg Subtype.val (HB.apply_symm_apply ⟨y, auv⟩))
    rw [← hcy]
    exact cLD t x x.property
  have b5C (t : unitInterval) (y : X0) (hy : y ∉ U) : w (t, y) = 0 := by
    apply aZh t y
    rintro ⟨z, hz, hzy⟩
    apply hy
    rw [← hzy]
    exact hcU ⟨hz.1, (neg_le_neg oT.le).trans hz.2.1.le,
      hz.2.2.le.trans oT.le⟩
  let G : C(unitInterval × X0, X0) :=
    ⟨fun z => bzv (w z, f (D z)),
      bzv.continuous.comp
        (w.continuous.prodMk (f.continuous.comp D.continuous))⟩
  have bsS (t : unitInterval) (y : X0) :
      G (t, y) = bzv (w (t, y), f (D (t, y))) := rfl
  refine ⟨D, w, G, asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, ?_, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, ?_, ?_, ?_, ?_, ?_⟩
  · intro t z hz
    by_cases hqa : rG phi (c (z.1, 0)) = (a : C0)
    · simpa only [q, if_pos hqa] using cM9 t z hz
    · simpa only [q, if_neg hqa] using cM9 t z hz
  · intro y
    rw [bsS, ara, asP, gX1]
  · intro t y hy
    rw [bsS, hwS t y hy, hDS t y hy, gX1]
  · intro t y hy
    rw [bsS, b5C t y hy, bDS t y hy, gX1]
  · intro t y hy
    rw [bsS, aZh t y hy, b2u t y hy, gX1]
  · intro z hz
    have hw : w (1, c z) =
        (if q (c (z.1, 0)) = (a : C0) then 1 else -1) * z.2 := by
      by_cases hqa : q (c (z.1, 0)) = (a : C0)
      · simpa [hqa] using (cyn z hz).1 hqa
      · have hqb : q (c (z.1, 0)) = (b : C0) := by
          rcases zW z.1 hz.1 with h | h
          · exact (hqa h).elim
          · exact h
        simpa [hqa] using (cyn z hz).2 hqb
    have hnormal : (Q (f (c (z.1, 0)))).2 = q (c (z.1, 0)) :=
      bw3 phi (c (z.1, 0))
    rw [bsS, bIX z hz, fyi, hw, hnormal]
end PoincareMT.aY.cdw
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval wZ
namespace Geometry.SimplicialComplex
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Rim" => Set.ofPred (fun z : P2 => depth 8 z = -1 ∨ depth 8 z = 1)
theorem acx2
    (B K : SimplicialComplex ℝ V3) (hB : B.faces.Finite) (hKB : K ≤ B)
    {q : V3 → P2} (hq : B.n9 q) (hqi : InjOn q B.space)
    (hqD : MapsTo q B.space Ann)
    (cMh : ∀ z ∈ B.space, z ∈ K.space ↔ q z ∈ Rim)
    (edge : Finset V3) (u6 : edge ∈ K.faces) (he2 : edge.card = 2)
    (z : V3) (hze : z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)))
    (hclosure : q z ∈ closure (interior (q '' B.space))) :
    ∃ face ∈ B.faces, edge ⊆ face ∧ face.card = 3 ∧
      (∀ other ∈ B.faces, edge ⊆ other → other ⊆ face) ∧
      ∀ O : Set V3, IsOpen O → z ∈ O →
        ∃ V : Set V3, IsOpen V ∧ z ∈ V ∧ V ⊆ O ∧
          ∀ x ∈ V, x ∈ B.space ↔ x ∈ convexHull ℝ (face : Set V3) := by
  classical
  have heB := hKB u6
  have hzK := K.convexHull_subset_space u6 (intrinsicInterior_subset hze)
  have hzB := zV hKB hzK
  have mPF : q z ∈ Rim := (cMh z hzB).mp hzK
  let N := hq.afc hqi
  have hN : N.faces.Finite := hq.apx hqi hB
  have hNs : N.space = q '' B.space := hq.akX hqi
  have hND : N.space ⊆ Ann := by
    rw [hNs]
    rintro _ ⟨x, hx, rfl⟩
    exact hqD hx
  have hqz : q z ∈ closure (interior N.space) := hNs.symm ▸ hclosure
  have n8 (u : Finset V3) (hu : u ∈ B.faces) : u.image q ∈ N.faces :=
    (hq.aNm hqi (B.subset_space hu)).mpr hu
  have hcard (u : Finset V3) (hu : u ∈ B.faces) : (u.image q).card = u.card :=
    Finset.card_image_iff.mpr (hqi.mono (B.subset_space hu))
  have bH1 : q z ∈ intrinsicInterior ℝ (convexHull ℝ (edge.image q : Set P2)) := by
    obtain ⟨a, ha⟩ := hq edge heB
    have hai : InjOn a (convexHull ℝ (edge : Set V3)) := by
      intro x hx y hy hxy
      exact hqi (B.convexHull_subset_space heB hx) (B.convexHull_subset_space heB hy)
        ((ha hx).trans (hxy.trans (ha hy).symm))
    have hspan := a.toAffineMap.bYI
      (convex_convexHull ℝ (edge : Set V3)) ⟨z, intrinsicInterior_subset hze⟩ hai
    rw [Finset.coe_image, ← hq.image_convexHull heB, ha.image_eq,
      ha (intrinsicInterior_subset hze), ← intrinsicClosure_sdiff_intrinsicFrontier]
    refine ⟨subset_intrinsicClosure (mem_image_of_mem a (intrinsicInterior_subset hze)), ?_⟩
    intro afW
    have mPH := a.toAffineMap.dtp
      (convexHull ℝ (edge : Set V3)) hspan
    obtain ⟨y, hy, hyz⟩ := mPH.subset afW
    have iNN : y ∈ affineSpan ℝ (convexHull ℝ (edge : Set V3)) :=
      intrinsicClosure_subset_affineSpan (by
        rw [← intrinsicClosure_sdiff_intrinsicInterior] at hy
        exact hy.1)
    have heq : y = z := hspan iNN
      (subset_affineSpan ℝ _ (intrinsicInterior_subset hze)) hyz
    rw [heq, ← intrinsicClosure_sdiff_intrinsicInterior] at hy
    exact hy.2 hze
  obtain ⟨mPI, cEy, fuS, iQ4⟩ :=
    N.ftb hN hqz
  change mPI ∈ (hq.afc hqi).faces at cEy
  rw [hq.aq0 hqi] at cEy
  obtain ⟨face, cpB, rfl⟩ := cEy
  have dgV : face.card = 3 := by
    rw [hcard face cpB] at fuS
    simpa using fuS
  have e1O : z ∈ convexHull ℝ (face : Set V3) := by
    rw [Finset.coe_image, ← hq.image_convexHull cpB] at iQ4
    obtain ⟨y, hy, hyz⟩ := iQ4
    exact hqi (B.convexHull_subset_space cpB hy) hzB hyz ▸ hy
  have hef : edge ⊆ face := B.aIr heB cpB hze e1O
  have hunique (other : Finset V3) (abZ : other ∈ B.faces)
      (heo : edge ⊆ other) (ho3 : other.card = 3) : other = face := by
    by_contra hne
    have mPJ : other.image q ≠ face.image q := by
      intro heq
      apply hne
      apply Finset.coe_injective
      apply (hqi.image_eq_image_iff (B.subset_space abZ) (B.subset_space cpB)).mp
      exact (Finset.coe_image.symm.trans
        (congrArg (fun a : Finset P2 => (a : Set P2)) heq)).trans Finset.coe_image
    have hinterior := N.fte
      (by rw [hcard edge heB, he2]; simp)
      (n8 other abZ) (n8 face cpB)
      (by rw [hcard other abZ, ho3]; simp)
      (by rw [hcard face cpB, dgV]; simp)
      (Finset.image_subset_image heo) (Finset.image_subset_image hef) mPJ bH1
    have mPK : q z ∈ frontier Ann :=
      (PoincareMT.aY.dO.Annuli.bzm _).mpr mPF
    exact mPK.2 (interior_mono hND hinterior)
  have aJ2 (other : Finset V3) (abZ : other ∈ B.faces)
      (heo : edge ⊆ other) : other ⊆ face := by
    have j4 : other.card ≤ 3 := by
      simpa using hq.cwR hqi abZ
    have jG := Finset.card_le_card heo
    by_cases htwo : other.card = 2
    · have heq : edge = other := Finset.eq_of_subset_of_card_le heo (by omega)
      exact heq ▸ hef
    · have aGy : other.card = 3 := by omega
      rw [hunique other abZ heo aGy]
  refine ⟨face, cpB, hef, dgV, aJ2, ?_⟩
  intro O hO hzO
  obtain ⟨V, hV, hzV, o7⟩ := B.dXP
    hB heB cpB cpB (fun u hu heu => Or.inl (aJ2 u hu heu)) hze
  refine ⟨V ∩ O, hV.inter hO, ⟨hzV, hzO⟩, inter_subset_right, ?_⟩
  intro x hx
  simpa only [union_self] using o7 x hx.1
end Geometry.SimplicialComplex
namespace Geometry.aaU.bbC
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Rim" => Set.ofPred (fun z : P2 => depth 8 z = -1 ∨ depth 8 z = 1)
variable {U M ι : Type*} [Qc U] [Qe ℝ U]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}
  {step : Step s t} {j : P2 → t.Carrier} {R wS : Set M}
  {a b : Ann} {W : Set s.Carrier} {ε : ℝ}
  (A : bbC step j R wS a b W ε)
theorem acx3 (hj : e5 t.charts j Ann) :
    ∃ B K : SimplicialComplex ℝ V3,
      B.faces.Finite ∧ K.faces.Finite ∧ K ≤ B ∧ A.dvH ≤ K ∧
      K.vertices = A.motion.map 1 '' A.dvG.vertices ∧
      B.space = A.motion.map 1 '' A.source.space ∧
      K.space = A.motion.map 1 '' A.boundary.space ∧
      K.space = B.space ∩ {z | (A.coordinates z).1.1 = 0} ∧
      B.n9 (A.parameter ∘ (A.motion.map 1).symm) ∧
      InjOn (A.parameter ∘ (A.motion.map 1).symm) B.space ∧
      MapsTo (A.parameter ∘ (A.motion.map 1).symm) B.space Ann ∧
      (∀ z ∈ B.space, z ∈ K.space ↔ (A.parameter ∘ (A.motion.map 1).symm) z ∈ Rim) ∧
      ∀ edge ∈ K.faces, edge.card = 2 → ∀ z,
        z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)) →
        z ∈ interior A.support.space →
        ∃ face ∈ B.faces, edge ⊆ face ∧ face.card = 3 ∧
          (∀ other ∈ B.faces, edge ⊆ other → other ⊆ face) ∧
          ∀ O : Set V3, IsOpen O → z ∈ O →
            ∃ V : Set V3, IsOpen V ∧ z ∈ V ∧ V ⊆ O ∩ interior A.support.space ∧
              ∀ x ∈ V, x ∈ B.space ↔ x ∈ convexHull ℝ (face : Set V3) := by
  obtain ⟨B, K, hB, hK, hKB, nT, _, _, aeu, hBs, hKs, oW,
    hq, hqi, hqD, cMh⟩ := A.acx4
  refine ⟨B, K, hB, hK, hKB, nT, aeu, hBs, hKs, oW,
    hq, hqi, hqD, cMh, ?_⟩
  intro edge u6 he2 z hze hzJ
  have hzB := SimplicialComplex.zV hKB
    (K.convexHull_subset_space u6 (intrinsicInterior_subset hze))
  have hinv : (A.motion.map 1).symm z ∈ A.source.space := by
    obtain ⟨x, hx, rfl⟩ := hBs.subset hzB
    simpa only [(A.motion.map 1).symm_apply_apply] using hx
  have mPG : (A.motion.map 1).symm z ∈ interior A.support.space := by
    have hi := ((A.motion.map 1).image_interior A.support.space).trans
      (congrArg interior (A.motion.carrier 1))
    obtain ⟨x, hx, rfl⟩ := hi.symm.subset hzJ
    simpa only [(A.motion.map 1).symm_apply_apply] using hx
  have himage : (A.parameter ∘ (A.motion.map 1).symm) '' B.space =
      A.parameter '' A.source.space := by
    rw [hBs, image_image]
    congr 1
    funext x
    exact congrArg A.parameter ((A.motion.map 1).symm_apply_apply x)
  have hclosure : (A.parameter ∘ (A.motion.map 1).symm) z ∈
      closure (interior ((A.parameter ∘ (A.motion.map 1).symm) '' B.space)) := by
    rw [himage]
    exact A.acx5 hj _ hinv mPG
  obtain ⟨face, hf, hef, hf3, aJ2, acP⟩ :=
    SimplicialComplex.acx2 B K hB hKB hq hqi
      hqD cMh edge u6 he2 z hze hclosure
  refine ⟨face, hf, hef, hf3, aJ2, ?_⟩
  intro O hO hzO
  exact acP (O ∩ interior A.support.space) (hO.inter isOpen_interior) ⟨hzO, hzJ⟩
end Geometry.aaU.bbC
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
private theorem acyp
    {E : Type*} [Qb E] {A B T : Set E}
    (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B)
    (hT : IsPreconnected T) (hcover : T ⊆ A ∪ B)
    (nZ : (T ∩ A).Nonempty) : T ⊆ A := by
  intro x hx
  rcases hcover hx with ha | hb
  · exact ha
  · obtain ⟨z, _, hzA, hzB⟩ :=
      isPreconnected_closed_iff.mp hT A B hA hB hcover nZ ⟨x, hx, hb⟩
    exact (disjoint_left.mp hdis hzA hzB).elim
theorem gd0
    {E : Type*} [Qc E] [Qe ℝ E]
    {c : (ℝ × ℝ) → E} {Q₀ Q₁ : Set E}
    (hc : Qi c source)
    (hQ₀ : IsClosed Q₀) (hQ₁ : IsClosed Q₁) (hdis : Disjoint Q₀ Q₁)
    (cW : ∀ p ∈ source, c p ∈ Q₀ ∪ Q₁ ↔ p.1 = 0 ∨ p.1 = 1)
    (h0 : c (0, 0) ∈ Q₀) (h1 : c (1, 0) ∈ Q₁) :
    (∀ p ∈ source, c p ∈ Q₀ ↔ p.1 = 0) ∧
    (∀ p ∈ source, c p ∈ Q₁ ↔ p.1 = 1) := by
  have j6 (t : ℝ) (ht : t = 0 ∨ t = 1) {A B : Set E}
      (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
      (heq : A ∪ B = Q₀ ∪ Q₁) (hcenter : c (t, 0) ∈ A) :
      ∀ y ∈ Icc (-1 : ℝ) 1, c (t, y) ∈ A := by
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    let g : Icc (-1 : ℝ) 1 → E := fun y => c (t, y)
    have hg : Qf g := hc.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) (fun y => ⟨htI, y.property⟩)
    let : Ql (Icc (-1 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have hconn : IsPreconnected (g '' univ) := isPreconnected_univ.image g hg.continuousOn
    have hcover : g '' univ ⊆ A ∪ B := by
      rintro _ ⟨y, _, rfl⟩
      rw [heq]
      exact (cW (t, y) ⟨htI, y.property⟩).mpr ht
    have hsub := acyp hA hB hd hconn hcover
      (show ((g '' univ) ∩ A).Nonempty from
        ⟨c (t, 0), ⟨⟨0, by norm_num⟩, mem_univ _, rfl⟩, hcenter⟩)
    intro y hy
    exact hsub ⟨⟨y, hy⟩, mem_univ _, rfl⟩
  have ceR := j6 0 (Or.inl rfl) hQ₀ hQ₁ hdis rfl h0
  have c13 := j6 1 (Or.inr rfl) hQ₁ hQ₀ hdis.symm (union_comm _ _) h1
  constructor
  · intro p hp
    constructor
    · intro h
      rcases (cW p hp).mp (Or.inl h) with ht | ht
      · exact ht
      · exact (disjoint_left.mp hdis h (by simpa only [← ht, Prod.eta] using c13 p.2 hp.2)).elim
    · intro ht
      simpa only [← ht, Prod.eta] using ceR p.2 hp.2
  · intro p hp
    constructor
    · intro h
      rcases (cW p hp).mp (Or.inr h) with ht | ht
      · exact (disjoint_left.mp hdis (by simpa only [← ht, Prod.eta] using ceR p.2 hp.2) h).elim
      · exact ht
    · intro ht
      simpa only [← ht, Prod.eta] using c13 p.2 hp.2
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
theorem aes.acsr
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {S T R : Set X} {y : X}
    (C : aes e S T y true)
    (hR : ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔
      0 ≤ (C.coordinates z).1.2) : y ∈ frontier R := by
  have hh := (C.f60 hR (C.chart y) C.bnt).mpr
    (by rw [C.center_zero]; rfl)
  simpa only [C.chart.left_inv C.a3y] using hh
theorem acrQ
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (Source K : SimplicialComplex ℝ V2) (axH : Source.faces.Finite) (hK : K.faces.Finite)
    (hKs : K.space = Ann)
    {f g : V2 → X} (hf : e5 e f Source.space)
    (hg : e5 e g K.space) (hfi : InjOn f Source.space) (hgi : InjOn g K.space)
    (R : Set X) (hgR : MapsTo g K.space R)
    (kZ : ∀ x ∈ K.space, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (fq : ∀ x ∈ frontier Ann, g x ∈ f '' Source.space →
      ∃ C : aes e (f '' Source.space) (g '' K.space) (g x) true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2)
    {Z : Set X} (hZ : IsClosed Z) (hZT : Disjoint Z (g '' K.space)) :
    ∃ (c : ℝ) (N L : SimplicialComplex ℝ V2) (H : X ≃ₜ X),
      0 < c ∧ N.faces.Finite ∧ N.aqi K ∧ L ≤ N ∧
      L.space = Ann ∩ {x | bVk x ≤ c} ∧ frontier Ann ⊆ L.space ∧
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      H ⁻¹' (g '' K.space) = g '' K.space ∧ H ⁻¹' R = R ∧ EqOn H id Z ∧
      Disjoint (H '' (f '' Source.space)) (g '' (N.vertices ∩ L.space)) ∧
      (∀ a ∈ N.faces, a.card = 2 →
        convexHull ℝ (a : Set V2) ⊆ Ann ∩ {x | bVk x = c} →
        (H '' (f '' Source.space) ∩ (g '' convexHull ℝ (a : Set V2))).Finite ∧
          apP e (H '' (f '' Source.space)) N g a) ∧
      (∀ p ∈ N.vertices, ∃ B : Qa X V3,
        MapsTo g (N.jZ p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (N.jZ p).n9 (B ∘ g)) ∧
      (∀ s ∈ N.faces, s ∉ L.faces →
        ∃ (B : Qa X V3) (A : V2 →ᴬ[ℝ] V3),
          (∀ i, (e i).symm.trans B ∈ jz V3) ∧
          Disjoint B.source (frontier R) ∧ MapsTo g (convexHull ℝ (s : Set V2)) B.source ∧
          EqOn (B ∘ g) A (convexHull ℝ (s : Set V2))) ∧
      (∀ x ∈ frontier Ann, g x ∈ H '' (f '' Source.space) →
        ∃ C : aes e (H '' (f '' Source.space)) (g '' K.space) (g x) true,
          ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) ∧
      ∀ x ∈ L.space, x ∈ interior Ann → g x ∈ H '' (f '' Source.space) →
        Nonempty (aes e (H '' (f '' Source.space)) (g '' K.space) (g x) false) := by
  classical
  have hcompact := K.adC hK
  have aq5 : Qd Ann := hKs ▸ hcompact
  have bw5 : frontier Ann ⊆ K.space := aq5.isClosed.frontier_subset.trans hKs.symm.subset
  have hclosed : IsClosed (f '' Source.space) :=
    ((Source.adC axH).image_of_continuousOn hf.continuousOn).isClosed
  obtain ⟨b, hb, _, hinterior⟩ := acsh
    hcompact hclosed hg.continuousOn kZ (by
      intro x hx hxf
      obtain ⟨C, hC⟩ := fq x hx.2 hxf
      exact ⟨C, C.f60 hC⟩)
    i2G.continuousOn
    (fun x hx => rAf (hKs.subset hx))
    (fun x hx => gei (hKs.subset hx)) zero_lt_one
  obtain ⟨c, J, M, hc, hcb, hJ, hJK, hJs, hMJ, hM, hMs, fx5, kL,
      hfinite, ac6, q7⟩ :=
    acsm he Source K axH hK hKs hf hg hfi hgi
      (frontier R) isClosed_frontier (fun x hx => (kZ x hx).mp)
      (fun x hx hxf => ⟨(fq x hx hxf).choose⟩) hb
  obtain ⟨W₀, hW₀, acss, rAg, ej4⟩ := acst
    hcompact hg.continuousOn hgi hgR kZ i2G hc hcb
    (fun x hx => gei (hKs.subset hx))
    (fun x hx => fq x hx.2) hinterior
  let W := W₀ ∩ Zᶜ
  have hW : IsOpen W := hW₀.inter hZ.isOpen_compl
  have gDN : g '' K.space ⊆ Zᶜ := fun y hy hz => disjoint_left.mp hZT hz hy
  have cRK : g '' (K.space ∩ {x | bVk x ≤ c}) ⊆ W :=
    fun y hy => ⟨acss hy, gDN (image_mono inter_subset_left hy)⟩
  have acsu : g '' (K.space ∩ {x | bVk x = c}) ⊆ W ∩ interior R :=
    fun y hy => ⟨⟨(rAg hy).1, gDN (image_mono inter_subset_left hy)⟩, (rAg hy).2⟩
  have ko := fun y hyS hyT (hyW : y ∈ W) => ej4 y hyS hyT hyW.1
  let P := Ann ∩ {x | bVk x = c}
  have hP : IsClosed P := aq5.isClosed.inter
    (isClosed_eq i2G continuous_const)
  have hPJ : P ⊆ J.space := inter_subset_left.trans hJs.symm.subset
  have hPK : P ⊆ K.space := inter_subset_left.trans hKs.symm.subset
  have hQW : g '' M.space ⊆ W := by simpa only [hMs, hKs] using cRK
  have hPU : g '' P ⊆ W ∩ interior R := by simpa only [P, hKs] using acsu
  have mNj : (P ∩ g ⁻¹' (f '' Source.space)).Finite := by
    convert hfinite using 1
    ext x
    simp only [P, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    tauto
  have j8 : ∀ x ∈ P, g x ∈ f '' Source.space →
      Nonempty (aes e (f '' Source.space) (g '' K.space) (g x) false) := by
    intro x hx hxf
    apply hinterior x (hPK hx) (by rw [hx.2]; exact hcb.le) _ hxf
    intro hxr
    exact hc.ne' (hx.2.symm.trans ((gei hx.1).mpr hxr))
  obtain ⟨N, H, B, hN, hNJ, hB, hBW, d0H, apQ, aNc, hHT, hHR, hHV, hHE⟩ :=
    acsv hcover he J hJ
      (hJK.aaN.symm ▸ hg) (hJK.aaN.symm ▸ hgi)
      (by rw [hJK.aaN])
      P M.space hP hPJ (by rw [hMs, hJs]; exact inter_subset_left)
      mNj j8 (hW.inter isOpen_interior) inter_subset_right
      ((image_mono inter_subset_left).trans hPU) hW hQW (by
        intro y hyS hyT hy
        apply ko y hyS hyT
        rcases hy with hy | hy
        · exact hy.1
        · exact hQW hy)
  have rAh : B ⊆ W := hBW.trans (union_subset inter_subset_left (Subset.refl _))
  obtain ⟨L, hLN, hL, hLs, _⟩ :=
    bh9.acsw J M N hMJ kL hN hNJ
  have hNK := hNJ.trans hJK
  have b9Z (x : V2) (hx : x ∈ M.space) (hxf : g x ∈ H '' (f '' Source.space)) :
      (g x ∈ interior R ∧ Nonempty
        (aes e (H '' (f '' Source.space)) (g '' K.space) (g x) false)) ∨
      ∃ C : aes e (H '' (f '' Source.space)) (g '' K.space) (g x) true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2 := by
    obtain ⟨y, hyS, a0u⟩ := hxf
    have hyT : y ∈ g '' K.space := hHT.subset (by
      change H y ∈ g '' K.space
      rw [a0u]
      exact mem_image_of_mem g (hKs.symm.subset (hMs.subset hx).1))
    have hyW : y ∈ W := by
      by_contra hn
      have hfix := d0H (fun hyB => hn (rAh hyB))
      have hxy : g x = y := a0u.symm.trans hfix
      exact hn (hxy ▸ hQW (mem_image_of_mem g hx))
    have hh := rAi hcover H aNc hHT hHR
      (ko y hyS hyT hyW)
    rwa [a0u] at hh
  refine ⟨c, N, L, H, hc, hN, hNK, hLN, hLs.trans hMs,
    fx5.trans hLs.symm.subset, apQ, aNc, hHT, hHR, ?_, ?_, hHE,
    acsx J N hJ hNJ g ac6,
    acsy J M N L hNJ hLN hLs q7, ?_, ?_⟩
  · intro y hy
    exact d0H (fun hyB => (rAh hyB).2 hy)
  · simpa only [hLs] using hHV
  · intro x hx hxf
    rcases b9Z x (fx5 hx) hxf with hh | hh
    · exact False.elim (disjoint_left.mp disjoint_interior_frontier hh.1
        ((kZ x (bw5 hx)).mpr hx))
    · exact hh
  · intro x hx aga hxf
    rcases b9Z x (hLs.subset hx) hxf with hh | ⟨C, hC⟩
    · exact hh.2
    · exact False.elim (disjoint_left.mp disjoint_interior_frontier aga
        ((kZ x (hKs.symm.subset (hMs.subset (hLs.subset hx)).1)).mp
          (C.acsr hC)))
end PoincareMT.aY
end
section
open Set Geometry Module Filter
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem acrc
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qj E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {s a : Finset E}
    (cW5 : ∀ y ∈ S, ∃ i, y ∈ (e i).source) (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (has : a ⊆ s) (ha2 : a.card = 2)
    (h : apP e S K g a)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {y : X} (hy : y ∈ S ∩ (g '' convexHull ℝ (a : Set E))) :
    ∃ U : Set V3, IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      ∀ x ∈ (Q '' (S ∩ Q.source) ∩
          intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E)))) ∩ U,
        ∃ u v : V3, u ≠ x ∧ v ≠ x ∧ segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
          ∀ᶠ z in 𝓝 x,
            z ∈ Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' (s : Set E)) ↔
              z ∈ segment ℝ x u ∪ segment ℝ x v := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp ha2
  obtain ⟨w, hw, rfl⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨has, by rw [Finset.card_pair hpq, hs3]⟩
  have hwp : w ≠ p := fun he => hw (he.symm ▸ Finset.mem_insert_self _ _)
  have hwq : w ≠ q := fun he => hw (he.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _))
  simp only [Finset.coe_insert, Finset.coe_singleton] at hmap hA ⊢
  have hy' : y ∈ S ∩ (g '' segment ℝ p q) := by
    simpa only [Finset.coe_pair, convexHull_pair] using hy
  exact h.qQs
    cW5 hgi hSV hpq hwp hwq hs hy' Q hQ A hmap hA
theorem acrd
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qj E] [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (Source : SimplicialComplex ℝ (ℝ × ℝ)) (axH : Source.faces.Finite)
    {f : (ℝ × ℝ) → X} (hf₀ : e5 e f Source.space)
    (hfS : f '' Source.space = S) (K : SimplicialComplex ℝ E) (g : E → X)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (alO : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      (S ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      apP e S K g a)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E))) :
    ∃ (t : Finset V3) (T J P : SimplicialComplex ℝ V3) (Z Ω : Set V3)
      (L : V3 →ᵃ[ℝ] ℝ),
      t = s.image A ∧ t.card = 3 ∧ T.faces.Finite ∧ t ∈ T.faces ∧
      T.space = convexHull ℝ (t : Set V3) ∧
      J.faces.Finite ∧ Convex ℝ J.space ∧ T.space ⊆ interior J.space ∧
      J.space ⊆ Q.target ∧ P.faces.Finite ∧
      P.space = Q '' (S ∩ Q.source) ∩ J.space ∧
      (∀ a ∈ P.faces, a.card ≤ 3) ∧ Disjoint P.space T.vertices ∧
      (∀ a ∈ T.faces, a.card = 2 → (P.space ∩ convexHull ℝ (a : Set V3)).Finite) ∧
      Z = (⋃ a ∈ T.faces, ⋃ (_ : a.card = 2), convexHull ℝ (a : Set V3)) ∪
        frontier J.space ∧ IsClosed Z ∧ frontier J.space ⊆ Z ∧
      (∀ x ∈ P.space ∩ Z ∩ convexHull ℝ (t : Set V3),
        ∃ U : Set V3, IsOpen U ∧ x ∈ U ∧
          ∃ B : Finset (AffineSubspace ℝ V3),
            (∀ H ∈ B, finrank ℝ H.direction ≤ 1) ∧
            ∀ y ∈ P.space ∩ convexHull ℝ (t : Set V3) ∩ U, ∃ H ∈ B, y ∈ H) ∧
      L.linear ≠ 0 ∧ (∀ x, L x = 0 ↔ x ∈ affineSpan ℝ (t : Set V3)) ∧
      IsOpen Ω ∧ Ω ⊆ interior J.space ∧ P.space ∩ Z ∩ convexHull ℝ (t : Set V3) ⊆ Ω ∧
      ∀ x ∈ (P.space ∩ intrinsicInterior ℝ (convexHull ℝ (t : Set V3))) ∩ Ω,
        (∃ u v : V3, u ≠ x ∧ v ≠ x ∧ segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
          ∀ᶠ z in 𝓝 x, z ∈ P.space ∩ {z | L z = 0} ↔
            z ∈ segment ℝ x u ∪ segment ℝ x v) ∧
        x ∈ closure (P.space ∩ {z | L z < 0}) ∧
        x ∈ closure (P.space ∩ {z | 0 < L z}) := by
  classical
  have cW5 : ∀ y ∈ S, ∃ i, y ∈ (e i).source := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hfS.symm.subset hy
    obtain ⟨i, P, V, _, _, _, hxV, hVP, hPe, _⟩ := hf₀.coordinates ⟨x, hx⟩
    exact ⟨i, hPe (hVP (mem_image_of_mem Subtype.val hxV))⟩
  obtain ⟨t, T, J, P, Z, bAn, ht3, hT, ht, hTs, hJ, hcv, hTJ, hJQ,
      hP, hPs, hPc, hPv, hPe, b9l, hZ, cW, hcover⟩ :=
    acre Source axH hf₀ hfS K g hgi hSV hs hs3 alO
      k9 Q hQ A hmap hA
  have mFd : finrank ℝ (affineSpan ℝ (t : Set V3)).direction = 2 := by
    rw [direction_affineSpan]
    have hrange : range ((↑) : t → V3) = (t : Set V3) := by ext x; simp
    have hh := (T.indep ht).finrank_vectorSpan (n := 2) (by simpa using ht3)
    rw [hrange] at hh
    exact hh
  obtain ⟨L, hL, bUD⟩ :=
    (affineSpan ℝ (t : Set V3)).f5Z
      (by simp) mFd ((T.nonempty_of_mem_faces ht).to_set.mono (subset_affineSpan ℝ _))
  have ed1 : ∀ x, L x = 0 ↔ x ∈ affineSpan ℝ (A '' (s : Set E)) := by
    simpa only [bAn, Finset.coe_image] using bUD
  have aJQ : convexHull ℝ (t : Set V3) = convexHull ℝ (A '' (s : Set E)) := by
    rw [bAn, Finset.coe_image]
  let Good (x : V3) : Prop :=
    (∃ u v : V3, u ≠ x ∧ v ≠ x ∧ segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
      ∀ᶠ z in 𝓝 x, z ∈ P.space ∩ {z | L z = 0} ↔
        z ∈ segment ℝ x u ∪ segment ℝ x v) ∧
      x ∈ closure (P.space ∩ {z | L z < 0}) ∧ x ∈ closure (P.space ∩ {z | 0 < L z})
  have l7 (a : Finset E) (ha : a ∈ K.faces) (has : a ⊆ s) (ha2 : a.card = 2)
      (y : X) (hy : y ∈ S ∩ (g '' convexHull ℝ (a : Set E))) :
      ∃ U : Set V3, IsOpen U ∧ Q y ∈ U ∧ U ⊆ interior J.space ∧
        ∀ x ∈ (P.space ∩ intrinsicInterior ℝ (convexHull ℝ (t : Set V3))) ∩ U,
          Good x := by
    obtain ⟨Ug, hUg, mFe, _, acP⟩ := acrc
      cW5 hs hs3 has ha2 (k9 a ha has ha2) hgi hSV Q hQ A hmap hA hy
    obtain ⟨Us, hUs, mFf, _, ajv⟩ :=
      (k9 a ha has ha2).qOv hs hs3 has ha2
        hgi hSV hy Q A hmap hA L hL ed1
    have hyJ : Q y ∈ interior J.space := by
      obtain ⟨z, hz, hzy⟩ := hy.2
      have hzS := convexHull_mono has hz
      have hzA : A z ∈ convexHull ℝ (t : Set V3) := by
        rw [aJQ]
        exact (A.toAffineMap.image_convexHull (s : Set E)).subset ⟨z, hzS, rfl⟩
      have hyA : Q y = A z := (congrArg Q hzy).symm.trans (hA hzS)
      rw [hyA]
      exact hTJ (hTs.symm.subset hzA)
    refine ⟨Ug ∩ Us ∩ interior J.space, (hUg.inter hUs).inter isOpen_interior,
      ⟨⟨mFe, mFf⟩, hyJ⟩, inter_subset_right, ?_⟩
    intro x hx
    have hxQ : x ∈ Q '' (S ∩ Q.source) := (hPs.subset hx.1.1).1
    have hxi : x ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) :=
      aJQ ▸ hx.1.2
    obtain ⟨u, v, hu, hv, hinter, hg⟩ := acP x ⟨⟨hxQ, hxi⟩, hx.2.1.1⟩
    have hsg := ajv x ⟨⟨hxQ, hxi⟩, hx.2.1.2⟩
    have adH := fsL hx.1.2
    simp only [affineSpan_convexHull] at adH
    refine ⟨⟨u, v, hu, hv, hinter, ?_⟩, ?_, ?_⟩
    · filter_upwards [hg, adH, isOpen_interior.mem_nhds hx.2.2] with z hzg hzp hzJ
      have heq : z ∈ P.space ∩ {z | L z = 0} ↔
          z ∈ Q '' (S ∩ Q.source) ∩ convexHull ℝ (t : Set V3) := by
        constructor
        · rintro ⟨hzP, hzL⟩
          exact ⟨(hPs.subset hzP).1, hzp.mpr ((bUD z).mp hzL)⟩
        · rintro ⟨hzQ, hzt⟩
          exact ⟨hPs.symm.subset ⟨hzQ, interior_subset hzJ⟩,
            (bUD z).mpr (hzp.mp hzt)⟩
      exact heq.trans (by simpa only [aJQ] using hzg)
    · apply closure_mono (s := (Q '' (S ∩ Q.source) ∩ {z | L z < 0}) ∩ interior J.space)
        (t := P.space ∩ {z | L z < 0})
        (fun z hz => ⟨hPs.symm.subset ⟨hz.1.1, interior_subset hz.2⟩, hz.1.2⟩)
      exact isOpen_interior.closure_inter ⟨hsg.1, hx.2.2⟩
    · apply closure_mono (s := (Q '' (S ∩ Q.source) ∩ {z | 0 < L z}) ∩ interior J.space)
        (t := P.space ∩ {z | 0 < L z})
        (fun z hz => ⟨hPs.symm.subset ⟨hz.1.1, interior_subset hz.2⟩, hz.1.2⟩)
      exact isOpen_interior.closure_inter ⟨hsg.2, hx.2.2⟩
  let Valid (U : Set V3) : Prop := IsOpen U ∧ U ⊆ interior J.space ∧
    ∀ x ∈ (P.space ∩ intrinsicInterior ℝ (convexHull ℝ (t : Set V3))) ∩ U, Good x
  let Ω : Set V3 := ⋃ (U : Set V3) (_ : Valid U), U
  have hΩ : IsOpen Ω := isOpen_iUnion fun U => isOpen_iUnion fun h => h.1
  have hΩJ : Ω ⊆ interior J.space := by
    intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp hx
    exact hU.2.1 hxU
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    exact hgi (K.convexHull_subset_space hs hx) (K.convexHull_subset_space hs hy)
      (Q.injOn (hmap hx) (hmap hy) ((hA hx).trans (hxy.trans (hA hy).symm)))
  have kS : P.space ∩ Z ∩ convexHull ℝ (t : Set V3) ⊆ Ω := by
    rintro x ⟨⟨hxP, hxZ⟩, hxt⟩
    rw [b9l] at hxZ
    have mFh := hxZ.resolve_right
      (fun ag8 => ag8.2 (hTJ (hTs.symm.subset hxt)))
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp mFh
    obtain ⟨ha2, hxa⟩ := mem_iUnion.mp hxa
    obtain ⟨z, hza⟩ := ((T.nonempty_of_mem_faces ha).to_set.convexHull).intrinsicInterior
      (convex_convexHull ℝ _)
    have hat : a ⊆ t := T.aIr ha ht hza
      (hTs.subset (T.convexHull_subset_space ha (intrinsicInterior_subset hza)))
    rw [bAn] at hat
    obtain ⟨b, hbs, hba⟩ := Finset.subset_image_iff.mp hat
    have hbi : InjOn A (b : Set E) :=
      hAi.mono ((subset_convexHull ℝ (b : Set E)).trans (convexHull_mono hbs))
    have hb2 : b.card = 2 := by
      rw [← hba, Finset.card_image_iff.mpr hbi] at ha2
      exact ha2
    have hb : b ∈ K.faces := K.down_closed hs hbs (Finset.card_pos.mp (by omega))
    have mFi : x ∈ A '' convexHull ℝ (b : Set E) := by
      rw [← hba, Finset.coe_image] at hxa
      exact (A.toAffineMap.image_convexHull (b : Set E)).symm.subset hxa
    obtain ⟨v, hv, hvx⟩ := mFi
    obtain ⟨y, ⟨hyS, hyQ⟩, hyx⟩ := (hPs.subset hxP).1
    have hgv : g v = y := Q.injOn (hmap (convexHull_mono hbs hv)) hyQ
      ((hA (convexHull_mono hbs hv)).trans (hvx.trans hyx.symm))
    obtain ⟨U, hU, hyU, hUJ, adX⟩ := l7 b hb hbs hb2 y ⟨hyS, v, hv, hgv⟩
    exact mem_iUnion₂.mpr ⟨U, ⟨hU, hUJ, adX⟩, hyx ▸ hyU⟩
  refine ⟨t, T, J, P, Z, Ω, L, bAn, ht3, hT, ht, hTs, hJ, hcv, hTJ, hJQ,
    hP, hPs, hPc, hPv, hPe, b9l, hZ, cW, hcover, hL, bUD,
    hΩ, hΩJ, kS, ?_⟩
  intro x hx
  obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp hx.2
  exact hU.2.2 x ⟨hx.1, hxU⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.bw8
theorem acm5
    {X E : Type*} [Qb X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (K L N : SimplicialComplex ℝ E) (hL : L.faces.Finite) (hNL : N ≤ L)
    (hpure : ∀ s ∈ L.faces, ∃ t ∈ L.faces, t.card = 3 ∧ s ⊆ t)
    (hLK : L.space = K.space) {S O C : Set X}
    (H : K.space ≃ₜ S) (a : E → X)
    (axv : ∀ x : K.space, a x = (H x : X))
    (hO : IsOpen ((Subtype.val : S → X) ⁻¹' O))
    (hC : closure ((Subtype.val : S → X) ⁻¹' O) = Subtype.val ⁻¹' C)
    (hN : N.space = K.space ∩ a ⁻¹' C) :
    ∀ s ∈ N.faces, ∃ t ∈ N.faces, t.card = 3 ∧ s ⊆ t := by
  let G : L.space ≃ₜ S := (Homeomorph.setCongr hLK).trans H
  have hpre : (Subtype.val : L.space → E) ⁻¹' N.space =
      G ⁻¹' ((Subtype.val : S → X) ⁻¹' C) := by
    ext x
    have hxK : (x : E) ∈ K.space := hLK.subset x.property
    change (x : E) ∈ N.space ↔ (H ⟨x, hxK⟩ : X) ∈ C
    rw [hN]
    change ((x : E) ∈ K.space ∧ a x ∈ C) ↔ _
    rw [axv ⟨x, hxK⟩]
    exact and_iff_right hxK
  apply L.qVs N hL hNL hpure
  rw [hpre, ← G.preimage_interior, ← G.preimage_closure, ← hC]
  congr 1
  exact Subset.antisymm isClosed_closure.closure_interior_subset
    (closure_mono hO.subset_interior_closure)
end PoincareMT.aY.dO.Annuli.bw8
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem ndl (P : uY e R j)
    {a p : ℝ} (H : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E) ≃ₜ P.vY)
    (u : E → X)
    (hvalue : ∀ z : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E), u z = (H z : X)) :
    InjOn u (D ×ˢ Icc (a / 2) (p - a / 2)) := by
  intro z hz w hw heq
  rw [hvalue ⟨z, hz⟩, hvalue ⟨w, hw⟩] at heq
  exact congrArg Subtype.val (H.injective (Subtype.ext heq))
theorem rwL (P : uY e R j)
    {a p : ℝ} (ha : 0 < a) (o8 : a / 2 < p - a / 2)
    (H : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E) ≃ₜ P.vY)
    (u : E → X)
    (hvalue : ∀ z : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E), u z = (H z : X))
    (jG : ∀ z ∈ D, u (z, a / 2) = P.map (z, 1 / 2))
    (j4 : ∀ z ∈ D, u (z, p - a / 2) = P.map (z, -(1 / 2)))
    {z w : E} (hz : z ∈ D ×ˢ Icc 0 (a / 2))
    (hw : w ∈ D ×ˢ Icc (a / 2) (p - a / 2))
    (heq : P.map (cMZ a z) = u w) : z = w := by
  have j8 : P.map (cMZ a z) ∈ P.vY := by
    rw [heq, hvalue ⟨w, hw⟩]
    exact (H ⟨w, hw⟩).property
  have ht := (P.ab9o ha hz).mp j8
  have hzM : z ∈ D ×ˢ Icc (a / 2) (p - a / 2) :=
    ⟨hz.1, by rw [ht], by rw [ht]; exact o8.le⟩
  have aap : P.map (cMZ a z) = u z :=
    (P.d0g a p u hz.2.2).symm.trans
      (P.dJ5 ha o8 u jG j4 hzM)
  exact P.ndl H u hvalue hzM hw (aap.symm.trans heq)
theorem rwM (P : uY e R j)
    {a p : ℝ} (ha : 0 < a) (o8 : a / 2 < p - a / 2)
    (H : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E) ≃ₜ P.vY)
    (u : E → X)
    (hvalue : ∀ z : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E), u z = (H z : X))
    (jG : ∀ z ∈ D, u (z, a / 2) = P.map (z, 1 / 2))
    (j4 : ∀ z ∈ D, u (z, p - a / 2) = P.map (z, -(1 / 2)))
    {z w : E} (hz : z ∈ D ×ˢ Icc (p - a / 2) p)
    (hw : w ∈ D ×ˢ Icc (a / 2) (p - a / 2))
    (heq : P.map (cM0 a p z) = u w) : z = w := by
  have j8 : P.map (cM0 a p z) ∈ P.vY := by
    rw [heq, hvalue ⟨w, hw⟩]
    exact (H ⟨w, hw⟩).property
  have ht := (P.ab9p ha hz).mp j8
  have hzM : z ∈ D ×ˢ Icc (a / 2) (p - a / 2) :=
    ⟨hz.1, by rw [ht]; exact o8.le, by rw [ht]⟩
  have aap : P.map (cM0 a p z) = u z :=
    (P.d0h o8 u hz.2.1).symm.trans
      (P.dJ5 ha o8 u jG j4 hzM)
  exact P.ndl H u hvalue hzM hw (aap.symm.trans heq)
end PoincareMT.aY.uY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem iWA (p : (T.marked 2).vertices)
    (ah0 : (p : T.index → ℝ × V3) ∈ (T.marked 1).space) :
    c8 P2 ((T.aiQ p).space ∩ (T.marked 1).space)
      (((T.aiQ p).space ∩ (T.marked 1).space) ∩
        ((T.aiQ p).link p).space) := by
  let N := T.aiQ p
  obtain ⟨boundary, C, L, G, hC, hcv, hz, hrep, hG, hbp, ace, _, _, _, cW⟩ :=
    T.iWB p
  have aRU := hbp.mpr ah0
  have fq (x : N.space) : (x : T.index → ℝ × V3) ∈ (T.marked 1).space ↔
      (G x : C3).1.1 = 0 := by
    simpa only [aRU, true_and] using cW x
  let a : P2 →L[ℝ] C3 :=
    { toFun := fun z => ((0, z.1), z.2)
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp
      cont := by fun_prop }
  let r : C3 →L[ℝ] P2 :=
    { toFun := fun z => (z.1.2, z.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  have bzQ : range a = {x : C3 | x.1.1 = 0} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro hx
      exact ⟨(x.1.2, x.2), Prod.ext (Prod.ext hx.symm rfl) rfl⟩
  have adi := reA hC hcv hz L hrep
    a.toContinuousAffineMap r.toContinuousAffineMap (fun _ => rfl) rfl
  change c8 P2 (C ∩ range a) (frontier C ∩ range a) at adi
  rw [bzQ] at adi
  obtain ⟨g, hg, ag6⟩ := hG.symm
  have hginj : InjOn g C := by
    intro x hx y hy hxy
    have he : G.symm ⟨x, hx⟩ = G.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [ag6] using hxy
    exact congrArg Subtype.val (G.symm.injective he)
  have himage (U : Set C3) (S : Set (T.index → ℝ × V3))
      (hUC : U ⊆ C) (hSN : S ⊆ N.space)
      (hiff : ∀ x : N.space, (G x : C3) ∈ U ↔ (x : T.index → ℝ × V3) ∈ S) :
      g '' U = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h : (G.symm ⟨y, hUC hy⟩ : T.index → ℝ × V3) ∈ S := (hiff _).mp (by
        simpa only [G.apply_symm_apply] using hy)
      rwa [ag6] at h
    · intro hx
      refine ⟨G ⟨x, hSN hx⟩, (hiff _).mpr hx, ?_⟩
      rw [← ag6, G.symm_apply_apply]
  have hbody : g '' (C ∩ {x : C3 | x.1.1 = 0}) = N.space ∩ (T.marked 1).space := by
    apply himage _ _ inter_subset_left inter_subset_left
    intro x
    exact ⟨fun hx => ⟨x.property, (fq x).mpr hx.2⟩,
      fun hx => ⟨(G x).property, (fq x).mp hx.2⟩⟩
  have lW : g '' (frontier C ∩ {x : C3 | x.1.1 = 0}) =
      (N.space ∩ (T.marked 1).space) ∩ (N.link p).space := by
    apply himage _ _ (fun _ hx => hC.isClosed.frontier_subset hx.1)
      (inter_subset_left.trans inter_subset_left)
    intro x
    exact ⟨fun hx => ⟨⟨x.property, (fq x).mpr hx.2⟩, (ace x).mpr hx.1⟩,
      fun hx => ⟨(ace x).mp hx.2, (fq x).mp hx.1.2⟩⟩
  have hball := adi.aqT hg inter_subset_left hginj
  simpa only [hbody, lW] using hball
end PoincareMT.aY.aoJ
end
section
open Set Metric Geometry SignType
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem m9o
    (p q : (T.marked 2).vertices) {s t : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 3)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqs : (q : T.index → ℝ × V3) ∈ s)
    (ht : t ∈ T.ambient.faces) (htcard : t.card = 4) (hst : s ⊆ t) :
    EqOn (fun x => sign (T.height p x)) (fun x => sign (T.height q x))
      (convexHull ℝ (t : Set (T.index → ℝ × V3))) := by
  classical
  obtain ⟨v, _, hvt, _⟩ := T.rt5 hs hscard ht htcard hst
  have htp : t ∈ (T.ambient.jZ p).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
  have htq : t ∈ (T.ambient.jZ q).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hqs)] using ht⟩
  have i1r := (T.ambient.jZ p).convexHull_subset_space htp
  have nbN := (T.ambient.jZ q).convexHull_subset_space htq
  have gYu := (T.marked 0).convexHull_subset_space
    (T.kpF hs hscard ht hst)
  obtain ⟨a, ha⟩ := T.iXn p t htp
  obtain ⟨b, hb⟩ := T.iXn q t htq
  have hzero (z : T.index → ℝ × V3) (hz : z ∈ t) (hzv : z ≠ v) :
      a.toAffineMap z = 0 ∧ b.toAffineMap z = 0 := by
    have hzs : z ∈ s := (Finset.mem_insert.mp (hvt.symm ▸ hz)).resolve_left hzv
    have hzD := (T.marked 2).subset_space hs hzs
    have fuW : z ∈ convexHull ℝ (t : Set (T.index → ℝ × V3)) :=
      subset_convexHull ℝ _ hz
    exact ⟨(ha fuW).symm.trans
      ((T.height_eq_zero_iff p (i1r fuW) (gYu fuW)).mpr hzD),
      (hb fuW).symm.trans
        ((T.height_eq_zero_iff q (nbN fuW) (gYu fuW)).mpr hzD)⟩
  obtain ⟨w, hw, hpos⟩ :=
    T.acaZ p q hs hscard hps hqs ht htcard hst
  have hpos' : 0 < a.toAffineMap w * b.toAffineMap w := by
    rw [ha hw, hb hw] at hpos
    exact hpos
  have heq := a.toAffineMap.acgO
    b.toAffineMap hzero hw hpos'
  intro x hx
  change sign (T.height p x) = sign (T.height q x)
  rw [ha hx, hb hx]
  exact heq hx
end PoincareMT.aY.aoJ
end
section
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qj E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
omit [Fintype K.vertices] in
theorem aQc.acE5
    {e : Edge K.lJ.toPreAbstractSimplicialComplex}
    (B : aQc K e)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) :
    cdD K e =
      (cdC K e (B.ends 0) ∪ cdC K e (B.ends 1)) ∪
        (B.aJb 0 ∪ B.aJb 1) := by
  have b52 : e.val.map (Function.Embedding.subtype _) =
      {((B.ends 0).val), ((B.ends 1).val)} := by
    simp only [B.bEn, Finset.map_insert, Finset.map_singleton,
      Function.Embedding.coe_subtype]
  have hset : {s : Finset E | s ∈ K.faces ∧ s.card = 3 ∧
      e.val.map (Function.Embedding.subtype _) ⊆ s} =
      {(B.coface 0).val, (B.coface 1).val} := by
    symm
    apply Set.eq_of_subset_of_ncard_le
    · rintro s (rfl | h)
      · exact ⟨(B.coface 0).property.1, (B.coface 0).property.2, B.cdA 0⟩
      · exact h ▸ ⟨(B.coface 1).property.1, (B.coface 1).property.2, B.cdA 1⟩
    · rw [Set.ncard_pair (fun h ↦ B.e5z (Subtype.ext h)),
        k9 _ e.property.1 (by rw [Finset.card_map, e.property.2])]
    · exact Set.toFinite _
  rw [b52] at hset
  simpa only [aQc.aJb, union_assoc] using
    ngY K hbound e B.bEn hset
omit [Fintype K.vertices] in
theorem nh1
    (P : SimpleGraph K.vertices) (hP : P ≤ K.lJ.pZ)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex) (v : K.vertices) :
    cdC K e v ⊆
      K.aaB.aH1 (aT4 K P hP) := by
  intro x hx
  have hpair := (K.aaB.c47
    (cdB K v).val (aRC K e).val).symm.subset hx
  exact mem_iUnion₂.mpr ⟨cdB K v,
    i3e K P hP v, hpair.1⟩
omit [Fintype K.vertices] in
theorem aQc.acE6
    {e : Edge K.lJ.toPreAbstractSimplicialComplex}
    (B : aQc K e)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (P : SimpleGraph K.vertices) (hP : P ≤ K.lJ.pZ)
    (i : Fin 2) : {B.gZK i, B.gZL i} ⊆
      K.aaB.aH1 (aT4 K P hP) := by
  have aij (j : Fin 2) : dio K e (B.ends j) (B.coface i).val ∈
      K.aaB.aH1 (aT4 K P hP) := by
    apply nh1 K P hP e (B.ends j)
    apply ((i3g K hbound e (B.ends j) ?_
      (B.coface i).property.1 (B.coface i).property.2 (B.cdA i)).symm.subset
        (mem_singleton _)).1
    fin_cases j <;> simp [B.bEn]
  rintro x (rfl | hx)
  · exact aij 0
  · exact hx ▸ aij 1
variable (P : SimpleGraph K.vertices)
  (D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex))
  (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
  (k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
  [Fintype (ayD K P D)]
  (B : ∀ s : ayD K P D,
    aQc K (aGU K P k9 s.val))
  (h : aDK K P D → E → ℝ)
theorem acE7
    (hP : P ≤ K.lJ.pZ)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 →
      (h i x = 0 ↔ x ∈ (B i.1).aJb i.2))
    {z : E × (aDK K P D → ℝ)}
    (brL : z ∈ c6c K P D hD k9 B h) :
    z.1 ∈ K.aaB.aH1 (aT4 K P hP) ∨
      z ∈ c6d K P D k9 B h := by
  classical
  have cIb := brL.2
  have c4O (i : aDK K P D) {x : E}
      (hx : x ∈ (B i.1).aJb i.2)
      (heq : z = aWP (ι := aDK K P D) x) :
      z.1 ∈ K.aaB.aH1 (aT4 K P hP) := by
    have aij : x ∈ ({(B i.1).gZK i.2, (B i.1).gZL i.2} : Set E) := by
      by_contra hn
      apply cIb
      refine mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, ?_⟩
      rw [heq]
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      intro hc
      apply hn
      rcases hc with hc | hc
      · exact Or.inl (congrArg Prod.fst hc)
      · exact Or.inr (congrArg Prod.fst hc)
    rw [heq]
    exact (B i.1).acE6 K hbound P hP i.2 aij
  rcases brL.1 with hbase | aer
  · obtain ⟨x, hx, rfl⟩ := hbase
    left
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx.2
    have iUt := (acDh K P hP D hD hbound k9).symm.subset
      (mem_univ v)
    rcases iUt with (hvP | hvD) | hvR
    · exact mem_iUnion₂.mpr ⟨v, hvP, hxv⟩
    · exact (hv hvD).elim
    · have hxR : x ∈ K.aaB.aH1
          (geM K P D k9) := mem_iUnion₂.mpr ⟨v, hvR, hxv⟩
      rw [← rDm K P D k9] at hxR
      obtain ⟨s, hxs⟩ := mem_iUnion.mp hxR
      have hc := (rD6 K P D hD k9
        s.val s.property ((B s).coface 0) ((B s).coface 1) (B s).e5z
        ((B s).cdA 0) ((B s).cdA 1)).subset ⟨hxs, hx.1⟩
      rcases hc with hc | hc
      · exact c4O (s, 0) hc rfl
      · exact c4O (s, 1) hc rfl
  · obtain ⟨i, _, x, hx, rfl⟩ := mem_iUnion₂.mp aer
    have ktO := (B i.1).disk i.2 |>.1 hx
    rcases hx with esc | acE8
    · left
      have ktP : x ∈ cdD K (aGU K P k9 i.1.val) := by
        have hi : i.2 = 0 ∨ i.2 = 1 := by omega
        rcases hi with hi | hi
        · rw [hi] at esc
          exact (B i.1).nh2.subset (Or.inl esc)
        · rw [hi] at esc
          exact (B i.1).nh2.subset (Or.inr esc)
      rw [(B i.1).acE5 K hbound k9] at ktP
      rcases ktP with (hxa | hxb) | dtz
      · exact nh1 K P hP _ _ hxa
      · exact nh1 K P hP _ _ hxb
      · have hxD : x ∈ K.aaB.aH1
            (b3T K P D hD k9) := by
          rcases dtz with dtz | dtz
          · exact ((B i.1).rEf K P D hD k9
              i.1.val i.1.property 0 dtz).1
          · exact ((B i.1).rEf K P D hD k9
              i.1.val i.1.property 1 dtz).1
        have rEg := (aQc.kta K P D hD hbound
          k9 i.1.val i.1.property (B i.1) i.2).subset ⟨ktO, hxD⟩
        exact c4O i rEg ((dKw h i x x).mpr
          ⟨rfl, (hz i x ktO).mpr rEg⟩)
    · right
      exact mem_iUnion₂.mpr ⟨i.1, i.2, x, acE8, rfl⟩
theorem acCf
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 →
      (h i x = 0 ↔ x ∈ (B i.1).aJb i.2)) :
    InjOn Prod.fst (bNO K P D hD k9 B h \
      c6d K P D k9 B h) := by
  intro p hp q hq hpq
  rcases (rDb K P D hD k9 hbound B h hz
    hp.1 hq.1).mp hpq with heq | ⟨s, x, hx, hc⟩
  · exact heq
  · exfalso
    apply hp.2
    rcases hc with hc | hc
    · exact mem_iUnion₂.mpr ⟨s, 0, x, hx, hc.1.symm⟩
    · exact mem_iUnion₂.mpr ⟨s, 1, x, hx, hc.1.symm⟩
theorem i3d :
    c6c K P D hD k9 B h ⊆
      bNO K P D hD k9 B h := by
  rintro z ⟨hz, _⟩
  rcases hz with hz | hz
  · obtain ⟨x, hx, rfl⟩ := hz
    exact Or.inl ⟨x, hx.1, rfl⟩
  · obtain ⟨i, hi, x, hx, rfl⟩ := mem_iUnion₂.mp hz
    exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, x, (B i.1).disk i.2 |>.1 hx, rfl⟩)
theorem rEh
    (hP : P ≤ K.lJ.pZ)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 →
      (h i x = 0 ↔ x ∈ (B i.1).aJb i.2)) :
    Prod.fst '' (c6c K P D hD k9 B h \
      c6d K P D k9 B h) ⊆
      K.aaB.bez (aT4 K P hP) := by
  rintro x ⟨z, ⟨brL, bi6⟩, rfl⟩
  have hxP := (acE7 K P D hD k9 B h
    hP hbound hz brL).resolve_right bi6
  have hxC := (ktn K P D hD k9 hP hbound B h).subset
    ⟨z, i3d K P D hD k9 B h brL, rfl⟩
  exact ⟨hxP, hxC⟩
theorem acCb
    (hP : P ≤ K.lJ.pZ)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 →
      (h i x = 0 ↔ x ∈ (B i.1).aJb i.2))
    (marks : Fin 4 → E)
    (hmarks : range marks = ekg K P D k9 B)
    (C : cjz
      (K.aaB.aH1 (aT4 K P hP))
      (K.aaB.bez (aT4 K P hP)) marks)
    {S : Set (E × (aDK K P D → ℝ))}
    (hS : IsConnected S) (ftJ : S ⊆ c6c K P D hD k9 B h)
    (kO : Disjoint S (c6d K P D k9 B h)) :
    ∃! i : Fin 4, Prod.fst '' S ⊆ C.rim i := by
  apply acD2 K P D hD k9 B h
    hP hbound marks hmarks C hS
    (ftJ.trans (i3d K P D hD k9 B h)) kO
  apply (image_mono ?_).trans
    (rEh K P D hD k9 B h
      hP hbound hz)
  intro z hzS
  exact ⟨ftJ hzS, fun hzB ↦ Set.disjoint_left.mp kO hzS hzB⟩
end PoincareMT.aY.ash
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qj E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  (P : SimpleGraph K.vertices)
  (D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex))
  (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
  (k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
  [Fintype (ayD K P D)]
  (B : ∀ s : ayD K P D,
    aQc K (aGU K P k9 s.val))
  (h : aDK K P D → E → ℝ)
noncomputable def e5E (i : aDK K P D) :
    Set (E × (aDK K P D → ℝ)) :=
  a1b h i '' buD K (aGU K P k9 i.1.val)
    ((B i.1).ends 0) ((B i.1).ends 1)
noncomputable def d0S (i : aDK K P D) (j : Fin 2) :
    E × (aDK K P D → ℝ) :=
  a1b h i (aK5 K (aGU K P k9 i.1.val)
    ((B i.1).ends j))
def bnN (labels : ayD K P D ≃ Fin 2) :
    Fin 4 ≃ aDK K P D :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr labels.symm (Equiv.refl (Fin 2)))
theorem rEo
    (hh : ∀ i, fF (h i) ((B i.1).piece i.2))
    (i : aDK K P D) :
    c8 ℝ (e5E K P D k9 B h i)
      {d0S K P D k9 B h i 0,
        d0S K P D k9 B h i 1} := by
  have hb := rDg K
    (aGU K P k9 i.1.val) (B i.1).dIx (B i.1).bEn
  simpa only [e5E,d0S,image_pair] using
    hb.aqT (ktu h i (hh i))
      (show _ ⊆ (B i.1).piece i.2 from fun x hx => (B i.1).disk i.2 |>.1 (Or.inr hx))
      (nhO h i).injOn
omit [Fintype (ayD K P D)] in
theorem acFm (i : aDK K P D) :
    d0S K P D k9 B h i 0 ≠
      d0S K P D k9 B h i 1 := by
  intro he
  exact i3f K _ _ ((B i.1).ends 0) ((B i.1).ends 1)
    (by simp [(B i.1).bEn]) (by simp [(B i.1).bEn]) (Or.inr (B i.1).dIx)
    (congrArg Prod.fst he)
theorem rEp
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 →
      (h i x = 0 ↔ x ∈ (B i.1).aJb i.2)) :
    Pairwise (fun i j => Disjoint (e5E K P D k9 B h i)
      (e5E K P D k9 B h j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have hh := (nhK h hij x y).mp (hxz.trans hyz.symm)
  have ktO : x ∈ (B i.1).piece i.2 := (B i.1).disk i.2 |>.1 (Or.inr hx)
  exact Set.disjoint_left.mp ((B i.1).i3b hbound i.2) hx
    ((hz i x ktO).mp hh.2.1)
omit [Fintype (ayD K P D)] in
theorem rEq (i : aDK K P D) (j : Fin 2) :
    (d0S K P D k9 B h i j).1 ∈
      ekg K P D k9 B := by
  apply mem_iUnion.mpr
  refine ⟨i.1,?_⟩
  fin_cases j <;> simp [d0S,a1b]
abbrev geI (labels : ayD K P D ≃ Fin 2) :=
  bNN (c6c K P D hD k9 B h)
    (fun i => e5E K P D k9 B h (bnN K P D labels i))
    (fun i => d0S K P D k9 B h (bnN K P D labels i) 0)
    (fun i => d0S K P D k9 B h (bnN K P D labels i) 1)
theorem acFn
    (labels : ayD K P D ≃ Fin 2)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    (hh : ∀ i, fF (h i) ((B i.1).piece i.2))
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 →
      (h i x = 0 ↔ x ∈ (B i.1).aJb i.2))
    (aj9 : c8 (ℝ × ℝ) (bNO K P D hD k9 B h)
      (c6c K P D hD k9 B h)) :
    Nonempty (geI K P D hD k9 B h labels) := by
  apply acFo aj9
  · exact fun i => rEo K P D k9 B h hh _
  · exact fun i => acFm K P D k9 B h _
  · intro i
    exact acCw K P D hD k9 B h hbound hz _ _
  · intro i j hij
    exact rEp K P D k9 B h hbound hz
      (fun he => hij ((bnN K P D labels).injective he))
theorem acEz
    (labels : ayD K P D ≃ Fin 2)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (dhB : D.IsTree) :
    ∃ (B : ∀ s : ayD K P D,
        aQc K (aGU K P k9 s.val))
      (h : aDK K P D → E → ℝ),
      (∀ i, fF (h i) ((B i.1).piece i.2)) ∧
      (∀ i x, x ∈ (B i.1).piece i.2 →
        h i x ∈ Icc 0 1 ∧ (h i x = 0 ↔ x ∈ (B i.1).aJb i.2)) ∧
      c8 (ℝ × ℝ) (bNO K P D hD k9 B h)
        (c6c K P D hD k9 B h) ∧
      fF Prod.fst (bNO K P D hD k9 B h) ∧
      Nonempty (geI K P D hD k9 B h labels) := by
  obtain ⟨B,h,hh,hz,aj9,r8,_⟩ :=
    acC6 K P D hD k9 hpure abz dhB
  have hbound : ∀ s ∈ K.faces, s.card ≤ 3 := by
    intro s hs
    obtain ⟨t,_,hst,ht⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq ht
  exact ⟨B,h,hh,hz,aj9,r8,acFn K P D hD k9
    B h labels hbound hh (fun i x hx => (hz i x hx).2) aj9⟩
variable (labels : ayD K P D ≃ Fin 2)
  (C : geI K P D hD k9 B h labels)
noncomputable def gZD (i : Fin 4) :
    Set (E × (aDK K P D → ℝ)) :=
  C.gap i \ {C.cXd i,C.cXe (i+1)}
theorem acCc (i : Fin 4) :
    IsConnected (gZD K P D hD k9 B h labels C i) :=
  (C.fyS i).bnp
theorem acCd (i : Fin 4) :
    closure (gZD K P D hD k9 B h labels C i) = C.gap i :=
  (C.fyS i).closure_sdiff
theorem acCa (i : Fin 4) :
    gZD K P D hD k9 B h labels C i ⊆
      c6c K P D hD k9 B h :=
  sdiff_subset.trans (C.geJ i)
theorem ngS (i : Fin 4) :
    Disjoint (gZD K P D hD k9 B h labels C i)
      (c6d K P D k9 B h) := by
  apply Set.disjoint_left.mpr
  intro z hz hcopy
  obtain ⟨s,j,acFp⟩ := mem_iUnion₂.mp hcopy
  let k : Fin 4 := C.cqd.symm ((bnN K P D labels).symm (s,j))
  have hindex : bnN K P D labels (C.cqd k) = (s,j) := by
    simp [k]
  have kS : z ∈ C.gap i ∩ e5E K P D k9 B h
      (bnN K P D labels (C.cqd k)) :=
    ⟨hz.1,by rw [hindex]; exact acFp⟩
  rcases (C.nh7 i k z).mp kS with ⟨hik,fMh⟩ | ⟨hki,fMh⟩
  · exact hz.2 (Or.inl (hik ▸ fMh))
  · exact hz.2 (Or.inr (hki ▸ fMh))
theorem rEr (i : Fin 4)
    {z : E × (aDK K P D → ℝ)}
    (hz : z ∈ ({C.cXe i,C.cXd i} : Set _)) :
    z.1 ∈ ekg K P D k9 B := by
  have hcopy := (C.ktw i).subset hz
  rcases hcopy with he | he
  · rw [he]
    exact rEq K P D k9 B h _ 0
  · have he' : z = d0S K P D k9 B h
        (bnN K P D labels (C.cqd i)) 1 := he
    rw [he']
    exact rEq K P D k9 B h _ 1
theorem rC4 (i : Fin 4)
    {z : E × (aDK K P D → ℝ)}
    (hz : z ∈ ({C.cXd i,C.cXe (i+1)} : Set _)) :
    z.1 ∈ ekg K P D k9 B := by
  rcases hz with he | he
  · apply rEr K P D hD k9 B h labels C i
    exact Or.inr he
  · apply rEr K P D hD k9 B h labels C (i+1)
    exact Or.inl he
end PoincareMT.aY.ash
end
section
open Set Geometry
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] {d q : Set E} {marks : Fin 4 → E}
  (C : cjz d q marks)
theorem cjz.rC3 (i : Fin 4) :
    C.rim i ∩ range marks = {marks (C.order i), marks (C.order (i + 1))} := by
  apply Subset.antisymm
  · rintro x ⟨hx, j, rfl⟩
    let k := C.order.symm j
    have hj : C.order k = j := C.order.apply_symm_apply j
    by_cases hki : k = i
    · exact Or.inl (congrArg marks (hj.symm.trans (congrArg C.order hki)))
    by_cases hkn : k = i + 1
    · exact Or.inr (congrArg marks (hj.symm.trans (congrArg C.order hkn)))
    have hk : k = i + 2 ∨ k = i + 3 := by omega
    have hxop : marks j ∈ C.rim (i + 2) := by
      apply (C.d0P (i + 2)).1
      rcases hk with hk | hk
      · exact Or.inl (congrArg marks (hj.symm.trans (congrArg C.order hk)))
      · right
        have he : i + 2 + 1 = i + 3 := by omega
        exact congrArg marks (hj.symm.trans (congrArg C.order (hk.trans he.symm)))
    exact (disjoint_left.mp (C.ng9 i) hx hxop).elim
  · intro x hx
    refine ⟨(C.d0P i).1 hx, ?_⟩
    rcases hx with hx | hx
    · exact ⟨C.order i, hx.symm⟩
    · exact ⟨C.order (i + 1), hx.symm⟩
theorem cjz.acCj
    (hm : Function.Injective marks) (i : Fin 4) :
    (C.rim i \ range marks).Nonempty := by
  have hne : marks (C.order i) ≠ marks (C.order (i + 1)) := by
    intro he
    have hi := C.order.injective (hm he)
    omega
  obtain ⟨e, _, he0, he1⟩ := (C.d0P i).aDH hne
  let m : Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨e m, (e m).property, ?_⟩
  intro hmark
  have j6 := (C.rC3 i).subset ⟨(e m).property, hmark⟩
  rcases j6 with h0 | h1
  · have he : e m = e 0 := Subtype.ext (h0.trans he0.symm)
    have hh := congrArg Subtype.val (e.injective he)
    norm_num [m] at hh
  · have he : e m = e 1 := Subtype.ext (h1.trans he1.symm)
    have hh := congrArg Subtype.val (e.injective he)
    norm_num [m] at hh
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ Topology
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
theorem aceT (q : Circle → Circle)
    (hq : fF (fun s : ℝ =>
      (ab3 false (q ((32 * s : ℝ) : Circle)) : P2)) I) :
    ∀ b : Bool, fF (fun s : ℝ =>
      (ab3 b (q ((32 * s : ℝ) : Circle)) : P2)) I := by
  intro b
  cases b
  · exact hq
  · obtain ⟨R, ⟨f, hf, hfv⟩, _, hR⟩ :=
      _root_.dO.gUj (L := 8) (d := 1)
        (by norm_num) (by norm_num)
    apply (hf.comp hq (fun s _ => (ab3 false _).property)).congr
    intro s _
    let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
    let z := q ((32 * s : ℝ) : Circle)
    let t := AddCircle.equivIco (4 * (8 : ℝ)) 0 z
    have ht : (t : ℝ) ∈ Icc 0 (4 * (8 : ℝ)) :=
      ⟨t.property.1, by simpa only [zero_add] using t.property.2.le⟩
    have htz : ((t : ℝ) : Circle) = z := AddCircle.coe_equivIco
    have h := hR t ht ⟨-1, by norm_num⟩
    rw [htz] at h
    exact (hfv (ab3 false z)).symm.trans
      (by simpa [ab3] using h)
theorem rvt (b : Bool) :
    ∃ H : Circle ≃ₜ range (fun z => (ab3 b z : P2)),
      ∀ z, (H z : P2) = ab3 b z := by
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  have hc := continuous_subtype_val.comp (b3t b)
  have hi : Function.Injective (fun z => (ab3 b z : P2)) := by
    intro z w h
    exact fvv b (Subtype.ext h)
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph, fun _ => rfl⟩
theorem rvu {T C : Set P2}
    (c : Ann ≃ₜ T) (b : Bool) (hC : C ⊆ T)
    (hmark : ∀ x : Ann, depth 8 (x : P2) = (if b then 1 else -1) ↔ (c x : P2) ∈ C) :
    ∃ H : Circle ≃ₜ C, ∀ z, (H z : P2) = c (ab3 b z) := by
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let f : Circle → C := fun z =>
    ⟨c (ab3 b z), (hmark _).mp (bcZ b z)⟩
  have hc : Qf f :=
    (continuous_subtype_val.comp (c.continuous.comp (b3t b))).subtype_mk _
  have hi : Function.Injective f := by
    intro z w h
    exact fvv b (c.injective
      (Subtype.ext (congrArg (fun x : C => (x : P2)) h)))
  have hs : Function.Surjective f := by
    intro y
    let x := c.symm ⟨y, hC y.property⟩
    have hx : depth 8 (x : P2) = (if b then 1 else -1) :=
      (hmark x).mpr (by simpa only [x, c.apply_symm_apply] using y.property)
    obtain ⟨z, hz⟩ := (beC b).symm.subset hx
    exact ⟨z, Subtype.ext (by change (c (ab3 b z) : P2) = y; rw [hz]; simp [x])⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩) hc,
    fun _ => rfl⟩
theorem aceU {T₀ T₁ C : Set P2}
    (outer : Ann ≃ₜ T₀) (inner : Ann ≃ₜ T₁)
    (o9 : outer.f8) (hinner : inner.f8)
    (hout : T₀ ⊆ Ann) (hin : T₁ ⊆ Ann)
    (hC₀ : C ⊆ T₀) (hC₁ : C ⊆ T₁)
    (hB₀ : range (fun z => (ab3 false z : P2)) ⊆ T₀)
    (hB₁ : range (fun z => (ab3 true z : P2)) ⊆ T₁)
    (hoo : ∀ x : Ann, depth 8 (x : P2) = -1 ↔ depth 8 (outer x : P2) = -1)
    (hoi : ∀ x : Ann, depth 8 (x : P2) = 1 ↔ (outer x : P2) ∈ C)
    (hio : ∀ x : Ann, depth 8 (x : P2) = -1 ↔ (inner x : P2) ∈ C)
    (hii : ∀ x : Ann, depth 8 (x : P2) = 1 ↔ depth 8 (inner x : P2) = 1) :
    ∃ (O : Ann ≃ₜ T₀) (J : Ann ≃ₜ T₁) (gamma : Circle ≃ₜ C),
      O.f8 ∧ J.f8 ∧
      (∀ z : Circle, (O (ab3 false z) : P2) = ab3 false z) ∧
      (∀ z : Circle, (O (ab3 true z) : P2) = gamma z) ∧
      (∀ z : Circle, (J (ab3 false z) : P2) = gamma z) ∧
      ∀ z : Circle, (J (ab3 true z) : P2) = ab3 true z := by
  classical
  let rim (b : Bool) := range (fun z => (ab3 b z : P2))
  have lW (b : Bool) (x : Ann) : depth 8 (x : P2) = (if b then 1 else -1) ↔
      (x : P2) ∈ rim b := by
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := (beC b).symm.subset hx
      exact ⟨z, congrArg Subtype.val hz⟩
    · rintro ⟨z, hz⟩
      rw [← hz]
      exact bcZ b z
  obtain ⟨R₀, hR₀⟩ := rvt false
  obtain ⟨R₁, hR₁⟩ := rvt true
  obtain ⟨P, hP⟩ := rvu outer true hC₀ hoi
  let B : Bool → Set P2 := fun b => if b then C else rim false
  let params : ∀ b, Circle ≃ₜ B b := fun b => by cases b; exact R₀; exact P
  have hB (b : Bool) : B b ⊆ T₀ := by cases b; exact hB₀; exact hC₀
  have hmarks (b : Bool) (x : Ann) : depth 8 (x : P2) = (if b then 1 else -1) ↔
      (outer x : P2) ∈ B b := by
    cases b
    · exact (hoo x).trans (lW false ⟨outer x, hout (outer x).property⟩)
    · exact hoi x
  obtain ⟨ofun, rvv, rvw⟩ := o9
  have p8 (b : Bool) : fF
      (fun s : ℝ => (params b ((32 * s : ℝ) : Circle) : P2)) I := by
    cases b
    · exact (fyv false).congr (fun _ _ => (hR₀ _).symm)
    · apply (rvv.comp (fyv true)
        (fun s _ => (ab3 true _).property)).congr
      intro s _
      exact (rvw _).symm.trans (hP _).symm
  have rvx : outer.f8 := ⟨ofun, rvv, rvw⟩
  obtain ⟨q, hq, akv⟩ := mTk
    outer rvx B hB params p8 hmarks
  have kkv := aceT (q false) (akv false)
  obtain ⟨D, hD, hDv⟩ := kiW
    (fun _ => q false) (ContinuousMap.Homotopy.refl _) kkv
  let O := D.trans outer
  have hO : O.f8 := hD.trans rvx
  have eyU (z : Circle) : (O (ab3 false z) : P2) = ab3 false z := by
    change (outer (D (ab3 false z)) : P2) = _
    rw [hDv, hq false]
    exact hR₀ z
  have i1G (x : Ann) : depth 8 (x : P2) = 1 ↔ (O x : P2) ∈ C := by
    constructor
    · intro hx
      obtain ⟨z, rfl⟩ := (beC true).symm.subset hx
      change (outer (D (ab3 true z)) : P2) ∈ C
      rw [hDv]
      exact (hoi _).mp (bcZ true _)
    · intro hx
      have hxD := (hoi (D x)).mpr hx
      obtain ⟨z, hz⟩ := (beC true).symm.subset hxD
      have heq : x = ab3 true ((q false).symm z) := by
        apply D.injective
        rw [hDv, (q false).apply_symm_apply]
        exact hz.symm
      rw [heq]
      exact bcZ true _
  obtain ⟨gamma, kN⟩ := rvu O true hC₀ i1G
  let radial : C(Ann, Circle) :=
    ⟨fun x => (axd.symm x).2,
      axd.symm.continuous.snd⟩
  have ads (b : Bool) (z : Circle) : radial (ab3 b z) = z := by
    cases b <;> change (axd.symm (ab3 _ z)).2 = z
    · rw [← dtM, axd.symm_apply_apply]
    · rw [← dJ6, axd.symm_apply_apply]
  let rvy : C(Circle, Circle) := ⟨fun z => radial ⟨gamma z, hout (hC₀ (gamma z).property)⟩,
    radial.continuous.comp ((continuous_subtype_val.comp gamma.continuous).subtype_mk _)⟩
  have ncF : Nonempty (rvy.Homotopy (ContinuousMap.id Circle)) := by
    let c : C(Ann, Ann) := ⟨fun x => ⟨O x, hout (O x).property⟩,
      (continuous_subtype_val.comp O.continuous).subtype_mk _⟩
    let v : Bool → C(Circle, Circle) := fun b => if b then rvy else ContinuousMap.id Circle
    have hv (b : Bool) (z : Circle) : radial (c (ab3 b z)) = v b z := by
      cases b
      · exact (congrArg radial (Subtype.ext (eyU z))).trans (ads false z)
      · exact congrArg radial (Subtype.ext (kN z).symm)
    exact ⟨(mTp c radial v hv).symm⟩
  let B' : Bool → Set P2 := fun b => if b then rim true else C
  let params' : ∀ b, Circle ≃ₜ B' b := fun b => by cases b; exact gamma; exact R₁
  have hB' (b : Bool) : B' b ⊆ T₁ := by cases b; exact hC₁; exact hB₁
  have cEO (b : Bool) (x : Ann) : depth 8 (x : P2) = (if b then 1 else -1) ↔
      (inner x : P2) ∈ B' b := by
    cases b
    · exact hio x
    · exact (hii x).trans (lW true ⟨inner x, hin (inner x).property⟩)
  obtain ⟨o, ho, hov⟩ := hO
  have dl7 (b : Bool) : fF
      (fun s : ℝ => (params' b ((32 * s : ℝ) : Circle) : P2)) I := by
    cases b
    · apply (ho.comp (fyv true)
        (fun s _ => (ab3 true _).property)).congr
      intro s _
      exact (hov _).symm.trans (kN _).symm
    · exact (fyv true).congr (fun _ _ => (hR₁ _).symm)
  let i1H : C(T₁, Circle) := ⟨fun x => radial ⟨x, hin x.property⟩,
    radial.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hhom (b : Bool) : Nonempty
      ((⟨fun z => i1H ⟨params' b z, hB' b (params' b z).property⟩,
        i1H.continuous.comp ((continuous_subtype_val.comp (params' b).continuous).subtype_mk _)⟩ :
        C(Circle, Circle)).Homotopy (ContinuousMap.id Circle)) := by
    cases b
    · exact ncF
    · have heq : (⟨fun z => i1H ⟨R₁ z, hB₁ (R₁ z).property⟩,
          i1H.continuous.comp ((continuous_subtype_val.comp R₁.continuous).subtype_mk _)⟩ :
          C(Circle, Circle)) = ContinuousMap.id Circle := by
        ext z
        change radial ⟨R₁ z, _⟩ = z
        exact (congrArg radial (Subtype.ext (hR₁ z))).trans (ads true z)
      exact heq.symm ▸ (⟨ContinuousMap.Homotopy.refl (ContinuousMap.id Circle)⟩ :
        Nonempty ((ContinuousMap.id Circle).Homotopy (ContinuousMap.id Circle)))
  obtain ⟨J, hJ, hJv⟩ := aceS
    inner hinner B' hB' params' dl7 cEO i1H hhom
  exact ⟨O, J, gamma, ⟨o, ho, hov⟩, hJ, eyU, fun z => (kN z).symm,
    hJv false, fun z => (hJv true z).trans (hR₁ z)⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry unitInterval
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem rvS {r : ℝ → P2}
    (hr : fF r (Icc 0 1)) (hi : InjOn r (Icc 0 1))
    (ju : ∀ t ∈ Icc (0 : ℝ) 1, (r t).2 ∈ Icc (-1 : ℝ) 1)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, (r t).2 ∈ Ioo (-1 : ℝ) 1)
    (acR : (r 0).2 = -1) (htop : (r 1).2 = 1)
    (gYM : (r 0).1 = 0) (gYN : (r 1).1 = 0)
    (aXZ : ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ∀ k : ℤ, r s = r t + (32 * (k : ℝ), 0) → s = t ∧ k = 0)
    {c : ℝ} (hc : 0 < c)
    (hfinite : {x ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, (r x).1 = c + 32 * (k : ℝ)}.Finite)
    (hreg : ∀ (x : ℝ) (k : ℤ), x ∈ Icc (0 : ℝ) 1 → (r x).1 = c + 32 * (k : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (r y).1 - (c + 32 * (k : ℝ)) = m * (y - x))
    (habove : ∃ t ∈ Icc (0 : ℝ) 1, c < (r t).1) :
    ∃ (n : ℤ) (lo hi : ℝ) (D D' : Set P2) (H J : I → P2 ≃ₜ P2)
        (F Fi G Gi : (ℝ × P2) → P2),
      -32 < lo ∧ lo < 0 ∧ 0 < hi ∧ hi < 32 ∧ hi - lo < 32 ∧
      c8 P2 D (frontier D) ∧ c8 P2 D' (frontier D') ∧
      D ∪ D' ⊆ Ioo (-1 : ℝ) 1 ×ˢ Icc lo hi ∧
      H 0 = Homeomorph.refl P2 ∧ J 0 = Homeomorph.refl P2 ∧
      Continuous (fun z : I × P2 => H z.1 z.2) ∧
      Continuous (fun z : I × P2 => (H z.1).symm z.2) ∧
      Continuous (fun z : I × P2 => J z.1 z.2) ∧
      Continuous (fun z : I × P2 => (J z.1).symm z.2) ∧
      (∀ t : I, ∀ x : P2, x ∉ interior D → H t x = x) ∧
      (∀ t : I, ∀ x : P2, x ∉ interior D' → J t x = x) ∧
      (∀ t : I, ∀ x : P2, F ((t : ℝ), x) = H t x) ∧
      (∀ t : I, ∀ x : P2, Fi ((t : ℝ), x) = (H t).symm x) ∧
      (∀ t : I, ∀ x : P2, G ((t : ℝ), x) = J t x) ∧
      (∀ t : I, ∀ x : P2, Gi ((t : ℝ), x) = (J t).symm x) ∧
      (∀ K : SimplicialComplex ℝ P2, K.faces.Finite →
        fF F (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF Fi (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF G (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF Gi (Icc (0 : ℝ) 1 ×ˢ K.space)) ∧
      let Q (j : ℤ) := aEi r (c + 32 * (n : ℝ) + 32 * (j : ℝ))
      {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (J 1 (H 1 (Q j x))).2 = 0}.Finite ∧
      {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (J 1 (H 1 (Q j x))).2 = 0}.ncard + 2 =
        {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c + 32 * (j : ℝ)}.ncard ∧
      (∀ j : ℤ, ∀ x ∈ Icc (0 : ℝ) 1, (J 1 (H 1 (Q j x))).2 = 0 →
        ∃ u v m : ℝ, 0 ≤ u ∧ u < x ∧ x < v ∧ v ≤ 1 ∧ m ≠ 0 ∧
          ∀ y ∈ Icc u v, (J 1 (H 1 (Q j y))).2 = m * (y - x)) := by
  obtain ⟨c₀, d, k, a, b, u, v, B, _, ⟨n, hn⟩, hd, jhF, ha, hab, hb, huv,
    aqI, hball, _, sW, cpN, oL, hbase⟩ :=
    acfP hr hi ju kZ acR htop
      gYM gYN aXZ hc hfinite hreg habove
  have zW (j : ℤ) : c₀ + 32 * (j : ℝ) = c + 32 * ((n + j : ℤ) : ℝ) := by
    rw [hn, Int.cast_add]
    ring
  have a2v : ∀ (x : ℝ) (j : ℤ), x ∈ Icc (0 : ℝ) 1 → (r x).1 = c₀ + 32 * (j : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (r y).1 - (c₀ + 32 * (j : ℝ)) = m * (y - x) := by
    intro x j hx hz
    rw [zW] at hz ⊢
    exact hreg x (n + j) hx hz
  have axW : {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c₀ + 32 * (j : ℝ)} =
      {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c + 32 * (j : ℝ)} := by
    ext x
    constructor
    · rintro ⟨hx, j, hj⟩
      exact ⟨hx, n + j, (zW j) ▸ hj⟩
    · rintro ⟨hx, j, hj⟩
      refine ⟨hx, j - n, ?_⟩
      rw [zW, show n + (j - n) = j by omega]
      exact hj
  have cyb : {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c₀ + 32 * (j : ℝ)}.Finite :=
    axW.symm ▸ hfinite
  obtain ⟨ε, D, D', H, J, F, Fi, G, Gi, hε, oT, hD, hD', hDU,
    hzero, i1L, hcH, hciH, hcJ, hciJ, fpe, acfS, _, _, _,
    hF, hFi, hG, hGi, hPL, _, l7, hcount⟩ :=
    acfT hr hi aXZ jhF a2v k ha hab hb
      huv aqI hball sW cpN oL hbase
  obtain ⟨hfin, hcount, _⟩ := hcount cyb
  rw [axW] at hcount
  refine ⟨n, -ε, d + ε, D, D', H, J, F, Fi, G, Gi,
    by linarith, by linarith, by linarith, by linarith, by linarith,
    hD, hD', (fun x hx => ⟨(hDU hx).1, Ioo_subset_Icc_self (hDU hx).2⟩),
    hzero, i1L, hcH, hciH, hcJ, hciJ, fpe, acfS, hF, hFi, hG, hGi, hPL, ?_⟩
  rw [hn] at hfin hcount l7
  exact ⟨hfin, hcount, l7⟩
end PoincareMT.aY.dO
end
section
namespace PoincareMT.aY
theorem qNZ : dhy := by
  intro S hS
  obtain ⟨hS⟩ := hS
  obtain ⟨D, hD, cW, hSD, H, hmark, wD⟩ :=
    hS.absc
  exact ⟨D, hD, cW, Set.absd hSD H hmark wD⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {L : Submodule ℤ (κ → ℝ)} [Qm L]
  {α : Type*}
local notation "V" => ((ι → ℝ) × (κ → ℝ))
local notation "X" => lY ι κ L
local notation "C2" => Set.prod (closedBall (0 : ι → ℝ) 1) (closedBall (0 : κ → ℝ) 2)
local notation "pi" => awr ι κ L
theorem aQR.m3D
    {e : α → Qa X (Fin 3 → ℝ)}
    {h : Qa V (Fin 3 → ℝ)}
    (retained : aQR ι κ L e h)
    (S : Set X) (hS : Qd S) (bYQ : S ⊆ bD1 ι κ L 2) :
    ∃ P : Set V, P = C2 ∩ pi ⁻¹' S ∧ Qd P ∧
      ∃ q : P ≃ₜ S, ∀ x : P, (q x : X) = pi x := by
  let P : Set V := C2 ∩ pi ⁻¹' S
  have hpi : Qf pi :=
    continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp continuous_snd)
  have hP : Qd P :=
    ((isCompact_closedBall (0 : ι → ℝ) 1).prod
      (isCompact_closedBall (0 : κ → ℝ) 2)).inter_right (hS.isClosed.preimage hpi)
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let q0 : P → S := fun x => ⟨pi x, x.property.2⟩
  have aVd : Qf q0 := (hpi.comp continuous_subtype_val).subtype_mk _
  have bMZ : Function.Injective q0 := by
    intro x y hxy
    exact Subtype.ext (retained.cEw x.property.1 y.property.1
      (congrArg Subtype.val hxy))
  have bTD : Function.Surjective q0 := by
    intro y
    obtain ⟨x, hx, hxy⟩ := bYQ y.property
    refine ⟨⟨x, hx, ?_⟩, ?_⟩
    · change pi x ∈ S
      rw [hxy]
      exact y.property
    · exact Subtype.ext hxy
  let q : P ≃ₜ S :=
    (aVd.isClosedEmbedding bMZ).isEmbedding.toHomeomorphOfSurjective bTD
  exact ⟨P, rfl, hP, q, fun _ => rfl⟩
theorem aQR.rh2
    {e : α → Qa X (Fin 3 → ℝ)}
    {h : Qa V (Fin 3 → ℝ)}
    (retained : aQR ι κ L e h)
    {T : Set X} (region : dgT ι κ L e T) :
    ∃ (P : Set V) (r : ℝ),
      P = C2 ∩ pi ⁻¹' region.region ∧ Qd P ∧ 1 < r ∧ r < 2 ∧
        P ⊆ closedBall (0 : ι → ℝ) 1 ×ˢ ball (0 : κ → ℝ) r ∧
        ∃ q : P ≃ₜ region.region, ∀ x : P, (q x : X) = pi x := by
  obtain ⟨P, aQg, hP, q, hq⟩ := retained.m3D
    region.region region.compact region.iQC
  have hPC : P ⊆ C2 := by rw [aQg]; exact inter_subset_left
  have b0D : P ⊆ closedBall (0 : ι → ℝ) 1 ×ˢ ball (0 : κ → ℝ) 2 := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := region.mOF (q ⟨y, hy⟩).property
    rw [hq] at hxy
    have heq : x = y := retained.cEw
      ⟨hx.1, ball_subset_closedBall hx.2⟩ (hPC hy) hxy
    exact heq ▸ hx
  have hfree : Qd (Prod.snd '' P) := hP.image continuous_snd
  have abGt : Prod.snd '' P ⊆ ball (0 : κ → ℝ) 2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (b0D hx).2
  obtain ⟨s, hs2, hs⟩ := exists_lt_subset_ball hfree.isClosed abGt
  obtain ⟨r, hr, hr2⟩ := exists_between (max_lt hs2 (by norm_num : (1 : ℝ) < 2))
  refine ⟨P, r, aQg, hP, (le_max_right s 1).trans_lt hr, hr2, ?_, q, hq⟩
  intro x hx
  exact ⟨(hPC hx).1,
    ball_subset_ball ((le_max_left s 1).trans hr.le) (hs (mem_image_of_mem Prod.snd hx))⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem abKN
    {X ι : Type*} [Qb X] [T2Space X] [LocallyCompactSpace X]
    (c : ι → Qa X (Fin 3 → ℝ))
    (lV : ∀ i j, (c i).symm.trans (c j) ∈ jz (Fin 3 → ℝ))
    (hcover : ∀ x : X, ∃ i, x ∈ (c i).source)
    (d : Qa X (Fin 3 → ℝ)) (hd : d.source = univ)
    (e4w : ∀ J : Finset (Fin 3), bwH (Fin 3 → ℝ) J)
    {Q : Set X} (hQ : Qd Q) :
    ∃ (F : X ≃ₜ X) (U S : Set X),
      IsOpen U ∧ Qd S ∧ EqOn F id Sᶜ ∧ Q ⊆ U ∧
      ∀ i, k7 ((d ∘ F) ∘ (c i).symm)
        ((c i).target ∩ (c i).symm ⁻¹' U) := by
  classical
  obtain ⟨t, C, K, G, _, hQC, _, hK, abp⟩ :=
    OpenPartialHomeomorph.abKO
      c lV hcover hQ isOpen_univ (subset_univ Q)
  obtain ⟨n, f, _, q7, _, oD, hprefix⟩ := K.abKP hK
  let B : ℕ → Set (t → ℝ × (Fin 3 → ℝ)) := fun k =>
    ⋃ j : Fin n, ⋃ (_ : j.val < k), convexHull ℝ (f j : Set (t → ℝ × (Fin 3 → ℝ)))
  let P : ℕ → Set X := fun k => dJS G (B k)
  have n8 (i : Fin n) : f i ∈ K.faces := q7 ▸ mem_range_self i
  have hBK (k : ℕ) : B k ⊆ K.space := by
    intro x hx
    obtain ⟨j, _, hxj⟩ := mem_iUnion₂.mp hx
    exact K.convexHull_subset_space (n8 j) hxj
  have hBP (i : Fin n) : B i.val =
      ⋃ j ∈ Iio i, convexHull ℝ (f j : Set (t → ℝ × (Fin 3 → ℝ))) := by
    ext x
    simp only [B, mem_iUnion, mem_Iio, Fin.lt_def]
  have hBn : B n = K.space := by
    rw [← oD]
    ext x
    simp only [B, mem_iUnion]
    exact ⟨fun ⟨j, _, hx⟩ => ⟨j, hx⟩, fun ⟨j, hx⟩ => ⟨j, j.isLt, hx⟩⟩
  have hP0 : P 0 = ∅ := by simp [P, B, dJS]
  have abKQ (k : ℕ) (hk : k < n) :
      P (k + 1) = P k ∪ dJS G
        (convexHull ℝ (f ⟨k, hk⟩ : Set (t → ℝ × (Fin 3 → ℝ)))) := by
    have hnext : B (k + 1) = B k ∪
        convexHull ℝ (f ⟨k, hk⟩ : Set (t → ℝ × (Fin 3 → ℝ))) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        by_cases hjk : j.val < k
        · exact Or.inl (mem_iUnion₂.mpr ⟨j, hjk, hxj⟩)
        · have hj' : j.val < k + 1 := hj
          have hval : j.val = k :=
            Nat.le_antisymm (Nat.le_of_lt_succ hj') (Nat.le_of_not_gt hjk)
          have heq : j = ⟨k, hk⟩ := Fin.ext hval
          exact Or.inr (heq ▸ hxj)
      · rintro (hx | hx)
        · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨j, Nat.lt_succ_of_lt hj, hxj⟩
        · exact mem_iUnion₂.mpr ⟨⟨k, hk⟩, Nat.lt_succ_self k, hx⟩
    simp only [P, dJS, hnext, preimage_union, image_union]
  have abKR : Q ⊆ P n := by
    intro x hx
    let y : C := ⟨x, interior_subset (hQC hx)⟩
    refine ⟨G.symm y, ?_, ?_⟩
    · change (G.symm y : t → ℝ × (Fin 3 → ℝ)) ∈ B n
      rw [hBn]
      exact (G.symm y).property
    · change (G (G.symm y) : X) = x
      rw [G.apply_symm_apply]
  obtain ⟨F, U, S, hU, hS, _, hF, hPU, hPL⟩ :=
    abKS c d hd P hP0 n univ (by
      intro k hk d' hd' U hU hPU fxI
      let j : Fin n := ⟨k, hk⟩
      obtain ⟨i, a, oA, hinj, _⟩ := abp (f j) (n8 j)
      obtain ⟨hs, hindep, htarget, o7, afW, hinterior⟩ :=
        abKT K G (n8 j) (c i) a oA hinj
      have hPk : Qd (P k) := by
        apply abKU G _ (hBK k)
        rw [show k = j.val from rfl, hBP]
        exact (hprefix j).1
      have cW : (c i).symm '' intrinsicFrontier ℝ
          (convexHull ℝ ((f j).image a : Set (Fin 3 → ℝ))) ⊆ U := by
        rw [← afW]
        apply (abKV G ?_).trans hPU
        rw [show k = j.val from rfl, hBP]
        exact (hprefix j).2.1
      have hdis : Disjoint ((c i).symm '' intrinsicInterior ℝ
          (convexHull ℝ ((f j).image a : Set (Fin 3 → ℝ)))) (P k) := by
        rw [← hinterior]
        apply (abKW G ?_).symm
        rw [show k = j.val from rfl, hBP]
        exact (hprefix j).2.2
      obtain ⟨F, V, S, hV, hS, hSW, _, hF, hPV, hPL⟩ :=
        abKX c lV hcover d' e4w i
          ((f j).image a) hs hindep htarget hU isOpen_univ hPk.isClosed hPU
          (by rw [hd', inter_self]; exact subset_univ _) cW hdis fxI
      refine ⟨F, V, S, hV, hS, hSW, hF, ?_, hPL⟩
      rw [abKQ k hk, o7]
      exact hPV)
  exact ⟨F, U, S, hU, hS, hF, abKR.trans hPU, hPL⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
private theorem rkx {B : Set W}
    {e : frontier atW ≃ₜ frontier (aCJ B)}
    (P : dJN e) :
    ∃ u : (D2 ×ˢ Icc (-(P.width / 2)) (P.width / 2)) ≃ₜ P.wR,
      u.f8 ∧ ∀ x : D2 ×ˢ Icc (-(P.width / 2)) (P.width / 2),
        (u x : W) = P.map x := by
  have cQ : D2 ×ˢ Icc (-(P.width / 2)) (P.width / 2) ⊆
      D2 ×ˢ Icc (-P.width) P.width := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    constructor <;> linarith [hx.2.1, hx.2.2, P.anr]
  have hball := (arl (ι := Fin 2)).prod
    (aa2 (show -(P.width / 2) < P.width / 2 by
      linarith [P.anr]))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  have hf : fF P.map
      (D2 ×ˢ Icc (-(P.width / 2)) (P.width / 2)) := by
    rw [← hKs]
    exact P.afd.restrict K hK (hKs.subset.trans cQ)
  exact hf.akI (P.injective.mono cQ)
private theorem m5y {B : Set W}
    {e : frontier atW ≃ₜ frontier (aCJ B)}
    (P : dJN e) (x : V2 × ℝ)
    (hx : x ∈ D2 ×ˢ Icc (-(P.width / 2)) (P.width / 2)) :
    P.map x ∈ P.agy ↔ x.2 = -(P.width / 2) ∨ x.2 = P.width / 2 := by
  have gQr : x ∈ D2 ×ˢ Icc (-P.width) P.width := by
    refine ⟨hx.1, ?_⟩
    constructor <;> linarith [hx.2.1, hx.2.2, P.anr]
  constructor
  · rintro ⟨y, hy, heq⟩
    have gXp : y.2 = -(P.width / 2) ∨ y.2 = P.width / 2 := hy.2
    have eEe : y ∈ D2 ×ˢ Icc (-P.width) P.width := by
      refine ⟨hy.1, ?_⟩
      rcases gXp with ht | ht <;> rw [ht] <;>
        constructor <;> linarith [P.anr]
    have hxy : y = x := P.injective eEe gQr heq
    simpa only [hxy] using gXp
  · intro rP
    exact ⟨x, ⟨hx.1, rP⟩, rfl⟩
theorem abIS {B : Set W}
    {e : frontier atW ≃ₜ frontier (aCJ B)}
    (P : dJN e) (he : e.f8)
    (hR : Qd (aCJ B)) :
    ∃ H : atW ≃ₜ aCJ B, H.f8 ∧
      ∀ (x : frontier atW) (hx : (x : W) ∈ atW),
        (H ⟨x, hx⟩ : W) = e x := by
  let P0 := abFl P.anr P.dXv
  let delta := P.width / 2
  let beta := 14 - delta
  let R := D2 ×ˢ Icc (-delta) delta
  let F := frontier (D2 ×ˢ Icc delta beta)
  have hd : 0 < delta := half_pos P.anr
  have aZL : delta ≤ (1 / 4 : ℝ) := by
    dsimp [delta]
    linarith [P.dXv]
  have hlt : delta < beta := by dsimp [beta]; linarith
  have kL (x : V2 × ℝ) (hx : x ∈ R) :
      x ∈ D2 ×ˢ Icc (-P.width) P.width := by
    refine ⟨hx.1, ?_⟩
    dsimp [R, delta] at hx
    constructor <;> linarith [hx.2.1, hx.2.2, P.anr]
  have abLd : Qd atW :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℝ × ℝ) 2)).of_isClosed_subset
      (isClosed_Icc.prod (isClosed_Icc.preimage continuous_norm))
      (fun _ hx => ⟨hx.1, mem_closedBall_zero_iff.mpr hx.2.2⟩)
  have hR0 : Qd (aCJ bRd) := by
    rw [fxr]
    exact abLd
  have he0 : rhU.f8 := by
    obtain ⟨f, ⟨K, hK, hKs, _⟩, _⟩ := he
    exact ⟨id, ⟨K, hK, hKs,
      K.wY (ContinuousAffineMap.id ℝ W)⟩, fun _ => rfl⟩
  obtain ⟨bLQ⟩ := P0.rky he0 hR0
  obtain ⟨cQ1⟩ := P.rky he hR
  obtain ⟨u0, hu0, abLe⟩ := rkx P0
  obtain ⟨u1, hu1, abLf⟩ := rkx P
  let strip : P0.wR ≃ₜ P.wR := u0.symm.trans u1
  have aa9 : strip.f8 := hu0.symm.trans hu1
  have m5z (x : P0.wR) : P0.map (u0.symm x) = (x : W) :=
    (abLe (u0.symm x)).symm.trans (congrArg Subtype.val (u0.apply_symm_apply x))
  have knW (x : P0.wR) : (strip x : W) = P.map (u0.symm x) :=
    abLf (u0.symm x)
  let cut : frontier P0.vY ≃ₜ frontier P.vY :=
    bLQ.parametrization.symm.trans cQ1.parametrization
  have j8 : cut.f8 := bLQ.afd.symm.trans cQ1.afd
  have rkz (z : F) : (cut (bLQ.parametrization z) : W) = cQ1.parametrization z := by
    exact congrArg (fun p : F => (cQ1.parametrization p : W))
      (bLQ.parametrization.symm_apply_apply z)
  obtain ⟨_, _, boM, fxJ, cQL, _⟩ := P0.a9y hR0
  obtain ⟨_, _, _, iY3, dQn, _⟩ := P.a9y hR
  have cW : F = (Q2 ×ˢ Icc delta beta) ∪ (D2 ×ˢ ({delta, beta} : Set ℝ)) := by
    change frontier (D2 ×ˢ Icc delta beta) = _
    rw [frontier_prod_eq, isClosed_closedBall.closure_eq, isClosed_Icc.closure_eq,
      frontier_closedBall _ one_ne_zero, frontier_Icc hlt.le, union_comm]
  have jG (x : D2) : ((x : V2), delta) ∈ F :=
    cW.symm.subset (Or.inr ⟨x.property, Or.inl rfl⟩)
  have j4 (x : D2) : ((x : V2), beta) ∈ F :=
    cW.symm.subset (Or.inr ⟨x.property, Or.inr rfl⟩)
  have adq (x : P0.wR) :
      (x : W) ∈ P0.vY ↔ (strip x : W) ∈ P.vY := by
    have h0 : (x : W) ∈ P0.vY ↔ (x : W) ∈ P0.agy := by
      rw [← fxJ]
      exact (and_iff_right x.property).symm
    have h1 : (strip x : W) ∈ P.vY ↔ (strip x : W) ∈ P.agy := by
      rw [← iY3]
      exact (and_iff_right (strip x).property).symm
    calc
      (x : W) ∈ P0.vY ↔ (x : W) ∈ P0.agy := h0
      _ ↔ P0.map (u0.symm x) ∈ P0.agy := by rw [m5z]
      _ ↔ ((u0.symm x : R) : V2 × ℝ).2 = -delta ∨
          ((u0.symm x : R) : V2 × ℝ).2 = delta :=
        m5y P0 _ (u0.symm x).property
      _ ↔ P.map (u0.symm x) ∈ P.agy :=
        (m5y P _ (u0.symm x).property).symm
      _ ↔ (strip x : W) ∈ P.agy := by rw [knW]
      _ ↔ (strip x : W) ∈ P.vY := h1.symm
  have kS : P0.wR ∩ P0.vY ⊆ frontier P0.vY := by
    intro x hx
    exact boM.symm.subset (Or.inr (fxJ.subset hx))
  have hagree (x : W) (hxC : x ∈ P0.wR) (hxK : x ∈ P0.vY) :
      (strip ⟨x, hxC⟩ : W) = cut ⟨x, kS ⟨hxC, hxK⟩⟩ := by
    let p : R := u0.symm ⟨x, hxC⟩
    have anH : P0.map p = x := m5z ⟨x, hxC⟩
    have cQU : (p : V2 × ℝ).2 = -delta ∨ (p : V2 × ℝ).2 = delta := by
      apply (m5y P0 p p.property).mp
      rw [anH]
      exact fxJ.subset ⟨hxC, hxK⟩
    rcases cQU with hp | hp
    · let y : D2 := ⟨(p : V2 × ℝ).1, p.property.1⟩
      let z : F := ⟨((y : V2), beta), j4 y⟩
      have hp' : (p : V2 × ℝ) = ((y : V2), -delta) := Prod.ext rfl hp
      have hz0 : bLQ.parametrization z = ⟨x, kS ⟨hxC, hxK⟩⟩ := by
        apply Subtype.ext
        exact (bLQ.upper y (j4 y)).trans ((congrArg P0.map hp').symm.trans anH)
      have hcx : (cut ⟨x, kS ⟨hxC, hxK⟩⟩ : W) = cQ1.parametrization z :=
        (congrArg (fun w => (cut w : W)) hz0).symm.trans (rkz z)
      exact (knW ⟨x, hxC⟩).trans
        ((congrArg P.map hp').trans ((cQ1.upper y (j4 y)).symm.trans hcx.symm))
    · let y : D2 := ⟨(p : V2 × ℝ).1, p.property.1⟩
      let z : F := ⟨((y : V2), delta), jG y⟩
      have hp' : (p : V2 × ℝ) = ((y : V2), delta) := Prod.ext rfl hp
      have hz0 : bLQ.parametrization z = ⟨x, kS ⟨hxC, hxK⟩⟩ := by
        apply Subtype.ext
        exact (bLQ.lower y (jG y)).trans ((congrArg P0.map hp').symm.trans anH)
      have hcx : (cut ⟨x, kS ⟨hxC, hxK⟩⟩ : W) = cQ1.parametrization z :=
        (congrArg (fun w => (cut w : W)) hz0).symm.trans (rkz z)
      exact (knW ⟨x, hxC⟩).trans
        ((congrArg P.map hp').trans ((cQ1.lower y (jG y)).symm.trans hcx.symm))
  have m4W (x : frontier atW) (hx : (x : W) ∈ P0.wR) :
      (strip ⟨x, hx⟩ : W) = e x := by
    let p : R := u0.symm ⟨x, hx⟩
    have anH : P0.map p = (x : W) := m5z ⟨x, hx⟩
    have ah0 : P0.map p ∈ frontier (aCJ bRd) := by
      rw [fxr, anH]
      exact x.property
    have hpQ : (p : V2 × ℝ).1 ∈ Q2 := (P0.proper p (kL p p.property)).mp ah0
    have hs : aK4 p ∈ frontier atW := by
      change P0.map p ∈ frontier atW
      rw [anH]
      exact x.property
    have harg : (⟨aK4 p, hs⟩ : frontier atW) = x :=
      Subtype.ext anH
    exact (knW ⟨x, hx⟩).trans
      ((P.arn ⟨(p : V2 × ℝ).1, hpQ⟩ (p : V2 × ℝ).2
        (kL p p.property).2 hs).trans (congrArg (fun y => (e y : W)) harg))
  obtain ⟨annulus, _, aYz, _, _⟩ := rkA hd aZL
  have hstd (z : Q2 ×ˢ Icc delta beta) : aK4 z ∈ frontier atW := by
    rw [← aYz z]
    exact (annulus z).property.1
  have m4X (x : frontier atW) (hx : (x : W) ∈ frontier P0.vY) :
      (cut ⟨x, hx⟩ : W) = e x := by
    let z : F := bLQ.parametrization.symm ⟨x, hx⟩
    have hz0 : (bLQ.parametrization z : W) = x :=
      congrArg Subtype.val (bLQ.parametrization.apply_symm_apply ⟨x, hx⟩)
    have hx0 : (x : W) ∈ frontier (aCJ bRd) := by
      rw [fxr]
      exact x.property
    have iY4 : (z : V2 × ℝ) ∈ Q2 ×ˢ Icc delta beta := by
      rcases cW.subset z.property with hs | hc
      · exact hs
      have rP : (z : V2 × ℝ).2 = delta ∨ (z : V2 × ℝ).2 = beta := hc.2
      let y : D2 := ⟨(z : V2 × ℝ).1, hc.1⟩
      rcases rP with ht | ht
      · have hz' : z = (⟨((y : V2), delta), jG y⟩ : F) :=
          Subtype.ext (Prod.ext rfl ht)
        have hvalue : (bLQ.parametrization z : W) = P0.map ((y : V2), delta) :=
          (congrArg (fun w => (bLQ.parametrization w : W)) hz').trans (bLQ.lower y (jG y))
        have eEe : ((y : V2), delta) ∈ D2 ×ˢ Icc (-P.width) P.width :=
          kL _ ⟨y.property, by constructor <;> linarith⟩
        have hyQ : (y : V2) ∈ Q2 := (P0.proper _ eEe).mp (by
          rw [← hvalue, hz0]
          exact hx0)
        exact ⟨hyQ, by rw [ht]; exact ⟨le_rfl, hlt.le⟩⟩
      · have hz' : z = (⟨((y : V2), beta), j4 y⟩ : F) :=
          Subtype.ext (Prod.ext rfl ht)
        have hvalue : (bLQ.parametrization z : W) = P0.map ((y : V2), -delta) :=
          (congrArg (fun w => (bLQ.parametrization w : W)) hz').trans (bLQ.upper y (j4 y))
        have eEe : ((y : V2), -delta) ∈ D2 ×ˢ Icc (-P.width) P.width :=
          kL _ ⟨y.property, by constructor <;> linarith⟩
        have hyQ : (y : V2) ∈ Q2 := (P0.proper _ eEe).mp (by
          rw [← hvalue, hz0]
          exact hx0)
        exact ⟨hyQ, by rw [ht]; exact ⟨hlt.le, le_rfl⟩⟩
    have hs := hstd ⟨z, iY4⟩
    have hv0 : (bLQ.parametrization z : W) = aK4 z :=
      bLQ.side ⟨z, iY4⟩ z.property hs
    have harg : (⟨aK4 z, hs⟩ : frontier atW) = x :=
      Subtype.ext (hv0.symm.trans hz0)
    exact (cQ1.side ⟨z, iY4⟩ z.property hs).trans
      (congrArg (fun y => (e y : W)) harg)
  have hcover : P0.wR ∪ P0.vY = atW :=
    cQL.trans fxr
  exact abJg bLQ.ball cQ1.ball hcover dQn
    strip aa9 cut j8 adq kS hagree e m4W m4X
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY
private theorem knL
    {E V : Type*} [Qc E] [Qe ℝ E]
    [Qc V] [Qe ℝ V]
    {s b : Set E} (h : c8 V s b) :
    fF (id : E → E) s := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := h
  exact ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ E)⟩
private theorem abOy
    {E : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] {S T d D o q : Set E}
    (hS : c8 ((ℝ × ℝ) × ℝ) S (d ∪ o))
    (hT : c8 ((ℝ × ℝ) × ℝ) T (D ∪ o))
    (ho : c8 (ℝ × ℝ) o q)
    (hdo : d ∩ o = q) (hDo : D ∩ o = q)
    (e : d ≃ₜ D) (he : e.f8)
    (hfix : ∀ x : d, (x : E) ∈ q → (e x : E) = x) :
    ∃ H : S ≃ₜ T, H.f8 ∧
      (∀ x : o, (H ⟨x, hS.1 (Or.inr x.property)⟩ : E) = x) ∧
      ∀ x : d, (H ⟨x, hS.1 (Or.inl x.property)⟩ : E) = e x := by
  obtain ⟨bnd, aq1, abOz, abOA⟩ := rkX
    (knL ho) hdo hDo e he hfix
  have hS' : c8 ((ℝ × ℝ) × ℝ) S (o ∪ d) := by
    rwa [union_comm o d]
  have hT' : c8 ((ℝ × ℝ) × ℝ) T (o ∪ D) := by
    rwa [union_comm o D]
  obtain ⟨H, hH, hHb, _⟩ := hS'.exists_extension hT' bnd aq1
  refine ⟨H, hH, ?_, ?_⟩
  · intro x
    exact (congrArg (fun y : T => (y : E)) (hHb ⟨x, Or.inl x.property⟩)).trans (abOz x)
  · intro x
    exact (congrArg (fun y : T => (y : E)) (hHb ⟨x, Or.inr x.property⟩)).trans (abOA x)
private theorem rlI
    {E : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] {s u t v d D : Set E}
    (hsource : s ∩ u = d) (htarget : t ∩ v = D)
    (f : s ≃ₜ t) (g : u ≃ₜ v) (e : d ≃ₜ D)
    (hf : f.f8) (hg : g.f8)
    (hfd : ∀ x : d, (f ⟨x, (hsource.symm.subset x.property).1⟩ : E) = e x)
    (hgd : ∀ x : d, (g ⟨x, (hsource.symm.subset x.property).2⟩ : E) = e x) :
    ∃ H : (s ∪ u : Set E) ≃ₜ (t ∪ v : Set E), H.f8 ∧
      (∀ x : s, (H ⟨x, Or.inl x.property⟩ : E) = f x) ∧
      ∀ x : u, (H ⟨x, Or.inr x.property⟩ : E) = g x := by
  have hmem := f.aH0 e
    (fun _ hx => (hsource.symm.subset hx).1)
    (fun _ hx => (htarget.symm.subset hx).1) (fun x => Subtype.ext (hfd x))
  have adq (x : s) : (x : E) ∈ u ↔ (f x : E) ∈ v := by
    have hx : (x : E) ∈ u ↔ (x : E) ∈ d := by
      rw [← hsource]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (f x : E) ∈ D ↔ (f x : E) ∈ v := by
      rw [← htarget]
      simp only [mem_inter_iff, (f x).property, true_and]
    exact hx.trans ((hmem x).trans hy)
  have hagree (x : E) (hxs : x ∈ s) (hxu : x ∈ u) :
      (f ⟨x, hxs⟩ : E) = g ⟨x, hxu⟩ := by
    have hxd : x ∈ d := hsource.subset ⟨hxs, hxu⟩
    exact (hfd ⟨x, hxd⟩).trans (hgd ⟨x, hxd⟩).symm
  exact Homeomorph.a8h f g hf hg adq hagree
private theorem rlJ
    {ι : Type*} [Fintype ι] (hdim : Fintype.card ι = 3)
    (F : gXf ι) (R : ei9 F) :
    ∃ C : Bool → Set (ι → ℝ),
      (∀ j, c8 ((ℝ × ℝ) × ℝ) (C j) (R.disk j ∪ F.outer j)) ∧
      (∀ j, C j ⊆ Icc F.lower F.upper) ∧
      R.carrier ∩ C false = R.disk false ∧
      (R.carrier ∪ C false) ∩ C true = R.disk true ∧
      (R.carrier ∪ C false) ∪ C true = Icc F.lower F.upper := by
  obtain ⟨C₀, C₁, hC₀, hC₁, koa, kob, aWG, a4L, hcover⟩ :=
    abML hdim F.rjD R.ball R.cMQ
      (R.gXn false) (R.gXn true) (F.gXg false) (F.gXg true)
      (R.gXo false) (R.gXo true) (R.du6 false) (R.du6 true)
      R.knV F.rjE (R.iY2 false) (R.iY2 true)
      F.frontier_eq F.rjF
  let C : Bool → Set (ι → ℝ) := fun j => if j then C₁ else C₀
  refine ⟨C, ?_, ?_, aWG, a4L, hcover⟩
  · intro j
    cases j <;> assumption
  · intro j
    cases j <;> assumption
theorem abLT
    {ι : Type*} [Fintype ι] (hdim : Fintype.card ι = 3)
    (F : gXf ι) (S T : ei9 F)
    (e : ∀ j, S.disk j ≃ₜ T.disk j) (he : ∀ j, (e j).f8)
    (hfix : ∀ j (x : S.disk j), (x : ι → ℝ) ∈ F.rim j → (e j x : ι → ℝ) = x) :
    ∃ Q : (ι → ℝ) ≃ₜ (ι → ℝ),
      fF (Q : (ι → ℝ) → (ι → ℝ)) (Icc F.lower F.upper) ∧
      Q '' S.carrier = T.carrier ∧
      EqOn Q id (interior (Icc F.lower F.upper))ᶜ := by
  obtain ⟨CS, hCS, _, hCS₀, rlK, dmk⟩ := rlJ hdim F S
  obtain ⟨CT, hCT, _, hCT₀, hCT₁, gcj⟩ := rlJ hdim F T
  have hsd (R : ei9 F) (j : Bool) : R.disk j ⊆ R.carrier := by
    intro x hx
    cases j with
    | false => exact R.ball.1 (Or.inl (Or.inr hx))
    | true => exact R.ball.1 (Or.inr hx)
  have hss (R : ei9 F) : F.side ⊆ R.carrier :=
    fun _ hx => R.ball.1 (Or.inl (Or.inl hx))
  obtain ⟨bnd, aq1, abOE, abOF, abOG⟩ :=
    abMt F S T e he hfix
  obtain ⟨M, hM, m6u, _⟩ := S.ball.exists_extension T.ball bnd aq1
  have iNn (x : F.side) : (M ⟨x, hss S x.property⟩ : ι → ℝ) = x :=
    (congrArg (fun y : T.carrier => (y : ι → ℝ))
      (m6u ⟨x, Or.inl (Or.inl x.property)⟩)).trans (abOE x)
  have hMd (j : Bool) (x : S.disk j) :
      (M ⟨x, hsd S j x.property⟩ : ι → ℝ) = e j x := by
    cases j with
    | false =>
        exact (congrArg (fun y : T.carrier => (y : ι → ℝ))
          (m6u ⟨x, Or.inl (Or.inr x.property)⟩)).trans (abOF x)
    | true =>
        exact (congrArg (fun y : T.carrier => (y : ι → ℝ))
          (m6u ⟨x, Or.inr x.property⟩)).trans (abOG x)
  have hcap (j : Bool) : ∃ N : CS j ≃ₜ CT j, N.f8 ∧
      (∀ x : F.outer j, (N ⟨x, (hCS j).1 (Or.inr x.property)⟩ : ι → ℝ) = x) ∧
      ∀ x : S.disk j, (N ⟨x, (hCS j).1 (Or.inl x.property)⟩ : ι → ℝ) = e j x :=
    abOy (hCS j) (hCT j) (F.gXg j)
      (S.gXo j) (T.gXo j) (e j) (he j) (hfix j)
  choose N hN ft0 hNd using hcap
  obtain ⟨H₀, hH₀, rlL, hH₀N⟩ := rlI hCS₀ hCT₀
    M (N false) (e false) hM (hN false) (hMd false) (hNd false)
  have fxR (x : S.disk true) :
      (H₀ ⟨x, (rlK.symm.subset x.property).1⟩ : ι → ℝ) = e true x :=
    (rlL ⟨x, hsd S true x.property⟩).trans (hMd true x)
  obtain ⟨H₁, hH₁, rlM, hH₁N⟩ := rlI rlK hCT₁
    H₀ (N true) (e true) hH₀ (hN true) fxR (hNd true)
  let H : (Icc F.lower F.upper) ≃ₜ (Icc F.lower F.upper) :=
    (Homeomorph.setCongr dmk.symm).trans (H₁.trans (Homeomorph.setCongr gcj))
  have hH : H.f8 := hH₁.setCongr dmk gcj
  have rlN (x : S.carrier) :
      (H ⟨x, S.cMQ x.property⟩ : ι → ℝ) = M x :=
    (rlM ⟨x, Or.inl x.property⟩).trans (rlL x)
  have auH (x : Icc F.lower F.upper)
      (hx : (x : ι → ℝ) ∈ frontier (Icc F.lower F.upper)) : H x = x := by
    apply Subtype.ext
    rcases F.frontier_eq.subset hx with (kH | o9) | o9
    · exact (rlN ⟨x, hss S kH⟩).trans (iNn ⟨x, kH⟩)
    · exact (rlM ⟨x, Or.inr ((hCS false).1 (Or.inr o9))⟩).trans
        ((hH₀N ⟨x, (hCS false).1 (Or.inr o9)⟩).trans (ft0 false ⟨x, o9⟩))
    · exact (hH₁N ⟨x, (hCS true).1 (Or.inr o9)⟩).trans (ft0 true ⟨x, o9⟩)
  let Q := H.aY7 isClosed_Icc auH
  have rlO (x : S.carrier) : Q x = (M x : ι → ℝ) :=
    (H.bBo isClosed_Icc auH (S.cMQ x.property)).trans (rlN x)
  refine ⟨Q, ?_, ?_, ?_⟩
  · obtain ⟨f, hf, hHf⟩ := hH
    exact hf.congr fun x hx => (hHf ⟨x, hx⟩).symm.trans
      (H.bBo isClosed_Icc auH hx).symm
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [rlO ⟨x, hx⟩]
      exact (M ⟨x, hx⟩).property
    · intro y hy
      let x := M.symm ⟨y, hy⟩
      refine ⟨x, x.property, ?_⟩
      rw [rlO x]
      exact congrArg Subtype.val (M.apply_symm_apply ⟨y, hy⟩)
  · intro x hx
    exact H.kgE isClosed_Icc auH hx
end PoincareMT.aY
end
section
open Set Metric Geometry alF
namespace PoincareMT.aY.a57
local notation "P" => ((ℝ × ℝ) × ℝ)
local notation "V" => (Fin 3 → ℝ)
private def abJe : P ≃ₗ[ℝ] V where
  toFun p := ![p.1.1, p.1.2, p.2]
  invFun x := ((x 0, x 1), x 2)
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' r p := by ext i; fin_cases i <;> rfl
noncomputable def coordinates : P ≃ᴬ[ℝ] V :=
  abJe.toContinuousLinearEquiv.toContinuousAffineEquiv
theorem a33 (p : P) : coordinates p = ![p.1.1, p.1.2, p.2] := rfl
noncomputable def bHf (j : Bool) : ℝ := if j then 3 / 2 else -(3 / 2)
def lowerBound : V := ![-1, -1, -2]
def upperBound : V := ![1, 1, 2]
def side : Set V := coordinates '' rE (-(3 / 2)) (3 / 2)
def outer (j : Bool) : Set V := coordinates ''
  if j then dZY (3 / 2) 2 else dhJ (-2) (-(3 / 2))
def rim (j : Bool) : Set V := coordinates '' bzh (bHf j)
theorem m3B : coordinates '' bUX (-2) 2 = Icc lowerBound upperBound := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    change (p.1.1 ∈ Icc (-1 : ℝ) 1 ∧ p.1.2 ∈ Icc (-1 : ℝ) 1) ∧
      p.2 ∈ Icc (-2 : ℝ) 2 at hp
    constructor
    · intro i
      fin_cases i
      · exact hp.1.1.1
      · exact hp.1.2.1
      · exact hp.2.1
    · intro i
      fin_cases i
      · exact hp.1.1.2
      · exact hp.1.2.2
      · exact hp.2.2
  · intro hx
    refine ⟨((x 0, x 1), x 2), ?_, ?_⟩
    · exact ⟨⟨⟨hx.1 0, hx.2 0⟩, ⟨hx.1 1, hx.2 1⟩⟩, ⟨hx.1 2, hx.2 2⟩⟩
    · ext i
      fin_cases i <;> rfl
private theorem rjC (j : Bool) {p : P}
    (hp : p ∈ if j then dZY (3 / 2) 2 else dhJ (-2) (-(3 / 2))) :
    if j then (3 / 2 : ℝ) ≤ p.2 ∧ p.2 ≤ 2 else
      (-2 : ℝ) ≤ p.2 ∧ p.2 ≤ -(3 / 2) := by
  cases j with
  | false =>
      rcases hp with hp | hp
      · exact hp.2
      · rw [show p.2 = -2 from hp.2]
        norm_num
  | true =>
      rcases hp with hp | hp
      · exact hp.2
      · rw [show p.2 = 2 from hp.2]
        norm_num
private theorem abJf :
    ((rE (-2) 2 ∪ aA7 (-2)) ∪ aA7 2) =
      (rE (-(3 / 2)) (3 / 2) ∪ dhJ (-2) (-(3 / 2))) ∪
        dZY (3 / 2) 2 := by
  ext p
  constructor
  · rintro ((hp | hp) | hp)
    · by_cases hlo : p.2 ≤ -(3 / 2 : ℝ)
      · exact Or.inl (Or.inr (Or.inl ⟨hp.1, hp.2.1, hlo⟩))
      · by_cases hhi : (3 / 2 : ℝ) ≤ p.2
        · exact Or.inr (Or.inl ⟨hp.1, hhi, hp.2.2⟩)
        · exact Or.inl (Or.inl ⟨hp.1, (lt_of_not_ge hlo).le, (lt_of_not_ge hhi).le⟩)
    · exact Or.inl (Or.inr (Or.inr hp))
    · exact Or.inr (Or.inr hp)
  · rintro ((hp | hp) | hp)
    · exact Or.inl (Or.inl ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    · rcases hp with hp | hp
      · exact Or.inl (Or.inl ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩)
      · exact Or.inl (Or.inr hp)
    · rcases hp with hp | hp
      · exact Or.inl (Or.inl ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩)
      · exact Or.inr hp
noncomputable def frame : gXf (Fin 3) := by
  have agg := (dIA (by norm_num : (-2 : ℝ) < 2)).affine_image
    coordinates.toContinuousAffineMap coordinates.injective.injOn
  change c8 P (coordinates '' bUX (-2) 2)
    (coordinates '' ((rE (-2) 2 ∪ aA7 (-2)) ∪ aA7 2)) at agg
  rw [m3B] at agg
  have cW := agg.aGR (by simp [Module.finrank_prod])
  refine {
    lower := lowerBound
    upper := upperBound
    side := side
    outer := outer
    rim := rim
    rjD := ?_
    gXg := ?_
    rjE := ?_
    frontier_eq := ?_
    rjF := ?_
    rjG := ?_
  }
  · rwa [cW]
  · intro j
    cases j with
    | false =>
        exact (m4U (by norm_num : (-2 : ℝ) < -(3 / 2))).affine_image
          coordinates.toContinuousAffineMap coordinates.injective.injOn
    | true =>
        exact (m4V (by norm_num : (3 / 2 : ℝ) < 2)).affine_image
          coordinates.toContinuousAffineMap coordinates.injective.injOn
  · apply Set.disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
    have hqp : q = p := coordinates.injective heq
    subst q
    have hlo := rjC false hp
    have hhi := rjC true hq
    norm_num only [Bool.false_eq_true, if_false, if_true] at hlo hhi
    linarith [hlo.2, hhi.1]
  · rw [cW, abJf]
    simp only [image_union, side, outer, Bool.false_eq_true, if_false, if_true]
  · refine ⟨coordinates ((1, 0), (3 / 2)), mem_image_of_mem coordinates ?_⟩
    norm_num [bzh, bgk, bHf]
  · have hmap := (rjH
      (by norm_num : -(3 / 2 : ℝ) < 3 / 2)).postcomp coordinates.toContinuousAffineMap
    obtain ⟨K, hK, hKs⟩ := hmap.a9z
    exact ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ V)⟩
end PoincareMT.aY.a57
end
section
open Set Geometry
namespace PoincareMT.aY
theorem abJc
    {ι : Type*} [Fintype ι] (F : gXf ι)
    (S : ei9 F)
    (P : Set (ι → ℝ)) (delta : Bool → Set (ι → ℝ))
    (hPL : P ⊆ Icc F.lower F.upper)
    (bpA : P ∩ frontier (Icc F.lower F.upper) = F.side)
    (hdP : ∀ j, delta j ⊆ P)
    (eey : ∀ j, delta j ∩ F.side = F.rim j)
    (hdisjoint : Disjoint (delta false) (delta true))
    (A : (ι → ℝ) ≃ₜ (ι → ℝ))
    (f99 : EqOn A id (interior (Icc F.lower F.upper))ᶜ)
    (hball : c8 ((ℝ × ℝ) × ℝ) (A '' P)
      ((F.side ∪ A '' delta false) ∪ A '' delta true))
    (aj9 : ∀ j, c8 (ℝ × ℝ) (A '' delta j) (F.rim j)) :
    ∃ T : ei9 F,
      T.carrier = A '' P ∧ ∀ j, T.disk j = A '' delta j := by
  have dYA (x : ι → ℝ) (hx : x ∈ frontier (Icc F.lower F.upper)) : A x = x :=
    f99 hx.2
  have kH : F.side ⊆ frontier (Icc F.lower F.upper) :=
    fun _ hx => F.frontier_eq.symm.subset (Or.inl (Or.inl hx))
  have o9 (j : Bool) : F.outer j ⊆ frontier (Icc F.lower F.upper) := by
    intro x hx
    apply F.frontier_eq.symm.subset
    cases j with
    | false => exact Or.inl (Or.inr hx)
    | true => exact Or.inr hx
  have lW (j : Bool) : F.rim j ⊆ F.side :=
    fun _ hx => ((S.du6 j).symm.subset hx).2
  have himage (s : Set (ι → ℝ)) (hs : s ⊆ frontier (Icc F.lower F.upper)) :
      A '' s = s := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rwa [dYA x (hs hx)]
    · intro x hx
      exact ⟨x, hx, dYA x (hs hx)⟩
  have hAL : A '' P ⊆ Icc F.lower F.upper := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    have hfix : A (A x) = A x :=
      f99 (fun hi => hnot (interior_subset hi))
    have heq : A x = x := A.injective hfix
    exact hnot (heq.symm ▸ hPL hx)
  have m6p (j : Bool) : delta j ∩ F.outer j = F.rim j := by
    apply Subset.antisymm
    · intro x hx
      have byb : x ∈ F.side := bpA.subset ⟨hdP j hx.1, o9 j hx.2⟩
      exact (eey j).subset ⟨hx.1, byb⟩
    · intro x hx
      exact ⟨((eey j).symm.subset hx).1, (F.gXg j).1 hx⟩
  refine ⟨{
    carrier := A '' P
    disk := fun j => A '' delta j
    ball := hball
    cMQ := hAL
    gXn := aj9
    gXo := ?_
    du6 := ?_
    knV := ?_
    iY2 := ?_
  }, rfl, fun _ => rfl⟩
  · intro j
    rw [← himage (F.outer j) (o9 j), ← image_inter A.injective,
      m6p j, himage (F.rim j) ((lW j).trans kH)]
  · intro j
    rw [← himage F.side kH, ← image_inter A.injective,
      eey j, himage (F.rim j) ((lW j).trans kH)]
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hyx : y = x := A.injective heq
    exact Set.disjoint_left.mp hdisjoint hx (hyx ▸ hy)
  · intro j
    apply Subset.antisymm
    · intro x hx
      obtain ⟨y, hy, heq⟩ := hball.1 hx.1
      have hyx : y = x := A.injective (heq.trans (dYA x (o9 j hx.2)).symm)
      have hxP : x ∈ P := hyx ▸ hy
      have byb : x ∈ F.side := bpA.subset ⟨hxP, o9 j hx.2⟩
      exact (S.iY2 j).subset ⟨Or.inl (Or.inl byb), hx.2⟩
    · intro x hx
      refine ⟨?_, (F.gXg j).1 hx⟩
      have hxd : x ∈ A '' delta j := (aj9 j).1 hx
      cases j with
      | false => exact Or.inl (Or.inr hxd)
      | true => exact Or.inr hxd
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ)) [Qm L] [IsZLattice ℝ L]
  {α β : Type*}
local notation "V3" => (Fin 3 → ℝ)
local notation "X" => lY ι κ L
local notation "R" => p7 ι κ L
local notation "V" => ((ι ⊕ κ) → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)
local notation "D" => ap1 J
theorem m4H
    (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hindex : Fintype.card ι + Fintype.card κ = 3) (jG : Fintype.card ι ≤ 2)
    (he : j3 e R) (hd : aex ι κ L d)
    (prime : ccO ι κ L e)
    (approximation : ∀ charts : Set (Qa X V3),
      dhz
        (fun c : charts => (c : Qa X V3)) d R)
    (rigidity : ∀ charts : Set (Qa X V3),
      cMU ι κ L
        (fun c : charts => (c : Qa X V3)) d)
    (P : Set X) (hP : Nonempty (aiV ι κ L e P))
    (U : Set R) (hBU : (Subtype.val : R → X) ⁻¹' frontier R ⊆ U)
    (fq : aIT e d (ContinuousMap.id R) U)
    {r : ℝ} (hr : 1 < r) (hr2 : r < 2) :
    ∃ (charts : Set (Qa X V3)) (N : Set X),
      IsOpen N ∧ P ∪ frontier R ⊆ N ∧
      alo (fun c : charts => (c : Qa X V3)) R ∧
      aIT e (fun c : charts => (c : Qa X V3))
        (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' N) ∧
      aIT (fun c : charts => (c : Qa X V3)) e
        (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' N) ∧
      ∃ g : abh ι κ L ≃ₜ abh ι κ L,
        bbz (fun c : charts => (c : Qa X V3)) d
          (bjS ι κ L g) ∧
        ∃ G : D ≃ₜ D,
          (∀ x, ((bgs ι κ (G x)).1,
              QuotientAddGroup.mk (bgs ι κ (G x)).2) =
            g ((bgs ι κ x).1,
              QuotientAddGroup.mk (bgs ι κ x).2)) ∧
          (∀ x : D, (x : V) ∈ frontier D → G x = x) ∧
          ∃ bound > 0, (∀ x : D, ‖(G x : V) - x‖ ≤ bound) ∧
            ∃ p : Qa V V,
              p.source = univ ∧ p.target = ball 0 2 ∧
              (∀ x, ‖x‖ ≤ 1 → p x = x) ∧
              (∀ x ∈ D, ‖x‖ ≤ r → p x = x) ∧
              k7 p p.source ∧
              k7 p.symm p.target ∧
              ∃ A : V ≃ₜ V,
                (∀ x : D, A (p x) = p (G x)) ∧
                Nonempty (ContinuousMap.HomotopyWith (ContinuousMap.id V) ⟨A, A.continuous⟩
                  (fun f => IsHomeomorph f ∧ (∀ x, 2 ≤ ‖x‖ → f x = x) ∧
                    ∀ x ∈ Dᶜ ∪ frontier D, f x = x)) := by
  obtain ⟨charts, N, hN, hPN, hirr, hee', he'e⟩ :=
    prime hindex jG inferInstance he P hP
  let e' := fun c : charts => (c : Qa X V3)
  let W : Set R := (Subtype.val : R → X) ⁻¹' N ∩ U
  have hW : aIT e' d (ContinuousMap.id R) W := by
    simpa only [ContinuousMap.comp_id, ContinuousMap.coe_id, preimage_id_eq, id_eq, e', W] using
      fq.comp he'e
  have hBW : (Subtype.val : R → X) ⁻¹' frontier R ⊆ W := by
    intro x hx
    exact ⟨hPN (Or.inr hx), hBU hx⟩
  obtain ⟨phi, jw, kZ, aro⟩ :=
    abK7 ι κ L e' d (approximation charts)
      hirr.1 hd W hW.acq hBW hW
  obtain ⟨g, abw, _, ⟨Hg⟩⟩ :=
    rigidity charts hindex jG hd hirr (hd.abK8 ι κ L hindex)
      phi jw kZ aro
  obtain ⟨G, hG, bpx, bound, hbound, a1t⟩ :=
    abK9 ι κ L g Hg
  obtain ⟨p, hps, hpt, bX1, fSw, bG1, dJQ, hcompact⟩ :=
    abKu (ι ⊕ κ) J hr hr2
  obtain ⟨A, hA, abLa⟩ := hcompact G bound hbound.le a1t bpx
  exact ⟨charts, N, hN, hPN, hirr, hee', he'e, g, abw, G, hG, bpx,
    bound, hbound, a1t, p, hps, hpt, bX1, fSw, bG1, dJQ, A, hA, abLa⟩
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "W" => lY (Fin 0) (Fin 3) afV
local notation "Y" => ((Set.singleton c4n)ᶜ : Set W)
local notation "V3" => (Fin 3 → ℝ)
instance afAe : T2Space Y := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  exact m5v.isEmbedding.t2Space
instance afAf : ParacompactSpace Y := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  exact m5v.isClosedEmbedding.paracompactSpace
theorem abK5
    (h : Qa ayp.Ambient V3) (hsource : h.source = univ)
    (wall : ∀ e : Y → Qa Y V3, b2X e)
    (A : Set Y) (hA : Qd A) :
    ∃ (f : W → ayp.Ambient) (e : Y → Qa Y V3)
      (r : ℝ) (i : Y) (K : Set Y),
      IsLocalHomeomorphOn f Y ∧ j3 e univ ∧
      Qd K ∧ j3 e K ∧ Nonempty (oG e (frontier K)) ∧
      A ⊆ interior K ∧ 0 < r ∧ r ≤ 1 / 64 ∧
      (∀ j, EqOn (e j) (fun x : Y => h (f x)) (e j).source) ∧
      ∀ x : V3, ‖x‖ ≤ r →
        ∃ z : Y, (z : W) = (0, QuotientAddGroup.mk x) ∧
          z ∈ interior K ∧ z ∈ (e i).source ∧ e i z = h (ayp.vector x) := by
  obtain ⟨f, e, hf, he, hconn, j6, heq, r, i, hr, dsP, ana⟩ :=
    abK6 h hsource
  have b8K (x : V3) (hx : ‖x‖ ≤ r) :
      (0, QuotientAddGroup.mk x) ∈ ({c4n}ᶜ : Set W) := by
    obtain ⟨z, hz, _, _⟩ := ana x hx
    rw [← hz]
    exact z.property
  let q : closedBall (0 : V3) r → Y := fun x =>
    ⟨(0, QuotientAddGroup.mk (x : V3)),
      b8K x (mem_closedBall_zero_iff.mp x.property)⟩
  have hq : Qf q := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun x : closedBall (0 : V3) r =>
      ((0 : Fin 0 → ℝ), QuotientAddGroup.mk (x : V3)))
    exact continuous_const.prodMk (QuotientAddGroup.continuous_mk.comp continuous_subtype_val)
  have hcompact : Qd (A ∪ range q) := hA.union (isCompact_range hq)
  obtain ⟨K, S, hK, _, hKD, _, hS, _, cW, alI, _⟩ :=
    wall e univ he hconn (by simpa only [frontier_univ] using isCompact_empty)
      j6 (A ∪ range q) hcompact (subset_univ _)
  have lU : A ∪ range q ⊆ interior K := by
    let u : ↥(univ : Set ↥Y) ≃ₜ ↥Y := Homeomorph.Set.univ ↥Y
    intro x hx
    have hx' : (⟨x, mem_univ x⟩ : ↥(univ : Set ↥Y)) ∈
        interior ((Subtype.val : ↥(univ : Set ↥Y) → ↥Y) ⁻¹' K) :=
      alI (Or.inl hx)
    change (⟨x, mem_univ x⟩ : ↥(univ : Set ↥Y)) ∈
      interior ((u : ↥(univ : Set ↥Y) → ↥Y) ⁻¹' K) at hx'
    rw [← u.preimage_interior K] at hx'
    exact hx'
  have aaW : Nonempty (oG e (frontier K)) := by
    simp only [frontier_univ, empty_union] at cW
    rw [cW]
    exact hS
  refine ⟨f, e, r, i, K, hf, he, hK, hKD, aaW,
    fun x hx => lU (Or.inl hx), hr, dsP, heq, ?_⟩
  intro x hx
  obtain ⟨z, hz, hzi, m5w⟩ := ana x hx
  refine ⟨z, hz, lU (Or.inr ?_), hzi, m5w⟩
  exact ⟨⟨x, mem_closedBall_zero_iff.mpr hx⟩, Subtype.ext hz.symm⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "W" => lY (Fin 0) (Fin 3) afV
local notation "V3" => (Fin 3 → ℝ)
theorem abIA
    {α : Type*} (e : α → Qa W V3)
    (i : α) (x : W) (hx : x ∈ (e i).source) :
    ∃ P : Set W, x ∈ P ∧
      Nonempty (aiV (Fin 0) (Fin 3)
        afV e P) := by
  classical
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let : T2Space W := e4r.isEmbedding.t2Space
  let z : V3 := e i x
  obtain ⟨eps, oQ, htarget⟩ := Metric.isOpen_iff.mp (e i).open_target z
    ((e i).map_source hx)
  let r : ℝ := eps / 2
  have hr : 0 < r := half_pos oQ
  let a : V3 ≃ₜ V3 := (Homeomorph.smulOfNeZero r hr.ne').trans
    (ContinuousAffineEquiv.constVAdd ℝ V3 z).toHomeomorph
  let f : V3 →ᴬ[ℝ] V3 :=
    ContinuousAffineMap.const ℝ V3 z + r • ContinuousAffineMap.id ℝ V3
  have ha (u : V3) : a u = z + r • u := rfl
  have hf (u : V3) : f u = a u := rfl
  let C : Set V3 := closedBall 0 1
  let B : Set V3 := a '' C
  have hBC : B ⊆ (e i).target := by
    rintro y ⟨u, hu, rfl⟩
    apply htarget
    rw [mem_ball, dist_eq_norm, ha, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    have hu' : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hbound : r * ‖u‖ ≤ r := by nlinarith
    exact hbound.trans_lt (by dsimp [r]; linarith)
  let P : Set W := (e i).symm '' B
  have hB : Qd B := (isCompact_closedBall (0 : V3) 1).image a.continuous
  have hP : Qd P := hB.image_of_continuousOn ((e i).symm.continuousOn.mono hBC)
  let b : C ≃ₜ P := (a.image C).trans
    ((e i).symm.homeomorphOfImageSubsetSource hBC rfl)
  have hb (u : C) : (b u : W) = (e i).symm (a u) := rfl
  have hBP : (e i).symm.IsImage B P := by
    intro u hu
    constructor
    · rintro ⟨v, hv, heq⟩
      exact ((e i).symm.injOn (hBC hv) hu heq) ▸ hv
    · exact fun hv => mem_image_of_mem _ hv
  have a6D : frontier B = a '' sphere (0 : V3) 1 := by
    change frontier (a '' closedBall (0 : V3) 1) = _
    rw [← a.image_frontier, frontier_closedBall _ one_ne_zero]
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKC, _⟩, _⟩, _⟩ :=
    (arl : c8 V3 C (sphere (0 : V3) 1))
  have asx : fF f K.space :=
    ⟨K, hK, rfl, K.wY f⟩
  have oA : e5 e ((e i).symm ∘ f) C := by
    change e5 e ((e i).symm ∘ f) (closedBall (0 : V3) 1)
    rw [← hKC]
    apply cwN K hK asx i
    intro u hu
    rw [hf]
    exact hBC ⟨u, hKC.subset hu, rfl⟩
  have hball : adW e P (frontier P) := {
    aoY := hP.isClosed.frontier_subset
    parametrization := b
    map := (e i).symm ∘ f
    map_eq := fun u => congrArg (e i).symm (hf u)
    afd := oA
    aBy := by
      intro u
      rw [hb]
      rw [hBP.frontier.apply_mem_iff (hBC ⟨u, u.property, rfl⟩), a6D]
      exact a.injective.mem_set_image }
  have hxP : x ∈ P := by
    refine ⟨z, ?_, (e i).left_inv hx⟩
    exact ⟨0, mem_closedBall_self zero_le_one, by simp only [ha, smul_zero, add_zero]⟩
  have hR : p7 (Fin 0) (Fin 3) afV = univ := by
    ext y
    have hy : y.1 = 0 := Subsingleton.elim _ _
    simp [p7, hy]
  refine ⟨P, hxP, ⟨{
    ball := hball
    a0c := by rw [hR]; exact subset_univ P
    position := Or.inl ⟨by simp, by rw [hR, interior_univ]; exact subset_univ P⟩
  }⟩⟩
end PoincareMT.aY
end
