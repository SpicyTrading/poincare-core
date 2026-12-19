/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import PoincareCore.Part465
import PoincareCore.Part466
local notation:max "Qa" => AddCircle
local notation:max "Qb" => LinearIndependent
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uIN
    (N : ajz) {K kappa R s : ℝ} (hK : N.aW9 K)
    (cQ : max K 0 * aAU N.metric < Real.pi / 2)
    (aaS : 0 < kappa) (b0O : K ≤ kappa ^ 2) (tO : kappa * R < Real.pi)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V)
    (hUV : Disjoint U V) (hcover : U ∪ V = (frontier U)ᶜ)
    (cW : frontier U = frontier V) (hsub : closure U ⊆ ap4)
    {e : d6 → d6} {Omega : Set d6}
    (aoV : IsOpen Omega) (cz8 : (0 : d6) ∈ Omega)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e Omega)
    (d7 : ∀ u w : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 u)
        (mfderiv (𝓡 2) (𝓡 2) e 0 w) = inner ℝ u w)
    (ow : ∀ v ∈ Omega, N.metric.og (fun t : ℝ => e (t • v))
      {t : ℝ | t • v ∈ Omega})
    (ab8 : ∀ v ∈ Omega, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Omega)
    {v theta : d6} (hv : v ∈ Omega) (aZy : v ≠ 0) (hvR : ‖v‖ ≤ R)
    (dmS : ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ closure U)
    (hvi : InjOn (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) 1))
    (lX : ‖theta‖ = 1) (hs : 0 < s) (hsv : s • theta ∈ Omega)
    (uIO : ∀ t ∈ Icc 0 s, e (t • theta) ∈ closure U)
    (j6 : e v = e (s • theta))
    (nZ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc 0 s,
      e (t • v) = e (b • theta) → (t = 0 ∧ b = 0) ∨ (t = 1 ∧ b = s))
    (afr : ∀ w : d6,
      N.metric.c7 e v v w = inner ℝ v w)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : HasFDerivAt phi L.toContinuousLinearMap (e 0)) (hzero : phi (e 0) = 0)
    (aij : ∀ᶠ z in 𝓝 (e 0), z ∈ closure U → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) :
    ∃ b ∈ Ioo 0 s, ∃ z : d6,
      ‖z‖ ≤ R ∧ (∀ t ∈ Icc (0 : ℝ) 1, e (t • z) ∈ closure U) ∧
        e z = e (b • theta) ∧ z ≠ b • theta := by
  have hell : 0 < ‖v‖ := norm_pos_iff.mpr aZy
  have aEn : max K 0 * aAU N.metric < Real.pi :=
    cQ.trans (by linarith [Real.pi_pos])
  obtain ⟨alpha, beta, ha, hb, hga, hgb, hua, hub, ha0, hb0, haT, hbs,
      hav, hbv, axW, had, _⟩ := uIF
    N aoV cz8 he d7 ow ab8 hv aZy lX hs hsv j6 nZ
  have uIP : MapsTo alpha (Icc 0 ‖v‖) (closure U) := by
    intro t ht
    rw [hav t ht]
    exact dmS _ ⟨div_nonneg ht.1 hell.le, (div_le_one hell).mpr ht.2⟩
  have oFR : MapsTo beta (Icc 0 s) (closure U) := by
    intro t ht
    rw [hbv t ht]
    exact uIO t ht
  obtain ⟨W, Y, _, _, _, _, _, _, _, _, hfW, _, _, _, jxx, ayv,
      ⟨aSF, L0, hd0, hz0, uIQ, uIR, h93⟩,
      bLI, L1, hd1, hz1, uIS, _, h95⟩ :=
    uII N hK aEn hU hV hpV hbV hUV
      hcover cW hsub ha hb hell hs hga hgb (hb0.trans ha0.symm) (hbs.trans haT.symm)
      axW hua hub uIP oFR L (ha0.symm ▸ jw) (ha0.symm ▸ hzero)
      (ha0.symm ▸ aij)
  have hbi := h8S N hK aEn hU hV hpV hbV hUV
    hcover cW hsub hb hgb hub oFR L (hb0.symm ▸ jw) (hb0.symm ▸ hzero)
      (hb0.symm ▸ aij)
  have hreg := oFS N hK aaS b0O
    aoV cz8 he d7 ow ab8 hv
      ((mul_le_mul_of_nonneg_left hvR aaS.le).trans_lt tO)
      (fun t ht => hsub (dmS t ht))
  obtain ⟨F, hFs, _, hFe, _, hFi⟩ :=
    uIT aoV he (ab8 v hv) hvi hreg
  have he0 : DifferentiableAt ℝ e 0 :=
    ((contMDiffOn_iff_contDiffOn.mp he).contDiffAt
      (aoV.mem_nhds cz8)).differentiableAt (by simp)
  have hev : DifferentiableAt ℝ e v :=
    ((contMDiffOn_iff_contDiffOn.mp he).contDiffAt
      (aoV.mem_nhds hv)).differentiableAt (by simp)
  have uIU : deriv alpha 0 = fderiv ℝ e 0 (‖v‖⁻¹ • v) :=
    oCS he0 (ha.differentiable (by simp) 0) hell (by
      intro t ht
      simpa only [smul_smul, div_eq_mul_inv] using hav t ht)
  have uIV : deriv beta 0 = fderiv ℝ e 0 theta :=
    oCS he0 (hb.differentiable (by simp) 0) hs hbv
  have uIW : fderiv ℝ e 0 v = ‖v‖ • deriv alpha 0 := by
    rw [uIU, map_smul, smul_smul, mul_inv_cancel₀ hell.ne', one_smul]
  have oFT : fderiv ℝ e v v = ‖v‖ • deriv alpha ‖v‖ := by
    rw [had, map_smul, smul_smul, mul_inv_cancel₀ hell.ne', one_smul]
  have leU : L0 (fderiv ℝ e 0 v) = (‖v‖, 0) := by
    rw [uIW, map_smul, ← uIQ, L0.apply_symm_apply]
    simp
  have leV : L0 (fderiv ℝ e 0 theta) = (0, 1) := by
    rw [← uIV, ← uIR, L0.apply_symm_apply]
  have uIX : L1 (deriv alpha ‖v‖) = (-1, 0) := by
    apply L1.symm.injective
    rw [L1.symm_apply_apply]
    rw [show ((-1, 0) : ℝ × ℝ) = -(1, 0) by simp]
    rw [map_neg, uIS, neg_neg]
  have yP : (L1 (fderiv ℝ e v v)).1 < 0 := by
    rw [oFT, map_smul, uIX]
    simpa using neg_neg_of_pos hell
  have leW : N.metric.agT (alpha ‖v‖)
      (-deriv alpha ‖v‖) (-deriv beta s) < Real.pi / 2 := by
    have hnonneg : 0 ≤ N.metric.agT (alpha 0) (deriv alpha 0) (deriv beta 0) :=
      Real.arccos_nonneg _
    linarith
  rw [N.metric.jlS] at leW
  have uIY := congrArg (fun p : d6 =>
    N.metric.agT p (deriv alpha ‖v‖ : d6)
      (deriv beta s : d6)) haT
  rw [uIY] at leW
  have hangle : N.metric.agT (e v) (fderiv ℝ e v v) (deriv beta s) < Real.pi / 2 := by
    rw [oFT, N.metric.b9u _ _ _ hell]
    exact leW
  have kH : alpha '' Icc 0 ‖v‖ = (fun t : ℝ => e (t • v)) '' Icc 0 1 := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t / ‖v‖, ⟨div_nonneg ht.1 hell.le, (div_le_one hell).mpr ht.2⟩,
        (hav t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      have htT : ‖v‖ * t ∈ Icc 0 ‖v‖ :=
        ⟨mul_nonneg hell.le ht.1, by nlinarith only [ht.2, hell]⟩
      refine ⟨‖v‖ * t, htT, ?_⟩
      rw [hav _ htT, mul_div_cancel_left₀ _ hell.ne']
  rw [kH] at hfW
  obtain ⟨b, hbI, z, hzR, h96, h97, hzne⟩ :=
    uID N F hFe hFi hs hell hvR
      (fun t ht => hFs ⟨t, ht, rfl⟩) he0 hev hb hbi hb0 hbs hfW L0 L1
      (ha0 ▸ hd0) (ha0 ▸ hz0) (ha0 ▸ h93) leU leV
      (haT ▸ hd1) (haT ▸ hz1)
      (by simpa only [haT] using h95.mono (fun _ hz hmem => (hz.mp hmem).1))
      yP afr hangle
  refine ⟨b, hbI, z, hzR, fun t ht => jxx (h96 t ht), ?_, hzne⟩
  exact h97.trans (hbv b (Ioo_subset_Icc_self hbI))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem lcW
    (N : ajz)
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma)
    {x y T : ℝ} (hT : 0 < T) (hgi : InjOn gamma (Icc 0 T))
    (h0 : gamma 0 = r9 1 x)
    (h1 : gamma T = r9 1 y)
    (lU : ∀ t ∈ Ioo 0 T, 1 < ‖gamma t‖)
    (ow : N.metric.og gamma (Icc 0 T))
    (a0A : N.metric.inner (gamma 0) (deriv gamma 0) (deriv gamma 0) = 1)
    (horth : N.metric.inner (r9 1 x)
      (deriv (r9 1) x) (deriv gamma 0) = 0)
    (as2 : 0 < inner ℝ (r9 1 x) (deriv gamma 0))
    (yP : Qb ℝ
      (![deriv (r9 1) y, deriv gamma T] :
        Fin 2 → d6))
    (p8 : |y - x| < acA)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V)
    (hfU : frontier U =
      r9 1 '' Icc (min x y) (max x y) ∪ gamma '' Icc 0 T)
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (hsub : closure U ⊆ ap4)
    {K delta r mu : ℝ} (hK : N.aW9 K)
    (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (tO : aki N.metric 1 (min x y) (max x y) ≤ r) :
    False := by
  have hxy : x ≠ y := by
    intro heq
    have aAW : gamma 0 = gamma T := by rw [h0, h1, heq]
    exact hT.ne (hgi ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ aAW)
  have hd : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  let p : ℝ → ℝ := fun s => x + (y - x) * s
  let alpha : ℝ → d6 := r9 1 ∘ p
  have hp0 : p 0 = x := by simp only [p, mul_zero, add_zero]
  have hp1 : p 1 = y := by dsimp only [p]; ring
  have aSN : p '' Icc (0 : ℝ) 1 = Icc (min x y) (max x y) := by
    change ((fun z => x + z) ∘ fun s => (y - x) * s) '' Icc (0 : ℝ) 1 = _
    rw [← uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num), image_comp,
      image_const_mul_uIcc, image_const_add_uIcc]
    simp only [mul_zero, mul_one, add_zero, show x + (y - x) = y by ring]
    rfl
  have u7 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : p s ∈ Icc (min x y) (max x y) := by
    rw [← aSN]
    exact mem_image_of_mem p hs
  have dl7 : max x y - min x y < acA := by
    simpa only [max_sub_min_eq_abs] using p8
  have erA := cHI dl7
  have aal : ContDiff ℝ ∞ alpha :=
    (bqB 1).comp (by dsimp only [p]; fun_prop)
  have lcX : InjOn alpha (Icc (0 : ℝ) 1) := by
    intro s hs t ht heq
    have heq' := erA (u7 s hs) (u7 t ht) heq
    exact mul_left_cancel₀ hd (add_left_cancel heq')
  have ha0 : alpha 0 = r9 1 x :=
    congrArg (r9 1) hp0
  have ha1 : alpha 1 = r9 1 y :=
    congrArg (r9 1) hp1
  have aM5 : alpha '' Icc (0 : ℝ) 1 =
      r9 1 '' Icc (min x y) (max x y) := by
    change (r9 1 ∘ p) '' Icc (0 : ℝ) 1 = _
    rw [image_comp, aSN]
  have h5y (s : ℝ) : HasDerivAt p (y - x) s := by
    simpa only [p, mul_one] using! ((hasDerivAt_id s).const_mul (y - x)).const_add x
  have lcY (s : ℝ) : deriv alpha s =
      (y - x) • deriv (r9 1) (p s) :=
    (((bqB 1).differentiable (by simp) (p s)).hasDerivAt.scomp
      s (h5y s)).deriv
  have uEF (s : ℝ) : deriv (r9 1) s ≠ 0 := by
    intro hz
    have hpos := b5B N one_ne_zero s
    simp only [aot, RiemannianMetric.cV,
      a4e, hz, map_zero, Real.sqrt_zero] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  have oEo (s : ℝ) : deriv alpha s ≠ 0 := by
    rw [lcY]
    exact smul_ne_zero hd (uEF (p s))
  have nZ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      alpha s = gamma t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = T) := by
    intro s hs t ht heq
    by_cases ht0 : t = 0
    · subst t
      exact Or.inl ⟨lcX hs ⟨le_rfl, zero_le_one⟩ (heq.trans (h0.trans ha0.symm)), rfl⟩
    by_cases htT : t = T
    · subst t
      exact Or.inr ⟨lcX hs ⟨zero_le_one, le_rfl⟩ (heq.trans (h1.trans ha1.symm)), rfl⟩
    have hnorm := lU t
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htT⟩
    rw [← heq] at hnorm
    exact False.elim ((lt_irrefl (1 : ℝ))
      (by simpa only [alpha, Function.comp_apply, bg7] using hnorm))
  have hunit : ∀ t ∈ Icc 0 T,
      N.metric.inner (gamma t) (deriv gamma t) (deriv gamma t) = 1 := by
    have h := ery N hT ow Subset.rfl
      (by simpa only [a4e] using a0A)
    simpa only [a4e] using h
  have lcZ : N.metric.inner (alpha 0) (deriv alpha 0) (deriv gamma 0) = 0 := by
    rw [ha0, lcY, hp0]
    simp only [map_smul, smul_apply, smul_eq_mul, horth, mul_zero]
  have uEG : Qb ℝ
      (![-deriv alpha 1, -deriv gamma T] : Fin 2 → d6) := by
    rw [lcY, hp1, LinearIndependent.pair_neg_left_iff,
      LinearIndependent.pair_neg_right_iff]
    have abK : Qb ℝ
        (![(y - x) • deriv (r9 1) y,
          (1 : ℝ) • deriv gamma T] : Fin 2 → d6) :=
      (LinearIndependent.pair_smul_smul_iff (isUnit_iff_ne_zero.mpr hd) isUnit_one).mpr yP
    simpa only [one_smul] using abK
  have cW : frontier U = alpha '' Icc (0 : ℝ) 1 ∪ gamma '' Icc 0 T := by
    rw [aM5]
    exact hfU
  exact uEH N aal hg zero_lt_one hT
    lcX hgi (h0.trans ha0.symm) (h1.trans ha1.symm) nZ (oEo 0)
    (fun s _ => oEo s) ow hunit lcZ uEG min_le_max
    erA aM5 hU hV hdisj cW hfV hclosure aNL (ha0.symm ▸ as2) hsub
    hK aqn aeW aed (by linarith only [dl7]) tO
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Matrix
namespace PoincareMT
theorem uJh
    (N : ajz) {base sigma eta : ℝ → d6}
    (hb : ContDiff ℝ ∞ base) (hs : ContDiff ℝ ∞ sigma) (he : ContDiff ℝ ∞ eta)
    {q S u T c : ℝ} (hq : 0 < q) (hS : 0 < S) (huT : u < T) (hc : 0 < c)
    (hbi : InjOn base (Icc 0 q)) (hsi : InjOn sigma (Icc 0 S))
    (hei : InjOn eta (Icc u T))
    (hstart : sigma 0 = base 0) (j6 : sigma S = eta T) (hjoin : base q = eta u)
    (le0 : deriv base q ≠ 0) (aks : deriv eta u = c • deriv base q)
    (uJi : ∀ x ∈ Icc 0 q, ∀ t ∈ Icc u T, base x = eta t → x = q ∧ t = u)
    (jxz : ∀ x ∈ Icc 0 q, ∀ s ∈ Icc 0 S, base x = sigma s → x = 0 ∧ s = 0)
    (uJj : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc u T, sigma s = eta t → s = S ∧ t = T)
    (l7 : ∀ t ∈ Ioo 0 q, deriv base t ≠ 0) (cfT : deriv base 0 ≠ 0)
    (horth : N.metric.inner (base 0) (deriv base 0) (deriv sigma 0) = 0)
    (bPc : N.metric.og eta (Icc u T))
    (eND : N.metric.og sigma (Icc 0 S))
    (dAK : ∀ t ∈ Icc u T, N.metric.inner (eta t) (deriv eta t) (deriv eta t) = 1)
    (cry : ∀ t ∈ Icc 0 S, N.metric.inner (sigma t) (deriv sigma t) (deriv sigma t) = 1)
    (hind : Qb ℝ (![-deriv eta T, -deriv sigma S] :
      Fin 2 → d6))
    {a b : ℝ} (hab : a ≤ b)
    (bte : InjOn (r9 1) (Icc a b))
    (agL : base '' Icc 0 q = r9 1 '' Icc a b)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = base '' Icc 0 q ∪ (sigma '' Icc 0 S ∪ eta '' Icc u T))
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (as2 : 0 < inner ℝ (base 0) (deriv sigma 0))
    (hsub : closure U ⊆ ap4)
    {K delta r mu : ℝ} (hK : N.aW9 K)
    (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (p8 : b ≤ a + acA)
    (tO : aki N.metric 1 a b ≤ r) : False := by
  let tail (t : ℝ) := eta (t + u)
  let gamma (e : Bool) := if e then tail else base
  let L (e : Bool) := if e then T - u else q
  have u7 {t : ℝ} (ht : t ∈ Icc 0 (T - u)) : t + u ∈ Icc u T :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htd (t : ℝ) : deriv tail t = deriv eta (t + u) := by
    change deriv (fun t => eta (t + u)) t = _
    rw [deriv_comp_add_const]
  have bAn : tail '' Icc 0 (T - u) = eta '' Icc u T := by
    change (eta ∘ fun t => t + u) '' Icc 0 (T - u) = _
    rw [image_comp, image_add_const_Icc]
    simp only [zero_add, sub_add_cancel]
  have uJk : N.metric.og tail (Icc 0 (T - u)) := by
    intro t ht
    exact bPc.comp_add u t (u7 ht)
  have bCe (t : ℝ) (ht : t ∈ Icc 0 (T - u)) :
      N.metric.inner (tail t) (deriv tail t) (deriv tail t) = 1 := by
    change N.metric.inner (eta (t + u)) (deriv tail t : d6)
      (deriv tail t : d6) = 1
    rw [htd]
    exact dAK (t + u) (u7 ht)
  have hg (e : Bool) : ContDiff ℝ ∞ (gamma e) := by
    cases e
    · exact hb
    · exact he.comp (contDiff_id.add contDiff_const)
  have hL (e : Bool) : 0 < L e := by
    cases e
    · exact hq
    · exact sub_pos.mpr huT
  have hgi (e : Bool) : InjOn (gamma e) (Icc 0 (L e)) := by
    cases e
    · exact hbi
    · intro s hs t ht heq
      exact add_right_cancel (hei (u7 hs) (u7 ht) heq)
  have uJl : ∀ x ∈ Icc 0 q, ∀ t ∈ Icc 0 (T - u),
      base x = tail t → x = q ∧ t = 0 := by
    intro x hx t ht heq
    have hh := uJi x hx (t + u) (u7 ht) heq
    exact ⟨hh.1, by linarith [hh.2]⟩
  have uJm : ∀ t ∈ Icc 0 (T - u), ∀ s ∈ Icc 0 S,
      tail t = sigma s → t = T - u ∧ s = S := by
    intro t ht s hs heq
    have hh := uJj s hs (t + u) (u7 ht) heq.symm
    exact ⟨by linarith [hh.2], hh.1⟩
  have arA : frontier U = gamma false '' Icc 0 (L false) ∪
      gamma true '' Icc 0 (L true) ∪ sigma '' Icc 0 S := by
    change frontier U = base '' Icc 0 q ∪ tail '' Icc 0 (T - u) ∪ sigma '' Icc 0 S
    rw [bAn]
    exact cW.trans (by ac_rfl)
  have iaf : Qb ℝ (![-deriv tail (T - u), -deriv sigma S] :
      Fin 2 → d6) := by
    simpa only [htd, sub_add_cancel] using hind
  exact uEI N gamma sigma L hg hs hL hS hc
    hgi hsi hstart (by simpa only [gamma, tail, L, if_true, sub_add_cancel] using j6)
    (by simpa only [gamma, tail, L, if_true, Bool.false_eq_true, if_false, zero_add] using hjoin)
    le0 (by simpa only [gamma, L, if_true, Bool.false_eq_true, if_false, htd, zero_add]
      using aks) uJl jxz uJm l7 cfT horth uJk eND bCe cry
    iaf hab bte agL hU hV hUV arA hfV hclosure aNL as2 hsub
    hK aqn aeW aed p8 tO
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv.bL7
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
  {H : adv E} {T : ∀ k, aqf (H.segment k)}
  {A1 : ℝ} {hA1 : 0 < A1} {phi : ℕ → ℕ}
  {G : asG
    (fun k => H.apK T A1 (phi k))
    (fun k => H.aAk T A1 hA1 (phi k))}
  {q : G.f9.carrier} {a : ℝ}
  {D : bL7 H T A1 hA1 phi G q a}
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2400000 in
theorem fhx.if0 (L : fhx D)
    (P : kD.{u}) (jw : StrictMono phi)
    {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ k t, t ∈ Icc (-(a / 8)) 0 → ∀ x : ak9 (D.b9 k),
      ((D.bhu k).connection t).iQ x ≤ K) :
    letI := D.bje.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := D.bje.isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ t ∈ Icc (-(a / 8)) 0, ∀ x : D.aUA,
      (L.flow.connection t).aaO x := by
  let := D.bje.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := D.bje.isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro t ht x
  apply (L.flow.connection t).lol
    (L.flow.connection t).dBG x
  intro v w
  let f (k : ℕ) := D.cmh (L.subsequence k)
  let g (k : ℕ) := (D.bhu (L.subsequence k)).metric t
  let V (k : ℕ) := mfderiv (𝓡 3) (𝓡 3) (f k) x v
  let W (k : ℕ) := mfderiv (𝓡 3) (𝓡 3) (f k) x w
  have zL : Tendsto (fun k => D.jDo (L.subsequence k) t ht (f k x))
      atTop (𝓝 0) :=
    (D.vmw P jw hK kq t ht
      (fun k => D.cmh k x)).comp L.ahP.tendsto_atTop
  have hcoeff : Tendsto (fun k => (g k).c7 (f k) x) atTop
      (𝓝 (L.coefficients (t, x))) := by
    simpa only [aaI.aax] using
      (L.fNP t ht x.property).fst_nhds
  have heval (u z : EuclideanSpace ℝ (Fin 3)) :
      Tendsto (fun k => (g k).c7 (f k) x u z) atTop
        (𝓝 (L.coefficients (t, x) u z)) :=
    ((ContinuousLinearMap.apply ℝ ℝ z).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (_ →L[ℝ] ℝ) u).continuous.tendsto _).comp hcoeff)
  have acN : Tendsto (fun k => M04.aj1 (g k) (f k x) (V k) (W k)) atTop
      (𝓝 (L.coefficients (t, x) v v * L.coefficients (t, x) w w -
        L.coefficients (t, x) v w ^ 2)) := by
    exact ((heval v v).mul (heval w w)).sub ((heval v w).pow 2)
  have jG : Tendsto
      (fun k => -D.jDo (L.subsequence k) t ht (f k x) *
        M04.aj1 (g k) (f k x) (V k) (W k)) atTop (𝓝 0) := by
    simpa only [neg_zero, zero_mul] using zL.neg.mul acN
  exact le_of_tendsto_of_tendsto jG (L.jA5 t ht x v w v w)
    (Eventually.of_forall fun k =>
      D.vmx P (L.subsequence k) t ht (f k x) (V k) (W k))
end PoincareMT.nF.adv.bL7
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 3200000 in
theorem vkH
    (P : kD.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 10000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E) (W : baH H),
        epsilon ≤ oB →
        ∀ (G : asG
          (fun k => H.apK W.iG W.radius (W.ac2 k))
          (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))),
          letI := G.f9.topologicalSpace
          letI := G.f9.chartedSpace
          letI := G.f9.isManifold
          ∀ (_D0 : aO G.adP)
            (L : d9 G.adP) (j : ℕ), L.center = G.base →
            L.carrier ⊆ G.exhaustion j →
            ∀ (sigma : ℕ → ℕ), StrictMono sigma →
            ∀ (f : ℕ → aZ → ℝ),
              (∀ k, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f k)) →
              (∀ k z, |f k z| < epsilon⁻¹ / 32) →
              (∀ k, (H.aD8 W.iG W.radius W.radius_pos
                W.ac2 G (sigma k)) '' L.lK =
                  range (fun z =>
                    ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
                      (z, f k z))) →
              ∀ q : G.f9.carrier,
                (∀ᶠ k in atTop, (G.embedding (sigma k) q).val.val ∉
                  ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                    (f k)) →
                G.adP.edist G.base q ≤ ENNReal.ofReal
                  ((4 * aJe) * L.scale + 2 * W.radius) := by
  obtain ⟨oB, hpos, cQ, dbs⟩ :=
    vkI P
  refine ⟨oB, hpos, cQ, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let : Bundle.RiemannianBundle
      (TangentSpace (𝓡 3) : G.f9.carrier → Type _) :=
    ⟨G.adP.toRiemannianMetric⟩
  intro D0 L j cIt ctX sigma oO f hf hbound bdH q kH
  obtain ⟨ell, arf⟩ := dbs H W hepsilon G D0 q L j cIt ctX
    sigma oO f hf hbound bdH kH
  obtain ⟨jq, lpR⟩ : ∃ jq, q ∈ G.exhaustion jq := by
    have hq : q ∈ ⋃ i, G.exhaustion i := by rw [G.aR6]; exact mem_univ _
    exact mem_iUnion.mp hq
  obtain ⟨k, vkJ, vkK, hkq⟩ := (arf.and
    ((oO.tendsto_atTop.eventually
      (G.u8O ell)).and
        (oO.tendsto_atTop.eventually (eventually_ge_atTop jq)))).exists
  obtain ⟨_, hkj, a, ha, gamma, h0, h1, kN, w7, uj⟩ := vkJ
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun i => subset_closure.trans (G.bkG i))
  have hdist := vkK a q
    (hmono hkj (ctX (L.abQ ha))) (hmono hkq lpR)
    gamma 0 1 zero_le_one kN h0 h1 w7
  obtain ⟨alpha, ha0, ha1, aal, _, vkL, _, _⟩ :=
    fht L (cIt ▸ L.aay) ha
  have aaW : G.adP.edist G.base a <
      ENNReal.ofReal ((4 * aJe) * L.scale) :=
    (Manifold.riemannianEDist_le_pathELength aal.contMDiffOn ha0 ha1 zero_le_one).trans_lt
      vkL
  have mo : 0 < (4 * aJe) * L.scale :=
    mul_pos (mul_pos (by norm_num) cgh) L.iO
  calc
    G.adP.edist G.base q ≤ G.adP.edist G.base a + G.adP.edist a q :=
      Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal ((4 * aJe) * L.scale) +
        2 * ENNReal.ofReal W.radius :=
      add_le_add aaW.le (hdist.trans (mul_le_mul_right uj.le 2))
    _ = ENNReal.ofReal ((4 * aJe) * L.scale + 2 * W.radius) := by
      rw [ENNReal.ofReal_add mo.le (mul_nonneg (by norm_num) W.radius_pos.le),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
open PoincareMT.Proofs.nF.bFS
set_option maxHeartbeats 2400000 in
theorem vlO
    {epsilon C A : ℝ}
    {E : ∀ n : ℕ, amR.{u} epsilon C A
      ((n : ℝ) + 1) ((n : ℝ) + 1)}
    (H : adv E) (W : baH H)
    (G : asG
      (fun k => H.apK W.iG W.radius (W.ac2 k))
      (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (D0 : aO G.adP) (q : G.f9.carrier),
      0 < D0.aF q → epsilon < 1 / 3 →
      ∀ (sigma : ℕ → ℕ), StrictMono sigma →
      ∀ (N : ∀ k, d9
        ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.metric
          (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time)),
        (∀ k, (N k).epsilon = epsilon) →
        (∀ k, (N k).center = (G.embedding (sigma k) q).val.val) →
        ∀ j : ℕ, (∀ᶠ k in atTop, j ≤ sigma k ∧ ∀ x ∈ (N k).carrier,
          |((N k).dD x).2| ≤ 2 * epsilon⁻¹ / 3 →
            x ∈ (fun y => (G.embedding (sigma k) y).val.val) '' G.exhaustion j) →
          ∀ᶠ k in atTop, j ≤ sigma k ∧
            ∃ V : cgp G.adP (3 * epsilon / 2),
              V.center = q ∧ V.scale = (D0.aF q) ^ (-1 / 2 : ℝ) ∧
              V.connection = D0 ∧ V.carrier ⊆ G.exhaustion j ∧
              ∀ z : e8, V.cO z =
                (H.aD8 W.iG W.radius W.radius_pos
                  W.ac2 G (sigma k)).symm ((N k).cO z) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q hscalar cQ sigma oO N oQ hcenter j w7
  have aYS : 0 < epsilon := oQ 0 ▸ (N 0).epsilon_pos
  let eta := 3 * epsilon / 2
  have byr : epsilon ≤ eta := by dsimp only [eta]; linarith
  have dnW : eta < 1 / 2 := by dsimp only [eta]; linarith
  have hinv : eta⁻¹ = 2 * epsilon⁻¹ / 3 := by
    dsimp only [eta]
    field_simp [aYS.ne']
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun k => subset_closure.trans (G.bkG k))
  obtain ⟨jq, hjq⟩ : ∃ jq, q ∈ G.exhaustion jq := by
    have hq : q ∈ ⋃ jq, G.exhaustion jq := by rw [G.aR6]; exact mem_univ _
    exact mem_iUnion.mp hq
  filter_upwards [w7, oO.tendsto_atTop.eventually (eventually_ge_atTop jq)]
    with k hk vmy
  have fO6 : (N k).epsilon ≤ eta := by rw [oQ]; exact byr
  let R := (N k).dbk eta fO6 dnW
  let e := H.aD8 W.iG W.radius W.radius_pos
    W.ac2 G (sigma k)
  have nT : R.carrier ⊆
      (fun y => (G.embedding (sigma k) y).val.val) '' G.exhaustion j := by
    intro x hx
    change x ∈ (N k).carrier ∧
      ((N k).dD x).2 ∈ Ioo (-eta⁻¹) eta⁻¹ at hx
    exact hk.2 x hx.1 ((abs_lt.mpr hx.2).le.trans_eq hinv)
  have hcap : R.carrier ⊆ e.target := by
    rw [H.jDl]
    exact nT.trans (image_mono (hmono hk.1))
  have hqs : q ∈ e.source := by
    rw [H.dnU]
    exact hmono vmy hjq
  have d8z : e.symm R.center = q := by
    have hc : R.center = e q := hcenter k
    rw [hc]
    exact e.left_inv hqs
  have lqg : 0 < D0.aF (e.symm R.center) := by
    rw [d8z]
    exact hscalar
  let V := fhb e R hcap D0 lqg
  refine ⟨hk.1, V, d8z, ?_, rfl, ?_, fun _ => rfl⟩
  · change (D0.aF (e.symm R.center)) ^ (-1 / 2 : ℝ) = _
    rw [d8z]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := nT hy
    have hxs : x ∈ e.source := by
      rw [H.dnU]
      exact hmono hk.1 hx
    have hxy' : e x = y := hxy
    have hleft : e.symm (e x) = x := e.left_inv hxs
    rw [← hxy', hleft]
    exact hx
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
set_option maxHeartbeats 2400000 in
theorem vmz (H : adv E)
    (W : baH H)
    (G : asG
      (fun k => H.apK W.iG W.radius (W.ac2 k))
      (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (L : d9 G.adP) (j : ℕ), L.carrier ⊆ G.exhaustion j →
      (∀ᶠ k in atTop, j ≤ k ∧ ∃ f : aZ → ℝ,
        ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
        (∀ q, |f q| < epsilon⁻¹ / 32) ∧
        (H.aD8 W.iG W.radius W.radius_pos
          W.ac2 G k) '' L.lK =
            range (fun q : aZ =>
              ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.cO
                (q, f q))) → L.IsSeparating := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let := G.f9.measurableSpace
  let := G.f9.borelSpace
  let := G.f9.t2Space
  let := G.f9.t3Space
  let : LocallyPathConnectedSpace G.f9.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  intro L j ctX bdH
  have hzero (q : aZ) : (0 : ℝ) ∈ Ioo (-L.epsilon⁻¹) L.epsilon⁻¹ :=
    ⟨neg_lt_zero.mpr (inv_pos.mpr L.epsilon_pos), inv_pos.mpr L.epsilon_pos⟩
  obtain ⟨x₀, hx₀⟩ := (L.eP2 _ continuous_const hzero).nonempty
  obtain ⟨x₁, hx₁⟩ := (L.fO0 _ continuous_const hzero).nonempty
  have oUJ : x₀ ∈ L.lKᶜ := by
    intro hS
    exact (ne_of_lt hx₀.2) ((L.bqW hx₀.1).mp hS)
  have vmA : x₁ ∈ L.lKᶜ := by
    intro hS
    exact (ne_of_gt hx₁.2) ((L.bqW hx₁.1).mp hS)
  let e := fun k => H.aD8 W.iG W.radius W.radius_pos
    W.ac2 G k
  let T := fun k => (W.iG (W.ac2 (G.subsequence k))).iG.carrier
  have aMX (k : ℕ) : (e k).source = G.exhaustion k :=
    H.dnU _ _ _ _ _ k
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun k => subset_closure.trans (G.bkG k))
  have hmap (k : ℕ) : MapsTo (e k) (G.exhaustion k) (T k) := by
    intro x _
    exact (G.embedding k x).val.property
  have ae0 : ∀ᶠ k in atTop, ∃ F,
      (∀ z ∈ F, connectedComponentIn (T k \ (e k) '' L.lK) z = F) ∧
      (e k x₀ ∈ F ↔ e k x₁ ∉ F) := by
    filter_upwards [bdH] with k hk
    obtain ⟨hjk, f, hf, ju, aaW⟩ := hk
    let N := ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2
    change (e k) '' L.lK = range (fun q => N.cO (q, f q))
      at aaW
    have oQ : N.epsilon = epsilon :=
      (W.iG (W.ac2 (G.subsequence k))).dBY.1
    have aYS : 0 < epsilon := oQ ▸ N.epsilon_pos
    have hdom (q : aZ) : f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [oQ]
      have h := abs_lt.mp (ju q)
      constructor <;> linarith [h.1, h.2, inv_pos.mpr aYS]
    have xO :=
      ((W.iG (W.ac2 (G.subsequence k))).gyI
        f hf.continuous ju).2.2
    refine ⟨N.avK f, ?_, ?_⟩
    · rw [aaW]
      exact xO
    · apply oUv L N (e k).toOpenPartialHomeomorph
        (by change L.carrier ⊆ (e k).source
            rw [aMX]
            exact ctX.trans (hmono hjk))
        (fun _ hx => hmap k (hmono hjk (ctX hx))) f hdom aaW xO hx₀ hx₁
  have vmB : ¬ JoinedIn L.lKᶜ x₀ x₁ :=
    vda G.exhaustion G.ae9
      hmono G.aR6 (L.abQ.trans ctX)
      (fun k => e k) T
      (fun k => by simpa only [aMX] using (e k).contMDiffOn.continuousOn)
      (fun k => by simpa only [aMX] using (e k).toPartialEquiv.injOn)
      hmap ae0
  have xO : connectedComponent L.center = univ := by
    apply Subset.antisymm (subset_univ _)
    exact G.f9.connected.isPreconnected.subset_connectedComponent (mem_univ _)
  change (connectedComponent L.center \ L.lK).Nonempty ∧
    ¬ IsConnected (connectedComponent L.center \ L.lK)
  rw [xO, ← compl_eq_univ_sdiff]
  refine ⟨⟨x₀, oUJ⟩, ?_⟩
  intro hconn
  exact vmB ((L.cl2.isOpen_compl.isConnected_iff_isPathConnected.mp
    hconn).joinedIn x₀ oUJ x₁ vmA)
set_option maxHeartbeats 2400000 in
theorem vmC :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E), epsilon ≤ l8 →
        ∀ (W : baH H)
          (G : asG
            (fun k => H.apK W.iG W.radius (W.ac2 k))
            (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))),
          letI := G.f9.topologicalSpace
          letI := G.f9.chartedSpace
          letI := G.f9.isManifold
          ∀ D₀ : aO G.adP,
            ∃ j : ℕ, ∃ L : d9 G.adP,
              L.epsilon = 3 * epsilon / 2 ∧ L.center = G.base ∧
              L.scale = (4 * max C 2)⁻¹ ∧ L.connection = D₀ ∧
              L.carrier ⊆ G.exhaustion j ∧ L.IsSeparating ∧
              ∀ᶠ k in atTop, j ≤ k ∧ ∃ f : aZ → ℝ,
                ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
                (∀ q, |f q| < epsilon⁻¹ / 32) ∧
                (H.aD8 W.iG W.radius W.radius_pos
                  W.ac2 G k) '' L.lK =
                    range (fun q : aZ =>
                      ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.cO
                        (q, f q)) := by
  obtain ⟨l8, hpos, cQ, r7⟩ := vmj.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H hepsilon W G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀
  obtain ⟨j, L, oQ, hcenter, jg, aeS, agz, htail⟩ :=
    r7 H hepsilon W G D₀
  exact ⟨j, L, oQ, hcenter, jg, aeS, agz,
    H.vmz W G L j agz htail, htail⟩
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 3200000 in
theorem voa
    {epsilon C A : ℝ}
    {E : ∀ n : ℕ, amR.{u} epsilon C A
      ((n : ℝ) + 1) ((n : ℝ) + 1)}
    (H : adv E) (W : baH H)
    (G : asG
      (fun k => H.apK W.iG W.radius (W.ac2 k))
      (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (D0 : aO G.adP)
      (q : ℕ → G.f9.carrier) (sigma : ℕ → ℕ), StrictMono sigma →
    let nu := fun k => W.ac2 (G.subsequence (sigma k))
    let Q := fun k => (E (nu k + H.shift)).flow.scalar
      ⟨(E (nu k + H.shift)).time, (E (nu k + H.shift)).basepoint⟩
    let R := fun i => D0.aF (q i)
    let delta := fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 2)
    ∀ J : ∀ _i k : ℕ, zS
      (E (nu k + H.shift)).flow (E (nu k + H.shift)).time epsilon,
    (∀ i k, (J i k).center = (G.embedding (sigma k) (q i)).val.val) →
    (∀ i, 0 < R i) →
    (∀ i, Tendsto (fun k => Q k * (J i k).scale ^ 2) atTop (𝓝 (R i)⁻¹)) →
    (∀ i, ∃ j : ℕ, ∀ᶠ k in atTop, j ≤ sigma k ∧
      ∀ x ∈ (J i k).carrier,
        |((J i k).dD x).2| ≤ 2 * epsilon⁻¹ / 3 →
        x ∈ (fun y => (G.embedding (sigma k) y).val.val) '' G.exhaustion j) →
    ∃ j kappa : ℕ → ℕ, StrictMono kappa ∧ ∀ i : ℕ,
      let k := kappa i
      let e := H.aD8 W.iG W.radius W.radius_pos
        W.ac2 G (sigma k)
      q i ∈ G.exhaustion (j i) ∧
      j i + 1 ≤ sigma k ∧
      |R i * (Q k * (J i k).scale ^ 2) - 1| ≤ delta i ∧
      2 * ((i : ℝ) + 1) / R i ≤ Q k ∧
      ((i : ℝ) + 1) ≤ ((J i k).scale⁻¹) ^ 2 ∧
      (∀ x ∈ closure (G.exhaustion (j i)),
        ∀ v : TangentSpace (𝓡 3) x,
          (1 + delta i)⁻¹ * G.adP.inner x v v ≤
            (H.apK W.iG W.radius (nu k)).inner
              (G.embedding (sigma k) x)
              (mfderiv (𝓡 3) (𝓡 3) (G.embedding (sigma k)) x v)
              (mfderiv (𝓡 3) (𝓡 3) (G.embedding (sigma k)) x v) ∧
          (H.apK W.iG W.radius (nu k)).inner
            (G.embedding (sigma k) x)
            (mfderiv (𝓡 3) (𝓡 3) (G.embedding (sigma k)) x v)
            (mfderiv (𝓡 3) (𝓡 3) (G.embedding (sigma k)) x v) ≤
              (1 + delta i) * G.adP.inner x v v) ∧
      (∀ x ∈ closure (G.exhaustion (j i)),
        |(E (nu k + H.shift)).flow.scalar
            ⟨(E (nu k + H.shift)).time,
              (G.embedding (sigma k) x).val.val⟩ / Q k -
            D0.aF x| ≤ 1) ∧
      e.symm (J i k).center = q i ∧
      (∀ x ∈ (J i k).carrier,
        |((J i k).dD x).2| ≤ 2 * epsilon⁻¹ / 3 →
                  x ∈ e.target ∧ e.symm x ∈ G.exhaustion (j i) ∧ e (e.symm x) = x) := by
  classical
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q sigma oO nu Q R delta J hcenter mo jg w7
  let raw (k : ℕ) : G.f9.carrier →
      ((E (nu k + H.shift)).flow.slice (E (nu k + H.shift)).time).carrier :=
    fun y => (G.embedding (sigma k) y).val.val
  have dBO (i : ℕ) : 0 < R i := mo i
  have hdelta (i : ℕ) : 0 < delta i := by dsimp [delta]; positivity
  have ct0 (i : ℕ) : delta i ≤ (1 / 2 : ℝ) := by
    change 1 / ((i : ℝ) + 2) ≤ (1 / 2 : ℝ)
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (i : ℝ) + 2)).2
    nlinarith only [Nat.cast_nonneg (α := ℝ) i]
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun j => subset_closure.trans (G.bkG j))
  choose j0 hj0 using w7
  have lpR : ∀ i : ℕ, ∃ j : ℕ, q i ∈ G.exhaustion j := by
    intro i
    have hq : q i ∈ ⋃ j, G.exhaustion j := by
      rw [G.aR6]
      exact mem_univ _
    exact mem_iUnion.mp hq
  choose jq hjq using lpR
  let j := fun i => max (j0 i) (jq i)
  have hqj (i : ℕ) : q i ∈ G.exhaustion (j i) :=
    hmono (le_max_right (j0 i) (jq i)) (hjq i)
  let K := fun i => closure (G.exhaustion (j i))
  have hcompact (i : ℕ) : IsCompact (K i) := G.aWt (j i)
  let Cap : ℕ → ℕ → Prop := fun i k => ∀ x ∈ (J i k).carrier,
    |((J i k).dD x).2| ≤ 2 * epsilon⁻¹ / 3 →
      x ∈ raw k '' G.exhaustion (j i)
  have hcap (i : ℕ) : ∀ᶠ k in atTop, Cap i k := by
    refine (hj0 i).mono ?_
    intro k hk x hx ju
    have hsubset : G.exhaustion (j0 i) ⊆ G.exhaustion (j i) :=
      hmono (le_max_left (j0 i) (jq i))
    have hsource : ∀ x ∈ (J i k).carrier,
        |((J i k).dD x).2| ≤ 2 * epsilon⁻¹ / 3 →
          x ∈ raw k '' G.exhaustion (j0 i) := hk.2
    exact image_mono (f := raw k) hsubset (hsource x hx ju)
  let Rel := fun i k => ∀ x ∈ K i, ∀ v : TangentSpace (𝓡 3) x,
    (1 + delta i)⁻¹ * G.adP.inner x v v ≤
      (H.apK W.iG W.radius (nu k)).inner
        (G.embedding (sigma k) x)
        (mfderiv (𝓡 3) (𝓡 3) (G.embedding (sigma k)) x v)
        (mfderiv (𝓡 3) (𝓡 3) (G.embedding (sigma k)) x v) ∧
    (H.apK W.iG W.radius (nu k)).inner
      (G.embedding (sigma k) x)
      (mfderiv (𝓡 3) (𝓡 3) (G.embedding (sigma k)) x v)
      (mfderiv (𝓡 3) (𝓡 3) (G.embedding (sigma k)) x v) ≤
        (1 + delta i) * G.adP.inner x v v
  have hrel (i : ℕ) : ∀ᶠ k in atTop, Rel i k :=
    oO.tendsto_atTop.eventually
      (G.jBo (K i) (hcompact i) (delta i) (hdelta i))
  let Sca := fun i k => ∀ x ∈ K i,
    |(E (nu k + H.shift)).flow.scalar
        ⟨(E (nu k + H.shift)).time, (G.embedding (sigma k) x).val.val⟩ / Q k -
      D0.aF x| ≤ 1
  let D : ∀ k, aO
      (H.apK W.iG W.radius (W.ac2 k)) := fun k =>
    Classical.choice (ctC
      (H.apK W.iG W.radius (W.ac2 k)))
  have vob (i : ℕ) : ∀ᶠ k in atTop, Sca i k := by
    have hlim := G.fNX D D0 (K i) (hcompact i)
    have htail := Metric.tendstoUniformlyOn_iff.mp hlim (1 : ℝ) zero_lt_one
    filter_upwards [oO.tendsto_atTop.eventually htail] with k hk
    intro x hx
    have h := (hk x hx).le
    rw [H.gyL W.iG W.radius (nu k)
      (D (G.subsequence (sigma k))) (G.embedding (sigma k) x)] at h
    simpa only [Real.dist_eq, abs_sub_comm] using h
  have hnu : StrictMono nu := W.eP1.comp
    (G.ahP.comp oO)
  have hQ : Tendsto Q atTop atTop := H.oUI.comp hnu.tendsto_atTop
  have voc (i : ℕ) : ∀ᶠ k in atTop,
      |R i * (Q k * (J i k).scale ^ 2) - 1| ≤ delta i := by
    have hlim : Tendsto (fun k => R i * (Q k * (J i k).scale ^ 2)) atTop
        (𝓝 (R i * (R i)⁻¹)) := tendsto_const_nhds.mul (jg i)
    rw [mul_inv_cancel₀ (dBO i).ne'] at hlim
    filter_upwards [Metric.tendsto_nhds.mp hlim (delta i) (hdelta i)] with k hk
    exact (by simpa only [Real.dist_eq] using hk :
      |R i * (Q k * (J i k).scale ^ 2) - 1| < delta i).le
  let Row : ℕ → ℕ → Prop := fun i k =>
      j i + 1 ≤ sigma k ∧
      |R i * (Q k * (J i k).scale ^ 2) - 1| ≤ delta i ∧
      2 * ((i : ℝ) + 1) / R i ≤ Q k ∧ Rel i k ∧ Sca i k ∧ Cap i k
  have hrow (i : ℕ) : ∀ᶠ k in atTop, Row i k := by
    exact (oO.tendsto_atTop.eventually (eventually_ge_atTop (j i + 1))).and
      ((voc i).and
        ((hQ.eventually_ge_atTop (2 * ((i : ℝ) + 1) / R i)).and
          ((hrel i).and ((vob i).and (hcap i)))))
  have igh : ∃ kappa : ℕ → ℕ,
      StrictMono kappa ∧ ∀ k i, i ≤ k → Row i (kappa k) :=
    Poincare.dBC (P := Row) hrow
  let kappa : ℕ → ℕ := Classical.choose igh
  have aaS : StrictMono kappa := (Classical.choose_spec igh).1
  have aeG : ∀ k i, i ≤ k → Row i (kappa k) :=
    (Classical.choose_spec igh).2
  refine ⟨j, kappa, aaS, ?_⟩
  intro i k e
  have gyY : Row i k := aeG i i le_rfl
  have anG : j i + 1 ≤ sigma k := gyY.1
  have hs : |R i * (Q k * (J i k).scale ^ 2) - 1| ≤ delta i := gyY.2.1
  have hbase : 2 * ((i : ℝ) + 1) / R i ≤ Q k := gyY.2.2.1
  have hm : Rel i k := gyY.2.2.2.1
  have hscalar : Sca i k := gyY.2.2.2.2.1
  have lP : Cap i k := gyY.2.2.2.2.2
  have hgrowth : ((i : ℝ) + 1) ≤ ((J i k).scale⁻¹) ^ 2 := by
    have hs2 : 0 < (J i k).scale ^ 2 := sq_pos_of_pos (J i k).iO
    have j4 : R i * (Q k * (J i k).scale ^ 2) ≤ 2 := by
      have h : R i * (Q k * (J i k).scale ^ 2) - 1 ≤ delta i :=
        (abs_le.mp hs).2
      linarith only [h, ct0 i]
    have aYT : 2 * ((i : ℝ) + 1) ≤ Q k * R i :=
      (div_le_iff₀ (dBO i)).1 hbase
    have hmul := mul_le_mul_of_nonneg_right aYT hs2.le
    have hprod : ((i : ℝ) + 1) * (J i k).scale ^ 2 ≤ 1 := by
      nlinarith only [j4, hmul]
    have h := (le_div_iff₀ hs2).2 hprod
    simpa only [one_div, inv_pow] using h
  have hjk : j i ≤ sigma k := (Nat.le_succ (j i)).trans anG
  have aWh : q i ∈ e.source := by
    rw [H.dnU]
    exact hmono hjk (hqj i)
  have vod : e.symm (J i k).center = q i := by
    have hc : (J i k).center = e (q i) := hcenter i k
    rw [hc]
    exact e.left_inv aWh
  have voe : ∀ x ∈ (J i k).carrier,
      |((J i k).dD x).2| ≤ 2 * epsilon⁻¹ / 3 →
      x ∈ e.target ∧ e.symm x ∈ G.exhaustion (j i) ∧ e (e.symm x) = x := by
    intro x hx ju
    obtain ⟨y, hy, hxy⟩ := lP x hx ju
    have dRJ : y ∈ e.source := by
      rw [H.dnU]
      exact hmono hjk hy
    have hexy : e y = x := hxy
    have dA0 : x ∈ e.target := hexy ▸ e.map_source dRJ
    have hleft : e.symm x = y := by
      rw [← hexy]
      exact e.left_inv dRJ
    exact ⟨dA0, hleft.symm ▸ hy, e.right_inv dA0⟩
  exact ⟨hqj i, anG, hs, hbase, hgrowth, hm, hscalar, vod, voe⟩
end PoincareMT.nF.adv
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wWi
    (isv : ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
      (K : oz 3 M) (_reference : M),
      lPl K)
    (acC : avd.{u} 3) :
    o9J.{u} := by
  intro M _ _ _ _ _ _ _ _ _ K reference tau ai5 gFZ
  exact pvB 3 M K reference tau ai5 gFZ
    (isv M K reference) acC
theorem wWj
    (p20 : byO.{u}) :
    o9K.{u} := by
  intro M _ _ _ _ _ _ _ _ _ K S
  obtain ⟨classification⟩ :=
    (pvC p20).lPn K
  exact classification.classify S
theorem wWl : aJL.{u} := by
  let D16 : jQa.{u} 3 := Classical.choice
    (jQb 3 aXQ
      eT5 (cIH 3))
  let C22 : gFi.{u} 3 :=
    Classical.choice (jOX 3)
  let T25 : aKf.{u} := Classical.choice gF0
  refine {
    acO := @aO.dPh
    azp := @bY.bAa 3
    ay4 := @bY.dQG 3
    bSP := @bY.ffD 3
    e4_evolution := @bY.ibn 3
    bmQ := ?_
    normalization := ?_
    imr := ?_
    cSm := ?_
    ims := wWj pvD
    boU := ⟨C22.data.ewx, C22.data.lPo,
      @C22.gF1⟩
    cSn := pvE
    lCb := ?_
    fSk := ⟨T25.l8, T25.dn2,
      T25.b2j, @T25.a25⟩
  }
  · intro M _ _ _ _ _ _ _ _ _ K
    exact (D16.structural M K).bmQ
  · intro M _ _ _ _ _ _ _ _ _ K p b hb
    exact ⟨(D16.structural M K).normalization p b hb⟩
  · apply wWi
    · intro M _ _ _ _ _ _ _ _ _ K _reference
      exact (lPq K).cAZ
    · exact cIH 3
  · intro M _ _ _ _ _ _ _ _ _ K
    exact (isw
      (gF2 (N := M))).eT6 K
  · intro M _ _ _ _ _ _ _ _ _ S G input
    exact pvF input
theorem wWm : lCc.{u} :=
  v5Z wWl
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
open Uniqueness
private noncomputable abbrev e2 : cZ := EuclideanSpace.single (2 : Fin 3) 1
theorem pAh
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    let G k := M13.ado (E.flow.metric (t (L.subsequence k)))
      ((afJ P E t x ht hR).scale (L.subsequence k))
      ((afJ P E t x ht hR).aez (L.subsequence k))
    Tendsto (fun k => a0W (G k) ‖x (L.subsequence k)‖ /
      ai8 (G k) ‖x (L.subsequence k)‖) atTop (𝓝 0) := by
  let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
  let hQ k := (afJ P E t x ht hR).aez (L.subsequence k)
  let G k := M13.ado (E.flow.metric (t (L.subsequence k))) (Q k) (hQ k)
  let D k := M13.aol (E.flow.connection (t (L.subsequence k))) (Q k) (hQ k)
  let a k := ‖x (L.subsequence k)‖
  change Tendsto (fun k => a0W (G k) (a k) /
    ai8 (G k) (a k)) atTop (𝓝 0)
  have nY (k : ℕ) := b6S
    (E.apb (t (L.subsequence k)) (ht (L.subsequence k))) (Q k) (hQ k)
  have hsec (k : ℕ) : (D k).ahW :=
    jRw _
      (E.bk5 (t (L.subsequence k)) (ht (L.subsequence k))) (Q k) (hQ k)
  have hcomplete (k : ℕ) : mC (G k) := cCc _
    (E.complete (t (L.subsequence k)) (ht (L.subsequence k))) (Q k) (hQ k)
  have hindex := L.ahP.tendsto_atTop
  have aF3 : ∀ᶠ k in atTop, x (L.subsequence k) ≠ 0 := by
    filter_upwards [(hd.comp hindex).eventually (eventually_gt_atTop 0)] with k hk
    intro heq
    have hzero : (E.flow.metric (t (L.subsequence k))).edist 0 (x (L.subsequence k)) = 0 := by
      rw [heq]
      exact @edist_self cZ
        (E.flow.metric (t (L.subsequence k))).toEMetricSpace.toPseudoEMetricSpace 0
    have hfalse := hk
    simp only [Function.comp_apply, hzero, ENNReal.toReal_zero, zero_mul,
      lt_self_iff_false] at hfalse
  have hapos : ∀ᶠ k in atTop, 0 < a k := aF3.mono (fun _ hk => norm_pos_iff.mpr hk)
  have pA1 := (E.pAf
    P t x ht hR hd).comp hindex
  have hslope : Tendsto (fun k => aCS (G k) (a k)) atTop (𝓝 0) := by
    apply pA1.congr'
    filter_upwards [hapos] with k hk
    exact (pAg _ (Q k) (hQ k) hk).symm
  have aao : ∀ᶠ k in atTop, 1 ≤ arC (G k) (a k) := by
    filter_upwards [aF3,
      pA1.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with k hk cQ
    have hnonneg := ebQ (E.flow.connection (t (L.subsequence k)))
      (E.apb (t (L.subsequence k)) (ht (L.subsequence k)))
      (E.bk5 (t (L.subsequence k)) (ht (L.subsequence k)))
      (E.complete (t (L.subsequence k)) (ht (L.subsequence k))) (norm_pos_iff.mpr hk)
    have aEn : aCS (E.flow.metric (t (L.subsequence k))) (a k) ^ 2 ≤ 1 / 2 := by
      dsimp only [Function.comp_apply] at cQ
      nlinarith
    have h := E.xbr P (ht (L.subsequence k)) hk aEn
    change 1 ≤ arC
      (M13.ado (E.flow.metric (t (L.subsequence k))) (Q k) (hQ k)) (a k)
    rw [iuc]
    dsimp only [Q]
    rw [cCa]
    simpa only [mul_comm] using h
  obtain ⟨d, B, akF, hB, hball⟩ :=
    w84 P E t x ht hR L
  have hbound : ∀ᶠ k in atTop, ∀ r, a k ≤ r →
      acJ (G k) r - acJ (G k) (a k) ≤ d / 2 →
        (D k).aah 1 (r • e2) ≤ B := by
    filter_upwards [hball] with k hk r hr uj
    exact xdN (D k) (nY k)
      akF (x (L.subsequence k)) hk hr uj
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [hapos] with k hk
    exact hb.trans_le
      (div_nonneg (gGk (D k) (nY k) (hsec k) hk)
        (az8 (G k) (a k)).le)
  · intro ε hε
    let ell := min (d / 2) (ε / (2 * B))
    have hell : 0 < ell := lt_min (half_pos akF) (by positivity)
    have oxi : ell ≤ d / 2 := min_le_left _ _
    have xdO : B * ell ≤ ε / 2 := by
      have h := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp
        (min_le_right (d / 2) (ε / (2 * B)))
      dsimp only [ell]
      linarith
    have hδ : 0 < (ε / 2) * ell := mul_pos (half_pos hε) hell
    filter_upwards [hapos, aao, hbound,
      hslope.eventually (eventually_lt_nhds hδ)] with k hk hρk lTz xdQ
    by_contra hbad
    obtain ⟨b, hab, uj⟩ := pAE (G k) (hcomplete k) hk.le hell
    have aq1 (r : ℝ) (hr : r ∈ Icc (a k) b) :
        (D k).aah 1 (r • e2) ≤ B := by
      apply lTz r hr.1
      have hs := (aRr (G k)).monotone hr.2
      linarith
    have bqZ := w9v (D k)
      (P.curvature.acO 3 cZ (G k) (D k)) (nY k)
      (hsec k) (hcomplete k) hk hab.le hB.le hε aq1 (le_of_not_gt hbad)
      (by rw [uj]; exact xdO)
    rw [uj] at bqZ
    have xdR := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hρk (half_pos hε).le) hell.le
    nlinarith only [xdR, bqZ, xdQ]
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.agj
open lN.Uniqueness
theorem w8W
    (P : aov) {g₀ : k5}
    (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      let Q := (E.flow.connection (t k)).aF (x k)
      let hQ := E.ahx (ht k) (x k)
      let G : RiemannianMetric 3 cZ :=
        M13.ado (E.flow.metric (t k)) Q hQ
      let D := M13.aol (E.flow.connection (t k)) Q hQ
      ∀ y ∈ G.ball (x k) R,
        y ≠ 0 ∧ G.inner y (azz G y) (azz G y) = 1 ∧
          ∀ w : cZ,
            G.inner y (D.connection (azz G) y w)
              (D.connection (azz G) y w) ≤ ε ^ 2 * G.inner y w w := by
  let Q (k : ℕ) := (E.flow.connection (t k)).aF (x k)
  have hQ (k : ℕ) : 0 < Q k := E.ahx (ht k) (x k)
  let G (k : ℕ) : RiemannianMetric 3 cZ :=
    M13.ado (E.flow.metric (t k)) (Q k) (hQ k)
  let D (k : ℕ) := M13.aol (E.flow.connection (t k)) (Q k) (hQ k)
  have heq (k : ℕ) : ((G k).edist 0 (x k)).toReal =
      ((E.flow.metric (t k)).edist 0 (x k)).toReal * Real.sqrt (Q k) := by
    have h := M13.b0d (E.flow.metric (t k)) (G k)
      (Diffeomorph.refl (𝓡 3) cZ ∞) (Q k) (hQ k)
      (M13.aNS (E.flow.metric (t k)) (Q k) (hQ k)) 0 (x k)
    change (G k).edist 0 (x k) = _ at h
    rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    exact mul_comm _ _
  have hd' : Tendsto (fun k => ((G k).edist 0 (x k)).toReal) atTop atTop := by
    simpa only [heq, Q] using hd
  filter_upwards [hd'.eventually (eventually_gt_atTop (R + 1 / ε))] with k hk
  have acH : R < ((G k).edist 0 (x k)).toReal :=
    lt_trans (lt_add_of_pos_right R (one_div_pos.mpr hε)) hk
  have o8 : 0 < ((G k).edist 0 (x k)).toReal - R := sub_pos.mpr acH
  have cQ : 1 / (((G k).edist 0 (x k)).toReal - R) ≤ ε := by
    apply (div_le_iff₀ o8).mpr
    have h := (div_lt_iff₀ hε).mp
      (show 1 / ε < ((G k).edist 0 (x k)).toReal - R by linarith)
    nlinarith only [h]
  have nY := b6S
    (E.apb (t k) (ht k)) (Q k) (hQ k)
  have hsec := jRw (E.flow.connection (t k))
    (E.bk5 (t k) (ht k)) (Q k) (hQ k)
  have hcomplete := cCc (E.flow.metric (t k))
    (E.complete (t k) (ht k)) (Q k) (hQ k)
  change ∀ y ∈ (G k).ball (x k) R,
    y ≠ 0 ∧ (G k).inner y (azz (G k) y) (azz (G k) y) = 1 ∧
      ∀ w : cZ,
        (G k).inner y ((D k).connection (azz (G k)) y w)
          ((D k).connection (azz (G k)) y w) ≤ ε ^ 2 * (G k).inner y w w
  intro y hy
  have hyne := (lSM (D k) nY P hsec hcomplete
    (x k) R acH hy).1
  refine ⟨hyne, jRx (G k) nY hyne, ?_⟩
  intro w
  have hww : 0 ≤ (G k).inner y w w := by
    by_cases hw : w = 0
    · simp only [hw, map_zero, le_refl]
    · exact ((G k).pos y w hw).le
  exact (w8X (D k) nY P hsec hcomplete
    (x k) R acH hy w).trans (mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (one_div_pos.mpr o8).le hε.le).mpr cQ) hww)
end PoincareMT.agj
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e2 : cZ := EuclideanSpace.single (2 : Fin 3) 1
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
include nY hcomplete
theorem xcK (a b : ℝ) :
    g.edist ((aAl g nY hcomplete).symm a • e2)
      ((aAl g nY hcomplete).symm b • e2) ≤
        ENNReal.ofReal |b - a| := by
  let R := aAl g nY hcomplete
  rcases le_total a b with hab | hba
  · have h := jRL g (R.symm.monotone hab)
    change g.edist (R.symm a • e2) (R.symm b • e2) ≤
      ENNReal.ofReal (R (R.symm b) - R (R.symm a)) at h
    simpa only [OrderIso.apply_symm_apply, abs_of_nonneg (sub_nonneg.mpr hab)] using h
  · have h := jRL g (R.symm.monotone hba)
    change g.edist (R.symm b • e2) (R.symm a • e2) ≤
      ENNReal.ofReal (R (R.symm a) - R (R.symm b)) at h
    rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at h
    have hc : g.edist (R.symm a • e2) (R.symm b • e2) =
        g.edist (R.symm b • e2) (R.symm a • e2) :=
      @edist_comm cZ g.toEMetricSpace.toPseudoEMetricSpace _ _
    rw [hc, abs_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    exact h
theorem pz7 (P : aov)
    (x : cZ) {s : ℝ} (hs : 0 < s) :
    ∃ y : cZ, acJ g ‖y‖ = s ∧
      g.edist x y ≤ ENNReal.ofReal |s - acJ g ‖x‖| := by
  let R := aAl g nY hcomplete
  obtain ⟨A, hA⟩ := fmm x
  let F := fmo A
  have d7 : ame g g F 1 := by
    intro z u v
    change g.inner (aav A z)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) z u)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) z v) = 1 * g.inner z u v
    simpa only [one_mul] using nY A z u v
  have H := P.bkE cZ cZ g g F 1
    zero_lt_one d7
  let y := F (R.symm s • e2)
  have hnorm : ‖y‖ = R.symm s := by
    have h := fl4 A (R.symm s • e2) (R.symm s • e2)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    have hr : 0 < R.symm s := chC g nY hcomplete hs
    have he : ‖R.symm s • e2‖ = R.symm s := by
      simp [norm_smul, abs_of_pos hr, e2]
    rw [he] at h
    change ‖y‖ ^ 2 = R.symm s ^ 2 at h
    nlinarith only [h, norm_nonneg y, hr]
  refine ⟨y, ?_, ?_⟩
  · rw [hnorm]
    exact R.apply_symm_apply s
  · have hd := H.edist_eq (‖x‖ • e2) (R.symm s • e2)
    have hx : F (‖x‖ • e2) = x := hA
    rw [hx, Real.sqrt_one, ENNReal.ofReal_one, one_mul] at hd
    rw [hd]
    have h := xcK g nY hcomplete (R ‖x‖) s
    change g.edist (R.symm (R ‖x‖) • e2) (R.symm s • e2) ≤
      ENNReal.ofReal |s - R ‖x‖| at h
    rw [R.symm_apply_apply] at h
    exact h
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Metric
open scoped Manifold ContDiff Bundle Topology Pointwise
namespace PoincareMT.lN.Uniqueness
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g) (P : aov)
include nY hcomplete P
theorem fWt {s : ℝ} (hs : 0 < s) :
    closure (g.ball 0 s) =
      closedBall 0 ((aAl g nY hcomplete).symm s) := by
  have hr : 0 < (aAl g nY hcomplete).symm s := by
    simpa only [ddc] using
      (aAl g nY hcomplete).symm.strictMono hs
  rw [lS9 g nY hcomplete P, closure_ball 0 hr.ne']
theorem xa7 {s : ℝ} (hs : 0 < s) :
    ∃ f : cZ → cZ,
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (closedBall 0 1) ∧
      InjOn f (closedBall 0 1) ∧
      (∀ p ∈ closedBall (0 : cZ) 1,
        Function.Injective (mfderiv (𝓡 3) (𝓡 3) f p)) ∧
      f '' closedBall 0 1 = closure (g.ball 0 s) ∧
      f '' sphere 0 1 = frontier (closure (g.ball 0 s)) := by
  let r := (aAl g nY hcomplete).symm s
  have hr : 0 < r := by
    simpa only [ddc] using
      (aAl g nY hcomplete).symm.strictMono hs
  let f : cZ → cZ := fun x => r • x
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    (contDiff_id.const_smul r).contMDiff
  have hinj : Function.Injective f := smul_right_injective cZ hr.ne'
  refine ⟨f, hf.contMDiffOn, hinj.injOn, ?_, ?_, ?_⟩
  · intro p _hp
    rw [mfderiv_eq_fderiv]
    change Function.Injective (fderiv ℝ (fun x : cZ => r • x) p)
    have hd : HasFDerivAt (fun x : cZ => r • x)
        (r • ContinuousLinearMap.id ℝ cZ) p :=
      (hasFDerivAt_id p).const_smul r
    rw [hd.fderiv]
    change Function.Injective (fun v : cZ => r • v)
    exact hinj
  · rw [fWt g nY hcomplete P hs]
    change r • closedBall (0 : cZ) 1 = closedBall 0 r
    simpa only [smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_one] using
      smul_closedBall' hr.ne' (0 : cZ) 1
  · rw [fWt g nY hcomplete P hs,
      frontier_closedBall 0 hr.ne']
    change r • sphere (0 : cZ) 1 = sphere 0 r
    simpa only [smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_one] using
      smul_sphere' hr.ne' (0 : cZ) 1
theorem xa8 {s : ℝ} (hs : 0 < s) :
    ∃ f h : cZ → cZ,
      range f = g.ball 0 s ∧ Function.LeftInverse h f ∧
      LeftInvOn f h (g.ball 0 s) ∧
      ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ h (g.ball 0 s) := by
  let r := (aAl g nY hcomplete).symm s
  have hr : 0 < r := by
    simpa only [ddc] using
      (aAl g nY hcomplete).symm.strictMono hs
  let e := OpenPartialHomeomorph.univBall (0 : cZ) r
  have hball : g.ball 0 s = ball (0 : cZ) r :=
    lS9 g nY hcomplete P s
  refine ⟨e, e.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hball]
    have he := e.image_source_eq_target
    simpa only [e, OpenPartialHomeomorph.univBall_source,
      OpenPartialHomeomorph.univBall_target _ hr, image_univ] using he
  · intro x
    exact e.left_inv (by simp [e])
  · intro x hx
    apply e.right_inv
    simpa only [e, OpenPartialHomeomorph.univBall_target _ hr, ← hball] using hx
  · exact OpenPartialHomeomorph.contDiff_univBall.contMDiff
  · rw [hball]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn
theorem xa9 {s : ℝ} (hs : 0 < s) :
    IsCompact (closure (g.ball 0 s)) := by
  rw [fWt g nY hcomplete P hs]
  exact isCompact_closedBall _ _
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.Uniqueness
local notation "V" => cZ
variable (g : RiemannianMetric 3 V) (D : aO g)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : V,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g) (hsec : D.ahW)
private theorem lTy (x y : V) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (AffineMap.lineMap x y : ℝ → V) := by
  apply ContDiff.contMDiff
  change ContDiff ℝ ∞ (fun u : ℝ => u • (y - x) + x)
  exact (contDiff_id.smul contDiff_const).add contDiff_const
include D hsec in
theorem pAW (x y : V) :
    g.pathELength (a9i g nY hcomplete ∘
      (AffineMap.lineMap x y : ℝ → V)) 0 1 ≤ ENNReal.ofReal ‖y - x‖ := by
  let euc := RiemannianMetric.aFI 3
  let line : ℝ → V := AffineMap.lineMap x y
  have hd (u : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) line u 1 = y - x := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ line u (1 : ℝ) = y - x
    have h := (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := u)).hasFDerivAt
    rw [h.fderiv]
    exact one_smul ℝ (y - x)
  have hn (u : ℝ) : euc.cV (line u)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) line u 1) = ‖y - x‖ := by
    change (RiemannianMetric.aFI 3).cV (line u) _ = _
    rw [RiemannianMetric.dMG]
    exact congrArg norm (hd u)
  have uj : euc.pathELength line 0 1 = ENNReal.ofReal ‖y - x‖ := by
    rw [M13.aUb]
    simp_rw [hn]
    simp
  have hbound := eS1 euc g
    (a9i g nY hcomplete) isOpen_univ
    (jRc g nY hcomplete).contMDiff.contMDiffOn
    (by norm_num : (0 : ℝ) ≤ 1)
    (fun z _ v => by
      change _ ≤ 1 * (RiemannianMetric.aFI 3).cV z v
      rw [one_mul, RiemannianMetric.dMG]
      exact w9y g D nY hcomplete hsec z v)
    line 0 1 (lTy x y |>.of_le (by simp) |>.contMDiffOn)
    (fun _ _ => mem_univ _)
  simpa only [uj, ENNReal.ofReal_one, one_mul] using hbound
include D hsec in
theorem pz4 (x y : V) :
    g.edist (a9i g nY hcomplete x)
      (a9i g nY hcomplete y) ≤ edist x y := by
  have hs := (jRc g nY hcomplete).contMDiff.comp
    (lTy x y)
  have h := M13.dNB g
    (x := a9i g nY hcomplete x)
    (y := a9i g nY hcomplete y)
    (hs.of_le (by simp)).contMDiffOn
    (by simp only [Function.comp_apply, AffineMap.lineMap_apply_zero])
    (by simp only [Function.comp_apply, AffineMap.lineMap_apply_one])
    (by norm_num : (0 : ℝ) ≤ 1)
  rw [edist_dist, dist_eq_norm, norm_sub_rev]
  exact h.trans (pAW g D nY hcomplete hsec x y)
theorem jRE (P : aov) (R : ℝ) :
    a9i g nY hcomplete '' Metric.ball (0 : V) R =
      g.ball 0 R := by
  have hpoint (u : V) : g.edist 0 (a9i g nY hcomplete u) =
      ENNReal.ofReal ‖u‖ := by
    rw [dql g nY hcomplete P,
      ← jRd, lRO]
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    change g.edist 0 (a9i g nY hcomplete u) < ENNReal.ofReal R
    rw [hpoint, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg u)]
    simpa only [Metric.mem_ball, dist_zero_right] using hu
  · intro hy
    refine ⟨dqi g y, ?_,
      jRe g nY hcomplete y⟩
    have h := hpoint (dqi g y)
    rw [jRe] at h
    change g.edist 0 y < ENNReal.ofReal R at hy
    rw [h, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)] at hy
    simpa only [Metric.mem_ball, dist_zero_right] using hy
include D hsec nY hcomplete in
theorem xcB (P : aov)
    {R : ℝ} {x y : V} (hx : x ∈ g.ball 0 R) (hy : y ∈ g.ball 0 R) :
    lKG g (g.ball 0 R) x y < ENNReal.ofReal (2 * R) := by
  rw [← jRE g nY hcomplete P R] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  let line : ℝ → V := AffineMap.lineMap u v
  let f := a9i g nY hcomplete
  have hs := (jRc g nY hcomplete).contMDiff.comp
    (lTy u v)
  have hdist : lKG g (g.ball 0 R) (f u) (f v) ≤
      g.pathELength (f ∘ line) 0 1 := by
    apply sInf_le
    refine ⟨f ∘ line, (hs.of_le (by simp)).contMDiffOn,
      by simp [line], by simp [line], ?_, rfl⟩
    rintro z ⟨r, hr, rfl⟩
    rw [← jRE g nY hcomplete P R]
    exact ⟨line r, (convex_ball (0 : V) R).lineMap_mem hu hv hr, rfl⟩
  have huv : ‖v - u‖ < 2 * R := by
    have hu' : ‖u‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hu
    have hv' : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
    exact (norm_sub_le v u).trans_lt (by linarith only [hu', hv'])
  exact (hdist.trans (pAW
    g D nY hcomplete hsec u v)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mpr huv)
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem pAq
    (g : RiemannianMetric 3 cZ) {x : cZ} (hx : x ≠ 0) :
    ContMDiffAt (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
      (fun y => Bundle.TotalSpace.mk' cZ y
        (E := TangentSpace (𝓡 3)) (azz g y)) x := by
  rw [Bundle.contMDiffAt_totalSpace]
  exact ⟨contMDiffAt_id, by simpa using (lTc g hx).contMDiffAt⟩
theorem xa6
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    {G : RiemannianMetric 3 cZ} (DG : aO G)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        G.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = G.inner x u v)
    {f : M → cZ} {x : M}
    (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : TangentSpace (𝓡 3) y,
      g.inner y u v = G.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y u) (mfderiv (𝓡 3) (𝓡 3) f y v))
    (hzero : f x ≠ 0) (b : ℝ)
    (hbound : ∀ w : cZ,
      G.inner (f x) (DG.connection (azz G) (f x) w)
        (DG.connection (azz G) (f x) w) ≤ b ^ 2 * G.inner (f x) w w) :
    let Z := mpullback (𝓡 3) (𝓡 3) f (azz G)
    ContMDiffAt (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% Z) x ∧
      g.inner x (Z x) (Z x) = 1 ∧
      ∀ w : TangentSpace (𝓡 3) x,
        g.inner x (D.connection Z x w) (D.connection Z x w) ≤ b ^ 2 * g.inner x w w := by
  let Z := mpullback (𝓡 3) (𝓡 3) f (azz G)
  have hZ := pAq G hzero
  have hi := hinv.self_of_nhds
  refine ⟨hZ.mpullback_vectorField_preimage hf hi (by simp), ?_, ?_⟩
  · rw [d7.self_of_nhds]
    simp only [mpullback, hi.self_apply_inverse]
    exact jRx G nY hzero
  · intro w
    have hc := D.bZP DG hf hinv d7
      (hZ.mdifferentiableAt (by simp)) w
    change D.connection Z x w = _ at hc
    rw [hc, d7.self_of_nhds, d7.self_of_nhds]
    simp only [hi.self_apply_inverse]
    exact hbound (mfderiv (𝓡 3) (𝓡 3) f x w)
theorem xbk
    {g G : RiemannianMetric 3 cZ} (D : aO g)
    (DG : aO G)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        G.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = G.inner x u v)
    {f : cZ → cZ} {x : cZ}
    (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : cZ,
      g.inner y u v = G.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y u) (mfderiv (𝓡 3) (𝓡 3) f y v))
    (hzero : f x ≠ 0) (w : cZ) :
    let Z : cZ → cZ :=
      fun y => (fderiv ℝ f y).inverse (azz G (f y))
    D.connection Z x w =
      (aCS G ‖f x‖ / arC G ‖f x‖) •
        (w - g.inner x (Z x) w • Z x) := by
  have hi := hinv.self_of_nhds
  have hZ := (pAq G hzero).mdifferentiableAt (by simp)
  have hc := D.bZP DG hf hinv d7 hZ w
  rw [pAr DG nY hzero] at hc
  let Z := mpullback (𝓡 3) (𝓡 3) f (azz G)
  have he : D.connection Z x w =
      (aCS G ‖f x‖ / arC G ‖f x‖) •
        (@Sub.sub (TangentSpace (𝓡 3) x) _ w (g.inner x (Z x) w • Z x)) := by
    rw [hc, d7.self_of_nhds]
    simp only [Z, mpullback, map_smul, map_sub,
      hi.self_apply_inverse, hi.inverse_apply_self]
    rfl
  simpa only [Z, mpullback_eq_pullback, VectorField.pullback] using! he
theorem xbl
    {g G : RiemannianMetric 3 cZ}
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        G.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = G.inner x u v)
    {f : cZ → cZ} {x : cZ}
    (hf : DifferentiableAt ℝ f x)
    (hinv : (mfderiv (𝓡 3) (𝓡 3) f x).IsInvertible)
    (d7 : ∀ u v : cZ,
      g.inner x u v = G.inner (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x u) (mfderiv (𝓡 3) (𝓡 3) f x v))
    (hzero : f x ≠ 0) :
    let Z : cZ → cZ :=
      fun y => (fderiv ℝ f y).inverse (azz G (f y))
    HasFDerivAt (fun y => aCS G ‖f y‖ / arC G ‖f y‖)
      (-(a0W G ‖f x‖ / ai8 G ‖f x‖ +
        (aCS G ‖f x‖ / arC G ‖f x‖) ^ 2) •
          g.jd x (Z x)) x := by
  have h := (xbm G nY hzero).comp x hf.hasFDerivAt
  dsimp only
  apply h.congr_fderiv
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  change _ = -(a0W G ‖f x‖ / ai8 G ‖f x‖ +
      (aCS G ‖f x‖ / arC G ‖f x‖) ^ 2) *
        g.jd x ((fderiv ℝ f x).inverse (azz G (f x))) w
  have hm (u v : cZ) : g.jd x u v =
      G.jd (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
    simpa only [mfderiv_eq_fderiv, RiemannianMetric.jd] using! d7 u v
  rw [hm]
  have hi : (fderiv ℝ f x).IsInvertible := by
    simpa only [mfderiv_eq_fderiv] using hinv
  rw [hi.self_apply_inverse]
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e (i : Fin 3) : cZ := EuclideanSpace.single i 1
theorem pyt
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {r : ℝ} (hr : 0 < r) :
    ∃ u v : cZ,
      g.inner (r • e 2) u u = 1 ∧ g.inner (r • e 2) v v = 1 ∧
      g.inner (r • e 2) u v = 0 ∧
      D.jW (r • e 2) u v u v =
        a0W g r / ai8 g r := by
  let a := aEZ g r
  let b := ai8 g r
  have ha : 0 < a := a1W g r
  have hb : 0 < b := az8 g r
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have h00 : g.inner (r • e 2) (e 0) (e 0) = a := rfl
  have h22 : g.inner (r • e 2) (e 2) (e 2) = b := rfl
  have h02 : g.inner (r • e 2) (e 0) (e 2) = 0 := by
    rw [eUk g nY]
    simp [e]
  let u := (Real.sqrt a)⁻¹ • e 0
  let v := (Real.sqrt b)⁻¹ • e 2
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · simp only [u, map_smul, smul_apply, smul_eq_mul, h00]
    field_simp [hsa]
    exact (Real.sq_sqrt ha.le).symm
  · simp only [v, map_smul, smul_apply, smul_eq_mul, h22]
    field_simp [hsb]
    exact (Real.sq_sqrt hb.le).symm
  · simp only [u, v, map_smul, smul_apply, smul_eq_mul, h02, mul_zero]
  · simp only [u, v, D.bnX, D.bxr,
      D.bN8, D.bst]
    rw [(eUj D nY hr).2.1]
    change (Real.sqrt a)⁻¹ * ((Real.sqrt b)⁻¹ *
      ((Real.sqrt a)⁻¹ * ((Real.sqrt b)⁻¹ * (a * a0W g r)))) =
        a0W g r / b
    field_simp [hsa, hsb, hb.ne']
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    ring
theorem w9F
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) :
    ∃ u v : cZ,
      g.inner x u u = 1 ∧ g.inner x v v = 1 ∧ g.inner x u v = 0 ∧
      D.jW x u v u v =
        a0W g ‖x‖ / ai8 g ‖x‖ := by
  obtain ⟨u, v, hu, hv, huv, kq⟩ :=
    pyt D nY (norm_pos_iff.mpr hx)
  obtain ⟨A, hA⟩ := fmm x
  let f := fmo A
  let p := ‖x‖ • e 2
  have hfx : f p = x := hA
  have hf : ame g g f 1 := by
    intro y u v
    change g.inner (aav A y)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) y u)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) y v) = _
    simpa only [one_mul] using nY A y u v
  refine ⟨mfderiv (𝓡 3) (𝓡 3) f p u, mfderiv (𝓡 3) (𝓡 3) f p v, ?_, ?_, ?_, ?_⟩
  · rw [← hfx, hf, one_mul]
    exact hu
  · rw [← hfx, hf, one_mul]
    exact hv
  · rw [← hfx, hf, one_mul]
    exact huv
  · rw [← hfx, M13.d4j g g f 1 hf D D, one_mul]
    rw [hfx]
    exact kq
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
noncomputable section
open Uniqueness
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "B" => V →L[ℝ] V →L[ℝ] ℝ
local instance afcZ : NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance afc0 : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance afc1 : NormedAddCommGroup B := inferInstance
local instance afc2 : NormedSpace ℝ B := inferInstance
theorem w8C
    (g : RiemannianMetric 3 cZ) (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {length : ℝ} {center : cZ} (N : ah5 length center)
    (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-length) length)
    (htip : N.coordinate (q, s) = 0) :
    ∃ (g' : RiemannianMetric 3 V) (D' : aO g'),
      (∀ i j : Fin 3,
        (fun z : V => g'.inner z (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j)) =ᶠ[𝓝 0]
          (fun z => vh (oP g N.coordinate)
            (chartAt (EuclideanSpace ℝ (Fin 2)) q)
              (wP z + (0, s)) i j)) ∧
      (∀ u v : V, D'.e4 0 u u * g'.inner 0 v v =
        D'.e4 0 v v * g'.inner 0 u u) := by
  let p := wP.symm ((0, s) : n6)
  let shift : V → V := fun z => z + p
  let f := (N.coordinate ∘ ak1 q) ∘ shift
  let U : Set V := {z | (wP (z + p)).2 ∈ Ioo (-length) length}
  have hU : IsOpen U := isOpen_Ioo.preimage
    (continuous_snd.comp (wP.continuous.comp
      (continuous_id.add continuous_const)))
  have hzero : (0 : V) ∈ U := by
    simpa only [U, mem_ofPred_eq, zero_add, p,
      ContinuousLinearEquiv.apply_symm_apply] using hs
  have d6O (z : V) : mfderiv (𝓡 3) (𝓡 3) shift z = ContinuousLinearMap.id ℝ V := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id z).add_const p).fderiv
  have hshift : ContMDiff (𝓡 3) (𝓡 3) ∞ shift :=
    (contDiff_id.add contDiff_const).contMDiff
  have hf (z : V) (hz : z ∈ U) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f z :=
    (N.fWo q hz).comp z (hshift z)
  have hdf (z : V) (hz : z ∈ U) : mfderiv (𝓡 3) (𝓡 3) f z =
      mfderiv (𝓡 3) (𝓡 3) (N.coordinate ∘ ak1 q) (z + p) := by
    rw [mfderiv_comp z ((N.fWo q hz).mdifferentiableAt (by simp))
      (hshift.mdifferentiable (by simp) z)]
    change (mfderiv (𝓡 3) (𝓡 3) (N.coordinate ∘ ak1 q) (z + p)).comp
      (mfderiv (𝓡 3) (𝓡 3) shift z) = _
    rw [d6O]
    rfl
  have hi (z : V) (hz : z ∈ U) : (mfderiv (𝓡 3) (𝓡 3) f z).IsInvertible := by
    rw [hdf z hz]
    exact N.fmu q hz
  obtain ⟨g', D', W, hW, aTp, _hWU, hcoeff⟩ :=
    RiemannianMetric.aIZ hU hzero (g.c7 f)
      (fun z hz => (g.aii (hf z hz)).contDiffWithinAt)
      (fun z _ u v => g.symm (f z) _ _)
      (fun z hz v hv => by
        apply g.pos (f z)
        intro h
        apply hv
        exact (hi z hz).injective (h.trans (map_zero _).symm))
  have hg : g'.jd =ᶠ[𝓝 (0 : V)] g.c7 f :=
    Filter.mem_of_superset (hW.mem_nhds aTp) hcoeff
  have hm : ∀ᶠ z in 𝓝 (0 : V), ∀ u v : V, g'.inner z u v =
      g.inner (f z) (mfderiv (𝓡 3) (𝓡 3) f z u) (mfderiv (𝓡 3) (𝓡 3) f z v) := by
    filter_upwards [hg] with z hz u v
    exact congrArg (fun A : B => A u v) hz
  have hfzero : f 0 = 0 := by
    have hc : ak1 q p = (q, s) := by
      change ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm (wP p).1,
        (wP p).2) = _
      dsimp only [p]
      rw [ContinuousLinearEquiv.apply_symm_apply]
      apply Prod.ext
      · have hh := (chartAt (EuclideanSpace ℝ (Fin 2)) q).left_inv
          (mem_chart_source (EuclideanSpace ℝ (Fin 2)) q)
        simpa only [aLa] using hh
      · rfl
    simpa only [f, shift, Function.comp_apply, zero_add, hc] using htip
  refine ⟨g', D', ?_, ?_⟩
  · intro i j
    filter_upwards [hm, hU.mem_nhds hzero] with z hz hzU
    have h := hz (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j)
    rw [hdf z hzU] at h
    have lC := N.gGv g q hzU i j
    have heq := h.trans lC
    simpa only [map_add, p, ContinuousLinearEquiv.apply_symm_apply] using heq
  · let A := mfderiv (𝓡 3) (𝓡 3) f 0
    let R (z u v : V) := D.e4 z u v
    let H (z u v : V) := g.inner z u v
    have d7 (u v : V) : g'.inner 0 u v = g.inner 0 (A u) (A v) := by
      have h := hm.self_of_nhds u v
      change g'.inner 0 u v = H (f 0) (A u) (A v) at h
      rwa [hfzero] at h
    have asQ (u v : V) : D'.e4 0 u v = D.e4 0 (A u) (A v) := by
      have h := D'.ewE D (hf 0 hzero)
        (Filter.mem_of_superset (hU.mem_nhds hzero) hi) hm u v
      change D'.e4 0 u v = R (f 0) (A u) (A v) at h
      rwa [hfzero] at h
    intro u v
    rw [asQ, asQ, d7, d7]
    exact w8D D nY (A u) (A v)
end
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY.aqa
open PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem acoq
    {E₀ E₁ I J : Type*} {X ι : Type}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace X] [T2Space X] (O : aqA X) {e : ι → OpenPartialHomeomorph X V3}
    {R S₀ S₁ : Set X} (hI : alo e R) (hR : IsCompact R) (hconn : IsConnected R)
    (hS₀ : S₀ ⊆ frontier R) (hS₁ : S₁ ⊆ frontier R) (hdis : Disjoint S₀ S₁)
    (x₀ : S₀) (x₁ : S₁)
    (b8b : connectedComponentIn (frontier R) (x₀ : X) = S₀)
    (bY8 : connectedComponentIn (frontier R) (x₁ : X) = S₁)
    {p₀ p₁ : ℝ} [Fact (0 < p₀)] [Fact (0 < p₁)]
    {K₀ : SimplicialComplex ℝ E₀} {K₁ : SimplicialComplex ℝ E₁}
    (M₀ : aGT p₀ K₀) (H₀ : K₀.space ≃ₜ S₀)
    (F₀ : E₀ → X) (hF₀ : e5 e F₀ K₀.space)
    (gdT : ∀ x : K₀.space, F₀ x = (H₀ x : X))
    (h₀ : (Qa p₀ × Qa p₀) ≃ₜ S₀)
    (e5j : ∀ z : Square p₀, h₀ (projection p₀ z) = H₀ (M₀.map z))
    (M₁ : aGT p₁ K₁) (hK₁ : K₁.faces.Finite) (H₁ : K₁.space ≃ₜ S₁)
    (F₁ : E₁ → X) (hF₁ : e5 e F₁ K₁.space)
    (e5k : ∀ x : K₁.space, F₁ x = (H₁ x : X))
    (h₁ : (Qa p₁ × Qa p₁) ≃ₜ S₁)
    (dKo : ∀ z : Square p₁, h₁ (projection p₁ z) = H₁ (M₁.map z))
    (f : Bool → V1 × V2 → X) (q : Bool → Q ≃ₜ Qa p₀)
    (hf : ∀ i, e5 e (f i) source)
    (hfi : ∀ i, InjOn (f i) source) (hfR : ∀ i, MapsTo (f i) source R)
    (kZ : ∀ i z, z ∈ source → (f i z ∈ frontier R ↔ z.1 ∈ sphere (0 : V1) 1))
    (jG : ∀ i (z : Q), f i (endpoint false, z) =
      (h₀ (if i then (((p₀ / 2 : ℝ) : Qa p₀), q i z)
        else (q i z, ((p₀ / 2 : ℝ) : Qa p₀))) : X))
    (j4 : ∀ i (z : Q), f i (endpoint true, z) ∈ S₁)
    [Finite I] [Finite J] (a b : I → P2) (c d : J → P2)
    (hcd : ∀ j, c j ≠ d j)
    (ej2 : ∀ i k, i ≠ k →
      segment ℝ (a i) (b i) ∩ segment ℝ (a k) (b k) ⊆ {a i, b i})
    (ej3 : ∀ j k, j ≠ k →
      segment ℝ (c j) (d j) ∩ segment ℝ (c k) (d k) ⊆ {c j, d j})
    (ej4 : ∀ z ∈ Icc (-p₁) (2 * p₁) ×ˢ Icc (-p₁) (2 * p₁),
      (h₁ ((z.1 : Qa p₁), (z.2 : Qa p₁)) : X) ∈
        (fun u => f false (endpoint true, u)) '' Q ↔ z ∈ ⋃ i, segment ℝ (a i) (b i))
    (gd5 : ∀ z ∈ Icc (-p₁) (2 * p₁) ×ˢ Icc (-p₁) (2 * p₁),
      (h₁ ((z.1 : Qa p₁), (z.2 : Qa p₁)) : X) ∈
        (fun u => f true (endpoint true, u)) '' Q ↔ z ∈ ⋃ j, segment ℝ (c j) (d j)) :
    ∃ H : ((S₀) × unitInterval) ≃ₜ R,
      (∀ x, (H (x,⟨0,by norm_num⟩) : X) = x) ∧
      range (fun x => (H (x,⟨1,by norm_num⟩) : X)) = S₁ ∧
      (∀ x t, (H (x,t) : X) ∈ frontier R ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧
      ∃ (s : Finset R) (G : X → (s → ℝ × V3))
        (HG : ((G '' S₀) ×ˢ Set.Icc (0 : ℝ) 1) ≃ₜ (G '' R)),
        Continuous G ∧
        (∀ i, k7 (G ∘ (e i).symm) (e i).target) ∧
        (∀ x ∈ R, ∀ y : X, G x = G y → x = y) ∧
        HG.f8 ∧ HG.symm.f8 ∧
        (∀ (x : S₀) (t : unitInterval),
          (HG ⟨(G x,t),⟨mem_image_of_mem G x.property,t.property⟩⟩ : s → ℝ × V3) =
            G (H (x,t))) ∧
        ∀ x ∈ R, ∃ (i : ι) (V : Set X) (b : (s → ℝ × V3) →ᴬ[ℝ] V3),
          IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (b ∘ G) (e i) V := by
  have hclopen : IsClopen ((Subtype.val : frontier R → X) ⁻¹' S₁) :=
    hI.1.nbT hR (hS₁ x₁.property) bY8
  obtain ⟨g, hg, hpoint, fq⟩ :=
    acoz hI.1 hR hconn
      hS₀ hS₁ hdis hclopen M₀ H₀ F₀ hF₀ gdT h₀ e5j
      M₁ hK₁ H₁ F₁ hF₁ e5k h₁ dKo f q hf hfi hfR kZ jG j4
      a b c d hcd ej2 ej3 ej4 gd5
  let S (b : Bool) := if b then S₁ else S₀
  let period (b : Bool) := if b then p₁ else p₀
  have hS (b : Bool) : S b ⊆ frontier R := by cases b <;> assumption
  let x (b : Bool) : S b := by cases b; exact x₀; exact x₁
  have hc (b : Bool) : connectedComponentIn (frontier R) (x b : X) = S b := by
    cases b; exact b8b; exact bY8
  have hp (b : Bool) : 0 < period b := by
    cases b
    · exact (Fact.out : 0 < p₀)
    · exact (Fact.out : 0 < p₁)
  have T (b : Bool) : (Qa (period b) × Qa (period b)) ≃ₜ S b := by
    cases b; exact h₀; exact h₁
  have hmark (i b : Bool) (z : Q) : g i (endpoint b, z) ∈ S b := by
    cases b
    · change g i (endpoint false, z) ∈ S₀
      rw [(hg i).2.2.2.2.1 z, jG]
      exact (h₀ _).property
    · exact (hg i).2.2.2.2.2 z
  exact acox
    O S hR hI hconn.isPreconnected hS hdis x hc period hp T g
    (fun i => (hg i).1) (fun i => (hg i).2.1) (fun i => (hg i).2.2.1)
    (fun i z => (hg i).2.2.2.1 z z.property) hmark
    (h₀ (((p₀ / 2 : ℝ) : Qa p₀), ((p₀ / 2 : ℝ) : Qa p₀)))
    hpoint (fun y hy hyR => by
      obtain ⟨C, hCR, _⟩ := fq y hy hyR
      exact ⟨C, hCR⟩)
end PoincareMT.aY.aqa
end
