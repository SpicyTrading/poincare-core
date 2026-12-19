/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Convex.PathConnected
import PoincareCore.Part467
import PoincareCore.Part468
local notation:max "Qa" => ContDiff
local notation:max "Qb" => LinearIndependent
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => AddCircle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
namespace PoincareMT
private theorem leY (x d l u : ℝ) (hlu : l ≤ u) :
    (fun t => x + d * t) '' Icc l u =
      Icc (min (x + d * l) (x + d * u)) (max (x + d * l) (x + d * u)) := by
  change ((fun t => x + t) ∘ fun t => d * t) '' Icc l u = _
  rw [← uIcc_of_le hlu, image_comp, image_const_mul_uIcc, image_const_add_uIcc]
  rfl
theorem ldj
    (N : ajz) (x d : ℝ) (hd : d ≠ 0) :
    let base := fun t : ℝ => r9 1 (x + d * t)
    ContDiff ℝ ∞ base ∧
      (∀ t, deriv base t = d • deriv (r9 1) (x + d * t)) ∧
      (∀ t, ‖base t‖ = 1) ∧ ∀ t, deriv base t ≠ 0 := by
  intro base
  have hderiv (t : ℝ) : deriv base t =
      d • deriv (r9 1) (x + d * t) := by
    have hp : HasDerivAt (fun t : ℝ => x + d * t) d t := by
      simpa only [mul_one] using! ((hasDerivAt_id t).const_mul d).const_add x
    exact (((bqB 1).differentiable (by simp)
      (x + d * t)).hasDerivAt.scomp t hp).deriv
  refine ⟨(bqB 1).comp (by fun_prop), hderiv,
    fun t => bg7 _, ?_⟩
  intro t
  rw [hderiv]
  apply smul_ne_zero hd
  intro hz
  have hpos := b5B N one_ne_zero (x + d * t)
  simp only [aot, RiemannianMetric.cV,
    a4e, hz, map_zero, Real.sqrt_zero] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos
theorem uI5
    (N : ajz) {x d D r l u : ℝ} (hD : 0 ≤ D)
    (hl : l ∈ Icc 0 D) (hu : u ∈ Icc 0 D) (hlu : l ≤ u)
    (p8 : |d * D| < acA)
    (tO : aki N.metric 1 (min x (x + d * D))
      (max x (x + d * D)) ≤ r) :
    ∃ a b : ℝ, a ≤ b ∧ b ≤ a + acA ∧
      InjOn (r9 1) (Icc a b) ∧
      (fun t => r9 1 (x + d * t)) '' Icc l u =
        r9 1 '' Icc a b ∧
      aki N.metric 1 a b ≤ r := by
  let a := min (x + d * l) (x + d * u)
  let b := max (x + d * l) (x + d * u)
  let a0 := min x (x + d * D)
  let b0 := max x (x + d * D)
  have hab : a ≤ b := min_le_max
  have kL : (fun t => x + d * t) '' Icc (0 : ℝ) D = Icc a0 b0 := by
    simpa only [mul_zero, add_zero] using leY x d 0 D hD
  have hsub : Icc a b ⊆ Icc a0 b0 := by
    rw [← leY x d l u hlu, ← kL]
    exact image_mono (Icc_subset_Icc hl.1 hu.2)
  have ha0 : a0 ≤ a := (hsub (left_mem_Icc.mpr hab)).1
  have hb0 : b ≤ b0 := (hsub (right_mem_Icc.mpr hab)).2
  have oT : b0 - a0 < acA := by
    simpa only [b0, a0, max_sub_min_eq_abs, add_sub_cancel_left] using p8
  have leZ : b - a < acA := by linarith
  have agL := cHI leZ
  have himage : (fun t => r9 1 (x + d * t)) '' Icc l u =
      r9 1 '' Icc a b := by
    change (r9 1 ∘ fun t => x + d * t) '' Icc l u = _
    rw [image_comp, leY x d l u hlu]
  have bBU := fLD N one_ne_zero ha0 hab hb0
  have hnonneg := c0d N 1 a0 a ha0
  refine ⟨a, b, hab, by linarith, agL, himage, ?_⟩
  change aki N.metric 1 a0 b0 ≤ r at tO
  linarith only [bBU.1, hnonneg, tO]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem uIK
    (N : ajz) {K kappa R B : ℝ} (hK : N.aW9 K)
    (cQ : max K 0 * aAU N.metric < Real.pi / 2)
    (aaS : 0 < kappa) (b0O : K ≤ kappa ^ 2) (tO : kappa * R < Real.pi)
    (hB : 0 < B) (hBR : B ≤ R)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V)
    (hUV : Disjoint U V) (hcover : U ∪ V = (frontier U)ᶜ)
    (cW : frontier U = frontier V) (hsub : closure U ⊆ ap4)
    {e : d6 → d6} {Omega : Set d6}
    (aoV : IsOpen Omega) (cz8 : (0 : d6) ∈ Omega)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e Omega) (fe8 : ContinuousOn e (closedBall 0 R))
    (d7 : ∀ u w : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 u)
        (mfderiv (𝓡 2) (𝓡 2) e 0 w) = inner ℝ u w)
    (ow : ∀ v ∈ Omega, N.metric.og (fun t : ℝ => e (t • v))
      {t : ℝ | t • v ∈ Omega})
    (ab8 : ∀ v ∈ Omega, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Omega)
    (an4 : ∀ v : d6, ‖v‖ ≤ R →
      (∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ closure U) → v ∈ Omega)
    (afr : ∀ v ∈ Omega, ∀ w : d6,
      N.metric.c7 e v v w = inner ℝ v w)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : HasFDerivAt phi L.toContinuousLinearMap (e 0)) (hzero : phi (e 0) = 0)
    (aij : ∀ᶠ z in 𝓝 (e 0), z ∈ closure U → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2)
    {theta : d6} (lX : ‖theta‖ = 1)
    (h99 : ∀ s ∈ Icc 0 B, e (s • theta) ∈ closure U) :
    ∀ s ∈ Icc 0 B, ∀ v : d6,
      ‖v‖ ≤ R → (∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ closure U) →
        e v = e (s • theta) → v = s • theta := by
  intro t ht w hwR uIL eIq
  by_contra hne
  have aEn : max K 0 * aAU N.metric < Real.pi :=
    cQ.trans (by linarith [Real.pi_pos])
  obtain ⟨s, hs, v, hv, aZy, hvR, dmS, cGt, _, hvi, nZ, hmin⟩ :=
    uIM N hK aEn aaS b0O tO hB hBR
      hU hV hpV hbV hUV hcover cW hsub aoV cz8 he fe8 d7 ow ab8
      an4 L jw hzero aij lX h99 ⟨t, ht, w, ⟨hwR, uIL⟩, eIq, hne⟩
  have iaa : ∀ a ∈ Icc (0 : ℝ) 1, e (a • s • theta) ∈ closure U := by
    intro a ha
    rw [smul_smul]
    exact h99 (a * s) ⟨mul_nonneg ha.1 hs.1.le,
      (mul_le_mul_of_nonneg_right ha.2 hs.1.le).trans (by simpa only [one_mul] using hs.2)⟩
  have iac : ‖s • theta‖ ≤ R := by
    simpa only [norm_smul, Real.norm_of_nonneg hs.1.le, lX, mul_one] using hs.2.trans hBR
  have hsv := an4 (s • theta) iac iaa
  obtain ⟨b, hb, z, hzR, h96, h97, hzne⟩ :=
    uIN N hK cQ aaS b0O tO
      hU hV hpV hbV hUV hcover cW hsub aoV cz8 he d7 ow ab8
      hv aZy hvR dmS hvi lX hs.1 hsv
      (fun a ha => h99 a ⟨ha.1, ha.2.trans hs.2⟩) cGt nZ (afr v hv)
      L jw hzero aij
  exact hb.2.not_ge (hmin b ⟨hb.1.le, hb.2.le.trans hs.2⟩ z ⟨hzR, h96⟩ h97 hzne)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
theorem uGh
    (N : ajz)
    {U V : Set d6}
    (hU : IsOpen U) (hV : IsOpen V) (hpV : IsPreconnected V)
    (hbV : ¬ Bornology.IsBounded V) (hdisj : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (cW : frontier U = frontier V)
    (hsub : closure U ⊆ ap4)
    {a b x y T : ℝ}
    (agL : r9 1 '' Icc a b ⊆ frontier U)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (p8 : b - a < acA) (hT : 0 < T)
    {gamma : ℝ → d6} (hg : Qa ℝ ∞ gamma)
    (hgi : InjOn gamma (Icc 0 T))
    (h0 : gamma 0 = r9 1 x)
    (h1 : gamma T = r9 1 y)
    (hprefix : ∀ t ∈ Ioo 0 T, gamma t ∈ U)
    (ow : N.metric.og gamma (Icc 0 T))
    (a0A : N.metric.inner (gamma 0) (deriv gamma 0) (deriv gamma 0) = 1)
    (horth : N.metric.inner (r9 1 x)
      (deriv (r9 1) x) (deriv gamma 0) = 0)
    (as2 : 0 < inner ℝ (r9 1 x) (deriv gamma 0))
    (yP : Qb ℝ
      (![deriv (r9 1) y, deriv gamma T] :
        Fin 2 → d6))
    {K delta r mu : ℝ} (hK : N.aW9 K)
    (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2) :
    r < aki N.metric 1 (min x y) (max x y) := by
  have hxy : x ≠ y := by
    intro heq
    have rP : gamma 0 = gamma T :=
      h0.trans ((congrArg (r9 1) heq).trans h1.symm)
    exact hT.ne (hgi ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ rP)
  have ldB : min x y < max x y := min_lt_max.mpr hxy
  have oT : max x y - min x y < acA :=
    (sub_le_sub (max_le hx.2 hy.2) (le_min hx.1 hy.1)).trans_lt p8
  have uGi : |y - x| < acA := by
    simpa only [max_sub_min_eq_abs, abs_sub_comm] using oT
  have lU : ∀ t ∈ Ioo 0 T, 1 < ‖gamma t‖ := by
    intro t ht
    exact (feX hU hsub
      (gamma t) (hprefix t ht)).1
  have rP :
      (gamma 0 = r9 1 (min x y) ∧
        gamma T = r9 1 (max x y)) ∨
      (gamma 0 = r9 1 (max x y) ∧
        gamma T = r9 1 (min x y)) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact Or.inl ⟨h0, h1⟩
    · rw [min_eq_right h, max_eq_left h]
      exact Or.inr ⟨h0, h1⟩
  obtain ⟨W, Y, hW, hY, _, hpY, _, _, hdW, hcW, hfW, hfY, _, _, _, hsubW⟩ :=
    lcp hU hV hpV hbV hdisj hcover cW
      hsub agL (le_min hx.1 hy.1) ldB (max_le hx.2 hy.2) p8 hT
      hg.continuous hgi rP hprefix
  have hclosed : closure W ∪ closure Y = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p ∈ frontier W
    · exact Or.inl (frontier_subset_closure hp)
    · have hp' : p ∈ W ∪ Y := by
        simpa only [hcW, ← hfW, mem_compl_iff] using hp
      exact hp'.elim (fun h => Or.inl (subset_closure h))
        (fun h => Or.inr (subset_closure h))
  by_contra tO
  exact lcW N hg hT hgi h0 h1 lU
    ow a0A horth as2 yP uGi hW hY hdW hfW
    (hfY.trans hfW.symm) hclosed hpY.isConnected.isPreconnected hsubW
    hK aqn aeW aed (le_of_not_gt tO)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Matrix
namespace PoincareMT
theorem uFD
    (N : ajz) {base alpha beta eta : ℝ → d6}
    (hb : Qa ℝ ∞ base) (ha : Qa ℝ ∞ alpha) (hc : Qa ℝ ∞ beta)
    (he : Qa ℝ ∞ eta) {D A B p u T c r : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : p ∈ Ioo 0 D) (huT : u < T)
    (hbi : InjOn base (Icc 0 D)) (hai : InjOn alpha (Icc 0 A))
    (hci : InjOn beta (Icc 0 B)) (hei : InjOn eta (Icc u T))
    (bqE : base 0 = alpha 0) (bqF : base D = beta 0)
    (nZ : alpha A = beta B) (heu : eta u = base p) (heT : eta T = alpha A)
    (aM6 : ∀ x ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base x = alpha t → x = 0 ∧ t = 0)
    (aO8 : ∀ x ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base x = beta t → x = D ∧ t = 0)
    (hreg : ∀ t ∈ Icc 0 D, deriv base t ≠ 0)
    (hcne : c ≠ 0) (azZ : deriv eta u = c • deriv base p)
    (bCA : N.metric.inner (base 0) (deriv base 0) (deriv alpha 0) = 0)
    (bCB : N.metric.inner (base D) (deriv base D) (deriv beta 0) = 0)
    (aVI : N.metric.og alpha (Icc 0 A))
    (aVJ : N.metric.og beta (Icc 0 B))
    (uMp : N.metric.og eta (Icc u T))
    (aUs : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (aXb : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    (uMq : ∀ t ∈ Icc u T, N.metric.inner (eta t) (deriv eta t) (deriv eta t) = 1)
    (daq : Qb ℝ (![-deriv eta T, -deriv alpha A] :
      Fin 2 → d6))
    (dar : Qb ℝ (![-deriv eta T, -deriv beta B] :
      Fin 2 → d6))
    (bvC : 0 < inner ℝ (base 0) (deriv alpha 0))
    (bAj : 0 < inner ℝ (base D) (deriv beta 0))
    (awT : ∀ l ∈ Icc 0 D, ∀ v ∈ Icc 0 D, l ≤ v →
      ∃ a b : ℝ, a ≤ b ∧ b ≤ a + acA ∧
        InjOn (r9 1) (Icc a b) ∧
        base '' Icc l v = r9 1 '' Icc a b ∧
        aki N.metric 1 a b ≤ r)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (hfV : frontier V = frontier U)
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (lU : MapsTo eta (Ioo u T) U) (hsub : closure U ⊆ ap4)
    {K delta mu : ℝ} (hK : N.aW9 K)
    (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2) : False := by
  have hD : 0 < D := hp.1.trans hp.2
  obtain ⟨reverse, hS, hk, hq, hz, hs, hzi, hsi, hstart, hjoin, j6, aks,
      _, gv8, hzs, U', V', hU', hV', _, dmU, _, _, hUV', asK, daw,
      _, ake, hze, hse, arA⟩ :=
    uF1 hb ha hc he hA hB hp huT hbi hai hci hei
      bqE bqF nZ heu heT aM6 aO8 hcne azZ hU hV hpV hbV hUV
      hcover hfV cW lU
  let zeta : ℝ → d6 := fun t => base (if reverse then D - t else t)
  let sigma := if reverse then beta else alpha
  let S := if reverse then B else A
  let q := if reverse then D - p else p
  have ero (t : ℝ) (ht : t ∈ Icc 0 D) : deriv zeta t ≠ 0 := by
    cases reverse
    · exact hreg t ht
    · change deriv (fun t => base (D - t)) t ≠ 0
      rw [deriv_comp_const_sub]
      exact neg_ne_zero.mpr (hreg _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have eND : N.metric.og sigma (Icc 0 S) := by
    cases reverse
    · exact aVI
    · exact aVJ
  have cry : ∀ t ∈ Icc 0 S,
      N.metric.inner (sigma t) (deriv sigma t) (deriv sigma t) = 1 := by
    cases reverse
    · exact aUs
    · exact aXb
  have horth : N.metric.inner (zeta 0) (deriv zeta 0) (deriv sigma 0) = 0 := by
    cases reverse
    · exact bCA
    · change N.metric.inner (base (D - 0))
        (deriv (fun t => base (D - t)) 0 : d6)
        (deriv beta 0 : d6) = 0
      rw [sub_zero, deriv_comp_const_sub, sub_zero, map_neg, neg_apply, bCB, neg_zero]
  have as2 : 0 < inner ℝ (zeta 0) (deriv sigma 0) := by
    cases reverse
    · exact bvC
    · simpa only [zeta, sigma, if_true, sub_zero] using bAj
  have hind : Qb ℝ (![-deriv eta T, -deriv sigma S] :
      Fin 2 → d6) := by
    cases reverse
    · exact daq
    · exact dar
  have aeG : ∃ a b : ℝ, a ≤ b ∧ b ≤ a + acA ∧
      InjOn (r9 1) (Icc a b) ∧
      zeta '' Icc 0 q = r9 1 '' Icc a b ∧
      aki N.metric 1 a b ≤ r := by
    cases reverse
    · obtain ⟨a, b, hab, p8, hci, agL, tO⟩ :=
        awT 0 ⟨le_rfl, hD.le⟩ p (Ioo_subset_Icc_self hp) hp.1.le
      exact ⟨a, b, hab, p8, hci, gv8.trans agL, tO⟩
    · obtain ⟨a, b, hab, p8, hci, agL, tO⟩ :=
        awT p (Ioo_subset_Icc_self hp) D ⟨hD.le, le_rfl⟩ hp.2.le
      exact ⟨a, b, hab, p8, hci, gv8.trans agL, tO⟩
  obtain ⟨a, b, hab, p8, bte, agL, tO⟩ := aeG
  have uMr : closure U' ∪ closure V' = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ frontier U'
    · exact Or.inl (frontier_subset_closure hz)
    · have hz' : z ∈ U' ∪ V' := by rwa [asK]
      exact hz'.elim (fun h => Or.inl (subset_closure h)) (fun h => Or.inr (subset_closure h))
  have hqD : Icc (0 : ℝ) q ⊆ Icc 0 D := Icc_subset_Icc le_rfl hq.2.le
  exact uJh N hz hs he hq.1 hS huT hk
    (hzi.mono hqD) hsi hei hstart.symm j6 hjoin
    (ero q (Ioo_subset_Icc_self hq)) aks hze (fun x hx => hzs x (hqD hx)) hse
    (fun t ht => ero t (hqD (Ioo_subset_Icc_self ht))) (ero 0 ⟨le_rfl, hD.le⟩)
    horth uMp eND uMq cry hind hab bte agL hU' hV' hUV' arA daw
    uMr dmU.isConnected.isPreconnected as2 (ake.trans hsub)
    hK aqn aeW aed p8 tO
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oFY
    (N : ajz)
    {alpha beta : ℝ → d6}
    (ha : Qa ℝ ∞ alpha) (hb : Qa ℝ ∞ beta)
    {x y A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (ha0 : alpha 0 = r9 1 x)
    (hb0 : beta 0 = r9 1 y)
    (a5w : ∀ t ∈ Ioc 0 A, 1 < ‖alpha t‖)
    (a6C : ∀ t ∈ Ioc 0 B, 1 < ‖beta t‖)
    (hga : N.metric.og alpha (Icc 0 A))
    (hgb : N.metric.og beta (Icc 0 B))
    (gvU : N.metric.inner (alpha 0) (deriv alpha 0) (deriv alpha 0) = 1)
    (fLC : N.metric.inner (beta 0) (deriv beta 0) (deriv beta 0) = 1)
    (uOm : N.metric.inner (r9 1 x)
      (deriv (r9 1) x) (deriv alpha 0) = 0)
    (uOn : N.metric.inner (r9 1 y)
      (deriv (r9 1) y) (deriv beta 0) = 0)
    (as2 : 0 < inner ℝ (r9 1 x) (deriv alpha 0))
    (nZ : alpha A = beta B)
    (kS : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → s = A ∧ t = B)
    (p8 : |y - x| < acA)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V)
    (hfU : frontier U = r9 1 '' Icc (min x y) (max x y) ∪
      (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (hsub : closure U ⊆ ap4)
    {K delta r mu : ℝ} (hK : N.aW9 K)
    (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (tO : aki N.metric 1 (min x y) (max x y) ≤ r) :
    Qb ℝ (![-deriv alpha A, -deriv beta B] :
      Fin 2 → d6) := by
  have hstart : alpha 0 ≠ beta 0 := by
    intro heq
    exact hA.ne (kS 0 ⟨le_rfl, hA.le⟩ 0 ⟨le_rfl, hB.le⟩ heq).1
  have hau : ∀ t ∈ Icc 0 A,
      N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1 := by
    have h := ery N hA hga Subset.rfl
      (by simpa only [a4e] using gvU)
    simpa only [a4e] using h
  have hbu : ∀ t ∈ Icc 0 B,
      N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1 := by
    have h := ery N hB hgb Subset.rfl
      (by simpa only [a4e] using fLC)
    simpa only [a4e] using h
  rcases uI1 N.metric ha hb hga hgb
      hA.le hB.le (by rw [ha0, bg7])
      (by rw [hb0, bg7]) hstart a5w a6C
      (hau A ⟨hA.le, le_rfl⟩) (hbu B ⟨hB.le, le_rfl⟩) nZ with a7r | hind
  · obtain ⟨gamma, hleft, hright, hg, ow, hgi, hg0, hg1, himage⟩ :=
      uNg N.metric ha hb hga hgb hA hB
        nZ a7r hai hbi kS
    have hd0 : deriv gamma 0 = deriv alpha 0 := by
      have heq : gamma =ᶠ[𝓝 (0 : ℝ)] alpha := by
        filter_upwards [Iio_mem_nhds hA] with t ht
        exact hleft t ht.le
      exact heq.deriv_eq
    have hd1 : deriv gamma (A + B) = -deriv beta 0 := by
      have heq : gamma =ᶠ[𝓝 (A + B)] (fun t => beta (A + B - t)) := by
        filter_upwards [Ioi_mem_nhds (show A < A + B by linarith)] with t ht
        exact hright t ht.le
      rw [heq.deriv_eq, deriv_comp_const_sub, sub_self]
    have hbne : deriv beta 0 ≠ 0 := by
      intro hz
      simp only [hz, map_zero] at fLC
      norm_num at fLC
    have hcne : deriv (r9 1) y ≠ 0 := by
      intro hz
      have hpos := b5B N one_ne_zero y
      simp only [aot, RiemannianMetric.cV,
        a4e, hz, map_zero, Real.sqrt_zero] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
    have yP : Qb ℝ
        (![deriv (r9 1) y, deriv gamma (A + B)] :
          Fin 2 → d6) := by
      rw [hd1, LinearIndependent.pair_neg_right_iff, linearIndependent_fin2]
      refine ⟨hbne, ?_⟩
      intro c heq
      change c • deriv beta 0 = deriv (r9 1) y at heq
      have hbb := N.metric.pos (r9 1 y) (deriv beta 0) hbne
      have h := uOn
      rw [← heq, map_smul, smul_apply, smul_eq_mul] at h
      have hc : c = 0 := (mul_eq_zero.mp h).resolve_right hbb.ne'
      apply hcne
      simpa only [hc, zero_smul] using heq.symm
    have lU : ∀ t ∈ Ioo 0 (A + B), 1 < ‖gamma t‖ := by
      intro t ht
      by_cases htA : t ≤ A
      · rw [hleft t htA]
        exact a5w t ⟨ht.1, htA⟩
      · rw [hright t (le_of_not_ge htA)]
        exact a6C (A + B - t) ⟨by linarith [ht.2], by linarith⟩
    have cW : frontier U =
        r9 1 '' Icc (min x y) (max x y) ∪
          gamma '' Icc 0 (A + B) := by
      rw [himage]
      exact hfU
    exact (lcW N hg (by linarith) hgi
      (hg0.trans ha0) (hg1.trans hb0) lU ow
      (by rw [hg0, hd0]; exact gvU) (by rw [hd0]; exact uOm)
      (by rw [hd0]; exact as2) yP p8 hU hV hdisj cW hfV
      hclosure aNL hsub hK aqn aeW aed tO).elim
  · exact LinearIndependent.pair_neg_left_iff.mpr hind
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
open iG PoincareMT.Proofs.nF.bFS PoincareMT.Proofs.nF.bvM
set_option maxHeartbeats 3200000 in
theorem vlP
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
    ∀ (sigma : ℕ → ℕ), StrictMono sigma →
      ∀ (N : ∀ k, d9
        ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.metric
          (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time)),
        (∀ k, (N k).epsilon = epsilon) → epsilon < 1 / 3 →
        ∀ etK B : ℝ, 0 < etK →
          (∀ᶠ k in atTop, etK ≤
              (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.scalar
                ⟨(E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time,
                  (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).basepoint⟩ *
                    (N k).scale ^ 2 ∧
            (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.scalar
                ⟨(E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time,
                  (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).basepoint⟩ *
                    (N k).scale ^ 2 ≤ B) →
          ∀ j : ℕ, (∀ᶠ k in atTop, j ≤ sigma k ∧ ∀ x ∈ (N k).carrier,
            |((N k).dD x).2| ≤ 2 * epsilon⁻¹ / 3 →
              x ∈ (fun y => (G.embedding (sigma k) y).val.val) '' G.exhaustion j) →
            ∀ n : ℕ, n + 1 ≤ ⌊epsilon⁻¹⌋₊ → ∀ rho : ℝ, 0 < rho →
              ∃ K : ℕ, ∀ k ≥ K, ∀ z : e8,
                z.2 ∈ Ioo (-(3 * epsilon / 2)⁻¹) (3 * epsilon / 2)⁻¹ → ∀ r ≤ n + 1,
                  ‖iteratedFDeriv ℝ r (fun x => G.adP.c7
                      (cIo
                        (H.aD8 W.iG W.radius W.radius_pos
                          W.ac2 G (sigma k)) (N k) z.1 z.2) x -
                    RiemannianMetric.c7
                      (H.aBk (W.ac2 (G.subsequence (sigma k))))
                      (aqY (N k) z.1 z.2) x) 0‖ ≤ rho := by
  classical
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro sigma oO N oQ cQ etK B lqa jg j w7 n hn
  let idx := fun k => W.ac2 (G.subsequence (sigma k))
  let e := fun k => H.aD8 W.iG W.radius W.radius_pos
    W.ac2 G (sigma k)
  let eta := 3 * epsilon / 2
  have aYS : 0 < epsilon := oQ 0 ▸ (N 0).epsilon_pos
  have byr : epsilon ≤ eta := by dsimp only [eta]; linarith
  have dnW : eta < 1 / 2 := by dsimp only [eta]; linarith
  have fO6 (k : ℕ) : (N k).epsilon ≤ eta := by rw [oQ]; exact byr
  let R := fun k => (N k).dbk eta (fO6 k) dnW
  have hinv : eta⁻¹ = 2 * epsilon⁻¹ / 3 := by
    dsimp only [eta]
    field_simp [aYS.ne']
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun k => subset_closure.trans (G.bkG k))
  have hcap : ∀ᶠ k in atTop, (R k).carrier ⊆ (e k).target ∧
      ∀ x ∈ (R k).carrier, (e k).symm x ∈ G.exhaustion j := by
    filter_upwards [w7] with k hk
    have nT : (R k).carrier ⊆
        (fun x => (G.embedding (sigma k) x).val.val) '' G.exhaustion j := by
      intro x hx
      change x ∈ (N k).carrier ∧
        ((N k).dD x).2 ∈ Ioo (-eta⁻¹) eta⁻¹ at hx
      exact hk.2 x hx.1 ((abs_lt.mpr hx.2).le.trans_eq hinv)
    constructor
    · rw [H.jDl]
      exact nT.trans (image_mono (hmono hk.1))
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := nT hx
      have hys : y ∈ (e k).source := by
        rw [H.dnU]
        exact hmono hk.1 hy
      have hey : e k y = x := hyx
      have hxy : (e k).symm x = y :=
        (congrArg (e k).symm hey).symm.trans ((e k).left_inv hys)
      exact hxy.symm ▸ hy
  obtain ⟨F, fhv, hF, hcover⟩ := G.llH j
  let S := {q : G.f9.carrier // q ∈ F}
  let q : S → G.f9.carrier := Subtype.val
  let aXg := fun l : S => (extChartAt (𝓡 3) (q l)) '' fhv (q l)
  have hK (l : S) : IsCompact (aXg l) := (hF l.1 l.2).2.2.2.2.1
  have htarget (l : S) : aXg l ⊆ (extChartAt (𝓡 3) (q l)).target :=
    (hF l.1 l.2).2.2.2.2.2
  have agz (l : S) (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ aXg l) :
      (extChartAt (𝓡 3) (q l)).symm y ∈ G.exhaustion (j + 1) := by
    obtain ⟨x, hx, rfl⟩ := hy
    have hc := (hF l.1 l.2).2.2.2.1 hx
    rw [(extChartAt (𝓡 3) (q l)).left_inv hc.1]
    exact hc.2
  obtain ⟨a, b, B0, ha, _, _, hbounds⟩ :=
    H.oUA W.iG W.radius W.radius_pos
      W.ac2 G q aXg (j + 1) hK htarget agz (n + 1)
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp
    (hcap.and ((oO.tendsto_atTop.eventually hbounds).and jg))
  let J := {v : ℕ × e8 × S // K0 ≤ v.1 ∧
    v.2.1.2 ∈ Ioo (-eta⁻¹) eta⁻¹ ∧
    (e v.1).symm ((N v.1).cO v.2.1) ∈ fhv (q v.2.2)}
  let y := fun i : J => bTe (e i.1.1) (R i.1.1)
    i.1.2.1.1 i.1.2.1.2 (q i.1.2.2) 0
  have hy (i : J) : y i ∈ aXg i.1.2.2 := by
    change (extChartAt (𝓡 3) (q i.1.2.2))
      ((e i.1.1).symm (aqY (R i.1.1) i.1.2.1.1 i.1.2.1.2 0)) ∈ _
    rw [dRy]
    exact mem_image_of_mem _ i.2.2.2
  have hp (i : J) : (e i.1.1).symm ((R i.1.1).cO i.1.2.1) ∈
      (extChartAt (𝓡 3) (q i.1.2.2)).source :=
    ((hF i.1.2.2.1 i.1.2.2.2).2.2.2.1 i.2.2.2).1
  have hs (i : J) : i.1.2.1.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    Proofs.nF.aUz.cIp aYS byr i.2.2.1
  have hAj := H.vl1
    (fun i : J => idx i.1.1) (fun i => N i.1.1) (fun i => oQ i.1.1)
    aYS (by linarith) (fun i => (hK0 i.1.1 i.2.1).2.2.2)
    (fun i => i.1.2.1.1) (fun i => i.1.2.1.2) hs (n + 1) hn
  have hBj : akd (n + 1)
      (fun i : J => (H.aBk (idx i.1.1)).c7
        (e i.1.1 ∘ (extChartAt (𝓡 3) (q i.1.2.2)).symm)) y := by
    intro r hr
    exact ⟨B0, fun i => ((hK0 i.1.1 i.2.1).2.1 i.1.2.2 (y i) (hy i)).2 r hr⟩
  have hsource : 0 < etK * (1 - eta) := mul_pos lqa (by linarith)
  have hmap := jCD
    (fun i : J => H.aBk (idx i.1.1)) (fun i => e i.1.1)
    (fun i => R i.1.1) (fun i => (hK0 i.1.1 i.2.1).1.1)
    (fun i => i.1.2.1.1) (fun i => i.1.2.1.2) (fun i => q i.1.2.2)
    (fun i => i.2.2.1) hp n hAj hBj hsource ha
    (fun i v => H.vl2 (idx i.1.1) (R i.1.1)
      (hK0 i.1.1 i.2.1).2.2.1 i.1.2.1.1 i.2.2.1 v)
    (fun i v => ((hK0 i.1.1 i.2.1).2.1 i.1.2.2 (y i) (hy i)).1 v |>.1)
  have yJ : ∀ delta : ℝ, 0 < delta → ∃ K : ℕ, ∀ i : J, K ≤ i.1.1 →
      ∀ r ≤ n + 1, ‖iteratedFDeriv ℝ r
          ((H.aBk (idx i.1.1)).c7
            (e i.1.1 ∘ (extChartAt (𝓡 3) (q i.1.2.2)).symm)) (y i) -
        iteratedFDeriv ℝ r
          (G.adP.c7 (extChartAt (𝓡 3) (q i.1.2.2)).symm) (y i)‖ ≤
            delta := by
    intro delta hdelta
    obtain ⟨K, htail⟩ := eventually_atTop.mp (oO.tendsto_atTop.eventually
      (H.lp1 W.iG W.radius W.radius_pos
        W.ac2 G q aXg (j + 1) hK htarget agz (n + 1) delta hdelta))
    exact ⟨K, fun i hi r hr => htail i.1.1 hi i.1.2.2 (y i) (hy i) r hr⟩
  have htail := loa G.adP
    (fun i : J => H.aBk (idx i.1.1)) (fun i => e i.1.1)
    (fun i => R i.1.1) (fun i => (hK0 i.1.1 i.2.1).1.1)
    (fun i => i.1.2.1.1) (fun i => i.1.2.1.2) (fun i => q i.1.2.2)
    (fun i => i.2.2.1) hp (n + 1) (fun i => i.1.1) hmap yJ
  intro rho jD
  obtain ⟨K, ifY⟩ := htail rho jD
  refine ⟨max K0 K, ?_⟩
  intro k hk z hz r hr
  have hk0 : K0 ≤ k := (le_max_left _ _).trans hk
  have hzR : (R k).cO z ∈ (R k).carrier :=
    (R k).btu z hz
  have fO1 := (hK0 k hk0).1.2 _ hzR
  obtain ⟨q0, hq0⟩ := mem_iUnion.mp (hcover (subset_closure fO1))
  obtain ⟨hqF, hqC⟩ := mem_iUnion.mp hq0
  let l : S := ⟨q0, hqF⟩
  let i : J := ⟨(k, z, l), hk0, hz, interior_subset hqC⟩
  exact ifY i ((le_max_right _ _).trans hk) r hr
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
theorem vln (H : adv E)
    (W : baH H)
    (G : asG
      (fun k => H.apK W.iG W.radius (W.ac2 k))
      (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (L : d9 G.adP) (j k : ℕ), L.carrier ⊆ G.exhaustion j → j ≤ k →
      ∀ (f : aZ → ℝ), Continuous f → (∀ q, |f q| < epsilon⁻¹ / 32) →
      (H.aD8 W.iG W.radius W.radius_pos W.ac2 G k) ''
        L.lK = range (fun q : aZ =>
          ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.cO (q, f q)) →
      ∀ x₀ ∈ L.avK (fun _ => 0), ∀ x₁ ∈ L.aOA (fun _ => 0),
        H.aD8 W.iG W.radius W.radius_pos W.ac2 G k x₀ ∈
          ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.avK f ↔
        H.aD8 W.iG W.radius W.radius_pos W.ac2 G k x₁ ∉
          ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.avK f := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro L j k agz hjk f hf ju aaW x₀ hx₀ x₁ hx₁
  let e := H.aD8 W.iG W.radius W.radius_pos W.ac2 G k
  let N := ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2
  have oQ : N.epsilon = epsilon :=
    (W.iG (W.ac2 (G.subsequence k))).dBY.1
  have aYS : 0 < epsilon := oQ ▸ N.epsilon_pos
  have hdom (q : aZ) : f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    rw [oQ]
    have h := abs_lt.mp (ju q)
    constructor <;> linarith [h.1, h.2, inv_pos.mpr aYS]
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun k => subset_closure.trans (G.bkG k))
  exact oUv L N e.toOpenPartialHomeomorph
    (by change L.carrier ⊆ e.source
        rw [H.dnU]
        exact agz.trans (hmono hjk))
    (fun x _ => (G.embedding k x).val.property) f hdom aaW
    ((W.iG (W.ac2 (G.subsequence k))).gyI
      f hf ju).2.2 hx₀ hx₁
set_option maxHeartbeats 2400000 in
theorem vlk (H : adv E)
    (W : baH H)
    (G : asG
      (fun k => H.apK W.iG W.radius (W.ac2 k))
      (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (L : d9 G.adP) (j : ℕ), L.carrier ⊆ G.exhaustion j →
      ∀ {sigma : ℕ → ℕ}, StrictMono sigma →
      ∀ (f : ℕ → aZ → ℝ),
      (∀ k, Continuous (f k) ∧ (∀ q, |f k q| < epsilon⁻¹ / 32) ∧
        (H.aD8 W.iG W.radius W.radius_pos
          W.ac2 G (sigma k)) '' L.lK =
            range (fun q : aZ =>
              ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
                (q, f k q))) →
      ∀ {x y : G.f9.carrier}, JoinedIn L.lKᶜ x y →
        ∀ᶠ k in atTop,
          H.aD8 W.iG W.radius W.radius_pos
            W.ac2 G (sigma k) x ∈
              ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                (f k) ↔
          H.aD8 W.iG W.radius W.radius_pos
            W.ac2 G (sigma k) y ∈
              ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                (f k) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro L j agz sigma oO f hf x y abf
  let e := fun k => H.aD8 W.iG W.radius W.radius_pos
    W.ac2 G k
  let T := fun k => (W.iG (W.ac2 (G.subsequence k))).iG.carrier
  have aMX (k : ℕ) : (e k).source = G.exhaustion k :=
    H.dnU _ _ _ _ _ k
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun k => subset_closure.trans (G.bkG k))
  have htail := abf.oRA G.exhaustion G.ae9
    hmono G.aR6 (L.abQ.trans agz) (fun k => e k) T
    (fun k => by simpa only [aMX] using (e k).contMDiffOn.continuousOn)
    (fun k => by simpa only [aMX] using (e k).toPartialEquiv.injOn)
    (fun k x _ => (G.embedding k x).val.property)
  filter_upwards [oO.tendsto_atTop.eventually htail] with k hk
  apply hk
  rw [(hf k).2.2]
  exact ((W.iG (W.ac2 (G.subsequence (sigma k)))).gyI
    (f k) (hf k).1 (hf k).2.1).2.2
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 1400000 in
theorem vlJ
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E) (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 → ∀ (A1 : ℝ) (hA1 : 0 < A1) (phi : ℕ → ℕ),
          StrictMono phi → ∀ (G : asG
            (fun k => H.apK T A1 (phi k))
            (fun k => H.aAk T A1 hA1 (phi k))),
          letI := G.f9.topologicalSpace
          letI := G.f9.chartedSpace
          letI := G.f9.isManifold
          ∀ (D₀ : aO G.adP) (q : G.f9.carrier),
            ∃ D : bL7 H T A1 hA1 phi G q
              (D₀.aF q)⁻¹,
            ∃ L : bL7.fhx D,
              letI := D.bje.isOpenEmbedding_subtypeVal.singletonChartedSpace
              letI := D.bje.isOpenEmbedding_subtypeVal.isManifold_singleton
                (I := 𝓡 3) (n := ∞)
              ∀ t ∈ Icc (-((D₀.aF q)⁻¹ / 8)) 0,
                ∀ x : D.aUA, (L.flow.connection t).aaO x := by
  obtain ⟨l8, hpos, cQ, hsource⟩ :=
    vk5 P
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H T hepsilon A1 hA1 phi jw G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀ q
  obtain ⟨D, ⟨K, hK, kq⟩, hderiv⟩ := hsource H T hepsilon A1 hA1 phi G D₀ q
  obtain ⟨L⟩ := D.vlK hK.le kq hderiv
  exact ⟨D, L, L.if0 P jw hK.le kq⟩
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 3200000 in
theorem vlC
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
              ∀ X : Set G.f9.carrier,
                (∀ x ∈ X, ∀ᶠ k in atTop, (G.embedding (sigma k) x).val.val ∉
                  ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                    (f k)) →
                ∀ (N : d9 G.adP) (Q : Set G.f9.carrier),
                  IsOpen Q → Q ⊆ X \ N.lK →
                  closure Q = Q ∪ N.lK →
                  ∀ a b : ℝ, a < 0 → 0 < b →
                    ∀ V : TopologicalSpace.Opens G.f9.carrier,
                      (V : Set G.f9.carrier) = Q ∪ N.region a b →
                      (V : Set G.f9.carrier) ⊆ X →
                      ∃ B : ℝ, 0 < B ∧
                        aog G.adP (V : Set G.f9.carrier) ≤
                          ENNReal.ofReal B := by
  obtain ⟨oB, hpos, cQ, hbound⟩ :=
    vkH P
  refine ⟨oB, hpos, cQ, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let := G.f9.t2Space
  intro D0 L j hcenter agz sigma oO f hf ju bdH
    X kH N Q hQo hQX lp4 a b ha hb V hV hVX
  let D := (4 * aJe) * L.scale + 2 * W.radius
  have hP : 0 < aJe := cgh
  have jg : 0 < L.scale := L.iO
  have hR : 0 < W.radius := W.radius_pos
  have hD : 0 < D := by dsimp [D]; positivity
  apply vlD N hQo
    (fun _ hx => (hQX hx).2) lp4 ha hb V hV G.base hD
  intro x hx
  exact hbound H W hepsilon G D0 L j hcenter agz sigma oO f hf ju bdH
    x (kH x (hVX hx))
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
local notation "E3" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3200000 in
theorem vmH :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 200 : ℝ) ∧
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
          ∀ (D0 : aO G.adP) (q : ℕ → G.f9.carrier)
            (sigma kappa j : ℕ → ℕ),
          let nu := fun i => W.ac2 (G.subsequence (sigma (kappa i)))
          let Q := fun i => (E (nu i + H.shift)).flow.scalar
            ⟨(E (nu i + H.shift)).time, (E (nu i + H.shift)).basepoint⟩
          let Ri := fun i => D0.aF (q i)
          let e := fun i => H.aD8 W.iG W.radius W.radius_pos
            W.ac2 G (sigma (kappa i))
          ∀ (S : ∀ i, zS (E (nu i + H.shift)).flow
            (E (nu i + H.shift)).time epsilon)
            (dbu : ∀ i, btv
              (C := (E (nu i + H.shift)).flow.slice (E (nu i + H.shift)).time)
              (U := ak9 (S i)) (J := bfO)
              (a7Y (S i))
              (zS.bqX (S i)))
            {R0 : ℝ}, 0 < R0 → R0 < 1 / 8 →
          ∀ (dQ : ∀ i, PartialDiffeomorph (𝓡 3) (𝓡 3) E3 (ak9 (S i)) ∞),
            (∀ i, (dQ i).source = Metric.ball 0 R0 ∧
              (dQ i).target =
                ((zS.aRk (S i) (dbu i)).metric 0).ball
                  (baF (S i)) R0 ∧
              dQ i 0 = baF (S i)) →
            (∀ i, 0 < Ri i) →
            (∀ i, |Ri i * (Q i * (S i).scale ^ 2) - 1| ≤
              (1 : ℝ) / ((i : ℝ) + 2)) →
            (∀ i, ∀ x ∈ closure (G.exhaustion (j i)),
              |(E (nu i + H.shift)).flow.scalar
                  ⟨(E (nu i + H.shift)).time,
                    (G.embedding (sigma (kappa i)) x).val.val⟩ / Q i -
                D0.aF x| ≤ 1) →
            (∀ i, (e i).symm (S i).center = q i) →
            (∀ i, ∀ y ∈ (S i).carrier,
              |((S i).dD y).2| ≤ 2 * epsilon⁻¹ / 3 →
                y ∈ (e i).target ∧ (e i).symm y ∈ G.exhaustion (j i) ∧
                  e i ((e i).symm y) = y) →
          ∀ (U : TopologicalSpace.Opens G.f9.carrier)
            {Y : Set G.f9.carrier} (B : ae2 Y),
            frontier (U : Set G.f9.carrier) = B.asu →
            (∀ i, q i ∈ (U : Set G.f9.carrier)) →
            Tendsto Ri atTop atTop →
          let Psi := fun i => d8m (S i) (dQ i) (e i)
          (∀ i, (Psi i).source = Metric.ball 0 R0 ∧ Psi i 0 = q i ∧
            ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Psi i) (Metric.ball 0 R0) ∧
            ContinuousOn (Psi i) (Metric.ball 0 R0) ∧
            IsOpen (Psi i '' Metric.ball 0 R0) ∧
            Psi i '' Metric.ball 0 R0 ⊆ G.exhaustion (j i) ∧
            ∀ z ∈ Metric.ball 0 R0,
              Ri i / 4 - 1 ≤ D0.aF (Psi i z)) ∧
          ∀ᶠ i in atTop, Psi i '' Metric.ball 0 R0 ⊆ (U : Set G.f9.carrier) := by
  obtain ⟨oB, hpos, cQ, vmI⟩ :=
    vgC.{u, 0}
  refine ⟨oB, hpos, cQ, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q sigma kappa j
  dsimp only
  intro S dbu R0 hR0 a2H dQ aaV mo jg hscalar hcenter lP
    U Y B cW hqU bjc
  let nu := fun i => W.ac2 (G.subsequence (sigma (kappa i)))
  let Q := fun i => (E (nu i + H.shift)).flow.scalar
    ⟨(E (nu i + H.shift)).time, (E (nu i + H.shift)).basepoint⟩
  let Ri := fun i => D0.aF (q i)
  let e := fun i => H.aD8 W.iG W.radius W.radius_pos
    W.ac2 G (sigma (kappa i))
  let Psi := fun i => d8m (S i) (dQ i) (e i)
  have cte (i : ℕ) : ∀ y ∈ (S i).carrier,
      |((S i).dD y).2| ≤ 2 * epsilon⁻¹ / 3 →
        y ∈ (e i).target ∧ (e i).symm y ∈ G.exhaustion (j i) := by
    intro y hy hh
    exact ⟨(lP i y hy hh).1, (lP i y hy hh).2.1⟩
  have yA (i : ℕ) := loD (S i) (dbu i)
    (hepsilon.trans cQ) a2H (dQ i) (aaV i).1 (aaV i).2.1
    (e i) (G.exhaustion (j i)) (cte i)
  have hzero (i : ℕ) : Psi i 0 = q i :=
    vg4 (S i) (dQ i) (aaV i).2.2 (e i) (hcenter i)
  have d74 (i : ℕ) : Ri i * (Q i * (S i).scale ^ 2) ≤ 2 := by
    have hdelta : (1 : ℝ) / ((i : ℝ) + 2) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (i : ℝ) + 2)).2
      nlinarith only [Nat.cast_nonneg (α := ℝ) i]
    have hh := (abs_le.mp (jg i)).2
    linarith only [hh, hdelta]
  have jG (i : ℕ) : ∀ z ∈ Metric.ball 0 R0,
      Ri i / 4 - 1 ≤ D0.aF (Psi i z) := by
    apply vmI (S i) (dbu i) hepsilon G.f9.carrier
      G.adP D0 a2H (dQ i) (aaV i).1 (aaV i).2.1
      (e i) (G.exhaustion (j i)) (cte i) (Q i) (Ri i)
      (H.aez (nu i)) (mo i) (d74 i)
    intro x hx
    exact hscalar i x (subset_closure hx)
  have lpP : IsCompact (frontier (U : Set G.f9.carrier)) := by
    rw [cW]
    exact B.idC
  have vmJ : IsConnected (Metric.ball (0 : E3) R0) :=
    (convex_ball (0 : E3) R0).isConnected ⟨0, Metric.mem_ball_self hR0⟩
  have vmK : Tendsto (fun i => Ri i / 4 - 1) atTop atTop := by
    refine tendsto_atTop.2 fun bound => ?_
    filter_upwards [bjc.eventually_ge_atTop (4 * (bound + 1))] with i hi
    linarith only [hi]
  have lU : ∀ᶠ i in atTop,
      Psi i '' Metric.ball 0 R0 ⊆ (U : Set G.f9.carrier) :=
    vc7 U.isOpen lpP
      D0.aF D0.ayr.continuousOn vmJ
      (fun i => Psi i) (fun i => (yA i).2.2.2.1) (Metric.mem_ball_self hR0)
      (fun i => by rw [hzero i]; exact hqU i)
      (fun i => Ri i / 4 - 1) vmK (Eventually.of_forall jG)
  refine ⟨?_, lU⟩
  intro i
  exact ⟨(yA i).1, hzero i, (yA i).2.2.1, (yA i).2.2.2.1,
    (yA i).2.2.2.2.1, (yA i).2.2.2.2.2, jG i⟩
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
set_option maxHeartbeats 3200000 in
def vnt
    (H : adv E) (W : baH H)
    (G : asG
      (fun k => H.apK W.iG W.radius (W.ac2 k))
      (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k)))
    (D0 : letI := G.f9.topologicalSpace
      letI := G.f9.chartedSpace
      letI := G.f9.isManifold
      aO G.adP)
    (q : ℕ → G.f9.carrier) (sigma column stage : ℕ → ℕ)
    (b9 : ∀ i : ℕ, zS
      (E (W.ac2 (G.subsequence (sigma (column i))) + H.shift)).flow
      (E (W.ac2 (G.subsequence (sigma (column i))) + H.shift)).time epsilon) :
    Prop :=
  letI := G.f9.topologicalSpace
  letI := G.f9.chartedSpace
  letI := G.f9.isManifold
  let nu := fun k => W.ac2 (G.subsequence (sigma k))
  let Q := fun k => (E (nu k + H.shift)).flow.scalar
    ⟨(E (nu k + H.shift)).time, (E (nu k + H.shift)).basepoint⟩
  let R := fun i => D0.aF (q i)
  let delta := fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 2)
  ∀ i : ℕ,
    let k := column i
    let e := H.aD8 W.iG W.radius W.radius_pos
      W.ac2 G (sigma k)
    q i ∈ G.exhaustion (stage i) ∧
    stage i + 1 ≤ sigma k ∧
    |R i * (Q k * (b9 i).scale ^ 2) - 1| ≤ delta i ∧
    2 * ((i : ℝ) + 1) / R i ≤ Q k ∧
    ((i : ℝ) + 1) ≤ ((b9 i).scale⁻¹) ^ 2 ∧
    (∀ x ∈ closure (G.exhaustion (stage i)),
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
    (∀ x ∈ closure (G.exhaustion (stage i)),
      |(E (nu k + H.shift)).flow.scalar
          ⟨(E (nu k + H.shift)).time,
            (G.embedding (sigma k) x).val.val⟩ / Q k -
          D0.aF x| ≤ 1) ∧
    e.symm (b9 i).center = q i ∧
    (∀ x ∈ (b9 i).carrier,
      |((b9 i).dD x).2| ≤ 2 * epsilon⁻¹ / 3 →
        x ∈ e.target ∧ e.symm x ∈ G.exhaustion (stage i) ∧ e (e.symm x) = x)
end PoincareMT.nF.adv
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wWy : aXn.{u} := by
  let D16 : jQa.{u} 3 := Classical.choice
    (jQb 3 aXQ
      eT5
      (cIH 3))
  let C22 : gFi.{u} 3 :=
    Classical.choice (jOX 3)
  let T25 : aKf.{u} := Classical.choice
    gF0
  let T26 : lCc.{u} :=
    wWm
  refine {
    acO := @aO.dPh
    azp := @bY.bAa 3
    ay4 := @bY.dQG 3
    bSP := @bY.ffD 3
    bmQ := ?_
    normalization := ?_
    cSm := ?_
    boU := ⟨C22.data.ewx, C22.data.lPo,
      @C22.gF1⟩
    cSn := pvE
    lCb := ?_
    v5P := ⟨T25.l8, T25.dn2,
      T25.b2j, @T25.a19⟩
    fSk := ⟨T25.l8, T25.dn2,
      T25.b2j, @T25.a25⟩
    v5Q := T26.v5N
    jJJ := T26.v5O
  }
  · intro M _ _ _ _ _ _ _ _ _ K
    exact (D16.structural M K).bmQ
  · intro M _ _ _ _ _ _ _ _ _ K p b hb
    exact ⟨(D16.structural M K).normalization p b hb⟩
  · intro M _ _ _ _ _ _ _ _ _ K
    exact (isw
      (gF2 (N := M))).eT6 K
  · intro M _ _ _ _ _ _ _ _ _ S G input
    exact pvF input
theorem lMN :
    c1V.{u} :=
  v51 wWy
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
open Uniqueness
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem xbG {J : Set ℝ}
    (F : bY 3 cZ J)
    {C : l5} {a Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI (aNe F) C a Q I U)
    (hU : IsOpen U) (hzero : (0 : ℝ) ∈ I) (htime : a + 0 / Q ∈ J)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        (F.metric a).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (F.metric a).inner x u v)
    (q : C.carrier) {p : V}
    (hp : p ∈ (extChartAt (𝓡 3) q).target)
    (hpU : (extChartAt (𝓡 3) q).symm p ∈ U) :
    let f : C.carrier → cZ := fun z => (e.forward 0 hzero z).val
    let y := f ((extChartAt (𝓡 3) q).symm p)
    let G := M13.ado (F.metric a) Q e.iO
    y ≠ 0 → ∃ (g : RiemannianMetric 3 V) (D : aO g) (u v : V),
      (∀ᶠ z in 𝓝 p, ∀ i j : Fin 3,
        g.jd z (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j) =
            bGk F C a Q f q i j (0, z)) ∧
      g.inner p u u = 1 ∧ g.inner p v v = 1 ∧ g.inner p u v = 0 ∧
      D.jW p u v u v =
        a0W G ‖y‖ / ai8 G ‖y‖ := by
  let c := extChartAt (𝓡 3) q
  let f : C.carrier → cZ := fun z => (e.forward 0 hzero z).val
  let phi := dqj F e hU 0 hzero htime
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) hU
  have hf (z : V) (hz : z ∈ W) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (c.symm z) :=
    phi.contMDiffOn_toFun.contMDiffAt (hU.mem_nhds hz.2)
  have hc (z : V) (hz : z ∈ W) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hz.1)
  have hi (z : V) (hz : z ∈ W) :
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) z).IsInvertible := by
    have hfi : (mfderiv (𝓡 3) (𝓡 3) f (c.symm z)).IsInvertible :=
      let hlocal : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (c.symm z) :=
        ⟨phi, hz.2, fun _ _ => rfl⟩
      ⟨hlocal.mfderivToContinuousLinearEquiv (by simp), rfl⟩
    have hci : (mfderiv (𝓡 3) (𝓡 3) c.symm z).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hz.1
    rw [mfderiv_comp z ((hf z hz).mdifferentiableAt (by simp))
      ((hc z hz).mdifferentiableAt (by simp))]
    exact hfi.comp hci
  let G : RiemannianMetric 3 cZ := M13.ado (F.metric a) Q e.iO
  let DG : aO G := M13.aol (F.connection a) Q e.iO
  change f (c.symm p) ≠ 0 → _
  intro hy
  obtain ⟨u₀, v₀, hu₀, hv₀, huv₀, xdq⟩ := w9F DG
    (b6S nY Q e.iO) hy
  obtain ⟨g, D, hcoeff, _hnorm⟩ := gGJ
    G DG (f ∘ c.symm) hW ⟨hp, hpU⟩ (fun z hz => (hf z hz).comp z (hc z hz)) hi
  let A := mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) p
  let u := A.inverse u₀
  let v := A.inverse v₀
  have hAi : A.IsInvertible := hi p ⟨hp, hpU⟩
  have hm : ∀ᶠ z in 𝓝 p, ∀ u v : V, g.inner z u v =
      G.inner ((f ∘ c.symm) z)
        (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) z u)
        (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) z v) := by
    filter_upwards [hcoeff] with z hz u v
    exact congrArg (fun B : V →L[ℝ] V →L[ℝ] ℝ => B u v) hz
  refine ⟨g, D, u, v, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hcoeff, hW.mem_nhds ⟨hp, hpU⟩] with z hz hzW i j
    have heq := congrArg (fun B : V →L[ℝ] V →L[ℝ] ℝ =>
      B (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) hz
    have nT := ewH F C a Q f q i j
      (0, z) hzW.1 (hf z hzW)
    simp only [zero_div, add_zero] at nT
    exact heq.trans nT.symm
  · rw [hm.self_of_nhds]
    change G.inner (f (c.symm p)) (A (A.inverse u₀)) (A (A.inverse u₀)) = 1
    rw [hAi.self_apply_inverse]
    exact hu₀
  · rw [hm.self_of_nhds]
    change G.inner (f (c.symm p)) (A (A.inverse v₀)) (A (A.inverse v₀)) = 1
    rw [hAi.self_apply_inverse]
    exact hv₀
  · rw [hm.self_of_nhds]
    change G.inner (f (c.symm p)) (A (A.inverse u₀)) (A (A.inverse v₀)) = 0
    rw [hAi.self_apply_inverse, hAi.self_apply_inverse]
    exact huv₀
  · rw [D.cqU DG
      ((hf p ⟨hp, hpU⟩).comp p (hc p ⟨hp, hpU⟩))
      (Filter.mem_of_superset (hW.mem_nhds ⟨hp, hpU⟩) hi) hm]
    change DG.jW (f (c.symm p)) (A (A.inverse u₀)) (A (A.inverse v₀))
      (A (A.inverse u₀)) (A (A.inverse v₀)) = _
    rw [hAi.self_apply_inverse, hAi.self_apply_inverse]
    exact xdq
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
open Uniqueness
private noncomputable abbrev e2 : cZ := EuclideanSpace.single (2 : Fin 3) 1
theorem xaK
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    Tendsto (fun k => (E.flow.connection (t (L.subsequence k))).aF
      (x (L.subsequence k)) *
        arC (E.flow.metric (t (L.subsequence k))) ‖x (L.subsequence k)‖ ^ 2)
      atTop (𝓝 2) := by
  let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ (k : ℕ) : 0 < Q k :=
    (afJ P E t x ht hR).aez (L.subsequence k)
  let G k := M13.ado (E.flow.metric (t (L.subsequence k))) (Q k) (hQ k)
  let D k := M13.aol (E.flow.connection (t (L.subsequence k))) (Q k) (hQ k)
  let r k := ‖x (L.subsequence k)‖
  let f k := arC (G k) (r k)
  let u k := aCS (G k) (r k)
  let K k := a0W (G k) (r k) / ai8 (G k) (r k)
  have nY (k : ℕ) := b6S
    (E.apb (t (L.subsequence k)) (ht (L.subsequence k))) (Q k) (hQ k)
  have hindex := L.ahP.tendsto_atTop
  have hr : ∀ᶠ k in atTop, 0 < r k := by
    filter_upwards [(hd.comp hindex).eventually (eventually_gt_atTop 0)] with k hk
    apply norm_pos_iff.mpr
    intro hx
    have hz : (E.flow.metric (t (L.subsequence k))).edist 0 (x (L.subsequence k)) = 0 := by
      rw [hx]
      exact @edist_self cZ
        (E.flow.metric (t (L.subsequence k))).toEMetricSpace.toPseudoEMetricSpace 0
    simp only [Function.comp_apply, hz, ENNReal.toReal_zero, zero_mul,
      lt_self_iff_false] at hk
  have hu : Tendsto u atTop (𝓝 0) := by
    apply ((E.pAf P t x ht hR hd).comp
      hindex).congr'
    filter_upwards [hr] with k hk
    exact (pAg _ (Q k) (hQ k) hk).symm
  have hK : Tendsto K atTop (𝓝 0) :=
    pAh P E t x ht hR hd L
  have hscalar (k : ℕ) : (D k).aF (r k • e2) = 1 := by
    have hs := M13.bgV
      (E.flow.metric (t (L.subsequence k))) (G k)
      (Diffeomorph.refl (𝓡 3) cZ ∞) (Q k) (hQ k)
      (M13.aNS _ (Q k) (hQ k))
      (E.flow.connection (t (L.subsequence k))) (D k) (x (L.subsequence k))
    change (D k).aF (x (L.subsequence k)) =
      (E.flow.connection (t (L.subsequence k))).aF (x (L.subsequence k)) /
        Q k at hs
    have hvalue : (D k).aF (x (L.subsequence k)) = 1 := by
      apply hs.trans
      rw [show Q k = (E.flow.connection (t (L.subsequence k))).aF
        (x (L.subsequence k)) from cCa P E t x ht hR (L.subsequence k)]
      exact div_self (E.ahx (ht (L.subsequence k)) (x (L.subsequence k))).ne'
    exact (eUu P (D k) (nY k)
      (x (L.subsequence k))).1.symm.trans hvalue
  have hden : Tendsto (fun k => 1 - 4 * K k) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hK.const_mul 4)
  have oA : ∀ᶠ k in atTop, f k ^ 2 = 2 * (1 - u k ^ 2) / (1 - 4 * K k) := by
    filter_upwards [hr, hden.eventually (eventually_ne_nhds (by norm_num : (1 : ℝ) ≠ 0))]
      with k hk hne
    have hs : (1 : ℝ) = 2 * ((1 - u k ^ 2) / f k ^ 2) + 4 * K k := by
      calc
        1 = 2 * cB5 (G k) (r k) /
            aEZ (G k) (r k) + 4 * K k := by
          rw [← hscalar k, itB (D k) (nY k) hk]
          dsimp only [K]
          ring
        _ = _ := by
          rw [show 2 * cB5 (G k) (r k) /
              aEZ (G k) (r k) =
              2 * (cB5 (G k) (r k) /
                aEZ (G k) (r k)) by ring,
            fWd (G k) hk]
    have hquot : 1 - 4 * K k = (2 * (1 - u k ^ 2)) / f k ^ 2 := by
      calc
        _ = 2 * ((1 - u k ^ 2) / f k ^ 2) := by linarith only [hs]
        _ = _ := by ring
    have hmul := (eq_div_iff (pow_ne_zero 2 (cnw (G k) hk).ne')).mp hquot
    apply (eq_div_iff hne).mpr
    simpa only [mul_comm] using hmul
  have hf : Tendsto (fun k => f k ^ 2) atTop (𝓝 2) := by
    have hnum : Tendsto (fun k => 2 * (1 - u k ^ 2)) atTop (𝓝 2) := by
      simpa only [zero_pow (by omega : (2 : ℕ) ≠ 0), sub_zero, mul_one] using
        ((tendsto_const_nhds    (x := (1 : ℝ))).sub (hu.pow 2)).const_mul 2
    have hdiv : Tendsto (fun k => 2 * (1 - u k ^ 2) / (1 - 4 * K k))
        atTop (𝓝 2) := by
      convert! hnum.div hden (by norm_num : (1 : ℝ) ≠ 0) using 1
      simp only [div_one]
    exact hdiv.congr' (oA.mono fun _ h => h.symm)
  apply hf.congr'
  filter_upwards [] with k
  change arC (M13.ado _ (Q k) (hQ k)) (r k) ^ 2 = _
  rw [iuc, mul_pow, Real.sq_sqrt (hQ k).le]
  rw [show Q k = (E.flow.connection (t (L.subsequence k))).aF
    (x (L.subsequence k)) from cCa P E t x ht hR (L.subsequence k)]
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
noncomputable def fmw (q₀ : aZ) (a b length : ℝ)
    (hb : 0 < b) (hl : 0 < length) (hinner : 0 < a - b * length) :
    ah5 length
      (a9i g nY hcomplete (a • q₀.val)) := by
  let F := gGm g nY hcomplete
  let N := jRv q₀ a b length hb hl hinner
  refine {
    length_pos := hl
    carrier := F ⁻¹' N.carrier
    rO := N.rO.preimage F.continuous
    coordinate := F.symm ∘ N.coordinate
    inverse := N.inverse ∘ F
    baW := ?_
    aZ1 := ?_
    aZ2 := ?_
    inverse_domain := fun x hx => N.inverse_domain (F x) hx
    av5 := F.symm.contMDiff.comp_contMDiffOn N.av5
    yF := N.yF.comp F.contMDiff.contMDiffOn (fun _ hx => hx)
    brd := ?_
  }
  · rw [image_comp, N.baW, F.symm_image_eq_preimage]
  · intro z hz
    change N.inverse (F (F.symm (N.coordinate z))) = z
    rw [F.apply_symm_apply]
    exact N.aZ1 hz
  · intro x hx
    change F.symm (N.coordinate (N.inverse (F x))) = x
    rw [N.aZ2 hx, F.symm_apply_apply]
  · obtain ⟨q, hq⟩ := N.brd
    exact ⟨q, congrArg F.symm hq⟩
theorem lSH (q₀ : aZ) (a b length : ℝ)
    (hb : 0 < b) (hl : 0 < length) (hinner : 0 < a - b * length) :
    (fmw g nY hcomplete q₀ a b length hb hl hinner).carrier =
      {x | a - b * length < acJ g ‖x‖ ∧
        acJ g ‖x‖ < a + b * length} := by
  ext x
  change (a - b * length < ‖dqi g x‖ ∧
    ‖dqi g x‖ < a + b * length) ↔ _
  rw [jRd]
  rfl
theorem w8x (q₀ : aZ)
    (a b length : ℝ) (hb : 0 < b) (hl : 0 < length)
    (hinner : 0 < a - b * length) :
    (fmw g nY hcomplete q₀ a b length
      hb hl hinner).fUu =
        sphere 0 ((aAl g nY hcomplete).symm a) := by
  let F := gGm g nY hcomplete
  let N := jRv q₀ a b length hb hl hinner
  change (F.symm ∘ N.coordinate) '' (univ ×ˢ ({0} : Set ℝ)) = _
  rw [image_comp]
  change F.symm '' N.fUu = _
  rw [w8y, F.symm_image_eq_preimage]
  ext x
  simp only [mem_preimage, mem_sphere, dist_zero_right]
  change ‖dqi g x‖ = a ↔
    ‖x‖ = (aAl g nY hcomplete).symm a
  rw [jRd]
  let R := aAl g nY hcomplete
  change R ‖x‖ = a ↔ ‖x‖ = R.symm a
  constructor
  · intro hx
    exact (R.symm_apply_apply ‖x‖).symm.trans (congrArg R.symm hx)
  · intro hx
    rw [hx, R.apply_symm_apply]
theorem w8z (P : aov)
    (q₀ : aZ) (a b length : ℝ) (hb : 0 < b) (hl : 0 < length)
    (hinner : 0 < a - b * length) :
    closure (g.ball 0 (a - b * length)) = g.ball 0 (a + b * length) \
      (fmw g nY hcomplete q₀ a b length
        hb hl hinner).carrier := by
  rw [fWt g nY hcomplete P hinner,
    lSH]
  ext x
  rw [mem_closedBall, dist_zero_right, mem_sdiff, RiemannianMetric.ball,
    mem_ofPred_eq, dql g nY hcomplete P]
  have hs : 0 ≤ acJ g ‖x‖ := by
    simpa only [aXq] using
      (aRr g).monotone (norm_nonneg x)
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs]
  let R := aAl g nY hcomplete
  have hle : ‖x‖ ≤ R.symm (a - b * length) ↔ R ‖x‖ ≤ a - b * length := by
    constructor
    · intro h
      simpa only [R.apply_symm_apply] using R.monotone h
    · intro h
      simpa only [R.symm_apply_apply] using R.symm.monotone h
  rw [hle]
  have oT : 0 < b * length := mul_pos hb hl
  constructor
  · intro h
    refine ⟨by change R ‖x‖ < _; linarith, ?_⟩
    exact fun hc => not_lt_of_ge h hc.1
  · rintro ⟨h, hc⟩
    exact le_of_not_gt (fun hi => hc ⟨hi, h⟩)
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem pzU :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      ∀ (g : RiemannianMetric 3 cZ) (_D : aO g),
        (∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          ∀ x u v : cZ,
            g.inner (aav A x)
              (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
              (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v) →
        ∀ (x : cZ) (N : ah5 epsilon⁻¹ x),
          acF epsilon 0 (oP g N.coordinate) →
            (0 : cZ) ∉ N.carrier := by
  classical
  by_contra hnone
  push Not at hnone
  have hbad (n : ℕ) := hnone (min (1 / 4) (1 / ((n : ℝ) + 1))) (by positivity)
  choose epsilon he dqf g D nY x N lZ htip using hbad
  have hk (n : ℕ) : 2 ≤ ⌊(epsilon n)⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [inv_eq_one_div, le_div_iff₀ (he n)]
    norm_num only [Nat.cast_ofNat]
    have aiw := (dqf n).trans (min_le_left _ _)
    linarith
  have as4 : Tendsto epsilon atTop (𝓝 0) :=
    squeeze_zero (fun n => (he n).le)
      (fun n => (dqf n).trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hpre (n : ℕ) : ∃ (q : aZ) (s : ℝ),
      s ∈ Ioo (-(epsilon n)⁻¹) (epsilon n)⁻¹ ∧ (N n).coordinate (q, s) = 0 := by
    have hn := htip n
    rw [← (N n).baW] at hn
    obtain ⟨⟨q, s⟩, hz, hzero⟩ := hn
    exact ⟨q, s, hz.2, hzero⟩
  choose q s hs apV using hpre
  choose G DG hG it6 using fun n =>
    w8C (g n) (D n) (nY n) (N n)
      (q n) (s n) (hs n) (apV n)
  let model := ayN 0 (by norm_num)
  let cB7 := eUl 0 (by norm_num)
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have nQ (r : ℕ) (hr : r ≤ 2) (i j : Fin 3) :
      Tendsto (fun n => iteratedFDeriv ℝ r (fun p : V => (G n).inner p (b i) (b j)) 0)
        atTop (𝓝 (iteratedFDeriv ℝ r (fun p : V => model.inner p (b i) (b j)) 0)) := by
    let J (h : RiemannianMetric 3 V) :=
      iteratedFDeriv ℝ r (fun p : V => h.inner p (b i) (b j)) 0
    have zL : Tendsto (fun n => J (G n) - J model) atTop (𝓝 0) := by
      apply jQS
      intro a
      have hbound (n : ℕ) :
          ‖(J (G n) - J model) (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))‖ ≤
            52 * epsilon n := by
        have hr' : (r : ℕ∞ω) ≤ ∞ := by norm_cast; exact le_top
        have hsub := iteratedFDeriv_sub_apply
          ((fmg (G n) 0 (b i) (b j)).of_le hr')
          ((fmg model 0 (b i) (b j)).of_le hr')
        have hh := (lZ n).jRq
          (he n) (by norm_num) (by norm_num) (q n) (s n) (hs n) (hk n)
          (G n) i j (hG n i j) hr a
        have heq := congrArg
          (fun A => A (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))) hsub
        exact (congrArg abs heq).symm.trans_le hh.le
      exact squeeze_zero_norm hbound (by simpa only [mul_zero] using as4.const_mul 52)
    simpa only [sub_add_cancel, zero_add] using zL.add
      (tendsto_const_nhds (x := J model))
  have asQ (i : Fin 3) : Tendsto (fun n => (DG n).e4 0 (b i) (b i)) atTop
      (𝓝 (cB7.e4 0 (b i) (b i))) :=
    aO.fDk DG cB7 0 (b i) (b i) b nQ
  have d7 (i : Fin 3) : Tendsto (fun n => (G n).inner 0 (b i) (b i)) atTop
      (𝓝 (model.inner 0 (b i) (b i))) := by
    have h := ((continuousMultilinearCurryFin0 ℝ V ℝ).continuous.tendsto _).comp
      (nQ 0 (by omega) i i)
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  have aTm : cB7.e4 0 (b 0) (b 0) = 1 := by
    have h := fmi 0 (by norm_num) cB7 (q 0) 0 0 0
    norm_num [oK, EuclideanSpace.inner_single_left] at h
    rw [show wP.symm ((0, 0) : n6) = 0
      from map_zero wP.symm] at h
    simpa only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using h
  have aIm : cB7.e4 0 (b 2) (b 2) = 0 := by
    have h := fmi 0 (by norm_num) cB7 (q 0) 0 2 2
    change cB7.e4 (wP.symm (0, 0)) (b 2) (b 2) =
      inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) 0 at h
    rw [show wP.symm ((0, 0) : n6) = 0
      from map_zero wP.symm, inner_zero_left] at h
    exact h
  have w8O : model.inner 0 (b 2) (b 2) = 1 := by
    have h := itO 0 (by norm_num) 0
      (EuclideanSpace.basisFun (Fin 3) ℝ 2) 2
    norm_num [EuclideanSpace.basisFun_apply, EuclideanSpace.single] at h
    have htwo : ![(2 : ℝ), 2, 1] (2 : Fin 3) = 1 := rfl
    rw [htwo] at h
    simpa only [model, b, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, EuclideanSpace.single] using h
  have heq := tendsto_nhds_unique
    (((asQ 0).mul (d7 2)).congr (fun n => it6 n (b 0) (b 2)))
    ((asQ 2).mul (d7 0))
  rw [aTm, aIm, w8O] at heq
  norm_num at heq
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
local notation "M10.euclideanVolumeCalibration_smul_hausdorff" => PoincareMT.abG.euclideanVolumeCalibration_smul_hausdorff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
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
include D hsec nY hcomplete
theorem xcC (P : aov) (R : ℝ) :
    m7 g (g.ball 0 R) ≤ volume (Metric.ball (0 : V) R) := by
  let f := a9i g nY hcomplete
  have hlip : @LipschitzWith V V inferInstance
      g.toEMetricSpace.toPseudoEMetricSpace 1 f := by
    intro x y
    change g.edist (f x) (f y) ≤ (1 : ℝ≥0∞) * edist x y
    rw [one_mul]
    exact pz4 g D nY hcomplete hsec x y
  have dDH := @LipschitzWith.hausdorffMeasure_image_le V V
    (inferInstance : EMetricSpace V) g.toEMetricSpace
    inferInstance inferInstance inferInstance inferInstance 1 f hlip
    (3 : ℝ) (by norm_num) (Metric.ball (0 : V) R)
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at dDH
  have atI := congrArg (fun mu : Measure V => mu (Metric.ball (0 : V) R))
    (M10.euclideanVolumeCalibration_smul_hausdorff 3)
  calc
    m7 g (g.ball 0 R) =
        aO1 3 *
          @Measure.hausdorffMeasure V g.toEMetricSpace inferInstance inferInstance
            (3 : ℝ) (f '' Metric.ball (0 : V) R) := by
      rw [← jRE g nY hcomplete P R]
      rfl
    _ ≤ aO1 3 *
        Measure.hausdorffMeasure (3 : ℝ) (Metric.ball (0 : V) R) :=
      mul_le_mul' le_rfl dDH
    _ = volume (Metric.ball (0 : V) R) := by
      simpa only [Measure.smul_apply, smul_eq_mul, Nat.cast_ofNat] using atI
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.lN
noncomputable section
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "B" => V →L[ℝ] V →L[ℝ] ℝ
local notation "C" => B × ((V →L[ℝ] V →L[ℝ] V) × B)
local instance afcR : Qc B := inferInstance
local instance afcS : NormedSpace ℝ B := inferInstance
local instance afcT : Qc (V →L[ℝ] V →L[ℝ] V) := inferInstance
local instance afcU : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := inferInstance
local instance afcV : Qc C := inferInstance
local instance afcW : NormedSpace ℝ C := inferInstance
local instance afcX : Qc (C × (V × ℝ)) := inferInstance
local instance afcY : NormedSpace ℝ (C × (V × ℝ)) := inferInstance
noncomputable def jRt (z : C × (V × ℝ)) : V →L[ℝ] V × ℝ :=
  let b := z.1.1
  let gamma := z.1.2.1
  let e4 := z.1.2.2
  let u := z.2.1
  let a := z.2.2
  (a • (ContinuousLinearMap.id ℝ V - (b u).smulRight u) - gamma.flip u).prod
    (-(e4 u u / 2 + a ^ 2) • b u)
theorem w8p : Qa ℝ ∞ jRt := by
  have hu : Qa ℝ ∞ (fun z : C × (V × ℝ) => z.2.1) := contDiff_snd.fst
  have ha : Qa ℝ ∞ (fun z : C × (V × ℝ) => z.2.2) := contDiff_snd.snd
  have hbu : Qa ℝ ∞ (fun z : C × (V × ℝ) => z.1.1 z.2.1) :=
    (contDiff_fst.fst).clm_apply hu
  have hleft : Qa ℝ ∞ (fun z : C × (V × ℝ) =>
      z.2.2 • (ContinuousLinearMap.id ℝ V - (z.1.1 z.2.1).smulRight z.2.1) -
        z.1.2.1.flip z.2.1) := by
    have aCw : Qa ℝ ∞ (fun z : C × (V × ℝ) => z.1.2.1.flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ V V V).contDiff.comp (by fun_prop)
    exact (ha.smul (contDiff_const.sub (hbu.smulRight hu))).sub (aCw.clm_apply hu)
  have hright : Qa ℝ ∞ (fun z : C × (V × ℝ) =>
      -(z.1.2.2 z.2.1 z.2.1 / 2 + z.2.2 ^ 2) • z.1.1 z.2.1) := by
    have hr : Qa ℝ ∞ (fun z : C × (V × ℝ) => z.1.2.2 z.2.1 z.2.1) :=
      ((contDiff_fst.snd.snd).clm_apply hu).clm_apply hu
    exact ((hr.div_const 2).add (ha.pow 2)).neg.smul hbu
  exact (ContinuousLinearMap.prodₗᵢ ℝ).contDiff.comp (hleft.prodMk hright)
theorem w8q {ι : Type*} {n : ℕ}
    {coeff : ι → V → C} {z : ι → V → V × ℝ} {p : ι → V}
    (hcoeff : ∀ i, ContDiffAt ℝ ∞ (coeff i) (p i))
    (hz : ∀ i, ContDiffAt ℝ ∞ (z i) (p i))
    (hcj : akd n coeff p)
    (hzero : ∃ K : ℝ, ∀ i, ‖z i (p i)‖ ≤ K)
    (hEq : ∀ i, fderiv ℝ (z i) =ᶠ[𝓝 (p i)]
      (fun x => jRt (coeff i x, z i x))) :
    akd (n + 1) z p := by
  obtain ⟨Kz, hKz⟩ := hzero
  obtain ⟨Kc, hKc⟩ := hcj 0 (Nat.zero_le _)
  have hmap (i : ι) : (coeff i (p i), z i (p i)) ∈
      Metric.closedBall (0 : C × (V × ℝ)) (max Kc Kz) := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    apply max_le
    · have hc : ‖coeff i (p i)‖ ≤ Kc := by
        simpa only [norm_iteratedFDeriv_zero] using hKc i
      exact hc.trans (le_max_left _ _)
    · exact (hKz i).trans (le_max_right _ _)
  have hj : ∀ m ≤ n + 1, akd m z p := by
    intro m
    induction m with
    | zero =>
        intro _ r hr
        have : r = 0 := Nat.eq_zero_of_le_zero hr
        subst r
        exact ⟨Kz, fun i => by simpa only [norm_iteratedFDeriv_zero] using hKz i⟩
    | succ m ih =>
        intro hm
        have hzm := ih (by omega)
        have hpair := (hcj.b4F (show m ≤ n by omega)).prodMk hzm hcoeff hz
        have hder := hpair.pxz (fun i => (hcoeff i).prodMk (hz i))
          (isCompact_closedBall (0 : C × (V × ℝ)) (max Kc Kz))
          (fun _ _ => w8p.contDiffAt) hmap
        exact akd.c71 ⟨Kz, hKz⟩
          (hder.congr (fun i => (hEq i).symm))
  exact hj (n + 1) le_rfl
end
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.lN
noncomputable section
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "B" => V →L[ℝ] V →L[ℝ] ℝ
local instance afc9 : Qc B := inferInstance
local instance afda : NormedSpace ℝ B := inferInstance
private noncomputable def jRF (i j : Fin 3) : B :=
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j)
noncomputable def eUv {g : RiemannianMetric 3 V}
    (D : aO g) (x : V) : B :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    D.e4 x (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j) • jRF i j
theorem w9K {g : RiemannianMetric 3 V}
    (D : aO g) (x u v : V) :
    eUv D x u v = D.e4 x u v := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hexp (w : V) : (∑ i : Fin 3, w i • e i) = w := by
    simpa only [e, EuclideanSpace.basisFun_repr] using e.sum_repr w
  have h : M13.a9V D x u v =
      ∑ i : Fin 3, ∑ j : Fin 3, u i * (v j * M13.a9V D x (e i) (e j)) := by
    conv_lhs => rw [← hexp u, ← hexp v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← M13.cGF, h]
  simp only [eUv, sum_apply, smul_apply, jRF,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change D.e4 x (e i) (e j) * (u i * v j) =
    u i * (v j * D.e4 x (e i) (e j))
  ring
theorem w9L {g : RiemannianMetric 3 V}
    (D : aO g) (x : V) : ContDiffAt ℝ ∞ (eUv D) x := by
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (fmq D x (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j)).smul contDiffAt_const
theorem w9M
    {aa1 : ℕ → RiemannianMetric 3 V} {g : RiemannianMetric 3 V}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → V) (p : V) (r : ℕ)
    (nQ : ∀ m ≤ r + 2, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (eUv (aiq k)) (adQ k))
      atTop (𝓝 (iteratedFDeriv ℝ r (eUv D) p)) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let term {g' : RiemannianMetric 3 V} (D' : aO g') (i j : Fin 3) (x : V) :=
    D'.e4 x (e i) (e j) • jRF i j
  have hs {g' : RiemannianMetric 3 V} (D' : aO g') (i j : Fin 3) (x : V) :
      ContDiffAt ℝ ∞ (term D' i j) x :=
    (fmq D' x (e i) (e j)).smul contDiffAt_const
  have heq {g' : RiemannianMetric 3 V} (D' : aO g') (x : V) :
      iteratedFDeriv ℝ r (eUv D') x =
        ∑ i : Fin 3, ∑ j : Fin 3, iteratedFDeriv ℝ r (term D' i j) x := by
    have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
    change iteratedFDeriv ℝ r (fun y => ∑ i, ∑ j, term D' i j y) x = _
    rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
      (ContDiffAt.sum fun j _ => hs D' i j x).of_le hr)]
    apply Finset.sum_congr rfl
    intro i _
    exact iteratedFDeriv_fun_sum_apply (fun j _ => (hs D' i j x).of_le hr)
  simp_rw [heq]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  let L : ℝ →L[ℝ] B := (ContinuousLinearMap.id ℝ ℝ).smulRight (jRF i j)
  exact pxA r L
    (fmq D p (e i) (e j))
    (Eventually.of_forall fun k => fmq (aiq k) (adQ k) (e i) (e j))
    (lR7 aiq D adQ p (e i) (e j) r nQ)
end
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.agj
open lN.Uniqueness
theorem xdj
    (P : aov) {g₀ : k5}
    (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      let Q := (E.flow.connection (t k)).aF (x k)
      let G : RiemannianMetric 3 cZ :=
        M13.ado (E.flow.metric (t k)) Q (E.ahx (ht k) (x k))
      ∀ y ∈ G.ball (x k) R,
        |aCS G ‖y‖ / arC G ‖y‖| ≤ ε := by
  let Q k := (E.flow.connection (t k)).aF (x k)
  have hQ k : 0 < Q k := E.ahx (ht k) (x k)
  let G (k : ℕ) : RiemannianMetric 3 cZ :=
    M13.ado (E.flow.metric (t k)) (Q k) (hQ k)
  let D (k : ℕ) : aO (G k) :=
    M13.aol (E.flow.connection (t k)) (Q k) (hQ k)
  have heq k : ((G k).edist 0 (x k)).toReal =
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
  have cQ : 1 / (((G k).edist 0 (x k)).toReal - R) ≤ ε := by
    apply (div_le_iff₀ (sub_pos.mpr acH)).mpr
    have h := (div_lt_iff₀ hε).mp
      (show 1 / ε < ((G k).edist 0 (x k)).toReal - R by linarith)
    nlinarith only [h]
  change ∀ y ∈ (G k).ball (x k) R,
    |aCS (G k) ‖y‖ / arC (G k) ‖y‖| ≤ ε
  intro y hy
  have hb := lSM (D k)
    (b6S (E.apb (t k) (ht k)) (Q k) (hQ k))
    P (jRw (E.flow.connection (t k))
      (E.bk5 (t k) (ht k)) (Q k) (hQ k))
    (cCc (E.flow.metric (t k))
      (E.complete (t k) (ht k)) (Q k) (hQ k)) (x k) R acH hy
  rw [abs_of_nonneg hb.2.1]
  exact hb.2.2.trans cQ
end PoincareMT.agj
namespace PoincareMT.lN.aiF
open Uniqueness
theorem pzM
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (r ε : ℝ) (hε : 0 < ε) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ᶠ k in atTop,
      let Q := (afJ P E t x ht hR).scale (L.subsequence k)
      let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
      let G := M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
      let phi : L.limit.rS.carrier → cZ :=
        fun z => ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      ∀ z ∈ (L.limit.flow.metric 0).ball L.limit.base r,
        |aCS G ‖phi z‖ / arC G ‖phi z‖| ≤ ε := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have hsource := E.xdj P t x ht hd (2 * r) ε hε
  filter_upwards [L.ahP.tendsto_atTop.eventually hsource,
    pzJ P E t x ht hR L r] with k hk hball
  dsimp only
  intro z hz
  have hmem := hball ⟨z, hz, rfl⟩
  simp only [cCa] at hmem
  simpa only [cCa] using hk _ hmem
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
open Uniqueness
theorem pAl
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (r ε : ℝ) (hε : 0 < ε) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ᶠ k in atTop,
      let Q := (afJ P E t x ht hR).scale (L.subsequence k)
      let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
      let G : RiemannianMetric 3 cZ :=
        M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
      let D := M13.aol (E.flow.connection (t (L.subsequence k))) Q hQ
      let phi : L.limit.rS.carrier → cZ :=
        fun z => ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      ∀ z ∈ (L.limit.flow.metric 0).ball L.limit.base r,
        phi z ≠ 0 ∧ G.inner (phi z) (azz G (phi z))
          (azz G (phi z)) = 1 ∧
        ∀ w : cZ,
          G.inner (phi z) (D.connection (azz G) (phi z) w)
            (D.connection (azz G) (phi z) w) ≤
              ε ^ 2 * G.inner (phi z) w w := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have hsource := E.w8W
    P t x ht hd (2 * r) ε hε
  have hsub := L.ahP.tendsto_atTop.eventually hsource
  filter_upwards [hsub, pzJ P E t x ht hR L r]
    with k hk hball
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (afJ P E t x ht hR).aez (L.subsequence k)
  let G : RiemannianMetric 3 cZ :=
    M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
  let D := M13.aol (E.flow.connection (t (L.subsequence k))) Q hQ
  let phi : L.limit.rS.carrier → cZ :=
    fun z => ((L.embedding k).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  change ∀ z ∈ (L.limit.flow.metric 0).ball L.limit.base r,
    phi z ≠ 0 ∧ G.inner (phi z) (azz G (phi z))
      (azz G (phi z)) = 1 ∧
    ∀ w : cZ,
      G.inner (phi z) (D.connection (azz G) (phi z) w)
        (D.connection (azz G) (phi z) w) ≤ ε ^ 2 * G.inner (phi z) w w
  intro z hz
  have hmem := hball ⟨z, hz, rfl⟩
  simp only [cCa] at hmem
  simpa only [G, D, Q, M13.n2q, cCa]
    using hk (phi z) hmem
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
open fmd
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
private theorem lRq :
    Qa ℝ ∞ (deriv (deriv (avv g nY hcomplete))) :=
  (contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp (cbY g nY hcomplete)).2).2
private theorem px8 :
    Function.Odd (deriv (deriv (avv g nY hcomplete))) :=
  lQ9
    ((contDiff_infty_iff_deriv.mp
      (cbY g nY hcomplete)).2.differentiable (by simp))
    (pxG
      ((cbY g nY hcomplete).differentiable (by simp))
      (px9 g nY hcomplete))
noncomputable def cuW (s : ℝ) : ℝ :=
  2 * byQ (deriv (deriv (avv g nY hcomplete))) s /
    cB8 g nY hcomplete s
theorem jQ3 :
    Qa ℝ ∞ (cuW g nY hcomplete) :=
  (contDiff_const.mul (itw (lRq g nY hcomplete))).div
    (w3V g nY hcomplete)
    (fun s => (jQ4 g nY hcomplete s).ne')
theorem pya :
    Function.Even (cuW g nY hcomplete) := by
  intro s
  rw [cuW, cuW,
    itx (lRq g nY hcomplete)
      (px8 g nY hcomplete) s,
    pyb g nY hcomplete s]
theorem jQ5 {s : ℝ} (hs : 0 < s) :
    cuW g nY hcomplete s =
      2 * deriv (deriv (avv g nY hcomplete)) s /
        avv g nY hcomplete s := by
  let f := avv g nY hcomplete
  have hz : deriv (deriv f) 0 = 0 := by
    have hh := px8 g nY hcomplete 0
    rw [neg_zero] at hh
    linarith only [hh]
  have hn : s * byQ (deriv (deriv f)) s = deriv (deriv f) s := by
    rw [fWc (lRq g nY hcomplete), hz, sub_zero]
  apply (div_eq_div_iff (jQ4 g nY hcomplete s).ne'
    (cTg g nY hcomplete hs).ne').mpr
  change 2 * byQ (deriv (deriv f)) s * f s =
    2 * deriv (deriv f) s * cB8 g nY hcomplete s
  rw [← hn, show f s = s * cB8 g nY hcomplete s from
    (gGo g nY hcomplete s).symm]
  ring
theorem pyc {s : ℝ} (hs : 0 < s) :
    cuW g nY hcomplete s =
      -2 * (a0W g
        ((aAl g nY hcomplete).symm s) /
          ai8 g ((aAl g nY hcomplete).symm s)) := by
  rw [jQ5 g nY hcomplete hs,
    (fWe g nY hcomplete hs).deriv,
    gGl g
      (chC g nY hcomplete hs)]
  unfold avv
  ring
noncomputable def cJO (s : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..s, cuW g nY hcomplete a
theorem itJ (s : ℝ) :
    HasDerivAt (cJO g nY hcomplete)
      (cuW g nY hcomplete s) s := by
  have hc := (jQ3 g nY hcomplete).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
theorem w3W :
    Qa ℝ ∞ (cJO g nY hcomplete) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s =>
    (itJ g nY hcomplete s).differentiableAt, ?_⟩
  have hd : deriv (cJO g nY hcomplete) =
      cuW g nY hcomplete :=
    funext (fun s => (itJ g nY hcomplete s).deriv)
  rw [hd]
  exact jQ3 g nY hcomplete
theorem w3X : cJO g nY hcomplete 0 = 0 := by
  simp only [cJO, intervalIntegral.integral_same]
theorem w3Y :
    Function.Odd (cJO g nY hcomplete) := by
  intro s
  have h := intervalIntegral.integral_comp_neg
    (cuW g nY hcomplete) (a := (0 : ℝ)) (b := s)
  have he (a : ℝ) : cuW g nY hcomplete (-a) =
      cuW g nY hcomplete a :=
    pya g nY hcomplete a
  simp_rw [he] at h
  rw [neg_zero, intervalIntegral.integral_symm 0 (-s)] at h
  change cJO g nY hcomplete s =
    -cJO g nY hcomplete (-s) at h
  linarith only [h]
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY.aqa
theorem acon
    {X ι : Type} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X (Fin 3 → ℝ)} {R S₀ S₁ : Set X}
    (hI : alo e R) (hR : IsCompact R) (hconn : IsConnected R)
    (O : aqA X)
    (hS₀ : S₀ ⊆ frontier R) (hS₁ : S₁ ⊆ frontier R)
    (hdis : Disjoint S₀ S₁) (x₀ : S₀) (x₁ : S₁)
    (b8b : connectedComponentIn (frontier R) (x₀ : X) = S₀)
    (bY8 : connectedComponentIn (frontier R) (x₁ : X) = S₁)
    (b2m : Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₀.trans hI.1.closed.frontier_subset)) x₀))
    (b5E : Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₁.trans hI.1.closed.frontier_subset)) x₁))
    (k : Path
      ((ContinuousMap.inclusion (hS₀.trans hI.1.closed.frontier_subset)) x₀)
      ((ContinuousMap.inclusion (hS₁.trans hI.1.closed.frontier_subset)) x₁))
    (hcomm : (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₀.trans hI.1.closed.frontier_subset)) x₀).range.Commensurable
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath k.symm).toMonoidHom.comp
        (FundamentalGroup.map
          (ContinuousMap.inclusion (hS₁.trans hI.1.closed.frontier_subset)) x₁)).range))
    {p₀ p₁ : ℝ} [Fact (0 < p₀)] [Fact (0 < p₁)]
    (h₀ : (Qd p₀ × Qd p₀) ≃ₜ S₀)
    (h₁ : (Qd p₁ × Qd p₁) ≃ₜ S₁)
    (v₀ v₁ : ℝ × ℝ → X)
    (hv₀ : e5 e v₀ (aMN p₀))
    (hv₁ : e5 e v₁ (aMN p₁))
    (ndy : ∀ z : Square p₀, v₀ (z.1, z.2) = (h₀ (projection p₀ z) : X))
    (ndz : ∀ z : Square p₁, v₁ (z.1, z.2) = (h₁ (projection p₁ z) : X)) :
    ∃ H : (S₀ × unitInterval) ≃ₜ R,
      (∀ x, (H (x, ⟨0, by norm_num⟩) : X) = x) ∧
      range (fun x => (H (x, ⟨1, by norm_num⟩) : X)) = S₁ ∧
      (∀ x t, (H (x, t) : X) ∈ frontier R ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧
      ∃ (s : Finset R) (G : X → (s → ℝ × (Fin 3 → ℝ)))
        (HG : ((G '' S₀) ×ˢ Set.Icc (0 : ℝ) 1) ≃ₜ (G '' R)),
        Continuous G ∧
        (∀ i, k7 (G ∘ (e i).symm) (e i).target) ∧
        (∀ x ∈ R, ∀ y : X, G x = G y → x = y) ∧
        HG.f8 ∧ HG.symm.f8 ∧
        (∀ (x : S₀) (t : unitInterval),
          (HG ⟨(G x, t), ⟨mem_image_of_mem G x.property, t.property⟩⟩ :
            s → ℝ × (Fin 3 → ℝ)) = G (H (x, t))) ∧
        ∀ x ∈ R, ∃ (i : ι) (V : Set X)
          (b : (s → ℝ × (Fin 3 → ℝ)) →ᴬ[ℝ] (Fin 3 → ℝ)),
          IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (b ∘ G) (e i) V := by
  obtain ⟨s₀, s₁, K₀, K₁, F₀, F₁, H₀, H₁, M₀, M₁, g, q, r,
      hK₀, hK₁, hF₀, hF₁, gdT, e5k, e5j, dKo, hg, hr⟩ :=
    hI.1.aciX O hR hconn hS₀ hS₁ hdis
      x₀ x₁ b8b bY8 b2m k hcomm h₀ h₁ v₀ v₁ hv₀ hv₁ ndy ndz
  let W := Icc (-p₁) (2 * p₁) ×ˢ Icc (-p₁) (2 * p₁)
  have hW : IsCompact W := isCompact_Icc.prod isCompact_Icc
  obtain ⟨I, hI', a, b, _, ej2, acoo⟩ :=
    rzj (Fact.out : 0 < p₁)
      (hr false).1 (hr false).2.2.1 hW
  obtain ⟨J, hJ', c, d, hcd, ej3, acop⟩ :=
    rzj (Fact.out : 0 < p₁)
      (hr true).1 (hr true).2.2.1 hW
  letI := hI'
  letI := hJ'
  have himage (b : Bool) (z : ℝ × ℝ) :
      (h₁ ((z.1 : Qd p₁), (z.2 : Qd p₁)) : X) ∈
        (fun u => g b (dO.afx.endpoint true, u)) '' Metric.sphere (0 : Fin 2 → ℝ) 1 ↔
      ((z.1 : Qd p₁), (z.2 : Qd p₁)) ∈
        (fun t => (((r b t).1 : Qd p₁), ((r b t).2 : Qd p₁))) '' Icc (0 : ℝ) 1 := by
    rw [← (hr b).2.2.2]
    constructor
    · rintro ⟨t, ht, heq⟩
      exact ⟨t, ht, h₁.injective (Subtype.ext heq)⟩
    · rintro ⟨t, ht, heq⟩
      exact ⟨t, ht, congrArg (fun x => (h₁ x : X)) heq⟩
  exact acoq O hI hR hconn
    hS₀ hS₁ hdis x₀ x₁ b8b bY8
    M₀ H₀ F₀ hF₀ gdT h₀ e5j M₁ hK₁ H₁ F₁ hF₁ e5k h₁ dKo
    g q (fun b => (hg b).1) (fun b => (hg b).2.1) (fun b => (hg b).2.2.1)
    (fun b => (hg b).2.2.2.1) (fun b => (hg b).2.2.2.2.1)
    (fun b => (hg b).2.2.2.2.2) a b c d hcd ej2 ej3
    (fun z hz => (himage false z).trans (acoo z hz))
    (fun z hz => (himage true z).trans (acop z hz))
end PoincareMT.aY.aqa
end
