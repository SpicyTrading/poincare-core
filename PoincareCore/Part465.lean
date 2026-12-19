/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part464
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
namespace PoincareMT
theorem uII
    (N : ajz) {K : ℝ} (hK : N.aW9 K)
    (cQ : max K 0 * aAU N.metric < Real.pi)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V)
    (hUV : Disjoint U V) (hcover : U ∪ V = (frontier U)ᶜ)
    (cW : frontier U = frontier V) (hsub : closure U ⊆ ap4)
    {alpha beta : ℝ → d6} (ha : ContDiff ℝ ∞ alpha)
    (hb : ContDiff ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (aVI : N.metric.og alpha (Icc 0 A))
    (aVJ : N.metric.og beta (Icc 0 B))
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (aUs : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (aXb : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    (cZ6 : MapsTo alpha (Icc 0 A) (closure U))
    (cZ7 : MapsTo beta (Icc 0 B) (closure U))
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : HasFDerivAt phi L.toContinuousLinearMap (alpha 0)) (hzero : phi (alpha 0) = 0)
    (aij : ∀ᶠ z in 𝓝 (alpha 0),
      z ∈ closure U → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) :
    ∃ W Y : Set d6,
      IsOpen W ∧ IsOpen Y ∧ IsPathConnected W ∧ IsPathConnected Y ∧
      Bornology.IsBounded W ∧ ¬ Bornology.IsBounded Y ∧ Disjoint W Y ∧
      W ∪ Y = (frontier W)ᶜ ∧
      frontier W = alpha '' Icc 0 A ∪ beta '' Icc 0 B ∧ frontier Y = frontier W ∧
      IsCompact (closure W) ∧ W ⊆ U ∧ closure W ⊆ closure U ∧
      (N.metric.agT (alpha 0) (deriv alpha 0) (deriv beta 0) +
        N.metric.agT (alpha A) (-deriv alpha A) (-deriv beta B) ≤
          max K 0 * aAU N.metric) ∧
      (∃ (aSF : d6 → ℝ × ℝ)
          (L0 : d6 ≃L[ℝ] (ℝ × ℝ)),
        HasFDerivAt aSF L0.toContinuousLinearMap (alpha 0) ∧ aSF (alpha 0) = 0 ∧
        L0.symm (1, 0) = deriv alpha 0 ∧ L0.symm (0, 1) = deriv beta 0 ∧
        (∀ᶠ z in 𝓝 (alpha 0), z ∈ closure W ↔ 0 ≤ (aSF z).1 ∧ 0 ≤ (aSF z).2)) ∧
      ∃ (bLI : d6 → ℝ × ℝ)
        (L1 : d6 ≃L[ℝ] (ℝ × ℝ)),
        HasFDerivAt bLI L1.toContinuousLinearMap (alpha A) ∧ bLI (alpha A) = 0 ∧
        L1.symm (1, 0) = -deriv alpha A ∧ L1.symm (0, 1) = -deriv beta B ∧
        (∀ᶠ z in 𝓝 (alpha A), z ∈ closure W ↔ 0 ≤ (bLI z).1 ∧ 0 ≤ (bLI z).2) := by
  have hai := h8S N hK cQ hU hV hpV hbV hUV
    hcover cW hsub ha aVI aUs cZ6 L jw hzero aij
  have hbi := h8S N hK cQ hU hV hpV hbV hUV
    hcover cW hsub hb aVJ aXb cZ7 L
      (hbase.symm ▸ jw) (hbase.symm ▸ hzero) (hbase.symm ▸ aij)
  have bAl := uE3 N.metric ha hb
    hA hB aVI aVJ hbase nZ (aUs 0 ⟨le_rfl, hA.le⟩)
      (aXb 0 ⟨le_rfl, hB.le⟩) (cZ6.mono_left Ioo_subset_Icc_self)
      (cZ7.mono_left Ioo_subset_Icc_self) L jw hzero aij
  have bAk := uEZ N hK cQ
    hU hV hpV hbV hUV hcover cW hsub ha hb hA hB aVI aVJ hbase j6 nZ
      aUs aXb cZ6 cZ7 L jw hzero aij
  obtain ⟨W, Y, hW, hY, hpW, hpY, hbW, hbY, hWY, hcW, hfW, hfY,
      hkW, hWU, jxx, uIJ⟩ := uGd
    hU hV hpV hbV hUV hcover cW hA hB ha.continuous.continuousOn
      hb.continuous.continuousOn hai hbi hbase j6 nZ cZ6 cZ7
  have hconvex := uEP N ha hb hA hB hai hbi
    hbase j6 nZ aVI aVJ aUs aXb bAl bAk hW hY hWY hfW hfY
      uIJ hpY.isConnected.isPreconnected (jxx.trans hsub) hK cQ
  exact ⟨W, Y, hW, hY, hpW, hpY, hbW, hbY, hWY, hcW, hfW, hfY, hkW,
    hWU, jxx, hconvex⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
theorem uEH
    (N : ajz)
    {alpha beta : ℝ → d6} (ha : ContDiff ℝ ∞ alpha)
    (hb : ContDiff ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (ha0 : deriv alpha 0 ≠ 0)
    (bfC : ∀ p ∈ Ioo (0 : ℝ) A, deriv alpha p ≠ 0)
    (ow : N.metric.og beta (Icc 0 B))
    (hunit : ∀ p ∈ Icc 0 B,
      N.metric.inner (beta p) (deriv beta p) (deriv beta p) = 1)
    (horth : N.metric.inner (alpha 0) (deriv alpha 0) (deriv beta 0) = 0)
    (yP : LinearIndependent ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    {a b0 : ℝ} (hab : a ≤ b0)
    (bte : InjOn (r9 1) (Icc a b0))
    (agL : alpha '' Icc 0 A = r9 1 '' Icc a b0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (as2 : 0 < inner ℝ (alpha 0) (deriv beta 0))
    (hsub : closure U ⊆ ap4)
    {K delta r mu : ℝ} (hK : N.aW9 K)
    (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (p8 : b0 ≤ a + acA)
    (tO : aki N.metric 1 a b0 ≤ r) : False := by
  have hcompact : IsCompact (closure U) :=
    dQc.of_isClosed_subset isClosed_closure hsub
  have jG := uEK N
    ha hb hA hB hai hbi hbase j6 nZ ha0 bfC ow hunit horth yP hab
    bte agL hU hV hdisj hfU hfV hclosure aNL as2 hsub
  have j4 := gvg N hK hcompact hsub
  have abK : max K 0 * aAU N.metric ≤ max K 0 * mu :=
    mul_le_mul_of_nonneg_left aeW.le (le_max_right K 0)
  have lc0 := aqn a b0 hab p8 tO
  linarith only [jG, j4, abK, aed, lc0]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Matrix
namespace PoincareMT
theorem uEI
    (N : ajz)
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T : Bool → ℝ) {S speed : ℝ} (hg : ∀ e, ContDiff ℝ ∞ (gamma e))
    (hs : ContDiff ℝ ∞ sigma) (hT : ∀ e, 0 < T e) (hS : 0 < S) (oM : 0 < speed)
    (hinj : ∀ e, InjOn (gamma e) (Icc 0 (T e))) (hsi : InjOn sigma (Icc 0 S))
    (hstart : sigma 0 = gamma false 0) (j6 : sigma S = gamma true (T true))
    (hjoin : gamma false (T false) = gamma true 0)
    (hreg : deriv (gamma false) (T false) ≠ 0)
    (aks : deriv (gamma true) 0 = speed • deriv (gamma false) (T false))
    (hab : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 (T true),
      gamma false x = gamma true y → x = T false ∧ y = 0)
    (has : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 S,
      gamma false x = sigma y → x = 0 ∧ y = 0)
    (hbs : ∀ x ∈ Icc 0 (T true), ∀ y ∈ Icc 0 S,
      gamma true x = sigma y → x = T true ∧ y = S)
    (l7 : ∀ t ∈ Ioo 0 (T false), deriv (gamma false) t ≠ 0)
    (cfT : deriv (gamma false) 0 ≠ 0)
    (horth : N.metric.inner (gamma false 0) (deriv (gamma false) 0) (deriv sigma 0) = 0)
    (ow : N.metric.og (gamma true) (Icc 0 (T true)))
    (eND : N.metric.og sigma (Icc 0 S))
    (hunit : ∀ t ∈ Icc 0 (T true),
      N.metric.inner (gamma true t) (deriv (gamma true) t) (deriv (gamma true) t) = 1)
    (cry : ∀ t ∈ Icc 0 S, N.metric.inner (sigma t) (deriv sigma t) (deriv sigma t) = 1)
    (bAk : LinearIndependent ℝ
      (![-deriv (gamma true) (T true), -deriv sigma S] : Fin 2 → d6))
    {a b : ℝ} (aHQ : a ≤ b)
    (bte : InjOn (r9 1) (Icc a b))
    (agL : gamma false '' Icc 0 (T false) = r9 1 '' Icc a b)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (as2 : 0 < inner ℝ (gamma false 0) (deriv sigma 0))
    (hsub : closure U ⊆ ap4)
    {K delta r mu : ℝ} (hK : N.aW9 K)
    (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (p8 : b ≤ a + acA)
    (tO : aki N.metric 1 a b ≤ r) : False := by
  have hcompact : IsCompact (closure U) :=
    dQc.of_isClosed_subset isClosed_closure hsub
  have jG := uEJ N
    gamma sigma T hg hs hT hS oM hinj hsi hstart j6 hjoin hreg aks hab has hbs
    l7 cfT horth ow eND hunit cry bAk aHQ bte agL
    hU hV hUV cW hfV hclosure aNL as2 hsub
  have j4 := gvg N hK hcompact hsub
  have abK : max K 0 * aAU N.metric ≤ max K 0 * mu :=
    mul_le_mul_of_nonneg_left aeW.le (le_max_right K 0)
  have lc0 := aqn a b aHQ p8 tO
  linarith only [jG, j4, abK, aed, lc0]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem uIM
    (N : ajz) {K kappa R B : ℝ} (hK : N.aW9 K)
    (cQ : max K 0 * aAU N.metric < Real.pi)
    (aaS : 0 < kappa) (b0O : K ≤ kappa ^ 2) (tO : kappa * R < Real.pi)
    (hB : 0 < B) (hBR : B ≤ R)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V)
    (hUV : Disjoint U V) (hcover : U ∪ V = (frontier U)ᶜ)
    (cW : frontier U = frontier V) (hsub : closure U ⊆ ap4)
    {e : d6 → d6} {Omega : Set d6}
    (aoV : IsOpen Omega) (cz8 : (0 : d6) ∈ Omega)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e Omega)
    (fe8 : ContinuousOn e (closedBall 0 R))
    (d7 : ∀ u w : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 u)
        (mfderiv (𝓡 2) (𝓡 2) e 0 w) = inner ℝ u w)
    (ow : ∀ v ∈ Omega, N.metric.og (fun t : ℝ => e (t • v))
      {t : ℝ | t • v ∈ Omega})
    (ab8 : ∀ v ∈ Omega, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Omega)
    (an4 : ∀ v : d6, ‖v‖ ≤ R →
      (∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ closure U) → v ∈ Omega)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : HasFDerivAt phi L.toContinuousLinearMap (e 0)) (hzero : phi (e 0) = 0)
    (aij : ∀ᶠ z in 𝓝 (e 0), z ∈ closure U → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2)
    {theta : d6} (lX : ‖theta‖ = 1)
    (h99 : ∀ s ∈ Icc 0 B, e (s • theta) ∈ closure U)
    (hex : ∃ s ∈ Icc 0 B, ∃ v : d6,
      (‖v‖ ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ closure U) ∧
        e v = e (s • theta) ∧ v ≠ s • theta) :
    ∃ s ∈ Ioc 0 B, ∃ v : d6,
      v ∈ Omega ∧ v ≠ 0 ∧ ‖v‖ ≤ R ∧
      (∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ closure U) ∧
      e v = e (s • theta) ∧ v ≠ s • theta ∧
      InjOn (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 s,
        e (t • v) = e (u • theta) → (t = 0 ∧ u = 0) ∨ (t = 1 ∧ u = s)) ∧
      ∀ u ∈ Icc 0 B, ∀ w : d6,
        (‖w‖ ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • w) ∈ closure U) →
          e w = e (u • theta) → w ≠ u • theta → s ≤ u := by
  have iac (s : ℝ) (hs : s ∈ Icc 0 B) : ‖s • theta‖ ≤ R := by
    simpa only [norm_smul, Real.norm_of_nonneg hs.1, lX, mul_one] using hs.2.trans hBR
  have iaa (s : ℝ) (hs : s ∈ Icc 0 B) :
      ∀ t ∈ Icc (0 : ℝ) 1, e (t • s • theta) ∈ closure U := by
    intro t ht
    rw [smul_smul]
    exact h99 (t * s) ⟨mul_nonneg ht.1 hs.1,
      (mul_le_mul_of_nonneg_right ht.2 hs.1).trans (by simpa only [one_mul] using hs.2)⟩
  have hlocal : ∀ s ∈ Icc 0 B, ∃ W ∈ 𝓝 (s • theta), InjOn e W := by
    intro s hs
    have hv := an4 (s • theta) (iac s hs) (iaa s hs)
    obtain ⟨F, hvF, _, hF, _, _⟩ := uIZ N
      hK aaS b0O aoV cz8 he d7 ow ab8 hv
      ((mul_le_mul_of_nonneg_left (iac s hs) aaS.le).trans_lt tO)
      (fun t ht => hsub (iaa s hs t ht))
    exact ⟨F.source, F.open_source.mem_nhds hvF, by simpa only [hF] using F.injOn⟩
  have oHB (v : d6) (hvR : ‖v‖ ≤ R)
      (dmS : ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ closure U) (aZy : v ≠ 0) :
      InjOn (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) 1) :=
    oDl N hK cQ hU hV hpV hbV hUV hcover cW
      hsub aoV cz8 he d7 ow ab8 (an4 v hvR dmS) aZy
      dmS L jw hzero aij
  have bu2 : B • theta ≠ 0 := by
    intro hz
    have hn := congrArg norm hz
    simp only [norm_smul, Real.norm_of_nonneg hB.le, lX, mul_one, norm_zero] at hn
    exact hB.ne' hn
  have oHC := uAs e hB
    (oHB (B • theta) (iac B ⟨hB.le, le_rfl⟩)
      (iaa B ⟨hB.le, le_rfl⟩) bu2)
  obtain ⟨s, hs, v, hv, heq, hne, hmin⟩ :=
    uAO fe8 isClosed_closure lX hBR hlocal hex
  have aZy : v ≠ 0 := by
    intro hz
    have h0s := oHC ⟨le_rfl, hB.le⟩ hs
      (by simpa only [hz, zero_smul] using heq)
    exact hne (by simp only [hz, h0s.symm, zero_smul])
  have hi := oHB v hv.1 hv.2 aZy
  obtain ⟨agR, _, axW⟩ := uAP
    e hs hv.1 hv.2 heq hne hi oHC hmin
  exact ⟨s, ⟨agR, hs.2⟩, v, an4 v hv.1 hv.2, aZy, hv.1, hv.2,
    heq, hne, hi, axW, hmin⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem oEN
    (N : ajz)
    {base alpha beta : ℝ → d6} {D A B : ℝ}
    (hc : ContDiff ℝ ∞ base) (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hci : InjOn base (Icc 0 D)) (hai : InjOn alpha (Icc 0 A))
    (hbi : InjOn beta (Icc 0 B))
    (cHR : ∀ t ∈ Icc 0 D, deriv base t ≠ 0)
    (bqE : base 0 = alpha 0) (bqF : base D = beta 0)
    (nZ : alpha A = beta B)
    (aM6 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base s = alpha t → s = 0 ∧ t = 0)
    (aO8 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base s = beta t → s = D ∧ t = 0)
    (ao6 : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, alpha s = beta t → s = A ∧ t = B)
    (bvA : N.metric.inner (base 0) (deriv base 0) (deriv alpha 0) = 0)
    (ffu : N.metric.inner (base D) (deriv base D) (deriv beta 0) = 0)
    (eNJ : N.metric.og alpha (Icc 0 A))
    (iaY : N.metric.og beta (Icc 0 B))
    (ia1 : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (ffv : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    (dQk : LinearIndependent ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    {a b : ℝ} (aHQ : a ≤ b)
    (bte : InjOn (r9 1) (Icc a b))
    (agL : base '' Icc 0 D = r9 1 '' Icc a b)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V)
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (bvB : 0 < inner ℝ (base 0) (deriv alpha 0))
    (fMc : 0 < inner ℝ (base D) (deriv beta 0))
    (hsub : closure U ⊆ ap4)
    {K : ℝ} (hK : N.aW9 K)
    (aed : max K 0 * aAU N.metric +
      aMs N.metric N.connection 1 a b < Real.pi) :
    ∃ (phi : d6 → ℝ × ℝ)
      (L : d6 ≃L[ℝ] (ℝ × ℝ)),
      HasFDerivAt phi L.toContinuousLinearMap (alpha A) ∧ phi (alpha A) = 0 ∧
      L.symm (1, 0) = -deriv alpha A ∧ L.symm (0, 1) = -deriv beta B ∧
      (∀ᶠ z in 𝓝 (alpha A), z ∈ closure U ↔ 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) := by
  have bfC (t : ℝ) (ht : t ∈ Icc 0 A) : deriv alpha t ≠ 0 := by
    intro hz
    have hu := ia1 t ht
    simp only [hz, map_zero] at hu
    norm_num at hu
  have bi5 (t : ℝ) (ht : t ∈ Icc 0 B) : deriv beta t ≠ 0 := by
    intro hz
    have hu := ffv t ht
    simp only [hz, map_zero] at hu
    norm_num at hu
  have fe6 (p u v : d6) (hu : u ≠ 0) (hv : v ≠ 0)
      (ho : N.metric.inner p u v = 0) :
      LinearIndependent ℝ (![u, v] : Fin 2 → d6) := by
    rw [linearIndependent_fin2]
    refine ⟨hv, ?_⟩
    intro c he
    change c • v = u at he
    have hpos := N.metric.pos p v hv
    rw [← he, map_smul, smul_apply, smul_eq_mul] at ho
    have hc0 : c = 0 := (mul_eq_zero.mp ho).resolve_right hpos.ne'
    apply hu
    simpa only [hc0, zero_smul] using he.symm
  have daq := fe6 (base 0) (deriv base 0) (deriv alpha 0)
    (cHR 0 ⟨le_rfl, hD.le⟩) (bfC 0 ⟨le_rfl, hA.le⟩) bvA
  have dar := fe6 (base D) (-deriv base D) (deriv beta 0)
    (neg_ne_zero.mpr (cHR D ⟨hD.le, le_rfl⟩)) (bi5 0 ⟨le_rfl, hB.le⟩)
    (by rw [map_neg, neg_apply, ffu, neg_zero])
  have hcompact : IsCompact (closure U) :=
    dQc.of_isClosed_subset isClosed_closure hsub
  obtain ⟨R, v0, v1, vT, hv0, hv1, hvT⟩ := uNB
    hc ha hb hD hA hB hci hai hbi
    (fun t ht => cHR t (Ioo_subset_Icc_self ht))
    (fun t ht => bfC t (Ioo_subset_Icc_self ht))
    (fun t ht => bi5 t (Ioo_subset_Icc_self ht)) bqE bqF nZ
    aM6 aO8 ao6 daq dar dQk hU hV hUV cW hfV hcompact
  have hangle := uNC N R hc ha hb
    hD hA hB hci hai hbi (fun t ht => cHR t (Ioo_subset_Icc_self ht))
    bqE bqF nZ aM6 aO8 ao6
    (cHR 0 ⟨le_rfl, hD.le⟩) (cHR D ⟨hD.le, le_rfl⟩) bvA ffu
    eNJ iaY ia1 ffv aHQ bte agL hU hV hUV cW hfV
    hclosure aNL bvB fMc hsub v0 v1 vT hv0 hv1 hvT
  have acn := gvg N hK hcompact hsub
  have cQ : avo N.metric R.coordinates R.basis vT.1 <
      Real.pi := by linarith only [hangle, acn, aed]
  exact uND R N.metric hc ha hb hA hB
    hai hbi nZ aM6 dQk hU hV hUV cW hfV vT hvT cQ
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
  {P : oY.ac5 F circumference}
  {Q : oY.ac5 P.flow auxiliary} {time : ℝ}
  {ad9 agM : ℝ → P.charts.Point}
  {A : agw (P.flow.metric time) ad9 agM} {r epsilon : ℝ}
theorem uw1
    (S : cz4 P Q time ad9 agM A r epsilon) :
    ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) 2 S.separated.minimum.map
      {p : aW | p 1 ∈ Icc (0 : ℝ) 1} := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  apply uya S.separated.minimum.map
    S.separated.modulus_pos.ne' S.separated.clj
  intro x upper
  cases upper
  · exact oB6 S.separated.minimum S.separated.modulus_pos
      x false (la5 S) S.separated.gu3
      S.separated.clj S.separated.conformal
      (fun p hp => (S.separated.gu4 p hp).2.2)
      S.a9X S.h8x S.separated.jwp
      S.separated.minimum.bFl
  · exact oB6 S.separated.minimum S.separated.modulus_pos
      x true (la5 S) S.separated.gu3
      S.separated.clj S.separated.conformal
      (fun p hp => (S.separated.gu4 p hp).2.2)
      S.eNi S.jwk S.separated.la6
      S.separated.minimum.bLx
end PoincareMT.M64.aES
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem v5Z
    (P : aJL.{u}) :
    lCc.{u} := by
  exact ⟨lCn P, v50 P⟩
theorem v51
    (P : aXn.{u}) :
    c1V.{u} := by
  exact v52 P (v53 P)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter PoincareMT.adN PoincareMT.aaI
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
  (D : bL7 H T A1 hA1 phi G q a)
theorem oUs (k : ℕ) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (D.cmh k) D.aUA := by
  let := D.bje.isOpenEmbedding_subtypeVal.singletonChartedSpace
  exact caY (fun _ : Unit => D.aUA)
    (fun _ => D.bje) (D.oUt k).contMDiff
set_option maxHeartbeats 1000000 in
theorem vlI (k : ℕ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ D.aUA) :
    (mfderiv (𝓡 3) (𝓡 3) (D.cmh k) x).IsInvertible := by
  have heq : D.cmh k =ᶠ[𝓝 x] D.parametrization k :=
    Filter.mem_of_superset (D.bje.mem_nhds hx) (D.oUu k)
  rw [heq.mfderiv_eq]
  exact D.idH k (D.dRE hx)
variable {D}
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1800000 in
theorem fhx.fNP (L : fhx D)
    (t : ℝ) (ht : t ∈ Icc (-(a / 8)) 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ D.aUA) :
    Tendsto (fun k => aax
      (((D.bhu (L.subsequence k)).metric t).c7
        (D.cmh (L.subsequence k))) x) atTop
      (𝓝 (aax (fun y => L.coefficients (t, y)) x)) := by
  have hJ : UniqueDiffOn ℝ (Icc (-(a / 8)) 0) :=
    uniqueDiffOn_Icc (by linarith [D.iO])
  have hs (k : ℕ) : ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
        ((D.bhu k).metric z.1).c7 (D.cmh k) z.2)
      (Icc (-(a / 8)) 0 ×ˢ D.aUA) :=
    (D.bhu k).smooth.c0S
      D.bje (D.oUs k)
  apply llo (K := {x}) _ (mem_singleton x)
  intro m _
  have hsub : {(t, x)} ⊆ Icc (-(a / 8)) 0 ×ˢ D.aUA :=
    singleton_subset_iff.mpr ⟨ht, hx⟩
  have h := (L.aX1 m {(t, x)} isCompact_singleton hsub).bPq
    hJ D.bje hsub (Eventually.of_forall fun k => hs (L.subsequence k))
    L.dnu (by exact_mod_cast (show (m : ℕ∞) ≤ ⊤ from le_top))
  apply (h.comp (fun y => (t, y))).mono
  intro y hy
  rcases mem_singleton_iff.mp hy with rfl
  exact mem_singleton (t, y)
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2400000 in
theorem fhx.jA5 (L : fhx D) :
    letI := D.bje.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := D.bje.isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ t ∈ Icc (-(a / 8)) 0, ∀ (x : D.aUA) (v w y z : EuclideanSpace ℝ (Fin 3)),
      Tendsto (fun k => ((D.bhu (L.subsequence k)).connection t).jW
        (D.cmh (L.subsequence k) x)
        (mfderiv (𝓡 3) (𝓡 3) (D.cmh (L.subsequence k)) x v)
        (mfderiv (𝓡 3) (𝓡 3) (D.cmh (L.subsequence k)) x w)
        (mfderiv (𝓡 3) (𝓡 3) (D.cmh (L.subsequence k)) x y)
        (mfderiv (𝓡 3) (𝓡 3) (D.cmh (L.subsequence k)) x z)) atTop
        (𝓝 ((L.flow.connection t).jW x v w y z)) := by
  let := D.bje.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := D.bje.isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro t ht x v w y z
  let c := extChartAt (𝓡 3) x
  have hc : c.target = D.aUA :=
    fNQ (fun _ : Unit => D.aUA)
      (fun _ => D.bje) () x
  have hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c.symm D.aUA := by
    exact (contMDiffOn_extChartAt_symm x).mono (fun _ hp => hc.symm ▸ hp)
  have hi (p) (hp : p ∈ D.aUA) :
      (mfderiv (𝓡 3) (𝓡 3) c.symm p).IsInvertible := by
    have hp' : p ∈ c.target := hc.symm ▸ hp
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hp'
  have iJ : (L.flow.metric t).c7 c.symm =ᶠ[𝓝 (x.val)]
      (fun p => L.coefficients (t, p)) := by
    filter_upwards [D.bje.mem_nhds x.property] with p hp
    rw [RiemannianMetric.dx3 D.aUA
      D.bje (L.flow.metric t) x ⟨p, hp⟩]
    ext u v
    exact L.dnv t ht ⟨p, hp⟩ u v
  have hj := L.fNP t ht x.property
  have hconv := oPa
    (fun k => (D.bhu (L.subsequence k)).connection t) (L.flow.connection t)
    D.bje x.property
    (fun k => D.oUs (L.subsequence k))
    (fun k _ hp => D.vlI (L.subsequence k) hp) hs hi
    (by simpa only [aax, iJ.self_of_nhds] using hj.fst_nhds)
    (by simpa only [aax, iJ.fderiv_eq] using hj.snd_nhds.fst_nhds)
    (by simpa only [aax, iJ.fderiv.fderiv_eq]
      using hj.snd_nhds.snd_nhds) v w y z
  have hd := mfderivWithin_range_extChartAt_symm (I := 𝓡 3) (x := x)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  change mfderiv (𝓡 3) (𝓡 3) c.symm (x.val) = ContinuousLinearMap.id ℝ _ at hd
  have hx : c.symm x.val = x := (extChartAt (𝓡 3) x).left_inv (mem_extChartAt_source x)
  have hvalue : (L.flow.connection t).jW (c.symm x.val)
      (mfderiv (𝓡 3) (𝓡 3) c.symm x.val v) (mfderiv (𝓡 3) (𝓡 3) c.symm x.val w)
      (mfderiv (𝓡 3) (𝓡 3) c.symm x.val y) (mfderiv (𝓡 3) (𝓡 3) c.symm x.val z) =
      (L.flow.connection t).jW x v w y z := by
    rw [hd]
    change (L.flow.connection t).jW (c.symm x.val) v w y z = _
    exact congrArg (fun p : D.aUA => (L.flow.connection t).jW p
      (show EuclideanSpace ℝ (Fin 3) from v) w y z) hx
  simpa only [hvalue] using hconv
end PoincareMT.nF.adv.bL7
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 3200000 in
theorem vl5
    {epsilon C A : ℝ}
    {E : ∀ n : ℕ, amR.{u} epsilon C A
      ((n : ℝ) + 1) ((n : ℝ) + 1)}
    (H : adv E) (W : baH H)
    (G : asG
      (fun k => H.apK W.iG W.radius (W.ac2 k))
      (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))) :
    letI := G.f9.topologicalSpace
    ∀ (q : G.f9.carrier) (sigma : ℕ → ℕ), StrictMono sigma →
      ∀ (N : ∀ k, d9
        ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.metric
          (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time)),
        (∀ k, (N k).epsilon = epsilon) →
        (∀ k, (N k).center = (G.embedding (sigma k) q).val.val) →
        ∀ aSa : ℝ, 0 < aSa →
          (∀ᶠ k in atTop, aSa ≤ Real.sqrt
            ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.scalar
              ⟨(E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time,
                (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).basepoint⟩) *
                  (N k).scale) →
          (∀ᶠ k in atTop, {x | x ∈ (N k).carrier ∧
              |((N k).dD x).2| ≤ 3 * epsilon⁻¹ / 4} ⊆
            (Subtype.val : (W.iG (W.ac2 (G.subsequence (sigma k)))).aeb →
              ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.slice
                (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time).carrier) ''
              (H.aJJ W.iG W.radius (W.ac2 (G.subsequence (sigma k))) :
                Set (W.iG (W.ac2 (G.subsequence (sigma k)))).aeb)) →
          ∃ j : ℕ, ∀ᶠ k in atTop, j ≤ sigma k ∧ ∀ x ∈ (N k).carrier,
            |((N k).dD x).2| ≤ 2 * epsilon⁻¹ / 3 →
              x ∈ (fun y => (G.embedding (sigma k) y).val.val) '' G.exhaustion j := by
  let := G.f9.topologicalSpace
  intro q sigma oO N oQ hcenter aSa bhb hfloor abC
  obtain ⟨j, hjq⟩ : ∃ j, q ∈ G.exhaustion j := by
    have hq : q ∈ ⋃ j, G.exhaustion j := by rw [G.aR6]; exact mem_univ _
    exact mem_iUnion.mp hq
  obtain ⟨rho, jD, agz⟩ := G.oPF j
  have aYS : 0 < epsilon := oQ 0 ▸ (N 0).epsilon_pos
  let delta := min rho (aSa * epsilon⁻¹ / 200)
  have hdelta : 0 < delta := lt_min jD (by positivity)
  obtain ⟨ell, aR7⟩ := G.gxK delta hdelta
  refine ⟨ell, ?_⟩
  filter_upwards [oO.tendsto_atTop.eventually agz,
    oO.tendsto_atTop.eventually aR7, hfloor, abC] with k ePd bqR lpY oUB
  let nu := W.ac2 (G.subsequence (sigma k))
  have lqb : {x | x ∈ (N k).carrier ∧
        |((N k).dD x).2| ≤ 3 * (N k).epsilon⁻¹ / 4} ⊆
      (Subtype.val : (W.iG nu).aeb →
        ((E (nu + H.shift)).flow.slice (E (nu + H.shift)).time).carrier) ''
          (H.aJJ W.iG W.radius nu : Set (W.iG nu).aeb) := by
    simpa only [oQ k] using oUB
  have cfr : G.embedding (sigma k) q ∈ aYY
      (H.apK W.iG W.radius nu)
      (H.aAk W.iG W.radius W.radius_pos nu) delta :=
    gxL _ _ (min_le_left _ _)
      (ePd ⟨q, subset_closure hjq, rfl⟩)
  refine ⟨bqR.1, ?_⟩
  intro x hx ju
  have aGy : |((N k).dD x).2| ≤ 3 * epsilon⁻¹ / 4 := by
    nlinarith only [ju, inv_pos.mpr aYS]
  obtain ⟨y, hy, hxy⟩ := oUB ⟨hx, aGy⟩
  have l7 := H.vl6 W.iG W.radius W.radius_pos nu
    (N k) aSa bhb lpY lqb (G.embedding (sigma k) q) (hcenter k)
    (by simpa only [oQ k] using min_le_right rho (aSa * epsilon⁻¹ / 200)) cfr
    ⟨y, hy⟩ (by simpa only [hxy] using hx)
    (by simpa only [hxy, oQ k] using ju)
  obtain ⟨z, hz, hzy⟩ := bqR.2 l7
  refine ⟨z, hz, ?_⟩
  exact (congrArg (fun v : H.aJJ W.iG W.radius nu => v.val.val)
    hzy).trans hxy
set_option maxHeartbeats 3200000 in
theorem oUw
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
          ∀ (D0 : aO G.adP) (q : G.f9.carrier)
            (L : d9 G.adP), L.center = G.base →
            ∀ (sigma : ℕ → ℕ), StrictMono sigma →
            ∀ (f : ℕ → aZ → ℝ),
              (∀ k, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f k)) →
              (∀ k z, |f k z| < epsilon⁻¹ / 32) →
              (∀ k, (H.aD8 W.iG W.radius W.radius_pos
                W.ac2 G (sigma k)) '' L.lK =
                  range (fun z =>
                    ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
                      (z, f k z))) →
              (∀ᶠ k in atTop, (G.embedding (sigma k) q).val.val ∉
                ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                  (f k)) →
              ∃ J : ∀ k, zS
                (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow
                (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time epsilon,
                (∀ k, (J k).center = (G.embedding (sigma k) q).val.val) ∧
                0 < (D0.aF q)⁻¹ ∧
                Tendsto (fun k =>
                  (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.scalar
                    ⟨(E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time,
                      (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).basepoint⟩ *
                        (J k).scale ^ 2) atTop (𝓝 (D0.aF q)⁻¹) ∧
                ∃ j : ℕ, ∀ᶠ k in atTop, j ≤ sigma k ∧ ∀ x ∈ (J k).carrier,
                  |((J k).dD x).2| ≤ 2 * epsilon⁻¹ / 3 →
                    x ∈ (fun y => (G.embedding (sigma k) y).val.val) '' G.exhaustion j := by
  obtain ⟨oB, hpos, cQ, ads⟩ :=
    oT7 P
  refine ⟨oB, hpos, cQ, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q L hL sigma oO f hf hbound bdH kH
  obtain ⟨J, hcenter, ha, hconv, eta, jh, _hetaR, aby⟩ :=
    ads H W hepsilon G D0 q L hL sigma oO f hf hbound bdH kH
  have kF : epsilon < 1 / 2 := (hepsilon.trans cQ).trans_lt (by norm_num)
  let N := fun k => bPt (J k) kF
  let a := (D0.aF q)⁻¹
  let aSa := Real.sqrt (a / 2)
  have bhb : 0 < aSa := Real.sqrt_pos.mpr (half_pos ha)
  have hfloor : ∀ᶠ k in atTop, aSa ≤ Real.sqrt
      ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.scalar
        ⟨(E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time,
          (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).basepoint⟩) *
            (N k).scale := by
    filter_upwards [hconv.eventually
      (eventually_ge_nhds (show a / 2 < a from half_lt_self ha))] with k hk
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) (J k).iO.le, ?_⟩
    rw [mul_pow, Real.sq_sqrt (H.aez _).le]
    exact hk
  have abC : ∀ᶠ k in atTop, {x | x ∈ (N k).carrier ∧
        |((N k).dD x).2| ≤ 3 * epsilon⁻¹ / 4} ⊆
      (Subtype.val : (W.iG (W.ac2 (G.subsequence (sigma k)))).aeb →
        ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.slice
          (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time).carrier) ''
        (H.aJJ W.iG W.radius (W.ac2 (G.subsequence (sigma k))) :
          Set (W.iG (W.ac2 (G.subsequence (sigma k)))).aeb) := by
    filter_upwards [aby] with k hk
    intro x hx
    obtain ⟨hxT, hdist⟩ := hk x hx.1 hx.2
    refine ⟨⟨x, hxT⟩, ?_, rfl⟩
    change (H.aAj W.iG _).edist (H.aGj W.iG _) ⟨x, hxT⟩ <
      ENNReal.ofReal W.radius
    have hfinite := H.ePX W.iG
      (W.ac2 (G.subsequence (sigma k))) (H.aGj W.iG _) ⟨x, hxT⟩
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff W.radius_pos).mpr (by linarith)
  obtain ⟨j, w7⟩ := H.vl5 W G q sigma oO N
    (fun _ => rfl) hcenter aSa bhb hfloor abC
  exact ⟨J, hcenter, ha, hconv, j, w7⟩
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 2400000 in
theorem vmj :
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
              L.carrier ⊆ G.exhaustion j ∧
              ∀ᶠ k in atTop, j ≤ k ∧ ∃ f : aZ → ℝ,
                ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
                (∀ p, |f p| < epsilon⁻¹ / 32) ∧
                (H.aD8 W.iG W.radius W.radius_pos
                  W.ac2 G k) '' L.lK =
                    range (fun p : aZ =>
                      ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.cO
                        (p, f p)) := by
  obtain ⟨bSK, hPpos, ck9, aSc⟩ :=
    vmd.{u}
  obtain ⟨baE, bbN, _, r7⟩ := vmk.{u}
  refine ⟨min bSK (baE / 2), lt_min hPpos (half_pos bbN),
    (min_le_left _ _).trans ck9, ?_⟩
  intro epsilon C A E H hepsilon W G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀
  obtain ⟨j, L, gyP, cIt, gyQ, lqc, ctX, htail⟩ :=
    aSc H (hepsilon.trans (min_le_left _ _)) W G D₀
  have aYS : 0 < epsilon := by linarith [L.epsilon_pos]
  have cQ : 2 * epsilon ≤ baE := by
    linarith [hepsilon.trans (min_le_right _ _)]
  refine ⟨j, L, gyP, cIt, gyQ, lqc, ctX, ?_⟩
  filter_upwards [htail] with k hk
  obtain ⟨hjk, N, bFc, hcenter, jg, _, _, aaW, _⟩ := hk
  let N₀ := ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2
  have oUD : N₀.epsilon = epsilon :=
    (W.iG (W.ac2 (G.subsequence k))).dBY.1
  obtain ⟨f, hf, ju, himage⟩ := r7 _ _ N₀.connection N₀ N
    (by rw [oUD]; linarith) (by rw [bFc]; exact cQ) hcenter jg
  refine ⟨hjk, f, hf, ?_, aaW.symm.trans himage⟩
  intro p
  simpa only [oUD] using ju p
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 1200000 in
theorem vkI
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
          ∀ (_D0 : aO G.adP) (q : G.f9.carrier)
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
              (∀ᶠ k in atTop, (G.embedding (sigma k) q).val.val ∉
                ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                  (f k)) →
              ∃ ell : ℕ, ∀ᶠ k in atTop, ell ≤ sigma k ∧ j ≤ sigma k ∧
                ∃ a ∈ L.lK,
                  ∃ gamma : ℝ → H.aJJ W.iG W.radius
                    (W.ac2 (G.subsequence (sigma k))),
                    gamma 0 = G.embedding (sigma k) a ∧
                    gamma 1 = G.embedding (sigma k) q ∧
                    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc (0 : ℝ) 1) ∧
                    MapsTo gamma (Icc (0 : ℝ) 1)
                      (G.embedding (sigma k) '' G.exhaustion ell) ∧
                    (H.apK W.iG W.radius
                      (W.ac2 (G.subsequence (sigma k)))).pathELength gamma 0 1 <
                        ENNReal.ofReal W.radius := by
  classical
  have hA := oT7.{u} P
  let bL6 := hA.choose
  have agt : 0 < bL6 := hA.choose_spec.1
  have jkt := hA.choose_spec.2.1
  have lpS := vkS.{u} P
  let bPd := lpS.choose
  have am1 : 0 < bPd := lpS.choose_spec.1
  refine ⟨min bL6 bPd, lt_min agt am1,
    (min_le_left _ _).trans jkt, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q L j cIt ctX sigma oO f hf hbound bdH kH
  have hJ := hA.choose_spec.2.2 H W (hepsilon.trans (min_le_left _ _))
    G D0 q L cIt sigma oO f hf hbound bdH kH
  let J := hJ.choose
  have hcenter := hJ.choose_spec.1
  have jDd := hJ.choose_spec.2.2.2
  let eta := jDd.choose
  have jh : 0 < eta := jDd.choose_spec.1
  have d8w : eta < W.radius := jDd.choose_spec.2.1
  have aby := jDd.choose_spec.2.2
  let r := W.radius - eta / 2
  have hr : 0 < r := by dsimp [r]; linarith only [d8w, jh]
  have hrR : r < W.radius := by dsimp [r]; linarith only [jh]
  have bau := W.cHP r hrR
  let B0 := bau.choose
  have hB0 := bau.choose_spec
  let B := max B0 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ifW := lpS.choose_spec.2.2 H W.iG
    (hepsilon.trans (min_le_right _ _)) W.radius r B hr hrR hB
  let delta := ifW.choose
  have hdelta : 0 < delta := ifW.choose_spec.1
  have hreg := ifW.choose_spec.2
  have oT8 := G.u9k j delta hdelta
  let ell := oT8.choose
  have w7 := oT8.choose_spec
  let nu := fun k => W.ac2 (G.subsequence (sigma k))
  have hnu : StrictMono nu := W.eP1.comp
    (G.ahP.comp oO)
  have oQ : 0 < epsilon := (W.iG 0).aaX ▸ (W.iG 0).iG.epsilon_pos
  have kF : epsilon < 1 / 2 :=
    ((hepsilon.trans (min_le_left _ _)).trans jkt).trans_lt (by norm_num)
  have htail := aby.and (kH.and
    ((hnu.tendsto_atTop.eventually hB0).and
      ((hnu.tendsto_atTop.eventually hreg).and
        ((oO.tendsto_atTop.eventually w7).and
          (oO.tendsto_atTop.eventually (eventually_ge_atTop j))))))
  refine ⟨ell, htail.mono ?_⟩
  intro k hk
  have vkT := hk.1
  have fOX := hk.2.1
  have hkB := hk.2.2.1
  have vkU := hk.2.2.2.1
  have b5e := hk.2.2.2.2.1
  have hkj := hk.2.2.2.2.2
  let gk := H.apK W.iG W.radius (nu k)
  let : Bundle.RiemannianBundle
      (TangentSpace (𝓡 3) : H.aJJ W.iG W.radius (nu k) → Type _) :=
    ⟨gk.toRiemannianMetric⟩
  let N := bPt (J k) kF
  have hzero : (N.dD N.center).2 = 0 :=
    (N.bqW
      (N.abQ N.aay)).mp N.aay
  have oT9 := vkT N.center
    (N.abQ N.aay)
    (by change |(N.dD N.center).2| ≤ 3 * epsilon⁻¹ / 4
        rw [hzero, abs_zero]
        positivity)
  have cOc := oT9.choose_spec
  have c7b : ((H.aAj W.iG (nu k)).edist
      (H.aGj W.iG (nu k)) (G.embedding (sigma k) q).val).toReal <
        W.radius - eta := by
    have heq : (⟨N.center, oT9.choose⟩ : (W.iG (nu k)).aeb) =
        (G.embedding (sigma k) q).val := Subtype.ext (hcenter k)
    rw [heq] at cOc
    exact cOc
  have b8Q : gk.edist (H.aAk W.iG W.radius W.radius_pos (nu k))
      (G.embedding (sigma k) q) < ENNReal.ofReal r := by
    rw [H.vj3 W.iG W.radius W.radius_pos]
    rw [← ENNReal.ofReal_toReal (H.ePX W.iG (nu k) _ _)]
    apply (ENNReal.ofReal_lt_ofReal_iff hr).mpr
    dsimp only [r]
    linarith only [c7b, jh]
  have tO := Manifold.exists_lt_of_riemannianEDist_lt b8Q
  let gamma := tO.choose
  have h0 : gamma 0 = H.aAk W.iG W.radius W.radius_pos (nu k) :=
    tO.choose_spec.1
  have h1 : gamma 1 = G.embedding (sigma k) q := tO.choose_spec.2.1
  have kN := tO.choose_spec.2.2.1
  have uj := tO.choose_spec.2.2.2
  have hball : MapsTo gamma (Icc (0 : ℝ) 1)
      (gk.ball (H.aAk W.iG W.radius W.radius_pos (nu k)) r) := by
    have hh : MapsTo gamma (Icc (0 : ℝ) 1) (gk.ball (gamma 0) r) :=
      gk.eKs kN uj
    rwa [h0] at hh
  have hrad (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (gamma t).val ∈ (H.aAj W.iG (nu k)).ball (H.aGj W.iG (nu k)) r := by
    have hh := hball ht
    rw [H.oTV W.iG W.radius W.radius_pos (nu k) hrR.le] at hh
    exact hh
  let raw : ℝ → ((E (nu k + H.shift)).flow.slice (E (nu k + H.shift)).time).carrier :=
    fun t => (gamma t).val.val
  have z8 : ContinuousOn raw (Icc (0 : ℝ) 1) :=
    continuous_subtype_val.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn kN.continuousOn)
  have vkV : raw 0 ∈ range (fun z =>
      ((W.iG (nu k)).list.node 0).2.cO (z, f k z)) := by
    rw [← bdH k]
    refine ⟨G.base, cIt ▸ L.aay, ?_⟩
    change (G.embedding (sigma k) G.base).val.val = (gamma 0).val.val
    exact congrArg
      (fun x : H.aJJ W.iG W.radius (nu k) => x.val.val)
      ((G.ay7 (sigma k)).trans h0.symm)
  have hfinal :=
    (W.iG (nu k)).vkW (f k) (hf k).continuous (hbound k)
      zero_le_one z8 (fun v _ => (gamma v).val.property) vkV
      (by simpa only [raw, h1] using fOX)
  let t := hfinal.choose
  have ht := hfinal.choose_spec.1
  have jDe := hfinal.choose_spec.2.1
  have aw7 := hfinal.choose_spec.2.2
  have hstart : raw t ∈
      (H.aD8 W.iG W.radius W.radius_pos
        W.ac2 G (sigma k)) '' L.lK := by
    rwa [bdH k]
  let a := hstart.choose
  have ha := hstart.choose_spec.1
  have vkX := hstart.choose_spec.2
  have bgS : gamma t = G.embedding (sigma k) a :=
    Subtype.ext (Subtype.ext vkX.symm)
  have hsub : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht.1 le_rfl
  have vkY : MapsTo gamma (Icc t 1) (baB gk delta) := by
    intro v hv
    apply vkU (f k) (hf k).continuous (hbound k) (gamma v) (hrad v (hsub hv))
    · have hh := hkB (gamma v).val (ENNReal.toReal_lt_of_lt_ofReal (hrad v (hsub hv)))
      change (H.bCP W.iG (nu k)).aF (gamma v).val ≤ B0 at hh
      rw [H.etH] at hh
      exact hh.trans (le_max_left _ _)
    · exact aw7 hv
  have a1K : MapsTo gamma (Icc t 1)
      (G.embedding (sigma k) '' G.exhaustion ell) :=
    b5e.2 gamma t 1 ht.2 (kN.continuousOn.mono hsub) vkY
      ⟨a, ctX (L.abQ ha), bgS.symm⟩
  have hunit := d8p gk ht.2 (kN.mono hsub) a1K
  let beta := hunit.choose
  have hb0 := hunit.choose_spec.1
  have hb1 := hunit.choose_spec.2.1
  have aam := hunit.choose_spec.2.2.1
  have vkZ := hunit.choose_spec.2.2.2.1
  have vk0 := hunit.choose_spec.2.2.2.2
  refine ⟨b5e.1, hkj, a, ha, beta, hb0.trans bgS, hb1.trans h1,
    aam, vkZ, ?_⟩
  rw [vk0]
  exact ((Manifold.pathELength_mono ht.1 le_rfl).trans_lt uj).trans_le
    (ENNReal.ofReal_le_ofReal hrR.le)
end PoincareMT.nF.adv
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.agj
open lN.Uniqueness
theorem xbp
    (P : aov) {g₀ : k5}
    (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hs : Tendsto (fun k => acJ (E.flow.metric (t k)) ‖x k‖ *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop) :
    Tendsto (fun k => aCS (E.flow.metric (t k)) ‖x k‖) atTop (𝓝 0) := by
  obtain ⟨B, H, _hB, _hH, hbound⟩ := E.xbq P
  let s (k : ℕ) := acJ (E.flow.metric (t k)) ‖x k‖ *
    Real.sqrt ((E.flow.connection (t k)).aF (x k))
  have agR : ∀ᶠ k in atTop, 0 < s k := hs.eventually (eventually_gt_atTop 0)
  have aF3 : ∀ᶠ k in atTop, x k ≠ 0 := by
    filter_upwards [agR] with k hk
    intro heq
    have hfalse := hk
    simp only [s, heq, norm_zero, aXq, zero_mul, lt_self_iff_false] at hfalse
  have hnonneg : ∀ᶠ k in atTop, 0 ≤ aCS (E.flow.metric (t k)) ‖x k‖ := by
    filter_upwards [aF3] with k hk
    exact ebQ (E.flow.connection (t k)) (E.apb (t k) (ht k))
      (E.bk5 (t k) (ht k)) (E.complete (t k) (ht k)) (norm_pos_iff.mpr hk)
  have j4 : ∀ᶠ k in atTop,
      aCS (E.flow.metric (t k)) ‖x k‖ ≤ B / s k := by
    filter_upwards [aF3, agR, hR.eventually (eventually_ge_atTop H)] with k hk hsk hRk
    have h := mul_le_mul_of_nonneg_right
      (gGq (E.flow.connection (t k))
        (E.apb (t k) (ht k)) (E.bk5 (t k) (ht k))
        (norm_pos_iff.mpr hk))
      (Real.sqrt_nonneg ((E.flow.connection (t k)).aF (x k)))
    apply (le_div_iff₀ hsk).mpr
    calc
      _ = (aCS (E.flow.metric (t k)) ‖x k‖ *
          acJ (E.flow.metric (t k)) ‖x k‖) *
            Real.sqrt ((E.flow.connection (t k)).aF (x k)) := by
        dsimp only [s]
        ring
      _ ≤ _ := h
      _ ≤ B := hbound (t k) (ht k) (x k) hk hRk
  exact squeeze_zero' hnonneg j4 (tendsto_const_nhds.div_atTop hs)
theorem pAf
    (P : aov) {g₀ : k5}
    (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop) :
    Tendsto (fun k => aCS (E.flow.metric (t k)) ‖x k‖) atTop (𝓝 0) := by
  apply E.xbp P t x ht hR
  apply tendsto_atTop_mono _ hd
  intro k
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hs : 0 ≤ acJ (E.flow.metric (t k)) ‖x k‖ := by
    simpa only [aXq] using
      (aRr (E.flow.metric (t k))).monotone (norm_nonneg (x k))
  apply ENNReal.toReal_le_of_le_ofReal hs
  rw [(eUu P (E.flow.connection (t k))
    (E.apb (t k) (ht k)) (x k)).2]
  exact lTd (E.flow.metric (t k)) (norm_nonneg (x k))
theorem xbr
    (P : aov) {g₀ : k5}
    (E : agj g₀) {t : ℝ}
    (ht : t ∈ Ico 0 E.flow.base.lifetime) {x : cZ} (hx : x ≠ 0)
    (cQ : aCS (E.flow.metric t) ‖x‖ ^ 2 ≤ 1 / 2) :
    1 ≤ arC (E.flow.metric t) ‖x‖ *
      Real.sqrt ((E.flow.connection t).aF x) := by
  have hr := norm_pos_iff.mpr hx
  have h := pAu (E.flow.connection t)
    (E.apb t ht) (E.bk5 t ht) hr
  have hs := (eUu P (E.flow.connection t)
    (E.apb t ht) x).1
  rw [← hs] at h
  apply le_of_sq_le_sq _
    (mul_nonneg (cnw (E.flow.metric t) hr).le (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (E.ahx ht x).le]
  nlinarith
end PoincareMT.agj
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
local notation "M10.edist_le_mul_riemannianEDist_of_vector_differential" => PoincareMT.ahq.Measure.edist_le_mul_riemannianEDist_of_vector_differential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
namespace PoincareMT.lN.Uniqueness
private theorem xcV (g : RiemannianMetric 3 cZ)
    (hzero : ∀ u v : cZ, g.inner 0 u v = inner ℝ u v)
    (afr : ∀ x w : cZ, g.inner x x w = inner ℝ x w)
    (x : cZ) : g.edist 0 x = ENNReal.ofReal ‖x‖ := by
  let e := OpenPartialHomeomorph.refl cZ
  have he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source := by
    simpa only [e, OpenPartialHomeomorph.refl_apply] using
      (contMDiff_id (I := 𝓡 3) (n := ∞)).contMDiffOn
  have he' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target := by
    simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply] using
      (contMDiff_id (I := 𝓡 3) (n := ∞)).contMDiffOn
  have hg : ∀ v ∈ e.source, ∀ w : cZ,
      g.inner (e v) (mfderiv (𝓡 3) (𝓡 3) e v v)
        (mfderiv (𝓡 3) (𝓡 3) e v w) = g.inner 0 v w := by
    intro v _hv w
    simpa [e, OpenPartialHomeomorph.refl_apply] using!
      (afr v w).trans (hzero v w).symm
  have hn : g.cV 0 x = ‖x‖ := by
    rw [RiemannianMetric.cV, hzero, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg x)]
  have j4 : g.edist 0 x ≤ ENNReal.ofReal ‖x‖ := by
    simpa only [e, hn, OpenPartialHomeomorph.refl_apply] using!
      g.kOU 0 e rfl he hg x (fun _ _ => mem_univ _)
  apply le_antisymm j4
  let r : ℝ≥0 := ⟨‖x‖ + 1, by positivity⟩
  have hr : 0 < r := by change 0 < ‖x‖ + 1; positivity
  have hx : g.edist 0 x < r := j4.trans_lt (by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg x) |>.mpr (by
      change ‖x‖ < ‖x‖ + 1
      linarith))
  have hz : g.edist 0 0 < r := by
    have hself : g.edist 0 0 = 0 :=
      @edist_self cZ g.toEMetricSpace.toPseudoEMetricSpace 0
    rw [hself]
    exact_mod_cast hr
  have h3z (epsilon : ℝ) (hepsilon : 0 < epsilon) :
      edist (Real.sqrt epsilon) (Real.sqrt (g.inner 0 x x + epsilon)) ≤ g.edist 0 x := by
    let f : cZ → ℝ := fun y => Real.sqrt (g.inner 0 y y + epsilon)
    have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f :=
      (g.kOV 0 hepsilon).contMDiff
    have hbound : ∀ y ∈ (univ : Set cZ), ∀ v : TangentSpace (𝓡 3) y,
        ‖mvfderiv (𝓡 3) f y v‖ ≤ (1 : ℝ≥0) * g.cV y v := by
      intro y _hy v
      simpa [f, e, OpenPartialHomeomorph.refl_apply, Real.norm_eq_abs] using!
        g.kOW 0 e he he' hg hepsilon
          (show y ∈ e.target from mem_univ y) v
    have hd := M10.edist_le_mul_riemannianEDist_of_vector_differential g
      hf.continuous.continuousOn (fun y _ => hf.mdifferentiable (by simp) y)
      hbound (fun y _ => mem_univ y) hz hx
    simpa [f] using hd
  have abE : Tendsto (fun epsilon : ℝ => edist (Real.sqrt epsilon)
      (Real.sqrt (g.inner 0 x x + epsilon))) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (g.cV 0 x))) := by
    have hc : Continuous (fun epsilon : ℝ => edist (Real.sqrt epsilon)
        (Real.sqrt (g.inner 0 x x + epsilon))) :=
      Real.continuous_sqrt.edist
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
    simpa [edist_dist, Real.dist_eq, RiemannianMetric.cV,
      abs_of_nonneg, Real.sqrt_nonneg] using
      (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  rw [← hn]
  apply le_of_tendsto abE
  filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon using
    h3z epsilon hepsilon
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
include nY hcomplete
theorem xcW (x : cZ) :
    (dUk g nY hcomplete).edist 0 x = ENNReal.ofReal ‖x‖ := by
  apply xcV _ (lRp g nY hcomplete)
  intro y w
  by_cases hy : y = 0
  · subst y
    simp
  rw [jQ0 g nY hcomplete hy,
    real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hy]
  ring
theorem dql (P : aov)
    (x : cZ) : g.edist 0 x = ENNReal.ofReal (acJ g ‖x‖) := by
  let F := gGm g nY hcomplete
  let G := dUk g nY hcomplete
  have d7 : ame G g F.symm 1 := by
    intro y u v
    rw [one_mul, mfderiv_eq_fderiv]
    exact (gGn g nY hcomplete y u v).symm
  have H := P.bkE cZ cZ G g F.symm
    1 zero_lt_one d7
  have avB : F.symm 0 = 0 := px1 g nY hcomplete
  have hdist := H.edist_eq 0 (F x)
  rw [avB, Diffeomorph.symm_apply_apply, Real.sqrt_one, ENNReal.ofReal_one,
    one_mul, xcW] at hdist
  change g.edist 0 x = ENNReal.ofReal ‖dqi g x‖ at hdist
  rwa [jRd] at hdist
theorem lS9 (P : aov) (r : ℝ) :
    g.ball 0 r = Metric.ball 0 ((aAl g nY hcomplete).symm r) := by
  let F := aAl g nY hcomplete
  ext x
  change g.edist 0 x < ENNReal.ofReal r ↔
    dist x (0 : cZ) < F.symm r
  rw [dql g nY hcomplete P, dist_zero_right]
  have hs : 0 ≤ acJ g ‖x‖ := by
    simpa only [aXq] using
      (aRr g).monotone (norm_nonneg x)
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs]
  change F ‖x‖ < r ↔ ‖x‖ < F.symm r
  constructor
  · intro hx
    simpa only [OrderIso.symm_apply_apply] using F.symm.strictMono hx
  · intro hx
    simpa only [OrderIso.apply_symm_apply] using F.strictMono hx
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e2 : cZ := EuclideanSpace.single (2 : Fin 3) 1
theorem xdM
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : cZ) (m : ℕ) :
    D.aah m (aav A x) = D.aah m x := by
  let e := fmo A
  exact (D.ckG D isOpen_univ e.contMDiff.contMDiffOn
    (fun y _ => ⟨e.mfderivToContinuousLinearEquiv (by simp) y, rfl⟩)
    (fun y _ u v => (nY A y u v).symm) m (mem_univ x)).symm
theorem xdN
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {d B : ℝ} (hd : 0 < d) (x : cZ)
    (hbound : ∀ y ∈ g.ball x d, D.aah 1 y ≤ B)
    {r : ℝ} (hr : ‖x‖ ≤ r)
    (uj : acJ g r - acJ g ‖x‖ ≤ d / 2) :
    D.aah 1 (r • e2) ≤ B := by
  obtain ⟨A, hA⟩ := fmm x
  let e := fmo A
  have he : ame g g e 1 := by
    intro y u v
    change g.inner (aav A y)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) y u)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) y v) = _
    simpa only [one_mul] using nY A y u v
  have hdist := M13.b0d g g e 1 zero_lt_one he (‖x‖ • e2) (r • e2)
  have hAx : e (‖x‖ • e2) = x := hA
  rw [hAx, Real.sqrt_one, ENNReal.ofReal_one, one_mul] at hdist
  have hmem : e (r • e2) ∈ g.ball x d := by
    change g.edist x (e (r • e2)) < ENNReal.ofReal d
    rw [hdist]
    exact ((jRL g hr).trans (ENNReal.ofReal_le_ofReal uj)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hd).mpr (half_lt_self hd))
  have h := hbound (e (r • e2)) hmem
  change D.aah 1 (aav A (r • e2)) ≤ B at h
  rw [xdM D nY A (r • e2) 1] at h
  exact h
theorem b6S
    {g : RiemannianMetric 3 cZ}
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    (Q : ℝ) (hQ : 0 < Q) (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x u v : cZ) :
    (M13.ado g Q hQ).inner (aav A x)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) =
        (M13.ado g Q hQ).inner x u v := by
  simp only [M13.bHZ, nY]
theorem jRw
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (hsec : D.ahW) (Q : ℝ) (hQ : 0 < Q) :
    (M13.aol D Q hQ).ahW := by
  intro x u v
  have h := M13.d4j g (M13.ado g Q hQ)
    (Diffeomorph.refl (𝓡 3) cZ ∞) Q
    (M13.aNS g Q hQ) D (M13.aol D Q hQ) x u v u v
  change (M13.aol D Q hQ).jW x
    (mfderiv (𝓡 3) (𝓡 3) id x u) (mfderiv (𝓡 3) (𝓡 3) id x v)
    (mfderiv (𝓡 3) (𝓡 3) id x u) (mfderiv (𝓡 3) (𝓡 3) id x v) = _ at h
  simp only [mfderiv_id] at h
  change (M13.aol D Q hQ).jW x u v u v =
    Q * D.jW x u v u v at h
  rw [h]
  exact mul_nonneg hQ.le (hsec x u v)
theorem cCc
    (g : RiemannianMetric 3 cZ) (hcomplete : mC g)
    (Q : ℝ) (hQ : 0 < Q) : mC (M13.ado g Q hQ) := by
  exact (M13.jkO g (M13.ado g Q hQ)
    (Diffeomorph.refl (𝓡 3) cZ ∞) Q hQ
    (M13.aNS g Q hQ)).mpr hcomplete
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.lN.Uniqueness
variable {g : RiemannianMetric 3 cZ} (D : aO g)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
include nY
theorem xbJ
    {x : cZ} (hx : x ≠ 0) (w : cZ) :
    g.inner x (D.connection (azz g) x w)
      (D.connection (azz g) x w) ≤
      (aCS g ‖x‖ / arC g ‖x‖) ^ 2 * g.inner x w w := by
  let U := azz g x
  let a := g.inner x U w
  have hunit : g.inner x U U = 1 := jRx g nY hx
  have r8 : g.inner x (w - a • U) (w - a • U) = g.inner x w w - a ^ 2 := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      hunit, g.symm x w U]
    change g.inner x w w - a * a - a * (a - a * 1) = g.inner x w w - a ^ 2
    ring
  rw [pAr D nY hx]
  simp only [map_smul, smul_apply, smul_eq_mul]
  change _ * (_ * g.inner x (w - a • U) (w - a • U)) ≤ _
  rw [r8]
  nlinarith only [sq_nonneg
    ((aCS g ‖x‖ / arC g ‖x‖) * a)]
theorem xbK
    (P : aov) (hsec : D.ahW)
    (hcomplete : mC g) {x : cZ}
    (hd : 0 < (g.edist 0 x).toReal) :
    0 ≤ aCS g ‖x‖ / arC g ‖x‖ ∧
      aCS g ‖x‖ / arC g ‖x‖ ≤ 1 / (g.edist 0 x).toReal := by
  have hx : x ≠ 0 := by
    intro hx
    have hzero : g.edist 0 x = 0 := by
      rw [hx]
      exact @edist_self cZ g.toEMetricSpace.toPseudoEMetricSpace 0
    simp only [hzero, ENNReal.toReal_zero, lt_self_iff_false] at hd
  have hr := norm_pos_iff.mpr hx
  have hs : 0 < acJ g ‖x‖ := by
    simpa only [aXq] using aRr g hr
  have hdist : (g.edist 0 x).toReal ≤ acJ g ‖x‖ := by
    apply ENNReal.toReal_le_of_le_ofReal hs.le
    rw [(eUu P D nY x).2]
    exact lTd g hr.le
  have hnonneg := ebQ D nY hsec hcomplete hr
  refine ⟨div_nonneg hnonneg (cnw g hr).le, ?_⟩
  apply (div_le_div_iff₀ (cnw g hr) hd).mpr
  calc
    aCS g ‖x‖ * (g.edist 0 x).toReal ≤
        aCS g ‖x‖ * acJ g ‖x‖ :=
      mul_le_mul_of_nonneg_left hdist hnonneg
    _ ≤ arC g ‖x‖ := gGq D nY hsec hr
    _ = 1 * arC g ‖x‖ := (one_mul _).symm
theorem lSM
    (P : aov) (hsec : D.ahW)
    (hcomplete : mC g) (x : cZ) (R : ℝ)
    (acH : R < (g.edist 0 x).toReal) {y : cZ}
    (hy : y ∈ g.ball x R) :
    y ≠ 0 ∧ 0 ≤ aCS g ‖y‖ / arC g ‖y‖ ∧
      aCS g ‖y‖ / arC g ‖y‖ ≤
        1 / ((g.edist 0 x).toReal - R) := by
  have hxy : (g.edist x y).toReal < R := ENNReal.toReal_lt_of_lt_ofReal hy
  have adp := (abs_le.mp (g.cYB 0 x y)).2
  have hypos : 0 < (g.edist 0 y).toReal := by linarith
  have hyne : y ≠ 0 := by
    intro hzero
    have xbL : g.edist 0 y = 0 := by
      rw [hzero]
      exact @edist_self cZ g.toEMetricSpace.toPseudoEMetricSpace 0
    simp only [xbL, ENNReal.toReal_zero, lt_self_iff_false] at hypos
  obtain ⟨hnonneg, hbound⟩ :=
    xbK D nY P hsec hcomplete hypos
  refine ⟨hyne, hnonneg, hbound.trans ?_⟩
  exact one_div_le_one_div_of_le (sub_pos.mpr acH) (by linarith)
theorem w8X
    (P : aov) (hsec : D.ahW)
    (hcomplete : mC g) (x : cZ) (R : ℝ)
    (acH : R < (g.edist 0 x).toReal) {y : cZ}
    (hy : y ∈ g.ball x R) (w : cZ) :
    g.inner y (D.connection (azz g) y w)
      (D.connection (azz g) y w) ≤
      (1 / ((g.edist 0 x).toReal - R)) ^ 2 * g.inner y w w := by
  obtain ⟨hyne, hn, hb⟩ :=
    lSM D nY P hsec hcomplete x R acH hy
  have hww : 0 ≤ g.inner y w w := by
    by_cases hw : w = 0
    · simp only [hw, map_zero, le_refl]
    · exact (g.pos y w hw).le
  exact (xbJ D nY hyne w).trans
    (mul_le_mul_of_nonneg_right (sq_le_sq₀ hn (by positivity) |>.mpr hb) hww)
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aara
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ))
    (e : α → OpenPartialHomeomorph (lY ι κ L) V3)
    (hi : Fintype.card ι = 1) :
    ccO ι κ L e := by
  intro hdim _hindex hdis eBH he D hD
  let := hdis
  let := eBH
  obtain ⟨b⟩ := hD
  obtain ⟨charts,N,hN,auI,hI,he',⟨b'⟩,yI,ano,_⟩ :=
    b.aarb L he hdim hi
  exact ⟨charts,N,hN,auI,b'.aarc he' hdim hi hI,
    yI,ano⟩
theorem aaky
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ))
    (e : α → OpenPartialHomeomorph (lY ι κ L) V3) :
    ccO ι κ L e := by
  intro hdim hindex hdis eBH he D hD
  let := hdis
  let := eBH
  have hcases : Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ Fintype.card ι = 2 := by omega
  rcases hcases with hzero | hone | htwo
  · exact qK9 L e hzero hdim hindex
      eBH he D hD
  · exact aara L e hone hdim hindex
      eBH he D hD
  · exact qLa L e htwo hdim hindex
      eBH he D hD
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY
open PoincareMT.aY.dO.afx
open Poincare.Topology.Orientation.ProjectivePlane
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Q" => sphere (0 : V2) 1
theorem acox
    {X ι : Type} [TopologicalSpace X] [T2Space X] (O : aqA X)
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (F : Bool → Set X)
    (hR : IsCompact R) (hI : alo e R) (hconn : IsPreconnected R)
    (hF : ∀ b, F b ⊆ frontier R)
    (bt9 : Disjoint (F false) (F true))
    (x : ∀ b, F b)
    (xO : ∀ b, connectedComponentIn (frontier R) (x b : X) = F b)
    (period : Bool → ℝ) (p8 : ∀ b, 0 < period b)
    (T : ∀ b, (AddCircle (period b) × AddCircle (period b)) ≃ₜ F b)
    (j : Bool → V1 × V2 → X)
    (hj : ∀ b, e5 e (j b) source)
    (hji : ∀ b, InjOn (j b) source) (hjR : ∀ b, MapsTo (j b) source R)
    (hjp : ∀ b (z : source), j b z ∈ frontier R ↔ (z : V1 × V2).1 ∈ sphere (0 : V1) 1)
    (dzD : ∀ b c (z : Q), j b (endpoint c, z) ∈ F c)
    (p : X) (hpoint : ((j false '' source) ∩ (j true '' source)) ∩ F false = {p})
    (fq : ∀ y ∈ (j false '' source) ∩ (j true '' source), y ∈ frontier R →
      ∃ B : aes e (j false '' source) (j true '' source) y true,
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) :
    ∃ H : ((F false) × I) ≃ₜ R,
      (∀ x, (H (x,⟨0,by norm_num⟩) : X) = x) ∧
      range (fun x => (H (x,⟨1,by norm_num⟩) : X)) = F true ∧
      (∀ x t, (H (x,t) : X) ∈ frontier R ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧
      ∃ (s : Finset R) (G : X → (s → ℝ × V3))
        (HG : ((G '' F false) ×ˢ I) ≃ₜ (G '' R)),
        Continuous G ∧
        (∀ i, k7 (G ∘ (e i).symm) (e i).target) ∧
        (∀ x ∈ R, ∀ y : X, G x = G y → x = y) ∧
        HG.f8 ∧ HG.symm.f8 ∧
        (∀ (x : F false) (t : I),
          (HG ⟨(G x,t),⟨mem_image_of_mem G x.property,t.property⟩⟩ : s → ℝ × V3) =
            G (H (x,t))) ∧
        ∀ x ∈ R, ∃ (i : ι) (V : Set X) (b : (s → ℝ × V3) →ᴬ[ℝ] V3),
          IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (b ∘ G) (e i) V := by
  classical
  let := ChartedSpace.cwj e hI.1.cover
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace V3 X
  have models (b : Bool) :=
    dO.Annuli.bw8.acnr
      hI.1 hR (hF b) (x b) (xO b) O (p8 b) (T b)
  choose s phi K a aHC jw aDI hK a89 hcount hpure k9 abz ha hav yQ
    using models
  exact acol
    O (fun b => s b → ℝ × V3) F hR hI hconn hF bt9 x xO
    K hK hpure k9 (fun b z hz => by
      convert abz b z hz using 1
      congr!
      congr 2
      exact Subsingleton.elim _ _)
    hcount aHC a ha (fun b z => (hav b z).symm)
    j hj hji hjR hjp dzD p hpoint fq
end PoincareMT.aY
end
