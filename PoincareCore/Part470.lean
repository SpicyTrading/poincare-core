/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.MeanValue
import PoincareCore.Part469
local notation:max "Qa" => ContDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix ENNReal
namespace PoincareMT
theorem uFz
    (N : ajz) {base alpha beta : ℝ → d6}
    (hb : Qa ℝ ∞ base) (ha : Qa ℝ ∞ alpha) (hc : Qa ℝ ∞ beta)
    {D A B p0 r : ℝ} (hD : 0 < D) (hA : 0 < A) (hB : 0 < B) (hp0 : p0 ∈ Ioo 0 D)
    (hbi : InjOn base (Icc 0 D)) (hai : InjOn alpha (Icc 0 A))
    (hci : InjOn beta (Icc 0 B))
    (bqE : base 0 = alpha 0) (bqF : base D = beta 0)
    (nZ : alpha A = beta B)
    (aM6 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base s = alpha t → s = 0 ∧ t = 0)
    (aO8 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base s = beta t → s = D ∧ t = 0)
    (ao6 : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, alpha s = beta t → s = A ∧ t = B)
    (hreg : ∀ t ∈ Icc 0 D, deriv base t ≠ 0)
    (bCA : N.metric.inner (base 0) (deriv base 0) (deriv alpha 0) = 0)
    (bCB : N.metric.inner (base D) (deriv base D) (deriv beta 0) = 0)
    (aVI : N.metric.og alpha (Icc 0 A))
    (aVJ : N.metric.og beta (Icc 0 B))
    (aUs : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (aXb : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    (dQk : LinearIndependent ℝ (![-deriv alpha A, -deriv beta B] :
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
    (hsub : closure U ⊆ ap4)
    {gamma : ℝ → d6} {T : ℝ}
    (kN : ContinuousOn gamma (Icc 0 T)) (hgi : InjOn gamma (Icc 0 T))
    (hg0 : gamma 0 = base p0) (hgT : gamma T = alpha A)
    (abP : MapsTo gamma (Icc 0 T) (closure U))
    (hlip : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      N.metric.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ∀ tau : ℝ → d6, ContinuousOn tau (Icc 0 1) →
        tau 0 = gamma s → tau 1 = gamma t → MapsTo tau (Icc 0 1) (closure U) →
          ENNReal.ofReal (t - s) ≤ a7Q N.metric tau 0 1)
    {K delta mu : ℝ} (hK : N.aW9 K)
    (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2) :
    ∀ t ∈ Ioo 0 T, gamma t ∉ base '' Icc 0 D := by
  intro t ht kS
  obtain ⟨a, b, hab, p8, bte, agL, tO⟩ :=
    awT 0 ⟨le_rfl, hD.le⟩ D ⟨hD.le, le_rfl⟩ hD.le
  have hnorm (s : ℝ) (hs : s ∈ Icc 0 D) : ‖base s‖ = 1 := by
    have hp : base s ∈ r9 1 '' Icc a b :=
      agL ▸ mem_image_of_mem base hs
    obtain ⟨z, _, hz⟩ := hp
    rw [← hz, bg7]
  have dAI (s : ℝ) (hs : s ∈ Icc 0 A) : deriv alpha s ≠ 0 := by
    intro hz
    have hu := aUs s hs
    simp only [hz, map_zero] at hu
    norm_num at hu
  have bVF (s : ℝ) (hs : s ∈ Icc 0 B) : deriv beta s ≠ 0 := by
    intro hz
    have hu := aXb s hs
    simp only [hz, map_zero] at hu
    norm_num at hu
  have fe6 (p v w : d6) (hv : v ≠ 0) (hw : w ≠ 0)
      (ho : N.metric.inner p v w = 0) :
      LinearIndependent ℝ (![v, w] : Fin 2 → d6) := by
    rw [linearIndependent_fin2]
    refine ⟨hw, ?_⟩
    intro c he
    change c • w = v at he
    have hpos := N.metric.pos p w hw
    rw [← he, map_smul, smul_apply, smul_eq_mul] at ho
    have hc0 : c = 0 := (mul_eq_zero.mp ho).resolve_right hpos.ne'
    apply hv
    simpa only [hc0, zero_smul] using he.symm
  have daq := fe6 (base 0) (deriv base 0) (deriv alpha 0)
    (hreg 0 ⟨le_rfl, hD.le⟩) (dAI 0 ⟨le_rfl, hA.le⟩) bCA
  have dar := fe6 (base D) (-deriv base D) (deriv beta 0)
    (neg_ne_zero.mpr (hreg D ⟨hD.le, le_rfl⟩)) (bVF 0 ⟨le_rfl, hB.le⟩)
    (by rw [map_neg, neg_apply, bCB, neg_zero])
  have hcompact : IsCompact (closure U) :=
    dQc.of_isClosed_subset isClosed_closure hsub
  have hclosure : closure U ∪ closure V = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ frontier U
    · exact Or.inl (frontier_subset_closure hz)
    · have hz' : z ∈ U ∪ V := by rwa [hcover]
      exact hz'.elim (fun h => Or.inl (subset_closure h)) (fun h => Or.inr (subset_closure h))
  have cQ : max K 0 * aAU N.metric +
      aMs N.metric N.connection 1 a b < Real.pi := by
    have abK := mul_le_mul_of_nonneg_left aeW.le (le_max_right K 0)
    have hlocal := aqn a b hab p8 tO
    linarith only [abK, hlocal, aed, Real.pi_pos]
  obtain ⟨phi, J, jw, hzero, c0g, c0h, aij⟩ :=
    oEN N hb ha hc hD hA hB hbi hai hci
      hreg bqE bqF nZ aM6 aO8 ao6 bCA bCB aVI aVJ
      aUs aXb dQk hab bte agL hU hV hUV cW hfV hclosure hpV
      bvC bAj hsub hK cQ
  obtain ⟨u, p, c, eta, hu, hp, hcne, he, _, hei, heu, heT, jxh, bPc,
      uFA, dAK, gvx⟩ :=
    uFB N.metric hb ha hc hD hA hB hp0
      hbi hai hci bqE bqF nZ aM6 aO8 ao6
      (fun s hs => hreg s (Ioo_subset_Icc_self hs))
      (fun s hs => dAI s (Ioo_subset_Icc_self hs))
      (fun s hs => bVF s (Ioo_subset_Icc_self hs))
      (fun s hs => aVI s (Ioo_subset_Icc_self hs))
      (fun s hs => aVJ s (Ioo_subset_Icc_self hs)) daq dar
      (hnorm 0 ⟨le_rfl, hD.le⟩) (hnorm D ⟨hD.le, le_rfl⟩) bvC bAj
      hU hV hUV cW hfV hcompact hsub kN hgi hg0 hgT abP hlip hmin ⟨t, ht, kS⟩
  have fe7 (s : ℝ) (hs : s ∈ Icc u T) :
      N.metric.inner (eta s) (deriv eta s) (deriv eta s) = 1 := by
    have hsq : N.metric.cV (eta s) (deriv eta s) ^ 2 =
        N.metric.inner (eta s) (deriv eta s) (deriv eta s) :=
      Real.sq_sqrt (N.metric.pos (eta s) (deriv eta s) (gvx s hs)).le
    rw [dAK s hs, one_pow] at hsq
    exact hsq.symm
  have dai : MapsTo alpha (Icc 0 A) (frontier U) := by
    intro s hs
    rw [cW]
    exact Or.inr (Or.inl (mem_image_of_mem alpha hs))
  have dmO : MapsTo beta (Icc 0 B) (frontier U) := by
    intro s hs
    rw [cW]
    exact Or.inr (Or.inr (mem_image_of_mem beta hs))
  obtain ⟨_, _, heA, heB⟩ := uFC
    N.metric ha hc he hA hB hu.2 aVI aVJ bPc heT (heT.trans nZ) hU
    dai dmO jxh (gvx T ⟨hu.2.le, le_rfl⟩) J
    (heT.symm ▸ jw) (heT.symm ▸ hzero) c0g c0h
    (heT.symm ▸ aij.mono (fun _ hz => hz.mp))
  exact uFD N hb ha hc he hA hB hp hu.2
    hbi hai hci hei bqE bqF nZ heu heT aM6 aO8 hreg hcne uFA
    bCA bCB aVI aVJ bPc aUs aXb fe7
    (LinearIndependent.pair_symm_iff.mpr heA) (LinearIndependent.pair_symm_iff.mpr heB)
    bvC bAj awT hU hV hpV hbV hUV hcover hfV cW jxh hsub
    hK aqn aeW aed
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem uFL
    (N : ajz) {K kappa R : ℝ} (hK : N.aW9 K)
    (cQ : max K 0 * aAU N.metric < Real.pi / 2)
    (aaS : 0 < kappa) (b0O : K ≤ kappa ^ 2) (tO : kappa * R < Real.pi)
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
    (aij : ∀ᶠ z in 𝓝 (e 0), z ∈ closure U → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) :
    InjOn e {v : d6 |
      ‖v‖ ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ closure U} := by
  intro v hv w hw heq
  by_cases ara : w = 0
  · subst w
    by_contra aZy
    have aEn : max K 0 * aAU N.metric < Real.pi :=
      cQ.trans (by linarith [Real.pi_pos])
    have hi := oDl N hK aEn
      hU hV hpV hbV hUV hcover cW hsub aoV cz8 he d7 ow ab8
      (an4 v hv.1 hv.2) aZy hv.2 L jw hzero aij
    have h10 := hi ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
      (by simpa only [one_smul, zero_smul] using heq)
    exact one_ne_zero h10
  have hB : 0 < ‖w‖ := norm_pos_iff.mpr ara
  let theta : d6 := ‖w‖⁻¹ • w
  have lX : ‖theta‖ = 1 := by
    simp only [theta, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB.le),
      inv_mul_cancel₀ hB.ne']
  have htip : ‖w‖ • theta = w := by
    simp only [theta, smul_smul, mul_inv_cancel₀ hB.ne', one_smul]
  have abP : ∀ s ∈ Icc 0 ‖w‖, e (s • theta) ∈ closure U := by
    intro s hs
    have u7 : s / ‖w‖ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hB.le, (div_le_one hB).mpr hs.2⟩
    simpa only [theta, smul_smul, div_eq_mul_inv] using hw.2 (s / ‖w‖) u7
  have ae8 := uIK N hK cQ aaS b0O
    tO hB hw.1 hU hV hpV hbV hUV hcover cW hsub aoV cz8 he fe8
    d7 ow ab8 an4 afr L jw hzero aij lX abP
    ‖w‖ ⟨hB.le, le_rfl⟩ v hv.1 hv.2 (by simpa only [htip] using heq)
  exact ae8.trans htip
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
namespace PoincareMT
theorem uFK
    (N : ajz) {alpha beta : ℝ → d6}
    (ha : Qa ℝ ∞ alpha) (hb : Qa ℝ ∞ beta)
    {a b A B r : ℝ} (hab : a < b) (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (ha0 : alpha 0 = r9 1 a)
    (hb0 : beta 0 = r9 1 b) (nZ : alpha A = beta B)
    (ao6 : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, alpha s = beta t → s = A ∧ t = B)
    (bCA : N.metric.inner (r9 1 a)
      (deriv (r9 1) a) (deriv alpha 0) = 0)
    (bCB : N.metric.inner (r9 1 b)
      (deriv (r9 1) b) (deriv beta 0) = 0)
    (aVI : N.metric.og alpha (Icc 0 A))
    (aVJ : N.metric.og beta (Icc 0 B))
    (aUs : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (aXb : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    (a5w : ∀ t ∈ Ioc 0 A, 1 < ‖alpha t‖)
    (a6C : ∀ t ∈ Ioc 0 B, 1 < ‖beta t‖)
    (bvC : 0 < inner ℝ (r9 1 a) (deriv alpha 0))
    (bAj : 0 < inner ℝ (r9 1 b) (deriv beta 0))
    (p8 : b - a < acA) (tO : aki N.metric 1 a b ≤ r)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (hfV : frontier V = frontier U)
    (cW : frontier U = r9 1 '' Icc a b ∪
      (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hsub : closure U ⊆ ap4)
    {K delta mu : ℝ} (hK : N.aW9 K) (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2) :
    ∃ (phi : d6 → ℝ × ℝ)
      (L : d6 ≃L[ℝ] (ℝ × ℝ)),
      HasFDerivAt phi L.toContinuousLinearMap (alpha A) ∧ phi (alpha A) = 0 ∧
      L.symm (1, 0) = -deriv alpha A ∧ L.symm (0, 1) = -deriv beta B ∧
      (∀ᶠ z in 𝓝 (alpha A), z ∈ closure U ↔ 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) := by
  let base : ℝ → d6 := fun t => r9 1 (a + t)
  have hD : 0 < b - a := sub_pos.mpr hab
  obtain ⟨hc', hd', hn', hr'⟩ := ldj N a 1 one_ne_zero
  have hc : ContDiff ℝ ∞ base := by simpa only [base, one_mul] using hc'
  have hderiv (t : ℝ) : deriv base t = deriv (r9 1) (a + t) := by
    simpa only [base, one_mul, one_smul] using hd' t
  have hnorm (t : ℝ) : ‖base t‖ = 1 := by simpa only [base, one_mul] using hn' t
  have l7 (t : ℝ) : deriv base t ≠ 0 := by simpa only [base, one_mul] using hr' t
  have hc0 : base 0 = r9 1 a := by simp only [base, add_zero]
  have hcD : base (b - a) = r9 1 b := by simp only [base, add_sub_cancel]
  have bqE : base 0 = alpha 0 := hc0.trans ha0.symm
  have bqF : base (b - a) = beta 0 := hcD.trans hb0.symm
  have agL := cHI p8
  have hci : InjOn base (Icc 0 (b - a)) := by
    intro s hs t ht heq
    exact add_left_cancel (agL
      (show a + s ∈ Icc a b from ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (show a + t ∈ Icc a b from ⟨by linarith [ht.1], by linarith [ht.2]⟩) heq)
  have hca : ∀ s ∈ Icc 0 (b - a), ∀ t ∈ Icc 0 A,
      base s = alpha t → s = 0 ∧ t = 0 := by
    intro s hs t ht heq
    have ht0 : t = 0 := by
      by_contra hn
      have h := a5w t ⟨lt_of_le_of_ne ht.1 (Ne.symm hn), ht.2⟩
      rw [← heq, hnorm] at h
      exact (lt_irrefl (1 : ℝ)) h
    exact ⟨hci hs ⟨le_rfl, hD.le⟩ (by rw [heq, ht0, bqE]), ht0⟩
  have hcb : ∀ s ∈ Icc 0 (b - a), ∀ t ∈ Icc 0 B,
      base s = beta t → s = b - a ∧ t = 0 := by
    intro s hs t ht heq
    have ht0 : t = 0 := by
      by_contra hn
      have h := a6C t ⟨lt_of_le_of_ne ht.1 (Ne.symm hn), ht.2⟩
      rw [← heq, hnorm] at h
      exact (lt_irrefl (1 : ℝ)) h
    exact ⟨hci hs ⟨hD.le, le_rfl⟩ (by rw [heq, ht0, bqF]), ht0⟩
  have himage : base '' Icc 0 (b - a) = r9 1 '' Icc a b := by
    apply Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      exact ⟨a + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    · rintro z ⟨t, ht, rfl⟩
      exact ⟨t - a, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        by simp only [base, add_sub_cancel]⟩
  have hclosure : closure U ∪ closure V = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ frontier U
    · exact Or.inl (frontier_subset_closure hz)
    · have hz' : z ∈ U ∪ V := by rwa [hcover]
      exact hz'.elim (fun h => Or.inl (subset_closure h)) (fun h => Or.inr (subset_closure h))
  have hind := oFY N ha hb hA hB hai hbi ha0 hb0
    a5w a6C aVI aVJ (aUs 0 ⟨le_rfl, hA.le⟩)
      (aXb 0 ⟨le_rfl, hB.le⟩) bCA bCB bvC nZ ao6
      (by simpa only [abs_of_pos hD] using p8) hU hV hUV
      (by simpa only [min_eq_left hab.le, max_eq_right hab.le] using cW)
      hfV hclosure hpV hsub hK aqn aeW aed
      (by simpa only [min_eq_left hab.le, max_eq_right hab.le] using tO)
  have oyX := aqn a b hab.le (by linarith only [p8]) tO
  have fCv := mul_le_mul_of_nonneg_left aeW.le (le_max_right K 0)
  have lgH : max K 0 * aAU N.metric +
      aMs N.metric N.connection 1 a b < Real.pi := by
    linarith [Real.pi_pos]
  apply oEN N hc ha hb hD hA hB
    hci hai hbi (fun t _ => l7 t) bqE bqF nZ hca hcb ao6
    (by rw [hc0, hderiv, add_zero]; exact bCA)
    (by rw [hcD, hderiv, add_sub_cancel]; exact bCB)
    aVI aVJ aUs aXb hind hab.le agL himage hU hV hUV
    (by rw [himage]; exact cW) hfV hclosure hpV
    (hc0.symm ▸ bvC) (hcD.symm ▸ bAj) hsub hK lgH
end PoincareMT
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
set_option backward.isDefEq.respectTransparency true in
structure d8C
    (H : adv E) (W : baH H)
    (G : asG
      (fun k => H.apK W.iG W.radius (W.ac2 k))
      (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k)))
    (D0 : letI := G.f9.topologicalSpace
      letI := G.f9.chartedSpace
      letI := G.f9.isManifold
      aO G.adP)
    (q : ℕ → G.f9.carrier) (sigma : ℕ → ℕ) where
  column : ℕ → ℕ
  vv6 : StrictMono column
  stage : ℕ → ℕ
  b9 : ∀ i : ℕ, zS
    (E (W.ac2 (G.subsequence (sigma (column i))) + H.shift)).flow
    (E (W.ac2 (G.subsequence (sigma (column i))) + H.shift)).time epsilon
  bfG : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ i : ℕ, (b9 i).center = (G.embedding (sigma (column i)) (q i)).val.val
  ahx : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ i : ℕ, 0 < D0.aF (q i)
  d8T : vnt H W G D0 q sigma column stage b9
namespace d8C
variable {H : adv E} {W : baH H}
  {G : asG
    (fun k => H.apK W.iG W.radius (W.ac2 k))
    (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))}
  {D0 : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    aO G.adP}
  {q : ℕ → G.f9.carrier} {sigma : ℕ → ℕ}
theorem vnk (D : d8C H W G D0 q sigma) (i : ℕ) :
    q i ∈ G.exhaustion (D.stage i) ∧ D.stage i + 1 ≤ sigma (D.column i) := by
  exact ⟨(D.d8T i).1, (D.d8T i).2.1⟩
theorem oUV (D : d8C H W G D0 q sigma) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ i : ℕ, let e := E (W.ac2 (G.subsequence (sigma (D.column i))) + H.shift)
      |D0.aF (q i) *
        (e.flow.scalar ⟨e.time, e.basepoint⟩ * (D.b9 i).scale ^ 2) - 1| ≤
          (1 : ℝ) / ((i : ℝ) + 2) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro i e
  exact (D.d8T i).2.2.1
theorem vne (D : d8C H W G D0 q sigma)
    (i : ℕ) : ((i : ℝ) + 1) ≤ ((D.b9 i).scale⁻¹) ^ 2 := by
  exact (D.d8T i).2.2.2.2.1
set_option maxHeartbeats 3200000 in
theorem vnl (D : d8C H W G D0 q sigma) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ i : ℕ, let delta := (1 : ℝ) / ((i : ℝ) + 2)
      let nu := W.ac2 (G.subsequence (sigma (D.column i)))
      ∀ x ∈ closure (G.exhaustion (D.stage i)), ∀ v : TangentSpace (𝓡 3) x,
        (1 + delta)⁻¹ * G.adP.inner x v v ≤
          (H.apK W.iG W.radius nu).inner
            (G.embedding (sigma (D.column i)) x)
            (mfderiv (𝓡 3) (𝓡 3) (G.embedding (sigma (D.column i))) x v)
            (mfderiv (𝓡 3) (𝓡 3) (G.embedding (sigma (D.column i))) x v) ∧
        (H.apK W.iG W.radius nu).inner
          (G.embedding (sigma (D.column i)) x)
          (mfderiv (𝓡 3) (𝓡 3) (G.embedding (sigma (D.column i))) x v)
          (mfderiv (𝓡 3) (𝓡 3) (G.embedding (sigma (D.column i))) x v) ≤
            (1 + delta) * G.adP.inner x v v := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro i delta nu
  exact (D.d8T i).2.2.2.2.2.1
theorem vnh (D : d8C H W G D0 q sigma) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ i : ℕ, let e := E (W.ac2 (G.subsequence (sigma (D.column i))) + H.shift)
      ∀ x ∈ closure (G.exhaustion (D.stage i)),
        |e.flow.scalar ⟨e.time, (G.embedding (sigma (D.column i)) x).val.val⟩ /
          e.flow.scalar ⟨e.time, e.basepoint⟩ - D0.aF x| ≤ 1 := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro i e
  exact (D.d8T i).2.2.2.2.2.2.1
set_option maxHeartbeats 3200000 in
theorem vni (D : d8C H W G D0 q sigma) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ i : ℕ, (H.aD8 W.iG W.radius W.radius_pos
      W.ac2 G (sigma (D.column i))).symm (D.b9 i).center = q i := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro i
  exact (D.d8T i).2.2.2.2.2.2.2.1
set_option maxHeartbeats 3200000 in
theorem lqn (D : d8C H W G D0 q sigma) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ i : ℕ,
      let e := H.aD8 W.iG W.radius W.radius_pos
        W.ac2 G (sigma (D.column i))
      ∀ x ∈ (D.b9 i).carrier,
        |((D.b9 i).dD x).2| ≤ 2 * epsilon⁻¹ / 3 →
          x ∈ e.target ∧ e.symm x ∈ G.exhaustion (D.stage i) ∧ e (e.symm x) = x := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro i e
  exact (D.d8T i).2.2.2.2.2.2.2.2
end d8C
set_option maxHeartbeats 3200000 in
theorem u7k (P : kD.{u}) :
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
          ∀ (D0 : aO G.adP) (q : ℕ → G.f9.carrier)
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
              (∀ i, ∀ᶠ k in atTop, (G.embedding (sigma k) (q i)).val.val ∉
                ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                  (f k)) →
              Nonempty (d8C H W G D0 q sigma) := by
  classical
  obtain ⟨oB, hpos, cQ, hrow⟩ :=
    oUw P
  refine ⟨oB, hpos, cQ, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q L hL sigma oO f hf hbound bdH kH
  let nu := fun k => W.ac2 (G.subsequence (sigma k))
  let Q := fun k => (E (nu k + H.shift)).flow.scalar
    ⟨(E (nu k + H.shift)).time, (E (nu k + H.shift)).basepoint⟩
  let R := fun i => D0.aF (q i)
  have hrows (i : ℕ) :
      ∃ J : ∀ k, zS
        (E (nu k + H.shift)).flow (E (nu k + H.shift)).time epsilon,
        (∀ k, (J k).center = (G.embedding (sigma k) (q i)).val.val) ∧
        0 < (R i)⁻¹ ∧
        Tendsto (fun k => Q k * (J k).scale ^ 2) atTop (𝓝 (R i)⁻¹) ∧
        ∃ j : ℕ, ∀ᶠ k in atTop, j ≤ sigma k ∧ ∀ x ∈ (J k).carrier,
          |((J k).dD x).2| ≤ 2 * epsilon⁻¹ / 3 →
            x ∈ (fun y => (G.embedding (sigma k) y).val.val) '' G.exhaustion j :=
    hrow H W hepsilon G D0 (q i) L hL sigma oO f hf hbound bdH (kH i)
  choose J hcenter mo jg w7 using hrows
  have aja (i : ℕ) : 0 < R i := inv_pos.mp (mo i)
  obtain ⟨j, kappa, aaS, z4⟩ := H.voa
    W G D0 q sigma oO J hcenter aja jg w7
  refine ⟨{
    column := kappa
    vv6 := aaS
    stage := j
    b9 := fun i => J i (kappa i)
    bfG := fun i => hcenter i (kappa i)
    ahx := aja
    d8T := z4 }⟩
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
open iG PoincareMT.Proofs.nF.bFS PoincareMT.Proofs.nF.aUz
open PoincareMT.Proofs.nF.bvM
set_option maxHeartbeats 3200000 in
theorem vlL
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
        Tendsto (fun k =>
          (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.scalar
            ⟨(E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time,
              (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).basepoint⟩ *
                (N k).scale ^ 2) atTop (𝓝 (D0.aF q)⁻¹) →
        ∀ j : ℕ, (∀ᶠ k in atTop, j ≤ sigma k ∧ ∀ x ∈ (N k).carrier,
          |((N k).dD x).2| ≤ 2 * epsilon⁻¹ / 3 →
            x ∈ (fun y => (G.embedding (sigma k) y).val.val) '' G.exhaustion j) →
          ∀ᶠ k in atTop, j ≤ sigma k ∧ ∃ V : d9 G.adP,
            V.epsilon = 3 * epsilon / 2 ∧ V.center = q ∧
            V.scale = (D0.aF q) ^ (-1 / 2 : ℝ) ∧ V.connection = D0 ∧
            V.carrier ⊆ G.exhaustion j ∧ ∀ z : e8,
              V.cO z =
                (H.aD8 W.iG W.radius W.radius_pos
                  W.ac2 G (sigma k)).symm ((N k).cO z) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q hscalar cQ sigma oO N oQ hcenter hconv j w7
  have aYS : 0 < epsilon := oQ 0 ▸ (N 0).epsilon_pos
  let eta := 3 * epsilon / 2
  let m := ⌊eta⁻¹⌋₊
  let a := (D0.aF q)⁻¹
  let if1 := (D0.aF q) ^ (-1 / 2 : ℝ)
  have ha : 0 < a := inv_pos.mpr hscalar
  have vlM : 0 < if1 := Real.rpow_pos_of_pos hscalar _
  have vlN : if1 ^ 2 = a := by
    dsimp only [if1, a]
    rw [← Real.rpow_mul_natCast hscalar.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  have byr : epsilon < eta := by dsimp only [eta]; linarith
  have jh : 0 < eta := aYS.trans byr
  have dnW : eta < 1 / 2 := by dsimp only [eta]; linarith
  have a2D : 1 ≤ m := (Nat.one_le_floor_iff _).mpr
    ((one_le_inv₀ jh).mpr (by linarith))
  obtain ⟨n, hnm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have horder : m ≤ ⌊epsilon⁻¹⌋₊ := ifl aYS byr.le
  have hn : n + 1 ≤ ⌊epsilon⁻¹⌋₊ := by omega
  have aSb := (hconv.eventually
    (eventually_ge_nhds (show a / 2 < a from half_lt_self ha))).and
      (hconv.eventually (eventually_le_nhds (show a < 2 * a by linarith)))
  have apj := H.vlO W G D0 q hscalar cQ sigma
    oO N oQ hcenter j w7
  obtain ⟨delta, hdelta, cmi⟩ :=
    jCH aYS byr
  obtain ⟨rho, jD, z8⟩ := jCF m hdelta
  let L := avt.symm.toContinuousLinearMap
  let F := if1⁻¹ ^ 2 * (max 1 ‖L‖) ^ m
  have hF : 0 < F := mul_pos (pow_pos (inv_pos.mpr vlM) 2)
    (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) m)
  have aed : 0 < rho / (2 * F) := div_pos jD (mul_pos (by norm_num) hF)
  obtain ⟨lp6, fhy⟩ := H.vlP W G sigma oO N
    oQ cQ (a / 2) (2 * a) (half_pos ha) aSb j w7 n hn
    (rho / (2 * F)) aed
  let I := {z : ℕ × e8 // z.2.2 ∈ Ioo (-eta⁻¹) eta⁻¹}
  have hs (i : I) : i.1.2.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    cIp aYS byr.le i.2
  have qO := gym (fun i : I => N i.1.1)
    aYS (by linarith) (fun i => oQ i.1.1) m horder
    (fun i => i.1.2.1) (fun i => i.1.2.2) hs
  have hc (i : I) : ContDiffAt ℝ ∞
      (bmL (N i.1.1) i.1.2.1 i.1.2.2) 0 := by
    apply (eti (N i.1.1) i.1.2.1 i.1.2.2).contDiffAt
    apply (bTf (N i.1.1) i.1.2.1 i.1.2.2).mem_nhds
    apply cgq
    simpa only [oQ] using hs i
  obtain ⟨lp7, fO4⟩ := qO.oRP hc hconv (fun i => i.1.1)
    (rho / (2 * F)) aed
  filter_upwards [apj, eventually_ge_atTop (max lp6 lp7)] with k hk hkK
  obtain ⟨hjk, V, d8z, jDi, aeS, o7, hmap⟩ := hk
  let idx := W.ac2 (G.subsequence (sigma k))
  let Q := (E (idx + H.shift)).flow.scalar
    ⟨(E (idx + H.shift)).time, (E (idx + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez idx
  let S : abl := fun z v w => (N k).scale⁻¹ ^ 2 *
    oP ((E (idx + H.shift)).flow.metric
      (E (idx + H.shift)).time) (N k).cO z v w
  have hsource : acF epsilon 0 S := by
    have hh := (N k).aj0.close
    rw [oQ] at hh
    exact hh
  have lZ : acF eta 0 V.tensor := by
    apply cmi 0 (by norm_num) V.tensor S hsource V.fhd
    intro z hz
    apply z8 eta V.tensor S V.fhd
      (hsource.1.fOw aYS byr.le) z hz
    intro r hr a0 b0
    have hsN : z.2 ∈ Ioo (-(N k).epsilon⁻¹) (N k).epsilon⁻¹ := by
      rw [oQ]
      exact cIp aYS byr.le hz
    have h := V.oSk (N k) Q hQ z.1 hz hsN a0 b0 r
    have hlocal : V.cO ∘
        (bfN z.1 ∘ awU z.2) =
          cIo
            (H.aD8 W.iG W.radius W.radius_pos
              W.ac2 G (sigma k)) (N k) z.1 z.2 := by
      funext x
      exact hmap _
    rw [hlocal, jDi, vlN] at h
    have d7 : ‖iteratedFDeriv ℝ r (fun x => G.adP.c7
        (cIo
          (H.aD8 W.iG W.radius W.radius_pos
            W.ac2 G (sigma k)) (N k) z.1 z.2) x -
        RiemannianMetric.c7 (M13.ado _ Q hQ)
          (aqY (N k) z.1 z.2) x) 0‖ ≤ rho / (2 * F) :=
      fhy k ((le_max_left _ _).trans hkK) z hz r (by omega)
    have lp8 : ‖iteratedFDeriv ℝ r (fun x =>
        (Q * (N k).scale ^ 2 - a) • bmL (N k) z.1 z.2 x) 0‖ ≤
          rho / (2 * F) :=
      fO4 ⟨(k, z), hz⟩ ((le_max_right _ _).trans hkK) r hr
    have hsum := add_le_add d7 lp8
    have vlQ : rho / (2 * F) + rho / (2 * F) = rho / F := by ring
    rw [vlQ] at hsum
    have aoK : ‖L‖ ^ r ≤ (max 1 ‖L‖) ^ m :=
      (pow_le_pow_left₀ (norm_nonneg L) (le_max_right _ _) r).trans
        (pow_le_pow_right₀ (le_max_left _ _) hr)
    have xg : if1⁻¹ ^ 2 * ‖L‖ ^ r ≤ F :=
      mul_le_mul_of_nonneg_left aoK (sq_nonneg _)
    exact h.trans ((mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))).trans
        ((mul_le_mul_of_nonneg_right xg (div_pos jD hF).le).trans_eq
          (mul_div_cancel₀ rho hF.ne')))
  exact ⟨hjk, V.tod9 lZ, rfl, d8z, jDi, aeS, o7, hmap⟩
set_option maxHeartbeats 3200000 in
theorem vlR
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
              ∃ N : d9 G.adP, N.epsilon = 3 * epsilon / 2 ∧
                N.center = q ∧ N.connection = D0 ∧
                  ∃ j : ℕ, N.carrier ⊆ G.exhaustion j := by
  obtain ⟨oB, hpos, cQ, lP⟩ :=
    oUw P
  refine ⟨oB, hpos, cQ, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q L hL sigma oO f hf hbound bdH kH
  obtain ⟨J, hcenter, ha, hconv, j, w7⟩ :=
    lP H W hepsilon G D0 q L hL sigma oO f hf hbound bdH kH
  have apq : epsilon < 1 / 3 := (hepsilon.trans cQ).trans_lt (by norm_num)
  have kF : epsilon < 1 / 2 := apq.trans (by norm_num)
  let N := fun k => bPt (J k) kF
  obtain ⟨k, hk⟩ := (H.vlL W G D0 q (inv_pos.mp ha) apq
    sigma oO N (fun _ => rfl) hcenter hconv j w7).exists
  obtain ⟨_, V, k52, d8z, _hscaleV, vlS, vlT, _hmapV⟩ := hk
  exact ⟨V, k52, d8z, vlS, j, vlT⟩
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
theorem vlm (H : adv E)
    (W : baH H)
    (G : asG
      (fun k => H.apK W.iG W.radius (W.ac2 k))
      (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (L : d9 G.adP) (j : ℕ), L.carrier ⊆ G.exhaustion j →
      (∀ᶠ k in atTop, j ≤ k ∧ ∃ f : aZ → ℝ,
        ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ q, |f q| < epsilon⁻¹ / 32) ∧
        (H.aD8 W.iG W.radius W.radius_pos
          W.ac2 G k) '' L.lK =
            range (fun q : aZ =>
              ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.cO
                (q, f q))) →
      ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ ieG ieH : G.f9.carrier,
        ((ieG ∈ L.avK (fun _ => 0) ∧ ieH ∈ L.aOA (fun _ => 0)) ∨
          (ieH ∈ L.avK (fun _ => 0) ∧ ieG ∈ L.aOA (fun _ => 0))) ∧
        ∃ f : ℕ → aZ → ℝ, ∀ k,
          j ≤ sigma k ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f k) ∧
          (∀ q, |f k q| < epsilon⁻¹ / 32) ∧
          (H.aD8 W.iG W.radius W.radius_pos
            W.ac2 G (sigma k)) '' L.lK =
              range (fun q : aZ =>
                ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
                  (q, f k q)) ∧
          H.aD8 W.iG W.radius W.radius_pos
            W.ac2 G (sigma k) ieG ∈
              ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                (f k) ∧
          H.aD8 W.iG W.radius W.radius_pos
            W.ac2 G (sigma k) ieH ∉
              ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                (f k) := by
  classical
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro L j agz bdH
  have hzero (q : aZ) : (0 : ℝ) ∈ Ioo (-L.epsilon⁻¹) L.epsilon⁻¹ :=
    ⟨neg_lt_zero.mpr (inv_pos.mpr L.epsilon_pos), inv_pos.mpr L.epsilon_pos⟩
  obtain ⟨x₀, hx₀⟩ := (L.eP2 _ continuous_const hzero).nonempty
  obtain ⟨x₁, hx₁⟩ := (L.fO0 _ continuous_const hzero).nonempty
  let P := fun k (f : aZ → ℝ) =>
    j ≤ k ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ q, |f q| < epsilon⁻¹ / 32) ∧
      (H.aD8 W.iG W.radius W.radius_pos
        W.ac2 G k) '' L.lK =
          range (fun q : aZ =>
            ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.cO (q, f q))
  let label := fun k (f : aZ → ℝ) =>
    H.aD8 W.iG W.radius W.radius_pos W.ac2 G k x₀ ∈
      ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.avK f
  have adX : ∀ᶠ k in atTop, ∃ f, P k f := by
    filter_upwards [bdH] with k hk
    obtain ⟨hjk, f, hf, ju, aaW⟩ := hk
    exact ⟨f, hjk, hf, ju, aaW⟩
  obtain ⟨sigma, oO, f, hf, agN⟩ :=
    Filter.vd1 P label adX
  have atY (k : ℕ) := H.vln W G L j (sigma k)
    agz (hf k).1 (f k) (hf k).2.1.continuous (hf k).2.2.1 (hf k).2.2.2
    x₀ hx₀ x₁ hx₁
  rcases agN with abH | mo
  · refine ⟨sigma, oO, x₀, x₁, Or.inl ⟨hx₀, hx₁⟩, f, ?_⟩
    intro k
    exact ⟨(hf k).1, (hf k).2.1, (hf k).2.2.1, (hf k).2.2.2,
      abH k, (atY k).mp (abH k)⟩
  · refine ⟨sigma, oO, x₁, x₀, Or.inr ⟨hx₀, hx₁⟩, f, ?_⟩
    intro k
    refine ⟨(hf k).1, (hf k).2.1, (hf k).2.2.1, (hf k).2.2.2, ?_, mo k⟩
    by_contra hnot
    exact mo k ((atY k).mpr hnot)
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 1600000 in
theorem vlr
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
          ∀ (_D₀ : aO G.adP) (q : G.f9.carrier)
            (U : Set G.f9.carrier), IsOpen U → q ∈ U →
            Nonempty (oUL G.adP U q) := by
  obtain ⟨l8, hpos, cQ, hsource⟩ :=
    vlJ P
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H T hepsilon A1 hA1 phi jw G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀ q U hU hq
  obtain ⟨D, L, aKe⟩ := hsource H T hepsilon A1 hA1 phi jw G D₀ q
  have hcenter : extChartAt (𝓡 3) q q ∈ D.aUA := mem_ball_self D.radius_pos
  have htarget : D.aUA ⊆ (extChartAt (𝓡 3) q).target :=
    D.dRE.trans (ball_subset_closedBall.trans D.target)
  exact vmE G.adP q
    D.aUA D.bje hcenter htarget ((D₀.aF q)⁻¹ / 8)
    (by linarith [D.iO]) L.flow L.gyN aKe hU hq
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
open Uniqueness
local notation "V" => EuclideanSpace ℝ (Fin 3)
@[instance_reducible] private noncomputable def xbD :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
attribute [local instance] xbD
@[instance_reducible] private noncomputable def xbE :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
attribute [local instance] xbE
theorem pAi
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∃ u v : TangentSpace (𝓡 3) L.limit.base,
      (L.limit.flow.metric 0).inner L.limit.base u u = 1 ∧
      (L.limit.flow.metric 0).inner L.limit.base v v = 1 ∧
      (L.limit.flow.metric 0).inner L.limit.base u v = 0 ∧
      (L.limit.flow.connection 0).jW L.limit.base u v u v = 0 := by
  classical
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  let q := L.limit.base
  let c := extChartAt (𝓡 3) (show L.limit.carrier.carrier from q)
  let p := c q
  have hp : p ∈ c.target := mem_extChartAt_target (show L.limit.carrier.carrier from q)
  have hcp : c.symm p = q :=
    c.left_inv (mem_extChartAt_source (show L.limit.carrier.carrier from q))
  have hKU : ({p} : Set V) ⊆ {z | z ∈ c.target ∧ c.symm z ∈ L.exhaustion.space 0} := by
    rintro z rfl
    refine ⟨hp, ?_⟩
    rw [hcp]
    exact L.exhaustion.aKG 0
  have hc (z : V) (hz : z ∈ c.target) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm (n := ∞)
      (show L.limit.carrier.carrier from q)).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3)
          (show L.limit.carrier.carrier from q)).mem_nhds hz)
  have hci (z : V) (hz : z ∈ c.target) :
      (mfderiv (𝓡 3) (𝓡 3) c.symm z).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm
        (I := 𝓡 3) (x := (show L.limit.carrier.carrier from q)) hz
  obtain ⟨g, D, hcoeff, _hnorm⟩ := gGJ
    (L.limit.flow.metric 0) (L.limit.flow.connection 0) c.symm
    (isOpen_extChartAt_target (show L.limit.carrier.carrier from q)) hp hc hci
  let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
  let hQ k := (afJ P E t x ht hR).aez (L.subsequence k)
  let G k := M13.ado (E.flow.metric (t (L.subsequence k))) (Q k) (hQ k)
  let B (k : ℕ) (a b : Fin 3) (z : V) :=
    bGk E.flow.base.flow L.limit.rS
      (t (L.subsequence k)) (Q k)
      (fun w => ((L.embedding k).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ w).val) q a b (0, z)
  let H (a b : Fin 3) (z : V) :=
    (L.limit.flow.metric 0).c7 c.symm z
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)
  have aF3 : ∀ᶠ k in atTop, x (L.subsequence k) ≠ 0 := by
    filter_upwards [(hd.comp L.ahP.tendsto_atTop).eventually
      (eventually_gt_atTop 0)] with k hk
    intro heq
    have hzero : (E.flow.metric (t (L.subsequence k))).edist 0 (x (L.subsequence k)) = 0 := by
      rw [heq]
      exact @edist_self cZ
        (E.flow.metric (t (L.subsequence k))).toEMetricSpace.toPseudoEMetricSpace 0
    have hfalse := hk
    simp only [Function.comp_apply, hzero, ENNReal.toReal_zero, zero_mul,
      lt_self_iff_false] at hfalse
  have hreal : ∀ᶠ k : ℕ in atTop,
      ∃ gd : Σ g' : RiemannianMetric 3 V, aO g' × V × V,
        (∀ᶠ z in 𝓝 p, ∀ a b : Fin 3,
          gd.1.jd z (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b) = B k a b z) ∧
        gd.1.inner p gd.2.2.1 gd.2.2.1 = 1 ∧ gd.1.inner p gd.2.2.2 gd.2.2.2 = 1 ∧
        gd.1.inner p gd.2.2.1 gd.2.2.2 = 0 ∧
        gd.2.1.jW p gd.2.2.1 gd.2.2.2 gd.2.2.1 gd.2.2.2 =
          a0W (G k) ‖x (L.subsequence k)‖ /
            ai8 (G k) ‖x (L.subsequence k)‖ := by
    filter_upwards [aF3] with k hk
    have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
    have hpU : c.symm p ∈ L.exhaustion.space k := by
      rw [hcp]
      exact L.exhaustion.aKG k
    have hbase : ((L.embedding k).forward 0 hzero (c.symm p)).val = x (L.subsequence k) := by
      rw [hcp]
      exact congrArg (fun z : (aNe E.flow.base.flow).point => z.2.val)
        (L.ay7 k _)
    obtain ⟨gk, Dk, uk, vk, hco, xbF, fSO, horth, hvalue⟩ :=
      xbG E.flow.base.flow (L.embedding k)
        (L.exhaustion.ak0 k) hzero ((L.embedding k).forward 0 hzero q).property
        (E.apb (t (L.subsequence k)) (ht (L.subsequence k))) q hp hpU
        (by change ((L.embedding k).forward 0 hzero (c.symm p)).val ≠ 0; rwa [hbase])
    refine ⟨⟨gk, Dk, uk, vk⟩, hco, xbF, fSO, horth, ?_⟩
    change Dk.jW p uk vk uk vk =
      a0W (G k) ‖((L.embedding k).forward 0 hzero (c.symm p)).val‖ /
        ai8 (G k) ‖((L.embedding k).forward 0 hzero (c.symm p)).val‖ at hvalue
    rwa [hbase] at hvalue
  obtain ⟨gd, hgd⟩ := hreal.choice
  have eUt (a b : Fin 3) :
      (fun z => g.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 p] H a b := by
    filter_upwards [hcoeff] with z hz
    exact congrArg (fun A : V →L[ℝ] V →L[ℝ] ℝ =>
      A (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) hz
  have qO (r : ℕ) : Tendsto
      (fun k => iteratedFDeriv ℝ r (gd k).1.jd p) atTop
        (𝓝 (iteratedFDeriv ℝ r g.jd p)) := by
    apply jRm
    intro a b
    rw [(eUt a b).iteratedFDeriv ℝ r |>.self_of_nhds]
    have zL : Tendsto (fun k => iteratedFDeriv ℝ r (B k a b) p -
        iteratedFDeriv ℝ r (H a b) p) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro eta jh
      obtain ⟨N, _, hN⟩ := gGx P E t x ht hR L q
        0 r {p} isCompact_singleton hKU eta jh
      filter_upwards [eventually_ge_atTop N] with k hk
      have hnk := hN k hk a b p (mem_singleton _)
      change ‖iteratedFDeriv ℝ r (B k a b) p - iteratedFDeriv ℝ r (H a b) p‖ < eta at hnk
      simpa only [dist_zero_right] using hnk
    have nQ : Tendsto (fun k => iteratedFDeriv ℝ r (B k a b) p) atTop
        (𝓝 (iteratedFDeriv ℝ r (H a b) p)) := by
      simpa only [sub_add_cancel, zero_add] using zL.add_const (iteratedFDeriv ℝ r (H a b) p)
    apply nQ.congr'
    filter_upwards [hgd] with k hk
    have heq : (fun z => (gd k).1.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 p] B k a b :=
      hk.1.mono (fun z hz => hz a b)
    exact ((heq.iteratedFDeriv ℝ r).self_of_nhds).symm
  have kq : Tendsto (fun k => (gd k).2.1.jW p
      (gd k).2.2.1 (gd k).2.2.2 (gd k).2.2.1 (gd k).2.2.2) atTop (𝓝 0) := by
    apply (pAh P E t x ht hR hd L).congr'
    exact hgd.mono (fun _ hk => hk.2.2.2.2.symm)
  obtain ⟨u, v, hu, hv, huv, hzero⟩ := xaz
    (fun k => (gd k).2.1) D (fun _ => p) p (fun r _ => qO r)
    (fun k => (gd k).2.2.1) (fun k => (gd k).2.2.2)
    (hgd.mono (fun _ hk => ⟨hk.2.1, hk.2.2.1, hk.2.2.2.1⟩)) kq
  have hm : ∀ᶠ z in 𝓝 p, ∀ a b : V, g.inner z a b =
      (L.limit.flow.metric 0).inner (c.symm z)
        (mfderiv (𝓡 3) (𝓡 3) c.symm z a) (mfderiv (𝓡 3) (𝓡 3) c.symm z b) := by
    filter_upwards [hcoeff] with z hz a b
    exact congrArg (fun B : V →L[ℝ] V →L[ℝ] ℝ => B a b) hz
  have hi : ∀ᶠ z in 𝓝 p, (mfderiv (𝓡 3) (𝓡 3) c.symm z).IsInvertible :=
    Filter.mem_of_superset
      ((isOpen_extChartAt_target (show L.limit.carrier.carrier from q)).mem_nhds hp) hci
  refine ⟨mfderiv (𝓡 3) (𝓡 3) c.symm p u, mfderiv (𝓡 3) (𝓡 3) c.symm p v, ?_, ?_, ?_, ?_⟩
  · have h := (hm.self_of_nhds u u).symm.trans hu
    rwa [hcp] at h
  · have h := (hm.self_of_nhds v v).symm.trans hv
    rwa [hcp] at h
  · have h := (hm.self_of_nhds u v).symm.trans huv
    rwa [hcp] at h
  · have h := (D.cqU
      (L.limit.flow.connection 0) (hc p hp) hi hm u v u v).symm.trans hzero
    rwa [hcp] at h
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.lN
theorem xa3 (A epsilon : ℝ) (hA : 0 ≤ A)
    (he : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ d : ℝ, 0 < d → d ≤ delta →
      ∀ (g : RiemannianMetric 3 cZ) (_D : aO g),
        (∀ B : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          ∀ x u v : cZ,
            g.inner (aav B x)
              (mfderiv (𝓡 3) (𝓡 3) (aav B) x u)
              (mfderiv (𝓡 3) (𝓡 3) (aav B) x v) = g.inner x u v) →
        ∀ (x : cZ) (N : ah5 d⁻¹ x),
          acF d 0 (oP g N.coordinate) →
          ∀ c : ℝ, ∀ hc : 0 < c, c < 2 →
            ∃ hcl : c * epsilon⁻¹ ≤ d⁻¹,
              (∀ y ∈ (N.dqm c epsilon⁻¹ hc (inv_pos.mpr he) hcl).carrier,
                A + 5 < (g.edist 0 y).toReal) ∧
              Disjoint (N.dqm c epsilon⁻¹ hc (inv_pos.mpr he) hcl).carrier
                {y | g.edist 0 y ≤ ENNReal.ofReal (A + 4)} := by
  obtain ⟨xdo, jRM, htip⟩ := pzU
  let K := 4 * (A + epsilon⁻¹ + 6)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨min xdo (min (1 / 24) K⁻¹),
    lt_min jRM (lt_min (by norm_num) (inv_pos.mpr hK)), ?_⟩
  intro d hd hdd g D nY x N lZ c hc hc2
  have aZL : d ≤ 1 / 24 :=
    hdd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdK : d ≤ K⁻¹ :=
    hdd.trans ((min_le_right _ _).trans (min_le_right _ _))
  have atN : K ≤ d⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hd hdK
  have bdi : 0 < epsilon⁻¹ := inv_pos.mpr he
  have aMU : A + 5 < (d⁻¹ / 2 - 2 * epsilon⁻¹) / 2 := by
    dsimp [K] at atN
    linarith only [atN]
  have hL : 2 * epsilon⁻¹ < d⁻¹ / 2 := by linarith only [aMU, hA]
  have hcL : c * epsilon⁻¹ < 2 * epsilon⁻¹ := mul_lt_mul_of_pos_right hc2 bdi
  have hcl : c * epsilon⁻¹ ≤ d⁻¹ :=
    (hcL.trans hL).le.trans (half_le_self (inv_pos.mpr hd).le)
  have dEL := htip d hd (hdd.trans (min_le_left _ _)) g D nY x N lZ
  have aby : ∀ y ∈
      (N.dqm c epsilon⁻¹ hc (inv_pos.mpr he) hcl).carrier,
      A + 5 < (g.edist 0 y).toReal := by
    intro y hy
    rw [N.xdp] at hy
    have jRH : |(N.inverse y).2| ≤ 2 * epsilon⁻¹ :=
      ((abs_lt.mpr hy.2.2).trans hcL).le
    have hball := N.w92 g hd aZL
      (show (0 : ℝ) ∈ Icc (-1) 0 by constructor <;> norm_num)
      hL (half_lt_self (inv_pos.mpr hd)) lZ hy.1 jRH
    have hnot : ¬g.edist y 0 < ENNReal.ofReal ((d⁻¹ / 2 - 2 * epsilon⁻¹) / 2) :=
      fun h => dEL (hball h)
    have hsymm : g.edist y 0 = g.edist 0 y :=
      @edist_comm cZ g.toEMetricSpace.toPseudoEMetricSpace y 0
    rw [hsymm] at hnot
    exact aMU.trans_le
      ((ENNReal.ofReal_le_iff_le_toReal (g.edist_ne_top 0 y)).mp (le_of_not_gt hnot))
  refine ⟨hcl, aby, disjoint_left.mpr ?_⟩
  intro y hy hclosed
  have cTi : (g.edist 0 y).toReal ≤ A + 4 := by
    exact (ENNReal.toReal_le_toReal (g.edist_ne_top 0 y) ENNReal.ofReal_ne_top).mpr
      hclosed |>.trans_eq (ENNReal.toReal_ofReal (by linarith only [hA]))
  have hm := aby y hy
  linarith only [cTi, hm]
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.Uniqueness
theorem pAS
    (g : RiemannianMetric 3 cZ)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    (hcomplete : mC g) (r : ℝ) :
    avv g nY hcomplete (acJ g r) =
      arC g r := by
  change arC g ((aAl g nY hcomplete).symm
    ((aAl g nY hcomplete) r)) = _
  rw [OrderIso.symm_apply_apply]
end PoincareMT.lN.Uniqueness
namespace PoincareMT.lN.aiF
open Uniqueness
theorem pz6
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
    let hQ k := (afJ P E t x ht hR).aez (L.subsequence k)
    let G (k : ℕ) : RiemannianMetric 3 cZ :=
      M13.ado (E.flow.metric (t (L.subsequence k))) (Q k) (hQ k)
    let alH k := b6S
      (E.apb (t (L.subsequence k)) (ht _)) (Q k) (hQ k)
    let hc k := cCc (E.flow.metric (t (L.subsequence k)))
      (E.complete (t (L.subsequence k)) (ht _)) (Q k) (hQ k)
    let a k := acJ (G k) ‖x (L.subsequence k)‖
    Tendsto a atTop atTop ∧ Tendsto (fun k =>
      avv (G k) (alH k) (hc k) (a k) ^ 2) atTop (𝓝 2) := by
  dsimp only
  let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ (k : ℕ) : 0 < Q k :=
    (afJ P E t x ht hR).aez (L.subsequence k)
  let G (k : ℕ) : RiemannianMetric 3 cZ :=
    M13.ado (E.flow.metric (t (L.subsequence k))) (Q k) (hQ k)
  have alH k := b6S
    (E.apb (t (L.subsequence k)) (ht _)) (Q k) (hQ k)
  have hc k := cCc (E.flow.metric (t (L.subsequence k)))
    (E.complete (t (L.subsequence k)) (ht _)) (Q k) (hQ k)
  constructor
  · apply (hd.comp L.ahP.tendsto_atTop).congr'
    filter_upwards [] with k
    have hh := M13.b0d (E.flow.metric (t (L.subsequence k))) (G k)
      (Diffeomorph.refl (𝓡 3) cZ ∞) (Q k) (hQ k)
      (M13.aNS _ (Q k) (hQ k)) 0 (x (L.subsequence k))
    have hn : 0 ≤ acJ (G k) ‖x (L.subsequence k)‖ := by
      simpa only [aXq] using
        (aRr (G k)).monotone (norm_nonneg (x (L.subsequence k)))
    change (G k).edist 0 (x (L.subsequence k)) = _ at hh
    have h := congrArg ENNReal.toReal hh
    rw [dql (G k) (alH k) (hc k) P,
      ENNReal.toReal_ofReal hn, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
    rw [show Q k = (E.flow.connection (t (L.subsequence k))).aF
      (x (L.subsequence k)) from cCa P E t x ht hR (L.subsequence k)] at h
    exact (mul_comm _ _).trans h.symm
  · have h := xaK P E t x ht hR hd L
    apply h.congr'
    filter_upwards [] with k
    rw [pAS, iuc, mul_pow,
      Real.sq_sqrt (hQ k).le]
    rw [show Q k = (E.flow.connection (t (L.subsequence k))).aF
      (x (L.subsequence k)) from cCa P E t x ht hR (L.subsequence k)]
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
theorem w8N (q₀ : aZ) (a b length : ℝ)
    (hb : 0 < b) (hl : 0 < length) (hinner : 0 < a - b * length)
    (z : amy) (hz : z.2 ∈ Ioo (-length) length)
    (v w : aiK z) :
    oP g
      (fmw g nY hcomplete q₀ a b length
        hb hl hinner).coordinate z v w =
      avv g nY hcomplete (a + b * z.2) ^ 2 *
        inner ℝ
          (mvfderiv (𝓡 2) (fun p : aZ => p.val) z.1 v.1)
          (mvfderiv (𝓡 2) (fun p : aZ => p.val) z.1 w.1) +
        b ^ 2 * v.2 * w.2 := by
  let F := gGm g nY hcomplete
  let N := jRv q₀ a b length hb hl hinner
  have jU := N.av5.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ z.1, hz⟩)
  have hchain := mfderiv_comp z
    (F.symm.contMDiff.mdifferentiable (by simp) (N.coordinate z))
    (jU.mdifferentiableAt (by simp))
  have d7 : oP g (F.symm ∘ N.coordinate) z v w =
      oP (dUk g nY hcomplete)
        N.coordinate z v w := by
    change g.inner (F.symm (N.coordinate z))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (F.symm ∘ N.coordinate) z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (F.symm ∘ N.coordinate) z w) = _
    rw [hchain]
    change g.inner (a9i g nY hcomplete (N.coordinate z))
      (mfderiv (𝓡 3) (𝓡 3) (a9i g nY hcomplete)
        (N.coordinate z) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.coordinate z v))
      (mfderiv (𝓡 3) (𝓡 3) (a9i g nY hcomplete)
        (N.coordinate z) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.coordinate z w)) = _
    rw [mfderiv_eq_fderiv]
    exact (gGn g nY hcomplete _ _ _).symm
  have hr : 0 < a + b * z.2 := by
    have h := mul_lt_mul_of_pos_left hz.1 hb
    linarith
  exact d7.trans (xbg g nY hcomplete a b z hr v w)
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.lN
open Uniqueness
theorem w9N
    {epsilon : ℝ} {x : cZ} (N : ah5 epsilon⁻¹ x)
    (g : RiemannianMetric 3 cZ) (he : 0 < epsilon)
    (aZV : epsilon ≤ 1 / 24)
    (lZ : acF epsilon 0 (oP g N.coordinate))
    (htip : (0 : cZ) ∉ N.carrier) :
    epsilon⁻¹ / 4 ≤ (g.edist 0 x).toReal := by
  have uj : 0 < epsilon⁻¹ := inv_pos.mpr he
  have hball := N.pzP g he aZV
    (show (0 : ℝ) ∈ Icc (-1) 0 by constructor <;> norm_num)
    (half_pos uj) (half_lt_self uj) lZ
  have hnot : ¬g.edist x 0 < ENNReal.ofReal (epsilon⁻¹ / 4) := by
    intro h
    apply htip
    apply hball
    change g.edist x 0 < ENNReal.ofReal (epsilon⁻¹ / 2 / 2)
    convert h using 2
    ring
  have hsymm : g.edist x 0 = g.edist 0 x :=
    @edist_comm cZ g.toEMetricSpace.toPseudoEMetricSpace x 0
  rw [hsymm] at hnot
  exact (ENNReal.ofReal_le_iff_le_toReal (g.edist_ne_top 0 x)).mp (le_of_not_gt hnot)
theorem w9O :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      ∀ (atlas : a4w) (g : RiemannianMetric 3 cZ)
        (D : aO g),
        (∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          ∀ x u v : cZ,
            g.inner (aav A x)
              (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
              (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v) →
        ∀ N : ev2 atlas g D epsilon,
          epsilon⁻¹ / 4 ≤ (g.edist 0 N.center).toReal *
            Real.sqrt (D.aF N.center) := by
  obtain ⟨delta, hdelta, htip⟩ := pzU
  refine ⟨min delta (1 / 24), lt_min hdelta (by norm_num), ?_⟩
  intro epsilon he aZV atlas g D nY N
  let Q := D.aF N.center
  let G : RiemannianMetric 3 cZ := M13.ado g Q N.ahx
  let DG := M13.aol D Q N.ahx
  have lZ : acF epsilon 0 (oP G N.patch.coordinate) :=
    N.close
  have dEL := htip epsilon he (aZV.trans (min_le_left _ _)) G DG
    (b6S nY Q N.ahx) N.center N.patch lZ
  have hd := w9N N.patch G he
    (aZV.trans (min_le_right _ _)) lZ dEL
  have jg := M13.b0d g G
    (Diffeomorph.refl (𝓡 3) cZ ∞) Q N.ahx
    (M13.aNS g Q N.ahx) 0 N.center
  change G.edist 0 N.center = _ at jg
  rw [jg, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hd
  simpa only [mul_comm] using hd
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
private theorem w9C (A : Set V) :
    m7 (RiemannianMetric.aFI 3) A = volume A := by
  have hiso : @Isometry V V inferInstance
      (RiemannianMetric.aFI 3).toEMetricSpace.toPseudoEMetricSpace id := by
    intro x y
    exact RiemannianMetric.epf x y
  have dDH := @Isometry.hausdorffMeasure_image V V
    (inferInstance : EMetricSpace V) (RiemannianMetric.aFI 3).toEMetricSpace
    inferInstance inferInstance inferInstance inferInstance id (3 : ℝ) hiso
    (Or.inl (by norm_num)) A
  simp only [image_id] at dDH
  change aO1 3 *
    @Measure.hausdorffMeasure V (RiemannianMetric.aFI 3).toEMetricSpace
      inferInstance inferInstance (3 : ℝ) A = _
  rw [dDH]
  simpa only [Measure.smul_apply, smul_eq_mul, Nat.cast_ofNat] using
    congrArg (fun mu : Measure V => mu A) (M10.euclideanVolumeCalibration_smul_hausdorff 3)
variable (g : RiemannianMetric 3 V) (D : aO g)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : V,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g) (hsec : D.ahW)
include D hsec nY hcomplete
theorem w9D (P : aov)
    {R m r : ℝ} (hR : 0 < R) (hm0 : 0 < m) (hr : 0 ≤ r)
    (hm : m ≤ avv g nY hcomplete R / R)
    (y : V) (hball : g.ball y r ⊆ g.ball 0 R) :
    ENNReal.ofReal (m ^ 3 * (Real.pi * 4 / 3) * r ^ 3) ≤
      m7 g (g.ball y r) := by
  let phi := (gGm g nY hcomplete).symm.toPartialDiffeomorph
  let A := Metric.ball (dqi g y) r
  have himage : phi '' A ⊆ g.ball y r := by
    rintro z ⟨u, hu, rfl⟩
    change g.edist y (a9i g nY hcomplete u) < ENNReal.ofReal r
    have h := pz4 g D nY hcomplete hsec
      (dqi g y) u
    rw [jRe] at h
    apply h.trans_lt
    rw [edist_dist, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (dist_nonneg : 0 ≤ dist u _)).mpr hu
  have hAU : A ⊆ Metric.ball (0 : V) R := by
    intro u hu
    have h := hball (himage (mem_image_of_mem phi hu))
    change a9i g nY hcomplete u ∈ g.ball 0 R at h
    rw [← jRE g nY hcomplete P R] at h
    obtain ⟨v, hv, heq⟩ := h
    have heq' := congrArg (dqi g) heq
    simp only [lRO] at heq'
    exact heq' ▸ hv
  have z9 := pzs
    (RiemannianMetric.aFI 3) g phi Metric.isOpen_ball
    (fun _ _ => mem_univ _) (inv_nonneg.mpr hm0.le) (fun u hu v => by
      rw [RiemannianMetric.dMG]
      have huR : ‖u‖ ≤ R :=
        (by simpa only [Metric.mem_ball, dist_zero_right] using hu : ‖u‖ < R).le
      have h := w9E
        g D nY hcomplete hsec hR hm0.le hm huR v
      have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hm0.le)
      rw [← mul_assoc, inv_mul_cancel₀ hm0.ne', one_mul] at hh
      convert! hh using 1) Metric.isOpen_ball hAU
  rw [w9C] at z9
  have hbound : volume A ≤ ENNReal.ofReal (m⁻¹ ^ 3) *
      m7 g (g.ball y r) :=
    z9.trans (mul_le_mul' le_rfl (measure_mono himage))
  have hcancel : ENNReal.ofReal (m ^ 3) * ENNReal.ofReal (m⁻¹ ^ 3) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hm0.le _), ← mul_pow,
      mul_inv_cancel₀ hm0.ne', one_pow, ENNReal.ofReal_one]
  have abK := mul_le_mul' (le_refl (ENNReal.ofReal (m ^ 3))) hbound
  rw [← mul_assoc, hcancel, one_mul] at abK
  change ENNReal.ofReal (m ^ 3) * volume (Metric.ball _ r) ≤ _ at abK
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr] at abK
  convert! abK using 1
  rw [← ENNReal.ofReal_mul (pow_nonneg hr _),
    ← ENNReal.ofReal_mul (pow_nonneg hm0.le _)]
  congr 1
  ring
end PoincareMT.lN.Uniqueness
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
  (hcomplete : mC g) (P : aov)
include nY hcomplete P
theorem xaR (q₀ : aZ) (a b length : ℝ)
    (hb : 0 < b) (hl : 0 < length) (hinner : 0 < a - b * length) :
    frontier (closure (g.ball 0 a)) =
      (fmw g nY hcomplete q₀ a b length
        hb hl hinner).fUu := by
  have ha : 0 < a := by nlinarith only [hinner, mul_pos hb hl]
  have hr : 0 < (aAl g nY hcomplete).symm a := by
    simpa only [ddc] using
      (aAl g nY hcomplete).symm.strictMono ha
  rw [fWt g nY hcomplete P ha,
    frontier_closedBall 0 hr.ne', w8x]
theorem xaS (q₀ : aZ)
    (a b b' length : ℝ) (hb' : 0 < b') (hl : 0 < length)
    (hinner : 0 < (a - b * length) - b' * length) (oM : b' < 2 * b) :
    (fmw g nY hcomplete q₀
      (a - b * length) b' length hb' hl hinner).carrier ⊆ g.ball 0 (a + b * length) := by
  rw [lSH]
  intro x hx
  have hs : 0 ≤ acJ g ‖x‖ := by
    simpa only [aXq] using
      (aRr g).monotone (norm_nonneg x)
  change g.edist 0 x < ENNReal.ofReal (a + b * length)
  rw [dql g nY hcomplete P,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs]
  have oT := mul_lt_mul_of_pos_right oM hl
  linarith only [hx.2, oT]
theorem xaT {s : ℝ} (hs : 0 < s)
    {x : cZ} (hx : acJ g ‖x‖ < s) :
    x ∈ interior (closure (g.ball 0 s)) := by
  have hr : 0 < (aAl g nY hcomplete).symm s := by
    simpa only [ddc] using
      (aAl g nY hcomplete).symm.strictMono hs
  rw [fWt g nY hcomplete P hs,
    interior_closedBall 0 hr.ne', mem_ball, dist_zero_right]
  change (aAl g nY hcomplete) ‖x‖ < s at hx
  have h := (aAl g nY hcomplete).symm.strictMono hx
  simpa only [OrderIso.symm_apply_apply] using h
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
open Uniqueness
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem lSD (g : RiemannianMetric 3 V)
    {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => aCS g ‖y‖ / arC g ‖y‖) x := by
  have hr : ContDiffAt ℝ ∞ (fun y : V => ‖y‖) x := contDiffAt_norm ℝ hx
  have ha := ((dEG g).contDiffAt.comp x hr).sqrt
    (a1W g ‖x‖).ne'
  have hb := ((b2l g).contDiffAt.comp x hr).sqrt
    (az8 g ‖x‖).ne'
  have hA := ((lRd g (norm_pos_iff.mpr hx)).1).comp x hr
  exact ((ha.mul (contDiffAt_const.add ((hr.pow 2).mul hA))).div hb
    (cTf g ‖x‖).ne').div (hr.mul ha)
      (cnw g (norm_pos_iff.mpr hx)).ne'
theorem gGI
    (G : RiemannianMetric 3 V) {f : V → V} {x : V}
    (hf : ContDiffAt ℝ ∞ f x) (hinv : (fderiv ℝ f x).IsInvertible)
    (hzero : f x ≠ 0) :
    ContDiffAt ℝ ∞ (pullback ℝ f (azz G)) x := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have hi := hinv.contDiffAt_map_inverse.comp x hd
  exact hi.clm_apply ((lTc G hzero).comp x hf)
noncomputable def pAB {g : RiemannianMetric 3 V}
    (D : aO g) (x : V) :=
  (g.jd x,
    (abq.aaZ g.jd x,
      eUv D x))
theorem xbI
    {g G : RiemannianMetric 3 V} (D : aO g) (DG : aO G)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : V,
        G.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = G.inner x u v)
    {f : V → V} {x : V}
    (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : V,
      g.inner y u v = G.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y u) (mfderiv (𝓡 3) (𝓡 3) f y v))
    (hzero : f x ≠ 0) :
    let Z := pullback ℝ f (azz G)
    eUv D x (Z x) (Z x) / 2 =
      a0W G ‖f x‖ / ai8 G ‖f x‖ := by
  let Y := mpullback (𝓡 3) (𝓡 3) f (azz G)
  have hi := hinv.self_of_nhds
  have hcancel : mfderiv (𝓡 3) (𝓡 3) f x (Y x) = azz G (f x) :=
    hi.self_apply_inverse _
  have h := D.ewE DG hf hinv d7 (Y x) (Y x)
  rw [hcancel, w8B DG nY hzero] at h
  have he : D.e4 x (pullback ℝ f (azz G) x)
      (pullback ℝ f (azz G) x) =
        2 * a0W G ‖f x‖ / ai8 G ‖f x‖ := by
    simpa only [Y, mpullback_eq_pullback] using! h
  have hdiv := congrArg (fun r : ℝ => r / 2) he
  calc
    _ = (2 * a0W G ‖f x‖ / ai8 G ‖f x‖) / 2 := by
      simpa only [w9K] using! hdiv
    _ = _ := by ring
theorem xao
    {g G : RiemannianMetric 3 V} (D : aO g) (DG : aO G)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : V,
        G.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = G.inner x u v)
    {f : V → V} {x : V}
    (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : V,
      g.inner y u v = G.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y u) (mfderiv (𝓡 3) (𝓡 3) f y v))
    (hzero : f x ≠ 0) :
    let Z := pullback ℝ f (azz G)
    let a := fun y => aCS G ‖f y‖ / arC G ‖f y‖
    HasFDerivAt (fun y => (Z y, a y))
      (jRt (pAB D x, (Z x, a x))) x := by
  let Z := pullback ℝ f (azz G)
  let a := fun y => aCS G ‖f y‖ / arC G ‖f y‖
  have hfE := contMDiffAt_iff_contDiffAt.mp hf
  have hi : (fderiv ℝ f x).IsInvertible := by
    simpa only [mfderiv_eq_fderiv] using hinv.self_of_nhds
  have hZ := gGI G hfE hi hzero
  have hZa := hZ.differentiableAt (by simp)
  have ha := xbl nY
    (hfE.differentiableAt (by simp)) hinv.self_of_nhds d7.self_of_nhds hzero
  have hr := xbI D DG nY hf hinv d7 hzero
  have hdZ : fderiv ℝ Z x =
      a x • (ContinuousLinearMap.id ℝ V - (g.jd x (Z x)).smulRight (Z x)) -
        (abq.aaZ g.jd x).flip (Z x) := by
    apply ContinuousLinearMap.ext
    intro w
    have hc := xbk D DG nY hf hinv d7 hzero w
    change D.connection Z x w = _ at hc
    rw [D.buP hZa] at hc
    have kN : abq.aaZ g.jd x w (Z x) =
        D.aeZ w (Z x) x :=
      (D.bbL x w (Z x)).symm
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, kN]
    change @Eq V _ _ at hc ⊢
    exact eq_sub_iff_add_eq.mpr hc
  have hpair := hZa.hasFDerivAt.prodMk ha
  apply hpair.congr_fderiv
  dsimp only [jRt, pAB]
  rw [hdZ, hr]
  rfl
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
open Uniqueness
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem xdB {J : Set ℝ}
    (F : bY 3 cZ J)
    {C : l5} {a Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI (aNe F) C a Q I U)
    (hU : IsOpen U) (hzero : (0 : ℝ) ∈ I) (htime : a + 0 / Q ∈ J)
    (coordinate : V → C.carrier) (hc : ContMDiff (𝓡 3) (𝓡 3) ∞ coordinate)
    (hi : ∀ z, (mfderiv (𝓡 3) (𝓡 3) coordinate z).IsInvertible)
    {z : V} (hz : coordinate z ∈ U) :
    let f : V → cZ := fun y => (e.forward 0 hzero (coordinate y)).val
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ f z ∧ (mfderiv (𝓡 3) (𝓡 3) f z).IsInvertible := by
  let psi := dqj F e hU 0 hzero htime
  let f : C.carrier → cZ := fun y => (e.forward 0 hzero y).val
  have hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (coordinate z) :=
    psi.contMDiffOn_toFun.contMDiffAt (hU.mem_nhds hz)
  have hlocal : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (coordinate z) :=
    ⟨psi, hz, fun _ _ => rfl⟩
  have hfi : (mfderiv (𝓡 3) (𝓡 3) f (coordinate z)).IsInvertible :=
    ⟨hlocal.mfderivToContinuousLinearEquiv (by simp), rfl⟩
  refine ⟨hf.comp z (hc z), ?_⟩
  change (mfderiv (𝓡 3) (𝓡 3) (f ∘ coordinate) z).IsInvertible
  rw [mfderiv_comp z (hf.mdifferentiableAt (by simp))
    ((hc z).mdifferentiableAt (by simp))]
  exact hfi.comp (hi z)
theorem it5
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (coordinate : V → L.limit.rS.carrier)
      (_hc : ContMDiff (𝓡 3) (𝓡 3) ∞ coordinate)
      (_hi : ∀ z, (mfderiv (𝓡 3) (𝓡 3) coordinate z).IsInvertible)
      (K : Set V) (_hK : IsCompact K),
      ∀ᶠ k in atTop,
        let Q := (afJ P E t x ht hR).scale (L.subsequence k)
        let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
        let G := M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
        let f : V → cZ := fun z => ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ (coordinate z)).val
        ∀ z ∈ K,
          (∀ᶠ y in 𝓝 z, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y ∧
            (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible ∧ f y ≠ 0) ∧
          |aCS G ‖f z‖ / arC G ‖f z‖| ≤ 1 := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T3Space L.limit.rS.carrier := L.limit.carrier.t3Space
  have : ConnectedSpace L.limit.rS.carrier := L.limit.connectedSpace
  intro coordinate hc hi K hK
  let H := coordinate '' K
  have hH : IsCompact H := hK.image hc.continuous
  obtain ⟨j, hj⟩ := hH.elim_directed_cover L.exhaustion.space L.exhaustion.ak0
    (fun z _ => by rw [L.exhaustion.bDj]; exact mem_univ z)
    (fun i j => ⟨max i j, L.exhaustion.avu (le_max_left _ _),
      L.exhaustion.avu (le_max_right _ _)⟩)
  let g : RiemannianMetric 3 L.limit.rS.carrier := L.limit.flow.metric 0
  obtain ⟨B, hB⟩ := hH.exists_bound_of_continuousOn
    (g.aSv L.limit.base).continuousOn
  let R := max B 0 + 1
  have hball : H ⊆ g.ball L.limit.base R := by
    intro y hy
    apply (ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top L.limit.base y)).mpr
    have h := hB y hy
    have hl : (g.edist L.limit.base y).toReal ≤ B :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h)
    exact hl.trans_lt ((le_max_left B 0).trans_lt (lt_add_of_pos_right _ zero_lt_one))
  filter_upwards [eventually_ge_atTop j,
    pAl P E t x ht hR hd L R 1 zero_lt_one,
    pzM P E t x ht hR hd L R 1 zero_lt_one]
    with k hk aaL hshape
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (afJ P E t x ht hR).aez (L.subsequence k)
  let G : RiemannianMetric 3 cZ :=
    M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  let f : V → cZ := fun z => ((L.embedding k).forward 0 hzero (coordinate z)).val
  have htime := ((L.embedding k).forward 0 hzero L.limit.base).property
  change ∀ z ∈ K,
    (∀ᶠ y in 𝓝 z, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y ∧
      (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible ∧ f y ≠ 0) ∧
    |aCS G ‖f z‖ / arC G ‖f z‖| ≤ 1
  intro z hz
  have hzH : coordinate z ∈ H := ⟨z, hz, rfl⟩
  have hzU : coordinate z ∈ L.exhaustion.space k := L.exhaustion.avu hk (hj hzH)
  have hlocal {y : V} (hy : coordinate y ∈ L.exhaustion.space k) :=
    xdB E.flow.base.flow (L.embedding k)
      (L.exhaustion.ak0 k) hzero htime coordinate hc hi hy
  have hne : f z ≠ 0 := (aaL (coordinate z) (hball hzH)).1
  have b0m := (hc z).continuousAt.preimage_mem_nhds
    ((L.exhaustion.ak0 k).mem_nhds hzU)
  have xdC := (hlocal hzU).1.continuousAt.preimage_mem_nhds
    (isOpen_compl_singleton.mem_nhds hne)
  refine ⟨?_, hshape (coordinate z) (hball hzH)⟩
  filter_upwards [b0m, xdC] with y hy hny
  exact ⟨(hlocal hy).1, (hlocal hy).2, hny⟩
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e (i : Fin 3) : cZ := EuclideanSpace.single i 1
variable {g₀ : k5} (G : ao0 g₀)
private theorem pyA (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
      (G.flow.metric p.1).inner (p.2 • e 2) (e i) (e i))
      (Ico 0 G.lifetime ×ˢ univ) := by
  have h := bkf.w4L G.flow (e i) (e i)
  have hc : Qa ℝ ∞ (fun p : ℝ × ℝ => (p.1, p.2 • e 2)) :=
    contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)
  exact h.comp hc.contDiffOn (fun _ hp => ⟨hp.1, mem_univ _⟩)
theorem w4M :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ai8 (G.flow.metric p.1) p.2)
      (Ico 0 G.lifetime ×ˢ univ) := pyA G 2
theorem w4N :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => aEZ (G.flow.metric p.1) p.2)
      (Ico 0 G.lifetime ×ˢ univ) := pyA G 0
theorem jQY :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => aUO (G.flow.metric p.1) p.2)
      (Ico 0 G.lifetime ×ˢ univ) :=
  (w4M G).sqrt
    (fun p _ => (az8 (G.flow.metric p.1) p.2).ne')
theorem jQ9 :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => arC (G.flow.metric p.1) p.2)
      (Ico 0 G.lifetime ×ˢ univ) :=
  contDiffOn_snd.mul ((w4N G).sqrt
    (fun p _ => (a1W (G.flow.metric p.1) p.2).ne'))
noncomputable def eUm (t r : ℝ) : ℝ :=
  -(G.flow.connection t).e4 (r • e 2) (e 2) (e 2) /
    aUO (G.flow.metric t) r
theorem pyd :
    ContDiffOn ℝ ∞ (Function.uncurry (eUm G))
      (Ico 0 G.lifetime ×ˢ univ) := by
  have hc : Qa ℝ ∞ (fun p : ℝ × ℝ => (p.1, p.2 • e 2)) :=
    contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1, p.2 • e 2))
      (Ico 0 G.lifetime ×ˢ univ) (Ico 0 G.lifetime ×ˢ univ) :=
    fun _ hp => ⟨hp.1, mem_univ _⟩
  have hr := (bkf.w4O G.flow (e 2) (e 2)).comp
    hc.contDiffOn hm
  exact hr.neg.div (jQY G)
    (fun p _ => (cTf (G.flow.metric p.1) p.2).ne')
theorem w39 {t : ℝ} (ht : t ∈ Ico 0 G.lifetime)
    (r : ℝ) : HasDerivWithinAt (fun s => aUO (G.flow.metric s) r)
      (eUm G t r) (Ico 0 G.lifetime) t := by
  have h := (G.flow.equation t ht (r • e 2) (e 2) (e 2)).sqrt
    (az8 (G.flow.metric t) r).ne'
  convert! h using 1
  change -(G.flow.connection t).e4 (r • e 2) (e 2) (e 2) /
    Real.sqrt (ai8 (G.flow.metric t) r) =
      -2 * (G.flow.connection t).e4 (r • e 2) (e 2) (e 2) /
        (2 * Real.sqrt (ai8 (G.flow.metric t) r))
  field_simp [(Real.sqrt_pos.mpr (az8 (G.flow.metric t) r)).ne']
theorem w4k {t : ℝ} (ht : t ∈ Ico 0 G.lifetime)
    (r : ℝ) : HasDerivWithinAt (fun s => arC (G.flow.metric s) r)
      (-r * (G.flow.connection t).e4 (r • e 2) (e 0) (e 0) /
        Real.sqrt (aEZ (G.flow.metric t) r)) (Ico 0 G.lifetime) t := by
  have h := ((G.flow.equation t ht (r • e 2) (e 0) (e 0)).sqrt
    (a1W (G.flow.metric t) r).ne').const_mul r
  convert! h using 1
  change -r * (G.flow.connection t).e4 (r • e 2) (e 0) (e 0) /
      Real.sqrt (aEZ (G.flow.metric t) r) =
    r * (-2 * (G.flow.connection t).e4 (r • e 2) (e 0) (e 0) /
      (2 * Real.sqrt (aEZ (G.flow.metric t) r)))
  field_simp [(Real.sqrt_pos.mpr (a1W (G.flow.metric t) r)).ne']
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g) (D : aO g)
  (hsec : D.ahW)
include D hsec
theorem w4D {K : ℝ}
    (hK : ∀ x, D.iQ x ≤ K) (s : ℝ) :
    cuW g nY hcomplete s ∈ Icc (-2 * K) 0 := by
  have hp (r : ℝ) (hr : 0 < r) :
      cuW g nY hcomplete r ∈ Icc (-2 * K) 0 := by
    let a := (aAl g nY hcomplete).symm r
    have ha : 0 < a := chC g nY hcomplete hr
    obtain ⟨u, v, hu, hv, huv, hc⟩ := pyt D nY ha
    have hn := (D.dMz
      (a • EuclideanSpace.single (2 : Fin 3) 1) u v).trans (hK _)
    simp only [aO.oH, hu, hv, huv, one_mul,
      zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero, div_one] at hn
    rw [hc] at hn
    have hpos := div_nonneg (gGk D nY hsec ha)
      (az8 g a).le
    rw [pyc g nY hcomplete hr]
    change -2 * K ≤ -2 * (a0W g a / ai8 g a) ∧ _
    constructor <;> linarith [(abs_le.mp hn).2]
  have hz : cuW g nY hcomplete 0 ∈ Icc (-2 * K) 0 := by
    have hc := (jQ3 g nY hcomplete).continuous
    have ht : Tendsto (cuW g nY hcomplete)
        (𝓝[>] 0) (𝓝 (cuW g nY hcomplete 0)) :=
      (hc.tendsto 0).mono_left inf_le_left
    have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0 := self_mem_nhdsWithin
    exact isClosed_Icc.mem_of_tendsto ht (he.mono (fun r hr => hp r hr))
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have h := hp (-s) (neg_pos.mpr hs)
    rwa [pya g nY hcomplete s] at h
  · simpa only [hs] using hz
  · exact hp s hs
private theorem w4E {s : ℝ} (hs : 0 < s) :
    0 ≤ deriv (avv g nY hcomplete) s ∧
      deriv (avv g nY hcomplete) s ≤ 1 ∧
      deriv (deriv (avv g nY hcomplete)) s ≤ 0 := by
  rw [(eUp g nY hcomplete hs).deriv,
    (fWe g nY hcomplete hs).deriv]
  have hr := chC g nY hcomplete hs
  exact ⟨ebQ D nY hsec hcomplete hr,
    itG D nY hsec hr,
    itH D nY hsec hr⟩
theorem w3w {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, D.iQ x ≤ K) (s : ℝ) :
    |cJO g nY hcomplete s| ≤ 10 * (K + 1) := by
  let f := avv g nY hcomplete
  let v := cJO g nY hcomplete
  let a := cuW g nY hcomplete
  have hf : Qa ℝ ∞ f := cbY g nY hcomplete
  have hf1 : Qa ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hv : Qa ℝ ∞ v := w3W g nY hcomplete
  have hdz : deriv f 0 = 1 := (jQ1 g nY hcomplete).deriv
  have hfz : f 0 = 0 := itI g nY hcomplete
  have hvz : v 0 = 0 := w3X g nY hcomplete
  have hacc (r : ℝ) : -2 * K ≤ a r ∧ a r ≤ 0 :=
    w4D g nY hcomplete D hsec hK r
  have hdv (r : ℝ) : deriv v r = a r :=
    (itJ g nY hcomplete r).deriv
  have hsl (r : ℝ) (hr : 0 < r) : 0 ≤ deriv f r ∧ deriv f r ≤ 1 ∧ deriv (deriv f) r ≤ 0 :=
    w4E g nY hcomplete D hsec hr
  have hfpos (r : ℝ) (hr : 0 < r) : 0 < f r :=
    cTg g nY hcomplete hr
  have hfle (r : ℝ) (hr : 0 ≤ r) : f r ≤ r := by
    have hb := (convex_Icc (0 : ℝ) r).image_sub_le_mul_sub_of_deriv_le
      hf.continuous.continuousOn (hf.differentiable (by simp)).differentiableOn
      (fun x hx => (hsl x
        (show x ∈ Ioo 0 r from by simpa only [interior_Icc] using hx).1).2.1)
      0 (left_mem_Icc.mpr hr) r (right_mem_Icc.mpr hr) hr
    simpa only [hfz, sub_zero, one_mul] using hb
  have lRC (r : ℝ) (hr : 0 ≤ r) : -2 * K * r ≤ v r ∧ v r ≤ 0 := by
    have hlo := (convex_Icc (0 : ℝ) r).mul_sub_le_image_sub_of_le_deriv
      hv.continuous.continuousOn (hv.differentiable (by simp)).differentiableOn
      (fun x _ => by rw [hdv]; exact (hacc x).1)
      0 (left_mem_Icc.mpr hr) r (right_mem_Icc.mpr hr) hr
    have hhi := (convex_Icc (0 : ℝ) r).image_sub_le_mul_sub_of_deriv_le
      hv.continuous.continuousOn (hv.differentiable (by simp)).differentiableOn
      (fun x _ => by rw [hdv]; exact (hacc x).2)
      0 (left_mem_Icc.mpr hr) r (right_mem_Icc.mpr hr) hr
    simpa only [hvz, sub_zero, zero_mul] using And.intro hlo hhi
  let d : ℝ := 1 / (2 * (K + 1))
  have hd : 0 < d := one_div_pos.mpr (mul_pos (by norm_num) (by linarith))
  have hd1 : d ≤ 1 := (div_le_one (by positivity : 0 < 2 * (K + 1))).mpr (by linarith)
  have hKd : K * d ≤ 1 / 2 := by
    dsimp only [d]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    field_simp
    nlinarith
  have kJ (r : ℝ) (hr : r ∈ Ioo 0 d) : -K ≤ deriv (deriv f) r := by
    have ha := (hacc r).1
    have he : a r = 2 * deriv (deriv f) r / f r :=
      jQ5 g nY hcomplete hr.1
    rw [he] at ha
    have hh := (le_div_iff₀ (hfpos r hr.1)).mp ha
    have hhf : f r ≤ 1 := (hfle r hr.1.le).trans (hr.2.le.trans hd1)
    nlinarith [mul_nonneg hK0 (sub_nonneg.mpr hhf)]
  have kF (r : ℝ) (hr : r ∈ Icc 0 d) : 1 / 2 ≤ deriv f r := by
    have hb := (convex_Icc (0 : ℝ) d).mul_sub_le_image_sub_of_le_deriv
      hf1.continuous.continuousOn (hf1.differentiable (by simp)).differentiableOn
      (fun x hx => kJ x (by simpa only [interior_Icc] using hx))
      0 (left_mem_Icc.mpr hd.le) r hr hr.1
    rw [sub_zero, hdz] at hb
    nlinarith [mul_le_mul_of_nonneg_left hr.2 hK0]
  have fmn : d / 2 ≤ f d := by
    have hb := (convex_Icc (0 : ℝ) d).mul_sub_le_image_sub_of_le_deriv
      hf.continuous.continuousOn (hf.differentiable (by simp)).differentiableOn
      (fun x hx => kF x (interior_subset hx))
      0 (left_mem_Icc.mpr hd.le) d (right_mem_Icc.mpr hd.le) hd.le
    rw [sub_zero, hfz, sub_zero] at hb
    linarith only [hb]
  have hmono : MonotoneOn f (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0) hf.continuous.continuousOn
      (hf.differentiable (by simp)).differentiableOn
      (fun x hx => (hsl x (interior_subset hx)).1)
  have htail : MonotoneOn (fun r => v r - 2 * deriv f r / f d) (Ici d) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici d)
      (hv.continuous.sub ((continuous_const.mul hf1.continuous).div_const (f d))).continuousOn
      (fun r _ => by
        have hh := (itJ g nY hcomplete r).sub
          (((hf1.differentiable (by simp) r).hasDerivAt.const_mul 2).div_const (f d))
        exact hh.hasDerivWithinAt)
    intro r hr
    have hdr : d ≤ r := interior_subset hr
    have hr0 : 0 < r := hd.trans_le hdr
    have hfd := hfpos d hd
    have hfr := hfpos r hr0
    have hcomp : f d ≤ f r := hmono hd hr0 hdr
    change 0 ≤ a r - 2 * deriv (deriv f) r / f d
    rw [show a r = 2 * deriv (deriv f) r / f r from
      jQ5 g nY hcomplete hr0]
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ hfd hfr).mpr
    exact mul_le_mul_of_nonpos_left hcomp
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hsl r hr0).2.2)
  have hp (r : ℝ) (hr : 0 ≤ r) : |v r| ≤ 10 * (K + 1) := by
    rw [abs_of_nonpos (lRC r hr).2]
    by_cases hrd : r ≤ d
    · have hlo := (lRC r hr).1
      nlinarith [mul_le_mul_of_nonneg_left (hrd.trans hd1) hK0]
    · have hdr : d ≤ r := le_of_lt (lt_of_not_ge hrd)
      have ht := htail (mem_Ici.mpr le_rfl) (mem_Ici.mpr hdr) hdr
      have hvd := (lRC d hd.le).1
      have hfr := (hsl r (hd.trans_le hdr)).1
      have hfd := (hsl d hd).2.1
      have hinv : 2 / f d ≤ 4 / d := by
        apply (div_le_div_iff₀ (hfpos d hd) hd).mpr
        linarith only [fmn]
      have cQ : 2 * deriv f d / f d ≤ 2 / f d :=
        div_le_div_of_nonneg_right (by linarith only [hfd]) (hfpos d hd).le
      have abo : 0 ≤ 2 * deriv f r / f d :=
        div_nonneg (mul_nonneg (by norm_num) hfr) (hfpos d hd).le
      have hds : 4 / d = 8 * (K + 1) := by dsimp only [d]; field_simp; norm_num
      rw [hds] at hinv
      nlinarith [mul_le_mul_of_nonneg_left hd1 hK0]
  by_cases hs : 0 ≤ s
  · exact hp s hs
  · have h := hp (-s) (neg_nonneg.mpr (le_of_not_ge hs))
    rw [show v (-s) = -v s from w3Y g nY hcomplete s,
      abs_neg] at h
    exact h
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY
open aqa
local notation "V3" => (Fin 3 → ℝ)
local notation "X0" => lY (Fin 0) (Fin 3) afV
theorem acwU
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 V3} {R S₀ S₁ : Set X0}
    (hI : alo e R) (hR : IsCompact R) (hconn : IsConnected R)
    (hS₀ : S₀ ⊆ frontier R) (hS₁ : S₁ ⊆ frontier R)
    (hdis : Disjoint S₀ S₁) (x₀ : S₀) (x₁ : S₁)
    (b8b : connectedComponentIn (frontier R) (x₀ : X0) = S₀)
    (bY8 : connectedComponentIn (frontier R) (x₁ : X0) = S₁)
    (kpG : Nontrivial (FundamentalGroup S₀ x₀))
    (kpH : Nontrivial (FundamentalGroup S₁ x₁))
    (b2m : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S₀, X0)) x₀))
    (b5E : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S₁, X0)) x₁))
    (k : Path
      ((ContinuousMap.inclusion (hS₀.trans hI.1.closed.frontier_subset)) x₀)
      ((ContinuousMap.inclusion (hS₁.trans hI.1.closed.frontier_subset)) x₁))
    (hcomm : (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₀.trans hI.1.closed.frontier_subset)) x₀).range.Commensurable
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath k.symm).toMonoidHom.comp
        (FundamentalGroup.map
          (ContinuousMap.inclusion (hS₁.trans hI.1.closed.frontier_subset)) x₁)).range)) :
    ∃ H : (S₀ × unitInterval) ≃ₜ R,
      (∀ x, (H (x, ⟨0, by norm_num⟩) : X0) = x) ∧
      range (fun x => (H (x, ⟨1, by norm_num⟩) : X0)) = S₁ ∧
      (∀ x t, (H (x, t) : X0) ∈ frontier R ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧
      ∃ (s : Finset R) (G : X0 → (s → ℝ × V3))
        (HG : ((G '' S₀) ×ˢ Set.Icc (0 : ℝ) 1) ≃ₜ (G '' R)),
        Continuous G ∧
        (∀ i, k7 (G ∘ (e i).symm) (e i).target) ∧
        (∀ x ∈ R, ∀ y : X0, G x = G y → x = y) ∧
        HG.f8 ∧ HG.symm.f8 ∧
        (∀ (x : S₀) (t : unitInterval),
          (HG ⟨(G x, t), ⟨mem_image_of_mem G x.property, t.property⟩⟩ :
            s → ℝ × V3) = G (H (x, t))) ∧
        ∀ x ∈ R, ∃ (i : ι) (V : Set X0) (b : (s → ℝ × V3) →ᴬ[ℝ] V3),
          IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (b ∘ G) (e i) V := by
  classical
  let : Fact (0 < (64 : ℝ)) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let S (b : Bool) := if b then S₁ else S₀
  let x : ∀ b, S b := fun b => by cases b <;> assumption
  obtain ⟨T, v, hv, hvalue, _⟩ := hI.1.acur hR S
    (fun b => by cases b <;> assumption) x
    (fun b => by cases b <;> assumption)
    (fun b => by cases b <;> assumption)
    (fun b => by cases b <;> assumption)
  have acwV : Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₀.trans hI.1.closed.frontier_subset)) x₀) := by
    have h := b2m
    change Function.Injective (FundamentalGroup.map
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(R, X0)).comp
        (ContinuousMap.inclusion (hS₀.trans hI.1.closed.frontier_subset))) x₀) at h
    rw [FundamentalGroup.map_comp] at h
    exact Function.Injective.of_comp h
  have acwW : Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₁.trans hI.1.closed.frontier_subset)) x₁) := by
    have h := b5E
    change Function.Injective (FundamentalGroup.map
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(R, X0)).comp
        (ContinuousMap.inclusion (hS₁.trans hI.1.closed.frontier_subset))) x₁) at h
    rw [FundamentalGroup.map_comp] at h
    exact Function.Injective.of_comp h
  obtain ⟨O⟩ := nbq
  obtain ⟨H, hzero, hone, cW, s, G, HG, hG, anu, bqU,
      hHG, hHGi, acwY, hlocal⟩ :=
    acon
      hI.range hR hconn O hS₀ hS₁ hdis x₀ x₁ b8b bY8
      acwV acwW k hcomm (T false) (T true) (v false) (v true)
      (hv false).range (hv true).range (hvalue false) (hvalue true)
  refine ⟨H, hzero, hone, cW, s, G, HG, hG,
    (fun i => anu ⟨e i, mem_range_self i⟩), bqU, hHG, hHGi, acwY, ?_⟩
  intro z hz
  obtain ⟨i, V, b, hV, hzV, hVi, hvalue⟩ := hlocal z hz
  obtain ⟨j, hj⟩ := i.property
  refine ⟨j, V, b, hV, hzV, ?_, ?_⟩
  · simpa only [hj] using hVi
  · simpa only [hj] using hvalue
end PoincareMT.aY
end
