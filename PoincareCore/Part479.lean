/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part478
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
theorem uPV
    (N : ajz) {alpha beta : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    {a b A B r q h : ℝ} (hab : a < b) (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (ha0 : alpha 0 = r9 1 a)
    (hb0 : beta 0 = r9 1 b) (nZ : alpha A = beta B)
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
    (p8 : b - a < acA) (tO : aki N.metric 1 a b ≤ q)
    (hq : 0 < q) (hqr : q ≤ r) (hAh : A ≤ h) (hBh : B ≤ h) (hhq : h ≤ q / 100)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (cW : frontier U = frontier V)
    (hsub : closure U ⊆ ap4)
    (agL : r9 1 '' Icc a b ⊆ frontier U)
    (cZ6 : MapsTo alpha (Icc 0 A) (closure U))
    (cZ7 : MapsTo beta (Icc 0 B) (closure U))
    {K delta mu : ℝ} (hK : N.aW9 K)
    (hdelta : 0 < delta) (aGb : delta < 1 / 100) (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (oq : Real.sqrt (max K 1) * q ≤ 1 / 2) :
    Real.cos (Real.sqrt (max K 1) * (q / 10)) * aki N.metric 1 a b ≤
      (Real.sin (Real.sqrt (max K 1) * (q / 10)) / Real.sqrt (max K 1)) *
        aMs N.metric N.connection 1 a b := by
  obtain ⟨s, t, hs, hsA, ht, htB, hst, fO, W, Y, hW, hY, _, hpY, _, hbY,
      hWY, hcW, hfY, hfW, _, _, _, hWsub⟩ :=
    uGe hU hV hpV hbV hUV hcover cW hsub
      hab p8 hA hB ha.continuous hb.continuous hai hbi ha0 hb0 a5w a6C
      agL cZ6 cZ7 nZ
  exact (uQf N ha hb hab hs ht
    (hai.mono (Icc_subset_Icc_right hsA)) (hbi.mono (Icc_subset_Icc_right htB))
    ha0 hb0 hst fO bCA bCB
    (fun x hx => aVI x ⟨hx.1, hx.2.trans hsA⟩)
    (fun y hy => aVJ y ⟨hy.1, hy.2.trans htB⟩)
    (fun x hx => aUs x ⟨hx.1, hx.2.trans hsA⟩)
    (fun y hy => aXb y ⟨hy.1, hy.2.trans htB⟩)
    (fun x hx => a5w x ⟨hx.1, hx.2.trans hsA⟩)
    (fun y hy => a6C y ⟨hy.1, hy.2.trans htB⟩)
    bvC bAj p8 tO hq hqr (hsA.trans hAh) (htB.trans hBh) hhq
    hW hY hpY.isConnected.isPreconnected hbY hWY hcW hfY hfW hWsub
    hK hdelta aGb aqn aeW aed oq).2.2
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem uDf
    (N : ajz) {alpha beta : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    {a b A B r q h : ℝ} (hab : a < b) (hA : 0 < A) (hB : 0 < B)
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
    (p8 : b - a < acA) (tO : aki N.metric 1 a b ≤ 2 * q)
    (hq : 0 < q) (hqr : 2 * q ≤ r) (hAh : A ≤ h) (hBh : B ≤ h) (hhq : h ≤ q / 100)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (hfV : frontier V = frontier U)
    (cW : frontier U = r9 1 '' Icc a b ∪
      (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hsub : closure U ⊆ ap4)
    {K delta mu : ℝ} (hK : N.aW9 K)
    (hdelta : 0 < delta) (aGb : delta < 1 / 100) (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (oq : Real.sqrt (max K 1) * q ≤ 1 / 2) :
    aki N.metric 1 a b < 101 * q / 5000 ∧
    aki N.metric 1 a b / 2 + max A B < 201 * q / 10000 ∧
    Real.cos (Real.sqrt (max K 1) * (q / 10)) * aki N.metric 1 a b ≤
      (Real.sin (Real.sqrt (max K 1) * (q / 10)) / Real.sqrt (max K 1)) *
        aMs N.metric N.connection 1 a b := by
  have aaS : 0 < Real.sqrt (max K 1) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_right K 1))
  have hh : 0 < h := hA.trans_le hAh
  have hmax : max A B ≤ h := max_le hAh hBh
  have hR0 : 0 < q + h := by positivity
  have h6S : q + h ≤ 101 * q / 100 := by linarith only [hhq]
  have lc5 : Real.sqrt (max K 1) * (q + h) ≤ Real.pi / 4 := by
    have hs := mul_le_mul_of_nonneg_left hhq aaS.le
    nlinarith only [hs, oq, Real.pi_gt_three]
  have lc6 : aki N.metric 1 a b / 2 + max A B ≤ q + h := by
    linarith only [tO, hmax]
  have lc7 := (jxf N ha hb hab hA hB hai hbi ha0 hb0
    nZ ao6 bCA bCB aVI aVJ aUs aXb a5w a6C bvC bAj
    p8 (tO.trans hqr) hU hV hpV hbV hUV hcover hfV cW hsub hK hdelta aqn
    aeW aed lc6 lc5).2
  have h9s := aqn a b hab.le (by linarith only [p8]) (tO.trans hqr)
  have hlen : aki N.metric 1 a b < 101 * q / 5000 := by
    have ht := lc7.trans_lt (mul_lt_mul_of_pos_left h9s
      (mul_pos (by norm_num : (0 : ℝ) < 2) hR0))
    have hd := mul_lt_mul_of_pos_left aGb
      (mul_pos (by norm_num : (0 : ℝ) < 2) hR0)
    nlinarith only [ht, hd, h6S]
  have aao : aki N.metric 1 a b / 2 + max A B < 201 * q / 10000 := by
    linarith only [hlen, hmax, hhq]
  have lc8 : aki N.metric 1 a b / 2 + max A B ≤ q / 10 := by
    linarith only [aao, hq]
  have hangle : Real.sqrt (max K 1) * (q / 10) ≤ Real.pi / 4 := by
    nlinarith only [oq, Real.pi_gt_three]
  exact ⟨hlen, aao, (jxf N ha hb hab hA hB hai hbi
    ha0 hb0 nZ ao6 bCA bCB aVI aVJ aUs aXb a5w a6C
    bvC bAj p8 (tO.trans hqr) hU hV hpV hbV hUV hcover hfV cW hsub
    hK hdelta aqn aeW aed lc8 hangle).1⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
local notation "m29GeneralizedBoundedDistance" => PoincareMT.gxe.wWB
set_option autoImplicit false
universe u
namespace PoincareMT
theorem wWC :
    b6R.{u} := {
  m04 := aXQ
  m06 := eT5
  m07 := fun H => flA H
  m29 := m29GeneralizedBoundedDistance
    (jA3 ⟨aXQ, gF0⟩)
}
theorem jOZ :
    isB.{u} :=
  wWD wWC
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem lSU
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta : ℝ}
    (lX : 0 < theta) (a79 : theta < E.flow.base.lifetime)
    (t s : ℕ → ℝ) (ht : ∀ k, t k ∈ Icc 0 theta)
    (btU : Tendsto s atTop atTop) (j : ℕ) :
    Tendsto (fun k => iteratedDeriv (j + 1)
      (aQE P E.flow.base E.apb (t k)) (s k)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := w4R
    P E.bf0 E.flow.base E.apb lX a79 j 1
  have abE : Tendsto (fun k => C / s k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp btU).const_mul C
  apply squeeze_zero_norm' _ abE
  filter_upwards [btU.eventually_ge_atTop 1] with k hk
  have agR : 0 < s k := zero_lt_one.trans_le hk
  rw [Real.norm_eq_abs]
  apply (le_div_iff₀ agR).mpr
  have h := hbound (t k) (ht k) (s k) agR.le
  simp only [pow_one] at h
  have hw : s k ≤ 1 + s k ^ 2 := by nlinarith only [sq_nonneg (s k - 1)]
  have hm := mul_le_mul_of_nonneg_right hw
    (abs_nonneg (iteratedDeriv (j + 1)
      (aQE P E.flow.base E.apb (t k)) (s k)))
  simpa only [mul_comm] using hm.trans h
theorem lSV
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta : ℝ}
    (lX : 0 < theta) (a79 : theta < E.flow.base.lifetime)
    (t s : ℕ → ℝ) (ht : ∀ k, t k ∈ Icc 0 theta) (hs : ∀ k, 0 < s k)
    {t₀ : ℝ} (ht₀ : t₀ < 1) (bOp : Tendsto t atTop (𝓝 t₀))
    (btU : Tendsto s atTop atTop) :
    Tendsto (fun k => aQE P E.flow.base E.apb (t k) (s k) ^ 2)
      atTop (𝓝 (2 * (1 - t₀))) := by
  let f k := aQE P E.flow.base E.apb (t k)
  let S k := (E.flow.connection (t k)).aF
    (bea P E.flow.base E.apb (t k) (s k) •
      EuclideanSpace.single (2 : Fin 3) 1)
  have htG (k : ℕ) : t k ∈ Ico 0 E.flow.base.lifetime :=
    ⟨(ht k).1, (ht k).2.trans_lt a79⟩
  have bXG (k : ℕ) := itK P E.bf0 E.flow.base
    (htG k) (E.apb (t k) (htG k)) (s k) (hs k)
  have hfpos (k : ℕ) : 0 < f k (s k) := by
    simpa only [f, bXP P E.flow.base E.apb (htG k)] using
      (bXG k).1
  have eqb (k : ℕ) : f k (s k) ^ 2 ≤ 2 * E.bf0.bDf := by
    simpa only [f, bXP P E.flow.base E.apb (htG k)] using
      (bXG k).2.1
  let B := 2 * E.bf0.bDf + 1
  have hH := E.bf0.cJv
  have aDS (k : ℕ) : |f k (s k)| ≤ B := by
    rw [abs_of_pos (hfpos k)]
    dsimp only [B]
    nlinarith only [eqb k, sq_nonneg (f k (s k) - 1), hH]
  have hp : Tendsto (fun k => deriv (f k) (s k)) atTop (𝓝 0) := by
    simpa only [f, zero_add, iteratedDeriv_one] using
      lSU P E lX a79 t s ht btU 0
  have hpp : Tendsto (fun k => deriv (deriv (f k)) (s k)) atTop (𝓝 0) := by
    simpa only [f, iteratedDeriv_succ', iteratedDeriv_zero] using
      lSU P E lX a79 t s ht btU 1
  have hff : Tendsto (fun k => f k (s k) * deriv (deriv (f k)) (s k)) atTop (𝓝 0) := by
    apply squeeze_zero_norm
      (fun k => ?_) (by simpa only [abs_zero, mul_zero] using hpp.abs.const_mul B)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (aDS k) (abs_nonneg _)
  have oA (k : ℕ) : S k * f k (s k) ^ 2 =
      2 * (1 - deriv (f k) (s k) ^ 2) -
        4 * (f k (s k) * deriv (deriv (f k)) (s k)) := by
    have hh := px7 (E.flow.metric (t k))
      (E.apb (t k) (htG k)) (E.flow.base.complete P (htG k))
      (E.flow.connection (t k)) (hs k)
    have hfeq : avv (E.flow.metric (t k))
        (E.apb (t k) (htG k)) (E.flow.base.complete P (htG k)) = f k := by
      convert! (bXP P E.flow.base E.apb (htG k)).symm using 1
    have hreq : (aAl (E.flow.metric (t k))
        (E.apb (t k) (htG k)) (E.flow.base.complete P (htG k))).symm (s k) =
          bea P E.flow.base E.apb (t k) (s k) := by
      convert! (fmk P E.flow.base E.apb (htG k) (s k)).symm
        using 1
    rw [hfeq, hreq] at hh
    change S k = 2 * (1 - deriv (f k) (s k) ^ 2) / f k (s k) ^ 2 -
      4 * deriv (deriv (f k)) (s k) / f k (s k) at hh
    field_simp [(hfpos k).ne'] at hh
    nlinarith only [hh]
  have ad7 : Tendsto (fun k => S k * f k (s k) ^ 2) atTop (𝓝 2) := by
    have hh := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hp.pow 2)).const_mul 2).sub
      (hff.const_mul 4)
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, mul_one, mul_zero] at hh
    simpa only [oA] using hh
  have hscalar : Tendsto S atTop (𝓝 (1 / (1 - t₀))) :=
    lSE P E ⟨lX.le, a79⟩ t s ht ht₀ bOp btU
  have hdiv := ad7.div hscalar (one_div_ne_zero (sub_pos.mpr ht₀).ne')
  have oq : 2 / (1 / (1 - t₀)) = 2 * (1 - t₀) := by field_simp
  rw [oq] at hdiv
  apply hdiv.congr'
  apply Eventually.of_forall
  intro k
  exact mul_div_cancel_left₀ (f k (s k) ^ 2) (E.ahx (htG k) _).ne'
theorem w87
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta eta : ℝ}
    (lX : 0 < theta) (a79 : theta < E.flow.base.lifetime) (jh : 0 < eta) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 theta, ∀ s ≥ R,
      |aQE P E.flow.base E.apb t s ^ 2 - 2 * (1 - t)| < eta := by
  classical
  by_contra h
  push Not at h
  choose t ht s hs hbad using fun n : ℕ => h ((n : ℝ) + 1) (by positivity)
  have btU : Tendsto s atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop B] with k hk
    linarith only [hs k, hk]
  have agR (k : ℕ) : 0 < s k := (by positivity : 0 < (k : ℝ) + 1).trans_le (hs k)
  obtain ⟨t₀, ht₀, phi, jw, bOp⟩ := isCompact_Icc.tendsto_subseq ht
  have w9s : t₀ < 1 := ht₀.2.trans_lt (E.aNY ▸ a79)
  have hvalue := lSV P E lX a79
    (t ∘ phi) (s ∘ phi) (fun k => ht (phi k)) (fun k => agR (phi k)) w9s bOp
    (btU.comp jw.tendsto_atTop)
  have yJ : Tendsto (fun k => |aQE P E.flow.base E.apb
      (t (phi k)) (s (phi k)) ^ 2 - 2 * (1 - t (phi k))|) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, abs_zero] using
      (hvalue.sub (((tendsto_const_nhds (x := (1 : ℝ))).sub bOp).const_mul 2)).abs
  obtain ⟨k, hk⟩ := (yJ.eventually (eventually_lt_nhds jh)).exists
  exact (not_lt_of_ge (hbad (phi k))) hk
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
open Uniqueness
local notation "V" => cZ
def fWx {g₀ : k5}
    (E : agj g₀) (t : ℝ)
    (ht : t ∈ Ico 0 E.flow.base.lifetime) (x : V) (epsilon : ℝ) : Prop :=
  let Q := (E.flow.connection t).aF x
  let hQ := E.ahx ht x
  let G := M13.ado (E.flow.metric t) Q hQ
  let alH := b6S (E.apb t ht) Q hQ
  let hc := cCc (E.flow.metric t) (E.complete t ht) Q hQ
  let a := acJ G ‖x‖
  0 < a - epsilon⁻¹ ∧ acF epsilon 0
    (bDn (fun u => avv G alH hc (a + u) ^ 2) 1)
theorem xbt
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → V)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) {kappa : ℝ}
    (A : bPZ L.limit kappa)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∀ᶠ k in atTop, fWx E (t (L.subsequence k)) (ht _)
      (x (L.subsequence k)) epsilon := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  obtain ⟨b1O, hbar, ayf⟩ := P.jQP.jJM
  obtain ⟨C, _hC, lTw⟩ := ayf (b1O / 2) (by positivity) (by linarith)
  obtain ⟨N⟩ := xct P E t x ht hR hd L A
    (lTw A.solution).alternatives
  let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ (k : ℕ) : 0 < Q k :=
    (afJ P E t x ht hR).aez (L.subsequence k)
  let G (k : ℕ) : RiemannianMetric 3 V :=
    M13.ado (E.flow.metric (t (L.subsequence k))) (Q k) (hQ k)
  let a k := acJ (G k) ‖x (L.subsequence k)‖
  have lZ := w8T P E t x ht hR hd L A N
    a (fun _ => 1) 0 epsilon le_rfl he tendsto_const_nhds
    (Eventually.of_forall fun _ => by simp only [a, G, Q, sub_self, abs_zero, le_refl])
  have ha := (pz6 P E t x ht hR hd L).1
  filter_upwards [lZ, ha.eventually (eventually_gt_atTop epsilon⁻¹)] with k hk hak
  have hpair : 0 < a k - epsilon⁻¹ ∧
      acF epsilon 0 (bDn
        (fun u => avv (G k)
          (b6S
            (E.apb (t (L.subsequence k)) (ht _)) (Q k) (hQ k))
          (cCc (E.flow.metric (t (L.subsequence k)))
            (E.complete (t (L.subsequence k)) (ht _)) (Q k) (hQ k)) (a k + u) ^ 2) 1) :=
    ⟨sub_pos.mpr hak, by simpa only [one_mul] using hk⟩
  simpa only [fWx, a, G, Q, cCa] using hpair
end PoincareMT.lN.aiF
end
