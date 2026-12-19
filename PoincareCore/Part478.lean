/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Real.Pi.Bounds
import PoincareCore.Part477
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem uQf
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
    (p8 : b - a < acA) (tO : aki N.metric 1 a b ≤ q)
    (hq : 0 < q) (hqr : q ≤ r) (hAh : A ≤ h) (hBh : B ≤ h) (hhq : h ≤ q / 100)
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
    aki N.metric 1 a b < 51 * q / 5000 ∧
    aki N.metric 1 a b / 2 + max A B < 151 * q / 10000 ∧
    Real.cos (Real.sqrt (max K 1) * (q / 10)) * aki N.metric 1 a b ≤
      (Real.sin (Real.sqrt (max K 1) * (q / 10)) / Real.sqrt (max K 1)) *
        aMs N.metric N.connection 1 a b := by
  have aaS : 0 < Real.sqrt (max K 1) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_right K 1))
  have hh : 0 < h := hA.trans_le hAh
  have hmax : max A B ≤ h := max_le hAh hBh
  have hR0 : 0 < q / 2 + h := by positivity
  have h6S : q / 2 + h ≤ 51 * q / 100 := by linarith only [hhq]
  have lc5 : Real.sqrt (max K 1) * (q / 2 + h) ≤ Real.pi / 4 := by
    have hs := mul_le_mul_of_nonneg_left hhq aaS.le
    nlinarith only [hs, oq, Real.pi_gt_three]
  have lc6 : aki N.metric 1 a b / 2 + max A B ≤ q / 2 + h := by
    linarith only [tO, hmax]
  have lc7 := (jxf N ha hb hab hA hB hai hbi ha0 hb0
    nZ ao6 bCA bCB aVI aVJ aUs aXb a5w a6C bvC bAj
    p8 (tO.trans hqr) hU hV hpV hbV hUV hcover hfV cW hsub hK hdelta aqn
    aeW aed lc6 lc5).2
  have h9s := aqn a b hab.le (by linarith only [p8]) (tO.trans hqr)
  have hlen : aki N.metric 1 a b < 51 * q / 5000 := by
    have ht := lc7.trans_lt (mul_lt_mul_of_pos_left h9s
      (mul_pos (by norm_num : (0 : ℝ) < 2) hR0))
    have hd := mul_lt_mul_of_pos_left aGb
      (mul_pos (by norm_num : (0 : ℝ) < 2) hR0)
    nlinarith only [ht, hd, h6S]
  have aao : aki N.metric 1 a b / 2 + max A B < 151 * q / 10000 := by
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
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
theorem jA3 (P : u7y.{u}) :
    PoincareMT.gxe.lku.{u} := by
  obtain ⟨oB, mo, cQ, bfI⟩ :=
    nF.u7b P.m04 (Classical.choice P.m25)
  exact nF.u69 P.m04 mo cQ bfI
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem xbe
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (epsilon : ℝ) (he : 0 < epsilon) (aSk : epsilon < 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ t, ∀ _ht : t ∈ Ico 0 E.flow.base.lifetime,
      ∀ x : cZ, B ≤ (E.flow.connection t).aF x →
        B ≤ ((E.flow.metric t).edist 0 x).toReal *
          Real.sqrt ((E.flow.connection t).aF x) →
        Nonempty (a6W E.atlas E.flow t epsilon x
          (Ioc (-(1 + epsilon)) 0)) := by
  classical
  obtain ⟨delta, hdelta, ae8⟩ := jRB P
  obtain ⟨b0r, b0s, hextract⟩ := jRk P
  let eta := min delta b0r
  have jh : 0 < eta := lt_min hdelta b0s
  obtain ⟨C, H, hC, hH, adX⟩ := ae8 eta jh (min_le_left _ _) E
  by_contra hnone
  push Not at hnone
  have ao3 (k : ℕ) := hnone (H + (k : ℝ) + 1) (by positivity)
  choose t ht x hscalar azo hbad using ao3
  have hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k))
      atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (b - H - 1)] with k hk
    linarith [hscalar k]
  have hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (b - H - 1)] with k hk
    linarith [azo k]
  have bFZ : ∀ k, esK
      ((afJ P E t x ht hR).flow k) eta C
      ((afJ P E t x ht hR).base k).1
      ((afJ P E t x ht hR).base k).2 := by
    intro k s hs _hst y tW
    have jg := scalar_eq P E.flow.base.flow (ht k) (x k)
    have hvalue := scalar_eq P E.flow.base.flow hs y.val
    have b8Y : 4 * (E.flow.connection (t k)).aF (x k) ≤
        (E.flow.connection s).aF y.val :=
      (congrArg (fun r : ℝ => 4 * r) jg).symm ▸ (hvalue ▸ tW)
    have ap3 : H ≤ (E.flow.connection s).aF y.val := by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith only [hH, hscalar k, hk, b8Y]
    exact ⟨adX s hs y.val ap3⟩
  obtain ⟨kappa, _hkappa, L, ⟨A⟩⟩ :=
    hextract eta C jh (min_le_right _ _) hC g₀ E t x ht hR bFZ
  obtain ⟨k, hk⟩ := (xbf P E t x ht hR hd L
    A.certificate epsilon he aSk).exists
  exact (hbad (L.subsequence k)).false hk.some
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.Uniqueness
theorem xbd
    (P : aov) {g₀ : k5}
    (E : agj g₀) {theta Y B : ℝ}
    (lX : theta ∈ Ico 0 E.flow.base.lifetime) (hY : 0 ≤ Y) (hB : 0 ≤ B) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ t ∈ Icc 0 theta, ∀ y : cZ,
      acJ (E.flow.metric t) ‖y‖ ≤ Y → ∀ r : ℝ, 0 ≤ r → r ≤ B →
        ENNReal.ofReal (kappa * r ^ 3) ≤
          m7 (E.flow.metric t) ((E.flow.metric t).ball y r) := by
  obtain ⟨c, hc, hfloor⟩ := w4C P.curvature
    E.flow.base E.apb lX.1 lX.2
  let R := Y + B + 1
  let m := c / R
  have hR : 0 < R := by dsimp only [R]; positivity
  have d5f : 1 ≤ R := by dsimp only [R]; linarith only [hY, hB]
  have hm : 0 < m := div_pos hc hR
  refine ⟨m ^ 3 * (Real.pi * 4 / 3), by positivity, ?_⟩
  intro t ht y hy r hr hrB
  have htime : t ∈ Ico 0 E.flow.base.lifetime :=
    ⟨ht.1, ht.2.trans_lt lX.2⟩
  have hf : c ≤ avv (E.flow.metric t)
      (E.apb t htime) (E.complete t htime) R := by
    convert! hfloor t ht R d5f using 1
    exact congrFun
      (bXP P.curvature E.flow.base E.apb htime).symm R
  have hratio : m ≤ avv (E.flow.metric t)
      (E.apb t htime) (E.complete t htime) R / R :=
    div_le_div_of_nonneg_right hf hR.le
  have lU := pAo P (E.flow.metric t)
    (E.apb t htime) (E.complete t htime) y hr
    (show acJ (E.flow.metric t) ‖y‖ + r < R by
      dsimp only [R]
      linarith only [hy, hrB])
  exact w9D (E.flow.metric t) (E.flow.connection t)
    (E.apb t htime) (E.complete t htime) (E.bk5 t htime)
    P hR hm hr hratio y (subset_closure.trans lU)
theorem xaf
    (P : aov) {g₀ : k5}
    (E : agj g₀) {theta Y B : ℝ}
    (lX : theta ∈ Ico 0 E.flow.base.lifetime) (hY : 0 ≤ Y) (hB : 0 ≤ B) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ t ∈ Icc 0 theta, ∀ y : cZ,
      acJ (E.flow.metric t) ‖y‖ ≤ Y → ∀ r : ℝ, 0 < r → r ≤ B →
        ENNReal.ofReal (C⁻¹ * r ^ 3) <
          m7 (E.flow.metric t) ((E.flow.metric t).ball y r) := by
  obtain ⟨k, hk, z9⟩ := xbd P E lX hY hB
  refine ⟨2 / k, by positivity, ?_⟩
  intro C hC t ht y hy r hr hrB
  have hCpos : 0 < C := (div_pos (by norm_num) hk).trans_le hC
  have hinv : C⁻¹ < k := by
    apply (inv_lt_iff_one_lt_mul₀ hCpos).mpr
    have hmul := (div_le_iff₀ hk).mp hC
    nlinarith only [hmul]
  have hstrict : ENNReal.ofReal (C⁻¹ * r ^ 3) < ENNReal.ofReal (k * r ^ 3) :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos hk (pow_pos hr 3))).mpr
      (mul_lt_mul_of_pos_right hinv (pow_pos hr 3))
  exact hstrict.trans_le (z9 t ht y hy r hr.le hrB)
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
open Uniqueness
local notation "V" => cZ
theorem w8T
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) {kappa : ℝ}
    (A : bPZ L.limit kappa) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    letI : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
    letI : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
    ∀ (_N : bfV A.solution),
      let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
      let hQ k := (afJ P E t x ht hR).aez (L.subsequence k)
      let G (k : ℕ) : RiemannianMetric 3 V :=
        M13.ado (E.flow.metric (t (L.subsequence k))) (Q k) (hQ k)
      let alH k := b6S
        (E.apb (t (L.subsequence k)) (ht _)) (Q k) (hQ k)
      let hc k := cCc (E.flow.metric (t (L.subsequence k)))
        (E.complete (t (L.subsequence k)) (ht _)) (Q k) (hQ k)
      let a k := acJ (G k) ‖x (L.subsequence k)‖
      ∀ (c b : ℕ → ℝ) (length epsilon : ℝ), 0 ≤ length → 0 < epsilon →
        Tendsto b atTop (𝓝 1) → (∀ᶠ k in atTop, |c k - a k| ≤ length) →
        ∀ᶠ k in atTop, acF epsilon 0
          (bDn
            (fun u => avv (G k) (alH k) (hc k)
              (c k + b k * u) ^ 2) (b k)) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  intro N
  dsimp only
  let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ (k : ℕ) : 0 < Q k :=
    (afJ P E t x ht hR).aez (L.subsequence k)
  let G (k : ℕ) : RiemannianMetric 3 V :=
    M13.ado (E.flow.metric (t (L.subsequence k))) (Q k) (hQ k)
  have alH k := b6S
    (E.apb (t (L.subsequence k)) (ht _)) (Q k) (hQ k)
  have hc k := cCc (E.flow.metric (t (L.subsequence k)))
    (E.complete (t (L.subsequence k)) (ht _)) (Q k) (hQ k)
  let a k := acJ (G k) ‖x (L.subsequence k)‖
  intro c b length epsilon uj hepsilon hb hshift
  apply w8U G alH hc c b hepsilon hb
  intro idx hidx s hs
  have hb2 : ∀ᶠ k in atTop, |b k| < 2 :=
    hb.abs.eventually (eventually_lt_nhds (by norm_num : |(1 : ℝ)| < 2))
  apply w8V P E t x ht hR hd L A N idx hidx
    (fun k => c (idx k) + b (idx k) * s k) (length + 2 * epsilon⁻¹) (by positivity)
  filter_upwards [hidx.eventually hshift, hidx.eventually hb2] with k hck hbk
  have hsk : |s k| ≤ epsilon⁻¹ := abs_le.mpr (hs k)
  calc
    |c (idx k) + b (idx k) * s k - a (idx k)| =
        |(c (idx k) - a (idx k)) + b (idx k) * s k| := by ring_nf
    _ ≤ |c (idx k) - a (idx k)| + |b (idx k) * s k| := abs_add_le _ _
    _ ≤ length + 2 * epsilon⁻¹ := by
      rw [abs_mul]
      exact add_le_add hck (mul_le_mul hbk.le hsk (abs_nonneg _) (by norm_num))
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
variable (P : kD.{0}) {g₀ : k5}
  (H : aHV g₀) (G : ao0 g₀)
  (nY : ∀ t ∈ Ico 0 G.lifetime,
    ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x u v : cZ,
      (G.flow.metric t).inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (G.flow.metric t).inner x u v)
include H
theorem w4P {T : ℝ} (hT : 0 < T)
    (aFN : T < G.lifetime) :
    ∀ j N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ r ≥ 0,
      (1 + r ^ 2) ^ N * |iteratedDeriv j (cnx P G nY t) r| ≤ C := by
  let A := ↥(Icc (0 : ℝ) T)
  have ht (a : A) : a.1 ∈ Ico 0 G.lifetime := ⟨a.2.1, a.2.2.trans_lt aFN⟩
  have hs (a : A) : ContDiff ℝ ∞ (cnx P G nY a.1) :=
    pyf P G nY (ht a)
  have qO (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : A) r, 0 ≤ r →
      |iteratedDeriv j (cnx P G nY a.1) r| ≤ C := by
    obtain ⟨C, hC, hCb⟩ :=
      w35 P H G hT aFN nY (j + 1)
    refine ⟨C, hC.le, ?_⟩
    intro a r hr
    change |iteratedDeriv j (deriv (aQE P G nY a.1)) r| ≤ C
    rw [← iteratedDeriv_succ', bXP P G nY (ht a)]
    exact hCb a.1 a.2 r hr
  have hvalue (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : A) r, 0 ≤ r →
      (1 + r ^ 2) ^ N * |cnx P G nY a.1 r| ≤ C := by
    obtain ⟨C, hC, hCb⟩ := w4e P H G nY hT aFN N
    refine ⟨C, hC.le, ?_⟩
    intro a r hr
    rw [abs_of_nonneg (jQ2 P G nY (ht a) hr).1]
    exact hCb a.1 a.2 r hr
  intro j N
  obtain ⟨C, hC, hCb⟩ := ebR.w4Q hs qO hvalue j N
  refine ⟨C + 1, by positivity, ?_⟩
  intro t ht r hr
  exact (hCb ⟨t, ht⟩ r hr).trans (by linarith)
theorem w4R {T : ℝ} (hT : 0 < T)
    (aFN : T < G.lifetime) :
    ∀ j N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ r ≥ 0,
      (1 + r ^ 2) ^ N * |iteratedDeriv (j + 1) (aQE P G nY t) r| ≤ C := by
  intro j N
  obtain ⟨C, hC, hCb⟩ :=
    w4P P H G nY hT aFN j N
  refine ⟨C, hC, ?_⟩
  intro t ht r hr
  rw [iteratedDeriv_succ']
  exact hCb t ht r hr
end PoincareMT.lN.Uniqueness
end
