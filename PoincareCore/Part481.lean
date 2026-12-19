/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part480
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uPP
    (N : ajz) {K delta r q mu alpha h : ℝ}
    (hK : N.aW9 K) (hdelta : 0 < delta) (aGb : delta < 1 / 100)
    (hq : 0 < q) (hqr : q ≤ r) (hh : 0 < h) (hhq : h ≤ q / 100)
    (aqn : N.bdL delta r) (aal : 100 * delta / q ≤ alpha)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (oq : Real.sqrt (max K 1) * q ≤ 1 / 2)
    (bAi : aAU N.metric < (1 - delta) ^ 2 * h * (q / 10))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (cW : frontier U = frontier V)
    (hsub : closure U ⊆ ap4)
    {a b l u : ℝ} (hal : a ≤ l) (hlu : l < u) (hub : u ≤ b)
    (p8 : b - a < acA) (uj : aki N.metric 1 l u = q)
    {target : ℝ → d6} (htarget : ContDiff ℝ ∞ target)
    {T : ℝ} (hT : 0 ≤ T) (hTh : T ≤ h) (eNy : InjOn target (Icc 0 T))
    (uPQ : ∀ t ∈ Icc 0 T,
      N.metric.inner (target t) (deriv target t) (deriv target t) = 1)
    (hfU : frontier U = r9 1 '' Icc a b ∪ target '' Icc 0 T)
    (e : d6 → d6) (he : ContDiff ℝ ∞ e)
    (normal : ℝ → d6) {height : ℝ → ℝ} (ju : Measurable height)
    {Good : Set ℝ} (aMv : MeasurableSet Good) (dAH : Good =ᵐ[volume] univ)
    (mo : ∀ p ∈ Ioo l u, p ∈ Good → 0 < height p)
    (hnonneg : ∀ p ∈ Ioo l u, 0 ≤ height p)
    (hcap : ∀ p ∈ Ioo l u, height p ≤ h)
    (hbase : ∀ p ∈ Ioo l u, e !₂[p, 0] = r9 1 p)
    (hderiv : ∀ p ∈ Ioo l u, HasDerivAt (fun t => e !₂[p, t]) (normal p) 0)
    (a0A : ∀ p ∈ Ioo l u,
      N.metric.inner (r9 1 p) (normal p) (normal p) = 1)
    (horth : ∀ p ∈ Ioo l u, N.metric.inner (r9 1 p)
      (deriv (r9 1) p) (normal p) = 0)
    (as2 : ∀ p ∈ Ioo l u, 0 < inner ℝ (r9 1 p) (normal p))
    (ow : ∀ p ∈ Ioo l u,
      N.metric.og (fun t => e !₂[p, t]) (Icc 0 (height p)))
    (acX : ∀ p ∈ Ioo l u, InjOn (fun t => e !₂[p, t]) (Icc 0 (height p)))
    (abP : ∀ p ∈ Ioo l u, ∀ t ∈ Icc 0 (height p), e !₂[p, t] ∈ closure U)
    (lU : ∀ p ∈ Ioo l u,
      aD1 N.metric N.connection 1 p ≤ alpha →
      ∀ t ∈ Ioc 0 (height p), 1 < ‖e !₂[p, t]‖)
    (kS : ∀ p ∈ Ioo l u, 0 < height p → height p < h →
      e !₂[p, height p] ∈ frontier U)
    (d7 : ∀ p ∈ Ioo l u,
      aD1 N.metric N.connection 1 p ≤ alpha →
      ∀ t ∈ Icc 0 (height p), ∀ v : d6,
        (1 - delta) ^ 2 *
          (aot N.metric 1 p ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
          N.metric.inner (e !₂[p, t])
            (fderiv ℝ e !₂[p, t] v) (fderiv ℝ e !₂[p, t] v)) : False := by
  have hc : 0 < 1 - delta := by linarith only [aGb]
  obtain ⟨Z, hZ, daG, dAX, l7, afW, al5⟩ :=
    oG7 N hK hdelta aGb hq hqr hh hhq
      aqn aal aeW aed oq bAi hU hV hpV hbV hUV hcover cW hsub
      hal hlu hub p8 uj (by rw [hfU]; exact subset_union_left)
      e he normal ju aMv dAH mo hnonneg hcap hbase hderiv a0A
      horth as2 ow acX abP lU kS d7
  have iaQ := lcv N e he ju hZ
    (fun p hp => Ioo_subset_Icc_self (daG p hp).1) dAX l7
    htarget hT eNy uPQ
    (by
      intro p hp
      have hd := daG p hp
      have hf := afW p hp
      rw [hfU] at hf
      rcases hf with ⟨w, _, heq⟩ | ht
      · have hn := lU p hd.1 hd.2.1 (height p) ⟨hd.2.2.1, le_rfl⟩
        rw [← heq, bg7] at hn
        exact ((lt_irrefl (1 : ℝ)) hn).elim
      · exact ht)
    hc.le (fun p hp => d7 p (daG p hp).1 (daG p hp).2.1
      (height p) ⟨(daG p hp).2.2.1.le, le_rfl⟩)
  have abK := mul_lt_mul_of_pos_left al5 hc
  have lf9 := mul_lt_mul_of_pos_right aGb hq
  simp only [sub_zero] at iaQ
  nlinarith only [abK, iaQ, hTh, hhq, lf9, hq]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uMa
    (N : ajz) {K delta r q mu alpha h : ℝ}
    (hK : N.aW9 K) (hdelta : 0 < delta) (aGb : delta < 1 / 100)
    (hq : 0 < q) (hqr : q ≤ r) (hh : 0 < h) (hhq : h ≤ q / 100)
    (aqn : N.bdL delta r) (aal : 100 * delta / q ≤ alpha)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (oq : Real.sqrt (max K 1) * q ≤ 1 / 2)
    (bAi : aAU N.metric < (1 - delta) ^ 2 * h * (q / 10))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (cW : frontier U = frontier V)
    (hsub : closure U ⊆ ap4)
    {a b l u : ℝ} (hal : a ≤ l) (hlu : l < u) (hub : u ≤ b)
    (p8 : b - a < acA) (uj : aki N.metric 1 l u = q)
    {target₁ target₂ : ℝ → d6}
    (dQB : ContDiff ℝ ∞ target₁) (lf6 : ContDiff ℝ ∞ target₂)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAh : A ≤ h) (hBh : B ≤ h)
    (b5E : InjOn target₁ (Icc 0 A)) (fK4 : InjOn target₂ (Icc 0 B))
    (a6p : ∀ t ∈ Icc 0 A,
      N.metric.inner (target₁ t) (deriv target₁ t) (deriv target₁ t) = 1)
    (a8I : ∀ t ∈ Icc 0 B,
      N.metric.inner (target₂ t) (deriv target₂ t) (deriv target₂ t) = 1)
    (hfU : frontier U = r9 1 '' Icc a b ∪
      (target₁ '' Icc 0 A ∪ target₂ '' Icc 0 B))
    (e : d6 → d6) (he : ContDiff ℝ ∞ e)
    (normal : ℝ → d6) {height : ℝ → ℝ} (ju : Measurable height)
    {Good : Set ℝ} (aMv : MeasurableSet Good) (dAH : Good =ᵐ[volume] univ)
    (mo : ∀ p ∈ Ioo l u, p ∈ Good → 0 < height p)
    (hnonneg : ∀ p ∈ Ioo l u, 0 ≤ height p)
    (hcap : ∀ p ∈ Ioo l u, height p ≤ h)
    (hbase : ∀ p ∈ Ioo l u, e !₂[p, 0] = r9 1 p)
    (hderiv : ∀ p ∈ Ioo l u, HasDerivAt (fun t => e !₂[p, t]) (normal p) 0)
    (a0A : ∀ p ∈ Ioo l u,
      N.metric.inner (r9 1 p) (normal p) (normal p) = 1)
    (horth : ∀ p ∈ Ioo l u, N.metric.inner (r9 1 p)
      (deriv (r9 1) p) (normal p) = 0)
    (as2 : ∀ p ∈ Ioo l u, 0 < inner ℝ (r9 1 p) (normal p))
    (ow : ∀ p ∈ Ioo l u,
      N.metric.og (fun t => e !₂[p, t]) (Icc 0 (height p)))
    (acX : ∀ p ∈ Ioo l u, InjOn (fun t => e !₂[p, t]) (Icc 0 (height p)))
    (abP : ∀ p ∈ Ioo l u, ∀ t ∈ Icc 0 (height p), e !₂[p, t] ∈ closure U)
    (lU : ∀ p ∈ Ioo l u,
      aD1 N.metric N.connection 1 p ≤ alpha →
      ∀ t ∈ Ioc 0 (height p), 1 < ‖e !₂[p, t]‖)
    (kS : ∀ p ∈ Ioo l u, 0 < height p → height p < h →
      e !₂[p, height p] ∈ frontier U)
    (d7 : ∀ p ∈ Ioo l u,
      aD1 N.metric N.connection 1 p ≤ alpha →
      ∀ t ∈ Icc 0 (height p), ∀ v : d6,
        (1 - delta) ^ 2 *
          (aot N.metric 1 p ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
          N.metric.inner (e !₂[p, t])
            (fderiv ℝ e !₂[p, t] v) (fderiv ℝ e !₂[p, t] v)) : False := by
  have hc : 0 < 1 - delta := by linarith only [aGb]
  obtain ⟨Z, hZ, daG, dAX, l7, afW, al5⟩ :=
    oG7 N hK hdelta aGb hq hqr hh hhq
      aqn aal aeW aed oq bAi hU hV hpV hbV hUV hcover cW hsub
      hal hlu hub p8 uj (by rw [hfU]; exact subset_union_left)
      e he normal ju aMv dAH mo hnonneg hcap hbase hderiv a0A
      horth as2 ow acX abP lU kS d7
  have iaQ := uL9 N e he ju hZ
    (fun p hp => Ioo_subset_Icc_self (daG p hp).1) dAX l7
    dQB lf6 hA hB b5E fK4 a6p a8I
    (by
      intro p hp
      have hd := daG p hp
      have hf := afW p hp
      rw [hfU] at hf
      rcases hf with ⟨w, _, heq⟩ | ht
      · have hn := lU p hd.1 hd.2.1 (height p) ⟨hd.2.2.1, le_rfl⟩
        rw [← heq, bg7] at hn
        exact ((lt_irrefl (1 : ℝ)) hn).elim
      · exact ht)
    hc.le (fun p hp => d7 p (daG p hp).1 (daG p hp).2.1
      (height p) ⟨(daG p hp).2.2.1.le, le_rfl⟩)
  have abK := mul_lt_mul_of_pos_left al5 hc
  have lf9 := mul_lt_mul_of_pos_right aGb hq
  simp only [sub_zero] at iaQ
  nlinarith only [abK, iaQ, hAh, hBh, hhq, lf9, hq]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
namespace afB
variable (S : afB.{u})
  (B : aG5.{u} S.setup.C)
noncomputable def eUK : ℝ :=
  2 * max S.ewV B.constant
theorem lVN : 0 < S.eUK B :=
  mul_pos (by norm_num) (S.xmE.trans_le (le_max_left _ _))
theorem pEG :
    S.eUK B / 2 = max S.ewV B.constant := by
  unfold eUK
  ring
theorem pEH :
    S.ewV ≤ S.eUK B / 2 := by
  rw [S.pEG B]
  exact le_max_left _ _
theorem xmF :
    B.constant ≤ S.eUK B / 2 := by
  rw [S.pEG B]
  exact le_max_right _ _
end afB
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
theorem wNv
    (P : byI) : esx := by
  exact nD.wNr P
    (fun _ F => nD.wNw P F)
theorem wNx : esx :=
  wNv wNl
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem w8l
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta : ℝ}
    (lX : 0 < theta) (a79 : theta < E.flow.base.lifetime)
    (t a s : ℕ → ℝ) (ht : ∀ k, t k ∈ Icc 0 theta)
    {t₀ s₀ : ℝ} (ht₀ : t₀ < 1) (bOp : Tendsto t atTop (𝓝 t₀))
    (bEX : Tendsto a atTop atTop) (btU : Tendsto s atTop (𝓝 s₀))
    (q : ℕ → aZ) (order : ℕ) :
    let Q k := (E.flow.connection (t k)).aF
      (bea P E.flow.base E.apb (t k) (a k) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    let b k := (Real.sqrt (Q k))⁻¹
    Tendsto (fun k => ah1 0 (bDn
      (fun u => Q k * aQE P E.flow.base E.apb
        (t k) (a k + b k * u) ^ 2) 1) order (q k, s k)) atTop (𝓝 0) := by
  let Q k := (E.flow.connection (t k)).aF
    (bea P E.flow.base E.apb (t k) (a k) •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  let b k := (Real.sqrt (Q k))⁻¹
  let f k := aQE P E.flow.base E.apb (t k)
  let A k u := Q k * f k (a k + b k * u) ^ 2
  let r k := a k + b k * s k
  have dAl : Tendsto Q atTop (𝓝 (1 / (1 - t₀))) :=
    lSE P E ⟨lX.le, a79⟩ t a ht
      ht₀ bOp bEX
  have hb : Tendsto b atTop (𝓝 ((Real.sqrt (1 / (1 - t₀)))⁻¹)) :=
    ((Real.continuous_sqrt.tendsto _).comp dAl).inv₀
      (Real.sqrt_pos.mpr (one_div_pos.mpr (sub_pos.mpr ht₀))).ne'
  have bOW : Tendsto r atTop atTop := bEX.atTop_add (hb.mul btU)
  have hf (k : ℕ) : ContDiff ℝ ∞ (f k) := by
    have hk : t k ∈ Ico 0 E.flow.base.lifetime := ⟨(ht k).1, (ht k).2.trans_lt a79⟩
    change ContDiff ℝ ∞ (aQE P E.flow.base E.apb (t k))
    rw [bXP P E.flow.base E.apb hk]
    exact cbY _ _ _
  have hA (k : ℕ) : ContDiff ℝ ∞ (A k) :=
    contDiff_const.mul (((hf k).pow 2).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have dEK (m : ℕ) : Tendsto (fun k => iteratedDeriv m (A k) (s k))
      atTop (𝓝 (if m = 0 then 2 else 0)) := by
    have aDT := w9B P E
      lX a79 t r ht ht₀ bOp bOW m
    have oA (k : ℕ) : iteratedDeriv m (A k) (s k) =
        Q k * b k ^ m * iteratedDeriv m (fun u => f k u ^ 2) (r k) := by
      change iteratedDeriv m (fun u => Q k * f k (a k + b k * u) ^ 2) (s k) = _
      rw [iteratedDeriv_const_mul_field]
      have hm : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (m : ℕ∞))
      have hc : ContDiff ℝ m (fun u => f k (a k + u) ^ 2) :=
        (((hf k).pow 2).comp (contDiff_const.add contDiff_id)).of_le hm
      have hh := congrFun (iteratedDeriv_comp_const_mul hc (b k)) (s k)
      rw [iteratedDeriv_comp_const_add (f := fun u => f k u ^ 2) (s := a k) (n := m)] at hh
      rw [hh]
      exact mul_assoc _ _ _ |>.symm
    have hh := (dAl.mul (hb.pow m)).mul aDT
    have hvalue : (1 / (1 - t₀)) * ((Real.sqrt (1 / (1 - t₀)))⁻¹) ^ m *
        (if m = 0 then 2 * (1 - t₀) else 0) = (if m = 0 then 2 else 0) := by
      by_cases hm : m = 0
      · simp only [hm, pow_zero, mul_one, ite_true]
        field_simp [(sub_pos.mpr ht₀).ne']
      · simp only [if_neg hm, mul_zero]
    rw [hvalue] at hh
    simpa only [oA, f] using hh
  apply pAe A (fun _ => 1) s s₀ q order
    btU tendsto_const_nhds (fun k => (hA k).contDiffAt)
  intro m _hm
  have hm : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (m : ℕ∞))
  have zL : Tendsto (fun k => iteratedDeriv m (fun u => A k u - 2) (s k))
      atTop (𝓝 0) := by
    have heq (k : ℕ) : iteratedDeriv m (fun u => A k u - 2) (s k) =
        iteratedDeriv m (A k) (s k) - (if m = 0 then 2 else 0) := by
      rw [iteratedDeriv_fun_sub ((hA k).contDiffAt.of_le hm) contDiffAt_const,
        iteratedDeriv_const]
    simp_rw [heq]
    simpa only [sub_self] using (dEK m).sub_const (if m = 0 then 2 else 0)
  have hh := ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).continuous.tendsto 0).comp
    zL
  simpa only [iteratedFDeriv_eq_equiv_comp, Function.comp_def, map_zero] using hh
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
theorem pBa (q : aZ) {a : ℝ}
    (ha : 0 ≤ a) :
    acJ g ‖a9i g nY hcomplete (a • q.val)‖ = a := by
  rw [lRN, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
    norm_eq_of_mem_sphere, mul_one]
  exact (aAl g nY hcomplete).apply_symm_apply a
theorem xd4 (P : aov)
    (D : aO g) (hsec : D.ahW)
    (q : aZ) {a b Q epsilon : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hQ : 0 < Q) (he : 0 < epsilon)
    (hunit : Q * b ^ 2 = 1)
    (aao : Q * avv g nY hcomplete a ^ 2 < 4)
    (aMU : 4 * b < a - b * epsilon⁻¹) :
    Q < 4 * D.aF
      (a9i g nY hcomplete ((a - b * epsilon⁻¹) • q.val)) := by
  let f := avv g nY hcomplete a
  let a' := a - b * epsilon⁻¹
  let y := a9i g nY hcomplete (a' • q.val)
  have hf : 0 < f := cTg g nY hcomplete ha
  have hfb : f < 2 * b := by
    have hsq : f ^ 2 < 4 * b ^ 2 := by
      apply (mul_lt_mul_iff_of_pos_left hQ).mp
      nlinarith only [aao, hunit]
    nlinarith only [hsq, hf, hb]
  have ha' : 0 < a' := (mul_pos (by norm_num) hb).trans aMU
  have hr : acJ g ‖y‖ = a' :=
    pBa g nY hcomplete q ha'.le
  have hw : 0 < b * epsilon⁻¹ := mul_pos hb (inv_pos.mpr he)
  have hs := lTu P g D nY hcomplete hsec ha y
    (by rw [hr]; change 2 * f ≤ a'; linarith only [hfb, aMU])
    (by rw [hr]; dsimp only [a']; linarith only [hw])
  have hR : 0 < D.aF y := by
    by_contra hbad
    have hprod := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg f) (not_lt.mp hbad)
    change 1 ≤ f ^ 2 * D.aF y at hs
    linarith only [hs, hprod]
  have hmul := mul_lt_mul_of_pos_right aao hR
  have hscalar := mul_le_mul_of_nonneg_left hs hQ.le
  change Q < 4 * D.aF y
  nlinarith only [hmul, hscalar]
theorem xd5 {Q Q' b b' : ℝ}
    (hQ' : 0 < Q') (hb : 0 < b) (hb' : 0 < b')
    (hunit : Q * b ^ 2 = 1) (bHE : Q' * b' ^ 2 = 1)
    (hscalar : Q < 4 * Q') : b' < 2 * b := by
  have h := mul_lt_mul_of_pos_right hscalar (sq_pos_of_pos hb)
  rw [hunit] at h
  have hsq : b' ^ 2 < 4 * b ^ 2 := by
    apply (mul_lt_mul_iff_of_pos_left hQ').mp
    nlinarith only [h, bHE]
  nlinarith only [hsq, hb', hb]
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
open Uniqueness
local notation "V" => cZ
theorem xdU
    (P : aov) {g₀ : k5}
    (E : agj g₀) (t : ℕ → ℝ) (x : ℕ → V)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) {kappa : ℝ}
    (A : bPZ L.limit kappa)
    {D J : ℝ} (hD : 0 ≤ D) (hJ : 0 < J)
    (hd : ∀ k, ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k)) ≤ D) :
    ∃ y : L.limit.rS.carrier, ∃ m U B : ℝ,
      0 < m ∧ 0 < U ∧ 0 < B ∧ ∀ᶠ k in atTop,
        let Q := (afJ P E t x ht hR).scale (L.subsequence k)
        let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
        let g := E.flow.metric (t (L.subsequence k))
        let G : RiemannianMetric 3 V := M13.ado g Q hQ
        let y' := ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val
        let R := (E.flow.connection (t (L.subsequence k))).aF y'
        m * Q ≤ R ∧ R ≤ U * Q ∧
        J + acJ g ‖x (L.subsequence k)‖ * Real.sqrt R <
          acJ g ‖y'‖ * Real.sqrt R ∧
        G.edist (x (L.subsequence k)) y' < ENNReal.ofReal B := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  obtain ⟨B₀, hB₀, xdV⟩ := xdW P E t x ht hR L A
  let U := B₀ + 1
  have hU : 0 < U := by dsimp only [U]; positivity
  let K := J + D * Real.sqrt U + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨jKd, hd₁, ach⟩ := xdX P
  obtain ⟨jKe, hd₂, htip⟩ := xbo
  let delta := min jKd (min jKe (4 * K)⁻¹)
  have hdelta : 0 < delta := lt_min hd₁ (lt_min hd₂ (inv_pos.mpr (by positivity)))
  have aZL : delta ≤ jKd := min_le_left _ _
  have xdY : delta ≤ jKe := (min_le_right _ _).trans (min_le_left _ _)
  have pA2 : 4 * K ≤ delta⁻¹ := by
    have hbound : delta ≤ (4 * K)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    simpa only [inv_inv] using
      (inv_le_inv₀ (inv_pos.mpr (show 0 < 4 * K by positivity)) hdelta).mpr hbound
  obtain ⟨N, hNe, hND, hNc, j, hNj⟩ := ach delta hdelta aZL E t x ht hR L A
  let y := N.center
  let r := (L.limit.flow.connection 0).aF y
  have hr : 0 < r := by
    change 0 < (L.limit.flow.connection 0).aF N.center
    rw [← hND]
    exact N.aiy
  let m := r / 2
  have hm : 0 < m := half_pos hr
  have hrU : r < U := (xdV y).trans_lt (by dsimp only [U]; linarith)
  have hscalar := pzn P E t x ht hR L y
  have xdZ := hscalar.eventually (eventually_gt_nhds (half_lt_self hr))
  have xd0 := hscalar.eventually (eventually_lt_nhds hrU)
  have xd1 := htip P E t x ht hR L N (hNe.symm ▸ xdY) hND hNc j hNj
  obtain ⟨B, hB, azo⟩ := w85 P E t x ht hR L y
  refine ⟨y, m, U, B, hm, hU, hB, ?_⟩
  filter_upwards [xdZ, xd0, xd1, azo] with k hlo hhi acH iJ
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (afJ P E t x ht hR).aez (L.subsequence k)
  let g : RiemannianMetric 3 V := E.flow.metric (t (L.subsequence k))
  let alH := E.apb (t (L.subsequence k)) (ht _)
  let hc := E.complete (t (L.subsequence k)) (ht _)
  let y' := ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val
  let R := (E.flow.connection (t (L.subsequence k))).aF y'
  have aja : 0 < R := E.ahx (ht _) y'
  have hlo' : m * Q ≤ R := (le_div_iff₀ hQ).mp hlo.le
  have bZX : R ≤ U * Q := (div_le_iff₀ hQ).mp hhi.le
  have hbase : acJ g ‖x (L.subsequence k)‖ * Real.sqrt Q ≤ D := by
    have hh := hd (L.subsequence k)
    rw [dql g alH hc P,
      ENNReal.toReal_ofReal (by
        simpa only [aXq] using
          (aRr g).monotone (norm_nonneg (x (L.subsequence k))))] at hh
    simpa only [Q, cCa] using hh
  have ads : 0 ≤ acJ g ‖x (L.subsequence k)‖ := by
    simpa only [aXq] using
      (aRr g).monotone (norm_nonneg (x (L.subsequence k)))
  have yT : Real.sqrt R ≤ Real.sqrt U * Real.sqrt Q := by
    simpa only [Real.sqrt_mul hU.le] using Real.sqrt_le_sqrt bZX
  have xd2 : acJ g ‖x (L.subsequence k)‖ * Real.sqrt R ≤
      D * Real.sqrt U := by
    calc
      _ ≤ acJ g ‖x (L.subsequence k)‖ * (Real.sqrt U * Real.sqrt Q) :=
        mul_le_mul_of_nonneg_left yT ads
      _ = (acJ g ‖x (L.subsequence k)‖ * Real.sqrt Q) * Real.sqrt U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbase (Real.sqrt_nonneg U)
  have hf : delta⁻¹ / 4 ≤ acJ g ‖y'‖ * Real.sqrt R := by
    rw [hNe] at acH
    change delta⁻¹ / 4 ≤ (g.edist 0 y').toReal * Real.sqrt R at acH
    rw [dql g alH hc P,
      ENNReal.toReal_ofReal (by
        simpa only [aXq] using
          (aRr g).monotone (norm_nonneg y'))] at acH
    exact acH
  refine ⟨hlo', bZX, ?_, iJ⟩
  dsimp only [K] at pA2
  linarith only [pA2, hf, xd2]
end PoincareMT.lN.aiF
end
