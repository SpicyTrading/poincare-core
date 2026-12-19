/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part476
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
theorem jxf
    (N : ajz) {alpha beta : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    {a b A B r rho : ℝ} (hab : a < b) (hA : 0 < A) (hB : 0 < B)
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
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (hfV : frontier V = frontier U)
    (cW : frontier U = r9 1 '' Icc a b ∪
      (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hsub : closure U ⊆ ap4)
    {K delta mu : ℝ} (hK : N.aW9 K)
    (hdelta : 0 < delta) (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (aao : aki N.metric 1 a b / 2 + max A B ≤ rho)
    (hangle : Real.sqrt (max K 1) * rho ≤ Real.pi / 4) :
    (Real.cos (Real.sqrt (max K 1) * rho) * aki N.metric 1 a b ≤
      (Real.sin (Real.sqrt (max K 1) * rho) / Real.sqrt (max K 1)) *
        aMs N.metric N.connection 1 a b) ∧
    aki N.metric 1 a b ≤
      2 * rho * aMs N.metric N.connection 1 a b := by
  have aaS : 0 < Real.sqrt (max K 1) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_right K 1))
  have b0O : K ≤ Real.sqrt (max K 1) ^ 2 := by
    rw [Real.sq_sqrt (zero_le_one.trans (le_max_right K 1))]
    exact le_max_left K 1
  have das : Real.sqrt (max K 1) *
      (aki N.metric 1 a b / 2 + max A B) < Real.pi :=
    ((mul_le_mul_of_nonneg_left aao aaS.le).trans hangle).trans_lt
      (by linarith [Real.pi_pos])
  obtain ⟨e, Omega, u, ho, hz, _, he, hm, hg, ow, ab8, hu, azI, c0i, huR,
      gvy, h9y, _, _, huA, huB⟩ :=
    uFF N ha hb hab hA hB hai hbi ha0 hb0 nZ
      ao6 bCA bCB aVI aVJ aUs aXb a5w a6C bvC bAj
      p8 tO hU hV hpV hbV hUV hcover hfV cW hsub hK hdelta aqn aeW aed
      aaS b0O das
  have cAc : Real.cos (Real.sqrt (max K 1) * rho) * aki N.metric 1 a b ≤
      (Real.sin (Real.sqrt (max K 1) * rho) / Real.sqrt (max K 1)) *
        aMs N.metric N.connection 1 a b := by
    apply uFH N K hK ho hz he ow hm hg ab8
      hangle hab.le hu azI h9y c0i (fun s hs => (huR s hs).trans aao)
      (fun s hs t ht => hsub (gvy s hs t (Ioo_subset_Icc_self ht)))
    · exact oEO N
        (((contMDiffOn_iff_contDiffOn.mp he).contDiffAt
          (ho.mem_nhds (azI ⟨le_rfl, hab.le⟩))).differentiableAt (by simp))
        (ha.differentiable (by simp) 0) huA bCA _
    · exact oEO N
        (((contMDiffOn_iff_contDiffOn.mp he).contDiffAt
          (ho.mem_nhds (azI ⟨hab.le, le_rfl⟩))).differentiableAt (by simp))
        (hb.differentiable (by simp) 0) huB bCB _
  have hlen := c0d N 1 a b hab.le
  have jD : 0 < rho := by linarith only [hA, hlen, le_max_left A B, aao]
  exact ⟨cAc, h9z jD aaS hangle
    hlen (h9A N 1 a b hab.le) cAc⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
open adv
set_option maxHeartbeats 6400000 in
theorem u7b
    (P : kD.{u}) (T0 : aKf.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 200 : ℝ) ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ oB →
        ∀ C : ℝ, 0 < C → ∀ A : ℝ, 0 ≤ A →
          (∀ n : ℕ, amR.{u} epsilon C A
            ((n : ℝ) + 1) ((n : ℝ) + 1)) → False := by
  classical
  obtain ⟨eH, heH, u7c, acg⟩ :=
    u7d P T0
  obtain ⟨eG, heG, _heGsmall, apj⟩ :=
    u7e P
  obtain ⟨oOS, u7f, _heRecutSmall, b1e⟩ :=
    u7g P
  obtain ⟨oOT, u7h, _heCurvSmall, acn⟩ :=
    u7i P
  obtain ⟨oOU, u7j, _heFinalSmall, hfinal⟩ :=
    u7k P
  obtain ⟨oOV, u7l, _heDistanceSmall, azo⟩ :=
    u7m P
  obtain ⟨llj, ae18, _heScalarSmall, u7n⟩ :=
    u7o.{0}
  obtain ⟨oOW, ae19, _heRatioSmall, u7p⟩ :=
    iG.cIg.{0}
  let oB := min eH (min eG (min oOS (min oOT
    (min oOU (min oOV (min (llj / 2)
      (min (oOW / 2) (bqP / 2))))))))
  have aQs : 0 < oB :=
    lt_min heH (lt_min heG (lt_min u7f (lt_min u7h
      (lt_min u7j (lt_min u7l (lt_min (by positivity)
        (lt_min (by positivity) (div_pos fgv (by norm_num)))))))))
  refine ⟨oB, aQs, (min_le_left _ _).trans u7c, ?_⟩
  intro epsilon hepsilon cQ C hC A _hA E
  have hbounds : epsilon ≤ eH ∧ epsilon ≤ eG ∧ epsilon ≤ oOS ∧
      epsilon ≤ oOT ∧ epsilon ≤ oOU ∧ epsilon ≤ oOV ∧
      epsilon ≤ llj / 2 ∧ epsilon ≤ oOW / 2 ∧
      epsilon ≤ bqP / 2 := by
    simpa only [oB, le_min_iff] using cQ
  obtain ⟨hH, hG, u7q, bdD, hFinal, u7r, bau, u7s, bCI⟩ := hbounds
  obtain ⟨H⟩ := acg epsilon C A hepsilon hH hC E
  obtain ⟨W, G, _hcritical⟩ := apj H hG
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let := G.f9.measurableSpace
  let := G.f9.borelSpace
  let := G.f9.t2Space
  let := G.f9.t3Space
  let := G.f9.abd
  let D0 : aO G.adP :=
    Classical.choice (ctC G.adP)
  obtain ⟨Z⟩ := b1e H W u7q G D0
  let T := Z.iG.iG
  let B := Z.model
  let U := Z.region
  have hfinite (p q : U) : adk G.adP
      (U : Set G.f9.carrier) (p : G.f9.carrier)
      (q : G.f9.carrier) ≠ ⊤ := by
    have hle : adk G.adP (U : Set G.f9.carrier)
        (p : G.f9.carrier) (q : G.f9.carrier) ≤
          aog G.adP (U : Set G.f9.carrier) :=
      le_sSup ⟨(p, q), rfl⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle.trans Z.esQ)
  let := aD6 G.adP U hfinite
  have fgw : IsPreconnected (U : Set G.f9.carrier) := by
    rw [Z.jAZ]
    exact B.idB true (by norm_num) (by norm_num)
  let : PreconnectedSpace U := Subtype.preconnectedSpace fgw
  let DU : aO (ag0 G.adP U) :=
    Classical.choice (ctC (ag0 G.adP U))
  have hsec : DU.ahW :=
    (acn H W bdD G D0).2 U DU
  have oOX : T.epsilon = 2 * epsilon :=
    Z.iG.aaX.trans Z.byi
  have hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        D0.aF y ≤ 2 * D0.aF z := by
    intro i hi
    apply u7p G.f9.carrier G.adP D0 (T.chain.b9 i)
    rw [T.chain.aaX i hi, oOX]
    linarith only [u7s]
  have u7t : T.epsilon ≤ bqP := by
    rw [oOX]
    linarith only [bCI]
  obtain ⟨S⟩ := u7u T B U Z.jAZ
    Z.llk D0 D0.ayr.continuousOn hratio
    Z.bts Z.oOY Z.esQ u7t hfinite DU hsec
  have cW : IsCompact (frontier (U : Set G.f9.carrier)) := by
    rw [Z.frontier_eq]
    exact B.idC
  have hcover : Z.cover.epsilon ≤ llj := by
    rw [Z.byi]
    linarith only [bau]
  have mo (x : U) : 0 < D0.aF (x : G.f9.carrier) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (Z.dBA x x.property)
  obtain ⟨oOZ, u7v, aDj, _hPheight, _hQheight⟩ :=
    oO0 T B U S.wall hfinite
      S.endPoint S.alpha S.jA0 S.jA1 S.jA2 S.llm
  obtain ⟨adu, B0, rho, phi, _heta0, _hetaP, _hB0, jD,
      _hrhoBounds, _hphi, z4⟩ :=
    u7n G.f9.carrier G.adP D0 Z.cover.X T B U
      Z.jAZ cW Z.llk Z.cover Z.dnt hcover hratio
      Z.bts mo S.wall hfinite DU hsec S.endPoint S.alpha
      S.jA1 S.jA0 S.gxy S.jA2 S.segments
      oOZ u7v aDj
  let d : ℕ → ℝ := fun i => adu / ((phi i : ℝ) + 2)
  let x0 : ℕ → U := fun i => oOZ.point (d i)
  let R : ℕ → ℝ := fun i => D0.aF (x0 i : G.f9.carrier)
  let q : ℕ → G.f9.carrier := fun i => (x0 i : G.f9.carrier)
  let m := Real.sqrt rho
  have hm : 0 < m := Real.sqrt_pos.2 jD
  obtain ⟨hpoint, _hd, _hcompletion, hR, _hproduct, aiA,
    _hclock, _hscaledRadius⟩ := z4
  have aja (i : ℕ) : 0 < R i := (hpoint i).2.2.2.2.1
  have hcenter : Tendsto
      (fun i => Real.sqrt (R i) * dist (x0 i : UniformSpace.Completion U) S.endPoint)
      atTop (𝓝 m) := by
    apply aiA.congr'
    exact Eventually.of_forall (fun i => by
      dsimp [R, x0]
      rw [(hpoint i).2.2.1])
  obtain ⟨D⟩ := hfinal H W hFinal G D0 q Z.initial Z.oO1
    Z.sigma Z.oO2 Z.graphs Z.oO3 Z.oO4
    Z.oO5 (fun i => Z.oO6 (q i) (x0 i).property)
  obtain ⟨eta, jh, a, ha, ham, Fc, yZ, hscalar, _horthonormal,
    x, u7w, c0R, tO⟩ :=
      azo H W u7r G D0 q Z.sigma D U hfinite
        (fun i => (x0 i).property) B Z.frontier_eq hR m hm
  exact u7x aXQ.{0}
    T B U hfinite S ha hm ham Fc yZ hscalar
    (fun i => x0 (eta i)) (fun i => R (eta i)) (fun i => aja (eta i))
    (hR.comp jh.tendsto_atTop) (hcenter.comp jh.tendsto_atTop)
    x u7w (fun z w => c0R.tendsto_at (mem_univ (z, w))) tO
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "V" => EuclideanSpace ℝ (Fin 3)
private theorem lTv
    {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
    {g h : RiemannianMetric 3 M} (heq : g = h)
    (D : aO g) (D' : aO h) (x : M) :
    D.aF x = D'.aF x := by
  subst h
  exact D.aMm D' x
theorem xcY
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
    ∀ {delta gamma epsilon C : ℝ},
      cbz A.solution delta C → 0 < delta → delta ≤ gamma →
      0 < epsilon → epsilon < 1 / 2 → gamma ≤ epsilon / 4 →
      ((⌊gamma⁻¹⌋₊ + 1 : ℕ) : ℝ) *
        (18 + 32 * 2 ^ (⌊gamma⁻¹⌋₊ + 2)) * delta ^ 2 < gamma ^ 2 →
      ∀ᶠ k in atTop, Nonempty (a6W E.atlas E.flow (t (L.subsequence k))
        epsilon (x (L.subsequence k)) (Ioc (-(1 + epsilon)) 0)) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  intro delta gamma epsilon C H hdelta hdg he aSk hge cQ
  obtain ⟨⟨model⟩, N, hcenter, j, agz⟩ :=
    xaM P E t x ht hR hd L A H
  have hscalar : (A.solution.flow.connection 0).aF N.center = 1 := by
    rw [hcenter]
    exact (lTv (A.ahN 0 le_rfl)
      (A.solution.flow.connection 0) (L.limit.flow.connection 0) L.limit.base).trans
        L.limit.bC9
  have mK : aiP delta (Ioc (-1 : ℝ) 0)
      (fun u => oP (L.limit.flow.metric u) N.adU.cO) := by
    apply jRh _ N.aj0
    intro u hu z _ v w
    rw [hscalar, div_one, zero_add, one_mul, A.ahN u hu.2]
  have axC : ∀ u ≤ 0, ∀ z v w,
      oP (L.limit.flow.metric u) N.adU.cO z v w =
        (1 + 2 * u) * oP (L.limit.flow.metric 0)
          N.adU.cO z v w -
        2 * u * oP (L.limit.flow.metric (-1 / 2))
          N.adU.cO z v w := by
    intro u hu z v w
    have h := xas model N.adU.cO
      1 zero_lt_one u hu z v w
    simpa only [div_one, one_mul, A.ahN u hu, A.ahN 0 le_rfl,
      A.ahN (-1 / 2) (by norm_num)] using h
  have atN := mK.xcZ hdelta hdg epsilon
    (by linarith) cQ axC
  exact w96 P E.atlas E t x ht hR L
    (A.solution.flow.metric 0) N.adU (N.bhz.trans hcenter)
    j agz gamma epsilon (hdelta.trans_le hdg) he aSk
    (N.aZU.trans_le hdg) hge atN
theorem xbf
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) {kappa : ℝ}
    (A : bPZ L.limit kappa)
    (epsilon : ℝ) (he : 0 < epsilon) (aSk : epsilon < 1 / 2) :
    ∀ᶠ k in atTop, Nonempty (a6W E.atlas E.flow (t (L.subsequence k))
      epsilon (x (L.subsequence k)) (Ioc (-(1 + epsilon)) 0)) := by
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
  have kN : 0 < epsilon / 4 := div_pos he (by norm_num)
  obtain ⟨delta, hdelta, hdg, hdb, cQ⟩ :=
    xc1 (epsilon / 4) (b1O / 2) kN (by positivity)
  have xc2 : delta < b1O := hdb.trans_lt (by linarith)
  obtain ⟨C, _hC, lTw⟩ := ayf delta hdelta xc2
  exact xcY P E t x ht hR hd L A
    (lTw A.solution).alternatives hdelta hdg he aSk le_rfl cQ
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
open Uniqueness
local notation "V" => cZ
theorem w8V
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
      ∀ (idx : ℕ → ℕ), Tendsto idx atTop atTop →
      let Q k := (afJ P E t x ht hR).scale (L.subsequence (idx k))
      let hQ k := (afJ P E t x ht hR).aez (L.subsequence (idx k))
      let G (k : ℕ) : RiemannianMetric 3 V :=
        M13.ado (E.flow.metric (t (L.subsequence (idx k)))) (Q k) (hQ k)
      let alH k := b6S
        (E.apb (t (L.subsequence (idx k))) (ht _)) (Q k) (hQ k)
      let hc k := cCc (E.flow.metric (t (L.subsequence (idx k))))
        (E.complete (t (L.subsequence (idx k))) (ht _)) (Q k) (hQ k)
      let a k := acJ (G k) ‖x (L.subsequence (idx k))‖
      ∀ (s : ℕ → ℝ) (length : ℝ), 0 ≤ length →
        (∀ᶠ k in atTop, |s k - a k| ≤ length) → ∀ m : ℕ,
        Tendsto (fun k => iteratedDeriv m
          (fun u => avv (G k) (alH k) (hc k) u ^ 2) (s k))
          atTop (𝓝 (if m = 0 then 2 else 0)) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  intro N idx hidx
  dsimp only
  let Q k := (afJ P E t x ht hR).scale (L.subsequence (idx k))
  have hQ (k : ℕ) : 0 < Q k :=
    (afJ P E t x ht hR).aez (L.subsequence (idx k))
  let G (k : ℕ) : RiemannianMetric 3 V :=
    M13.ado (E.flow.metric (t (L.subsequence (idx k)))) (Q k) (hQ k)
  have alH k := b6S
    (E.apb (t (L.subsequence (idx k))) (ht _)) (Q k) (hQ k)
  have hc k := cCc (E.flow.metric (t (L.subsequence (idx k))))
    (E.complete (t (L.subsequence (idx k))) (ht _)) (Q k) (hQ k)
  let D k := M13.aol (E.flow.connection (t (L.subsequence (idx k))))
    (Q k) (hQ k)
  have hsec k : (D k).ahW :=
    jRw
      (E.flow.connection (t (L.subsequence (idx k))))
      (E.bk5 (t (L.subsequence (idx k))) (ht _)) (Q k) (hQ k)
  let a k := acJ (G k) ‖x (L.subsequence (idx k))‖
  obtain ⟨ha₀, aKi⟩ := pz6 P E t x ht hR hd L
  have ha : Tendsto a atTop atTop := ha₀.comp hidx
  have hcenter := aKi.comp hidx
  intro s length uj ad6
  have hs : ∀ᶠ k in atTop, 0 < s k := by
    filter_upwards [ha.eventually (eventually_gt_atTop (length + 1)), ad6]
      with k hak hsk
    linarith [(abs_le.mp hsk).1]
  have hvalue := w93 G alH hc D hsec a s ha hcenter
    uj ad6
  apply w94 G alH hc s hs hvalue
  intro m
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have hball := hidx.eventually (w95
    P E t x ht hR hd L A N m (length + 1) epsilon (by positivity) hepsilon)
  filter_upwards [hs, ad6, hball] with k hsk hck hbk
  obtain ⟨y, hys, hyd⟩ := pz7 (G k) (alH k) (hc k)
    P (x (L.subsequence (idx k))) hsk
  have hymem : y ∈ (G k).ball (x (L.subsequence (idx k))) (length + 1) := by
    exact hyd.trans_lt ((ENNReal.ofReal_le_ofReal hck).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < length + 1)).mpr
        (by linarith)))
  have hh := hbk y hymem
  rw [hys] at hh
  simpa only [Real.dist_eq, sub_zero] using hh
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
theorem w4C
    (P : kD.{0}) {g₀ : k5}
    (G : ao0 g₀)
    (nY : ∀ t ∈ Ico 0 G.lifetime,
      ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x u v : cZ,
        (G.flow.metric t).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (G.flow.metric t).inner x u v)
    {T : ℝ} (hT : 0 ≤ T) (aFN : T < G.lifetime) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 T, ∀ r ≥ 1,
      c ≤ aQE P G nY t r := by
  have ht (t : ℝ) (h : t ∈ Icc 0 T) : t ∈ Ico 0 G.lifetime :=
    ⟨h.1, h.2.trans_lt aFN⟩
  have hc : ContinuousOn (fun t => aQE P G nY t 1) (Icc 0 T) :=
    (w4o G P nY hT aFN).comp
      (continuousOn_id.prodMk continuousOn_const) (fun _ ha => ⟨ha, mem_univ _⟩)
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) hc
  have hpos : 0 < aQE P G nY a 1 := by
    rw [bXP P G nY (ht a ha)]
    exact cTg _ _ _ zero_lt_one
  refine ⟨aQE P G nY a 1, hpos, ?_⟩
  intro t htime r hr
  have hs : ContDiff ℝ ∞ (aQE P G nY t) := by
    rw [bXP P G nY (ht t htime)]
    exact cbY _ _ _
  have hmono : MonotoneOn (aQE P G nY t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hs.continuous.continuousOn
      (hs.differentiable (by simp)).differentiableOn
    intro s hs
    exact (jQ2 P G nY (ht t htime) (interior_subset hs)).1
  have hone : (1 : ℝ) ∈ Ici 0 := by norm_num
  have hrad : r ∈ Ici 0 := by change (0 : ℝ) ≤ r; exact zero_le_one.trans hr
  exact (hmin htime).trans (hmono hone hrad hr)
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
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
theorem w4c :
    ∃ R : ℝ, 0 < R ∧ ∀ s, R ≤ s → cnx P G nY 0 s = 0 := by
  obtain ⟨R, hR, hslope⟩ := w4d g₀ H
  refine ⟨R, hR, ?_⟩
  intro s hs
  have ht : (0 : ℝ) ∈ Ico 0 G.lifetime := ⟨le_rfl, G.ayl⟩
  change deriv (aQE P G nY 0) s = 0
  rw [bXP P G nY ht]
  have aeF (g h : RiemannianMetric 3 cZ)
      (hg : _) (hc : mC g) (hh : _) (hd : mC h)
      (heq : g = h) : avv g hg hc =
        avv h hh hd := by
    subst h
    rfl
  rw [aeF _ _ _ _ _ _ G.aPW]
  exact hslope s hs
theorem w4e {T : ℝ} (hT : 0 < T)
    (aFN : T < G.lifetime) :
    ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ s ≥ 0,
      (1 + s ^ 2) ^ N * cnx P G nY t s ≤ C := by
  obtain ⟨R, _, hstart⟩ := w4c P H G nY
  obtain ⟨K, hK, kq⟩ := G.bf1 T hT.le aFN
  obtain ⟨V, hV, aev⟩ := w3v P G hT.le aFN
  have hvalid (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Ico 0 G.lifetime :=
    ⟨ht.1, ht.2.trans_lt aFN⟩
  have hcont := (w4f G P nY hT.le aFN).mono
    (show Icc 0 T ×ˢ Ici (0 : ℝ) ⊆ Icc 0 T ×ˢ univ from
      fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (_hs : 0 ≤ s) :
      |fmj P G nY t s| ≤ V := by
    rw [lRt P G nY (hvalid t ht)]
    exact aev t ht (nY t (hvalid t ht)) s
  have hc (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : 0 ≤ s) :
      gGp P G nY t s ≤ 9 * K :=
    (w3S P G nY hK aFN
      (fun t ht x => (le_abs_self _).trans (kq t ht x)) ht hs).2
  refine ebR.w4g
    hT (mul_nonneg (by norm_num) hK) hV.le hcont
    (fun t ht => pyf P G nY (hvalid t ht))
    (fun t ht s hs => (jQ2 P G nY (hvalid t ht) hs).2)
    hv hc hstart ?_
  intro t ht s hs
  exact (w4h P G nY
    ⟨ht.1, ht.2.trans_lt aFN⟩ hs).hasDerivWithinAt
end PoincareMT.lN.Uniqueness
end
