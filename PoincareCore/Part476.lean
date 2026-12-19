/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part475
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem uFF
    (N : ajz) {alpha beta : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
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
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (hfV : frontier V = frontier U)
    (cW : frontier U = r9 1 '' Icc a b ∪
      (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hsub : closure U ⊆ ap4)
    {K delta mu kappa : ℝ} (hK : N.aW9 K)
    (hdelta : 0 < delta) (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (aaS : 0 < kappa) (b0O : K ≤ kappa ^ 2)
    (aao : kappa * (aki N.metric 1 a b / 2 + max A B) < Real.pi) :
    let R := aki N.metric 1 a b / 2 + max A B
    ∃ (e : d6 → d6) (Omega : Set d6)
      (u : ℝ → d6),
      IsOpen Omega ∧ (0 : d6) ∈ Omega ∧ e 0 = alpha A ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e Omega ∧
      (∀ v w : d6,
        N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 v)
          (mfderiv (𝓡 2) (𝓡 2) e 0 w) = inner ℝ v w) ∧
      (∀ v ∈ Omega, ∀ w : d6,
        N.metric.c7 e v v w = inner ℝ v w) ∧
      (∀ v ∈ Omega, N.metric.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Omega}) ∧
      (∀ v ∈ Omega, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Omega) ∧
      ContinuousOn u (Icc a b) ∧ MapsTo u (Icc a b) Omega ∧
      (∀ s ∈ Icc a b, u s ≠ 0) ∧ (∀ s ∈ Icc a b, ‖u s‖ ≤ R) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, e (t • u s) ∈ closure U) ∧
      (∀ s ∈ Icc a b, e (u s) = r9 1 s) ∧
      ‖u a‖ = A ∧ ‖u b‖ = B ∧
      (∀ t ∈ Icc (0 : ℝ) 1, e (t • u a) = alpha (A - A * t)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, e (t • u b) = beta (B - B * t) := by
  intro R
  have hR : 0 < R := by
    have hlen := c0d N 1 a b hab.le
    dsimp only [R]
    linarith only [hA, hlen, le_max_left A B]
  obtain ⟨e, Omega, ho, hz, _, he0, h9x, he, hm, hg, ow, ab8, an4, hex,
      ⟨vA, _, hnA, uFI⟩, vB, _, hnB, uFJ⟩ :=
    uFt N ha hb hab hA hB hai hbi
      ha0 hb0 nZ
      ao6 bCA bCB aVI aVJ aUs aXb a5w a6C bvC bAj
      p8 tO hU hV hpV hbV hUV hcover hfV cW hsub hK aqn aeW aed
  obtain ⟨phi, L, jw, hzero, _, _, aij⟩ :=
    uFK N ha hb hab hA hB hai hbi ha0 hb0 nZ
      ao6 bCA bCB aVI aVJ aUs aXb a5w a6C bvC bAj
      p8 tO hU hV hpV hUV hcover hfV cW hsub hK aqn aeW aed
  have hball : closedBall (0 : d6) R ⊆ ball 0 (2 * R) := by
    intro v hv
    rw [mem_ball, dist_zero_right]
    have hn : ‖v‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hv
    linarith
  have fe8 : ContinuousOn e (closedBall 0 R) :=
    (contMDiffOn_iff_contDiffOn.mp h9x).continuousOn.mono hball
  have oEP (v : d6) (hvR : ‖v‖ ≤ R)
      (abP : ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ closure U) : v ∈ Omega :=
    an4 v (hball (by simpa only [mem_closedBall, dist_zero_right] using hvR))
      (fun t ht => hsub (abP t ht))
  have cQ : max K 0 * aAU N.metric < Real.pi / 2 := by
    have hm := mul_le_mul_of_nonneg_left aeW.le (le_max_right K 0)
    linarith
  have hinj := uFL N hK cQ aaS b0O aao
    hU hV hpV hbV hUV hcover hfV.symm hsub ho hz he fe8 hm ow ab8 oEP hg L
    (he0.symm ▸ jw) (he0.symm ▸ hzero)
    (he0.symm ▸ aij.mono (fun _ h => h.mp))
  have hunique : ∀ p ∈ Icc a b, ∃! v : d6,
      (‖v‖ ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ closure U) ∧
        e v = r9 1 p := by
    intro p hp
    obtain ⟨v, _, _, hvR, dmS, cGt⟩ := hex p hp
    exact ⟨v, ⟨⟨hvR, dmS⟩, cGt⟩,
      fun w hw => hinj hw.1 ⟨hvR, dmS⟩ (hw.2.trans cGt.symm)⟩
  obtain ⟨u, hu, huR, gvy, h9y⟩ :=
    uFM fe8 isClosed_closure hunique
  have identify (gamma : ℝ → d6) (T p : ℝ) (hT : 0 ≤ T) (hTR : T ≤ R)
      (hp : p ∈ Icc a b) (axj : gamma 0 = r9 1 p)
      (uFN : MapsTo gamma (Icc 0 T) (closure U))
      (v : d6) (hnorm : ‖v‖ = T)
      (yA : ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) = gamma (T - T * t)) :
      ‖u p‖ = T ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • u p) = gamma (T - T * t) := by
    have dmS : ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ closure U := by
      intro t ht
      rw [yA t ht]
      exact uFN ⟨by nlinarith only [ht.2, hT], by nlinarith only [ht.1, hT]⟩
    have cGt : e v = r9 1 p := by
      simpa only [one_smul, mul_one, sub_self, axj] using yA 1 ⟨zero_le_one, le_rfl⟩
    have huv := hinj ⟨huR p hp, gvy p hp⟩
      ⟨hnorm.trans_le hTR, dmS⟩ ((h9y p hp).trans cGt.symm)
    rw [huv]
    exact ⟨hnorm, yA⟩
  have hlen := c0d N 1 a b hab.le
  have hAR : A ≤ R := by dsimp only [R]; linarith only [hlen, le_max_left A B]
  have hBR : B ≤ R := by dsimp only [R]; linarith only [hlen, le_max_right A B]
  have oEQ := identify alpha A a hA.le hAR ⟨le_rfl, hab.le⟩ ha0
    (fun t ht => frontier_subset_closure (by rw [cW]; exact Or.inr (Or.inl ⟨t, ht, rfl⟩)))
    vA hnA uFI
  have oER := identify beta B b hB.le hBR ⟨hab.le, le_rfl⟩ hb0
    (fun t ht => frontier_subset_closure (by rw [cW]; exact Or.inr (Or.inr ⟨t, ht, rfl⟩)))
    vB hnB uFJ
  refine ⟨e, Omega, u, ho, hz, he0, he, hm, hg, ow, ab8, hu,
    fun p hp => oEP (u p) (huR p hp) (gvy p hp), ?_, huR, gvy, h9y,
    oEQ.1, oER.1, oEQ.2, oER.2⟩
  intro p hp aO7
  obtain ⟨v, _, alA, hvR, dmS, cGt⟩ := hex p hp
  have heq := hinj ⟨huR p hp, gvy p hp⟩ ⟨hvR, dmS⟩
    ((h9y p hp).trans cGt.symm)
  rw [← heq, aO7, norm_zero] at alA
  exact (lt_irrefl (0 : ℝ)) alA
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
set_option maxHeartbeats 3200000 in
structure vvR
    (H : adv E) (W : baH H)
    (G : asG
      (fun k => H.apK W.iG W.radius (W.ac2 k))
      (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k)))
    (D0 : letI := G.f9.topologicalSpace
      letI := G.f9.chartedSpace
      letI := G.f9.isManifold
      aO G.adP) where
  initial : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    d9 G.adP
  oO1 : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    initial.center = G.base
  sigma : ℕ → ℕ
  oO2 : StrictMono sigma
  graphs : ℕ → aZ → ℝ
  oO3 : ∀ k, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (graphs k)
  oO4 : ∀ k z, |graphs k z| < epsilon⁻¹ / 32
  oO5 : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ k, (H.aD8 W.iG W.radius W.radius_pos
      W.ac2 G (sigma k)) '' initial.lK =
        range (fun z =>
          ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
            (z, graphs k z))
  cover : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    axp G.adP
  byi : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    cover.epsilon = 2 * epsilon
  vvS : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ N ∈ cover.vP, N.connection = D0
  iG : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    etJ G.adP cover
  region : letI := G.f9.topologicalSpace
    TopologicalSpace.Opens G.f9.carrier
  dnt : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    (region : Set G.f9.carrier) ⊆ cover.X
  oO6 : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ x ∈ (region : Set G.f9.carrier), ∀ᶠ k in atTop,
      (G.embedding (sigma k) x).val.val ∉
        ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK (graphs k)
  model : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ae2 iG.iG.carrier
  jAZ : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    (region : Set G.f9.carrier) = model.tail true (1 / 2)
  frontier_eq : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    frontier (region : Set G.f9.carrier) = model.asu
  llk : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    at2 iG.iG.carrier model.asu
      iG.iG.cylinder.asu
  closure_subset : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    closure (region : Set G.f9.carrier) ⊆ iG.iG.carrier
  dBA : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ x ∈ (region : Set G.f9.carrier), 3 ≤ D0.aF x
  bts : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ bound : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ iG.iG.carrier, d < (model.inverse x).2 → bound < D0.aF x
  diameter : ℝ
  oOY : 0 < diameter
  esQ : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    aog G.adP (region : Set G.f9.carrier) ≤
      ENNReal.ofReal diameter
set_option maxHeartbeats 4800000 in
theorem u7g (P : kD.{u}) :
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
          ∀ D0 : aO G.adP,
            Nonempty (vvR H W G D0) := by
  obtain ⟨gyO, dkz, _hIsmall, z5⟩ := vmD.{u}
  obtain ⟨aLY, aja, a2H, b1e⟩ := vky P
  obtain ⟨c9i, aNG, _hDsmall, bs4⟩ := vlC P
  refine ⟨min gyO (min aLY c9i), lt_min dkz (lt_min aja aNG),
    ((min_le_right _ _).trans (min_le_left _ _)).trans a2H, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let := G.f9.measurableSpace
  let := G.f9.borelSpace
  let := G.f9.t2Space
  let := G.f9.t3Space
  intro D0
  obtain ⟨j0, L, gyP, cIt, _hLscale, _hLD, ctX, vvT,
    sigma, oO, cbb, bW8, _hminusOpen, vvU, vvV, vvW,
    hdisjoint, hunion, _hfrontMinus, vvX, vvY, _hclPlus,
    _hminusScalar, f, hf, _hminusLabel, vvZ⟩ :=
      z5 H (hepsilon.trans (min_le_left _ _)) W G D0
  have bMd : bW8ᶜ = closure cbb := by
    rw [vvY]
    ext x
    constructor
    · intro hx
      by_cases hxS : x ∈ L.lK
      · exact Or.inr hxS
      · have vv0 : x ∈ cbb ∪ bW8 := by rw [hunion]; exact hxS
        exact Or.inl (vv0.resolve_right hx)
    · rintro (hx | hx) aeB
      · exact Set.disjoint_left.mp hdisjoint hx aeB
      · have hnot : x ∈ L.lKᶜ := hunion ▸ (Or.inr aeB : x ∈ cbb ∪ bW8)
        exact hnot hx
  have hcompl : IsPreconnected bW8ᶜ := by
    rw [bMd]
    exact vvV.isPreconnected.closure
  have ihR (k : ℕ) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f k) := (hf k).2.1
  have ltn (k : ℕ) (z : aZ) : |f k z| < epsilon⁻¹ / 32 :=
    (hf k).2.2.1 z
  have lto (k : ℕ) :
      (H.aD8 W.iG W.radius W.radius_pos
        W.ac2 G (sigma k)) '' L.lK =
          range (fun z =>
            ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
              (z, f k z)) := (hf k).2.2.2
  have ltp (x : G.f9.carrier) (hx : x ∈ bW8) :
      ∀ᶠ k in atTop, (G.embedding (sigma k) x).val.val ∉
        ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK (f k) := by
    simpa only [lqh] using vvZ x hx
  obtain ⟨K, hKX, hKe, hKD, T, _i, _hi, N, _hsame, _hNX,
    Y, hYo, _hYc, hYX, vv2, a, b, _ha, ha0, hb0, _hb,
    U, hU, hUX, _hSV, cW, _hadded, B, hBS, vv3,
    _hNisotopy, fOW, hclosure, bjc, _Z, jG, _hinit, _hend, _hnecks⟩ :=
      b1e H W (hepsilon.trans ((min_le_right _ _).trans (min_le_left _ _)))
        G D0 L cIt gyP vvT bW8 vvU vvW hcompl vvX
        sigma oO f ihR ltn lto ltp
  obtain ⟨vv4, vv5, hdiam⟩ :=
    bs4 H W (hepsilon.trans ((min_le_right _ _).trans (min_le_right _ _)))
      G D0 L j0 cIt ctX sigma oO f ihR ltn lto
      bW8 ltp N Y hYo hYX vv2 a b ha0 hb0 U hU hUX
  refine ⟨{
    initial := L
    oO1 := cIt
    sigma := sigma
    oO2 := oO
    graphs := f
    oO3 := ihR
    oO4 := ltn
    oO5 := lto
    cover := K
    byi := hKe
    vvS := hKD
    iG := T
    region := U
    dnt := by rw [hKX]; exact hUX
    oO6 := fun x hx => ltp x (hUX hx)
    model := B
    jAZ := vv3
    frontier_eq := cW.trans hBS.symm
    llk := fOW
    closure_subset := hclosure
    dBA := jG
    bts := bjc
    diameter := vv4
    oOY := vv5
    esQ := hdiam }⟩
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "V" => EuclideanSpace ℝ (Fin 3)
private theorem xaL
    {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold (𝓡 3) ∞ M] {g h : RiemannianMetric 3 M}
    (heq : g = h) (D : aO g) (D' : aO h) (x : M)
    (aag : ∃ u v : TangentSpace (𝓡 3) x,
      g.inner x u u = 1 ∧ g.inner x v v = 1 ∧ g.inner x u v = 0 ∧
      D.jW x u v u v = 0) :
    ∃ u v : TangentSpace (𝓡 3) x,
      h.inner x u u = 1 ∧ h.inner x v v = 1 ∧ h.inner x u v = 0 ∧
      D'.jW x u v u v = 0 := by
  cases heq
  obtain ⟨u, v, hu, hv, huv, hR⟩ := aag
  exact ⟨u, v, hu, hv, huv, (D'.bHY D x u v u v).trans hR⟩
theorem xaM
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
    ∀ {epsilon C : ℝ}, cbz A.solution epsilon C →
      Nonempty (bfV A.solution) ∧
        ∃ N : amh A.solution 0 epsilon, N.center = L.limit.base ∧
          ∃ j : ℕ, closure N.adU.carrier ⊆ L.exhaustion.space j := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  intro epsilon C H
  obtain ⟨u, v, hu, hv, huv, hzero⟩ := xaL (A.ahN 0 le_rfl).symm
    (L.limit.flow.connection 0) (A.solution.flow.connection 0) L.limit.base
    (pAi P E t x ht hR hd L)
  have eUx : ¬bTx A.solution 0 := by
    intro hpos
    have h := hpos L.limit.base u v hu hv huv
    unfold aO.oH at h
    rw [hu, hv, huv, hzero] at h
    norm_num at h
  have amp := lR5 P E t x ht hR L
  cases H with
  | round _ quotient =>
      apply False.elim
      apply amp
      rw [← Set.range_eq_univ.mpr quotient.a5J]
      exact isCompact_range quotient.aY4.contMDiff.continuous
  | gCt geometry => exact (amp geometry.compact).elim
  | eR0 _ positive _ _ => exact (eUx positive).elim
  | gCu _ positive _ _ => exact (eUx positive).elim
  | gCv model _ _ =>
      exact (pAj P E t x ht hR hd L A ⟨model⟩).elim
  | cSl model iG =>
      obtain ⟨N, hcenter, _⟩ := iG.fjL L.limit.base
      have hcompact := N.adU.isCompact_closure (A.solution.complete 0 le_rfl)
      obtain ⟨j, hj⟩ := hcompact.elim_directed_cover L.exhaustion.space
        L.exhaustion.ak0
        (fun y _ => by rw [L.exhaustion.bDj]; exact mem_univ y)
        (fun i j => ⟨max i j, L.exhaustion.avu (le_max_left _ _),
          L.exhaustion.avu (le_max_right _ _)⟩)
      exact ⟨⟨model⟩, N, hcenter, j, hj⟩
  | fjG model =>
      exact (lR4 P E t x ht hR L A ⟨model⟩).elim
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
open Uniqueness
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem w95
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
    ∀ (_N : bfV A.solution) (m : ℕ) (r epsilon : ℝ),
      0 < r → 0 < epsilon → ∀ᶠ k in atTop,
      let Q := (afJ P E t x ht hR).scale (L.subsequence k)
      let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
      let G : RiemannianMetric 3 V :=
        M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
      let alH := b6S
        (E.apb (t (L.subsequence k)) (ht _)) Q hQ
      let hc := cCc (E.flow.metric (t (L.subsequence k)))
        (E.complete (t (L.subsequence k)) (ht _)) Q hQ
      ∀ y ∈ G.ball (x (L.subsequence k)) r,
        |iteratedDeriv m (dUp G alH hc) (acJ G ‖y‖)| <
          epsilon := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  intro N m r epsilon hr hepsilon
  let K : Set L.limit.rS.carrier :=
    closure ((L.limit.flow.metric 0).ball L.limit.base (2 * r))
  have hK : IsCompact K := Proofs.M09.bri
    (L.limit.flow.metric 0) (L.limit.complete 0 L.limit.zero_mem) L.limit.base (2 * r)
  have hshape := xcj
    P E t x ht hR L hd A N K hK m epsilon hepsilon
  filter_upwards [hshape, pAR P E t x ht hR L hr]
    with k hk hball
  dsimp only
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hball hy
  have h := hk z (subset_closure hz)
  unfold iul at h
  simpa only [hzy] using h
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable {g₀ : k5} (G : ao0 g₀)
theorem w4m :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => deriv (arC (G.flow.metric p.1)) p.2)
      (Ico 0 G.lifetime ×ˢ univ) := by
  let U : Set (ℝ × ℝ) := Ico 0 G.lifetime ×ˢ univ
  let A (p : ℝ × ℝ) := arC (G.flow.metric p.1) p.2
  have hA : ContDiffOn ℝ ∞ A U := jQ9 G
  have hD := hA.fderivWithin ((uniqueDiffOn_Ico 0 G.lifetime).prod uniqueDiffOn_univ)
    (m := ∞) (by simp)
  apply (hD.clm_apply (contDiffOn_const (c := ((0, 1) : ℝ × ℝ)))).congr
  intro p hp
  have hm : ∀ᶠ r in 𝓝 p.2, (p.1, r) ∈ U :=
    Eventually.of_forall (fun r => ⟨hp.1, mem_univ r⟩)
  have hd := ((hA.differentiableOn (by simp)) p hp).hasFDerivWithinAt.comp_hasFDerivAt p.2
    (hasFDerivAt_prodMk_right p.1 p.2) hm
  have hh := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hd.fderiv
  simpa only [Function.comp_def, A, fderiv_apply_one_eq_deriv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hh
variable (P : kD.{0})
  (nY : ∀ t ∈ Ico 0 G.lifetime,
    ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x u v : cZ,
      (G.flow.metric t).inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (G.flow.metric t).inner x u v)
theorem w4n {t : ℝ} (ht : t ∈ Ico 0 G.lifetime) (s : ℝ) :
    cnx P G nY t s =
      deriv (arC (G.flow.metric t)) (bea P G nY t s) /
        aUO (G.flow.metric t) (bea P G nY t s) := by
  unfold cnx
  rw [bXP P G nY ht, fmk P G nY ht]
  have hd := ((pyh (G.flow.metric t)).differentiable (by simp)
    ((aAl (G.flow.metric t)
      (nY t ht) (G.complete P ht)).symm s)).hasDerivAt
  have hh := hd.comp s
    (eUo (G.flow.metric t)
      (nY t ht) (G.complete P ht) s)
  change deriv (arC (G.flow.metric t) ∘
      ⇑(aAl (G.flow.metric t) (nY t ht) (G.complete P ht)).symm) s =
    deriv (arC (G.flow.metric t))
      ((aAl (G.flow.metric t) (nY t ht) (G.complete P ht)).symm s) *
    (Real.sqrt (ai8 (G.flow.metric t)
      ((aAl (G.flow.metric t) (nY t ht) (G.complete P ht)).symm s)))⁻¹
  exact hh.deriv
theorem w4f {T : ℝ} (hT : 0 ≤ T)
    (aFN : T < G.lifetime) :
    ContinuousOn (Function.uncurry (cnx P G nY)) (Icc 0 T ×ˢ univ) := by
  let q (p : ℝ × ℝ) := (p.1, bea P G nY p.1 p.2)
  have hq : ContinuousOn q (Icc 0 T ×ˢ univ) :=
    continuousOn_fst.prodMk (lRy G P nY hT aFN)
  have hm : MapsTo q (Icc 0 T ×ˢ univ) (Ico 0 G.lifetime ×ˢ univ) :=
    fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans_lt aFN⟩, mem_univ _⟩
  have hnum := (w4m G).continuousOn.comp hq hm
  have hden := (jQY G).continuousOn.comp hq hm
  apply (hnum.div hden (fun p _ => (cTf (G.flow.metric p.1) (q p).2).ne')).congr
  intro p hp
  exact w4n G P nY ⟨hp.1.1, hp.1.2.trans_lt aFN⟩ p.2
theorem w4o {T : ℝ} (hT : 0 ≤ T)
    (aFN : T < G.lifetime) :
    ContinuousOn (Function.uncurry (aQE P G nY)) (Icc 0 T ×ˢ univ) := by
  have hq := continuousOn_fst.prodMk (lRy G P nY hT aFN)
  exact (jQ9 G).continuousOn.comp hq
    (fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans_lt aFN⟩, mem_univ _⟩)
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
variable (P : kD.{0}) {g₀ : k5}
  (G : ao0 g₀)
  (nY : ∀ t ∈ Ico 0 G.lifetime,
    ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x u v : cZ,
      (G.flow.metric t).inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (G.flow.metric t).inner x u v)
theorem w3Q {t : ℝ} (ht : t ∈ Ico 0 G.lifetime) :
    cnx P G nY t 0 = 1 := by
  unfold cnx
  rw [bXP P G nY ht]
  exact (jQ1 (G.flow.metric t) (nY t ht)
    (G.complete P ht)).deriv
theorem jQ2 {t s : ℝ} (ht : t ∈ Ico 0 G.lifetime) (hs : 0 ≤ s) :
    cnx P G nY t s ∈ Icc 0 1 := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [w3Q P G nY ht]
    exact ⟨zero_le_one, le_rfl⟩
  have hr := itE P G nY ht hs
  have hsec := jQX P G ht
  change deriv (aQE P G nY t) s ∈ Icc 0 1
  rw [(px5 P G nY ht hs).deriv]
  exact ⟨ebQ (G.flow.connection t) (nY t ht) hsec (G.complete P ht) hr,
    itG (G.flow.connection t) (nY t ht) hsec hr⟩
theorem w3R {t s : ℝ} (ht : t ∈ Ico 0 G.lifetime) (hs : 0 < s) :
    deriv (cnx P G nY t) s ≤ 0 := by
  change deriv (deriv (aQE P G nY t)) s ≤ 0
  rw [(px6 P G nY ht hs).deriv]
  exact itH (G.flow.connection t) (nY t ht)
    (jQX P G ht) (itE P G nY ht hs)
theorem w3S {T K : ℝ} (hK : 0 ≤ K)
    (aFN : T < G.lifetime)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, (G.flow.connection t).iQ x ≤ K)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : 0 ≤ s) :
    gGp P G nY t s ∈ Icc 0 (9 * K) := by
  have htG : t ∈ Ico 0 G.lifetime := ⟨ht.1, ht.2.trans_lt aFN⟩
  rcases hs.eq_or_lt with rfl | hs
  · have hf0 : aQE P G nY t 0 = 0 := by
      rw [bXP P G nY htG]
      exact itI (G.flow.metric t) (nY t htG) (G.complete P htG)
    simp only [gGp, hf0, zero_pow (by norm_num : (2 : ℕ) ≠ 0), div_zero,
      mem_Icc, le_refl, true_and]
    positivity
  have hp := jQ2 P G nY htG hs.le
  have hf : 0 < aQE P G nY t s := by
    rw [bXP P G nY htG]
    exact cTg (G.flow.metric t) (nY t htG) (G.complete P htG) hs
  have aQ9 : 0 ≤ gGp P G nY t s := by
    apply div_nonneg _ (sq_nonneg _)
    nlinarith only [hp.1, hp.2]
  have kJ := w3R P G nY htG hs
  let x : cZ := (aAl (G.flow.metric t) (nY t htG)
    (G.complete P htG)).symm s • EuclideanSpace.single (2 : Fin 3) 1
  have hscalar := M10.cS3 (G.flow.metric t) (G.flow.connection t) x
  norm_num at hscalar
  have etI : (G.flow.connection t).aF x ≤ 9 * K := by
    have kq := hbound t ht x
    linarith [le_abs_self ((G.flow.connection t).aF x)]
  have oA := px7 (G.flow.metric t)
    (nY t htG) (G.complete P htG) (G.flow.connection t) hs
  rw [← bXP P G nY htG] at oA
  have gmm : (G.flow.connection t).aF x =
    2 * gGp P G nY t s -
      4 * deriv (cnx P G nY t) s / aQE P G nY t s := by
    change (G.flow.connection t).aF x =
      2 * ((1 - deriv (aQE P G nY t) s ^ 2) /
        aQE P G nY t s ^ 2) -
      4 * deriv (deriv (aQE P G nY t)) s / aQE P G nY t s
    rw [oA]
    ring
  have hterm : 4 * deriv (cnx P G nY t) s /
      aQE P G nY t s ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) kJ) hf.le
  exact ⟨aQ9, by linarith⟩
end PoincareMT.lN.Uniqueness
end
