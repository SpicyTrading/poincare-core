/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part474
local notation:max "Qa" => OpenPartialHomeomorph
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
theorem uFt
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
    (p8 : b - a < acA)
    (tO : aki N.metric 1 a b ≤ r)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (hfV : frontier V = frontier U)
    (cW : frontier U = r9 1 '' Icc a b ∪
      (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hsub : closure U ⊆ ap4)
    {K delta mu : ℝ} (hK : N.aW9 K)
    (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2) :
    let R := aki N.metric 1 a b / 2 + max A B
    ∃ (e : d6 → d6) (Omega : Set d6),
      IsOpen Omega ∧ (0 : d6) ∈ Omega ∧
      Omega ⊆ Metric.ball 0 (2 * R) ∧ e 0 = alpha A ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e (Metric.ball 0 (2 * R)) ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e Omega ∧
      (∀ v w : d6,
        N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 v)
          (mfderiv (𝓡 2) (𝓡 2) e 0 w) = inner ℝ v w) ∧
      (∀ v ∈ Omega, ∀ w : d6,
        N.metric.c7 e v v w = inner ℝ v w) ∧
      (∀ v ∈ Omega, N.metric.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Omega}) ∧
      (∀ v ∈ Omega, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Omega) ∧
      (∀ v ∈ Metric.ball 0 (2 * R),
        (∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ ap4) → v ∈ Omega) ∧
      (∀ p ∈ Icc a b, ∃ v : d6, v ∈ Omega ∧ 0 < ‖v‖ ∧ ‖v‖ ≤ R ∧
        (∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ closure U) ∧
        e v = r9 1 p) ∧
      (∃ v : d6, v ∈ Omega ∧ ‖v‖ = A ∧
        ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) = alpha (A - A * t)) ∧
      ∃ v : d6, v ∈ Omega ∧ ‖v‖ = B ∧
        ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) = beta (B - B * t) := by
  intro R
  have uj := c0d N 1 a b hab.le
  have hAR : A ≤ R := by
    dsimp only [R]
    linarith only [uj, le_max_left A B]
  have hBR : B ≤ R := by
    dsimp only [R]
    linarith only [uj, le_max_right A B]
  have hR : 0 < R := hA.trans_le hAR
  have dai : MapsTo alpha (Icc 0 A) (closure U) := by
    intro t ht
    apply frontier_subset_closure
    rw [cW]
    exact Or.inr (Or.inl (mem_image_of_mem alpha ht))
  have dmO : MapsTo beta (Icc 0 B) (closure U) := by
    intro t ht
    apply frontier_subset_closure
    rw [cW]
    exact Or.inr (Or.inr (mem_image_of_mem beta ht))
  have hinterior : ∀ p ∈ Ioo a b, ∃ (eta : ℝ → d6) (T : ℝ),
      0 < T ∧ T ≤ R ∧ ContDiff ℝ ∞ eta ∧
      eta 0 = r9 1 p ∧ eta T = alpha A ∧
      MapsTo eta (Icc 0 T) (closure U) ∧ InjOn eta (Icc 0 T) ∧
      N.metric.og eta (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, N.metric.inner (eta t) (deriv eta t) (deriv eta t) = 1 := by
    intro p hp
    obtain ⟨eta, T, hT, hTR, he, he0, heT, uFu, _, hei, bPc, dAK⟩ :=
      uFm N ha hb hab hA hB hp hai hbi
        ha0 hb0 nZ ao6 bCA bCB aVI aVJ aUs aXb
        a5w a6C bvC bAj p8 tO
        hU hV hpV hbV hUV hcover hfV cW hsub hK aqn aeW aed
    exact ⟨eta, T, hT, hTR, he, he0, heT, uFu, hei, bPc, dAK⟩
  have arf := uCv N ha hb hA hB hAR hBR hai hbi
    ha0 hb0 nZ aVI aVJ aUs aXb dai dmO hinterior
  have agu := hsub (dai (right_mem_Icc.mpr hA.le))
  obtain ⟨e, Omega, ho, hz, hball, he0, h9x, he, hm, hg, ow, ab8, an4,
      d64⟩ := uFv
        N agu (show 0 < 2 * R from by linarith)
  have normal (gamma : ℝ → d6) (T : ℝ) (hT : 0 < T) (hTR : T ≤ R)
      (kN : ContDiff ℝ ∞ gamma) (hi : InjOn gamma (Icc 0 T))
      (j6 : gamma T = alpha A) (abP : MapsTo gamma (Icc 0 T) (closure U))
      (hgg : N.metric.og gamma (Icc 0 T))
      (hgu : ∀ t ∈ Icc 0 T, N.metric.inner (gamma t) (deriv gamma t) (deriv gamma t) = 1) :
      ∃ v : d6, v ∈ Omega ∧ ‖v‖ = T ∧
        ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) = gamma (T - T * t) := by
    obtain ⟨hq, hq0, _, _, _, hqg, hqu⟩ :=
      oDk N.metric kN hi hgg hgu
    exact d64 (fun t => gamma (T - t)) hq T hT (by linarith)
      (hq0.trans j6) hqg (fun t ht => hsub (abP ⟨by linarith [ht.2], by linarith [ht.1]⟩))
      (hqu 0 ⟨le_rfl, hT.le⟩)
  refine ⟨e, Omega, ho, hz, hball, he0, h9x, he, hm, hg, ow, ab8, an4, ?_,
    normal alpha A hA hAR ha hai rfl dai aVI aUs,
    normal beta B hB hBR hb hbi nZ.symm dmO aVJ aXb⟩
  intro p hp
  obtain ⟨q, T, hT, hTR, hq, hq0, hqT, gvw, _, bzO, eNr⟩ := arf p hp
  obtain ⟨v, hv, hnorm, a0E⟩ := d64 q hq T hT (by linarith) hq0 bzO
    (fun t ht => hsub (gvw ht)) (eNr 0 ⟨le_rfl, hT.le⟩)
  refine ⟨v, hv, by rwa [hnorm], by rwa [hnorm], ?_, ?_⟩
  · intro t ht
    rw [a0E t ht]
    exact gvw ⟨mul_nonneg hT.le ht.1,
      (mul_le_mul_of_nonneg_left ht.2 hT.le).trans_eq (mul_one T)⟩
  · simpa only [one_smul, mul_one, hqT] using a0E 1 (by norm_num)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 3200000 in
theorem vky (R : kD.{u}) :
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
          ∀ (D0 : aO G.adP) (L : d9 G.adP),
            L.center = G.base → L.epsilon = 3 * epsilon / 2 → L.IsSeparating →
            ∀ X : Set G.f9.carrier, IsOpen X → IsConnected X →
              IsPreconnected Xᶜ → frontier X = L.lK →
            ∀ (sigma : ℕ → ℕ), StrictMono sigma →
            ∀ (f : ℕ → aZ → ℝ),
              (∀ k, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f k)) →
              (∀ k z, |f k z| < epsilon⁻¹ / 32) →
              (∀ k, (H.aD8 W.iG W.radius W.radius_pos
                W.ac2 G (sigma k)) '' L.lK =
                  range (fun z =>
                    ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
                      (z, f k z))) →
              (∀ x ∈ X, ∀ᶠ k in atTop, (G.embedding (sigma k) x).val.val ∉
                ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                  (f k)) →
              ∃ K : axp G.adP, K.X = X ∧ K.epsilon = 2 * epsilon ∧
                (∀ N ∈ K.vP, N.connection = D0) ∧
                ∃ T : etJ G.adP K,
                ∃ i ∈ T.iG.chain.shape.active,
                ∃ N : d9 G.adP,
                  N.btt (T.iG.chain.b9 i) ∧ N.carrier ⊆ X ∧
                  ∃ P : Set G.f9.carrier,
                    IsOpen P ∧ IsConnected P ∧ P ⊆ X \ N.lK ∧
                    closure P = P ∪ N.lK ∧
                    ∃ a b : ℝ, -N.epsilon⁻¹ < a ∧ a < 0 ∧ 0 < b ∧ b < N.epsilon⁻¹ ∧
                    ∃ V : TopologicalSpace.Opens G.f9.carrier,
                      (V : Set G.f9.carrier) = P ∪ N.region a b ∧
                      (V : Set G.f9.carrier) ⊆ X ∧ N.lK ⊆ V ∧
                      frontier (V : Set G.f9.carrier) =
                        N.cO '' (univ ×ˢ ({a} : Set ℝ)) ∧
                      (V : Set G.f9.carrier) \ P ⊆
                        N.cO '' (univ ×ˢ Icc a 0) ∧
                      ∃ B : ae2 T.iG.carrier,
                        B.asu = N.cO '' (univ ×ˢ ({a} : Set ℝ)) ∧
                        (V : Set G.f9.carrier) = B.tail true (1 / 2) ∧
                        at2 T.iG.carrier
                          N.lK T.iG.cylinder.asu ∧
                        at2 T.iG.carrier
                          B.asu T.iG.cylinder.asu ∧
                        closure (V : Set G.f9.carrier) ⊆ T.iG.carrier ∧
                        (∀ cIr : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
                          ∀ x ∈ T.iG.carrier, d < (B.inverse x).2 →
                            cIr < D0.aF x) ∧
                      ∃ Z : ae2 (V : Set G.f9.carrier),
                        (∀ x ∈ V, 3 ≤ D0.aF x) ∧
                        (∃ B : ℝ, ∀ x ∈ Z.tail false (1 / 2), D0.aF x ≤ B) ∧
                        (∀ B : ℝ, ∃ a ∈ Ioo (0 : ℝ) 1,
                          ∀ x ∈ Z.tail true a, B < D0.aF x) ∧
                        ∀ x ∈ Z.tail true (1 / 2),
                          ∃ N' ∈ K.vP, N'.center = x ∧ N'.connection = D0 ∧
                            N'.carrier ⊆ V := by
  obtain ⟨cIl, hEpos, dbq, j6⟩ := vkz R
  obtain ⟨avU, aAO, _hSsmall, hscalar⟩ := vkA.{0}
  obtain ⟨cHi, alq, _hLsmall, jG⟩ :=
    oT3.{u}
  refine ⟨min cIl (min (avU / 2) cHi),
    lt_min hEpos (lt_min (half_pos aAO) alq),
    (min_le_left _ _).trans dbq, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let := G.f9.measurableSpace
  let := G.f9.borelSpace
  let := G.f9.t2Space
  let := G.f9.t3Space
  let : ConnectedSpace G.f9.carrier :=
    connectedSpace_iff_univ.mpr G.f9.connected
  intro D0 L hcenter fLs hsep X hXo hXc lpM cW sigma oO f hf hbound bdH kH
  obtain ⟨K, hKX, hKe, hKD, T, i, hi, ifV, lpN,
      P, hPo, hPc, hPX, _hPf, c1b, xO, ad6, _hcoords⟩ :=
    j6 H W (hepsilon.trans (min_le_left _ _)) G D0 L hcenter fLs hsep
      X hXo hXc lpM cW sigma oO f hf hbound bdH kH
  obtain ⟨N, aap, habove, hbelow⟩ :=
    (T.iG.chain.b9 i).vkC lpN xO ad6
  have hNX : N.carrier ⊆ X := by rw [aap.aCZ]; exact ifV
  have hPX' : P ⊆ X \ N.lK := by rw [aap.amF]; exact hPX
  have lpO : closure P = P ∪ N.lK := by
    rw [aap.amF]
    exact c1b
  let a : ℝ := -N.epsilon⁻¹ / 4
  let b : ℝ := N.epsilon⁻¹ / 4
  have aF8 : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have ha : -N.epsilon⁻¹ < a := by dsimp [a]; linarith
  have ha0 : a < 0 := by dsimp [a]; linarith
  have hb0 : 0 < b := by dsimp [b]; linarith
  have hb : b < N.epsilon⁻¹ := by dsimp [b]; linarith
  obtain ⟨hVo, _hVc, hSV, ctW, eo2, _hVcomponent, vkD⟩ :=
    N.oT4 hPo hPc lpO habove hbelow ha ha0 hb0 hb
  let V : TopologicalSpace.Opens G.f9.carrier := ⟨P ∪ N.region a b, hVo⟩
  have hVX : (V : Set G.f9.carrier) ⊆ X :=
    union_subset (fun _ hx => (hPX' hx).1) (fun _ hx => hNX hx.1)
  let U : TopologicalSpace.Opens G.f9.carrier :=
    ⟨T.iG.carrier, T.iG.rO⟩
  have hXU : X ⊆ (U : Set G.f9.carrier) := hKX ▸ T.aCA
  have hNU : N.carrier ⊆ (U : Set G.f9.carrier) := hNX.trans hXU
  have hPU : P ⊆ (U : Set G.f9.carrier) :=
    fun _ hx => hXU (hPX' hx).1
  have bvO : at2 (U : Set G.f9.carrier)
      N.lK T.iG.cylinder.asu := by
    rw [aap.amF]
    exact T.iG.bTb i hi
  obtain ⟨B, hBS, hVB, _hmodel⟩ := vkE (U := U)
    N T.iG.cylinder hNU bvO hPU hPo hPc lpO habove hbelow ha ha0 hb0 hb
  have j8 : N.cO '' (univ ×ˢ ({a} : Set ℝ)) =
      range (fun q : aZ => N.cO (q, a)) := by
    ext x
    constructor
    · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
      have hs' : s = a := hs
      exact ⟨q, by rw [hs']⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(q, a), ⟨mem_univ _, rfl⟩, rfl⟩
  have fOW : at2 T.iG.carrier
      B.asu T.iG.cylinder.asu := by
    rw [hBS, j8]
    exact ((gyJ N (fun _ => a) contMDiff_const
      (fun _ => ⟨ha, ha0.trans (hb0.trans hb)⟩)).ePZ hNU).trans bvO
  have lpP : IsCompact (frontier (V : Set G.f9.carrier)) := by
    change IsCompact (frontier (P ∪ N.region a b))
    rw [ctW, ← hBS]
    exact B.idC
  have gyK : closure (V : Set G.f9.carrier) ⊆ U := by
    change closure (P ∪ N.region a b) ⊆ (U : Set G.f9.carrier)
    rw [eo2]
    refine union_subset (hVX.trans hXU) ?_
    rintro x ⟨z, hz, rfl⟩
    apply hNU
    apply N.btu
    have hz' : z.2 = a := hz.2
    rw [hz']
    exact ⟨ha, ha0.trans aF8⟩
  obtain ⟨volume, _hvolume, vkF⟩ := H.oT5
    W.iG W.radius W.radius_pos W.ac2 G
  have hfinite : G.adP.e6 univ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top vkF
  have eP0 : K.epsilon ≤ avU := by
    rw [hKe]
    have hh := hepsilon.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hD : ∀ N' ∈ K.vP, N'.connection = D0 := fun N' hN' => (hKD N' hN').2
  have eNQ : Continuous (fun x : U => (B.inverse x).2) := continuous_snd.comp
    (B.yF.continuousOn.comp_continuous continuous_subtype_val
      (fun x => x.property))
  have dbr (x : U) (hx : (1 / 2 : ℝ) < (B.inverse x).2) :
      x.val ∈ (V : Set G.f9.carrier) := by
    change x.val ∈ P ∪ N.region a b
    rw [hVB]
    exact (B.aIl true (by norm_num) (by norm_num)).mpr ⟨x.property, hx⟩
  have vkG : ∀ cIr : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.iG.carrier, d < (B.inverse x).2 →
        cIr < D0.aF x := by
    intro cIr
    obtain ⟨d, hd, hd1, tW⟩ := loR
      K D0 hD hfinite (fun x : U => (B.inverse x).2) eNQ
      (fun x => (B.auh x x.property).2.2)
      (hVX.trans (by rw [hKX])) gyK dbr cIr
    exact ⟨d, hd, hd1, fun x hx hd' => tW ⟨x, hx⟩ hd'⟩
  obtain ⟨Z, oC, lpQ, aHH⟩ := hscalar G.f9.carrier G.adP
    D0 K eP0 hD hfinite U B V hVB hVo lpP
      (hVX.trans (by rw [hKX])) gyK
  refine ⟨K, hKX, hKe, hD, T, i, hi, N, aap, hNX, P, hPo, hPc, hPX', lpO,
    a, b, ha, ha0, hb0, hb, V, rfl, hVX, hSV, ctW, vkD,
    B, hBS, hVB, bvO, fOW, gyK, vkG,
    Z, ?_, oC, lpQ, aHH⟩
  intro x _hx
  have hh := jG H W.iG
    (hepsilon.trans ((min_le_right _ _).trans (min_le_right _ _)))
    W.radius W.radius_pos W.ac2 G D0 x
  have hm : (2 : ℝ) ≤ max C 2 := le_max_right _ _
  nlinarith
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
open Uniqueness
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem pAj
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
    ¬Nonempty (ais A.solution) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  rintro ⟨N⟩
  obtain ⟨q, a, b, R, _hRpos, ha, hb, hab⟩ := w9n
  let coordinate := N.cover ∘ ak1 q
  let g := iug N 0 q
  let D := lTm N 0 q
  have hc : ContMDiff (𝓡 3) (𝓡 3) ∞ coordinate := pAO N q
  have hi : ∀ z, (mfderiv (𝓡 3) (𝓡 3) coordinate z).IsInvertible :=
    lTr N q
  have hg : g.jd = (L.limit.flow.metric 0).c7 coordinate := by
    change (A.solution.flow.metric 0).c7 coordinate = _
    rw [A.ahN 0 le_rfl]
  let Ω : Set V := Metric.ball 0 R
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hcompact : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : V) R).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  obtain ⟨sigma, Z, oO, hZ, qO⟩ :=
    xcr P E t x ht hR hd L
      coordinate hc hi g hg Ω hΩ hcompact
  have pAP (m : ℕ) (z : V) (hz : z ∈ Ω) :=
    (qO m {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton z)
  have aum (z : V) (hz : z ∈ Ω) :
      g.inner z (Z z) (Z z) = 1 ∧ ∀ w : V, D.connection Z z w = 0 :=
    xa4 P E t x ht hR hd L
      coordinate hc hi g D hg sigma oO.tendsto_atTop z Z
      ((hZ z hz).contDiffAt (hΩ.mem_nhds hz)) (fun m _ => pAP m z hz)
  let Q k := (afJ P E t x ht hR).scale (L.subsequence (sigma k))
  have hQ k : 0 < Q k := (afJ P E t x ht hR).aez (L.subsequence (sigma k))
  let G (k : ℕ) : RiemannianMetric 3 cZ :=
    M13.ado (E.flow.metric (t (L.subsequence (sigma k)))) (Q k) (hQ k)
  let F (k : ℕ) (z : L.limit.rS.carrier) := ((L.embedding (sigma k)).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩ z).val
  let W (k : ℕ) := mpullback (𝓡 3) (𝓡 3) (F k) (azz (G k))
  have hvalue (z : V) (hz : z ∈ Ω) :
      Tendsto (fun k => eb2 N q (W k) z) atTop (𝓝 (Z z)) := by
    have hval := ((continuousMultilinearCurryFin0 ℝ V V).continuous.tendsto _).comp
      (pAP 0 z hz)
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] at hval
    have hcover : coordinate z ∈ ⋃ j, L.exhaustion.space j := by
      rw [L.exhaustion.bDj]
      exact mem_univ _
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hcover
    apply hval.congr'
    filter_upwards [oO.tendsto_atTop.eventually (eventually_ge_atTop j)] with k hk
    have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time (sigma k)) 0 :=
      ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩
    have htime := ((L.embedding (sigma k)).forward 0 hzero L.limit.base).property
    have hF : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (F k) (coordinate z) :=
      ((ase htime).contMDiff.comp_contMDiffOn
        ((L.embedding (sigma k)).aa6 0 hzero)).contMDiffAt
          ((L.exhaustion.ak0 (sigma k)).mem_nhds
            (L.exhaustion.avu hk hzj))
    exact (xcs N q (F k) (azz (G k)) z
      (hF.mdifferentiableAt (by simp))).symm
  exact xb1 N q W hΩ (convex_ball (0 : V) R).isPreconnected
    hZ (fun z hz => (aum z hz).2) ha hb (aum a ha).1 hab
    (hvalue a ha) (hvalue b hb)
theorem xct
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
      Nonempty (bfV A.solution) := by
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
  exact (xcu P E t x ht hR hd L A H).resolve_right
    (pAj P E t x ht hR hd L A)
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
open Uniqueness
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
variable (P : aov)
  {g₀ : k5} (E : agj g₀)
  (t : ℕ → ℝ) (x : ℕ → cZ)
  (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
  (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
  (L : ab9 (afJ P E t x ht hR)
    (acV ⊤))
noncomputable def iul (k m : ℕ)
    (z : L.limit.rS.carrier) : ℝ :=
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
  let G : RiemannianMetric 3 V := M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
  let alH := b6S
    (E.apb (t (L.subsequence k)) (ht _)) Q hQ
  let hc := cCc (E.flow.metric (t (L.subsequence k)))
    (E.complete (t (L.subsequence k)) (ht _)) Q hQ
  let y := ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  iteratedDeriv m (dUp G alH hc) (acJ G ‖y‖)
theorem xci
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    {kappa : ℝ} (A : bPZ L.limit kappa) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    letI : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
    letI : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
    ∀ (_N : bfV A.solution)
      (idx : ℕ → ℕ), Tendsto idx atTop atTop →
      ∀ (z : ℕ → L.limit.rS.carrier) (z₀ : L.limit.rS.carrier),
        Tendsto z atTop (𝓝 z₀) → ∀ m : ℕ,
          Tendsto (fun k => iul P E t x ht hR L
            (idx k) m (z k)) atTop (𝓝 0) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  classical
  intro N idx hidx z z₀ hz m
  let q := (N.identification.symm z₀).1
  let c := chartAt E2 q
  let coordinate := N.identification ∘ ak1 q
  let psi (y : L.limit.rS.carrier) : V :=
    wP.symm
      (c (N.identification.symm y).1, (N.identification.symm y).2)
  have hsource : ∀ᶠ k in atTop, (N.identification.symm (z k)).1 ∈ c.source := by
    have h := ((continuous_fst.comp N.identification.symm.contMDiff.continuous).tendsto z₀).comp hz
    exact h.eventually (c.open_source.mem_nhds (mem_chart_source E2 q))
  have aad : ContinuousAt psi z₀ := by
    have hi : ContinuousAt N.identification.symm z₀ :=
      N.identification.symm.contMDiff.continuous.continuousAt
    exact wP.symm.continuous.continuousAt.comp
      ((c.continuousAt (mem_chart_source E2 q)).comp hi.fst |>.prodMk hi.snd)
  let p₀ := psi z₀
  let K : Set V := Metric.closedBall p₀ 1
  let Ω : Set V := Metric.ball p₀ 2
  have hK : IsCompact K := isCompact_closedBall p₀ 1
  have hKΩ : K ⊆ Ω := Metric.closedBall_subset_ball (by norm_num)
  have hcompact : IsCompact (closure Ω) :=
    (isCompact_closedBall p₀ 2).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hp : ∀ᶠ k in atTop, psi (z k) ∈ K :=
    (aad.tendsto.comp hz).eventually (Metric.closedBall_mem_nhds p₀ (by norm_num))
  let p (k : ℕ) : V := if psi (z k) ∈ K then psi (z k) else p₀
  have hpK (k : ℕ) : p k ∈ K := by
    dsimp only [p]
    split_ifs with hk
    · exact hk
    · exact Metric.mem_closedBall_self (by norm_num)
  let g := dUo N 0 q
  have hg : g.jd = (L.limit.flow.metric 0).c7
      coordinate := by
    change (A.solution.flow.metric 0).c7 coordinate = _
    rw [A.ahN 0 le_rfl]
  have nQ := xar P E t x ht hR hd L
    coordinate (lTq N q) (iuk N q)
    g hg Ω Metric.isOpen_ball hcompact m 0 K hK hKΩ idx hidx p hpK
  have hval := ((continuousMultilinearCurryFin0 ℝ V ℝ).continuous.tendsto 0).comp nQ
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply, map_zero] at hval
  apply hval.congr'
  filter_upwards [hp, hsource] with k hpk hsk
  have hmap : coordinate (p k) = z k := by
    simp only [p, if_pos hpk, coordinate, Function.comp_apply, psi, ak1,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [c.left_inv hsk]
    exact N.identification.apply_symm_apply (z k)
  change iul P E t x ht hR L (idx k) m
    (coordinate (p k)) = _
  rw [hmap]
theorem xcj
    (hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop)
    {kappa : ℝ} (A : bPZ L.limit kappa) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    letI : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
    letI : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
    ∀ (_N : bfV A.solution)
      (K : Set L.limit.rS.carrier), IsCompact K → ∀ m : ℕ,
      ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ k in atTop, ∀ z ∈ K,
        |iul P E t x ht hR L k m z| < epsilon := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  let : MetricSpace L.limit.carrier.carrier := Proofs.M09.btR
    (L.limit.flow.metric 0)
  intro N K hK m epsilon hepsilon
  obtain ⟨n, hn⟩ := gGw
    (F := fun k z => iul P E t x ht hR L k m z)
    (G := fun _ => 0) hK continuousOn_const
    (fun idx hidx z _ z₀ _ hz => xci
      P E t x ht hR L hd A N idx hidx z z₀ hz m) hepsilon
  filter_upwards [eventually_ge_atTop n] with k hk z hz
  simpa only [sub_zero] using hn k hk z hz
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
local notation "Proofs.M03.contDiffOn_fderiv_family" => PoincareMT.bY.Local.contDiffOn_fderiv_family
local notation "Proofs.M03.hasDerivAt_fderiv_family" => PoincareMT.bY.Local.hasDerivAt_fderiv_family
set_option autoImplicit false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable (P : kD.{0}) {g₀ : k5}
  (G : ao0 g₀)
  (nY : ∀ t ∈ Ico 0 G.lifetime,
    ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x u v : cZ,
      (G.flow.metric t).inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (G.flow.metric t).inner x u v)
noncomputable def cnx (t s : ℝ) : ℝ :=
  deriv (aQE P G nY t) s
noncomputable def gGp (t s : ℝ) : ℝ :=
  (1 - cnx P G nY t s ^ 2) /
    aQE P G nY t s ^ 2
theorem w4S {t s : ℝ} (ht : t ∈ Ico 0 G.lifetime)
    (hs : 0 < s) : HasDerivAt (fmj P G nY t)
      (2 * deriv (deriv (aQE P G nY t)) s /
        aQE P G nY t s) s := by
  rw [lRt P G nY ht, bXP P G nY ht,
    ← jQ5 (G.flow.metric t) (nY t ht) (G.complete P ht) hs]
  exact itJ (G.flow.metric t) (nY t ht)
    (G.complete P ht) s
theorem pyf {t : ℝ} (ht : t ∈ Ico 0 G.lifetime) :
    ContDiff ℝ ∞ (cnx P G nY t) := by
  change ContDiff ℝ ∞ (deriv (aQE P G nY t))
  rw [bXP P G nY ht]
  exact (contDiff_infty_iff_deriv.mp
    (cbY (G.flow.metric t) (nY t ht) (G.complete P ht))).2
theorem w4h {t s : ℝ}
    (ht : t ∈ Ioo 0 G.lifetime) (hs : 0 < s) :
    HasDerivAt (fun a => cnx P G nY a s)
      (deriv (deriv (cnx P G nY t)) s -
        fmj P G nY t s * deriv (cnx P G nY t) s +
        gGp P G nY t s * cnx P G nY t s) t := by
  have htG : t ∈ Ico 0 G.lifetime := ⟨ht.1.le, ht.2⟩
  let f := aQE P G nY t
  let p := deriv f
  let v := fmj P G nY t
  have hf : ContDiff ℝ ∞ f := by
    dsimp only [f]
    rw [bXP P G nY htG]
    exact cbY (G.flow.metric t) (nY t htG)
      (G.complete P htG)
  have hp : ContDiff ℝ ∞ p := (contDiff_infty_iff_deriv.mp hf).2
  have hpp : ContDiff ℝ ∞ (deriv p) := (contDiff_infty_iff_deriv.mp hp).2
  have hfn : f s ≠ 0 := by
    dsimp only [f]
    rw [bXP P G nY htG]
    exact (cTg (G.flow.metric t) (nY t htG)
      (G.complete P htG) hs).ne'
  have hf' := (hf.differentiable (by simp) s).hasDerivAt
  have hp' := (hp.differentiable (by simp) s).hasDerivAt
  have hpp' := (hpp.differentiable (by simp) s).hasDerivAt
  have hv : HasDerivAt v (2 * deriv p s / f s) s :=
    w4S P G nY htG hs
  have hR := (hpp'.add (((hp'.pow 2).sub_const 1).div hf' hfn)).sub (hv.mul hp')
  change HasDerivAt (fun r => deriv p r + (p r ^ 2 - 1) / f r - v r * p r)
    (deriv (deriv p) s +
      ((2 : ℝ) * p s ^ (2 - 1) * deriv p s * f s - (p s ^ 2 - 1) * p s) / f s ^ 2 -
      (2 * deriv p s / f s * p s + v s * deriv p s)) s at hR
  have heq : (fun r => deriv (fun a => aQE P G nY a r) t) =ᶠ[𝓝 s]
      (fun r => deriv p r + (p r ^ 2 - 1) / f r - v r * p r) := by
    filter_upwards [eventually_gt_nhds hs] with r hr
    exact (w4T P G nY ht hr).deriv
  have oD : deriv (fun r => deriv (fun a => aQE P G nY a r) t) s =
      deriv (deriv p) s - v s * deriv p s + ((1 - p s ^ 2) / f s ^ 2) * p s := by
    rw [heq.deriv_eq, hR.deriv]
    field_simp [hfn]
    ring
  have hm := Proofs.M03.hasDerivAt_fderiv_family isOpen_Ioo isOpen_univ
    (aQE P G nY) (w4U P G nY)
    ht (mem_univ s)
  have hm' := hm.clm_apply (hasDerivAt_const t (1 : ℝ))
  simp only [map_zero, add_zero, fderiv_apply_one_eq_deriv] at hm'
  rw [oD] at hm'
  exact hm'
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
open Set Metric Geometry aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "L1" => afI (Fin 2)
local notation "L2" => afI (Fin 1)
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "X1" => lY (Fin 1) (Fin 2) L1
local notation "X2" => lY (Fin 2) (Fin 1) L2
local notation "Y0" => ((Set.singleton c4n)ᶜ : Set X0)
theorem aaku : qK8.{u} := by
  intro M _ _ _ _ _ P
  have mCH :
      aY.bwH (Fin 3 → ℝ) ∅ ∧
      (∀ J : Finset (Fin 3), J.card = 1 →
        aY.bwH (Fin 3 → ℝ) J) ∧
      (∀ J : Finset (Fin 3), J.card = 2 →
        aY.bwH (Fin 3 → ℝ) J) := by
    have wall :
        (∀ e : Y0 → Qa Y0 V3, b2X e) ∧
        (∀ (U : TopologicalSpace.Opens X1)
          (charts : Set (Qa U V3)),
          b2X (fun c : charts =>
            (c : Qa U V3))) ∧
        (∀ (U : TopologicalSpace.Opens X2)
          (charts : Set (Qa U V3)),
          b2X (fun c : charts =>
            (c : Qa U V3))) := by
      refine ⟨?_, ?_, ?_⟩
      · intro e
        exact mCI e
      · intro U charts
        exact mCI (fun c : charts =>
          (c : Qa U V3))
      · intro U charts
        exact mCI (fun c : charts =>
          (c : Qa U V3))
    have aakv :
        ∀ charts : Set (Qa X0 V3),
          ccO (Fin 0) (Fin 3) L0
            (fun c : charts => (c : Qa X0 V3)) := by
      intro charts
      exact qK9 L0
        (fun c : charts => (c : Qa X0 V3)) (Fintype.card_fin 0)
    have aakw :
        ∀ charts : Set (Qa X2 V3),
          ccO (Fin 2) (Fin 1) L2
            (fun c : charts => (c : Qa X2 V3)) := by
      intro charts
      exact qLa L2
        (fun c : charts => (c : Qa X2 V3)) (Fintype.card_fin 2)
    have aakx :
        ∀ charts : Set (Qa X1 V3),
          ccO (Fin 1) (Fin 2) L1
            (fun c : charts => (c : Qa X1 V3)) := by
      intro charts
      exact aaky L1
        (fun c : charts => (c : Qa X1 V3))
    exact aakz wall aakA
      ⟨aakv, aakx, aakw⟩
  exact aY.aakB P
    mCH.1 mCH.2.1 mCH.2.2
end PoincareMT
end
