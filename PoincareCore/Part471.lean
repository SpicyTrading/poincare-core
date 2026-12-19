/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ParametricIntegral
import PoincareCore.Part470
local notation:max "Qa" => ContDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Matrix ENNReal
namespace PoincareMT
theorem uFo
    (N : ajz) {base alpha beta : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    {x d D A B p0 r : ℝ} (u7 : base = fun t => r9 1 (x + d * t))
    (hd : d ≠ 0) (hD : 0 < D) (hA : 0 < A) (hB : 0 < B) (hp0 : p0 ∈ Ioo 0 D)
    (hbi : InjOn base (Icc 0 D)) (hai : InjOn alpha (Icc 0 A))
    (hci : InjOn beta (Icc 0 B))
    (bqE : base 0 = alpha 0) (bqF : base D = beta 0)
    (nZ : alpha A = beta B)
    (aM6 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base s = alpha t → s = 0 ∧ t = 0)
    (aO8 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base s = beta t → s = D ∧ t = 0)
    (ao6 : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, alpha s = beta t → s = A ∧ t = B)
    (bCA : N.metric.inner (base 0) (deriv base 0) (deriv alpha 0) = 0)
    (bCB : N.metric.inner (base D) (deriv base D) (deriv beta 0) = 0)
    (aVI : N.metric.og alpha (Icc 0 A))
    (aVJ : N.metric.og beta (Icc 0 B))
    (aUs : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (aXb : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    (a5w : ∀ t ∈ Ioc 0 A, 1 < ‖alpha t‖)
    (a6C : ∀ t ∈ Ioc 0 B, 1 < ‖beta t‖)
    (bvC : 0 < inner ℝ (base 0) (deriv alpha 0))
    (bAj : 0 < inner ℝ (base D) (deriv beta 0))
    (p8 : |d * D| < acA)
    (tO : aki N.metric 1 (min x (x + d * D))
      (max x (x + d * D)) ≤ r)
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
    MapsTo gamma (Ioo 0 T) U := by
  obtain ⟨uI2, hderiv, hnorm, hreg⟩ :=
    ldj N x d hd
  have hc : ContDiff ℝ ∞ base := by simpa only [u7] using uI2
  have oFX (t : ℝ) : deriv base t =
      d • deriv (r9 1) (x + d * t) := by
    simpa only [u7] using hderiv t
  have leX (t : ℝ) : deriv base t ≠ 0 := by simpa only [u7] using hreg t
  have h9w (t : ℝ) : ‖base t‖ = 1 := by simpa only [u7] using hnorm t
  have hb0 : base 0 = r9 1 x := by
    simp only [u7, mul_zero, add_zero]
  have hbD : base D = r9 1 (x + d * D) := congrFun u7 D
  have uI3 : N.metric.inner (r9 1 x)
      (deriv (r9 1) x) (deriv alpha 0) = 0 := by
    have h := bCA
    rw [hb0, oFX] at h
    simp only [mul_zero, add_zero, map_smul, smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hd
  have uI4 : N.metric.inner (r9 1 (x + d * D))
      (deriv (r9 1) (x + d * D)) (deriv beta 0) = 0 := by
    have h := bCB
    rw [hbD, oFX] at h
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hd
  have himage : base '' Icc 0 D = r9 1 ''
      Icc (min x (x + d * D)) (max x (x + d * D)) := by
    rw [u7]
    change (r9 1 ∘ ((fun s => x + s) ∘ fun t => d * t)) '' Icc 0 D = _
    rw [image_comp, ← uIcc_of_le hD.le, image_comp,
      image_const_mul_uIcc, image_const_add_uIcc]
    simp only [mul_zero, add_zero]
    rfl
  have hclosure : closure U ∪ closure V = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ frontier U
    · exact Or.inl (frontier_subset_closure hz)
    · have hz' : z ∈ U ∪ V := by rwa [hcover]
      exact hz'.elim (fun h => Or.inl (subset_closure h)) (fun h => Or.inr (subset_closure h))
  have dQk := oFY N ha hb hA hB hai hci
    (bqE.symm.trans hb0) (bqF.symm.trans hbD) a5w a6C aVI aVJ
    (aUs 0 ⟨le_rfl, hA.le⟩) (aXb 0 ⟨le_rfl, hB.le⟩) uI3 uI4
    (hb0 ▸ bvC) nZ ao6
    (by simpa only [add_sub_cancel_left] using p8) hU hV hUV
    (by rw [← himage]; exact cW) hfV hclosure hpV hsub hK aqn aeW aed tO
  have awT : ∀ l ∈ Icc 0 D, ∀ v ∈ Icc 0 D, l ≤ v →
      ∃ a b : ℝ, a ≤ b ∧ b ≤ a + acA ∧
        InjOn (r9 1) (Icc a b) ∧
        base '' Icc l v = r9 1 '' Icc a b ∧
        aki N.metric 1 a b ≤ r := by
    intro l hl v hv hlv
    simpa only [u7] using
      uI5 N hD.le hl hv hlv p8 tO
  have uI6 := uFz N hc ha hb
    hD hA hB hp0 hbi hai hci bqE bqF nZ aM6 aO8 ao6
    (fun t _ => leX t) bCA bCB aVI aVJ aUs aXb dQk
    bvC bAj awT hU hV hpV hbV hUV hcover hfV cW hsub
    kN hgi hg0 hgT abP hlip hmin hK aqn aeW aed
  have dAI (t : ℝ) (ht : t ∈ Icc 0 A) : deriv alpha t ≠ 0 := by
    intro hz
    have hu := aUs t ht
    simp only [hz, map_zero] at hu
    norm_num at hu
  have bVF (t : ℝ) (ht : t ∈ Icc 0 B) : deriv beta t ≠ 0 := by
    intro hz
    have hu := aXb t ht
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
    (leX 0) (dAI 0 ⟨le_rfl, hA.le⟩) bCA
  have dar := fe6 (base D) (-deriv base D) (deriv beta 0)
    (neg_ne_zero.mpr (leX D)) (bVF 0 ⟨le_rfl, hB.le⟩)
    (by rw [map_neg, neg_apply, bCB, neg_zero])
  have hcompact : IsCompact (closure U) :=
    dQc.of_isClosed_subset isClosed_closure hsub
  have uI7 := oEI N.metric hc ha hb
    hD hA hB hp0 hbi hai hci bqE bqF nZ aM6 aO8 ao6
    (fun t ht => dAI t (Ioo_subset_Icc_self ht))
    (fun t ht => bVF t (Ioo_subset_Icc_self ht))
    (fun t ht => aVI t (Ioo_subset_Icc_self ht))
    (fun t ht => aVJ t (Ioo_subset_Icc_self ht)) daq dar (h9w 0) (h9w D)
    bvC bAj hU hV hUV cW hfV hcompact hsub kN hgi hg0 hgT abP hlip hmin
  intro t ht
  by_contra hn
  have hf : gamma t ∈ frontier U :=
    ⟨abP (Ioo_subset_Icc_self ht), by simpa only [hU.interior_eq] using hn⟩
  rw [cW] at hf
  exact hf.elim (uI6 t ht) (uI7 t ht)
theorem uI8
    (G : RiemannianMetric 2 d6) {U : Set d6}
    (hU : IsOpen U) (hcompact : IsCompact (closure U))
    {gamma : ℝ → d6} {T : ℝ}
    (lU : MapsTo gamma (Ioo 0 T) U)
    (hlip : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ∀ tau : ℝ → d6, ContinuousOn tau (Icc 0 1) →
        tau 0 = gamma s → tau 1 = gamma t → MapsTo tau (Icc 0 1) (closure U) →
          ENNReal.ofReal (t - s) ≤ a7Q G tau 0 1) :
    G.og gamma (Ioo 0 T) ∧
      ∀ t ∈ Ioo 0 T, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ gamma t := by
  have hUi : U ⊆ interior (closure U) := by
    calc
      U = interior U := hU.interior_eq.symm
      _ ⊆ interior (closure U) := interior_mono subset_closure
  obtain ⟨ow, hsmooth⟩ :=
    lcx G hcompact hlip hmin
  exact ⟨fun t ht => ow t ⟨ht, hUi (lU ht)⟩,
    fun t ht => hsmooth t ht (hUi (lU ht))⟩
end PoincareMT
end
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
theorem oUj (H : adv E)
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
      ∀ {a x : G.f9.carrier}, x ∈ connectedComponentIn L.lKᶜ a →
        ∀ᶠ k in atTop,
          H.aD8 W.iG W.radius W.radius_pos
            W.ac2 G (sigma k) a ∈
              ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                (f k) ↔
          H.aD8 W.iG W.radius W.radius_pos
            W.ac2 G (sigma k) x ∈
              ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                (f k) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let := G.f9.measurableSpace
  let := G.f9.borelSpace
  let := G.f9.t2Space
  let := G.f9.t3Space
  let : LocallyPathConnectedSpace G.f9.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  intro L j agz sigma oO f hf a x hx
  have ha : a ∈ L.lKᶜ := connectedComponentIn_nonempty_iff.mp ⟨x, hx⟩
  have hopen : IsOpen (connectedComponentIn L.lKᶜ a) :=
    L.cl2.isOpen_compl.connectedComponentIn
  have hconn : IsConnected (connectedComponentIn L.lKᶜ a) :=
    isConnected_connectedComponentIn_iff.mpr ha
  have abf : JoinedIn L.lKᶜ a x :=
    ((hopen.isConnected_iff_isPathConnected.mp hconn).joinedIn a
      (mem_connectedComponentIn ha) x hx).mono (connectedComponentIn_subset _ _)
  exact H.vlk W G L j agz oO f hf abf
set_option maxHeartbeats 2400000 in
theorem vll :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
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
          ∀ (D₀ : aO G.adP) (sigma : ℕ → ℕ), StrictMono sigma →
            ∀ x : G.f9.carrier,
              (∀ᶠ k in atTop,
                H.aD8 W.iG W.radius W.radius_pos
                  W.ac2 G (sigma k) x ∈
                    ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.carrier) →
              D₀.aF x ≤ 32 * (max C 2) ^ 2 := by
  obtain ⟨l8, hpos, cQ, hratio⟩ := iG.cIg.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H hepsilon W G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀ sigma oO x hx
  let D (k : ℕ) : aO (H.apK W.iG W.radius (W.ac2 k)) :=
    Classical.choice (ctC _)
  apply le_of_tendsto ((G.cRr D D₀ x).comp oO.tendsto_atTop)
  filter_upwards [hx] with k hk
  let i := W.ac2 (G.subsequence (sigma k))
  let N := ((W.iG i).list.node 0).2
  let y := (G.embedding (sigma k) x).val.val
  have aY0 : N.epsilon ≤ l8 :=
    (W.iG i).dBY.1.trans_le hepsilon
  have hbound := hratio ((E (i + H.shift)).flow.slice (E (i + H.shift)).time).carrier
    ((E (i + H.shift)).flow.metric (E (i + H.shift)).time)
    ((E (i + H.shift)).flow.connection (E (i + H.shift)).time) N aY0 y hk
    N.center (N.abQ N.aay)
  change (E (i + H.shift)).flow.scalar ⟨(E (i + H.shift)).time, y⟩ ≤
    2 * (E (i + H.shift)).flow.scalar ⟨(E (i + H.shift)).time, N.center⟩ at hbound
  rw [(W.iG i).dnR.2.2, (H.segment i).ctV] at hbound
  change (D (G.subsequence (sigma k))).aF (G.embedding (sigma k) x) ≤ _
  rw [H.gyL]
  apply (div_le_iff₀ (H.aez i)).mpr
  nlinarith only [hbound]
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.nF.adv
theorem u7i
    (P : kD.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 1000 : ℝ) ∧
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
            (∀ q : G.f9.carrier, D0.aaO q) ∧
            ∀ (U : TopologicalSpace.Opens G.f9.carrier)
              (DU : aO (ag0 G.adP U)),
              DU.ahW := by
  obtain ⟨oB, hpos, cQ, ayf⟩ :=
    vlr P
  refine ⟨oB, hpos, cQ, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0
  have aKe (q : G.f9.carrier) :
      D0.aaO q := by
    obtain ⟨F⟩ := ayf H W.iG hepsilon W.radius W.radius_pos W.ac2
      W.eP1 G D0 q univ isOpen_univ (mem_univ q)
    let := F.carrier.topologicalSpace
    let := F.carrier.chartedSpace
    let := F.carrier.isManifold
    obtain ⟨z, hz⟩ := F.captures
    have hzero : (0 : ℝ) ∈ Icc (-F.duration) 0 :=
      ⟨neg_nonpos.mpr F.cRJ.le, le_rfl⟩
    have aeF := ((F.flow.connection 0).bOd
      D0 (f := F.embedding) isOpen_univ F.aRj.contMDiff.contMDiffOn
      (fun y _ v w => (F.oUl y v w).symm) (mem_univ z)).mp
        (F.nonnegative 0 hzero z)
    rw [hz] at aeF
    exact aeF
  refine ⟨aKe, ?_⟩
  intro U DU
  exact vls
    G.adP U D0 DU (fun x => aKe (x : G.f9.carrier))
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 3200000 in
theorem vlu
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
          ∀ (D0 : aO G.adP) (L : d9 G.adP),
            L.center = G.base → L.epsilon = 3 * epsilon / 2 → L.IsSeparating →
            ∀ X : Set G.f9.carrier, IsConnected X → frontier X = L.lK →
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
                (∀ N ∈ K.vP, N.center ∈ X ∧ N.connection = D0) ∧
                  Nonempty (etJ G.adP K) := by
  classical
  obtain ⟨b1j, aF8, aY0, ach⟩ := vlR P
  obtain ⟨byq, aIi, dL7, ajU⟩ := vl7.{0}
  refine ⟨min b1j (byq / 2), lt_min aF8 (half_pos aIi),
    (min_le_left _ _).trans aY0, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let := G.f9.measurableSpace
  let := G.f9.borelSpace
  let := G.f9.t2Space
  let := G.f9.t3Space
  intro D0 L hL fLs hsep X hX cW sigma oO f hf hbound bdH kH
  have aYS : 0 < epsilon :=
    (H.segment 0).byi ▸ (H.segment 0).cover.epsilon_pos
  have b1r : epsilon ≤ b1j := hepsilon.trans (min_le_left _ _)
  have htwo : 2 * epsilon ≤ byq := by
    have hh := hepsilon.trans (min_le_right _ _)
    linarith
  have kF : 2 * epsilon < 1 / 2 := (htwo.trans dL7).trans_lt (by norm_num)
  have hpoint (x : X) : ∃ N : d9 G.adP,
      N.epsilon = 2 * epsilon ∧ N.center = x.val ∧ N.connection = D0 := by
    obtain ⟨N, oQ, hcenter, aeS, _hstage⟩ :=
      ach H W b1r G D0 x.val L hL sigma oO f hf hbound bdH (kH x.val x.property)
    have bFc : N.epsilon ≤ 2 * epsilon := by rw [oQ]; linarith
    exact ⟨N.dbk (2 * epsilon) bFc kF, rfl, hcenter, aeS⟩
  choose N hN using hpoint
  let K : axp G.adP := {
    epsilon := 2 * epsilon
    epsilon_pos := mul_pos (by norm_num) aYS
    bIU := byq
    cgC := aIi
    ca8 := dL7
    aBZ := htwo
    X := X
    bho := hX
    vP := range N
    bCK := fun x hx =>
      ⟨N ⟨x, hx⟩, mem_range_self _, (hN ⟨x, hx⟩).2.1⟩
    aR8 := by
      rintro _ ⟨x, rfl⟩
      exact (hN x).1 }
  have akf : ∀ V ∈ K.vP, V.center ∈ X ∧ V.connection = D0 := by
    rintro _ ⟨x, rfl⟩
    refine ⟨?_, (hN x).2.2⟩
    rw [(hN x).2.1]
    exact x.property
  have hclosure : L.center ∈ closure K.X := by
    apply frontier_subset_closure
    change L.center ∈ frontier X
    rw [cW]
    exact L.aay
  have dPs : L.epsilon ≤ byq := by rw [fLs]; linarith
  obtain ⟨_hseparate, akj⟩ := ajU K L htwo dPs hsep hclosure
    (fun V hV => (akf V hV).1)
  exact ⟨K, rfl, rfl, akf, akj⟩
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
local notation "E3" => EuclideanSpace ℝ (Fin 3)
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3200000 in
theorem u7m
    (P : kD.{u}) :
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
        letI := G.f9.t2Space
        ∀ (D0 : aO G.adP) (q : ℕ → G.f9.carrier)
          (sigma : ℕ → ℕ) (_D : d8C H W G D0 q sigma)
          (U : TopologicalSpace.Opens G.f9.carrier)
          (hfinite : ∀ p q : U, adk G.adP
            (U : Set G.f9.carrier) (p : G.f9.carrier)
            (q : G.f9.carrier) ≠ ⊤)
          (hqU : ∀ i, q i ∈ (U : Set G.f9.carrier))
          {Y : Set G.f9.carrier} (lql : ae2 Y),
          frontier (U : Set G.f9.carrier) = lql.asu →
          Tendsto (fun i => D0.aF (q i)) atTop atTop →
          ∀ m : ℝ, 0 < m →
          ∃ eta : ℕ → ℕ, StrictMono eta ∧
          ∃ a : ℝ, ∃ ha : 0 < a, a ≤ m ∧
          let V : TopologicalSpace.Opens E3 := ⟨Metric.ball 0 a, Metric.isOpen_ball⟩
          let K : Set E3 := Metric.closedBall 0 (a / 64)
          let k : K → V := fun z =>
            ⟨z, Metric.closedBall_subset_ball (by linarith) z.property⟩
          letI : Nonempty V := ⟨⟨0, Metric.mem_ball_self ha⟩⟩
          letI := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
          letI := V.isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
          ∃ Fc : bY 3 V (Icc (-(1 / 8 : ℝ)) 0),
            (∀ s ∈ Icc (-(1 / 8 : ℝ)) 0, ∀ z : V,
              (Fc.connection s).aaO z) ∧
            (Fc.connection 0).aF ⟨0, Metric.mem_ball_self ha⟩ = 1 ∧
            (∀ v w : E3, (Fc.metric 0).inner ⟨0, Metric.mem_ball_self ha⟩ v w =
              inner ℝ v w) ∧
            letI := aD6 G.adP U hfinite
            ∃ x : ℕ → K → U,
              (∀ z w : K, (Fc.metric 0).edist (k z) (k w) ≠ ⊤) ∧
              TendstoUniformlyOn
                (fun i (p : K × K) => Real.sqrt (D0.aF (q (eta i))) *
                  dist (x i p.1) (x i p.2))
                (fun p => ((Fc.metric 0).edist (k p.1) (k p.2)).toReal) atTop univ ∧
              ∀ᶠ i in atTop, ∀ z : K,
                Real.sqrt (D0.aF (q (eta i))) *
                  dist (x i z) ⟨q (eta i), hqU (eta i)⟩ ≤ 3 * a / 64 := by
  classical
  obtain ⟨b1j, aF8, aY0, ae3g, R0, rho, jD,
      vnb, hR0, a2H, atx, hnormal⟩ :=
    vgP P.bfE
  obtain ⟨bg9, hCpos, _hCsmall, w7⟩ :=
    vmH.{u}
  refine ⟨min b1j bg9, lt_min aF8 hCpos,
    (min_le_left _ _).trans aY0, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let := G.f9.t2Space
  intro D0 q sigma D U hfinite hqU Y lql cW vnc m hm
  let nu : ℕ → ℕ := fun i => W.ac2 (G.subsequence (sigma (D.column i)))
  let F : ℕ → uO.{u} := fun i => (E (nu i + H.shift)).flow
  let t : ℕ → ℝ := fun i => (E (nu i + H.shift)).time
  let Q : ℕ → ℝ := fun i => (F i).scalar ⟨t i, (E (nu i + H.shift)).basepoint⟩
  let Ri : ℕ → ℝ := fun i => D0.aF (q i)
  let delta : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 2)
  let e := fun i => H.aD8 W.iG W.radius W.radius_pos
    W.ac2 G (sigma (D.column i))
  let dbu : ∀ i, btv (C := (F i).slice (t i))
      (U := ak9 (D.b9 i)) (J := bfO)
      (a7Y (D.b9 i))
      (zS.bqX (D.b9 i)) :=
    fun i => Classical.choice
      (zS.gys (D.b9 i))
  let Omega : Set E3 := Metric.ball 0 rho
  let aoV : IsOpen Omega := Metric.isOpen_ball
  let : Nonempty Omega := ⟨⟨0, Metric.mem_ball_self jD⟩⟩
  obtain ⟨dQ, aaV, kq, hL⟩ :=
    hnormal epsilon (D.b9 0).epsilon_pos
      (hepsilon.trans (min_le_left _ _)) F t D.b9 dbu
  let L := Classical.choice hL
  let eta : ℕ → ℕ := L.subsequence
  have jh : StrictMono eta := L.ahP
  have lqm : Tendsto (fun i => (D.b9 i).scale⁻¹ ^ 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)] with i hi
    have hbound := D.vne i
    linarith only [hi, hbound]
  have yA := vgx F t D.b9 dbu P jD atx dQ
    (fun i => (aaV i).1) (fun i => (aaV i).2.2.1)
    (fun i => (aaV i).2.2.2.2.1)
    (fun i => (E (nu i + H.shift)).amQ) vnb.le kq lqm L
  have vnf (i : ℕ) :
      (dQ i).source = Metric.ball 0 R0 ∧
        (dQ i).target = ((zS.aRk
          (D.b9 i) (dbu i)).metric 0).ball (baF (D.b9 i)) R0 ∧
        dQ i 0 = baF (D.b9 i) :=
    ⟨(aaV i).1, (aaV i).2.1, (aaV i).2.2.1⟩
  obtain ⟨aMq, vng⟩ := w7 H W
    (hepsilon.trans (min_le_right _ _)) G D0 q sigma D.column D.stage D.b9 dbu
    hR0 a2H dQ vnf D.ahx D.oUV D.vnh
    D.vni D.lqn U lql cW hqU vnc
  let Psi := fun i => d8m (D.b9 i) (dQ i) (e i)
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun j => subset_closure.trans (G.bkG j))
  have bkK (i : ℕ) : ∀ x ∈ G.exhaustion (D.stage i),
      ∀ v : TangentSpace (𝓡 3) x,
      (1 + delta i)⁻¹ * G.adP.inner x v v ≤
        Q i * ((F i).metric (t i)).inner (e i x)
          (mfderiv (𝓡 3) (𝓡 3) (e i) x v) (mfderiv (𝓡 3) (𝓡 3) (e i) x v) ∧
      Q i * ((F i).metric (t i)).inner (e i x)
          (mfderiv (𝓡 3) (𝓡 3) (e i) x v) (mfderiv (𝓡 3) (𝓡 3) (e i) x v) ≤
        (1 + delta i) * G.adP.inner x v v := by
    apply H.vnj W.iG W.radius W.radius_pos
      W.ac2 G (sigma (D.column i)) (delta i) (G.exhaustion (D.stage i))
    · exact hmono ((Nat.le_succ _).trans (D.vnk i).2)
    · intro x hx v
      exact D.vnl i x (subset_closure hx) v
  let scale : ℕ → ℝ := fun i => Ri i * (Q i * (D.b9 i).scale ^ 2)
  let lower : ℕ → ℝ := fun i => scale i / (1 + delta i)
  let upper : ℕ → ℝ := fun i => scale i * (1 + delta i)
  have vnm (i : ℕ) : ∀ z ∈ Metric.ball (0 : E3) R0, ∀ v,
      lower i * ((zS.aRk
        (D.b9 i) (dbu i)).metric 0).c7 (dQ i) z v v ≤
        RiemannianMetric.c7
          (M13.ado G.adP (Ri i) (D.ahx i)) (Psi i) z v v ∧
      RiemannianMetric.c7
          (M13.ado G.adP (Ri i) (D.ahx i)) (Psi i) z v v ≤
        upper i * ((zS.aRk
        (D.b9 i) (dbu i)).metric 0).c7 (dQ i) z v v :=
    vg1 (D.b9 i) (dbu i)
      (hepsilon.trans ((min_le_left _ _).trans aY0)) a2H
      (dQ i) (aaV i).1 (aaV i).2.1 (e i) (G.exhaustion (D.stage i))
      (fun y hy hh => ⟨(D.lqn i y hy hh).1,
        (D.lqn i y hy hh).2.1⟩)
      G.adP (Q i) (Ri i) (delta i) (D.ahx i)
      (by dsimp only [delta]; positivity) (bkK i)
  have hdelta : Tendsto delta atTop (𝓝 0) := by
    have hnat : Tendsto (fun i : ℕ => (i : ℝ) + 2) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)] with i hi
      linarith
    dsimp only [delta]
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
  have jg : Tendsto scale atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro b hb
    filter_upwards [(tendsto_order.mp hdelta).2 b hb] with i hi
    simpa only [Real.dist_eq] using (D.oUV i).trans_lt hi
  have jG : Tendsto lower atTop (𝓝 1) := by
    change Tendsto (scale / (fun i : ℕ => 1 + delta i)) atTop (𝓝 1)
    have hden : Tendsto (fun i : ℕ => 1 + delta i) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdelta
    have hquot := jg.div hden (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [div_one] using hquot
  have j4 : Tendsto upper atTop (𝓝 1) := by
    change Tendsto (fun i : ℕ => scale i * (1 + delta i)) atTop (𝓝 1)
    have hden : Tendsto (fun i : ℕ => 1 + delta i) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdelta
    simpa only [Pi.mul_apply, mul_one] using jg.mul hden
  let a := min (rho / 2) m
  have ha : 0 < a := lt_min (by linarith) hm
  have lqo : a < rho := (min_le_left _ _).trans_lt (by linarith)
  have ham : a ≤ m := min_le_right _ _
  have haR : a ≤ R0 := lqo.le.trans (by linarith)
  let V : TopologicalSpace.Opens E3 := ⟨Metric.ball 0 a, Metric.isOpen_ball⟩
  let : Nonempty V := ⟨⟨0, Metric.mem_ball_self ha⟩⟩
  let := aoV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := aoV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  let := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := V.isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  have jDy : (V : Set E3) ⊆ Omega := Metric.ball_subset_ball lqo.le
  let Fc := gyd V.isOpen aoV jDy L.flow
  have vnn : ∀ s ∈ Icc (-(1 / 8 : ℝ)) 0, ∀ z : V,
      (Fc.connection s).aaO z := by
    intro s hs z
    exact (vc9 V.isOpen aoV jDy L.flow s z).2
      (yA.1 s hs ⟨z, jDy z.property⟩)
  have vno : (Fc.connection 0).aF ⟨0, Metric.mem_ball_self ha⟩ = 1 := by
    rw [vc8]
    exact yA.2.1
  have vnp : ∀ v w : E3,
      (Fc.metric 0).inner ⟨0, Metric.mem_ball_self ha⟩ v w = inner ℝ v w := by
    intro v w
    rw [oRy]
    exact yA.2.2 v w
  let jDz : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun z => L.coefficients (0, z)
  let cRL : ℕ → E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun i =>
    ((zS.aRk
      (D.b9 (eta i)) (dbu (eta i))).metric 0).c7 (dQ (eta i))
  have oUW : Metric.closedBall (0 : E3) a ⊆ Omega :=
    Metric.closedBall_subset_ball lqo
  have yP (i : ℕ) (z : E3) (hz : z ∈ Metric.closedBall (0 : E3) a) (v : E3) :
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ((zS.cgt
        (D.b9 i) (dbu i)).metric 0).c7 (dQ i) z v v ∧
      ((zS.cgt
        (D.b9 i) (dbu i)).metric 0).c7 (dQ i) z v v ≤
          (9 / 4 : ℝ) * ‖v‖ ^ 2 :=
    (aaV i).2.2.2.2.2.1 z
      (Metric.closedBall_subset_closedBall (by linarith : a ≤ 2 * rho) hz) v
  have lqp : TendstoUniformlyOn cRL jDz atTop (V : Set E3) :=
    (L.oPe (fun i => dQ i) (fun _ _ => rfl)
      (by norm_num : (0 : ℝ) ∈ Icc (-(1 / 8 : ℝ)) 0)
      (isCompact_closedBall (0 : E3) a) oUW).mono Metric.ball_subset_closedBall
  have fFw : ∀ z ∈ (V : Set E3), ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ jDz z v v := by
    intro z hz v
    exact (L.u7Z (fun i => dQ i) (fun _ _ => rfl)
      (by norm_num : (0 : ℝ) ∈ Icc (-(1 / 8 : ℝ)) 0)
      (isCompact_closedBall (0 : E3) a) oUW yP
      z (Metric.ball_subset_closedBall hz) v).1
  have fPb : ∀ i z, z ∈ (V : Set E3) → ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ cRL i z v v ∧
        cRL i z v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2 := by
    intro i z hz v
    exact yP (eta i) z (Metric.ball_subset_closedBall hz) v
  have vnq : ∀ (z : V) v w, (Fc.metric 0).inner z v w = jDz z v w := by
    intro z v w
    rw [oRy]
    exact L.dnv 0 (by norm_num) ⟨z, jDy z.property⟩ v w
  have hsource : ∀ i, Metric.ball (0 : E3) a ⊆ (Psi (eta i)).source := by
    intro i
    rw [(aMq (eta i)).1]
    exact Metric.ball_subset_ball haR
  have lU : ∀ᶠ i in atTop, Psi (eta i) '' Metric.ball (0 : E3) a ⊆
      (U : Set G.f9.carrier) := by
    filter_upwards [jh.tendsto_atTop.eventually vng] with i hi
    exact (image_mono (Metric.ball_subset_ball haR)).trans hi
  let qU : ℕ → U := fun i => ⟨q (eta i), hqU (eta i)⟩
  obtain ⟨x, _hxActual, vnr, vns, igb⟩ :=
    u7G G.adP U hfinite qU
      (fun i => Ri (eta i)) (fun i => D.ahx (eta i)) ha
      (fun i => Psi (eta i)) hsource (fun i => (aMq (eta i)).2.1) lU
      jDz cRL fFw fPb lqp
      (fun i => lower (eta i)) (fun i => upper (eta i))
      (jG.comp jh.tendsto_atTop) (j4.comp jh.tendsto_atTop)
      (Eventually.of_forall fun i z hz v =>
        vnm (eta i) z (Metric.ball_subset_ball haR hz) v)
      (Fc.metric 0) vnq
  exact ⟨eta, jh, a, ha, ham, Fc, vnn, vno,
    vnp, x, vnr, vns, igb⟩
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "V" => EuclideanSpace ℝ (Fin 3)
private theorem xcX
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
theorem xcu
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
      Nonempty (bfV A.solution) ∨
        Nonempty (ais A.solution) := by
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
  obtain ⟨u, v, hu, hv, huv, hzero⟩ := xcX (A.ahN 0 le_rfl).symm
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
  | gCv model _ _ => exact Or.inr ⟨model⟩
  | cSl model _ => exact Or.inl ⟨model⟩
  | fjG model =>
      exact (lR4 P E t x ht hR L A ⟨model⟩).elim
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
theorem xa0 {g₀ : k5}
    (E : agj g₀) {theta epsilon : ℝ}
    (lX : theta ∈ Ico 0 E.flow.base.lifetime)
    (he : 0 < epsilon) (aSk : epsilon < 1 / 2) :
    ∃ K : Set cZ, IsCompact K ∧ ∀ x ∉ K, ∀ t ∈ Icc 0 theta,
      ∃ N : a6W E.atlas E.flow t epsilon x
          (Icc (-t * (E.flow.connection t).aF x) 0),
        Disjoint N.patch.carrier
          {y | g₀.metric.edist 0 y ≤ ENNReal.ofReal (g₀.s9.radius + 4)} := by
  obtain ⟨dn, hdn, aC5⟩ := xa2 E lX he
  obtain ⟨dm, hdm, aby⟩ := xa3 g₀.s9.radius
    epsilon g₀.s9.radius_pos.le he
  let d := min dn dm
  have hd : 0 < d := lt_min hdn hdm
  obtain ⟨A⟩ := E.asymptotic theta lX d hd
  refine ⟨A.fk6, A.compact, ?_⟩
  intro x hx t ht
  obtain ⟨N, hN⟩ := A.patches x hx
  obtain ⟨hc, bAO, hcl, lZ⟩ :=
    aC5 d hd (min_le_left _ _) x N hN t ht
  let Q := (E.flow.connection t).aF x
  let c := (Real.sqrt Q)⁻¹
  have htime : t ∈ Ico 0 E.flow.base.lifetime := ⟨ht.1, ht.2.trans_lt lX.2⟩
  have hQ : 0 < Q := E.ahx htime x
  let M := N.dqm c epsilon⁻¹ hc (inv_pos.mpr he) hcl
  have acg : aiP d (Icc 0 theta)
      (fun u => oP (E.flow.metric u) N.coordinate) := by
    simpa only [ev1, div_one, zero_add, one_mul] using hN
  have hzero : (0 : ℝ) ∈ Icc 0 theta := ⟨le_rfl, lX.1⟩
  have ink : acF d 0 (oP g₀.metric N.coordinate) := by
    have hm : E.flow.metric 0 = g₀.metric := E.flow.base.aPW
    rw [← hm]
    exact ⟨acg.1 0 hzero, acg.2.choose, acg.2.choose_spec.1,
      acg.2.choose_spec.2 0 hzero⟩
  obtain ⟨iud, _hunitmargin, hdisjoint⟩ := aby d hd (min_le_right _ _) g₀.metric
    g₀.connection g₀.apb x N ink c hc bAO
  let N' : a6W E.atlas E.flow t epsilon x (Icc (-t * Q) 0) := {
    agF := htime
    epsilon_pos := he
    aiJ := aSk
    ahx := hQ
    patch := M
    eTu := fun u hu =>
      ⟨(jRD ht hQ hu).1.1,
        (jRD ht hQ hu).1.2.trans_lt lX.2⟩
    close := lZ
  }
  exact ⟨N', hdisjoint⟩
theorem w9q {g₀ : k5}
    (E : agj g₀) {theta epsilon : ℝ}
    (lX : theta ∈ Ico 0 E.flow.base.lifetime)
    (he : 0 < epsilon) (aSk : epsilon < 1 / 2) :
    ∃ K : Set cZ, IsCompact K ∧ ∀ x ∉ K, ∀ t ∈ Icc 0 theta,
      ∀ C : ℝ, c2u E.atlas E.flow t x epsilon C := by
  obtain ⟨K, hK, aHH⟩ := xa0 E lX he aSk
  refine ⟨K, hK, ?_⟩
  intro x hx t ht C
  obtain ⟨N, hdisjoint⟩ := aHH x hx t ht
  exact c2u.jND N hdisjoint
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
local notation "V" => cZ
private theorem jQR {x : V} (hx : x ≠ 0) :
    HasFDerivAt (fun y : V => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  simp only [Real.sqrt_sq_eq_abs, abs_norm] at h
  convert! h using 1
  ext w
  simp only [smul_apply, two_smul, add_apply, smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring
theorem xdf
    (g : RiemannianMetric 3 V) {x : V} (hx : x ≠ 0) :
    fderiv ℝ (fun y : V => acJ g ‖y‖) x (azz g x) = 1 := by
  have h := (bGj g ‖x‖).comp_hasFDerivAt x
    (jQR hx)
  simp only [Function.comp_def] at h
  rw [h.fderiv]
  simp only [smul_apply, innerSL_apply_apply, azz,
    inner_smul_right, smul_eq_mul, real_inner_self_eq_norm_sq]
  change Real.sqrt (ai8 g ‖x‖) *
    (‖x‖⁻¹ * ((‖x‖ * aUO g ‖x‖)⁻¹ * ‖x‖ ^ 2)) = 1
  unfold aUO
  field_simp [norm_ne_zero_iff.mpr hx,
    (Real.sqrt_pos.mpr (az8 g ‖x‖)).ne']
theorem xdh
    (g : RiemannianMetric 3 V) {f : V → V} {x : V}
    (hf : DifferentiableAt ℝ f x) (hi : (fderiv ℝ f x).IsInvertible)
    (hx : f x ≠ 0) {h : ℝ → ℝ}
    (hh : DifferentiableAt ℝ h (acJ g ‖f x‖)) :
    fderiv ℝ (fun y => h (acJ g ‖f y‖)) x
      (pullback ℝ f (azz g) x) = deriv h (acJ g ‖f x‖) := by
  let R : V → ℝ := fun y => acJ g ‖y‖
  have hR : DifferentiableAt ℝ R (f x) :=
    (bGj g ‖f x‖).differentiableAt.comp (f x)
      ((jQR hx).differentiableAt)
  have hc := (hh.hasDerivAt.comp_hasFDerivAt x (hR.comp x hf).hasFDerivAt).fderiv
  change fderiv ℝ (h ∘ R ∘ f) x (pullback ℝ f (azz g) x) = _
  rw [hc]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_comp x hR hf, ContinuousLinearMap.comp_apply]
  change deriv h (R (f x)) *
    (fderiv ℝ R (f x) (fderiv ℝ f x ((fderiv ℝ f x).inverse (azz g (f x))))) = _
  rw [hi.self_apply_inverse, xdf g hx, mul_one]
variable (g : RiemannianMetric 3 V)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : V,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
noncomputable def dUp (s : ℝ) : ℝ :=
  deriv (avv g nY hcomplete) s /
    avv g nY hcomplete s
theorem pAT {s : ℝ} (hs : 0 < s) :
    Qa ℝ ∞ (dUp g nY hcomplete) s := by
  have hf := cbY g nY hcomplete
  exact ((contDiff_infty_iff_deriv.mp hf).2.contDiffAt).div hf.contDiffAt
    (cTg g nY hcomplete hs).ne'
theorem xdi {r : ℝ} (hr : 0 < r) :
    dUp g nY hcomplete (acJ g r) =
      aCS g r / arC g r := by
  have hs : 0 < acJ g r := by
    simpa only [aXq] using (aRr g) hr
  rw [dUp,
    (eUp g nY hcomplete hs).deriv,
    avv]
  change aCS g
    ((aAl g nY hcomplete).symm
      ((aAl g nY hcomplete) r)) /
    arC g
      ((aAl g nY hcomplete).symm
        ((aAl g nY hcomplete) r)) = _
  rw [OrderIso.symm_apply_apply]
private theorem pAU (m : ℕ) {s : ℝ} (hs : 0 < s) :
    Qa ℝ ∞ (iteratedDeriv m (dUp g nY hcomplete)) s := by
  induction m with
  | zero =>
    simpa only [iteratedDeriv_zero] using
      pAT g nY hcomplete hs
  | succ m hm =>
    rw [iteratedDeriv_succ]
    change ContDiffAt ℝ ∞
      (fun y => fderiv ℝ (iteratedDeriv m (dUp g nY hcomplete)) y 1) s
    exact (hm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
noncomputable def fmx (f : V → V) (m : ℕ) (x : V) : ℝ :=
  iteratedDeriv m (dUp g nY hcomplete)
    (acJ g ‖f x‖)
theorem w8Z {f : V → V} {x : V}
    (hf : Qa ℝ ∞ f x) (hx : f x ≠ 0) (m : ℕ) :
    Qa ℝ ∞ (fmx g nY hcomplete f m) x := by
  have hs : 0 < acJ g ‖f x‖ := by
    simpa only [aXq] using
      (aRr g) (norm_pos_iff.mpr hx)
  exact (pAU g nY hcomplete m hs).comp x
    ((bGb g).contDiffAt.comp x ((contDiffAt_norm ℝ hx).comp x hf))
theorem w80 {f : V → V} {x : V} (hx : f x ≠ 0) :
    fmx g nY hcomplete f 0 x =
      aCS g ‖f x‖ / arC g ‖f x‖ := by
  exact xdi g nY hcomplete (norm_pos_iff.mpr hx)
theorem w81 {f : V → V} {x : V}
    (hf : DifferentiableAt ℝ f x) (hi : (fderiv ℝ f x).IsInvertible)
    (hx : f x ≠ 0) (m : ℕ) :
    fmx g nY hcomplete f (m + 1) x =
      fderiv ℝ (fmx g nY hcomplete f m) x
        (pullback ℝ f (azz g) x) := by
  have hs : 0 < acJ g ‖f x‖ := by
    simpa only [aXq] using
      (aRr g) (norm_pos_iff.mpr hx)
  have h := xdh g hf hi hx
    ((pAU g nY hcomplete m hs).differentiableAt
      (by simp))
  unfold fmx
  rw [iteratedDeriv_succ]
  exact h.symm
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem lTu
    (P : aov) (g : RiemannianMetric 3 cZ)
    (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    (hcomplete : mC g) (hsec : D.ahW)
    {a : ℝ} (ha : 0 < a) (y : cZ)
    (acH : 2 * avv g nY hcomplete a ≤ acJ g ‖y‖)
    (hinner : acJ g ‖y‖ ≤ a) :
    1 ≤ avv g nY hcomplete a ^ 2 * D.aF y := by
  let f := avv g nY hcomplete a
  have hf : 0 < f := cTg g nY hcomplete ha
  have hs : 0 < acJ g ‖y‖ := (mul_pos (by norm_num) hf).trans_le acH
  have hy : y ≠ 0 := by
    intro hy
    simp only [hy, norm_zero, aXq, lt_self_iff_false] at hs
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have cQ : arC g ‖y‖ ≤ f := by
    rw [← pAS g nY hcomplete]
    exact lSX g nY hcomplete D hsec hs ha hinner
  have hu := ebQ D nY hsec hcomplete hr
  have aJx := (gGq D nY hsec hr).trans cQ
  have ad7 := mul_le_mul_of_nonneg_left acH hu
  have eUz : aCS g ‖y‖ ≤ 1 / 2 := by
    have hh : (2 * aCS g ‖y‖) * f ≤ 1 * f := by
      nlinarith only [aJx, ad7]
    have htwo := (mul_le_mul_iff_of_pos_right hf).mp hh
    linarith only [htwo]
  have g63 : aCS g ‖y‖ ^ 2 ≤ 1 / 4 := by
    nlinarith only [hu, eUz,
      mul_nonneg hu (sub_nonneg.mpr eUz)]
  have hscalar := pAu D nY hsec hr
  rw [← (eUu P D nY y).1] at hscalar
  have aja : 0 < D.aF y := by
    by_contra hbad
    have hprod := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hbad)
      (sq_nonneg (arC g ‖y‖))
    nlinarith only [hscalar, g63, hprod]
  have hsq : arC g ‖y‖ ^ 2 ≤ f ^ 2 :=
    pow_le_pow_left₀ (cnw g hr).le cQ 2
  have hmul := mul_le_mul_of_nonneg_left hsq aja.le
  change 1 ≤ f ^ 2 * D.aF y
  nlinarith only [hscalar, g63, hmul]
end PoincareMT.lN.Uniqueness
end
section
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
theorem w8M (hcomplete : mC g)
    (q : aZ) (x : cZ) :
    ‖a9i g nY hcomplete (acJ g ‖x‖ • q.val)‖ =
      ‖x‖ := by
  have ha : 0 ≤ acJ g ‖x‖ := by
    simpa only [aXq] using
      (aRr g).monotone (norm_nonneg x)
  rw [lRN, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
    norm_eq_of_mem_sphere, mul_one]
  exact (aAl g nY hcomplete).symm_apply_apply ‖x‖
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
noncomputable section
open Uniqueness
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "B" => V →L[ℝ] V →L[ℝ] ℝ
local notation "GammaB" => V →L[ℝ] V →L[ℝ] V
local notation "RadialC" => B × (GammaB × B)
local instance afdb : NormedAddCommGroup B := inferInstance
local instance afdc : NormedSpace ℝ B := inferInstance
local instance afdd : NormedAddCommGroup GammaB := inferInstance
local instance afde : NormedSpace ℝ GammaB := inferInstance
local instance retainedRadialCoefficientNormedGroup : NormedAddCommGroup RadialC := inferInstance
local instance retainedRadialCoefficientNormedSpace : NormedSpace ℝ RadialC := inferInstance
theorem xak
    {g G : RiemannianMetric 3 V}
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : V,
        G.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = G.inner x u v)
    {f : V → V} {x : V} (hinv : (mfderiv (𝓡 3) (𝓡 3) f x).IsInvertible)
    (d7 : ∀ u v : V, g.inner x u v = G.inner (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x u) (mfderiv (𝓡 3) (𝓡 3) f x v))
    (hzero : f x ≠ 0) {a : ℝ} (ha : 0 < a)
    (hell : ∀ v : V, a * ‖v‖ ^ 2 ≤ g.inner x v v) :
    ‖pullback ℝ f (azz G) x‖ ≤ a⁻¹ + 1 := by
  let Y := mpullback (𝓡 3) (𝓡 3) f (azz G)
  have hu : g.inner x (Y x) (Y x) = 1 := by
    rw [d7]
    simp only [Y, mpullback, hinv.self_apply_inverse]
    exact jRx G nY hzero
  have huE : g.inner x (pullback ℝ f (azz G) x)
      (pullback ℝ f (azz G) x) = 1 := by
    simpa only [Y, mpullback_eq_pullback] using! hu
  have h := hell (pullback ℝ f (azz G) x)
  have hle : a * ‖pullback ℝ f (azz G) x‖ ^ 2 ≤ 1 :=
    h.trans huE.le
  have hs : ‖pullback ℝ f (azz G) x‖ ^ 2 ≤ 1 / a := by
    apply (le_div_iff₀ ha).mpr
    simpa only [mul_comm] using hle
  simp only [one_div] at hs
  nlinarith only [hs, inv_pos.mpr ha,
    sq_nonneg (‖pullback ℝ f (azz G) x‖ - 1 / 2)]
theorem xal
    {aa1 bvd : ℕ → RiemannianMetric 3 V} {g : RiemannianMetric 3 V}
    (aiq : ∀ k, aO (aa1 k)) (xam : ∀ k, aO (bvd k))
    (D : aO g) (f : ℕ → V → V) (adQ : ℕ → V) (p : V) (n : ℕ)
    (nY : ∀ k, ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : V,
        (bvd k).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (bvd k).inner x u v)
    (hf : ∀ k, ∀ᶠ y in 𝓝 (adQ k), ContMDiffAt (𝓡 3) (𝓡 3) ∞ (f k) y)
    (hinv : ∀ k, ∀ᶠ y in 𝓝 (adQ k), (mfderiv (𝓡 3) (𝓡 3) (f k) y).IsInvertible)
    (d7 : ∀ k, ∀ᶠ y in 𝓝 (adQ k), ∀ u v : V,
      (aa1 k).inner y u v = (bvd k).inner (f k y)
        (mfderiv (𝓡 3) (𝓡 3) (f k) y u) (mfderiv (𝓡 3) (𝓡 3) (f k) y v))
    (hzero : ∀ k, f k (adQ k) ≠ 0)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ k (v : V), a * ‖v‖ ^ 2 ≤ (aa1 k).inner (adQ k) v v)
    (hshape : ∃ C : ℝ, ∀ k,
      |aCS (bvd k) ‖f k (adQ k)‖ /
        arC (bvd k) ‖f k (adQ k)‖| ≤ C)
    (nQ : ∀ m ≤ n + 2, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    akd (n + 1)
      (fun k y => (pullback ℝ (f k) (azz (bvd k)) y,
        aCS (bvd k) ‖f k y‖ / arC (bvd k) ‖f k y‖)) adQ := by
  let Z k := pullback ℝ (f k) (azz (bvd k))
  let s k y := aCS (bvd k) ‖f k y‖ / arC (bvd k) ‖f k y‖
  have hfs k := contMDiffAt_iff_contDiffAt.mp (hf k).self_of_nhds
  have hi k : (fderiv ℝ (f k) (adQ k)).IsInvertible := by
    simpa only [mfderiv_eq_fderiv] using (hinv k).self_of_nhds
  have hZ k : Qa ℝ ∞ (Z k) (adQ k) :=
    gGI (bvd k) (hfs k) (hi k) (hzero k)
  have hs k : Qa ℝ ∞ (s k) (adQ k) :=
    (lSD (bvd k) (hzero k)).comp (adQ k) (hfs k)
  have hB k := (aa1 k).afL (adQ k)
  have hBj : akd (n + 1)
      (fun k => (aa1 k).jd) adQ := by
    intro m hm
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (nQ m (by omega))).exists_norm_le
    exact ⟨C, fun k => hC _ (mem_range_self k)⟩
  have ahj := lSC hB hBj ha hell
  have h8N k : Qa ℝ ∞
      (abq.aaZ (aa1 k).jd) (adQ k) :=
    abq.aOg (hB k)
      (aF4.bu6 ha (hell k))
  have asq : akd n
      (fun k => eUv (aiq k)) adQ := by
    intro m hm
    have h := w9M aiq D adQ p m
      (fun r hr => nQ r (by omega))
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ h).exists_norm_le
    exact ⟨C, fun k => hC _ (mem_range_self k)⟩
  have lS4 k := w9L (aiq k) (adQ k)
  have hC := (hBj.b4F (Nat.le_succ n)).prodMk
    (ahj.prodMk asq h8N lS4) hB
    (fun k => (h8N k).prodMk (lS4 k))
  obtain ⟨C, xan⟩ := hshape
  refine w8q
    (fun k => (hB k).prodMk ((h8N k).prodMk (lS4 k)))
    (fun k => (hZ k).prodMk (hs k)) hC
    ⟨max (a⁻¹ + 1) C, fun k => ?_⟩ ?_
  · rw [Prod.norm_def]
    exact max_le_max (xak (nY k) (hinv k).self_of_nhds
      (d7 k).self_of_nhds (hzero k) ha (hell k)) (xan k)
  · intro k
    have hn : ∀ᶠ y in 𝓝 (adQ k), f k y ≠ 0 :=
      (hfs k).continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (hzero k))
    filter_upwards [hf k, (hinv k).eventually_nhds, (d7 k).eventually_nhds, hn]
      with y hfy hiy hmy hny
    exact (xao (aiq k) (xam k) (nY k)
      hfy hiy hmy hny).fderiv
end
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "V" => cZ
theorem xbo :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (P : aov)
      {g₀ : k5} (E : agj g₀)
      (t : ℕ → ℝ) (x : ℕ → V)
      (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
      (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
      (L : ab9 (afJ P E t x ht hR)
        (acV ⊤)),
      letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
      letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
      letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
      ∀ (N : d9 (L.limit.flow.metric 0)), N.epsilon ≤ delta →
        N.connection = L.limit.flow.connection 0 → IsCompact (closure N.carrier) →
        ∀ j : ℕ, closure N.carrier ⊆ L.exhaustion.space j →
        ∀ᶠ k in atTop,
          let y := ((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ N.center).val
          N.epsilon⁻¹ / 4 ≤ ((E.flow.metric (t (L.subsequence k))).edist 0 y).toReal *
            Real.sqrt ((E.flow.connection (t (L.subsequence k))).aF y) := by
  obtain ⟨delta, hdelta, htip⟩ := w9O
  refine ⟨min delta (1 / 24), lt_min hdelta (by norm_num), ?_⟩
  intro P g₀ E t x ht hR L
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro N he aeS hcompact j agz
  have lZ := lST P E t x ht hR L N
    (he.trans (min_le_right _ _)) aeS hcompact j agz
  filter_upwards [lZ, eventually_ge_atTop j] with k hk hjk
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  have htime := ((L.embedding k).forward 0 hzero L.limit.base).property
  let phi := dqj E.flow.base.flow (L.embedding k)
    (L.exhaustion.ak0 k) 0 hzero htime
  have hsub : N.carrier ⊆ phi.source :=
    subset_closure.trans (agz.trans (L.exhaustion.avu hjk))
  let M := N.fWn phi hsub
  let S : ev2 E.atlas (E.flow.metric (t (L.subsequence k)))
      (E.flow.connection (t (L.subsequence k))) N.epsilon := {
    epsilon_pos := N.epsilon_pos
    aiJ := N.aiJ
    center := phi N.center
    ahx := E.ahx (ht _) _
    patch := M
    close := hk
  }
  exact htip N.epsilon N.epsilon_pos (he.trans (min_le_left _ _)) E.atlas
    (E.flow.metric (t (L.subsequence k))) (E.flow.connection (t (L.subsequence k)))
    (E.apb _ (ht _)) S
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.lN.Uniqueness
open lzo
private noncomputable def dqg (p : ℝ × ℝ) : C(UnitInterval, ℝ × ℝ) :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).compLeftContinuous ℝ UnitInterval
    (ContinuousMap.const UnitInterval p.1) +
  (ContinuousLinearMap.inr ℝ ℝ ℝ).compLeftContinuous ℝ UnitInterval
    (p.2 • euB)
private theorem pxW (p : ℝ × ℝ) (a : UnitInterval) :
    dqg p a = (p.1, p.2 * a) := by
  simp [dqg, euB]
private theorem pxX : ContDiff ℝ ∞ dqg := by
  have hc : ContDiff ℝ ∞ (ContinuousLinearMap.const ℝ UnitInterval : ℝ → Path ℝ) :=
    (ContinuousLinearMap.const ℝ UnitInterval : ℝ →L[ℝ] Path ℝ).contDiff
  exact (((ContinuousLinearMap.inl ℝ ℝ ℝ).compLeftContinuous ℝ UnitInterval).contDiff.comp
    (hc.comp contDiff_fst)).add
    (((ContinuousLinearMap.inr ℝ ℝ ℝ).compLeftContinuous ℝ UnitInterval).contDiff.comp
      (contDiff_snd.smul contDiff_const))
theorem pxV {g₀ : k5}
    (G : ao0 g₀) {p : ℝ × ℝ} (hp : p.1 ∈ Ioo 0 G.lifetime) :
    Qa ℝ ∞ (fun q : ℝ × ℝ => acJ (G.flow.metric q.1) q.2) p := by
  let U : Set (ℝ × ℝ) := Ioo 0 G.lifetime ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  let F (q : ℝ × ℝ) := aUO (G.flow.metric q.1) q.2
  have hF : ∀ q ∈ U, Qa ℝ ∞ F q := by
    intro q hq
    have h := (jQY G).mono
      (show U ⊆ Ico 0 G.lifetime ×ˢ univ from
        fun _ hz => ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩)
    exact h.contDiffAt (hU.mem_nhds hq)
  obtain ⟨eps, oQ, dQ, aaV, hEq⟩ :=
    c88.o8W hU F hF
      (dqg p) (fun a => by rw [pxW]; exact ⟨hp, mem_univ _⟩)
  let A : Path ℝ →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ gBa).comp lzx
  have hs : ContDiff ℝ ∞ (fun q : ℝ × ℝ => q.2 * A (dQ (dqg q))) :=
    contDiff_snd.mul (A.contDiff.comp (aaV.comp pxX))
  apply hs.contDiffAt.congr_of_eventuallyEq
  have lZ : ∀ᶠ q in 𝓝 p, ‖dqg q - dqg p‖ < eps := by
    have hc : ContinuousAt dqg p := pxX.continuous.continuousAt
    have he : ∀ᶠ y in 𝓝 (dqg p), y ∈ Metric.ball (dqg p) eps :=
      Metric.ball_mem_nhds (dqg p) oQ
    filter_upwards [hc.tendsto.eventually he] with q hq
    simpa only [Metric.mem_ball, dist_eq_norm] using hq
  filter_upwards [lZ] with q hq
  have hint : A (dQ (dqg q)) =
      ∫ a in (0 : ℝ)..1, aUO (G.flow.metric q.1) (q.2 * a) := by
    change (∫ a in (0 : ℝ)..1, d9A (dQ (dqg q)) a) = _
    apply intervalIntegral.integral_congr
    intro a ha
    have ha' : a ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ha
    let b : UnitInterval := ⟨a, ha'⟩
    change d9A (dQ (dqg q)) (b : ℝ) = _
    rw [o4y, hEq _ hq b, pxW]
  rw [hint]
  have jg := intervalIntegral.mul_integral_comp_mul_left
    (f := fun a => aUO (G.flow.metric q.1) a) q.2 (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one] at jg
  exact jg.symm
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable {g₀ : k5} (G : ao0 g₀)
theorem w38 {t : ℝ} (ht : t ∈ Ioo 0 G.lifetime)
    {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun s => acJ (G.flow.metric s) r)
      (∫ a in (0 : ℝ)..r, eUm G t a) t := by
  have ht0 : 0 < t := ht.1
  have htL : t < G.lifetime := ht.2
  let d := min t (G.lifetime - t) / 2
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdt : d < t := by
    dsimp only [d]
    linarith [min_le_left t (G.lifetime - t)]
  have hdL : d < G.lifetime - t := by
    dsimp only [d]
    linarith [min_le_right t (G.lifetime - t)]
  have hvalid {s : ℝ} (hs : s ∈ Icc (t - d) (t + d)) : s ∈ Ioo 0 G.lifetime := by
    constructor <;> linarith [hs.1, hs.2]
  have hc (s : ℝ) : Continuous (fun a => aUO (G.flow.metric s) a) :=
    (b2l (G.flow.metric s)).continuous.sqrt
  have hdc (s : ℝ) (hs : s ∈ Ico 0 G.lifetime) :
      Continuous (eUm G s) := by
    rw [← continuousOn_univ]
    have hm : MapsTo (fun a : ℝ => (s, a)) univ (Ico 0 G.lifetime ×ˢ univ) :=
      fun _ _ => ⟨hs, mem_univ _⟩
    have hc' : Continuous (fun a : ℝ => (s, a)) := continuous_const.prodMk continuous_id
    have hh := (pyd G).continuousOn.comp hc'.continuousOn hm
    exact hh
  have hcompact := (isCompact_Icc : IsCompact (Icc (t - d) (t + d))).prod
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) r))
  have hdp : ContinuousOn (Function.uncurry (eUm G))
      (Icc (t - d) (t + d) ×ˢ Icc 0 r) :=
    (pyd G).continuousOn.mono
      (fun p hp => ⟨⟨(hvalid hp.1).1.le, (hvalid hp.1).2⟩, mem_univ _⟩)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hdp
  have hs : Ioo (t - d) (t + d) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0 : ℝ) r))
    (F := fun s a => aUO (G.flow.metric s) a)
    (F' := eUm G) (bound := fun _ => C) hs
    (Filter.Eventually.of_forall (fun s => (hc s).aestronglyMeasurable))
    ((hc t).integrableOn_Ioc)
    ((hdc t ⟨ht.1.le, ht.2⟩).aestronglyMeasurable)
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [] with a ha s hs'
      exact hC (s, a) ⟨⟨hs'.1.le, hs'.2.le⟩, ⟨ha.1.le, ha.2⟩⟩)
    (integrable_const C)
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [] with a _ s hs'
      have hst := hvalid ⟨hs'.1.le, hs'.2.le⟩
      exact (w39 G ⟨hst.1.le, hst.2⟩ a).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds hst.1 hst.2) Ioo_subset_Ico_self))
  simpa only [acJ, aUO, intervalIntegral.integral_of_le hr] using h.2
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e (i : Fin 3) : cZ := EuclideanSpace.single i 1
theorem pyg
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {r : ℝ} (hr : 0 < r) :
    D.e4 (r • e 2) (e 0) (e 0) = cB5 g r +
      aEZ g r * a0W g r / ai8 g r := by
  let p := r • e 2
  let w : Fin 3 → ℝ :=
    ![aEZ g r, aEZ g r, ai8 g r]
  let b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) p) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb (i : Fin 3) : b i = e i := EuclideanSpace.basisFun_apply (Fin 3) ℝ i
  have acN : Matrix.of (fun i j : Fin 3 => g.inner p (b i) (b j)) = Matrix.diagonal w := by
    ext i j
    simp only [Matrix.of_apply, p, hb, eUk g nY]
    fin_cases i <;> fin_cases j <;> simp [e, w, Matrix.diagonal]
  have hw (i : Fin 3) : w i ≠ 0 := by
    fin_cases i
    · exact (a1W g r).ne'
    · exact (a1W g r).ne'
    · exact (az8 g r).ne'
  have hunit : IsUnit w := Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (hw i))
  have hinv (i : Fin 3) : Ring.inverse w i = (w i)⁻¹ := by
    have h := congrFun (Ring.inverse_mul_cancel w hunit) i
    rw [← one_div]
    exact (eq_div_iff (hw i)).mpr h
  obtain ⟨A, hA⟩ := D.bRY p
  have asQ : D.e4 p (e 0) (e 0) =
      ∑ j : Fin 3, (w j)⁻¹ * D.jW p (e 0) (b j) (e 0) (b j) := by
    rw [D.fmf p b A hA (e 0) (e 0), acN, Matrix.inv_diagonal]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, hinv]
  obtain ⟨h01, h02, _⟩ := eUj D nY hr
  rw [asQ]
  simp only [hb, Fin.sum_univ_succ, Fin.sum_univ_zero]
  erw [h01, h02]
  simp only [D.cec, mul_zero, zero_add, add_zero,
    w, Matrix.cons_val_zero, Matrix.cons_val_succ]
  field_simp [(a1W g r).ne', (az8 g r).ne']
theorem w4j
    {g₀ : k5} (G : ao0 g₀)
    {t : ℝ} (ht : t ∈ Ico 0 G.lifetime)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        (G.flow.metric t).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) =
            (G.flow.metric t).inner x u v)
    {r : ℝ} (hr : 0 < r) :
    HasDerivWithinAt (fun s => arC (G.flow.metric s) r)
      (bGi (G.flow.metric t) r +
        (aCS (G.flow.metric t) r ^ 2 - 1) /
          arC (G.flow.metric t) r) (Ico 0 G.lifetime) t := by
  let g := G.flow.metric t
  have heq : -r * (G.flow.connection t).e4 (r • e 2) (e 0) (e 0) /
      Real.sqrt (aEZ g r) =
        bGi g r + (aCS g r ^ 2 - 1) / arC g r := by
    rw [pyg (G.flow.connection t) nY hr]
    calc
      _ = -arC g r *
          (cB5 g r / aEZ g r +
            a0W g r / ai8 g r) := by
        change -r * (cB5 g r +
            aEZ g r * a0W g r /
              ai8 g r) / Real.sqrt (aEZ g r) = _
        unfold arC
        field_simp [(a1W g r).ne',
          (az8 g r).ne',
          (Real.sqrt_pos.mpr (a1W g r)).ne']
        rw [Real.sq_sqrt (a1W g r).le]
        ring
      _ = _ := by
        rw [fWd g hr,
          gGl g hr]
        field_simp [(cnw g hr).ne']
        ring
  rw [← heq]
  exact w4k G ht r
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
theorem w3v
    (P : kD.{0}) {g₀ : k5}
    (G : ao0 g₀) {T : ℝ} (hT : 0 ≤ T) (aFN : T < G.lifetime) :
    ∃ C : ℝ, 0 < C ∧ ∀ t (ht : t ∈ Icc 0 T),
      ∀ nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ∀ x u v : cZ,
          (G.flow.metric t).inner (aav A x)
            (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
            (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) =
              (G.flow.metric t).inner x u v,
        ∀ s : ℝ, |cJO (G.flow.metric t) nY
          (G.complete P ⟨ht.1, ht.2.trans_lt aFN⟩) s| ≤ C := by
  obtain ⟨K, hK, hbound⟩ := G.bf1 T hT aFN
  refine ⟨10 * (K + 1), by positivity, ?_⟩
  intro t ht nY s
  have htG : t ∈ Ico 0 G.lifetime := ⟨ht.1, ht.2.trans_lt aFN⟩
  exact w3w (G.flow.metric t) nY
    (G.complete P htG) (G.flow.connection t) (jQX P G htG) hK
    (fun x => (le_abs_self _).trans (hbound t ht x)) s
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
theorem ab0M
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0) :
    (∃ f : H0 ≃ₜ H0,
      bbz e d (bjS (Fin 0) (Fin 3) L0 f) ∧
      Nonempty (phi.HomotopyRel ⟨f, f.continuous⟩ B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel ⟨f, f.continuous⟩ B0)) ∨
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      ∃ (R : Set X0) (a b : C0), a ≠ b ∧ IsCompact R ∧ alo e R ∧
        IsCoveringMap (cxn psi (frontier R)) ∧
        c5Z e R psi ∧
        ∀ x ∈ R, let P := connectedComponentIn R x
          IsCompact P ∧ IsConnected P ∧ alo e P ∧
          (∀ z : P, (z : X0) ∈ frontier R ↔ (z : X0) ∈ frontier P) ∧
          ∃ (S₀ S₁ : Set X0) (hS₀ : S₀ ⊆ P) (hS₁ : S₁ ⊆ P)
            (x₀ : S₀) (x₁ : S₁),
            S₀ ⊆ frontier P ∧ S₁ ⊆ frontier P ∧ Disjoint S₀ S₁ ∧
            connectedComponentIn (frontier P) (x₀ : X0) = S₀ ∧
            connectedComponentIn (frontier P) (x₁ : X0) = S₁ ∧
            (∀ z : S₀, Nontrivial (FundamentalGroup S₀ z)) ∧
            (∀ z : S₁, Nontrivial (FundamentalGroup S₁ z)) ∧
            (∀ z : S₀, Function.Injective (FundamentalGroup.map
              (⟨Subtype.val, continuous_subtype_val⟩ : C(S₀, X0)) z)) ∧
            (∀ z : S₁, Function.Injective (FundamentalGroup.map
              (⟨Subtype.val, continuous_subtype_val⟩ : C(S₁, X0)) z)) ∧
            (∀ z ∈ S₀, rG psi z = a) ∧
            (∀ z ∈ S₁, rG psi z = b) ∧
            (∃ (A B : gYh e P (frontier P)),
              A.surface = S₀ ∧ B.surface = S₁) ∧
            ∃ k : Path ((ContinuousMap.inclusion hS₀) x₀) ((ContinuousMap.inclusion hS₁) x₁),
              (FundamentalGroup.map (ContinuousMap.inclusion hS₀) x₀).range.Commensurable
                (((FundamentalGroup.fundamentalGroupMulEquivOfPath k.symm).toMonoidHom.comp
                  (FundamentalGroup.map (ContinuousMap.inclusion hS₁) x₁)).range) ∧
              ∃ H : (S₀ × unitInterval) ≃ₜ P,
                (∀ z, (H (z, ⟨0, by norm_num⟩) : X0) = z) ∧
                range (fun z => (H (z, ⟨1, by norm_num⟩) : X0)) = S₁ ∧
                (∀ z t, (H (z, t) : X0) ∈ frontier P ↔
                  (t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧
                ∃ (s : Finset P) (G : X0 → (s → ℝ × V3))
                  (HG : ((G '' S₀) ×ˢ Set.Icc (0 : ℝ) 1) ≃ₜ (G '' P)),
                  Continuous G ∧
                  (∀ i, k7 (G ∘ (e i).symm) (e i).target) ∧
                  (∀ z ∈ P, ∀ y : X0, G z = G y → z = y) ∧
                  HG.f8 ∧ HG.symm.f8 ∧
                  (∀ (z : S₀) (t : unitInterval),
                    (HG ⟨(G z, t), ⟨mem_image_of_mem G z.property, t.property⟩⟩ :
                      s → ℝ × V3) = G (H (z, t))) ∧
                  ∀ z ∈ P, ∃ (i : ι) (V : Set X0) (c : (s → ℝ × V3) →ᴬ[ℝ] V3),
                    IsOpen V ∧ z ∈ V ∧ V ⊆ (e i).source ∧ EqOn (c ∘ G) (e i) V := by
  rcases ab3c e d hI hd phi jw F
    with f1W | cs0
  · exact Or.inl f1W
  obtain ⟨psi, aad, rp6, rp7, R, a, b, hab, hR, hIR, hcover, afn, aqt⟩ :=
    cs0
  refine Or.inr ⟨psi, aad, rp6, rp7, R, a, b, hab, hR, hIR, hcover, afn, ?_⟩
  intro x hx P
  obtain ⟨hP, hconn, hIP, cW, S₀, S₁, hS₀, hS₁, x₀, x₁,
    m9r, m9s, hdis, b8b, bY8,
    kpG, kpH, b2m, b5E, ijt, iiH, eVu, k, hcomm⟩ := aqt x hx
  refine ⟨hP, hconn, hIP, cW, S₀, S₁, hS₀, hS₁, x₀, x₁,
    m9r, m9s, hdis, b8b, bY8,
    kpG, kpH, b2m, b5E, ijt, iiH, eVu, k, hcomm, ?_⟩
  exact acwU hIP hP hconn
    m9r m9s hdis x₀ x₁ b8b bY8
    (kpG x₀) (kpH x₁) (b2m x₀) (b5E x₁) k hcomm
end PoincareMT.aY
end
