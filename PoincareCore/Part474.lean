/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part473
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
theorem oDk
    (G : RiemannianMetric 2 d6) {eta : ℝ → d6}
    (he : ContDiff ℝ ∞ eta) {T : ℝ} (hi : InjOn eta (Icc 0 T))
    (ow : G.og eta (Icc 0 T))
    (hunit : ∀ t ∈ Icc 0 T, G.inner (eta t) (deriv eta t) (deriv eta t) = 1) :
    let q := fun t : ℝ => eta (T - t)
    ContDiff ℝ ∞ q ∧ q 0 = eta T ∧ q T = eta 0 ∧
      q '' Icc 0 T = eta '' Icc 0 T ∧ InjOn q (Icc 0 T) ∧
      G.og q (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, G.inner (q t) (deriv q t) (deriv q t) = 1 := by
  intro q
  have cHH (t : ℝ) (ht : t ∈ Icc 0 T) : T - t ∈ Icc 0 T :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hderiv (t : ℝ) : deriv q t = -deriv eta (T - t) :=
    deriv_comp_const_sub eta T t
  refine ⟨he.comp (by fun_prop), by simp [q], by simp [q], ?_, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      exact ⟨T - t, cHH t ht, rfl⟩
    · rintro z ⟨t, ht, rfl⟩
      exact ⟨T - t, cHH t ht, by simp only [q, sub_sub_cancel]⟩
  · intro s hs t ht hst
    have h := hi (cHH s hs) (cHH t ht) hst
    linarith
  · have h := ow.bip (-1) T
    intro t ht
    convert h t (show -1 * t + T ∈ Icc 0 T from
      ⟨by linarith [ht.2], by linarith [ht.1]⟩) using 1
    simp only [q, neg_one_mul, sub_eq_add_neg, add_comm]
  · intro t ht
    change G.inner (eta (T - t)) (deriv q t) (deriv q t) = 1
    simp only [hderiv, map_neg, neg_apply, neg_neg]
    exact hunit (T - t) (cHH t ht)
theorem uCv
    (N : ajz) {alpha beta : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    {a b A B R : ℝ} (hA : 0 < A) (hB : 0 < B) (hAR : A ≤ R) (hBR : B ≤ R)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (ha0 : alpha 0 = r9 1 a)
    (hb0 : beta 0 = r9 1 b) (nZ : alpha A = beta B)
    (aVI : N.metric.og alpha (Icc 0 A))
    (aVJ : N.metric.og beta (Icc 0 B))
    (aUs : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (aXb : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    {K : Set d6} (cZ6 : MapsTo alpha (Icc 0 A) K)
    (cZ7 : MapsTo beta (Icc 0 B) K)
    (hinterior : ∀ p ∈ Ioo a b, ∃ (eta : ℝ → d6) (T : ℝ),
      0 < T ∧ T ≤ R ∧ ContDiff ℝ ∞ eta ∧
      eta 0 = r9 1 p ∧ eta T = alpha A ∧
      MapsTo eta (Icc 0 T) K ∧ InjOn eta (Icc 0 T) ∧
      N.metric.og eta (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, N.metric.inner (eta t) (deriv eta t) (deriv eta t) = 1) :
    ∀ p ∈ Icc a b, ∃ (q : ℝ → d6) (T : ℝ),
      0 < T ∧ T ≤ R ∧ ContDiff ℝ ∞ q ∧ q 0 = alpha A ∧
      q T = r9 1 p ∧ MapsTo q (Icc 0 T) K ∧
      InjOn q (Icc 0 T) ∧ N.metric.og q (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, N.metric.inner (q t) (deriv q t) (deriv q t) = 1 := by
  intro p hp
  have hsource : ∃ (eta : ℝ → d6) (T : ℝ),
      0 < T ∧ T ≤ R ∧ ContDiff ℝ ∞ eta ∧
      eta 0 = r9 1 p ∧ eta T = alpha A ∧
      MapsTo eta (Icc 0 T) K ∧ InjOn eta (Icc 0 T) ∧
      N.metric.og eta (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, N.metric.inner (eta t) (deriv eta t) (deriv eta t) = 1 := by
    by_cases hpa : p = a
    · subst p
      exact ⟨alpha, A, hA, hAR, ha, ha0, rfl, cZ6, hai, aVI, aUs⟩
    by_cases hpb : p = b
    · subst p
      exact ⟨beta, B, hB, hBR, hb, hb0, nZ.symm, cZ7, hbi, aVJ, aXb⟩
    exact hinterior p ⟨lt_of_le_of_ne hp.1 (Ne.symm hpa), lt_of_le_of_ne hp.2 hpb⟩
  obtain ⟨eta, T, hT, hTR, he, he0, heT, abP, hi, ow, hunit⟩ := hsource
  obtain ⟨hq, hq0, hqT, himage, hqi, bzO, eNr⟩ :=
    oDk N.metric he hi ow hunit
  refine ⟨fun t => eta (T - t), T, hT, hTR, hq, hq0.trans heT,
    hqT.trans he0, ?_, hqi, bzO, eNr⟩
  exact mapsTo_iff_image_subset.mpr
    (himage ▸ mapsTo_iff_image_subset.mp abP)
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
theorem vkz (R : kD.{u}) :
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
                (∀ N ∈ K.vP, N.center ∈ X ∧ N.connection = D0) ∧
                ∃ T : etJ G.adP K,
                ∃ i ∈ T.iG.chain.shape.active,
                  (T.iG.chain.b9 i).carrier ⊆ X ∧ (T.iG.chain.b9 i).IsSeparating ∧
                  ∃ P : Set G.f9.carrier,
                    IsOpen P ∧ IsConnected P ∧ P ⊆ X \ (T.iG.chain.b9 i).lK ∧
                    frontier P = (T.iG.chain.b9 i).lK ∧
                    closure P = P ∪ (T.iG.chain.b9 i).lK ∧
                    (∀ x ∈ P,
                      connectedComponentIn (T.iG.chain.b9 i).lKᶜ x = P) ∧
                    ((T.iG.chain.b9 i).avK (fun _ => 0) ⊆ P ∨
                      (T.iG.chain.b9 i).aOA (fun _ => 0) ⊆ P) ∧
                    ∃ phi : T.iG.carrier ≃ₜ (aZ × Ioo (0 : ℝ) 1),
                      (∀ x : T.iG.carrier, amS phi x = 0 ↔
                        x.val ∈ (T.iG.chain.b9 i).lK) ∧
                      ∃ height : T.iG.carrier → ℝ, Continuous height ∧
                        (∀ x, 0 < height x ∧ height x < 1) ∧
                        (∀ x : T.iG.carrier, 1 / 2 < height x ↔ x.val ∈ P) ∧
                        ∀ B : ℝ, ∃ a : ℝ, 1 / 2 < a ∧ a < 1 ∧
                          ∀ x : T.iG.carrier, a < height x → B < D0.aF x.val := by
  obtain ⟨bg9, hCpos, cz5, hcover⟩ := vlu R
  obtain ⟨avU, aAO, _hSsmall, aeG⟩ :=
    vlv.{0}
  refine ⟨min bg9 (avU / 2), lt_min hCpos (half_pos aAO),
    (min_le_left _ _).trans cz5, ?_⟩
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
  intro D0 L hcenter fLs hsep X oUm dbt lpM cW sigma oO
    f hf hbound bdH kH
  obtain ⟨K, hKX, hKe, hKD, ⟨T⟩⟩ :=
    hcover H W (hepsilon.trans (min_le_left _ _)) G D0 L hcenter fLs hsep
      X dbt cW sigma oO f hf hbound bdH kH
  have hD : ∀ N ∈ K.vP, N.connection = D0 := fun N hN => (hKD N hN).2
  obtain ⟨V, _hV, z9⟩ := H.oT5 W.iG W.radius
    W.radius_pos W.ac2 G
  have hfinite : G.adP.e6 univ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top z9
  have amp : ¬ IsCompact (closure K.X) := by
    rw [hKX]
    exact H.vlw W G L X oUm
      dbt.nonempty cW sigma oO f hf hbound bdH
  have aFo := vhH K D0 hD hfinite
    amp
  have cHm : K.epsilon ≤ avU := by
    rw [hKe]
    have hh := hepsilon.trans (min_le_right _ _)
    linarith
  have hKo : IsOpen K.X := hKX.symm ▸ oUm
  have aUt : IsCompact (frontier K.X) := by
    rw [hKX, cW]
    exact L.ctY
  obtain ⟨i, hi, _hhigh, hNX, ePw⟩ :=
    aeG G.f9.carrier G.adP D0 K T cHm hKo aUt aFo 0
  let N := T.iG.chain.b9 i
  let U : TopologicalSpace.Opens G.f9.carrier :=
    ⟨T.iG.carrier, T.iG.rO⟩
  obtain ⟨P, phi, hPo, hPc, hPK, hPf, c1b, xO, ad6, hzero, kF⟩ :=
    vlx N ePw hNX (hKX.symm ▸ lpM)
      U T.iG.cylinder T.aCA (T.iG.bTb i hi)
  have hclosure : closure P ⊆ (U : Set _) := by
    rw [c1b]
    exact union_subset (fun _ hx => T.aCA (hPK hx).1)
      (N.abQ.trans (hNX.trans T.aCA))
  have hPX : P ⊆ X \ N.lK := by
    rw [← hKX]
    exact hPK
  have ju : ∃ height : U → ℝ, Continuous height ∧
      (∀ x, 0 < height x ∧ height x < 1) ∧
      (∀ x : U, 1 / 2 < height x ↔ x.val ∈ P) := by
    let h : U → ℝ := fun x => ((phi x).2 : ℝ)
    have hc : Continuous h := continuous_subtype_val.comp (continuous_snd.comp phi.continuous)
    rcases kF with abH | mo
    · refine ⟨fun x => 1 - h x, continuous_const.sub hc, ?_, ?_⟩
      · intro x
        have hx := (phi x).2.property
        dsimp only [h]
        constructor <;> linarith [hx.1, hx.2]
      · intro x
        have heq : (1 / 2 : ℝ) < 1 - h x ↔ amS phi x < 0 := by
          dsimp only [h, amS]
          constructor <;> intro hx <;> linarith
        exact heq.trans (abH x)
    · refine ⟨h, hc, fun x => (phi x).2.property, ?_⟩
      intro x
      change (1 / 2 : ℝ) < ((phi x).2 : ℝ) ↔ x.val ∈ P
      exact sub_pos.symm.trans (mo x)
  obtain ⟨height, hh, oUn, oUo⟩ := ju
  have aG4 := loR K D0 hD hfinite height hh
    (fun x => (oUn x).2) (fun _ hx => (hPK hx).1) hclosure
    (fun x hx => (oUo x).mp hx)
  exact ⟨K, hKX, hKe, hKD, T, i, hi, hNX.trans hKX.subset, ePw,
    P, hPo, hPc, hPX, hPf, c1b, xO, ad6,
    phi, hzero, height, hh, oUn, oUo, aG4⟩
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem xad
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta : ℝ}
    (lX : theta ∈ Ico 0 E.flow.base.lifetime) (R : ℝ) :
    ∃ K : Set cZ, IsCompact K ∧ ∀ t ∈ Icc 0 theta,
      ∀ y : cZ, acJ (E.flow.metric t) ‖y‖ ≤ R → y ∈ K := by
  have hc : ContinuousOn (fun t => bea P E.flow.base E.apb t R)
      (Icc 0 theta) :=
    (lRy E.flow.base P E.apb
      lX.1 lX.2).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ ht => ⟨ht, mem_univ _⟩)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨Metric.closedBall 0 (|B| + 1), isCompact_closedBall _ _, ?_⟩
  intro t ht y hy
  have htime : t ∈ Ico 0 E.flow.base.lifetime := ⟨ht.1, ht.2.trans_lt lX.2⟩
  have yQ : acJ (E.flow.metric t)
      (bea P E.flow.base E.apb t R) = R := by
    convert! ewD P E.flow.base E.apb htime R using 1
  have hnorm : ‖y‖ ≤ bea P E.flow.base E.apb t R :=
    (aRr (E.flow.metric t)).le_iff_le.mp (yQ.symm ▸ hy)
  have hh := hB t ht
  change |bea P E.flow.base E.apb t R| ≤ B at hh
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hnorm.trans (le_abs_self _)).trans (hh.trans (by linarith only [le_abs_self B]))
theorem xae
    {g₀ : k5} (E : agj g₀)
    {theta : ℝ} (lX : theta ∈ Ico 0 E.flow.base.lifetime)
    {K : Set cZ} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc 0 theta, ∀ y ∈ K,
      B⁻¹ ≤ (E.flow.connection t).aF y ∧
      (E.flow.connection t).aF y ≤ B ∧
      aje (E.flow.metric t) (E.flow.connection t) y <
        B * (E.flow.connection t).aF y ^ (3 / 2 : ℝ) ∧
      |(E.flow.connection t).laplacian (E.flow.connection t).aF y +
        2 * (E.flow.connection t).z6 y| <
          B * (E.flow.connection t).aF y ^ 2 := by
  let S : Set (ℝ × cZ) := Icc 0 theta ×ˢ K
  let R := fun p : ℝ × cZ => (E.flow.connection p.1).aF p.2
  have hsub : S ⊆ Ico 0 E.flow.base.lifetime ×ˢ univ :=
    fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans_lt lX.2⟩, mem_univ _⟩
  have hpos (p : ℝ × cZ) (hp : p ∈ S) : 0 < R p :=
    E.ahx (hsub hp).1 p.2
  have hR : ContinuousOn R S :=
    E.flow.base.flow.bAa.continuousOn.mono hsub
  have hi : ContinuousOn (fun p => (R p)⁻¹) S :=
    hR.inv₀ (fun p hp => (hpos p hp).ne')
  have hg : ContinuousOn (fun p : ℝ × cZ =>
      aje (E.flow.metric p.1) (E.flow.connection p.1) p.2 /
        R p ^ (3 / 2 : ℝ)) S :=
    ((w8t E.flow.base.flow).mono hsub).div
      (hR.rpow_const (fun p hp => Or.inl (hpos p hp).ne'))
      (fun p hp => (Real.rpow_pos_of_pos (hpos p hp) _).ne')
  have he : ContinuousOn (fun p : ℝ × cZ =>
      |(E.flow.connection p.1).laplacian (E.flow.connection p.1).aF p.2 +
        2 * (E.flow.connection p.1).z6 p.2| / R p ^ 2) S :=
    ((w8u E.flow.base.flow).mono hsub).abs.div
      (hR.pow 2) (fun p hp => pow_ne_zero _ (hpos p hp).ne')
  have hS : IsCompact S := isCompact_Icc.prod hK
  obtain ⟨Br, hBr⟩ := hS.exists_bound_of_continuousOn hR
  obtain ⟨Bi, hBi⟩ := hS.exists_bound_of_continuousOn hi
  obtain ⟨Bg, hBg⟩ := hS.exists_bound_of_continuousOn hg
  obtain ⟨Be, hBe⟩ := hS.exists_bound_of_continuousOn he
  let B := |Br| + |Bi| + |Bg| + |Be| + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  have xc3 : Br < B := by
    dsimp only [B]
    linarith only [le_abs_self Br, abs_nonneg Bi, abs_nonneg Bg, abs_nonneg Be]
  have xc4 : Bi < B := by
    dsimp only [B]
    linarith only [le_abs_self Bi, abs_nonneg Br, abs_nonneg Bg, abs_nonneg Be]
  have xc5 : Bg < B := by
    dsimp only [B]
    linarith only [le_abs_self Bg, abs_nonneg Br, abs_nonneg Bi, abs_nonneg Be]
  have xc6 : Be < B := by
    dsimp only [B]
    linarith only [le_abs_self Be, abs_nonneg Br, abs_nonneg Bi, abs_nonneg Bg]
  refine ⟨B, hB, ?_⟩
  intro t ht y hy
  have hp : (t, y) ∈ S := ⟨ht, hy⟩
  have hRp : 0 < R (t, y) := hpos _ hp
  have hiB : (R (t, y))⁻¹ ≤ B :=
    (le_abs_self _).trans ((hBi (t, y) hp).trans xc4.le)
  have jG : B⁻¹ ≤ R (t, y) := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hRp) hiB
  refine ⟨jG, (le_abs_self _).trans ((hBr (t, y) hp).trans xc3.le), ?_, ?_⟩
  · apply (div_lt_iff₀ (Real.rpow_pos_of_pos hRp (3 / 2 : ℝ))).mp
    exact (le_abs_self _).trans ((hBg (t, y) hp)) |>.trans_lt xc5
  · apply (div_lt_iff₀ (sq_pos_of_pos hRp)).mp
    exact (le_abs_self _).trans ((hBe (t, y) hp)) |>.trans_lt xc6
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
local notation "V" => cZ
theorem xcI
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta : ℝ}
    (lX : theta ∈ Ico 0 E.flow.base.lifetime)
    {K : Set V} (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 theta, ∀ s ≥ R,
      bea P E.flow.base E.apb t s •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∉ K := by
  let F (p : ℝ × V) := acJ (E.flow.metric p.1) ‖p.2‖
  have hF : ContinuousOn F (Icc 0 theta ×ˢ K) :=
    (lRx E.flow.base lX.1 lX.2).comp
      (continuousOn_fst.prodMk continuousOn_snd.norm)
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hF
  refine ⟨max 1 (C + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t ht s hs lU
  have agR : 0 < s := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans_le hs
  have htG : t ∈ Ico 0 E.flow.base.lifetime := ⟨ht.1, ht.2.trans_lt lX.2⟩
  have hr := itE P E.flow.base E.apb htG agR
  have hnorm : ‖bea P E.flow.base E.apb t s •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ =
        bea P E.flow.base E.apb t s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    simp
  have h := hC (t, bea P E.flow.base E.apb t s •
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ⟨ht, lU⟩
  change |acJ (E.flow.metric t) ‖_‖| ≤ C at h
  have yQ : acJ (E.flow.metric t)
      (bea P E.flow.base E.apb t s) = s := by
    convert! ewD P E.flow.base E.apb htG s using 1
  rw [hnorm, yQ, abs_of_pos agR] at h
  have abo := (le_max_right 1 (C + 1)).trans hs
  linarith only [h, abo]
theorem pzV
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta eta : ℝ}
    (lX : theta ∈ Ico 0 E.flow.base.lifetime) (jh : 0 < eta) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 theta, ∀ s ≥ R,
      |(1 - t) * (E.flow.connection t).aF
        (bea P E.flow.base E.apb t s •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) - 1| < eta := by
  obtain ⟨K, hK, hscalar⟩ := xaU E lX jh
  obtain ⟨R, hR, alQ⟩ := xcI P E lX hK
  exact ⟨R, hR, fun t ht s hs => hscalar _ (alQ t ht s hs) t ht⟩
theorem lSE
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta : ℝ}
    (lX : theta ∈ Ico 0 E.flow.base.lifetime)
    (t s : ℕ → ℝ) (ht : ∀ k, t k ∈ Icc 0 theta)
    {t₀ : ℝ} (ht₀ : t₀ < 1) (bOp : Tendsto t atTop (𝓝 t₀))
    (btU : Tendsto s atTop atTop) :
    Tendsto (fun k => (E.flow.connection (t k)).aF
      (bea P E.flow.base E.apb (t k) (s k) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) atTop (𝓝 (1 / (1 - t₀))) := by
  let S k := (E.flow.connection (t k)).aF
    (bea P E.flow.base E.apb (t k) (s k) •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have aC5 : Tendsto (fun k => (1 - t k) * S k) atTop (𝓝 1) := by
    apply Metric.tendsto_atTop.mpr
    intro eta jh
    obtain ⟨R, _hR, adh⟩ := pzV P E lX jh
    obtain ⟨n, hn⟩ := eventually_atTop.mp (btU.eventually_ge_atTop R)
    exact ⟨n, fun k hk => by
      simpa only [Real.dist_eq, S] using adh (t k) (ht k) (s k) (hn k hk)⟩
  have hdiv := aC5.div ((tendsto_const_nhds (x := (1 : ℝ))).sub bOp)
    (sub_pos.mpr ht₀).ne'
  apply hdiv.congr'
  apply Eventually.of_forall
  intro k
  have djw : t k < 1 := (ht k).2.trans_lt (E.aNY ▸ lX.2)
  exact mul_div_cancel_left₀ (S k) (sub_pos.mpr djw).ne'
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem w8U
    (g : ℕ → RiemannianMetric 3 cZ)
    (nY : ∀ k, ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        (g k).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (g k).inner x u v)
    (hcomplete : ∀ k, mC (g k)) (a b : ℕ → ℝ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hb : Tendsto b atTop (𝓝 1))
    (nQ : ∀ (idx : ℕ → ℕ), Tendsto idx atTop atTop →
      ∀ (s : ℕ → ℝ), (∀ k, s k ∈ Icc (-epsilon⁻¹) epsilon⁻¹) → ∀ m : ℕ,
        Tendsto (fun k => iteratedDeriv m
          (fun r => avv (g (idx k)) (nY (idx k))
            (hcomplete (idx k)) r ^ 2) (a (idx k) + b (idx k) * s k))
          atTop (𝓝 (if m = 0 then 2 else 0))) :
    ∀ᶠ k in atTop, acF epsilon 0
      (bDn
        (fun u => avv (g k) (nY k) (hcomplete k)
          (a k + b k * u) ^ 2) (b k)) := by
  let B (k : ℕ) := bDn
    (fun u => avv (g k) (nY k) (hcomplete k)
      (a k + b k * u) ^ 2) (b k)
  let K : Set e8 := univ ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hseq : ∀ (idx : ℕ → ℕ), Tendsto idx atTop atTop →
      ∀ (z : ℕ → e8), (∀ k, z k ∈ K) →
      ∀ z₀ ∈ K, Tendsto z atTop (𝓝 z₀) →
        Tendsto (fun k => ah1 0 (B (idx k))
          ⌊epsilon⁻¹⌋₊ (z k)) atTop (𝓝 0) := by
    intro idx hidx z hz z₀ _hz₀ hlim
    exact xaA
      (fun k => g (idx k)) (fun k => nY (idx k)) (fun k => hcomplete (idx k))
      (a ∘ idx) (b ∘ idx) (fun k => (z k).2) z₀.2 (fun k => (z k).1)
      ⌊epsilon⁻¹⌋₊ (hb.comp hidx) (continuous_snd.tendsto z₀ |>.comp hlim)
      (nQ idx hidx (fun k => (z k).2) (fun k => (hz k).2))
  obtain ⟨n, hn⟩ := aiF.gGw
    (F := fun k z => ah1 0 (B k) ⌊epsilon⁻¹⌋₊ z)
    (G := fun _ => 0) hK continuousOn_const hseq
    (by positivity : 0 < epsilon ^ 2 / 2)
  filter_upwards [eventually_ge_atTop n] with k hk
  refine ⟨?_, epsilon ^ 2 / 2, by nlinarith only [sq_pos_of_pos hepsilon], ?_⟩
  · intro q i j p _hp
    apply (lSF (b k) q ?_ i j).contDiffWithinAt
    exact (((cbY (g k) (nY k) (hcomplete k)).pow 2).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt
  · intro z hz
    have h := hn k hk z ⟨mem_univ _, ⟨hz.1.le, hz.2.le⟩⟩
    rw [sub_zero] at h
    exact le_of_lt ((le_abs_self _).trans_lt h)
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
open Uniqueness
local notation "V" => cZ
noncomputable def xaq
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (coordinate : V → L.limit.rS.carrier) (k m : ℕ) : V → ℝ :=
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
  let G : RiemannianMetric 3 V := M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
  let alH := b6S
    (E.apb (t (L.subsequence k)) (ht _)) Q hQ
  let hc := cCc (E.flow.metric (t (L.subsequence k)))
    (E.complete (t (L.subsequence k)) (ht _)) Q hQ
  let f : V → V := fun y => ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ (coordinate y)).val
  fmx G alH hc f m
theorem xar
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
      (g : RiemannianMetric 3 V)
      (_hg : g.jd = (L.limit.flow.metric 0).c7 coordinate)
      (Ω : Set V) (_hΩ : IsOpen Ω) (_hcompact : IsCompact (closure Ω)),
      ∀ (m r : ℕ) (K : Set V), IsCompact K → K ⊆ Ω →
        ∀ (idx : ℕ → ℕ), Tendsto idx atTop atTop →
        ∀ (p : ℕ → V), (∀ k, p k ∈ K) →
          Tendsto (fun k => iteratedFDeriv ℝ r
            (xaq P E t x ht hR L
              coordinate (idx k) m) (p k)) atTop (𝓝 0) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro coordinate hc hi g hg Ω hΩ hcompact
  have hshape := w8h
    P E t x ht hR hd L coordinate hc hi g hg Ω hΩ hcompact
  intro m r K hK hKΩ idx hidx p hp
  let Q k := (afJ P E t x ht hR).scale (L.subsequence (idx k))
  have hQ k : 0 < Q k :=
    (afJ P E t x ht hR).aez (L.subsequence (idx k))
  let G (k : ℕ) : RiemannianMetric 3 V :=
    M13.ado (E.flow.metric (t (L.subsequence (idx k)))) (Q k) (hQ k)
  have alH k := b6S
    (E.apb (t (L.subsequence (idx k))) (ht _)) (Q k) (hQ k)
  have hcomplete k := cCc
    (E.flow.metric (t (L.subsequence (idx k))))
    (E.complete (t (L.subsequence (idx k))) (ht _)) (Q k) (hQ k)
  let f (k : ℕ) (y : V) := ((L.embedding (idx k)).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 (idx k)).le, le_rfl⟩ (coordinate y)).val
  have hdomain : ∀ᶠ k in atTop, ∀ᶠ y in 𝓝 (p k),
      ContDiffAt ℝ ∞ (f k) y ∧ (fderiv ℝ (f k) y).IsInvertible ∧ f k y ≠ 0 := by
    filter_upwards [hidx.eventually (it5
      P E t x ht hR hd L coordinate hc hi K hK)] with k hk
    have h := (hk (p k) (hp k)).1
    simpa only [contMDiffAt_iff_contDiffAt, mfderiv_eq_fderiv] using h
  have aaL (n : ℕ) : akd n
      (fun k => pullback ℝ (f k) (azz (G k))) p := by
    intro j _hj
    obtain ⟨C, hC⟩ := pAb P E t x ht hR hd L
      coordinate hc hi g hg K hK j
    have hb : IsBoundedUnder (· ≤ ·) atTop
        (fun k => ‖iteratedFDeriv ℝ j (pullback ℝ (f k) (azz (G k))) (p k)‖) := by
      refine ⟨C, ?_⟩
      change ∀ᶠ k in atTop,
        ‖iteratedFDeriv ℝ j (pullback ℝ (f k) (azz (G k))) (p k)‖ ≤ C
      filter_upwards [hidx.eventually hC] with k hk
      exact hk (p k) (hp k)
    obtain ⟨B, hB⟩ := hb.bddAbove_range
    exact ⟨B, fun k => hB (mem_range_self k)⟩
  have hzero (n : ℕ) : Tendsto (fun k => iteratedFDeriv ℝ n
      (fun y => aCS (G k) ‖f k y‖ / arC (G k) ‖f k y‖)
        (p k)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro epsilon hepsilon
    filter_upwards [hidx.eventually (Metric.tendstoUniformlyOn_iff.mp
      (hshape n K hK hKΩ) epsilon hepsilon)] with k hk
    have h := hk (p k) (hp k)
    change dist 0 (iteratedFDeriv ℝ n
      (fun y => aCS (G k) ‖f k y‖ / arC (G k) ‖f k y‖)
        (p k)) < epsilon at h
    simpa only [dist_comm] using h
  exact w8Y G alH hcomplete f p hdomain aaL hzero m r
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
noncomputable section
open Uniqueness
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "B" => V →L[ℝ] V →L[ℝ] ℝ
local instance afdn : NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
local instance afdo : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance afdp : NormedAddCommGroup B := inferInstance
local instance afdq : NormedSpace ℝ B := inferInstance
theorem xa4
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
      (g : RiemannianMetric 3 V) (D : aO g)
      (_hg : g.jd = (L.limit.flow.metric 0).c7 coordinate)
      (sigma : ℕ → ℕ) (_hsigma : Tendsto sigma atTop atTop)
      (p : V) (Z : V → V) (_hZ : ContDiffAt ℝ ∞ Z p),
      (∀ m ≤ 1, Tendsto (fun k => iteratedFDeriv ℝ m
        (lS7 P E t x ht hR L coordinate (sigma k)) p) atTop
          (𝓝 (iteratedFDeriv ℝ m Z p))) →
      g.inner p (Z p) (Z p) = 1 ∧ ∀ w : V, D.connection Z p w = 0 := by
  classical
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T3Space L.limit.rS.carrier := L.limit.carrier.t3Space
  have : ConnectedSpace L.limit.rS.carrier := L.limit.connectedSpace
  intro coordinate hc hi g D hg sigma oO p Z hZ nQ
  have hdomain := oO.eventually
    (it5 P E t x ht hR hd L
      coordinate hc hi {p} isCompact_singleton)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdomain
  let mu (k : ℕ) := k + N
  have hmu : StrictMono mu := fun i j hij => Nat.add_lt_add_right hij N
  let idx := sigma ∘ mu
  have hidx : Tendsto idx atTop atTop := oO.comp hmu.tendsto_atTop
  let Q k := (afJ P E t x ht hR).scale (L.subsequence (idx k))
  have hQ k : 0 < Q k := (afJ P E t x ht hR).aez (L.subsequence (idx k))
  let G (k : ℕ) : RiemannianMetric 3 V :=
    M13.ado (E.flow.metric (t (L.subsequence (idx k)))) (Q k) (hQ k)
  let DG (k : ℕ) : aO (G k) :=
    M13.aol (E.flow.connection (t (L.subsequence (idx k)))) (Q k) (hQ k)
  let f (k : ℕ) (z : V) := ((L.embedding (idx k)).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 (idx k)).le, le_rfl⟩ (coordinate z)).val
  let bA0 k := pullback ℝ (f k) (azz (G k))
  have adX (k : ℕ) : ∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (f k) y ∧
      (mfderiv (𝓡 3) (𝓡 3) (f k) y).IsInvertible ∧ f k y ≠ 0 :=
    (hN (mu k) (Nat.le_add_left N k) p (mem_singleton _)).1
  have hreal (k : ℕ) : ∃ gd : Σ g' : RiemannianMetric 3 V, aO g',
      gd.1.jd =ᶠ[𝓝 p] (G k).c7 (f k) := by
    obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp (adX k)
    obtain ⟨gk, Dk, hcoeff, _⟩ := gGJ
      (G k) (DG k) (f k) hU hpU
      (fun y hy => (hUsub hy).1) (fun y hy => (hUsub hy).2.1)
    exact ⟨⟨gk, Dk⟩, hcoeff⟩
  choose gd hgd using hreal
  have d7 (k : ℕ) : ∀ᶠ y in 𝓝 p, ∀ u v : V,
      (gd k).1.inner y u v = (G k).inner (f k y)
        (mfderiv (𝓡 3) (𝓡 3) (f k) y u) (mfderiv (𝓡 3) (𝓡 3) (f k) y v) := by
    filter_upwards [hgd k] with y hy u v
    exact congrArg (fun b : B => b u v) hy
  have xa5 (r : ℕ) : Tendsto (fun k => iteratedFDeriv ℝ r (gd k).1.jd p)
      atTop (𝓝 (iteratedFDeriv ℝ r g.jd p)) :=
    pAk P E t x ht hR L coordinate hc
      (fun _ => p) p tendsto_const_nhds idx hidx (fun k => (gd k).1) g
      (Eventually.of_forall hgd) (Eventually.of_forall fun y => congrFun hg y) r
  have nY (k : ℕ) : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : V, (G k).inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (G k).inner x u v :=
    b6S (E.apb (t (L.subsequence (idx k)))
      (ht _)) _ _
  let lS8 : RiemannianMetric 3 L.limit.rS.carrier := L.limit.flow.metric 0
  let R := (lS8.edist L.limit.base (coordinate p)).toReal + 1
  have a5s : coordinate p ∈ lS8.ball L.limit.base R :=
    (ENNReal.lt_ofReal_iff_toReal_lt (lS8.edist_ne_top _ _)).mpr
      (lt_add_of_pos_right _ zero_lt_one)
  have hbound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ w : V,
      (G k).inner (f k p) ((DG k).connection (azz (G k)) (f k p) w)
        ((DG k).connection (azz (G k)) (f k p) w) ≤
          ε ^ 2 * (G k).inner (f k p) w w := by
    have hh := hidx.eventually
      (pAl P E t x ht hR hd L R ε hε)
    filter_upwards [hh] with k hk
    exact (hk (coordinate p) a5s).2.2
  have hs (k : ℕ) : ContDiffAt ℝ ∞ (bA0 k) p := by
    have hf := contMDiffAt_iff_contDiffAt.mp (adX k).self_of_nhds.1
    have hi' : (fderiv ℝ (f k) p).IsInvertible := by
      simpa only [mfderiv_eq_fderiv] using (adX k).self_of_nhds.2.1
    exact gGI _ hf hi' (adX k).self_of_nhds.2.2
  have alI (k : ℕ) (ε : ℝ)
      (hb : ∀ w : V, (G k).inner (f k p)
        ((DG k).connection (azz (G k)) (f k p) w)
        ((DG k).connection (azz (G k)) (f k p) w) ≤
          ε ^ 2 * (G k).inner (f k p) w w) :
      (gd k).1.inner p (bA0 k p) (bA0 k p) = 1 ∧ ∀ w : V,
        (gd k).1.inner p ((gd k).2.connection (bA0 k) p w)
          ((gd k).2.connection (bA0 k) p w) ≤ ε ^ 2 * (gd k).1.inner p w w := by
    have hh := xa6 (gd k).2 (DG k) (nY k)
      (adX k).self_of_nhds.1 ((adX k).mono fun _ hy => hy.2.1)
      (d7 k) (adX k).self_of_nhds.2.2 ε hb
    simpa only [bA0, mpullback_eq_pullback] using! hh.2
  exact w9j (fun k => (gd k).2) D
    (fun _ => p) p hZ hs (fun r _ => xa5 r)
    (fun r hr => (nQ r hr).comp hmu.tendsto_atTop)
    ((hbound 1 zero_lt_one).mono fun k hk => (alI k 1 hk).1)
    (fun ε hε => (hbound ε hε).mono fun k hk => (alI k ε hk).2)
end
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
local notation "V" => cZ
private theorem xd8 (Q : ℝ) (hQ : 0 < Q) :
    Q ^ (-1 / 2 : ℝ) = (Real.sqrt Q)⁻¹ := by
  rw [neg_div, Real.rpow_neg hQ.le, ← Real.sqrt_eq_rpow]
private theorem xd9 (Q : ℝ) (hQ : 0 < Q) :
    (Q ^ (-1 / 2 : ℝ)) ^ 3 = Q ^ (-3 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  norm_num
private theorem xea (Q : ℝ) (hQ : 0 < Q) :
    Q ^ (3 / 2 : ℝ) = Q * Real.sqrt Q := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hQ, Real.rpow_one, ← Real.sqrt_eq_rpow]
theorem xeb {m M L : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hL : 0 < L) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀,
      ∀ (g : RiemannianMetric 3 V) (D : aO g) (Q R : ℝ),
        0 < Q → 0 < R → R ≤ L / Real.sqrt Q →
        (∀ y ∈ g.ball 0 R,
          m * Q ≤ D.aF y ∧ D.aF y ≤ M * Q ∧
          aje g D y ≤ M * (Q * Real.sqrt Q) ∧
          |D.laplacian D.aF y + 2 * D.z6 y| ≤ M * Q ^ 2) →
        (∀ y ∈ g.ball 0 R, ∀ z ∈ g.ball 0 R,
          D.aF z < C * D.aF y) ∧
        2 * R ≤ C * aem g D (g.ball 0 R) ^ (-1 / 2 : ℝ) ∧
        R ^ 3 * (Real.pi * 4 / 3) <
          C * aem g D (g.ball 0 R) ^ (-3 / 2 : ℝ) ∧
        (∀ y ∈ g.ball 0 R,
          aje g D y < C * D.aF y ^ (3 / 2 : ℝ)) ∧
        (∀ y ∈ g.ball 0 R,
          |D.laplacian D.aF y + 2 * D.z6 y| <
            C * D.aF y ^ 2) := by
  let d := M ^ (-1 / 2 : ℝ)
  let v := M ^ (-3 / 2 : ℝ)
  let p := m ^ (3 / 2 : ℝ)
  let W := L ^ 3 * (Real.pi * 4 / 3)
  have hd : 0 < d := Real.rpow_pos_of_pos hM _
  have hv : 0 < v := Real.rpow_pos_of_pos hM _
  have hp : 0 < p := Real.rpow_pos_of_pos hm _
  have hW : 0 < W := by dsimp only [W]; positivity
  let Cr := M / m
  let Cd := 2 * L / d
  let Cv := W / v
  let Cg := M / p
  let Ce := M / m ^ 2
  have hCr : 0 < Cr := div_pos hM hm
  have hCd : 0 < Cd := div_pos (mul_pos (by norm_num) hL) hd
  have hCv : 0 < Cv := div_pos hW hv
  have hCg : 0 < Cg := div_pos hM hp
  have hCe : 0 < Ce := div_pos hM (sq_pos_of_pos hm)
  let C₀ := Cr + Cd + Cv + Cg + Ce + 1
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, hC₀, ?_⟩
  intro C hCC g D Q R hQ hR aao hbounds
  have hC : 0 < C := hC₀.trans_le hCC
  have hrC : Cr < C := by
    dsimp only [C₀] at hCC
    linarith only [hCC, hCd, hCv, hCg, hCe]
  have hdC : Cd < C := by
    dsimp only [C₀] at hCC
    linarith only [hCC, hCr, hCv, hCg, hCe]
  have hvC : Cv < C := by
    dsimp only [C₀] at hCC
    linarith only [hCC, hCr, hCd, hCg, hCe]
  have hgC : Cg < C := by
    dsimp only [C₀] at hCC
    linarith only [hCC, hCr, hCd, hCv, hCe]
  have heC : Ce < C := by
    dsimp only [C₀] at hCC
    linarith only [hCC, hCr, hCd, hCv, hCg]
  have xec : M < C * m := (div_lt_iff₀ hm).mp hrC
  have xed : 2 * L < C * d := (div_lt_iff₀ hd).mp hdC
  have xee : W < C * v := (div_lt_iff₀ hv).mp hvC
  have xef : M < C * p := (div_lt_iff₀ hp).mp hgC
  have xeg : M < C * m ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hm)).mp heC
  have hzero : (0 : V) ∈ g.ball 0 R := by
    change g.edist 0 0 < ENNReal.ofReal R
    rw [show g.edist 0 0 = 0 from @edist_self V g.toEMetricSpace.toPseudoEMetricSpace 0]
    exact ENNReal.ofReal_pos.mpr hR
  let S := aem g D (g.ball 0 R)
  have hbounded : BddAbove (range fun z : g.ball 0 R => D.aF z.1) := by
    refine ⟨M * Q, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (hbounds z z.property).2.1
  have aAO : 0 < S := (mul_pos hm hQ).trans_le
    ((hbounds 0 hzero).1.trans (le_csSup hbounded ⟨⟨0, hzero⟩, rfl⟩))
  have jRP : S ≤ M * Q := by
    change sSup (range fun z : g.ball 0 R => D.aF z.1) ≤ M * Q
    apply csSup_le (s := range fun z : g.ball 0 R => D.aF z.1)
      ⟨D.aF 0, ⟨⟨0, hzero⟩, rfl⟩⟩
    rintro _ ⟨z, rfl⟩
    exact (hbounds z z.property).2.1
  let u := Q ^ (-1 / 2 : ℝ)
  let w := Q ^ (-3 / 2 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos hQ _
  have hw : 0 < w := Real.rpow_pos_of_pos hQ _
  have hRu : R ≤ L * u := by
    simpa only [u, xd8 Q hQ, div_eq_mul_inv] using aao
  have hu3 : u ^ 3 = w := xd9 Q hQ
  have hdS : d * u ≤ S ^ (-1 / 2 : ℝ) := by
    dsimp only [d, u]
    rw [← Real.mul_rpow hM.le hQ.le]
    exact Real.rpow_le_rpow_of_nonpos aAO jRP (by norm_num)
  have hvS : v * w ≤ S ^ (-3 / 2 : ℝ) := by
    dsimp only [v, w]
    rw [← Real.mul_rpow hM.le hQ.le]
    exact Real.rpow_le_rpow_of_nonpos aAO jRP (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy z hz
    calc
      D.aF z ≤ M * Q := (hbounds z hz).2.1
      _ < (C * m) * Q := mul_lt_mul_of_pos_right xec hQ
      _ = C * (m * Q) := mul_assoc _ _ _
      _ ≤ C * D.aF y := mul_le_mul_of_nonneg_left (hbounds y hy).1 hC.le
  · change 2 * R ≤ C * S ^ (-1 / 2 : ℝ)
    calc
      2 * R ≤ 2 * (L * u) := mul_le_mul_of_nonneg_left hRu (by norm_num)
      _ = (2 * L) * u := (mul_assoc _ _ _).symm
      _ ≤ (C * d) * u := (mul_lt_mul_of_pos_right xed hu).le
      _ = C * (d * u) := mul_assoc _ _ _
      _ ≤ C * S ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hdS hC.le
  · change R ^ 3 * (Real.pi * 4 / 3) < C * S ^ (-3 / 2 : ℝ)
    have hvol : R ^ 3 * (Real.pi * 4 / 3) ≤ W * w := by
      calc
        R ^ 3 * (Real.pi * 4 / 3) ≤ (L * u) ^ 3 * (Real.pi * 4 / 3) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRu 3) (by positivity)
        _ = W * w := by rw [mul_pow, hu3]; dsimp only [W]; ring
    exact hvol.trans_lt ((mul_lt_mul_of_pos_right xee hw).trans_le (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hvS hC.le))
  · intro y hy
    have jg : 0 < Q * Real.sqrt Q := mul_pos hQ (Real.sqrt_pos.mpr hQ)
    have hfloor : p * (Q * Real.sqrt Q) ≤ D.aF y ^ (3 / 2 : ℝ) := by
      have hh := Real.rpow_le_rpow (mul_pos hm hQ).le (hbounds y hy).1
        (show (0 : ℝ) ≤ 3 / 2 by norm_num)
      simpa only [Real.mul_rpow hm.le hQ.le, xea Q hQ, p] using hh
    calc
      aje g D y ≤ M * (Q * Real.sqrt Q) := (hbounds y hy).2.2.1
      _ < (C * p) * (Q * Real.sqrt Q) := mul_lt_mul_of_pos_right xef jg
      _ = C * (p * (Q * Real.sqrt Q)) := mul_assoc _ _ _
      _ ≤ C * D.aF y ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hfloor hC.le
  · intro y hy
    have hfloor : m ^ 2 * Q ^ 2 ≤ D.aF y ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (mul_pos hm hQ).le (hbounds y hy).1 2
    calc
      |D.laplacian D.aF y + 2 * D.z6 y| ≤ M * Q ^ 2 :=
        (hbounds y hy).2.2.2
      _ < (C * m ^ 2) * Q ^ 2 :=
        mul_lt_mul_of_pos_right xeg (sq_pos_of_pos hQ)
      _ = C * (m ^ 2 * Q ^ 2) := mul_assoc _ _ _
      _ ≤ C * D.aF y ^ 2 := mul_le_mul_of_nonneg_left hfloor hC.le
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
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
noncomputable def aQE (t s : ℝ) : ℝ :=
  arC (G.flow.metric t) (bea P G nY t s)
noncomputable def fmj (t s : ℝ) : ℝ :=
  if ht : t ∈ Ico 0 G.lifetime then
    cJO (G.flow.metric t) (nY t ht) (G.complete P ht) s
  else 0
theorem bXP {t : ℝ} (ht : t ∈ Ico 0 G.lifetime) :
    aQE P G nY t =
      avv (G.flow.metric t) (nY t ht) (G.complete P ht) := by
  funext s
  rw [aQE, fmk P G nY ht]
  rfl
theorem lRt {t : ℝ} (ht : t ∈ Ico 0 G.lifetime) :
    fmj P G nY t =
      cJO (G.flow.metric t) (nY t ht) (G.complete P ht) := by
  funext s
  simp only [fmj, dif_pos ht]
theorem w47 {p : ℝ × ℝ} (hp : p.1 ∈ Ioo 0 G.lifetime) :
    ContDiffAt ℝ ∞ (Function.uncurry (aQE P G nY)) p := by
  have hn : Ico 0 G.lifetime ×ˢ (univ : Set ℝ) ∈
      𝓝 (p.1, bea P G nY p.1 p.2) :=
    prod_mem_nhds (Ico_mem_nhds hp.1 hp.2) univ_mem
  have hA := (jQ9 G).contDiffAt hn
  exact hA.comp p (contDiffAt_fst.prodMk (pxU P G nY hp))
theorem w4U :
    ContDiffOn ℝ ∞ (Function.uncurry (aQE P G nY))
      (Ioo 0 G.lifetime ×ˢ univ) :=
  fun _ hp => (w47 P G nY hp.1).contDiffWithinAt
theorem px5 {t s : ℝ} (ht : t ∈ Ico 0 G.lifetime)
    (hs : 0 < s) : HasDerivAt (aQE P G nY t)
      (aCS (G.flow.metric t) (bea P G nY t s)) s := by
  rw [bXP P G nY ht, fmk P G nY ht]
  exact eUp (G.flow.metric t) (nY t ht)
    (G.complete P ht) hs
theorem px6 {t s : ℝ} (ht : t ∈ Ico 0 G.lifetime)
    (hs : 0 < s) : HasDerivAt (deriv (aQE P G nY t))
      (bGi (G.flow.metric t) (bea P G nY t s)) s := by
  rw [bXP P G nY ht, fmk P G nY ht]
  exact fWe (G.flow.metric t) (nY t ht)
    (G.complete P ht) hs
theorem w4T {t s : ℝ}
    (ht : t ∈ Ioo 0 G.lifetime) (hs : 0 < s) :
    HasDerivAt (fun a => aQE P G nY a s)
      (deriv (deriv (aQE P G nY t)) s +
        (deriv (aQE P G nY t) s ^ 2 - 1) /
          aQE P G nY t s -
        fmj P G nY t s * deriv (aQE P G nY t) s) t := by
  have htG : t ∈ Ico 0 G.lifetime := ⟨ht.1.le, ht.2⟩
  let q (a : ℝ) := bea P G nY a s
  let r := q t
  let A (z : ℝ × ℝ) := arC (G.flow.metric z.1) z.2
  let L := fderiv ℝ A (t, r)
  let v := fmj P G nY t s
  let b := aUO (G.flow.metric t) r
  let p := aCS (G.flow.metric t) r
  let k := bGi (G.flow.metric t) r
  have hr : 0 < r := itE P G nY htG hs
  have hA : HasFDerivAt A L (t, r) :=
    (((jQ9 G).contDiffAt
      (prod_mem_nhds (Ico_mem_nhds ht.1 ht.2) univ_mem)).differentiableAt
        (by simp)).hasFDerivAt
  have htime : L (1, 0) = k + (p ^ 2 - 1) / A (t, r) := by
    have hleft := hA.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))
    have hright := (w4j G htG
      (nY t htG) hr).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
    exact hleft.unique hright
  have oD : L (0, 1) = b * p := by
    have hleft := hA.comp_hasDerivAt r
      ((hasDerivAt_const r t).prodMk (hasDerivAt_id r))
    exact hleft.unique (ewC (G.flow.metric t) hr)
  have hq : HasDerivAt q (-v / b) t := by
    simpa only [v, lRt P G nY htG] using
      w3t P G nY ht hs
  have hchain : HasDerivAt (fun a => aQE P G nY a s)
      (L (1, -v / b)) t := by
    have hh := hA.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hq)
    simpa only [Function.comp_def, id_eq, A, q, aQE] using hh
  have hlin : L (1, -v / b) = k + (p ^ 2 - 1) / A (t, r) - v * p := by
    rw [show (1, -v / b) = (1, 0) + (-v / b) • ((0, 1) : ℝ × ℝ) by
      ext <;> simp]
    rw [map_add, map_smul, smul_eq_mul, htime, oD]
    have hb : b ≠ 0 := (cTf (G.flow.metric t) r).ne'
    field_simp [hb]
    ring
  rw [hlin] at hchain
  rw [(px5 P G nY htG hs).deriv,
    (px6 P G nY htG hs).deriv]
  exact hchain
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "L1" => afI (Fin 2)
local notation "L2" => afI (Fin 1)
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "X1" => lY (Fin 1) (Fin 2) L1
local notation "X2" => lY (Fin 2) (Fin 1) L2
local notation "Y0" => ((Set.singleton c4n)ᶜ : Set X0)
theorem aakz
    (wall :
      (∀ e : Y0 → Qa Y0 V3, b2X e) ∧
      (∀ (U : TopologicalSpace.Opens X1) (charts : Set (Qa U V3)),
        b2X (fun c : charts => (c : Qa U V3))) ∧
      (∀ (U : TopologicalSpace.Opens X2) (charts : Set (Qa U V3)),
        b2X (fun c : charts => (c : Qa U V3))))
    (cWJ : gTu)
    (prime :
      (∀ charts : Set (Qa X0 V3),
        ccO (Fin 0) (Fin 3) L0
          (fun c : charts => (c : Qa X0 V3))) ∧
      (∀ charts : Set (Qa X1 V3),
        ccO (Fin 1) (Fin 2) L1
          (fun c : charts => (c : Qa X1 V3))) ∧
      (∀ charts : Set (Qa X2 V3),
        ccO (Fin 2) (Fin 1) L2
          (fun c : charts => (c : Qa X2 V3)))) :
    bwH V3 ∅ ∧
      (∀ J : Finset (Fin 3), J.card = 1 → bwH V3 J) ∧
      (∀ J : Finset (Fin 3), J.card = 2 → bwH V3 J) := by
  apply abM0 wall cWJ prime
  exact ⟨fun _ d => m9p L0 _ d,
    fun _ d => m9p L1 _ d,
    fun _ d => m9p L2 _ d⟩
end PoincareMT.aY
end
