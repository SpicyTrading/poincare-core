/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PoincareCore.Part472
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
open scoped Topology ContDiff Manifold ENNReal
namespace PoincareMT
theorem uFm
    (N : ajz) {alpha beta : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    {a b A B p r : ℝ} (hab : a < b) (hA : 0 < A) (hB : 0 < B) (hp : p ∈ Ioo a b)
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
    ∃ (eta : ℝ → d6) (T : ℝ),
      0 < T ∧ T ≤ aki N.metric 1 a b / 2 + max A B ∧
      ContDiff ℝ ∞ eta ∧ eta 0 = r9 1 p ∧ eta T = alpha A ∧
      MapsTo eta (Icc 0 T) (closure U) ∧ MapsTo eta (Ioo 0 T) U ∧
      InjOn eta (Icc 0 T) ∧ N.metric.og eta (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, N.metric.inner (eta t) (deriv eta t) (deriv eta t) = 1 := by
  let base : ℝ → d6 := fun t => r9 1 (a + t)
  have hD : 0 < b - a := sub_pos.mpr hab
  have u7 : base = fun t => r9 1 (a + 1 * t) := by
    simp only [base, one_mul]
  have hc0 : base 0 = r9 1 a := by simp only [base, add_zero]
  have hcD : base (b - a) = r9 1 b := by
    simp only [base, add_sub_cancel]
  have aM6 : base 0 = alpha 0 := hc0.trans ha0.symm
  have aO8 : base (b - a) = beta 0 := hcD.trans hb0.symm
  have hci : InjOn base (Icc 0 (b - a)) := by
    intro s hs t ht hst
    have he := cHI p8
      (show a + s ∈ Icc a b from ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (show a + t ∈ Icc a b from ⟨by linarith [ht.1], by linarith [ht.2]⟩) hst
    exact add_left_cancel he
  have h9w (t : ℝ) : ‖base t‖ = 1 := bg7 _
  have hca : ∀ s ∈ Icc 0 (b - a), ∀ t ∈ Icc 0 A,
      base s = alpha t → s = 0 ∧ t = 0 := by
    intro s hs t ht heq
    have ht0 : t = 0 := by
      by_contra hn
      have d63 := a5w t ⟨lt_of_le_of_ne ht.1 (Ne.symm hn), ht.2⟩
      rw [← heq, h9w] at d63
      exact (lt_irrefl (1 : ℝ)) d63
    exact ⟨hci hs ⟨le_rfl, hD.le⟩ (by rw [heq, ht0, aM6]), ht0⟩
  have hcb : ∀ s ∈ Icc 0 (b - a), ∀ t ∈ Icc 0 B,
      base s = beta t → s = b - a ∧ t = 0 := by
    intro s hs t ht heq
    have ht0 : t = 0 := by
      by_contra hn
      have d63 := a6C t ⟨lt_of_le_of_ne ht.1 (Ne.symm hn), ht.2⟩
      rw [← heq, h9w] at d63
      exact (lt_irrefl (1 : ℝ)) d63
    exact ⟨hci hs ⟨hD.le, le_rfl⟩ (by rw [heq, ht0, aO8]), ht0⟩
  have himage : base '' Icc 0 (b - a) = r9 1 '' Icc a b := by
    apply Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      exact ⟨a + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    · rintro z ⟨t, ht, rfl⟩
      refine ⟨t - a, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      simp only [base, add_sub_cancel]
  have hcompact : IsCompact (closure U) :=
    dQc.of_isClosed_subset isClosed_closure hsub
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
  have agL : MapsTo (r9 1) (Icc a b) (closure U) := by
    intro t ht
    apply frontier_subset_closure
    rw [cW]
    exact Or.inl (mem_image_of_mem _ ht)
  obtain ⟨gamma, T, hT, hbound, hc, hg0, hgT, abP, hgi, hlip, _, _, _, hmin⟩ :=
    uDF N hcompact (Ioo_subset_Icc_self hp)
      hA.le hB.le ha hb aUs aXb ha0 hb0 nZ dai dmO agL
  have aIi : 0 < T := by
    apply lt_of_le_of_ne hT
    intro he
    have hn := a5w A ⟨hA, le_rfl⟩
    rw [← hgT, ← he, hg0, bg7] at hn
    exact (lt_irrefl (1 : ℝ)) hn
  obtain ⟨_, hd, _, _⟩ := ldj N a 1 one_ne_zero
  have hderiv (t : ℝ) : deriv base t = deriv (r9 1) (a + t) := by
    simpa only [one_mul, one_smul] using hd t
  have bvA : N.metric.inner (base 0)
      (deriv base 0 : d6) (deriv alpha 0 : d6) = 0 := by
    rw [hc0, hderiv, add_zero]
    exact bCA
  have uFn : N.metric.inner (base (b - a)) (deriv base (b - a) : d6)
      (deriv beta 0 : d6) = 0 := by
    rw [hcD, hderiv, add_sub_cancel]
    exact bCB
  have lU := uFo N ha hb u7
    one_ne_zero hD hA hB
    (show p - a ∈ Ioo 0 (b - a) from ⟨by linarith [hp.1], by linarith [hp.2]⟩)
    hci hai hbi aM6 aO8 nZ hca hcb ao6 bvA uFn
    aVI aVJ aUs aXb a5w a6C
    (hc0.symm ▸ bvC) (hcD.symm ▸ bAj)
    (by simpa only [one_mul, abs_of_pos hD] using p8)
    (by simpa only [one_mul, add_sub_cancel, min_eq_left hab.le,
      max_eq_right hab.le] using tO)
    hU hV hpV hbV hUV hcover hfV (by rw [himage]; exact cW) hsub
    hc hgi (by simpa only [base, add_sub_cancel] using hg0) hgT abP hlip hmin
    hK aqn aeW aed
  obtain ⟨eta, he, heq, bPc, dAK, _, _, _⟩ :=
    uFp N.metric
      hU hcompact aIi hc lU hlip hmin
  refine ⟨eta, T, aIi, hbound, he, (heq ⟨le_rfl, hT⟩).trans hg0,
    (heq ⟨hT, le_rfl⟩).trans hgT, ?_, ?_, ?_, bPc, dAK⟩
  · intro t ht
    rw [heq ht]
    exact abP ht
  · intro t ht
    rw [heq (Ioo_subset_Icc_self ht)]
    exact lU ht
  · intro s hs t ht hst
    apply hgi hs ht
    rwa [← heq hs, ← heq ht]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 2400000 in
theorem vlw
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
    ∀ (L : d9 G.adP) (X : Set G.f9.carrier),
      IsOpen X → X.Nonempty → frontier X = L.lK →
      ∀ (sigma : ℕ → ℕ), StrictMono sigma →
      ∀ (f : ℕ → aZ → ℝ),
        (∀ k, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f k)) →
        (∀ k z, |f k z| < epsilon⁻¹ / 32) →
        (∀ k, (H.aD8 W.iG W.radius W.radius_pos
          W.ac2 G (sigma k)) '' L.lK =
            range (fun z =>
              ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
                (z, f k z))) →
        ¬ IsCompact (closure X) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro L X hX hne cW sigma oO f hf hbound bdH hcompact
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun j => subset_closure.trans (G.bkG j))
  obtain ⟨j, hj⟩ := hcompact.elim_directed_cover G.exhaustion G.ae9
    (by rw [G.aR6]; exact subset_univ _) hmono.directed_le
  let k := sigma j
  let i := W.ac2 (G.subsequence k)
  let T := W.iG i
  have agz : closure X ⊆ G.exhaustion k := hj.trans (hmono (oO.id_le j))
  let F : G.f9.carrier → T.aeb := fun x => (G.embedding k x).val
  have hF : ContinuousOn F (closure X) :=
    (continuous_subtype_val.comp_continuousOn
      (G.aRj k).contMDiffOn.continuousOn).mono agz
  let e : G.exhaustion k → H.aJJ W.iG W.radius i :=
    fun x => G.embedding k x
  have e9A : IsOpen (e '' ((Subtype.val : G.exhaustion k → _) ⁻¹' X)) :=
    (G.bCJ k).isOpenMap _ (hX.preimage continuous_subtype_val)
  have aRc : IsOpen (F '' X) := by
    have hh : IsOpen
        ((Subtype.val : H.aJJ W.iG W.radius i → T.aeb) ''
          (e '' ((Subtype.val : G.exhaustion k → _) ⁻¹' X))) :=
      (H.aJJ W.iG W.radius i).isOpen.isOpenMap_subtype_val _ e9A
    have heq : (Subtype.val : H.aJJ W.iG W.radius i → T.aeb) ''
        (e '' ((Subtype.val : G.exhaustion k → _) ⁻¹' X)) = F '' X := by
      ext x
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z.val, hz, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨G.embedding k y, ⟨⟨y, agz (subset_closure hy)⟩, hy, rfl⟩, rfl⟩
    exact heq ▸ hh
  obtain ⟨phi, a, b, _ha, _ha', _hb, _hb', hzero, _htail⟩ :=
    T.iG.cylinder.etw (U := T.aeb)
      (T.oUM (f j) (hf j) (hbound j))
  let height := amS phi ∘ F
  have afe : ContinuousOn height (closure X) :=
    (cRG phi).comp_continuousOn hF
  have hopen : IsOpen (height '' X) := by
    rw [show height '' X = amS phi '' (F '' X) from
      (image_image (amS phi) F X).symm]
    exact lqi phi _ aRc
  apply Poincare.vdH hX hne afe hopen
    (c := 0) _ hcompact
  intro x hx
  have hxS : x ∈ L.lK := cW ▸ hx
  have bTk : (F x).val ∈ range (fun z : aZ =>
      (T.list.node 0).2.cO (z, f j z)) := by
    rw [← bdH j]
    exact mem_image_of_mem _ hxS
  have hh := (hzero (F x)).mpr bTk
  exact sub_eq_zero.mpr hh
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem xaA
    (g : ℕ → RiemannianMetric 3 cZ)
    (nY : ∀ k, ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        (g k).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (g k).inner x u v)
    (hcomplete : ∀ k, mC (g k)) (a b s : ℕ → ℝ)
    (s₀ : ℝ) (q : ℕ → aZ) (order : ℕ)
    (hb : Tendsto b atTop (𝓝 1)) (hs : Tendsto s atTop (𝓝 s₀))
    (nQ : ∀ m : ℕ, Tendsto (fun k => iteratedDeriv m
      (fun r => avv (g k) (nY k) (hcomplete k) r ^ 2)
        (a k + b k * s k)) atTop (𝓝 (if m = 0 then 2 else 0))) :
    Tendsto (fun k => ah1 0
      (bDn
        (fun u => avv (g k) (nY k) (hcomplete k)
          (a k + b k * u) ^ 2) (b k)) order (q k, s k)) atTop (𝓝 0) := by
  let A k r := avv (g k) (nY k) (hcomplete k) r ^ 2
  let B k u := A k (a k + b k * u)
  have hA (k : ℕ) : ContDiff ℝ ∞ (A k) :=
    (cbY (g k) (nY k) (hcomplete k)).pow 2
  have hB (k : ℕ) : ContDiff ℝ ∞ (B k) :=
    (hA k).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have oA (m k : ℕ) : iteratedDeriv m (B k) (s k) =
      b k ^ m * iteratedDeriv m (A k) (a k + b k * s k) := by
    have hm : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (m : ℕ∞))
    have hc : ContDiff ℝ m (fun u => A k (a k + u)) :=
      ((hA k).comp (contDiff_const.add contDiff_id)).of_le hm
    have h := congrFun (iteratedDeriv_comp_const_mul hc (b k)) (s k)
    rw [iteratedDeriv_comp_const_add] at h
    exact h
  have bfW (m : ℕ) : Tendsto (fun k => iteratedDeriv m (B k) (s k))
      atTop (𝓝 (if m = 0 then 2 else 0)) := by
    simp_rw [oA]
    simpa only [one_pow, one_mul] using (hb.pow m).mul (nQ m)
  have zL (m : ℕ) : Tendsto
      (fun k => iteratedDeriv m (fun u => B k u - 2) (s k)) atTop (𝓝 0) := by
    have hm : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (m : ℕ∞))
    have heq (k : ℕ) : iteratedDeriv m (fun u => B k u - 2) (s k) =
        iteratedDeriv m (B k) (s k) - (if m = 0 then 2 else 0) := by
      rw [iteratedDeriv_fun_sub ((hB k).contDiffAt.of_le hm) contDiffAt_const,
        iteratedDeriv_const]
    simp_rw [heq]
    simpa only [sub_self] using (bfW m).sub_const (if m = 0 then 2 else 0)
  apply pAe B b s s₀ q order hs hb
    (fun k => (hB k).contDiffAt)
  intro m _hm
  have h := ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).continuous.tendsto 0).comp
    (zL m)
  simpa only [iteratedFDeriv_eq_equiv_comp, Function.comp_def, map_zero] using h
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Metric MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.Uniqueness
local notation "V" => cZ
noncomputable def pAa
    (P : aov) {g₀ : k5}
    (E : agj g₀) (t : ℝ)
    (ht : t ∈ Ico 0 E.flow.base.lifetime) (x : V) (q : aZ)
    (a b b' Q Q' epsilon C : ℝ)
    (hb : 0 < b) (hb' : 0 < b') (hQ : 0 < Q) (hQ' : 0 < Q')
    (he : 0 < epsilon) (aSk : epsilon < 1 / 2) (hC : 0 < C)
    (hunit : Q * b ^ 2 = 1) (bHE : Q' * b' ^ 2 = 1)
    (hinner : 0 < a - b * epsilon⁻¹)
    (c8L : 0 < (a - b * epsilon⁻¹) - b' * epsilon⁻¹)
    (oM : b' < 2 * b)
    (hcenter : acJ (E.flow.metric t) ‖x‖ < a - b * epsilon⁻¹)
    (hscalar : (E.flow.connection t).aF
      (a9i (E.flow.metric t) (E.apb t ht)
        (E.complete t ht) (a • q.val)) = Q)
    (bFM : (E.flow.connection t).aF
      (a9i (E.flow.metric t) (E.apb t ht)
        (E.complete t ht) ((a - b * epsilon⁻¹) • q.val)) = Q')
    (j6 : acF epsilon 0 (bDn
      (fun u => Q * avv (E.flow.metric t)
        (E.apb t ht) (E.complete t ht) (a + b * u) ^ 2) 1))
    (fq : acF epsilon 0 (bDn
      (fun u => Q' * avv (E.flow.metric t)
        (E.apb t ht) (E.complete t ht)
          ((a - b * epsilon⁻¹) + b' * u) ^ 2) 1))
    (acH : 6 * avv (E.flow.metric t)
      (E.apb t ht) (E.complete t ht) a < a)
    (oT : avv (E.flow.metric t)
      (E.apb t ht) (E.complete t ht) a < 2 * (b * epsilon⁻¹))
    (hratio : ∀ y ∈ (E.flow.metric t).ball 0 (a + b * epsilon⁻¹),
      ∀ z ∈ (E.flow.metric t).ball 0 (a + b * epsilon⁻¹),
        (E.flow.connection t).aF z <
          C * (E.flow.connection t).aF y)
    (bs4 : 2 * (a + b * epsilon⁻¹) ≤ C *
      aem (E.flow.metric t) (E.flow.connection t)
        ((E.flow.metric t).ball 0 (a + b * epsilon⁻¹)) ^ (-1 / 2 : ℝ))
    (z9 : (a + b * epsilon⁻¹) ^ 3 * (Real.pi * 4 / 3) < C *
      aem (E.flow.metric t) (E.flow.connection t)
        ((E.flow.metric t).ball 0 (a + b * epsilon⁻¹)) ^ (-3 / 2 : ℝ))
    (eUw : ∀ y : V, acJ (E.flow.metric t) ‖y‖ < a - b * epsilon⁻¹ →
      ∀ r : ℝ, 0 < r → r ≤ 3 * avv (E.flow.metric t)
        (E.apb t ht) (E.complete t ht) a →
      aem (E.flow.metric t) (E.flow.connection t)
        ((E.flow.metric t).ball y r) = r⁻¹ ^ 2 →
      ENNReal.ofReal (C⁻¹ * r ^ 3) <
        m7 (E.flow.metric t) ((E.flow.metric t).ball y r))
    (awQ : ∀ y ∈ (E.flow.metric t).ball 0 (a + b * epsilon⁻¹),
      aje (E.flow.metric t) (E.flow.connection t) y <
        C * (E.flow.connection t).aF y ^ (3 / 2 : ℝ))
    (ay2 : ∀ y ∈ (E.flow.metric t).ball 0 (a + b * epsilon⁻¹),
      |(E.flow.connection t).laplacian (E.flow.connection t).aF y +
        2 * (E.flow.connection t).z6 y| <
          C * (E.flow.connection t).aF y ^ 2) :
    bm4 E.atlas E.flow t epsilon C x := by
  classical
  apply Classical.choice
  let g := E.flow.metric t
  let D := E.flow.connection t
  let alH := E.apb t ht
  let hc := E.complete t ht
  let R := a + b * epsilon⁻¹
  let s := a - b * epsilon⁻¹
  have hl : 0 < epsilon⁻¹ := inv_pos.mpr he
  have hw : 0 < b * epsilon⁻¹ := mul_pos hb hl
  have ha : 0 < a := by linarith only [hinner, hw]
  have hR : 0 < R := by dsimp only [R]; linarith only [ha, hw]
  let N := pzT g alH hc E.atlas D Q hQ q a b epsilon
    hb he aSk hunit hinner hscalar j6
  let N' := pzT g alH hc E.atlas D Q' hQ' q s b' epsilon
    hb' he aSk bHE c8L bFM fq
  obtain ⟨f, fi, bFy, fmA, lTs, buX, xcv⟩ :=
    xa8 g alH hc P hR
  obtain ⟨core, xcw, xcx, xcy, xcz, xcA⟩ :=
    xa7 g alH hc P hinner
  refine ⟨{
    agF := ht
    epsilon_pos := he
    aiJ := aSk
    an2 := hC
    carrier := g.ball 0 R
    rO := ?_
    gEC := f
    fUw := fi
    pn2 := bFy
    pn3 := fmA
    pn4 := lTs
    pn5 := buX
    pn6 := xcv
    j9 := N
    eSd := ?_
    vQ := closure (g.ball 0 s)
    dD9 := ?_
    b6I := xa9 g alH hc P hinner
    eu0 := xaT g alH hc P hinner hcenter
    bhE := core
    wEJ := xcw
    wEK := xcx
    wEL := xcy
    fUx := xcz
    wEM := xcA
    tZ := N'
    aEz := ?_
    aa4 := ?_
    ahx := fun y _ => E.ahx ht y
    aKj := hratio
    esQ := ?_
    aUB := ?_
    iqe := ?_
    aND := awQ
    jNC := ay2
  }⟩
  · rw [lS9 g alH hc P R]
    exact isOpen_ball
  · change (fmw g alH hc q a b epsilon⁻¹
      hb hl hinner).carrier ⊆ g.ball 0 R
    rw [lSH]
    intro y hy
    change g.edist 0 y < ENNReal.ofReal R
    rw [dql g alH hc P]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by
      simpa only [aXq] using
        (aRr g).monotone (norm_nonneg y))).mpr hy.2
  · exact w8z g alH hc P q a b epsilon⁻¹
      hb hl hinner
  · exact xaS g alH hc P q a b b' epsilon⁻¹
      hb' hl c8L oM
  · exact xaR g alH hc P q s b' epsilon⁻¹ hb' hl c8L
  · intro y hy z hz
    exact (xcB g D alH hc
      (E.bk5 t ht) P hy hz).trans_le
        (ENNReal.ofReal_le_ofReal bs4)
  · have hv := xcC g D alH hc (E.bk5 t ht) P R
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_mul (pow_nonneg hR.le 3)] at hv
    exact hv.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr z9)
  · intro y hy
    have hr : 0 < (aAl g alH hc).symm s := by
      simpa only [ddc] using
        (aAl g alH hc).symm.strictMono hinner
    rw [fWt g alH hc P hinner,
      interior_closedBall 0 hr.ne', mem_ball, dist_zero_right] at hy
    have hys : acJ g ‖y‖ < s := by
      change (aAl g alH hc) ‖y‖ < s
      simpa only [OrderIso.apply_symm_apply] using
        (aAl g alH hc).strictMono hy
    have lG7 : Continuous D.aF :=
      (Proofs.M09.b1D P.curvature D).continuous
    obtain ⟨r, hrpos, aSD, bn5, xcD, iuf⟩ :=
      xcE P g D alH hc (E.bk5 t ht)
        ha hw acH oT lG7 y hys
    exact ⟨r, hrpos, bn5, xcD, iuf,
      eUw y hys r hrpos aSD bn5⟩
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
open Uniqueness Poincare.Analysis.Calculus
local notation "V" => EuclideanSpace ℝ (Fin 3)
noncomputable def lS7
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (coordinate : V → L.limit.rS.carrier) (k : ℕ) : V → V :=
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
  let G := M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
  let f : V → cZ := fun z => ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ (coordinate z)).val
  pullback ℝ f (azz G)
theorem xcr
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
      ∃ (sigma : ℕ → ℕ) (Z : V → V), StrictMono sigma ∧ ContDiffOn ℝ ∞ Z Ω ∧
        ∀ (m : ℕ) (K : Set V), IsCompact K → K ⊆ Ω →
          TendstoUniformlyOn (fun k y => iteratedFDeriv ℝ m
            (lS7 P E t x ht hR L coordinate (sigma k)) y)
            (iteratedFDeriv ℝ m Z) atTop K := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro coordinate hc hi g hg Ω hΩ hcompact
  let bA0 := lS7 P E t x ht hR L coordinate
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (it5 P E t x ht hR hd L
      coordinate hc hi (closure Ω) hcompact)
  let mu (k : ℕ) := k + N
  have hmu : StrictMono mu := fun i j hij => Nat.add_lt_add_right hij N
  have hs (k : ℕ) : ContDiffOn ℝ ∞ (bA0 (mu k)) Ω := by
    intro z hz
    have h := (hN (mu k) (Nat.le_add_left N k) z (subset_closure hz)).1.self_of_nhds
    have hf := contMDiffAt_iff_contDiffAt.mp h.1
    let f : V → cZ := fun y => ((L.embedding (mu k)).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 (mu k)).le, le_rfl⟩ (coordinate y)).val
    have hif : (fderiv ℝ f z).IsInvertible := by
      simpa only [mfderiv_eq_fderiv] using h.2.1
    exact (gGI _ hf hif h.2.2).contDiffWithinAt
  have hb : ax4 Ω (fun k => bA0 (mu k)) := by
    intro K hK _hKΩ m
    obtain ⟨C, hC⟩ := pAb P E t x ht hR hd L
      coordinate hc hi g hg K hK m
    exact ⟨C, hmu.tendsto_atTop.eventually hC⟩
  obtain ⟨H⟩ := gF3 hΩ (fun k => bA0 (mu k)) hs hb
  refine ⟨mu ∘ H.subsequence, H.limit,
    hmu.comp H.ahP, H.jQj, ?_⟩
  exact H.fl5
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
open Uniqueness Poincare.Analysis.Calculus
local notation "V" => EuclideanSpace ℝ (Fin 3)
noncomputable def pzK
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (coordinate : V → L.limit.rS.carrier) (k : ℕ) (z : V) : ℝ :=
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
  let G := M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
  let p := ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ (coordinate z)).val
  aCS G ‖p‖ / arC G ‖p‖
theorem w8h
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
      ∀ (m : ℕ) (K : Set V), IsCompact K → K ⊆ Ω →
        TendstoUniformlyOn (fun k y => iteratedFDeriv ℝ m
          (pzK P E t x ht hR L coordinate k) y)
          (fun _ => 0) atTop K := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  intro coordinate hc hi g hg Ω hΩ hcompact
  let S := pzK P E t x ht hR L coordinate
  have hs : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (S k) Ω := by
    filter_upwards [it5 P E t x ht hR hd L
      coordinate hc hi (closure Ω) hcompact] with k hk
    intro z hz
    have h := (hk z (subset_closure hz)).1.self_of_nhds
    have hf := contMDiffAt_iff_contDiffAt.mp h.1
    exact ((lSD _ h.2.2).comp z hf).contDiffWithinAt
  have hb : ax4 Ω S := by
    intro K hK _hKΩ m
    obtain ⟨C, hC⟩ := pzL
      P E t x ht hR hd L coordinate hc hi g hg K hK m
      (ContinuousLinearMap.snd ℝ V ℝ)
    exact ⟨C, hC⟩
  have hvalue (z : V) : Tendsto (fun k => S k z) atTop (𝓝 0) := by
    let G := L.limit.flow.metric 0
    let r := (G.edist L.limit.base (coordinate z)).toReal + 1
    have hz : coordinate z ∈ G.ball L.limit.base r := by
      apply (ENNReal.lt_ofReal_iff_toReal_lt (G.edist_ne_top _ _)).mpr
      exact lt_add_of_pos_right _ zero_lt_one
    apply Metric.tendsto_nhds.mpr
    intro epsilon hepsilon
    filter_upwards [pzM
      P E t x ht hR hd L r (epsilon / 2) (half_pos hepsilon)] with k hk
    have h := hk (coordinate z) hz
    change |S k z| ≤ epsilon / 2 at h
    simpa only [dist_zero_right, Real.norm_eq_abs] using
      h.trans_lt (half_lt_self hepsilon)
  intro m K hK hKΩ
  have hconv := fTP hΩ
    (fun z _ => hvalue z) hs hb m hK hKΩ
  simpa only [iteratedFDeriv_fun_zero, Pi.zero_def, S] using hconv
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable {g₀ : k5} (G : ao0 g₀)
theorem lRx {T : ℝ} (hT : 0 ≤ T)
    (aFN : T < G.lifetime) :
    ContinuousOn (fun p : ℝ × ℝ => acJ (G.flow.metric p.1) p.2)
      (Icc 0 T ×ˢ univ) := by
  let c (t : ℝ) := min T (max 0 t)
  have hc : Continuous c := continuous_const.min (continuous_const.max continuous_id)
  have hcG (t : ℝ) : c t ∈ Ico 0 G.lifetime :=
    ⟨le_min hT (le_max_left _ _), (min_le_left _ _).trans_lt aFN⟩
  have bK1 {t : ℝ} (ht : t ∈ Icc 0 T) : c t = t := by
    simp only [c, max_eq_right ht.1, min_eq_right ht.2]
  let F (p : ℝ × ℝ) (a : ℝ) := aUO (G.flow.metric (c p.1)) (p.2 * a)
  have hF : Continuous (Function.uncurry F) := by
    have hm : Continuous (fun z : (ℝ × ℝ) × ℝ => (c z.1.1, z.1.2 * z.2)) :=
      (hc.comp continuous_fst.fst).prodMk (continuous_fst.snd.mul continuous_snd)
    exact (jQY G).continuousOn.comp_continuous hm
      (fun z => ⟨hcG z.1.1, mem_univ _⟩)
  have hI : Continuous (fun p : ℝ × ℝ => ∫ a in Icc (0 : ℝ) 1, F p a) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  apply (continuous_snd.mul hI).continuousOn.congr
  intro p hp
  change acJ (G.flow.metric p.1) p.2 = p.2 * ∫ a in Icc (0 : ℝ) 1, F p a
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have jg := intervalIntegral.mul_integral_comp_mul_left
    (f := fun a => aUO (G.flow.metric p.1) a) p.2 (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one] at jg
  change (∫ a in (0 : ℝ)..p.2, aUO (G.flow.metric p.1) a) = _
  simpa only [F, bK1 hp.1] using jg.symm
variable (P : kD.{0})
  (nY : ∀ t ∈ Ico 0 G.lifetime,
    ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x u v : cZ,
      (G.flow.metric t).inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = (G.flow.metric t).inner x u v)
theorem lRy {T : ℝ} (hT : 0 ≤ T)
    (aFN : T < G.lifetime) :
    ContinuousOn (Function.uncurry (bea P G nY))
      (Icc 0 T ×ˢ univ) := by
  change ContinuousOn (fun p : ℝ × ℝ => bea P G nY p.1 p.2) _
  let U : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ
  have hS := lRx G hT aFN
  have hJ (p : ℝ × ℝ) (hp : p ∈ U) : p.1 ∈ Ico 0 G.lifetime :=
    ⟨hp.1.1, hp.1.2.trans_lt aFN⟩
  have nT (a : ℝ) : ContinuousOn (fun p : ℝ × ℝ =>
      acJ (G.flow.metric p.1) a) U :=
    hS.comp (continuousOn_fst.prodMk continuousOn_const) (fun _ hp => ⟨hp.1, mem_univ _⟩)
  intro p hp
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hpa : acJ (G.flow.metric p.1) a < p.2 := by
      have hh := aRr (G.flow.metric p.1) ha
      rwa [ewD P G nY (hJ p hp)] at hh
    have he := ((nT a p hp).sub continuousWithinAt_snd).eventually
      (eventually_lt_nhds (sub_neg.mpr hpa))
    filter_upwards [he, self_mem_nhdsWithin] with q hq hqU
    apply (aRr (G.flow.metric q.1)).lt_iff_lt.mp
    rw [ewD P G nY (hJ q hqU)]
    exact sub_neg.mp hq
  · intro b hb
    have hpb : p.2 < acJ (G.flow.metric p.1) b := by
      have hh := aRr (G.flow.metric p.1) hb
      rwa [ewD P G nY (hJ p hp)] at hh
    have he := ((nT b p hp).sub continuousWithinAt_snd).eventually
      (eventually_gt_nhds (sub_pos.mpr hpb))
    filter_upwards [he, self_mem_nhdsWithin] with q hq hqU
    apply (aRr (G.flow.metric q.1)).lt_iff_lt.mp
    rw [ewD P G nY (hJ q hqU)]
    exact sub_pos.mp hq
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
theorem w4d (g₀ : k5)
    (H : aHV g₀) :
    ∃ R : ℝ, 0 < R ∧ ∀ s, R ≤ s →
      deriv (avv g₀.metric g₀.apb g₀.complete) s = 0 := by
  let f := avv g₀.metric g₀.apb g₀.complete
  let p := deriv f
  let q := (aAl g₀.metric g₀.apb g₀.complete).symm
  obtain ⟨r₀, hr₀, htail⟩ := w4b g₀.s9 g₀.connection
  let s₀ := acJ g₀.metric r₀
  have hs₀ : 0 < s₀ := by
    have hh := aRr g₀.metric hr₀
    rwa [aXq] at hh
  have hq (s : ℝ) : acJ g₀.metric (q s) = s :=
    (aAl g₀.metric g₀.apb g₀.complete).apply_symm_apply s
  have hzero (s : ℝ) (hs : s₀ < s) : deriv p s = 0 := by
    have agR : 0 < s := hs₀.trans hs
    have hr : 0 < q s := chC g₀.metric
      g₀.apb g₀.complete agR
    have etV : r₀ ≤ q s := by
      apply (aRr g₀.metric).le_iff_le.mp
      rw [hq]
      exact hs.le
    obtain ⟨v, hv, aag⟩ := htail (q s) etV
    have hK := w4V g₀.connection
      g₀.apb g₀.bk5 hr hv aag
    have kJ := (fWe g₀.metric
      g₀.apb g₀.complete agR).deriv
    change deriv p s = bGi g₀.metric (q s) at kJ
    rw [kJ, bGi, hK, mul_zero, zero_div]
  have hp : ContDiff ℝ ∞ p := (contDiff_infty_iff_deriv.mp
    (cbY g₀.metric g₀.apb g₀.complete)).2
  have hconst {s z : ℝ} (hs : s₀ < s) (hz : s₀ < z) : p s = p z :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi s₀).isPreconnected
      (hp.differentiable (by simp)).differentiableOn (fun x hx => hzero x hx) hs hz
  have hbounds (s : ℝ) (hs : 0 < s) :
      f s ^ 2 ≤ 2 * H.bDf ∧ 0 ≤ p s ∧ s * p s ≤ f s := by
    have hr : 0 < q s := chC g₀.metric
      g₀.apb g₀.complete hs
    have fO : p s = aCS g₀.metric (q s) :=
      (eUp g₀.metric g₀.apb g₀.complete hs).deriv
    have hrad := lRe g₀.connection
      g₀.apb g₀.complete g₀.bk5
      (inv_pos.mpr H.cJv) (K := ∅) isCompact_empty
      (fun x _ => (H.fUs x).1) hr
    have hprod := gGq g₀.connection
      g₀.apb g₀.bk5 hr
    rw [hq, mul_comm, ← fO] at hprod
    refine ⟨?_, ?_, hprod⟩
    · change arC g₀.metric (q s) ^ 2 ≤ 2 * H.bDf
      simpa only [div_inv_eq_mul] using hrad
    · rw [fO]
      exact ebQ g₀.connection g₀.apb
        g₀.bk5 g₀.complete hr
  let R := s₀ + 1
  have hR : 0 < R := by dsimp only [R]; linarith
  refine ⟨R, hR, ?_⟩
  intro s hs
  have agR : 0 < s := hR.trans_le hs
  have w4W : s₀ < s := by dsimp only [R] at hs; linarith
  have bz1 := (hbounds s agR).2.1
  change p s = 0
  apply le_antisymm _ bz1
  by_contra hnot
  have hps : 0 < p s := lt_of_not_ge hnot
  let C := 2 * H.bDf + 1
  have hC : 0 < C := by dsimp only [C]; linarith [H.cJv]
  let z := C / p s + R + 1
  have hzR : R < z := by
    have hh := div_pos hC hps
    dsimp only [z]
    linarith only [hh]
  have hzpos : 0 < z := hR.trans hzR
  have w4X : s₀ < z := by dsimp only [R] at hzR; linarith
  have aap : p z = p s := hconst w4X w4W
  obtain ⟨w4Y, _, pyB⟩ := hbounds z hzpos
  rw [aap] at pyB
  have hfC : f z ≤ C := by
    dsimp only [C]
    nlinarith only [w4Y, sq_nonneg (f z - 1), H.cJv]
  have hmul : C < z * p s := by
    dsimp only [z]
    rw [add_mul, add_mul, div_mul_cancel₀ C hps.ne', one_mul]
    nlinarith only [mul_pos hR hps, hps]
  exact (not_le_of_gt hmul) (pyB.trans hfC)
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
theorem w3t {t s : ℝ}
    (ht : t ∈ Ioo 0 G.lifetime) (hs : 0 < s) :
    HasDerivAt (fun a => bea P G nY a s)
      (-cJO (G.flow.metric t) (nY t ⟨ht.1.le, ht.2⟩)
          (G.complete P ⟨ht.1.le, ht.2⟩) s /
        aUO (G.flow.metric t) (bea P G nY t s)) t := by
  have htG : t ∈ Ico 0 G.lifetime := ⟨ht.1.le, ht.2⟩
  let q (a : ℝ) := bea P G nY a s
  let r := q t
  let S (z : ℝ × ℝ) := acJ (G.flow.metric z.1) z.2
  let L := fderiv ℝ S (t, r)
  let v := cJO (G.flow.metric t) (nY t htG) (G.complete P htG) s
  let b := aUO (G.flow.metric t) r
  have hr : 0 < r := itE P G nY htG hs
  have hq : DifferentiableAt ℝ q t :=
    ((pxU P G nY (p := (t, s)) ht).comp t
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hS : HasFDerivAt S L (t, r) :=
    ((pxV G (p := (t, r)) ht).differentiableAt (by simp)).hasFDerivAt
  have htime : L (1, 0) = v := by
    have hleft := hS.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))
    have hright := w3u G ht
      (nY t htG) (G.complete P htG) hr.le
    rw [show acJ (G.flow.metric t) r = s from
      ewD P G nY htG s] at hright
    exact hleft.unique hright
  have oD : L (0, 1) = b := by
    have hleft := hS.comp_hasDerivAt r
      ((hasDerivAt_const r t).prodMk (hasDerivAt_id r))
    exact hleft.unique (bGj (G.flow.metric t) r)
  have hchain : HasDerivAt (fun a => S (a, q a)) (L (1, deriv q t)) t := by
    have hh := hS.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hq.hasDerivAt)
    simpa only [Function.comp_def, id_eq] using hh
  have hconstant : HasDerivAt (fun a => S (a, q a)) 0 t := by
    apply (hasDerivAt_const t s).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with a ha
    exact ewD P G nY ⟨ha.1.le, ha.2⟩ s
  have heq := hchain.unique hconstant
  have hlin : L (1, deriv q t) = v + deriv q t * b := by
    rw [show (1, deriv q t) = (1, 0) + deriv q t • ((0, 1) : ℝ × ℝ) by
      ext <;> simp]
    rw [map_add, map_smul, smul_eq_mul, htime, oD]
  rw [hlin] at heq
  have hd : deriv q t = -v / b := by
    apply (eq_div_iff (cTf (G.flow.metric t) r).ne').mpr
    linarith only [heq]
  simpa only [hd] using hq.hasDerivAt
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY
theorem ab0G
    {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    (Λ : Submodule ℤ (κ → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hι : Fintype.card ι = 1) (hκ : Fintype.card κ = 2)
    (e : α → Qa (lY ι κ Λ) (Fin 3 → ℝ))
    (d : β → Qa (lY ι κ Λ) (Fin 3 → ℝ)) :
    cMU ι κ Λ e d := by
  intro _ _ hd hI hJ phi jw kZ hhom
  obtain ⟨F⟩ := hhom
  exact abUF Λ e d hι hκ hd hI hJ phi jw kZ F
theorem ab0H
    {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    (Λ : Submodule ℤ (κ → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hι : Fintype.card ι = 2) (hκ : Fintype.card κ = 1)
    (e : α → Qa (lY ι κ Λ) (Fin 3 → ℝ))
    (d : β → Qa (lY ι κ Λ) (Fin 3 → ℝ)) :
    cMU ι κ Λ e d := by
  intro _ _ hd hI hJ phi jw kZ hhom
  obtain ⟨F⟩ := hhom
  exact ab0I Λ e d hι hκ hd hI hJ phi jw kZ F
theorem m9p
    {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    (Λ : Submodule ℤ (κ → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (e : α → Qa (lY ι κ Λ) (Fin 3 → ℝ))
    (d : β → Qa (lY ι κ Λ) (Fin 3 → ℝ)) :
    cMU ι κ Λ e d := by
  intro hcard jG
  have hcases : Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ Fintype.card ι = 2 := by
    omega
  rcases hcases with hzero | hone | htwo
  · exact ab0J Λ hzero
      (by omega) e d hcard jG
  · exact ab0G Λ hone
      (by omega) e d hcard jG
  · exact ab0H Λ htwo
      (by omega) e d hcard jG
end PoincareMT.aY
end
