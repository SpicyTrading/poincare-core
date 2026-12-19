/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part462
local notation:max "Qa" => ContDiff
local notation:max "Qb" => TopologicalSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set
open scoped Topology ContDiff Manifold
universe u
namespace PoincareMT
theorem ubL
    {n : ℕ} {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {a b : ℝ} {F : bY n M (Icc a b)}
    (G : bbY F) (analytic : d44 F G)
    (hcompact : IsCompact (univ : Set M)) (hn : 1 ≤ n) :
    h6q G := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hst⟩ := F.nontrivial.exists_lt
    exact hs.1.trans_lt (hst.trans_le ht.2)
  refine {
    odP := fun _ ht => jur hcompact ht
    ucl := fun _ ht =>
      otQ (jur hcompact ht)
    bdC := k6L hcompact
    curves := ?_ }
  intro circumference h c0 c1 hc0 hc1 hr0 hr1 _hd0 _hd1 A0
  let P := G.product circumference h
  let : Fact (0 < circumference) := ⟨h⟩
  obtain ⟨Q⟩ := oY.k6M P.flow 1 (by norm_num)
  have a5p := (analytic.preservation circumference h b hab le_rfl c0 hc0 hr0).positive
  have bku := (analytic.preservation circumference h b hab le_rfl c1 hc1 hr1).positive
  have hest := M64.uc6 P Q hn hc0 hc1
    (fun t ht => a5p t (Ioo_subset_Icc_self ht))
    (fun t ht => bku t (Ioo_subset_Icc_self ht)) A0 G.nonnegative.1 G.bounds
  exact {
    nonempty := k6N hcompact h P hc0 hc1 A0
    bounded_below := fun _ _ => fJ1 _ _ _
    nonnegative := otR hcompact h P hc0 hc1 A0
    continuous := k6O hcompact h P hc0 hc1 A0
    forward := hest.1
    exponential := hest.2 }
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem h8S
    (N : ajz) {K : ℝ} (hK : N.aW9 K)
    (cQ : max K 0 * aAU N.metric < Real.pi)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V)
    (hd : Disjoint U V) (hcover : U ∪ V = (frontier U)ᶜ)
    (cW : frontier U = frontier V) (hsub : closure U ⊆ ap4)
    {gamma : ℝ → d6} {T : ℝ}
    (hg : Qa ℝ ∞ gamma) (ow : N.metric.og gamma (Icc 0 T))
    (hunit : ∀ x ∈ Icc 0 T,
      N.metric.inner (gamma x) (deriv gamma x) (deriv gamma x) = 1)
    (abP : MapsTo gamma (Icc 0 T) (closure U))
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : HasFDerivAt phi L.toContinuousLinearMap (gamma 0))
    (hzero : phi (gamma 0) = 0)
    (aij : ∀ᶠ z in 𝓝 (gamma 0),
      z ∈ closure U → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) :
    InjOn gamma (Icc 0 T) := by
  by_contra hnot
  have hreg (x : ℝ) (hx : x ∈ Icc 0 T) : deriv gamma x ≠ 0 := by
    intro hz
    have hu := hunit x hx
    simp only [hz, map_zero] at hu
    norm_num at hu
  obtain ⟨s, t, hs, hst, ht, aqe, hinj, W, Y, hW, hY, _, hpY,
      hbW, _, hdW, hcW, hfW, hfY, hkW⟩ :=
    oDm hg hreg hnot
  have eNs : frontier W ⊆ closure U := by
    rw [hfW]
    rintro p ⟨x, hx, rfl⟩
    exact abP ⟨hs.trans hx.1, hx.2.trans ht⟩
  have hWU : W ⊆ U :=
    fKX hU hV hW hY hpV hbW hbV
      hd hdW hcover (by simpa only [hfW] using hcW) cW eNs
  have hWsub : closure W ⊆ ap4 := (closure_mono hWU).trans hsub
  have hind := uCw N.metric hg ow
    hs hst ht hunit abP L jw hzero aij aqe
  let q : ℝ → d6 := fun x => gamma (s + x)
  have hq : Qa ℝ ∞ q := hg.comp (contDiff_const.add contDiff_id)
  have hqd (x : ℝ) : deriv q x = deriv gamma (s + x) := by
    have h := ((hg.differentiable (by simp) (s + x)).hasDerivAt).scomp x
      ((hasDerivAt_id x).const_add s)
    have h' : HasDerivAt q (deriv gamma (s + x)) x := by
      simpa only [q, Function.comp_def, id_eq, one_smul] using! h
    exact h'.deriv
  have bzO : N.metric.og q (Icc 0 (t - s)) := by
    have h : N.metric.og (fun x => gamma (x + s)) (Icc 0 (t - s)) := by
      intro x hx
      apply ow.comp_add s
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa only [q, add_comm] using h
  have hqe : q 0 = q (t - s) := by
    simpa only [q, add_zero, show s + (t - s) = t by ring] using aqe
  have hqi : InjOn q (Ico 0 (t - s)) := by
    intro x hx y hy heq
    have h := hinj ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ heq
    linarith
  have eNr (x : ℝ) (hx : x ∈ Icc 0 (t - s)) :
      N.metric.inner (q x) (deriv q x) (deriv q x) = 1 := by
    rw [hqd]
    exact hunit (s + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have fKY : LinearIndependent ℝ
      (![deriv q 0, -deriv q (t - s)] : Fin 2 → d6) := by
    simpa only [hqd, add_zero, show s + (t - s) = t by ring] using hind
  have bg8 : q '' Icc 0 (t - s) = gamma '' Icc s t := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨s + x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x - s, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      change gamma (s + (x - s)) = gamma x
      congr 1
      ring
  have hclosure : closure W ∪ closure Y = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p ∈ frontier W
    · exact Or.inl (frontier_subset_closure hp)
    · have hp' : p ∈ W ∪ Y := by
        simpa only [hcW, ← hfW, mem_compl_iff] using hp
      exact hp'.elim (fun h => Or.inl (subset_closure h))
        (fun h => Or.inr (subset_closure h))
  have jG := oDn
    N.connection hq (sub_pos.mpr hst) hqe hqi bzO eNr fKY hW hY hdW
      (hfW.trans bg8.symm) (hfY.trans bg8.symm) hclosure
      hpY.isConnected.isPreconnected hkW
  have j4 := gvg N hK hkW hWsub
  exact (not_lt_of_ge (jG.trans j4)) cQ
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
open Classical in
theorem uER
    (N : ajz) {U V : Set d6}
    (R : bLO (closure U))
    {alpha beta : ℝ → d6} (ha : Qa ℝ ∞ alpha)
    (hb : Qa ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (aVI : N.metric.og alpha (Icc 0 A))
    (aVJ : N.metric.og beta (Icc 0 B))
    (aUs : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (aXb : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (v0 v1 : Euler.ali R.coordinates R.basis)
    (hv0 : v0.1 = alpha 0) (hv1 : v1.1 = alpha A) :
    avo N.metric R.coordinates R.basis v0.1 +
        avo N.metric R.coordinates R.basis v1.1 ≤
      ∫ x in closure U, N.connection.aF x / 2 ∂N.metric.e6 := by
  classical
  let _ := Fintype.ofFinite (Euler.ali R.coordinates R.basis)
  let _ : Nonempty (Fin R.count) := by
    obtain ⟨⟨i, _⟩, _⟩ := v0.2
    exact ⟨i⟩
  let Q (i : Fin R.count) := N.metric.fbu
    (awf (R.coordinates i) (R.basis i))
    (ce0 _ _ (R.yF i))
    (cyV _ _ (R.smooth i))
  have dAI (t : ℝ) (ht : t ∈ Ioo 0 A) : deriv alpha t ≠ 0 := by
    intro hz
    have hu := aUs t (Ioo_subset_Icc_self ht)
    simp only [hz, map_zero] at hu
    norm_num at hu
  have bVF (t : ℝ) (ht : t ∈ Ioo 0 B) : deriv beta t ≠ 0 := by
    intro hz
    have hu := aXb t (Ioo_subset_Icc_self ht)
    simp only [hz, map_zero] at hu
    norm_num at hu
  obtain ⟨loop, hl, he, hi, himage⟩ :=
    jxd hA hB ha.continuous.continuousOn
      hb.continuous.continuousOn hai hbi hbase.symm j6.symm nZ
  have d60 : loop '' Icc (0 : ℝ) 2 = frontier U := himage.trans cW.symm
  have htrace : frontier (⋃ i, (R.face i).carrier) = loop '' Icc (0 : ℝ) 2 := by
    rw [R.cover, (caC hU hV hUV hfV.symm).2, d60]
  have hgb := h9n R.face R.coordinates R.basis
    R.smooth R.yF R.source R.carrier R.boundary R.intersections
    R.bmb (by norm_num : (0 : ℝ) < 2) hl he hi htrace N.connection Q
  have aB6 (v : Euler.ali R.coordinates R.basis) :
      (if v.1 ∈ loop '' Icc (0 : ℝ) 2 then Real.pi else 2 * Real.pi) =
        (if v.1 ∈ frontier U then Real.pi else 2 * Real.pi) := by
    by_cases hv : v.1 ∈ frontier U
    · have hvl : v.1 ∈ loop '' Icc (0 : ℝ) 2 := by rwa [d60]
      simp only [if_pos hv, if_pos hvl]
    · have hvl : v.1 ∉ loop '' Icc (0 : ℝ) 2 := by rwa [d60]
      simp only [if_neg hv, if_neg hvl]
  simp_rw [aB6] at hgb
  rw [R.cover] at hgb
  have aDz := uE1 R N.metric ha hb hA hai hbi dAI bVF
    hbase j6 nZ hU hV hUV cW hfV v0 v1 hv0 hv1
  have aqn := uEX N R Q ha hb hai hbi
    aVI aVJ aUs aXb nZ hU hV hUV cW hfV v0 v1 hv0 hv1
  have atM := h9o
    R.face R.coordinates R.basis R.source R.carrier R.boundary R.bmb
    R.intersections hU hV hUV hfV.symm hclosure R.cover aNL
  have fe3 : (1 : ℝ) ≤ (Nat.card (Euler.ali R.coordinates R.basis) : ℝ) -
      Nat.card (aSA R.face) + Nat.card (Fin R.count) := by exact_mod_cast atM
  have fLi := mul_le_mul_of_nonneg_left fe3
    (show 0 ≤ 4 * Real.pi by positivity)
  dsimp only at hgb aDz
  have ajC := fLi.trans_eq hgb.symm
  let curvature := ∫ x in closure U, N.connection.aF x ∂N.metric.e6
  let turning := ∑ p : Fin R.count × Fin 3, if ∀ q : Fin R.count × Fin 3,
      au9 R.face q.1 q.2 = au9 R.face p.1 p.2 → q = p then
    a31 N.connection (R.coordinates p.1) (R.basis p.1)
      (Q p.1) (p.2 + 1) ((p.2 + 1) + 1) else 0
  let defects := ∑ v : Euler.ali R.coordinates R.basis,
    ((if v.1 ∈ frontier U then Real.pi else 2 * Real.pi) -
      avo N.metric R.coordinates R.basis v.1)
  have eIu : 4 * Real.pi * 1 ≤ curvature + 2 * turning + 2 * defects := by
    convert ajC using 1
    · rfl
    · congr 2
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> rfl
  change defects = 2 * Real.pi -
    avo N.metric R.coordinates R.basis v0.1 -
    avo N.metric R.coordinates R.basis v1.1 at aDz
  change turning = 0 at aqn
  rw [integral_div]
  change _ + _ ≤ curvature / 2
  linarith only [eIu, aDz, aqn]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
open Classical in
theorem uOf
    {I : Type*} [Fintype I] (N : ajz)
    (face : I → auq d6)
    (F : I → OpenPartialHomeomorph d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    (Q : ∀ i, RiemannianMetric.a5j N.metric (awf (F i) (b i)))
    {alpha beta : ℝ → d6} (ha : Qa ℝ ∞ alpha)
    (hb : Qa ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (ha0 : deriv alpha 0 ≠ 0)
    (bfC : ∀ p ∈ Ioo (0 : ℝ) A, deriv alpha p ≠ 0)
    (bi5 : ∀ p ∈ Ioo (0 : ℝ) B, deriv beta p ≠ 0)
    (horth : N.metric.inner (alpha 0) (deriv alpha 0) (deriv beta 0) = 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (hnorm : ‖alpha 0‖ = 1) (as2 : 0 < inner ℝ (alpha 0) (deriv beta 0))
    (hsub : closure U ⊆ ap4)
    (hcover : (⋃ i, (face i).carrier) = closure U)
    (v0 v1 : Euler.ali F b) (hv0 : v0.1 = alpha 0) (hv1 : v1.1 = alpha A) :
    Real.pi / 2 ≤
      (∫ x in closure U, N.connection.aF x / 2 ∂N.metric.e6) +
        ∑ p : I × Fin 3, if ∀ q : I × Fin 3,
            au9 face q.1 q.2 = au9 face p.1 p.2 → q = p then
          a31 N.connection (F p.1) (b p.1) (Q p.1)
            (p.2 + 1) ((p.2 + 1) + 1) else 0 := by
  classical
  let _ := Fintype.ofFinite (Euler.ali F b)
  let _ : Nonempty I := by
    obtain ⟨⟨i, _⟩, _⟩ := v0.2
    exact ⟨i⟩
  obtain ⟨loop, aM0, uOg, uOh, gwc⟩ :=
    jxd hA hB ha.continuous.continuousOn
      hb.continuous.continuousOn hai hbi hbase.symm j6.symm nZ
  have htrace : frontier (⋃ i, (face i).carrier) = loop '' Icc (0 : ℝ) 2 := by
    rw [hcover, (caC hU hV hdisj hfV.symm).2, hfU, gwc]
  have hgb := h9n face F b hF hFi hsource
    o7 fq hinter cW (by norm_num : (0 : ℝ) < 2)
    aM0 uOg uOh htrace N.connection Q
  have aB6 (v : Euler.ali F b) :
      (if v.1 ∈ loop '' Icc (0 : ℝ) 2 then Real.pi else 2 * Real.pi) =
        (if v.1 ∈ alpha '' Icc 0 A ∪ beta '' Icc 0 B then Real.pi else 2 * Real.pi) := by
    by_cases hv : v.1 ∈ alpha '' Icc 0 A ∪ beta '' Icc 0 B
    · have lgF : v.1 ∈ loop '' Icc (0 : ℝ) 2 := by rwa [gwc]
      simp only [if_pos lgF, if_pos hv]
    · have lgF : v.1 ∉ loop '' Icc (0 : ℝ) 2 := by rwa [gwc]
      simp only [if_neg lgF, if_neg hv]
  simp_rw [aB6] at hgb
  rw [hcover] at hgb
  have aDz := uLK face F b hF hFi hsource
    o7 fq hinj hinter cW N.metric ha hb hA hB hai hbi hbase j6 nZ
    ha0 bfC bi5 horth hU hV hdisj hfU hfV hnorm as2 hsub hcover v0 v1 hv0 hv1
  have atM := h9o
    face F b hsource o7 fq cW hinter hU hV hdisj hfV.symm
    hclosure hcover aNL
  have fe3 : (1 : ℝ) ≤ (Nat.card (Euler.ali F b) : ℝ) -
      Nat.card (aSA face) + Nat.card I := by exact_mod_cast atM
  have fLi := mul_le_mul_of_nonneg_left fe3
    (show 0 ≤ 4 * Real.pi by positivity)
  dsimp only at hgb aDz
  have ajC := fLi.trans_eq hgb.symm
  let curvature := ∫ x in closure U, N.connection.aF x ∂N.metric.e6
  let turning := ∑ p : I × Fin 3, if ∀ q : I × Fin 3,
      au9 face q.1 q.2 = au9 face p.1 p.2 → q = p then
    a31 N.connection (F p.1) (b p.1) (Q p.1)
      (p.2 + 1) ((p.2 + 1) + 1) else 0
  let defects := ∑ v : Euler.ali F b,
    ((if v.1 ∈ alpha '' Icc 0 A ∪ beta '' Icc 0 B then Real.pi else 2 * Real.pi) -
      avo N.metric F b v.1)
  change 4 * Real.pi * 1 ≤ curvature + 2 * turning + 2 * defects at ajC
  change defects ≤ 3 * Real.pi / 2 at aDz
  rw [integral_div]
  change Real.pi / 2 ≤ curvature / 2 + turning
  linarith only [ajC, aDz]
theorem uEL
    {I : Type*} [Finite I] (N : ajz)
    (face : I → auq d6)
    (F : I → OpenPartialHomeomorph d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hF : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    {alpha beta : ℝ → d6} (ha : Qa ℝ ∞ alpha)
    (hb : Qa ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (ha0 : deriv alpha 0 ≠ 0)
    (bfC : ∀ p ∈ Ioo (0 : ℝ) A, deriv alpha p ≠ 0)
    (ow : N.metric.og beta (Icc 0 B))
    (hunit : ∀ p ∈ Icc 0 B,
      N.metric.inner (beta p) (deriv beta p) (deriv beta p) = 1)
    (horth : N.metric.inner (alpha 0) (deriv alpha 0) (deriv beta 0) = 0)
    {a b0 : ℝ} (hab : a ≤ b0)
    (bte : InjOn (r9 1) (Icc a b0))
    (agL : alpha '' Icc 0 A = r9 1 '' Icc a b0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (as2 : 0 < inner ℝ (alpha 0) (deriv beta 0))
    (hsub : closure U ⊆ ap4)
    (hcover : (⋃ i, (face i).carrier) = closure U)
    (v0 v1 : Euler.ali F b) (hv0 : v0.1 = alpha 0) (hv1 : v1.1 = alpha A) :
    Real.pi / 2 - aMs N.metric N.connection 1 a b0 ≤
      ∫ x in closure U, N.connection.aF x / 2 ∂N.metric.e6 := by
  classical
  let _ := Fintype.ofFinite I
  let Q (i : I) := N.metric.fbu (awf (F i) (b i))
    (ce0 (F i) (b i) (hFi i))
    (cyV (F i) (b i) (hF i))
  have hinj (i : I) (k : Fin 3) : InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1) :=
    jw2 face F b hsource fq i k
  have hnorm : ‖alpha 0‖ = 1 := by
    have hmem : alpha 0 ∈ r9 1 '' Icc a b0 := by
      rw [← agL]
      exact ⟨0, ⟨le_rfl, hA.le⟩, rfl⟩
    obtain ⟨s, _, hs⟩ := hmem
    rw [← hs, bg7]
  have bi5 (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) B) : deriv beta p ≠ 0 := by
    intro hz
    have hu := hunit p (Ioo_subset_Icc_self hp)
    simp only [hz, map_zero] at hu
    norm_num at hu
  have acn := uOf
    N face F b hF hFi hsource o7 fq hinj hinter cW Q ha hb hA hB
    hai hbi hbase j6 nZ ha0 bfC bi5 horth hU hV hdisj hfU hfV hclosure aNL
    hnorm as2 hsub hcover v0 v1 hv0 hv1
  have htrace : frontier (⋃ i, (face i).carrier) =
      r9 1 '' Icc a b0 ∪ beta '' Icc 0 B := by
    rw [hcover, (caC hU hV hdisj hfV.symm).2, hfU, agL]
  have lc1 : (r9 1 '' Icc a b0) ∩
      (beta '' Icc 0 B) ⊆ {v0.1, v1.1} := by
    rw [← agL]
    rintro x ⟨⟨s, hs, hsx⟩, ⟨t, ht, htx⟩⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases nZ s hs t ht (hsx.trans htx.symm) with h | h
    · exact Or.inl (hsx.symm.trans ((congrArg alpha h.1).trans hv0.symm))
    · exact Or.inr (hsx.symm.trans ((congrArg alpha h.1).trans hv1.symm))
  have alR (p : I × Fin 3)
      (hp : ∀ q : I × Fin 3,
        au9 face q.1 q.2 = au9 face p.1 p.2 → q = p) :
      ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆
        r9 1 '' Icc a b0 ∨
      ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆ beta '' Icc 0 B := by
    apply jxb face F b hsource o7
      fq hinter p hp
      (isCompact_Icc.image (bqB 1).continuous).isClosed
      (isCompact_Icc.image hb.continuous).isClosed _ v0 v1 lc1
    rw [← htrace]
    exact gvt face F b hsource fq hinter p hp
  have aqn := uKw N face F b hF hFi hsource
    fq hinj hinter Q hab bte hb ow hbi hunit alR
  linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uPZ
    (N : ajz) {K : ℝ} (hK : N.aW9 K)
    (cQ : max K 0 * aAU N.metric < Real.pi)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V)
    (hd : Disjoint U V) (hcover : U ∪ V = (frontier U)ᶜ)
    (cW : frontier U = frontier V) (hsub : closure U ⊆ ap4)
    {gamma : ℝ → d6} {T : ℝ}
    (hg : Qa ℝ ∞ gamma) (ow : N.metric.og gamma (Icc 0 T))
    (hT : 0 < T) (h0 : ‖gamma 0‖ = 1)
    (as2 : 0 < inner ℝ (gamma 0) (deriv gamma 0))
    (hunit : ∀ x ∈ Icc 0 T,
      N.metric.inner (gamma x) (deriv gamma x) (deriv gamma x) = 1)
    (hprefix : ∀ x ∈ Ioo 0 T, gamma x ∈ U) : InjOn gamma (Icc 0 T) := by
  by_contra hnot
  have hreg (x : ℝ) (hx : x ∈ Icc 0 T) : deriv gamma x ≠ 0 := by
    intro hz
    have hu := hunit x hx
    simp only [hz, map_zero] at hu
    norm_num at hu
  obtain ⟨s, t, hs, hst, ht, aqe, hinj, W, Y, hW, hY, _, hpY,
      hbW, _, hdW, hcW, hfW, hfY, hkW⟩ :=
    oDm hg hreg hnot
  have htpos : 0 < t := hs.trans_lt hst
  have ldA : gamma '' Icc 0 T ⊆ closure U := by
    rw [← closure_Ioo hT.ne]
    apply (image_closure_subset_closure_image hg.continuous).trans
    apply closure_mono
    rintro _ ⟨x, hx, rfl⟩
    exact hprefix x hx
  have eNs : frontier W ⊆ closure U := by
    rw [hfW]
    exact (image_mono (Icc_subset_Icc hs ht)).trans ldA
  have hWU : W ⊆ U :=
    fKX hU hV hW hY hpV hbW hbV
      hd hdW hcover (by simpa only [hfW] using hcW) cW eNs
  have hWsub : closure W ⊆ ap4 := (closure_mono hWU).trans hsub
  have hnorm (x : ℝ) (hx : x ∈ Ioo 0 T) : 1 < ‖gamma x‖ :=
    (feX hU hsub
      (gamma x) (hprefix x hx)).1
  have hind : LinearIndependent ℝ
      (![deriv gamma s, -deriv gamma t] : Fin 2 → d6) := by
    rcases eq_or_lt_of_le hs with hs0 | agR
    · have hs' : s = 0 := hs0.symm
      subst s
      exact uP0 N.metric hg
        (fun x hx => ow x ⟨hx.1, hx.2.trans ht⟩) htpos h0
        (fun x hx => hnorm x ⟨hx.1, hx.2.trans_le ht⟩) as2
        (fun x hx => hunit x ⟨hx.1, hx.2.trans ht⟩) aqe
    · have lU (x : ℝ) (hx : x ∈ Ioc 0 t) : 1 < ‖gamma x‖ := by
        rcases lt_or_eq_of_le hx.2 with hxt | rfl
        · exact hnorm x ⟨hx.1, hxt.trans_le ht⟩
        · rw [← aqe]
          exact hnorm s ⟨agR, hst.trans_le ht⟩
      exact uP1 N.metric hg
        (fun x hx => ow x ⟨hx.1, hx.2.trans ht⟩) hs hst le_rfl h0 lU
        (fun x hx => hunit x ⟨hx.1, hx.2.trans ht⟩) aqe
  let q : ℝ → d6 := fun x => gamma (s + x)
  have hq : Qa ℝ ∞ q := hg.comp (contDiff_const.add contDiff_id)
  have hqd (x : ℝ) : deriv q x = deriv gamma (s + x) := by
    have h := ((hg.differentiable (by simp) (s + x)).hasDerivAt).scomp x
      ((hasDerivAt_id x).const_add s)
    have h' : HasDerivAt q (deriv gamma (s + x)) x := by
      simpa only [q, Function.comp_def, id_eq, one_smul] using! h
    exact h'.deriv
  have bzO : N.metric.og q (Icc 0 (t - s)) := by
    have h : N.metric.og (fun x => gamma (x + s)) (Icc 0 (t - s)) := by
      intro x hx
      apply ow.comp_add s
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa only [q, add_comm] using h
  have hqe : q 0 = q (t - s) := by
    simpa only [q, add_zero, show s + (t - s) = t by ring] using aqe
  have hqi : InjOn q (Ico 0 (t - s)) := by
    intro x hx y hy heq
    have h := hinj ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ heq
    linarith
  have eNr (x : ℝ) (hx : x ∈ Icc 0 (t - s)) :
      N.metric.inner (q x) (deriv q x) (deriv q x) = 1 := by
    rw [hqd]
    exact hunit (s + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have fKY : LinearIndependent ℝ
      (![deriv q 0, -deriv q (t - s)] : Fin 2 → d6) := by
    simpa only [hqd, add_zero, show s + (t - s) = t by ring] using hind
  have bg8 : q '' Icc 0 (t - s) = gamma '' Icc s t := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨s + x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x - s, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      change gamma (s + (x - s)) = gamma x
      congr 1
      ring
  have hclosure : closure W ∪ closure Y = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p ∈ frontier W
    · exact Or.inl (frontier_subset_closure hp)
    · have hp' : p ∈ W ∪ Y := by
        simpa only [hcW, ← hfW, mem_compl_iff] using hp
      exact hp'.elim (fun h => Or.inl (subset_closure h))
        (fun h => Or.inr (subset_closure h))
  have jG := oDn
    N.connection hq (sub_pos.mpr hst) hqe hqi bzO eNr fKY hW hY hdW
      (hfW.trans bg8.symm) (hfY.trans bg8.symm) hclosure
      hpY.isConnected.isPreconnected hkW
  have j4 := gvg N hK hkW hWsub
  exact (not_lt_of_ge (jG.trans j4)) cQ
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uEO
    (N : ajz) {U V : Set d6}
    (R : bLO (closure U))
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T : Bool → ℝ) {S speed : ℝ} (hg : ∀ e, Qa ℝ ∞ (gamma e))
    (hs : Qa ℝ ∞ sigma) (hT : ∀ e, 0 < T e) (hS : 0 < S) (oM : 0 < speed)
    (hinj : ∀ e, InjOn (gamma e) (Icc 0 (T e))) (hsi : InjOn sigma (Icc 0 S))
    (hstart : sigma 0 = gamma false 0) (j6 : sigma S = gamma true (T true))
    (hjoin : gamma false (T false) = gamma true 0)
    (hreg : deriv (gamma false) (T false) ≠ 0)
    (aks : deriv (gamma true) 0 = speed • deriv (gamma false) (T false))
    (hab : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 (T true),
      gamma false x = gamma true y → x = T false ∧ y = 0)
    (has : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 S,
      gamma false x = sigma y → x = 0 ∧ y = 0)
    (hbs : ∀ x ∈ Icc 0 (T true), ∀ y ∈ Icc 0 S,
      gamma true x = sigma y → x = T true ∧ y = S)
    (l7 : ∀ t ∈ Ioo (0 : ℝ) (T false), deriv (gamma false) t ≠ 0)
    (cfT : deriv (gamma false) 0 ≠ 0)
    (horth : N.metric.inner (gamma false 0) (deriv (gamma false) 0) (deriv sigma 0) = 0)
    (ow : N.metric.og (gamma true) (Icc 0 (T true)))
    (eND : N.metric.og sigma (Icc 0 S))
    (hunit : ∀ t ∈ Icc 0 (T true),
      N.metric.inner (gamma true t) (deriv (gamma true) t) (deriv (gamma true) t) = 1)
    (cry : ∀ t ∈ Icc 0 S, N.metric.inner (sigma t) (deriv sigma t) (deriv sigma t) = 1)
    {a b : ℝ} (aHQ : a ≤ b)
    (bte : InjOn (r9 1) (Icc a b))
    (agL : gamma false '' Icc 0 (T false) = r9 1 '' Icc a b)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hfU : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (as2 : 0 < inner ℝ (gamma false 0) (deriv sigma 0))
    (hsub : closure U ⊆ ap4)
    (v0 vj v1 : Euler.ali R.coordinates R.basis)
    (hv0 : v0.1 = gamma false 0) (hvj : vj.1 = gamma false (T false))
    (hv1 : v1.1 = gamma true (T true)) :
    Real.pi / 2 - aMs N.metric N.connection 1 a b ≤
      ∫ x in closure U, N.connection.aF x / 2 ∂N.metric.e6 := by
  classical
  let Q (i : Fin R.count) := N.metric.fbu
    (awf (R.coordinates i) (R.basis i))
    (ce0 (R.coordinates i) (R.basis i) (R.yF i))
    (cyV (R.coordinates i) (R.basis i) (R.smooth i))
  have hnorm : ‖gamma false 0‖ = 1 := by
    have hp : gamma false 0 ∈ r9 1 '' Icc a b := by
      rw [← agL]
      exact ⟨0, ⟨le_rfl, (hT false).le⟩, rfl⟩
    obtain ⟨t, _, ht⟩ := hp
    rw [← ht, bg7]
  have uK9 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (T true)) : deriv (gamma true) t ≠ 0 := by
    intro hz
    have hu := hunit t (Ioo_subset_Icc_self ht)
    simp only [hz, map_zero] at hu
    norm_num at hu
  have bFv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) S) : deriv sigma t ≠ 0 := by
    intro hz
    have hu := cry t (Ioo_subset_Icc_self ht)
    simp only [hz, map_zero] at hu
    norm_num at hu
  have h9m (e : Bool) : ∀ t ∈ Ioo (0 : ℝ) (T e), deriv (gamma e) t ≠ 0 := by
    cases e
    · exact l7
    · exact uK9
  have acn := uLa
    N R Q gamma sigma T hg hs hT hS oM hinj hsi hstart j6 hjoin hreg aks
    hab has hbs h9m bFv cfT horth hU hV hUV hfU hfV hclosure aNL
    hnorm as2 hsub v0 v1 hv0 hv1
  let eta (e : Bool) := if e then sigma else gamma true
  let L (e : Bool) := if e then S else T true
  have he (e : Bool) : Qa ℝ ∞ (eta e) := by
    cases e
    · exact hg true
    · exact hs
  have bPc (e : Bool) : N.metric.og (eta e) (Icc 0 (L e)) := by
    cases e
    · exact ow
    · exact eND
  have hei (e : Bool) : InjOn (eta e) (Icc 0 (L e)) := by
    cases e
    · exact hinj true
    · exact hsi
  have dAK (e : Bool) : ∀ t ∈ Icc 0 (L e),
      N.metric.inner (eta e t) (deriv (eta e) t) (deriv (eta e) t) = 1 := by
    cases e
    · exact hunit
    · exact cry
  have alR (p : Fin R.count × Fin 3)
      (hp : ∀ q : Fin R.count × Fin 3,
        au9 R.face q.1 q.2 = au9 R.face p.1 p.2 → q = p) :
      ((R.face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆
        r9 1 '' Icc a b ∨
      ∃ e, ((R.face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆ eta e '' Icc 0 (L e) := by
    rcases oGM R gamma sigma T
        (fun e => (hg e).continuous) hs.continuous hab has hbs hU hV hUV hfU hfV
        v0 vj v1 hv0 hvj hv1 p hp with hc | hc | hc
    · exact Or.inl (hc.trans agL.subset)
    · exact Or.inr ⟨false, hc⟩
    · exact Or.inr ⟨true, hc⟩
  have aqn := oGN N R Q
    aHQ bte eta L he bPc hei dAK alR
  linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
open Classical in
theorem uNM
    (N : ajz) {U V : Set d6}
    (R : bLO (closure U))
    (Q : ∀ i, RiemannianMetric.a5j N.metric
      (awf (R.coordinates i) (R.basis i)))
    {base alpha beta : ℝ → d6} {D A B : ℝ}
    (hc : Qa ℝ ∞ base) (ha : Qa ℝ ∞ alpha) (hb : Qa ℝ ∞ beta)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hci : InjOn base (Icc 0 D)) (hai : InjOn alpha (Icc 0 A))
    (hbi : InjOn beta (Icc 0 B))
    (cHR : ∀ t ∈ Ioo 0 D, deriv base t ≠ 0)
    (bfC : ∀ t ∈ Ioo 0 A, deriv alpha t ≠ 0)
    (bi5 : ∀ t ∈ Ioo 0 B, deriv beta t ≠ 0)
    (bqE : base 0 = alpha 0) (bqF : base D = beta 0)
    (nZ : alpha A = beta B)
    (aM6 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base s = alpha t → s = 0 ∧ t = 0)
    (aO8 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base s = beta t → s = D ∧ t = 0)
    (ao6 : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, alpha s = beta t → s = A ∧ t = B)
    (cfT : deriv base 0 ≠ 0) (eMt : deriv base D ≠ 0)
    (bvA : N.metric.inner (base 0) (deriv base 0) (deriv alpha 0) = 0)
    (ffu : N.metric.inner (base D) (deriv base D) (deriv beta 0) = 0)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (bz3 : ‖base 0‖ = 1) (eMP : ‖base D‖ = 1)
    (bvB : 0 < inner ℝ (base 0) (deriv alpha 0))
    (fMc : 0 < inner ℝ (base D) (deriv beta 0))
    (hsub : closure U ⊆ ap4)
    (v0 v1 vT : Euler.ali R.coordinates R.basis)
    (hv0 : v0.1 = base 0) (hv1 : v1.1 = base D) (hvT : vT.1 = alpha A) :
    avo N.metric R.coordinates R.basis vT.1 ≤
      (∫ x in closure U, N.connection.aF x / 2 ∂N.metric.e6) +
        ∑ p : Fin R.count × Fin 3, if ∀ q : Fin R.count × Fin 3,
            au9 R.face q.1 q.2 = au9 R.face p.1 p.2 → q = p then
          a31 N.connection (R.coordinates p.1) (R.basis p.1)
            (Q p.1) (p.2 + 1) ((p.2 + 1) + 1) else 0 := by
  classical
  let _ := Fintype.ofFinite (Euler.ali R.coordinates R.basis)
  let _ : Nonempty (Fin R.count) := by
    obtain ⟨⟨i, _⟩, _⟩ := v0.2
    exact ⟨i⟩
  let gamma (e : Bool) := if e then beta else base
  let T (e : Bool) := if e then B else D
  have hg (e : Bool) : ContinuousOn (gamma e) (Icc 0 (T e)) := by
    cases e
    · exact hc.continuous.continuousOn
    · exact hb.continuous.continuousOn
  have hT (e : Bool) : 0 < T e := by
    cases e
    · exact hD
    · exact hB
  have hgi (e : Bool) : InjOn (gamma e) (Icc 0 (T e)) := by
    cases e
    · exact hci
    · exact hbi
  have hba : ∀ s ∈ Icc 0 B, ∀ t ∈ Icc 0 A, beta s = alpha t → s = B ∧ t = A := by
    intro s hs t ht he
    exact (ao6 t ht s hs he.symm).symm
  obtain ⟨loop, hl, he, hi, himage⟩ := oGF gamma alpha T
    hg ha.continuous.continuousOn hT hA hgi hai bqE.symm nZ bqF
    aO8 aM6 hba
  change loop '' Icc (0 : ℝ) 2 = base '' Icc 0 D ∪ beta '' Icc 0 B ∪
    alpha '' Icc 0 A at himage
  have d60 : loop '' Icc (0 : ℝ) 2 = frontier U :=
    himage.trans (cW.trans (by ac_rfl)).symm
  have htrace : frontier (⋃ i, (R.face i).carrier) = loop '' Icc (0 : ℝ) 2 := by
    rw [R.cover, (caC hU hV hUV hfV.symm).2, d60]
  have hgb := h9n R.face R.coordinates R.basis
    R.smooth R.yF R.source R.carrier R.boundary R.intersections
    R.bmb (by norm_num : (0 : ℝ) < 2) hl he hi htrace N.connection Q
  have aB6 (v : Euler.ali R.coordinates R.basis) :
      (if v.1 ∈ loop '' Icc (0 : ℝ) 2 then Real.pi else 2 * Real.pi) =
        (if v.1 ∈ frontier U then Real.pi else 2 * Real.pi) := by
    by_cases hv : v.1 ∈ frontier U
    · have hvl : v.1 ∈ loop '' Icc (0 : ℝ) 2 := by rwa [d60]
      simp only [if_pos hv, if_pos hvl]
    · have hvl : v.1 ∉ loop '' Icc (0 : ℝ) 2 := by rwa [d60]
      simp only [if_neg hv, if_neg hvl]
  simp_rw [aB6] at hgb
  rw [R.cover] at hgb
  have aDz := uNF R N.metric hc ha hb hD hA hB
    hci hai hbi cHR bfC bi5 bqE bqF nZ aM6 aO8 ao6 cfT eMt
    bvA ffu hU hV hUV cW hfV bz3 eMP bvB fMc hsub
    v0 v1 vT hv0 hv1 hvT
  have atM := h9o
    R.face R.coordinates R.basis R.source R.carrier R.boundary R.bmb
    R.intersections hU hV hUV hfV.symm hclosure R.cover aNL
  have fe3 : (1 : ℝ) ≤ (Nat.card (Euler.ali R.coordinates R.basis) : ℝ) -
      Nat.card (aSA R.face) + Nat.card (Fin R.count) := by exact_mod_cast atM
  have fLi := mul_le_mul_of_nonneg_left fe3
    (show 0 ≤ 4 * Real.pi by positivity)
  dsimp only at hgb aDz
  have ajC := fLi.trans_eq hgb.symm
  let curvature := ∫ x in closure U, N.connection.aF x ∂N.metric.e6
  let turning := ∑ p : Fin R.count × Fin 3, if ∀ q : Fin R.count × Fin 3,
      au9 R.face q.1 q.2 = au9 R.face p.1 p.2 → q = p then
    a31 N.connection (R.coordinates p.1) (R.basis p.1)
      (Q p.1) (p.2 + 1) ((p.2 + 1) + 1) else 0
  let defects := ∑ v : Euler.ali R.coordinates R.basis,
    ((if v.1 ∈ frontier U then Real.pi else 2 * Real.pi) -
      avo N.metric R.coordinates R.basis v.1)
  have eIu : 4 * Real.pi * 1 ≤ curvature + 2 * turning + 2 * defects := by
    convert ajC using 1
    · rfl
    · congr 2
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> rfl
  change defects = 2 * Real.pi -
    avo N.metric R.coordinates R.basis vT.1 at aDz
  rw [integral_div]
  change avo N.metric R.coordinates R.basis vT.1 ≤
    curvature / 2 + turning
  linarith only [eIu, aDz]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
  {P : oY.ac5 F circumference}
  {Q : oY.ac5 P.flow auxiliary} {time : ℝ}
  {ad9 agM : ℝ → P.charts.Point}
  {A : agw (P.flow.metric time) ad9 agM} {r epsilon : ℝ}
theorem uyb
    (S : cz4 P Q time ad9 agM A r epsilon)
    (htime : time ∈ Icc a b) (hr : 0 < r)
    (hC2 : ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) 2 S.separated.minimum.map
      {p : aW | p 1 ∈ Icc (0 : ℝ) 1})
    {eta : ℝ} (jh : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 4 ∧
      ∀ width : ℝ, 0 < width → width < delta →
        la4 Q.flow time S.separated.minimum.map r eta width ∧
        |aik Q.flow (fun y _ => S.separated.minimum.map (g8 y width)) time -
          aik P.flow (fun y _ => ad9 y) time| < eta + epsilon / 2 ∧
        |aik Q.flow (fun y _ => S.separated.minimum.map (g8 y (1 - width))) time -
          aik P.flow (fun y _ => agM y) time| < eta + epsilon / 2 := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  let B := S.separated.minimum
  let c0 := anB Q (Q.circle.quotient 0) ∘ S.approximation.first
  let c1 := anB Q (Q.circle.quotient S.separated.offset) ∘ S.approximation.second
  have hc0 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 ((n + 1) + 1)) 2 c0 :=
    S.a9X.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hc1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 ((n + 1) + 1)) 2 c1 :=
    S.eNi.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hp0 : Function.Periodic c0 c9 :=
    S.approximation.jwe.comp (anB Q (Q.circle.quotient 0))
  have hp1 : Function.Periodic c1 c9 :=
    S.approximation.jwf.comp
      (anB Q (Q.circle.quotient S.separated.offset))
  have hb0 : (fun y => B.map (g8 y 0)) =
      c0 ∘ S.separated.eNj.map := funext B.bFl
  have hb1 : (fun y => B.map (g8 y 1)) =
      c1 ∘ S.separated.feL.map := funext B.bLx
  have d5u := oB9 B S.separated.gu3
    (fun p hp => (S.separated.gu4 p hp).2.2)
      (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  have jwn := oB9 B S.separated.gu3
    (fun p hp => (S.separated.gu4 p hp).2.2)
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have oCa : ∀ x, jV (n := (n + 1) + 1)
      (c0 ∘ S.separated.eNj.map) x ≠ 0 := by
    rwa [hb0] at d5u
  have uyk : ∀ x, jV (n := (n + 1) + 1)
      (c1 ∘ S.separated.feL.map) x ≠ 0 := by
    rwa [hb1] at jwn
  have uyl := la0 Q.flow htime hc0 hp0 S.h8x
    S.separated.eNj S.separated.jwp oCa
  have uym := la0 Q.flow htime hc1 hp1 S.jwk
    S.separated.feL S.separated.la6 uyk
  have hlen0 : aik Q.flow (fun y _ => B.map (g8 y 0)) time =
      aik Q.flow (fun y _ => c0 y) time := by
    simpa only [B.bFl, c0, Function.comp_apply] using uyl.1
  have cOM : aik Q.flow (fun y _ => B.map (g8 y 1)) time =
      aik Q.flow (fun y _ => c1 y) time := by
    simpa only [B.bLx, c1, Function.comp_apply] using uym.1
  have atN : r / 2 < aik Q.flow (fun y _ => B.map (g8 y 0)) time := by
    rw [hlen0]
    exact S.jwi
  have uyn := uxN Q.flow htime hc0 hp0 S.h8x
    S.separated.eNj S.separated.jwp oCa S.jwh
  have aqn : ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
      akH Q.flow (fun y _ => B.map (g8 y 0)) time alpha beta ≤ r / 2 →
      aNF Q.flow (fun y _ => B.map (g8 y 0)) time alpha beta <
        (3 / 400 : ℝ) := by
    simpa only [B.bFl, c0, Function.comp_apply] using uyn
  obtain ⟨delta, hdelta, aiw, aIF⟩ := ux4 Q.flow htime
    hC2 S.separated.clj (fun s _ x => B.periodic x s) d5u jwn hr atN aqn jh
  refine ⟨delta, hdelta, aiw, ?_⟩
  intro width oT cQ
  have T := aIF width oT cQ
  refine ⟨T, ?_, ?_⟩
  · have iJ : |aik Q.flow (fun y _ => B.map (g8 y width)) time -
        aik Q.flow (fun y _ => c0 y) time| < eta := by
      have h := T.jwl
      change |aik Q.flow (fun y _ => B.map (g8 y width)) time -
        aik Q.flow (fun y _ => B.map (g8 y 0)) time| < eta at h
      exact hlen0 ▸ h
    exact (abs_sub_le _ (aik Q.flow (fun y _ => c0 y) time) _).trans_lt
      (add_lt_add iJ S.jwl)
  · have iJ : |aik Q.flow (fun y _ => B.map (g8 y (1 - width))) time -
        aik Q.flow (fun y _ => c1 y) time| < eta := by
      have h := T.jwm
      change |aik Q.flow (fun y _ => B.map (g8 y (1 - width))) time -
        aik Q.flow (fun y _ => B.map (g8 y 1)) time| < eta at h
      exact cOM ▸ h
    exact (abs_sub_le _ (aik Q.flow (fun y _ => c1 y) time) _).trans_lt
      (add_lt_add iJ S.jwm)
end PoincareMT.M64.aES
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
open a0P
theorem v53
    (P : aXn.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
            [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
            [SecondCountableTopology M] [ConnectedSpace M]
            (K : oz 3 M),
            ¬ aWx K → IsCompact (univ : Set M) →
            (∀ t : ℝ, t ≤ 0 → bTx K t) →
              cbz K epsilon C := by
  classical
  obtain ⟨c9i, hD, hS6, eSm⟩ :=
    wbH P
  obtain ⟨baE, hG, _, ahv⟩ :=
    wbF P
  refine ⟨min c9i baE, lt_min hD hG, ?_⟩
  intro epsilon hepsilon hε
  have hεD := hε.trans (min_le_left _ _)
  have hεG := hε.trans (min_le_right _ _)
  obtain ⟨C, D, hC, hD, hcases⟩ := eSm epsilon hepsilon hεD
  let B : ℝ := max D (c16 C)
  have hB : 0 < B := hD.trans_le (le_max_left _ _)
  obtain ⟨Cg, hCg, apj⟩ :=
    wa6 P hB
  refine ⟨max Cg C, hCg.trans_le (le_max_left _ _), ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K aLq hcompact mo
  letI : CompactSpace M := isCompact_univ_iff.mp hcompact
  have hscalar (x : M) : 0 < (K.flow.connection 0).aF x := by
    obtain ⟨A⟩ := P.normalization M K x 0 le_rfl
    exact A.baS ▸ A.iO
  have cQ {a : ℝ} (ha : a ≤ B)
      (hbound : ∀ x : M, au4 (K.flow.metric 0) univ <
        a * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ)) :
      cbz K epsilon (max Cg C) := by
    obtain ⟨G⟩ := apj K aLq hcompact (fun x =>
      (hbound x).trans_le (mul_le_mul_of_nonneg_right ha
        (Real.rpow_nonneg (hscalar x).le _)))
    exact .gCt (G.bkZ hCg (le_max_left _ _) hscalar)
  have hno : aRm K :=
    K.pcU 0
      (mo 0 le_rfl)
  rcases hcases K aLq hcompact hno with hbound | hcover
  · exact cQ (le_max_left _ _) hbound
  by_cases htwo : ∀ x : M, au4 (K.flow.metric 0) univ <
      c16 C * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ)
  · exact cQ (le_max_right _ _) htwo
  have au7 : epsilon ≤ 1 / 200 := (hεD.trans hS6).trans (by norm_num)
  let H := pcV K hepsilon au7 hC hcover
  have ad6 : ∀ A ∈ H.caps, ∀ x ∈ A.carrier, x ∉ A.core →
      ∃ N : amh K 0 H.epsilon, N.center = x := fun _ hA => hA.2.2
  have abo : ∃ p : M, c16 H.aan *
      (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ) ≤
        au4 (K.flow.metric 0) univ := by
    obtain ⟨p, hp⟩ := not_forall.mp htwo
    exact ⟨p, le_of_not_gt hp⟩
  obtain ⟨_, _, _, _, S, _, _, aR7⟩ :=
    ahv K H rfl rfl ad6 hεG hcompact abo
  refine .eR0 (S.bkZ (le_max_right _ _)) (mo 0 le_rfl)
    (P.jKN K hcompact aLq) ?_
  intro x
  by_cases h₁ : x ∈ S.as9.cap.core
  · exact Or.inl h₁
  by_cases h₂ : x ∈ S.azi.cap.core
  · exact Or.inr (Or.inl h₂)
  exact Or.inr (Or.inr (aR7 x h₁ h₂))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
theorem wcB
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 1000 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
            [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
            [SecondCountableTopology M] [ConnectedSpace M]
            (K : oz 3 M),
            ¬ aWx K → IsCompact (univ : Set M) →
            Nonempty (lCk K C) ∨
            (∃ A B : nJ (K.flow.metric 0),
              A.epsilon = epsilon ∧ B.epsilon = epsilon ∧
              A.aan ≤ C ∧ B.aan ≤ C ∧
              ∃ S : dcm K 0 epsilon C,
                S.as9.cap.core = A.core ∧ S.azi.cap.core = B.core ∧
                ∀ x : M, x ∉ S.as9.cap.core → x ∉ S.azi.cap.core →
                  ∃ N : amh K 0 epsilon, N.center = x) := by
  classical
  obtain ⟨c9i, hD, hS6, eSm⟩ :=
    wgi P
  obtain ⟨baE, hG, in9, ahv⟩ :=
    wdC P
  refine ⟨min c9i baE, lt_min hD hG,
    (min_le_right _ _).trans in9, ?_⟩
  intro epsilon hepsilon hε
  have hεD := hε.trans (min_le_left _ _)
  have hεG := hε.trans (min_le_right _ _)
  obtain ⟨C, D, hC, _, hcases⟩ := eSm epsilon hepsilon hεD
  let B := max C (max D (c16 C))
  have hCB : C ≤ B := le_max_left _ _
  have hDB : D ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have wgj : c16 C ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, hC.trans_le hCB, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K aLq hcompact
  have cQ {a : ℝ} (ha : a ≤ B)
      (hbound : ∀ x : M, au4 (K.flow.metric 0) univ <
        a * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ)) :
      Nonempty (lCk K B) := by
    refine ⟨{
      component := jKN P K hcompact aLq
      esQ := ?_ }⟩
    intro x
    obtain ⟨A⟩ := P.normalization M K x 0 le_rfl
    have hx : 0 < (K.flow.connection 0).aF x := A.baS ▸ A.iO
    exact (hbound x).trans_le (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hx.le _))
  rcases hcases K aLq hcompact
      (pd3 P K hcompact) with hbound | hcover
  · exact Or.inl (cQ hDB hbound)
  by_cases htwo : ∀ x : M, au4 (K.flow.metric 0) univ <
      c16 C * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ)
  · exact Or.inl (cQ wgj htwo)
  have au7 : epsilon ≤ 1 / 200 := (hεD.trans hS6).trans (by norm_num)
  let H := pcV K hepsilon au7 hC hcover
  have ad6 : ∀ A ∈ H.caps, ∀ x ∈ A.carrier, x ∉ A.core →
      ∃ N : amh K 0 H.epsilon, N.center = x :=
    fun _ hA => hA.2.2
  have abo : ∃ p : M, c16 H.aan *
      (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ) ≤
        au4 (K.flow.metric 0) univ := by
    obtain ⟨p, hp⟩ := not_forall.mp htwo
    exact ⟨p, le_of_not_gt hp⟩
  obtain ⟨A, hA, E, hE, S, hSA, hSE, aR7⟩ :=
    ahv K H rfl rfl ad6 hεG hcompact abo
  exact Or.inr ⟨A, E, hA.1, hE.1, hA.2.1.trans hCB, hE.2.1.trans hCB,
    S.bkZ hCB, hSA, hSE, aR7⟩
end PoincareMT.a0P
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter PoincareMT.adN
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv.bL7
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
  {H : adv E} {T : ∀ k, aqf (H.segment k)}
  {A1 : ℝ} {hA1 : 0 < A1} {phi : ℕ → ℕ}
  {G : asG
    (fun k => H.apK T A1 (phi k))
    (fun k => H.aAk T A1 hA1 (phi k))}
  {q : G.f9.carrier} {a : ℝ}
  (D : bL7 H T A1 hA1 phi G q a)
def if2 (k : ℕ) : D.aUA → ak9 (D.b9 k) :=
  fun x => D.fOZ k ⟨x.val, D.dRE x.property⟩
set_option maxHeartbeats 1400000 in
theorem oUt (k : ℕ) :
    letI := D.bje.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (D.if2 k) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let := D.bje.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let e : D.aUA → H.aJJ T A1 (D.bfP k) :=
    fun x => G.embedding (k + D.offset) ((extChartAt (𝓡 3) q).symm x.val)
  have he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e := by
    apply G.oPB q (k + D.offset)
      D.aUA D.bje
    · exact D.dRE.trans (Metric.ball_subset_closedBall.trans D.target)
    · exact (image_mono (D.dRE.trans
        Metric.ball_subset_closedBall)).trans (D.exhaustion k)
  have w7 : ∀ x : D.aUA, (e x).val.val ∈ (D.b9 k).carrier :=
    fun x => D.jDf k ⟨x.val, D.dRE x.property⟩
  exact zS.ifz (D.b9 k)
    D.aUA D.bje (fun x => (e x).val.val)
    (H.jDc T A1 (D.bfP k)
      D.aUA D.bje e he) w7
def cmh (k : ℕ) : EuclideanSpace ℝ (Fin 3) → ak9 (D.b9 k) :=
  aeT (fun _ : Unit => D.aUA) (fun _ => D.bje)
    (i := ()) (D.if2 k)
theorem oUu (k : ℕ) :
    EqOn (D.cmh k) (D.parametrization k) D.aUA := by
  intro x hx
  calc
    D.cmh k x = D.if2 k ⟨x, hx⟩ :=
      a6H (fun _ : Unit => D.aUA)
        (fun _ => D.bje) (D.if2 k) ⟨x, hx⟩
    _ = D.fOZ k ⟨x, D.dRE hx⟩ := rfl
    _ = D.parametrization k x :=
      (D.oUd k ⟨x, D.dRE hx⟩).symm
set_option maxHeartbeats 1400000 in
theorem oUy (k : ℕ) (t : ℝ) :
    EqOn (((D.bhu k).metric t).c7 (D.cmh k))
      (((D.bhu k).metric t).c7 (D.parametrization k))
      D.aUA := by
  intro x hx
  have iJ : D.cmh k =ᶠ[𝓝 x] D.parametrization k := by
    filter_upwards [D.bje.mem_nhds hx] with y hy
    exact D.oUu k hy
  exact ((D.bhu k).metric t).esS₉₉ iJ
end PoincareMT.nF.adv.bL7
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 3200000 in
theorem vk9 :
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
          ∀ (_D0 : aO G.adP) (q : G.f9.carrier)
            (sigma : ℕ → ℕ), StrictMono sigma →
            ∀ (J : ∀ k, d9
              ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.metric
                (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time)),
              (∀ k, (J k).epsilon = epsilon) →
              (∀ k, (J k).center = (G.embedding (sigma k) q).val.val) →
              ∀ (f : ℕ → aZ → ℝ),
                (∀ k, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f k)) →
                (∀ k z, |f k z| < epsilon⁻¹ / 32) →
                (∀ᶠ k in atTop,
                  (H.aGj W.iG (W.ac2 (G.subsequence (sigma k)))).val ∈
                    range (fun z =>
                    ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
                        (z, f k z)) ∧
                  (J k).center ∉
                    ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                      (f k)) →
                ∀ aSa : ℝ, 0 < aSa →
                  (∀ᶠ k in atTop, aSa ≤ Real.sqrt
                    ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.scalar
                      ⟨(E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time,
                        (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).basepoint⟩) *
                          (J k).scale) →
                  ∃ eta : ℝ, 0 < eta ∧ eta < W.radius ∧ ∀ᶠ k in atTop,
                    ∀ x ∈ (J k).carrier,
                      |((J k).dD x).2| ≤ 3 * epsilon⁻¹ / 4 →
                      ∃ hx : x ∈ (W.iG
                        (W.ac2 (G.subsequence (sigma k)))).aeb,
                        ((H.aAj W.iG (W.ac2 (G.subsequence (sigma k)))).edist
                          (H.aGj W.iG (W.ac2 (G.subsequence (sigma k))))
                          ⟨x, hx⟩).toReal < W.radius - eta := by
  classical
  obtain ⟨bg9, hCpos, _, mD⟩ := vla.{u}
  obtain ⟨avU, aAO, _, aDB⟩ := oUg.{u}
  obtain ⟨byq, aIi, _, yP⟩ := oT1.{u}
  obtain ⟨bFO, bxp, _, jg⟩ := oTY.{u}
  obtain ⟨aLY, aja, _, aao⟩ := oT6.{u}
  refine ⟨min (1 / 10000) (min bg9 (min avU (min byq
    (min bFO aLY)))),
    lt_min (by norm_num) (lt_min hCpos (lt_min aAO (lt_min aIi (lt_min bxp aja)))),
    min_le_left _ _, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q sigma oO J oQ hcenter f hf hbound ae0 aSa bhb hfloor
  have dnS : epsilon ≤ (1 / 10000 : ℝ) := hepsilon.trans (min_le_left _ _)
  have oUh := hepsilon.trans (min_le_right _ _)
  have vlb : epsilon ≤ bg9 := oUh.trans (min_le_left _ _)
  have oUi := oUh.trans (min_le_right _ _)
  have eP0 : epsilon ≤ avU := oUi.trans (min_le_left _ _)
  have lpV := oUi.trans (min_le_right _ _)
  have lpW : epsilon ≤ byq := lpV.trans (min_le_left _ _)
  have vlc : epsilon ≤ bFO :=
    lpV.trans ((min_le_right _ _).trans (min_le_left _ _))
  have dQm : epsilon ≤ aLY :=
    lpV.trans ((min_le_right _ _).trans (min_le_right _ _))
  let nu := fun k => W.ac2 (G.subsequence (sigma k))
  let s0 : ℝ := (4 * max C 2)⁻¹
  have hA : 0 < epsilon⁻¹ := inv_pos.mpr ((oQ 0) ▸ (J 0).epsilon_pos)
  have hB : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  have hs0 : 0 < s0 := by dsimp only [s0]; positivity
  have abo : (7 / 4 : ℝ) * s0 * epsilon⁻¹ ≤ W.radius := aao H dQm W
  let eta : ℝ := min (s0 * epsilon⁻¹ / 8) (3 * aSa * epsilon⁻¹ / 32) / 2
  have hmin : 0 < min (s0 * epsilon⁻¹ / 8) (3 * aSa * epsilon⁻¹ / 32) := by positivity
  have jh : 0 < eta := by dsimp only [eta]; positivity
  have a0o : eta < s0 * epsilon⁻¹ / 8 := (half_lt_self hmin).trans_le (min_le_left _ _)
  have feG : eta < 3 * aSa * epsilon⁻¹ / 32 :=
    (half_lt_self hmin).trans_le (min_le_right _ _)
  refine ⟨eta, jh, by nlinarith only [a0o, abo, mul_pos hs0 hA], ?_⟩
  have vld := mD H W vlb G D0 q sigma oO J oQ hcenter f hf hbound ae0
  have hsep := aDB H W eP0 G D0 q sigma oO J oQ hcenter
  have hnu : StrictMono nu := W.eP1.comp
    (G.ahP.comp oO)
  obtain ⟨B, _, bBJ⟩ := H.jDg
    W.iG W.radius W.radius_pos W.ac2 G D0 {q} isCompact_singleton
  have dnT : ∀ᶠ k in atTop,
      (H.bCQ (nu k)).aF (J k).center ≤ B := by
    filter_upwards [oO.tendsto_atTop.eventually bBJ] with k hk
    rw [hcenter]
    exact (le_abs_self _).trans (hk q (mem_singleton q))
  have hterm := yP H W.iG lpW nu hnu J oQ B dnT
  have yJ : ∀ᶠ k in atTop,
      1 / ((G.subsequence (sigma k) : ℝ) + 1) < aSa * epsilon⁻¹ / 32 :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (G.ahP.comp oO).tendsto_atTop).eventually
        (gt_mem_nhds (by positivity))
  filter_upwards [vld, hsep, hterm, ae0, hfloor, yJ]
    with k vlf lpX ifX jDh lpY d8x
  let T := W.iG (nu k)
  have fhu : (J k).center ∈ (T.aeb : Set _) := by
    rw [hcenter]
    exact (G.embedding (sigma k) q).val.property
  have lpZ : (J k).scale ≤ (101 / 100 : ℝ) * (T.list.node 0).2.scale := by
    have hh := jg H W.iG vlc (nu k) (J k) fhu
    have hzero := H.fhq (nu k) (T.list.node 0).2
      T.dnR.2.2
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr (H.aez (nu k)))).mp
    nlinarith only [hh, hzero]
  have abC := T.oTR dnS (f k) (hf k).continuous
    (hbound k) (J k) (oQ k) lpZ fhu jDh.2 ifX
  intro x hx ju
  have hxT : x ∈ T.aeb := by
    apply abC
    exact ⟨(J k).dD x, ⟨mem_univ _, abs_le.mp ju⟩,
      (J k).aif hx⟩
  refine ⟨hxT, ?_⟩
  let xU : T.aeb := ⟨x, hxT⟩
  by_cases hdisjoint : Disjoint
      (range (fun z => (T.list.node 0).2.cO (z, f k z))) (J k).lK
  · obtain ⟨lp0, height, hcont, hzero, hb, hp⟩ := vlf hdisjoint
    have hpT : (W.cmg (G.subsequence (sigma k))).val ∈
        (T.aeb : Set _) := (W.cmg (G.subsequence (sigma k))).property
    rw [T.etD] at hpT
    obtain ⟨i, hi, hpP⟩ := mem_iUnion₂.mp hpT
    have aaD : (i : ℤ) ∈ T.list.active := by
      have hi' := Finset.mem_range.mp hi
      change 0 ≤ (i : ℤ) ∧ (i : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
      omega
    have hPJ := (lpX (T.list.node (i : ℤ)).2
      ((T.list.cgy aaD).trans_le eP0) hpP).2
    have aSL : (W.cmg (G.subsequence (sigma k))).val ∉ (J k).carrier :=
      fun hh => Set.disjoint_left.mp hPJ hpP hh
    have bsp := H.vjX W.iG (nu k)
      dnS (f k) (hf k).continuous (hbound k) (J k) (oQ k) lpZ ifX
      (W.cmg (G.subsequence (sigma k))) xU hx ju aSL lp0
      height hcont hzero hb hp
    have hreal := ENNReal.toReal_mono
      (H.ePX W.iG (nu k) _ _) bsp
    have bSY := (J k).iO
    rw [ENNReal.toReal_add (H.ePX W.iG (nu k) _ _)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at hreal
    have vlg := mul_le_mul_of_nonneg_right lpY hA.le
    have vlh := W.jDa (G.subsequence (sigma k))
    nlinarith only [hreal, vlg, vlh, d8x, feG]
  · have nZ := Set.not_disjoint_iff_nonempty_inter.mp hdisjoint
    have tO := H.vjI W.iG (nu k)
      dnS (f k) (hf k).continuous (hbound k) (J k) (oQ k) lpZ ifX
      nZ xU hx ju
    have hreal := ENNReal.toReal_lt_of_lt_ofReal tO
    nlinarith only [hreal, abo, a0o]
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
open iG PoincareMT.Proofs.nF.bFS PoincareMT.Proofs.nF.aUz
set_option maxHeartbeats 2400000 in
theorem vme :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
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
          ∀ D₀ : aO G.adP, ∃ j : ℕ, ∀ᶠ k in atTop,
            j ≤ k ∧ ∃ N : d9 G.adP,
              N.epsilon = 3 * epsilon / 2 ∧ N.center = G.base ∧
              N.scale = (4 * max C 2)⁻¹ ∧ N.connection = D₀ ∧
              N.carrier ⊆ G.exhaustion j ∧ ∀ z : e8,
                N.cO z =
                  (H.aD8 W.iG W.radius W.radius_pos
                    W.ac2 G k).symm
                      (((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.cO
                        z) := by
  obtain ⟨baE, bbN, c9O, apj⟩ := vmm.{u}
  obtain ⟨cIl, hEpos, _, yJ⟩ := vmg.{u}
  refine ⟨min baE cIl, lt_min bbN hEpos,
    (min_le_left _ _).trans c9O, ?_⟩
  intro epsilon C A E H hepsilon W G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀
  have oUE := hepsilon.trans (min_le_left _ _)
  have vmn := hepsilon.trans (min_le_right _ _)
  obtain ⟨j, hj⟩ := apj H oUE W G D₀
  have aYS : 0 < epsilon :=
    (H.segment 0).byi ▸ (H.segment 0).cover.epsilon_pos
  let eta := 3 * epsilon / 2
  let m := ⌊eta⁻¹⌋₊
  let s₀ := (4 * max C 2)⁻¹
  have byr : epsilon < eta := by dsimp only [eta]; linarith
  have jh : 0 < eta := aYS.trans byr
  have dnW : eta < 1 / 2 := by dsimp only [eta]; linarith [oUE.trans c9O]
  have a2D : 1 ≤ m := (Nat.one_le_floor_iff _).mpr
    ((one_le_inv₀ jh).mpr (by linarith))
  obtain ⟨n, hnm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hn : n + 1 ≤ ⌊epsilon⁻¹⌋₊ := by
    have horder : m ≤ ⌊epsilon⁻¹⌋₊ := ifl aYS byr.le
    omega
  have hs₀ : 0 < s₀ := by
    have hC : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
    dsimp only [s₀]
    positivity
  obtain ⟨delta, hdelta, cmi⟩ :=
    jCH aYS byr
  obtain ⟨rho, jD, z8⟩ := jCF m hdelta
  let L := avt.symm.toContinuousLinearMap
  let F := s₀⁻¹ ^ 2 * (max 1 ‖L‖) ^ m
  have hF : 0 < F := by
    have hmax : 0 < max 1 ‖L‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact mul_pos (pow_pos (inv_pos.mpr hs₀) 2) (pow_pos hmax m)
  obtain ⟨K, hK⟩ := yJ H vmn W G n hn (rho / F) (div_pos jD hF)
  refine ⟨j, ?_⟩
  filter_upwards [hj, eventually_ge_atTop K] with k hk hkK
  obtain ⟨hjk, V, hcenter, jg, aeS, o7, hmap⟩ := hk
  let i := W.ac2 (G.subsequence k)
  let N := ((W.iG i).list.node 0).2
  let Q := (E (i + H.shift)).flow.scalar
    ⟨(E (i + H.shift)).time, (E (i + H.shift)).basepoint⟩
  have hQ : 0 < Q := H.aez i
  have b1r : N.epsilon = epsilon := (W.iG i).dBY.1
  have ePv : Q * N.scale ^ 2 = V.scale ^ 2 := by
    rw [jg]
    exact H.lqe W.iG i
  let S : abl := fun z v w =>
    N.scale⁻¹ ^ 2 * oP ((E (i + H.shift)).flow.metric
      (E (i + H.shift)).time) N.cO z v w
  have hsource : acF epsilon 0 S := by
    have h := N.aj0.close
    rw [b1r] at h
    exact h
  have lZ : acF eta 0 V.tensor := by
    apply cmi 0 (by norm_num) V.tensor S hsource V.fhd
    intro z hz
    apply z8 eta V.tensor S V.fhd
      (hsource.1.fOw aYS byr.le) z hz
    intro r hr a b
    have hsN : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [b1r]
      exact cIp aYS byr.le hz
    have h := V.oSh N Q hQ ePv z.1 hz hsN a b r
    have hlocal : V.cO ∘
        (bfN z.1 ∘ awU z.2) =
          cIo
            (H.aD8 W.iG W.radius W.radius_pos W.ac2 G k)
            N z.1 z.2 := by
      funext x
      exact hmap _
    rw [hlocal, jg] at h
    have d7 : ‖iteratedFDeriv ℝ r (fun x =>
        G.adP.c7
          (cIo
            (H.aD8 W.iG W.radius W.radius_pos W.ac2 G k)
            N z.1 z.2) x -
        RiemannianMetric.c7 (M13.ado _ Q hQ)
          (aqY N z.1 z.2) x) 0‖ ≤ rho / F :=
      hK k hkK z hz r (by omega)
    have aoK : ‖L‖ ^ r ≤ (max 1 ‖L‖) ^ m :=
      (pow_le_pow_left₀ (norm_nonneg L) (le_max_right _ _) r).trans
        (pow_le_pow_right₀ (le_max_left _ _) hr)
    have xg : s₀⁻¹ ^ 2 * ‖L‖ ^ r ≤ F :=
      mul_le_mul_of_nonneg_left aoK (sq_nonneg _)
    exact h.trans ((mul_le_mul_of_nonneg_left d7
      (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _))).trans
        ((mul_le_mul_of_nonneg_right xg (div_pos jD hF).le).trans_eq
          (mul_div_cancel₀ rho hF.ne')))
  exact ⟨hjk, V.tod9 lZ, rfl, hcenter, jg, aeS, o7, hmap⟩
end PoincareMT.nF.adv
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e2 : cZ := EuclideanSpace.single 2 1
theorem xbU
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    (hsec : D.ahW) (hcomplete : mC g)
    (hpos : ∀ x, 0 < D.aF x)
    (hreg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D.aF)
    {A H : ℝ} (hA : 0 < A)
    (oR : ∀ x, H ≤ D.aF x →
      ∀ v : TangentSpace (𝓡 3) x, g.inner x v v = 1 →
        |mvfderiv (𝓡 3) D.aF x v| ≤
          A * D.aF x ^ (3 / 2 : ℝ))
    {a : ℝ} (ha : 0 < a) (tW : 16 * H ≤ D.aF (a • e2)) :
    arC g a * Real.sqrt (D.aF (a • e2)) ≤ max 8 (256 * A) := by
  let Q := D.aF (a • e2)
  let L := Q ^ (-1 / 2 : ℝ) / (2 * A)
  have hQ : 0 < Q := hpos _
  have hL : 0 < L := div_pos (Real.rpow_pos_of_pos hQ _) (mul_pos (by norm_num) hA)
  obtain ⟨b, hab, uj⟩ := pAE g hcomplete ha.le hL
  have jg : 2 * L = Q ^ (-1 / 2 : ℝ) / A := by dsimp only [L]; ring
  have hfloor (u : ℝ) (hu : u ∈ Icc a b) :
      Q / 16 ≤ D.aF (u • e2) := by
    apply (w9G g D hpos hreg hA oR tW _).le
    have h := xbV g hL uj u hu
    rwa [jg] at h
  have hbound := xap D nY hsec
    hcomplete ha hab.le (div_pos hQ (by norm_num)) hfloor
  have yT : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
  rcases hbound with cQ | abo
  · have hmul := (le_div_iff₀ (div_pos hQ (by norm_num : (0 : ℝ) < 16))).mp cQ
    have hnorm : (arC g a * Real.sqrt Q) ^ 2 =
        arC g a ^ 2 * Q := by rw [mul_pow, hsq]
    apply le_trans _ (le_max_left _ _)
    change arC g a * Real.sqrt Q ≤ 8
    nlinarith [sq_nonneg (arC g a * Real.sqrt Q - 8)]
  · rw [uj] at abo
    have hpow : Q ^ (-1 / 2 : ℝ) = (Real.sqrt Q)⁻¹ := by
      rw [neg_div, Real.rpow_neg hQ.le, ← Real.sqrt_eq_rpow]
    have heq : Q / 16 * arC g a * L =
        (arC g a * Real.sqrt Q) / (32 * A) := by
      dsimp only [L]
      rw [hpow]
      field_simp [hA.ne', yT.ne']
      nlinarith [congrArg (fun q : ℝ => arC g a * q) hsq]
    rw [heq] at abo
    have hmul := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 32) hA)).mp abo
    exact (show arC g a * Real.sqrt Q ≤ 256 * A by linarith).trans
      (le_max_right _ _)
end PoincareMT.lN.Uniqueness
namespace PoincareMT.agj
open lN.Uniqueness
theorem xbW (P : aov)
    {g₀ : k5} (E : agj g₀) :
    ∃ B H : ℝ, 0 < B ∧ 0 < H ∧ ∀ t ∈ Ico 0 E.flow.base.lifetime,
      ∀ r : ℝ, 0 < r →
      H ≤ (E.flow.connection t).aF (r • EuclideanSpace.single (2 : Fin 3) 1) →
      arC (E.flow.metric t) r *
        Real.sqrt ((E.flow.connection t).aF
          (r • EuclideanSpace.single (2 : Fin 3) 1)) ≤ B := by
  obtain ⟨A, H, hA, hH, hbounds⟩ :=
    lN.aiF.pz0 P E
  refine ⟨max 8 (256 * A), 16 * H, (by positivity), mul_pos (by norm_num) hH, ?_⟩
  intro t ht r hr tW
  exact xbU (E.flow.connection t)
    (E.apb t ht) (E.bk5 t ht) (E.complete t ht)
    (E.ahx ht) (Proofs.M09.b1D P.curvature (E.flow.connection t))
    hA (fun z hz => (hbounds t ht z hz).1) hr tW
end PoincareMT.agj
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem w82
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (q : L.limit.rS.carrier) (j : ℕ)
    (K : Set V) (hK : IsCompact K)
    (hKU : K ⊆ {p | p ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm p ∈ L.exhaustion.space j})
    (r : ℝ) (hr : 0 < r) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    closure ((L.limit.flow.metric 0).ball L.limit.base r) ⊆
      interior ((extChartAt (𝓡 3) q).symm '' K) →
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop,
      let Q := (afJ P E t x ht hR).scale (L.subsequence k)
      let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
      ∀ y ∈ RiemannianMetric.ball
        (M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ)
          (x (L.subsequence k)) (r / 2),
        (M13.aol (E.flow.connection (t (L.subsequence k)))
          Q hQ).aah 1 y ≤ B := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  intro hball
  let c := extChartAt (𝓡 3) (show L.limit.carrier.carrier from q)
  let C : Set L.limit.rS.carrier := c.symm '' K
  have hC : IsCompact C := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm (show L.limit.carrier.carrier from q)).mono
      (fun _ hz => (hKU hz).1))
  have hCU : C ⊆ L.exhaustion.space j := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hKU hp).2
  obtain ⟨B, hB, N, _hjN, hbound⟩ :=
    w83 P E t x ht hR L q j K hK hKU
  obtain ⟨N', _hjN', alI⟩ := lSp
    P E t x ht hR L j C hC hCU (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_ge_atTop (max N N')] with k hk
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (afJ P E t x ht hR).aez (L.subsequence k)
  let g := E.flow.metric (t (L.subsequence k))
  let G : RiemannianMetric 3 cZ := M13.ado g Q hQ
  let phi (z : L.limit.rS.carrier) := ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  have hbase : phi L.limit.base = x (L.subsequence k) := by
    exact congrArg (fun p : (aNe E.flow.base.flow).point => p.2.val)
      (L.ay7 k _)
  have abK := M13.homothety_ball_image g G
    (Diffeomorph.refl (𝓡 3) cZ ∞) Q hQ
    (M13.aNS g Q hQ) (x (L.subsequence k)) ((r / 2) / Real.sqrt Q)
  have hroot : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have aao : Real.sqrt Q * ((r / 2) / Real.sqrt Q) = r / 2 := by
    field_simp
  change id '' g.ball (x (L.subsequence k)) ((r / 2) / Real.sqrt Q) =
    G.ball (x (L.subsequence k)) (Real.sqrt Q * ((r / 2) / Real.sqrt Q)) at abK
  rw [image_id, aao] at abK
  have cQ : (r / 2) / Real.sqrt Q ≤ r / Real.sqrt (Q / (1 - 1 / 2)) := by
    have hden : Q / (1 - 1 / 2) = 2 * Q := by ring
    rw [hden, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_div]
    apply div_le_div_of_nonneg_left hr.le
      (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) (Real.sqrt_pos.mpr hQ))
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg Q)
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  change ∀ y ∈ G.ball (x (L.subsequence k)) (r / 2),
    (M13.aol (E.flow.connection (t (L.subsequence k)))
      Q hQ).aah 1 y ≤ B
  intro y hy
  have hy' : y ∈ g.ball (phi L.limit.base) (r / Real.sqrt (Q / (1 - 1 / 2))) := by
    rw [hbase]
    have lbz : y ∈ g.ball (x (L.subsequence k)) ((r / 2) / Real.sqrt Q) := by
      rw [abK]
      exact hy
    exact lbz.trans_le (ENNReal.ofReal_le_ofReal cQ)
  obtain ⟨z, hz, hzy⟩ := alI k ((le_max_right N N').trans hk) L.limit.base r hr hball hy'
  have hzC : z ∈ C := interior_subset (hball (subset_closure hz))
  obtain ⟨p, hp, hpz⟩ := hzC
  have h := hbound k ((le_max_left N N').trans hk) p hp
  change (M13.aol (E.flow.connection (t (L.subsequence k)))
    Q hQ).aah 1 (phi (c.symm p)) ≤ B at h
  change phi z = y at hzy
  rwa [hpz, hzy] at h
theorem w84
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ᶠ k in atTop,
      let Q := (afJ P E t x ht hR).scale (L.subsequence k)
      let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
      ∀ y ∈ RiemannianMetric.ball
        (M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ)
          (x (L.subsequence k)) d,
        (M13.aol (E.flow.connection (t (L.subsequence k)))
          Q hQ).aah 1 y ≤ B := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  let q := L.limit.base
  let c := extChartAt (𝓡 3) (show L.limit.carrier.carrier from q)
  let U := c.target ∩ c.symm ⁻¹' L.exhaustion.space 0
  have hU : IsOpen U := (continuousOn_extChartAt_symm
    (show L.limit.carrier.carrier from q)).isOpen_inter_preimage
      (isOpen_extChartAt_target (show L.limit.carrier.carrier from q))
      (L.exhaustion.ak0 0)
  have hqU : c q ∈ U := by
    refine ⟨mem_extChartAt_target (show L.limit.carrier.carrier from q), ?_⟩
    change c.symm (c q) ∈ L.exhaustion.space 0
    rw [c.left_inv (mem_extChartAt_source (show L.limit.carrier.carrier from q))]
    exact L.exhaustion.aKG 0
  obtain ⟨K, hK, hqK, hKU⟩ := exists_compact_between isCompact_singleton hU
    (singleton_subset_iff.mpr hqU)
  let W := c.source ∩ c ⁻¹' interior K
  have bH6 : ContinuousOn c c.source := by
    have hsource := extChartAt_source (𝓡 3) (show L.limit.carrier.carrier from q)
    rw [hsource]
    exact (contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞)
      (x := (show L.limit.carrier.carrier from q))).continuousOn
  have hW : IsOpen W := bH6.isOpen_inter_preimage
    (isOpen_extChartAt_source (show L.limit.carrier.carrier from q)) isOpen_interior
  have hqW : q ∈ W :=
    ⟨mem_extChartAt_source (show L.limit.carrier.carrier from q), hqK (mem_singleton _)⟩
  have hWK : W ⊆ c.symm '' K := by
    intro z hz
    exact ⟨c z, interior_subset hz.2, c.left_inv hz.1⟩
  have aEo : q ∈ interior (c.symm '' K) := (hW.subset_interior_iff.mpr hWK) hqW
  let g := L.limit.flow.metric 0
  let : MetricSpace L.limit.carrier.carrier := Proofs.M09.btR g
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds aEo)
  have hclosure : closure (g.ball q (a / 2)) ⊆ interior (c.symm '' K) := by
    rw [gGH g q (half_pos ha)]
    intro z hz
    apply hball
    exact (Metric.mem_closedBall.mp hz).trans_lt (half_lt_self ha)
  obtain ⟨B, hB, hbound⟩ := w82
    P E t x ht hR L q 0 K hK hKU (a / 2) (half_pos ha) hclosure
  exact ⟨(a / 2) / 2, B, half_pos (half_pos ha), hB, hbound⟩
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry Geometry.dgc
namespace PoincareMT.aY
universe u v
local notation "V3" => (Fin 3 → ℝ)
theorem aaqG
    {ι : Type u} {κ : Type v} {α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hindex : Fintype.card ι ≤ 2)
    (he : j3 e (p7 ι κ L))
    {D : Set (lY ι κ L)} (bD : aiV ι κ L e D) :
    ∃ (charts : Set (OpenPartialHomeomorph (lY ι κ L) V3))
      (N : Set (lY ι κ L)),
      let a := (Subtype.val : charts → OpenPartialHomeomorph (lY ι κ L) V3)
      let R := p7 ι κ L
      IsOpen N ∧ frontier R ⊆ N ∧ (N ∩ interior R).Nonempty ∧
      alo a R ∧
      aIT e a (ContinuousMap.id R) ((Subtype.val : R → lY ι κ L) ⁻¹' N) ∧
      aIT a e (ContinuousMap.id R) ((Subtype.val : R → lY ι κ L) ⁻¹' N) := by
  classical
  obtain ⟨t₀,f,K,H,g,hf,hfi,hK,hH,hg,abw,ν,hν,c,hno,hmax,_⟩ :=
    qNu L hdim hindex he bD
  let := hν
  have hgi : InjOn (fun z => (g z : lY ι κ L)) K.space := by
    intro x hx y hy hxy
    have heq : H.symm ⟨x,hx⟩ = H.symm ⟨y,hy⟩ :=
      Subtype.ext ((hg ⟨x,hx⟩).symm.trans (hxy.trans (hg ⟨y,hy⟩)))
    exact congrArg Subtype.val (H.symm.injective heq)
  have hreal : ∀ x ∈ p7 ι κ L,
      f x ∈ K.space ∧ (g (f x) : lY ι κ L) = x := by
    intro x hx
    have hh := hH ⟨x,hx⟩
    refine ⟨hh ▸ (H ⟨x,hx⟩).property,?_⟩
    rw [←hh,hg]
    exact congrArg Subtype.val (H.symm_apply_apply ⟨x,hx⟩)
  obtain ⟨cut,_,_,_,_,P,hP,hRP,heP,τ,hτ,F,W,heB,aCk,_,e0j,hW,
    iMK,_,_,_,hDW,hFc,hF,_,hcap,kS,hdis,
    atlas,_,ha,hrep,hI,hDc,_,_,_⟩ :=
    qNv L hdim hindex he c K
      (fun z => (g z : lY ι κ L)) abw hgi hreal hno hmax
      isOpen_univ (fun _ => subset_univ _)
  let := hτ
  let phi : lY ι κ L → ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) := lift ∘ F
  have aDI i : k7 (phi ∘ (e i).symm) (e i).target :=
    (hF i).prod_mk (adV
      (ContinuousAffineMap.const ℝ V3 (0 : (ν × Bool) → ℝ)) (e i).open_target)
  have d7e : InjOn phi (P \ ⋃ i,cut.collar i) := by
    intro x hx y hy hxy
    exact e0j hx hy (congrArg Prod.fst hxy)
  have cP0 (p : W) : ∃ (B : Set ((τ → ℝ × V3) × ((ν × Bool) → ℝ)))
      (a : ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) → V3),
      fF a B ∧
      ∀ x ∈ (atlas p).source, (x : (τ → ℝ × V3) × ((ν × Bool) → ℝ)) ∈ B ∧ atlas p x = a x := by
    obtain ⟨B,a,a',ha,ha',ae5,_,_⟩ := hrep p
    exact ⟨B,a,ha,ae5⟩
  obtain ⟨Q,t,hQ,cD7,hO,cW,hne,a,hIa,yI,ano⟩ :=
    cut.qNw L he hdim bD hP heP hRP heB aCk phi
      (hFc.prodMk continuous_const) aDI d7e (fun i => cap i (F '' cut.ports i))
      (by simpa only [phi,image_comp] using hcap) hdis
      (by simpa only [phi,image_comp,inter_comm] using iMK)
      (by simpa only [phi,image_comp] using hW)
      (by simpa only [phi,image_comp] using hDW) atlas ha cP0
      (by simpa only [phi,image_comp] using hI)
      (by simpa only [phi,image_comp] using hDc)
  exact ⟨range a,(⋃ i : t,Q i)ᶜ,hO,cW,hne,hIa.range,yI.iML,ano.eBG⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry Geometry.dgc
namespace PoincareMT.aY
universe u v
local notation "V3" => (Fin 3 → ℝ)
theorem aaqI
    {ι : Type u} {κ : Type v} {α E : Type*} {ν : Type (max u v)}
    [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hindex : Fintype.card ι ≤ 2)
    (he : j3 e (p7 ι κ L))
    {D : Set (lY ι κ L)} (bD : aiV ι κ L e D)
    (hpos : 0 < Fintype.card ι)
    (c : aA6 e (p7 ι κ L) ν)
    {f : lY ι κ L → E} (K : SimplicialComplex ℝ E)
    (g : E → lY ι κ L)
    (abw : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ p7 ι κ L, f x ∈ K.space ∧ g (f x) = x)
    (hno : ank e f c.carrier)
    (hmax : ∀ (μ : Type (max u v)) [Fintype μ]
      (d : aA6 e (p7 ι κ L) μ),
      ank e f d.carrier → Fintype.card μ ≤ Fintype.card ν)
    (kO : ∀ i, Disjoint (c.spheres i) D) :
    ∃ (charts : Set (OpenPartialHomeomorph (lY ι κ L) V3))
      (N : Set (lY ι κ L)),
      let a := (Subtype.val : charts → OpenPartialHomeomorph (lY ι κ L) V3)
      let R := p7 ι κ L
      IsOpen N ∧ D ∪ frontier R ⊆ N ∧
      alo a R ∧
      aIT e a (ContinuousMap.id R) ((Subtype.val : R → lY ι κ L) ⁻¹' N) ∧
      aIT a e (ContinuousMap.id R) ((Subtype.val : R → lY ι κ L) ⁻¹' N) := by
  classical
  obtain ⟨cut,dTS,_,hsupport,_,P,hP,hRP,heP,τ,hτ,F,W,heB,aCk,_,e0j,hW,
    iMK,_,_,_,hDW,hFc,hF,_,hcap,kS,hdis,
    atlas,_,ha,hrep,hI,hDc,_,_,_⟩ :=
    qNv L hdim hindex he c K
      g abw hgi hreal hno hmax
      bD.ball.isCompact.isClosed.isOpen_compl
      (fun i x hx hd => disjoint_left.mp (kO i) hx hd)
  let := hτ
  let phi : lY ι κ L → ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) := lift ∘ F
  have aDI i : k7 (phi ∘ (e i).symm) (e i).target :=
    (hF i).prod_mk (adV
      (ContinuousAffineMap.const ℝ V3 (0 : (ν × Bool) → ℝ)) (e i).open_target)
  have d7e : InjOn phi (P \ ⋃ i,cut.collar i) := by
    intro x hx y hy hxy
    exact e0j hx hy (congrArg Prod.fst hxy)
  have cP0 (p : W) : ∃ (B : Set ((τ → ℝ × V3) × ((ν × Bool) → ℝ)))
      (a : ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) → V3),
      fF a B ∧
      ∀ x ∈ (atlas p).source, (x : (τ → ℝ × V3) × ((ν × Bool) → ℝ)) ∈ B ∧ atlas p x = a x := by
    obtain ⟨B,a,a',ha,ha',ae5,_,_⟩ := hrep p
    exact ⟨B,a,ha,ae5⟩
  obtain ⟨Q,t,hQ,cD7,hO,cW,hne,a,hIa,yI,ano⟩ :=
    cut.qNw L he hdim bD hP heP hRP heB aCk phi
      (hFc.prodMk continuous_const) aDI d7e (fun i => cap i (F '' cut.ports i))
      (by simpa only [phi,image_comp] using hcap) hdis
      (by simpa only [phi,image_comp,inter_comm] using iMK)
      (by simpa only [phi,image_comp] using hW)
      (by simpa only [phi,image_comp] using hDW) atlas ha cP0
      (by simpa only [phi,image_comp] using hI)
      (by simpa only [phi,image_comp] using hDc)
  have auI := bD.qNN hpos (fun i : t => Q i)
    (fun i => (hQ i).1.isClosed) (fun i => (hQ i).2.2.2)
    (fun i => by
      rw [(hQ i).2.1]
      apply disjoint_left.mpr
      intro x hxD aaq3
      have hxCl := cut.ciG i aaq3
      have aaq5 : x ∈ closure (⋃ j,cut.collar j) :=
        closure_mono (subset_iUnion _ i.val.1) hxCl
      exact hsupport aaq5 hxD)
  exact ⟨range a,(⋃ i : t,Q i)ᶜ,auI.1,auI.2,
    hIa.range,yI.iML,ano.eBG⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
set_option maxHeartbeats 1600000
open Set Metric Geometry Geometry.dgc
namespace PoincareMT.aY
universe u v
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.aaNB
    {ι : Type u} {κ : Type v} {α E : Type*} {ν : Type (max u v)}
    [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)} (bD : aiV ι κ L e D)
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (he : j3 e (p7 ι κ L))
    (c : aA6 e (closure (p7 ι κ L \ D)) ν)
    {f : lY ι κ L → E} (K : SimplicialComplex ℝ E)
    (g : E → lY ι κ L)
    (abw : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ closure (p7 ι κ L \ D),f x ∈ K.space ∧ g (f x) = x)
    (hno : ank e f c.carrier)
    (hmax : ∀ (μ : Type (max u v)) [Fintype μ]
      (d : aA6 e (closure (p7 ι κ L \ D)) μ),
      ank e f d.carrier → Fintype.card μ ≤ Fintype.card ν)
    {U : Set (lY ι κ L)}
    (hU : IsOpen U) (hSU : ∀ i,c.spheres i ⊆ U) :
    ∃ cut : aA6 e (closure (p7 ι κ L \ D)) ν,
      cut.spheres = c.spheres ∧ c.carrier ⊆ cut.carrier ∧
      closure (⋃ i,cut.collar i) ⊆ U ∧
      ank e f cut.carrier ∧
      ∃ P : Set (lY ι κ L),IsCompact P ∧
        closure (p7 ι κ L \ D) ⊆ interior P ∧ j3 e P ∧
    ∃ (τ : Type (max u v)) (_ : Fintype τ)
      (F : lY ι κ L → (τ → ℝ × V3))
      (W : Set ((τ → ℝ × V3) × ((ν × Bool) → ℝ))),
      let caps : ν × Bool → Set ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) :=
        fun j => cap j (F '' cut.ports j)
      let Dc := lift '' (F '' cut.carrier) ∪ ⋃ j, caps j
      let bnn := P \ ⋃ i,cut.collar i
      j3 e bnn ∧ frontier bnn = frontier P ∪ ⋃ j,cut.ports j ∧
      IsCompact bnn ∧
      InjOn F bnn ∧
      W = (lift '' (F '' bnn) ∪ ⋃ j,caps j) \ lift '' (F '' frontier P) ∧
      (∀ j,caps j ∩ lift '' (F '' bnn) = lift '' (F '' cut.ports j)) ∧
      (∀ x ∈ bnn,∃ (j : α) (V : Set (lY ι κ L))
          (a : (τ → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e j).source ∧ EqOn (a ∘ F) (e j) V) ∧
      (∃ K : SimplicialComplex ℝ (τ → ℝ × V3),K.faces.Finite ∧ K.space = F '' bnn) ∧
      Disjoint (lift '' (F '' frontier P)) (⋃ j,caps j) ∧
      Dc ⊆ W ∧ Continuous F ∧
      (∀ j, k7 (F ∘ (e j).symm) (e j).target) ∧
      InjOn F cut.carrier ∧
      (∀ j, c8 V3 (caps j) (lift '' (F '' cut.ports j))) ∧
      (∀ j, caps j ∩ lift '' (F '' cut.carrier) = lift '' (F '' cut.ports j)) ∧
      Pairwise (fun i j => Disjoint (caps i) (caps j)) ∧
      ∃ atlas : W → OpenPartialHomeomorph W V3,
        (∀ p : W, p ∈ (atlas p).source) ∧ j3 atlas univ ∧
        (∀ p : W, ∃ (B : Set ((τ → ℝ × V3) × ((ν × Bool) → ℝ)))
          (a : ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) → V3)
          (a' : V3 → ((τ → ℝ × V3) × ((ν × Bool) → ℝ))),
          fF a B ∧
          fF a' (closedBall (0 : V3) 1) ∧
          (∀ x ∈ (atlas p).source,
            (x : (τ → ℝ × V3) × ((ν × Bool) → ℝ)) ∈ B ∧ atlas p x = a x) ∧
          (atlas p).target ⊆ interior (closedBall (0 : V3) 1) ∧
          ∀ y ∈ (atlas p).target,
            ((atlas p).symm y : (τ → ℝ × V3) × ((ν × Bool) → ℝ)) = a' y) ∧
        let val : W → ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) := Subtype.val
        alo atlas (val ⁻¹' Dc) ∧ IsCompact (val ⁻¹' Dc) ∧
        frontier (val ⁻¹' Dc) = val ⁻¹' (lift '' (F '' frontier (closure (p7 ι κ L \ D)))) ∧
        (∀ j, Nonempty (adW atlas
          (val ⁻¹' caps j) (val ⁻¹' lift '' (F '' cut.ports j)))) ∧
        (∀ j, val ⁻¹' caps j ⊆ interior (val ⁻¹' Dc)) := by
  classical
  obtain ⟨hR,hsub,_,_,_,_,_⟩ := bD.bQQ he hdim hi
  have heR := bD.dX2 he hdim hi
  obtain ⟨cut,dTS,hmono,hsupport,e0k,P,hP,hRP,heP,τ,hτ,F,W,
    mEn,mEo,iaJ,
    iMN,hW,iMO,r8,mEp,iMP,
    hDW,hFc,hF,hFi,adJ,kS,cU8,atlas,hcenter,bIQ,hrep,
    heD,hD,hDf,iMQ,iMR,af3⟩ :=
    qNH hR heR c K g abw hgi hreal hno hmax hU hSU
  let := hτ
  refine ⟨cut,dTS,hmono,hsupport,e0k,P,hP,hRP,heP,τ,hτ,F,W,
    mEn,mEo,iaJ,
    iMN,hW,iMO,r8,mEp,iMP,
    hDW,hFc,hF,hFi,adJ,kS,cU8,
    atlas,hcenter,bIQ,hrep,⟨heD,?_⟩,hD,hDf,iMQ,iMR⟩
  rintro S hS ⟨sS⟩
  by_contra hnot
  obtain ⟨G,V,hV,hVD,hfix,anu,apS,hGS,aSe,T,sT,hT,himage,c4v,
    d,x,hdS,hdO,hdB,hdC,c0t,⟨raw⟩,hx,bQN,aaqO,side,aOl,hcases⟩ :=
    af3 S sS hS hnot
  have hCd := connectedComponentIn_subset d.carrier x
  have hdc : d.carrier ⊆ cut.carrier := hdC.subset.trans sdiff_subset
  have mEq : T ⊆ closure (p7 ι κ L \ D) :=
    hT.trans (interior_subset.trans fun _ h => h.1)
  have hsep := raw.qNI L sT he hdim (mEq.trans hsub)
    isPreconnected_connectedComponentIn (fun z hz => (hdC.subset (hCd hz)).2)
  rcases hcases with ⟨abZ,_⟩ | ⟨atY,_⟩
  · apply hsep
    cases side
    · exact ⟨aOl,abZ⟩
    · exact ⟨abZ,aOl⟩
  obtain ⟨hC,_,_,_,cW⟩ := d.mC6
    (fun S s hS => bD.mLe he hdim hi hS ⟨s⟩) K g abw hgi hreal hx bQN
  let phi : lY ι κ L → ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) :=
    fun x => lift (F x)
  have aDI j : k7 (phi ∘ (e j).symm) (e j).target :=
    (hF j).prod_mk (adV
      (ContinuousAffineMap.const ℝ V3 (0 : (ν × Bool) → ℝ)) (e j).open_target)
  have bfy : InjOn phi cut.carrier := by
    intro x hx y hy hxy
    exact hFi hx hy (congrArg Prod.fst hxy)
  have cP0 (p : W) : ∃ (B : Set ((τ → ℝ × V3) × ((ν × Bool) → ℝ)))
      (a : ((τ → ℝ × V3) × ((ν × Bool) → ℝ)) → V3),
      fF a B ∧
      ∀ x ∈ (atlas p).source, (x : (τ → ℝ × V3) × ((ν × Bool) → ℝ)) ∈ B ∧
        atlas p x = a x := by
    obtain ⟨B,a,a',ha,ha',ae5,_,_⟩ := hrep p
    exact ⟨B,a,ha,ae5⟩
  apply hnot
  simpa only [phi, image_image] using
    cut.qNJ d (fun j => hdB j.1 j.2)
    hdc hC.isClosed hCd bQN cW side aOl atY raw K
    g abw hgi hreal phi
    (hFc.prodMk continuous_const) aDI bfy (fun j => cap j (F '' cut.ports j))
    (by simpa only [phi, image_image] using adJ)
    (by simpa only [phi, image_image] using kS) cU8
    (by simpa only [phi, image_image] using hDW)
    atlas (fun p => ⟨p,hcenter p⟩) bIQ.compatible cP0 G (S := S)
    (by simpa only [phi, image_image] using hVD.trans interior_subset) hfix apS
    (by simpa only [phi, image_image] using himage)
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Ann" => m9 8 1
local notation "C3" => ((ℝ × ℝ) × ℝ)
noncomputable local instance : DecidableEq P2 := fun _ _ => Classical.propDecidable _
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem aiV.aaGW
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (hI : alo e (closure (p7 ι κ L \ D))) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀
    (_s : oG e S)
    (_hSR : S ⊆ interior R)
    (_hn : ¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B S))
    (Q : OpenPartialHomeomorph X V3) (G : SimplicialComplex ℝ V3)
    (_hDQ : D ⊆ Q.source)
    (_hQ : ∀ a, (e a).symm.trans Q ∈ jz V3)
    (_hCQ : S ∩ frontier E ⊆ Q.source)
    (_hG : G.faces.Finite) (_hGs : G.space = Q '' (S ∩ frontier E))
    (_hpres : asa G.space)
    (_hGc : ∀ a ∈ G.faces, a.card ≤ 2)
    (_hdegree : ∀ v : G.vertices,
      (G.lJ.pZ.neighborSet v).ncard = 2)
    (_hcross : ∀ w ∈ G.space, ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ C : OpenPartialHomeomorph V3 C3,
        w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧
        (∀ z ∈ C.source, Q.symm z ∈ interior R) ∧ C w = 0 ∧
        k7 C C.source ∧
        k7 C.symm C.target ∧
        (∀ x ∈ C.source, Q.symm x ∈ S ↔ (C x).2 = 0) ∧
        ∀ x ∈ C.source, Q.symm x ∈ frontier E ↔ (C x).1.1 = 0)
    (_hmin : ∀ d : Set X × OpenPartialHomeomorph X V3 × SimplicialComplex ℝ V3,
      (Nonempty (oG e d.1) ∧ d.1 ⊆ interior R ∧
        (¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B d.1)) ∧
        D ⊆ d.2.1.source ∧
        (∀ a, (e a).symm.trans d.2.1 ∈ jz V3) ∧
        d.1 ∩ frontier E ⊆ d.2.1.source ∧
        d.2.2.faces.Finite ∧ d.2.2.space = d.2.1 '' (d.1 ∩ frontier E) ∧
        asa d.2.2.space ∧
        (∀ a ∈ d.2.2.faces, a.card ≤ 2) ∧
        (∀ v : d.2.2.vertices,
          (d.2.2.lJ.pZ.neighborSet v).ncard = 2) ∧
        ∀ w ∈ d.2.2.space, ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ C : OpenPartialHomeomorph V3 C3,
            w ∈ C.source ∧ C.source ⊆ O ∩ d.2.1.target ∧
            (∀ z ∈ C.source, d.2.1.symm z ∈ interior R) ∧ C w = 0 ∧
            k7 C C.source ∧
            k7 C.symm C.target ∧
            (∀ x ∈ C.source, d.2.1.symm x ∈ d.1 ↔ (C x).2 = 0) ∧
            ∀ x ∈ C.source, d.2.1.symm x ∈ frontier E ↔ (C x).1.1 = 0) →
      Nat.card (ConnectedComponents G.space) ≤
        Nat.card (ConnectedComponents d.2.2.space))
    (K : SimplicialComplex ℝ P2) (_hK : K.faces.Finite) {B : Set P2}
    (p : P2 → X) (_hp : e5 e p K.space) (_hpi : InjOn p K.space)
    (_hps : p '' K.space=S∩E)
    (_hpp : ∀ z∈K.space,p z∈frontier E ↔ z∈B)
    (aQP : P2 → lY ι κ L)
    (_hpAnn : e5 e aQP Ann) (_hpAi : InjOn aQP Ann)
    {m : ℕ} (n : Fin m → ℕ) (P : ∀ i,Polygon P2 (n i+3))
    (_hfamily : aQP '' (⋃ i,(P i).boundary ℝ) = S ∩ frontier D)
    (_hP : ∀ i,Function.Injective (P i) ∧ (P i).vH)
    (_hdis : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)))
    (_hdepth : ∀ i z,z ∈ (P i).boundary ℝ → -1 < depth 8 z ∧ depth 8 z < 1)
    (_hfront : aQP '' Ann ⊆ frontier D)
    (_hfull : frontier D ∩ interior (p7 ι κ L) ⊆ aQP '' Ann)
    (_hint : aQP '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
      interior (p7 ι κ L))
    (_hends : ∀ z : Ann,aQP z ∈ frontier (p7 ι κ L) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    (_hencl : ∀ i,dO.aeD 8 1 ⊆ (P i).inside),
    let disks : Set (V2 → X) := {j |
      e5 e j D2 ∧ IsEmbedding (fun x : D2 => j x) ∧
      MapsTo j D2 E ∧ (∀ x : D2,j x∈frontier E ↔ (x : V2)∈Q2) ∧
      (¬ ∃ F : C(D2,frontier E),∀ x : Q2,
        (F ⟨x,sphere_subset_closedBall x.property⟩ : X)=j x) ∧
      (∀ y∈S∩frontier E,y∈j '' D2 →
        ∃ C : aes e (S∩E) (j '' D2) y true,
          (∀ v∈C.coordinates.source,C.chart.symm v∈E ↔ 0≤(C.coordinates v).1.2) ∧
          ∀ v∈C.coordinates.source,C.chart.symm v∈frontier E ↔ (C.coordinates v).1.2=0) ∧
      ∀ y∈S∩interior E,y∈j '' D2 →
        Nonempty (aes e (S∩E) (j '' D2) y false)}
    let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
    ∃ f∈disks,
      (∀ k∈disks,Nat.card (ConnectedComponents (D2∩f ⁻¹' S : Set V2))≤
        Nat.card (ConnectedComponents (D2∩k ⁻¹' S : Set V2))) ∧
      Nonempty (aIt K.space D2 p f Q2) ∧
      ∃ (J : SimplicialComplex ℝ P2),J.faces.Finite ∧ J.space=a '' D2 ∧
        c8 P2 J.space (frontier J.space) ∧
        e5 e (f∘a.symm) J.space ∧ InjOn (f∘a.symm) J.space ∧
        MapsTo (f∘a.symm) J.space E ∧
        (∀ z∈J.space,(f∘a.symm) z∈frontier E ↔ z∈frontier J.space) ∧
        (∀ y∈S∩frontier E,y∈(f∘a.symm) '' J.space →
          ∃ C : aes e (S∩E) ((f∘a.symm) '' J.space) y true,
            (∀ v∈C.coordinates.source,C.chart.symm v∈E ↔ 0≤(C.coordinates v).1.2) ∧
            ∀ v∈C.coordinates.source,C.chart.symm v∈frontier E ↔ (C.coordinates v).1.2=0) ∧
        (∀ y∈S∩interior E,y∈(f∘a.symm) '' J.space →
          Nonempty (aes e (S∩E) ((f∘a.symm) '' J.space) y false)) ∧
        (¬ ∃ F : C(J.space,frontier E),∀ x : J.space,(x : P2)∈frontier J.space →
          (F x : X)=(f∘a.symm) x) ∧
        ∃ (C : aIt J.space K.space (f∘a.symm) p B)
          (M : aIt K.space J.space p (f∘a.symm) (frontier J.space)),
          (∀ i,c8 ℝ (M.pieces i) (M.pieces i∩frontier J.space)) ∧
          (¬∃ i,∃ A U : Set P2,
            c8 P2 A (U ∪ C.pieces i) ∧
            c8 ℝ U (U ∩ C.pieces i) ∧
            A ⊆ K.space ∧ A ∩ B = U) ∧
    ∃ k,∃ A U : Set P2,∃ u0 u1 : P2,
      u0 ≠ u1 ∧ c8 P2 A (U ∪ M.pieces k) ∧
      c8 ℝ U {u0,u1} ∧ c8 ℝ (M.pieces k) {u0,u1} ∧
      A ⊆ J.space ∧ e5 e (f ∘ a.symm) A ∧ InjOn (f ∘ a.symm) A ∧
      (f ∘ a.symm) '' A ⊆ closure (p7 ι κ L \ D) ∧
      A ∩ frontier J.space = U ∧ U ∩ M.pieces k = {u0,u1} ∧
      (f ∘ a.symm) '' A ∩ S = (f ∘ a.symm) '' M.pieces k ∧
      (f ∘ a.symm) '' A ∩ frontier (closure (p7 ι κ L \ D)) = (f ∘ a.symm) '' U ∧
      (f ∘ a.symm) '' (A \ (U ∪ M.pieces k)) ⊆ interior (closure (p7 ι κ L \ D)) \ S ∧
      ∃ i j : Fin m,∃ c d : P2,
        c ∈ (P i).boundary ℝ ∧ d ∈ (P j).boundary ℝ ∧ c ≠ d ∧
        (f ∘ a.symm) u0 = aQP c ∧ (f ∘ a.symm) u1 = aQP d ∧
        (i ≠ j ∧ (f ∘ a.symm) '' U ⊆ interior (p7 ι κ L) ∧
          (f ∘ a.symm) '' U ⊆ closure (p7 ι κ L \ D) ∩ D) ∧
      ∀ O : Set X, IsOpen O → (f ∘ a.symm) '' A ⊆ O →
    ∃ (W : Set X) (H : Disk ≃ₜ A) (j : V2 → X)
      (T : uY e (E ∩ W) j),
      j3 e W ∧ frontier W = S ∧
      IsCompact (E ∩ W) ∧ j3 e (E ∩ W) ∧
      frontier (E ∩ W) = (E ∩ W) ∩ (frontier E ∪ S) ∧
      IsCompact (D ∩ W) ∧ j3 e (D ∩ W) ∧
      frontier (D ∩ W) = (D ∩ W) ∩ (frontier D ∪ S) ∧
      H.f8 ∧ (∀ z : Disk, j z = (f ∘ a.symm) (H z)) ∧
      (∀ z : Disk, (z : V2) ∈ Rim ↔ (H z : P2) ∈ U ∪ M.pieces k) ∧
      MapsTo T.map (Disk ×ˢ I) O ∧
      T.map '' (Disk ×ˢ {(0 : ℝ)}) = (f ∘ a.symm) '' A ∧
      (∀ z : Disk, j z ∈ frontier E ↔ (H z : P2) ∈ U) ∧
      (∀ z : Disk, j z ∈ S ↔ (H z : P2) ∈ M.pieces k) ∧
      (∀ z ∈ Rim, ∀ t ∈ I,
        (T.map (z,t) ∈ frontier E ↔ j z ∈ frontier E) ∧
        (T.map (z,t) ∈ S ↔ j z ∈ S)) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : ↥(E ∩ W) → X) ⁻¹' (T.map '' (Disk ×ˢ Ioo (-v) v))) := by
  classical
  intro X R E s hSR hn Q G hDQ hQ hCQ hG hGs hpres hGc hdegree mD hmin
    K hK B p hp hpi hps hpp aQP dgw cQV m n P acg hP hdis ahb
    cW kL hint rP beB disks a
  obtain ⟨f,hf,f7d,fWu,J,hJ,hJs,bmC,asx,hfi,hfE,aBq,hfbc,ftQ,
      cVm,C,M,awT,aqe,k,A,U,u0,u1,hu,hA,hU,hC,hAJ,hfA,dIb,hAE,
      hAq,hUC,hAS,hAF,hAI,i,j,c,d,hc,hd,hcd,h0,h1,hcase,ad7⟩ :=
    b.aaHr he hdim hi hI
      s hSR hn Q G hDQ hQ hCQ hG hGs hpres hGc hdegree mD hmin
      K hK p hp hpi hps hpp aQP dgw cQV n P acg hP hdis ahb
      cW kL hint rP beB
  have hspan : i ≠ j ∧ (f ∘ a.symm) '' U ⊆ interior R ∧
      (f ∘ a.symm) '' U ⊆ E ∩ D := by
    rcases hcase with ⟨hij,hinter⟩ | hspan
    · subst j
      exact False.elim (b.aaEb he hdim hi
        s hSR hn Q G hDQ hQ hCQ hG hGs hpres hGc hdegree mD hmin K hK p hp hpi hps hpp
        aQP dgw cQV n P acg hP hdis ahb cW kL hint rP beB
        J C M hfi aBq awT aqe hfbc k hu hA hU hC hAJ hfA hAE hAq
        hUC hAS hAF i hc hd hcd h0 h1 hinter)
    · exact hspan
  exact ⟨f,hf,f7d,fWu,J,hJ,hJs,bmC,asx,hfi,hfE,aBq,hfbc,ftQ,
    cVm,C,M,awT,aqe,k,A,U,u0,u1,hu,hA,hU,hC,hAJ,hfA,dIb,hAE,
    hAq,hUC,hAS,hAF,hAI,i,j,c,d,hc,hd,hcd,h0,h1,hspan,ad7⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli.cqa
open aef
open Poincare.Topology.Orientation.ProjectivePlane
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
local notation "Last" => Set.ofPred (fun x : P2 => depth 8 x = 1)
open Classical in
theorem acn6
    {X ι : Type} [Qb X] [T2Space X]
    (O : aqA X)
    (E : Bool → Type) [∀ b, NormedAddCommGroup (E b)]
    [∀ b, NormedSpace ℝ (E b)] [∀ b, FiniteDimensional ℝ (E b)]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (F : Bool → Set X)
    (hR : IsCompact R) (hI : alo e R) (hconn : IsPreconnected R)
    (hF : ∀ b, F b ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F true))
    (bt9 : Disjoint (F false) (F true))
    (xO : ∀ b y, y ∈ F b → connectedComponentIn (frontier R) y = F b)
    (K : ∀ b, SimplicialComplex ℝ (E b)) (hK : ∀ b, (K b).faces.Finite)
    (hpure : ∀ b, ∀ s ∈ (K b).faces, ∃ t ∈ (K b).faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ b, ∀ s ∈ (K b).faces, s.card = 2 →
      {t : Finset (E b) | t ∈ (K b).faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ b, ∀ q ∈ (K b).vertices, IsConnected ((K b).link q).space)
    (hcount : ∀ b, (K b).aiu = 0)
    (aHC : ∀ b, (K b).space ≃ₜ F b)
    (a : ∀ b, E b → X) (ha : ∀ b, e5 e (a b) (K b).space)
    (hav : ∀ b, ∀ z : (K b).space, a b z = (aHC b z : X))
    {f g : P2 → X}
    (hf : e5 e f Ann) (hg : e5 e g Ann)
    (hfi : InjOn f Ann) (hgi : InjOn g Ann)
    (hfR : MapsTo f Ann R) (hgR : MapsTo g Ann R)
    (hfp : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (hgp : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (aZ8 : ∀ x ∈ Ann, f x ∈ F false ↔ depth 8 x = -1)
    (a5U : ∀ x ∈ Ann, g x ∈ F false ↔ depth 8 x = -1)
    (bRR : MapsTo f (Ann ∩ Last) (F true))
    (cFj : MapsTo g (Ann ∩ Last) (F true))
    (p : X) (hpoint : ((f '' Ann) ∩ (g '' Ann)) ∩ F false = {p})
    (fq : ∀ x ∈ Ann ∩ frontier Ann, f x ∈ g '' Ann →
      ∃ B : aes e (g '' Ann) (f '' Ann) (f x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ Ann \ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) false)) :
    ∃ H : ((F false) × I) ≃ₜ R,
      (∀ x, (H (x,⟨0,by norm_num⟩) : X) = x) ∧
      range (fun x => (H (x,⟨1,by norm_num⟩) : X)) = F true ∧
      (∀ x t, (H (x,t) : X) ∈ frontier R ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧
      ∃ (s : Finset R) (G : X → (s → ℝ × V3))
        (HG : ((G '' F false) ×ˢ I) ≃ₜ (G '' R)),
        Continuous G ∧
        (∀ i, k7 (G ∘ (e i).symm) (e i).target) ∧
        (∀ x ∈ R, ∀ y : X, G x = G y → x = y) ∧
        HG.f8 ∧ HG.symm.f8 ∧
        (∀ (x : F false) (t : I),
          (HG ⟨(G x,t),⟨mem_image_of_mem G x.property,t.property⟩⟩ : s → ℝ × V3) =
            G (H (x,t))) ∧
        ∀ x ∈ R, ∃ (i : ι) (V : Set X) (b : (s → ℝ × V3) →ᴬ[ℝ] V3),
          IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (b ∘ G) (e i) V := by
  classical
  obtain ⟨k,hk,hki,hkR,hkp,V,hv0,hv1,eqV,dh2,i2u,eqW⟩ :=
    acn7 (W := univ) F hR hI.1
      hF aRc bt9 hf hg hfi hgi hfR hgR hfp hgp aZ8 a5U bRR cFj
      p hpoint fq hinterior isOpen_univ (subset_univ _)
  have hki' : InjOn k Ann := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hki.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  have bmh : (0,0) ∈ source := by norm_num [source]
  have faw : (1,0) ∈ source := by norm_num [source]
  have rzd : (0,0) ∈ arm 0 := by norm_num [arm]
  have rze : (1,0) ∈ arm 0 := by norm_num [arm]
  have bjM : ((Ann ∩ g ⁻¹' (k '' Ann)) ∩ {z : P2 | depth 8 z = -1}).Nonempty :=
    ⟨V.first (0,0),V.b3j.subset (mem_image_of_mem V.first rzd),
      (eqV _ bmh).mpr rfl⟩
  have frh : ((Ann ∩ g ⁻¹' (k '' Ann)) ∩ {z : P2 | depth 8 z = 1}).Nonempty :=
    ⟨V.first (1,0),V.b3j.subset (mem_image_of_mem V.first rze),
      (dh2 _ faw).mpr rfl⟩
  have bKd : ((Ann ∩ k ⁻¹' (g '' Ann)) ∩ {z : P2 | depth 8 z = -1}).Nonempty :=
    ⟨V.second (0,0),V.ciV.subset (mem_image_of_mem V.second rzd),
      (i2u _ bmh).mpr rfl⟩
  have dG4 : ((Ann ∩ k ⁻¹' (g '' Ann)) ∩ {z : P2 | depth 8 z = 1}).Nonempty :=
    ⟨V.second (1,0),V.ciV.subset (mem_image_of_mem V.second rze),
      (eqW _ faw).mpr rfl⟩
  have hpF : p ∈ F false := (hpoint.symm.subset (mem_singleton p)).2
  have axB (b : Bool) : V.map ((0,0),if b then 1 else 0) ∈ F b := by
    cases b
    · simpa only [Bool.false_eq_true,if_false,hv0] using hpF
    · exact hv1
  have hZ (b : Bool) : connectedComponentIn (frontier R)
      (V.map ((0,0),if b then 1 else 0)) = F b :=
    xO b _ (axB b)
  have hZ0 : connectedComponentIn (frontier R) (V.map ((0,0),0)) = F false := hZ false
  have hZ1 : connectedComponentIn (frontier R) (V.map ((0,0),1)) = F true := hZ true
  have aDj : connectedComponentIn (frontier R) (V.map ((0,0),0)) ≠
      connectedComponentIn (frontier R) (V.map ((0,0),1)) := by
    rw [hZ0,hZ1]
    intro h
    exact disjoint_left.mp bt9 hpF (h ▸ hpF)
  let H (b : Bool) : (K b).space ≃ₜ
      connectedComponentIn (frontier R) (V.map ((0,0),if b then 1 else 0)) :=
    (aHC b).trans (Homeomorph.setCongr (hZ b).symm)
  have ad7 := acn8 O E
    V hR hI hconn hg hk hgi hki' hgR hkR hgp hkp
    bjM frh bKd dG4 rfl aDj K hK hpure k9 abz hcount
    H a ha (fun b z => hav b z)
  dsimp only at ad7
  rw [hZ0,hZ1] at ad7
  exact ad7
end PoincareMT.aY.dO.Annuli.cqa
end
