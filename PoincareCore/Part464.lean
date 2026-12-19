/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part463
local notation:max "Qa" => LinearIndependent
local notation:max "Qb" => ContDiff
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oDl
    (N : ajz) {K : ℝ} (hK : N.aW9 K)
    (cQ : max K 0 * aAU N.metric < Real.pi)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V)
    (hd : Disjoint U V) (hcover : U ∪ V = (frontier U)ᶜ)
    (cW : frontier U = frontier V) (hsub : closure U ⊆ ap4)
    {e : d6 → d6} {Omega : Set d6}
    (aoV : IsOpen Omega) (cz8 : (0 : d6) ∈ Omega)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e Omega)
    (d7 : ∀ v w : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 v)
        (mfderiv (𝓡 2) (𝓡 2) e 0 w) = inner ℝ v w)
    (ow : ∀ v ∈ Omega, N.metric.og (fun t : ℝ => e (t • v))
      {t : ℝ | t • v ∈ Omega})
    (ab8 : ∀ v ∈ Omega, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Omega)
    {v : d6} (hv : v ∈ Omega) (hne : v ≠ 0)
    (abP : ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ closure U)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : HasFDerivAt phi L.toContinuousLinearMap (e 0))
    (hzero : phi (e 0) = 0)
    (aij : ∀ᶠ z in 𝓝 (e 0),
      z ∈ closure U → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) :
    InjOn (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) 1) := by
  have hell : 0 < ‖v‖ := norm_pos_iff.mpr hne
  obtain ⟨g, hg, jwP, hunit, hg0, _, clF, hvalue, _⟩ :=
    lbV N aoV cz8 he
      d7 ow ab8 hv hne
  have lbW : MapsTo g (Icc 0 ‖v‖) (closure U) := by
    intro t ht
    rw [clF t ht]
    exact abP _ ⟨div_nonneg ht.1 hell.le, (div_le_one hell).mpr ht.2⟩
  have hginj := h8S N hK cQ
    hU hV hpV hbV hd hcover cW hsub hg jwP hunit lbW L
    (by simpa only [hg0] using jw) (by simpa only [hg0] using hzero)
    (by simpa only [hg0] using aij)
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖v‖ * t ∈ Icc 0 ‖v‖ := by
    refine ⟨mul_nonneg hell.le ht.1, ?_⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hell.le
  intro s hs t ht hst
  have heq := hginj (htime s hs) (htime t ht)
    ((hvalue s hs).trans (hst.trans (hvalue t ht).symm))
  exact mul_left_cancel₀ hell.ne' heq
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Manifold Bundle Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uEK
    (N : ajz)
    {alpha beta : ℝ → d6} (ha : Qb ℝ ∞ alpha)
    (hb : Qb ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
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
    (yP : Qa ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    {a b0 : ℝ} (hab : a ≤ b0)
    (bte : InjOn (r9 1) (Icc a b0))
    (agL : alpha '' Icc 0 A = r9 1 '' Icc a b0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (as2 : 0 < inner ℝ (alpha 0) (deriv beta 0))
    (hsub : closure U ⊆ ap4) :
    Real.pi / 2 - aMs N.metric N.connection 1 a b0 ≤
      ∫ x in closure U, N.connection.aF x / 2 ∂N.metric.e6 := by
  have bi5 (p : ℝ) (hp : p ∈ Icc 0 B) : deriv beta p ≠ 0 := by
    intro hz
    have hu := hunit p hp
    simp only [hz, map_zero] at hu
    norm_num at hu
  have bAl : Qa ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6) := by
    rw [linearIndependent_fin2]
    refine ⟨bi5 0 ⟨le_rfl, hB.le⟩, ?_⟩
    intro c heq
    change c • deriv beta 0 = deriv alpha 0 at heq
    have hbb := N.metric.pos (alpha 0) (deriv beta 0) (bi5 0 ⟨le_rfl, hB.le⟩)
    have h := horth
    rw [← heq, map_smul, smul_apply, smul_eq_mul] at h
    have hc : c = 0 := (mul_eq_zero.mp h).resolve_right hbb.ne'
    apply ha0
    simpa only [hc, zero_smul] using heq.symm
  have lc1 : (alpha '' Icc 0 A) ∩ (beta '' Icc 0 B) ⊆
      {alpha 0, alpha A} := by
    rintro x ⟨⟨s, hs, hsx⟩, ⟨t, ht, htx⟩⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases nZ s hs t ht (hsx.trans htx.symm) with h | h
    · exact Or.inl (hsx.symm.trans (congrArg alpha h.1))
    · exact Or.inr (hsx.symm.trans (congrArg alpha h.1))
  have hcompact : IsCompact (closure U) :=
    dQc.of_isClosed_subset isClosed_closure hsub
  obtain ⟨m, face, F, b, hF, hFi, hsource, o7, fq, cW, hinter,
      hcover, v0, v1, hv0, hv1⟩ :=
    oEp ha hb hA hB hai hbi bfC
      (fun p hp => bi5 p (Ioo_subset_Icc_self hp)) lc1 hbase j6 bAl yP
      hU hV hdisj hfU hfV hcompact
  exact uEL N face F b
    hF hFi hsource o7 fq hinter cW ha hb hA hB hai hbi hbase j6 nZ
    ha0 bfC ow hunit horth hab bte agL hU hV hdisj hfU hfV hclosure
    aNL as2 hsub hcover v0 v1 hv0 hv1
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology ContDiff Manifold Matrix
namespace PoincareMT
theorem uEJ
    (N : ajz)
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T : Bool → ℝ) {S speed : ℝ} (hg : ∀ e, Qb ℝ ∞ (gamma e))
    (hs : Qb ℝ ∞ sigma) (hT : ∀ e, 0 < T e) (hS : 0 < S) (oM : 0 < speed)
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
    (l7 : ∀ t ∈ Ioo 0 (T false), deriv (gamma false) t ≠ 0)
    (cfT : deriv (gamma false) 0 ≠ 0)
    (horth : N.metric.inner (gamma false 0) (deriv (gamma false) 0) (deriv sigma 0) = 0)
    (ow : N.metric.og (gamma true) (Icc 0 (T true)))
    (eND : N.metric.og sigma (Icc 0 S))
    (hunit : ∀ t ∈ Icc 0 (T true),
      N.metric.inner (gamma true t) (deriv (gamma true) t) (deriv (gamma true) t) = 1)
    (cry : ∀ t ∈ Icc 0 S, N.metric.inner (sigma t) (deriv sigma t) (deriv sigma t) = 1)
    (bAk : Qa ℝ
      (![-deriv (gamma true) (T true), -deriv sigma S] : Fin 2 → d6))
    {a b : ℝ} (aHQ : a ≤ b)
    (bte : InjOn (r9 1) (Icc a b))
    (agL : gamma false '' Icc 0 (T false) = r9 1 '' Icc a b)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (as2 : 0 < inner ℝ (gamma false 0) (deriv sigma 0))
    (hsub : closure U ⊆ ap4) :
    Real.pi / 2 - aMs N.metric N.connection 1 a b ≤
      ∫ x in closure U, N.connection.aF x / 2 ∂N.metric.e6 := by
  have h9m (t : ℝ) (ht : t ∈ Ioo 0 (T true)) : deriv (gamma true) t ≠ 0 := by
    intro hz
    have hu := hunit t (Ioo_subset_Icc_self ht)
    simp only [hz, map_zero] at hu
    norm_num at hu
  have bFv (t : ℝ) (ht : t ∈ Icc 0 S) : deriv sigma t ≠ 0 := by
    intro hz
    have hu := cry t ht
    simp only [hz, map_zero] at hu
    norm_num at hu
  have uEM (e : Bool) : ∀ t ∈ Ioo 0 (T e), deriv (gamma e) t ≠ 0 := by
    cases e
    · exact l7
    · exact h9m
  have bAl : Qa ℝ
      (![deriv (gamma false) 0, deriv sigma 0] : Fin 2 → d6) := by
    rw [linearIndependent_fin2]
    refine ⟨bFv 0 ⟨le_rfl, hS.le⟩, ?_⟩
    intro c he
    change c • deriv sigma 0 = deriv (gamma false) 0 at he
    have hpos := N.metric.pos (gamma false 0) (deriv sigma 0) (bFv 0 ⟨le_rfl, hS.le⟩)
    have ho := horth
    rw [← he, map_smul, smul_apply, smul_eq_mul] at ho
    have hc0 : c = 0 := (mul_eq_zero.mp ho).resolve_right hpos.ne'
    apply cfT
    simpa only [hc0, zero_smul] using he.symm
  have hcompact : IsCompact (closure U) :=
    dQc.of_isClosed_subset isClosed_closure hsub
  obtain ⟨R, v0, vj, v1, hv0, hvj, hv1, _⟩ := uEN
    gamma sigma T hg hs hT hS oM hinj hsi hstart j6 hjoin hreg aks hab has hbs
    uEM (fun t ht => bFv t (Ioo_subset_Icc_self ht)) bAl bAk
    hU hV hUV cW hfV hcompact
  exact uEO N R gamma sigma T hg hs
    hT hS oM hinj hsi hstart j6 hjoin hreg aks hab has hbs l7 cfT horth
    ow eND hunit cry aHQ bte agL hU hV hUV cW hfV hclosure aNL
    as2 hsub v0 vj v1 hv0 hvj hv1
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uEP
    (N : ajz) {alpha beta : ℝ → d6}
    (ha : Qb ℝ ∞ alpha) (hb : Qb ℝ ∞ beta)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (aVI : N.metric.og alpha (Icc 0 A))
    (aVJ : N.metric.og beta (Icc 0 B))
    (aUs : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (aXb : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    (bAl : Qa ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    (bAk : Qa ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (cW : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (hsub : closure U ⊆ ap4)
    {K : ℝ} (hK : N.aW9 K)
    (cQ : max K 0 * aAU N.metric < Real.pi) :
    N.metric.agT (alpha 0) (deriv alpha 0) (deriv beta 0) +
        N.metric.agT (alpha A) (-deriv alpha A) (-deriv beta B) ≤
      max K 0 * aAU N.metric ∧
    (∃ (phi : d6 → ℝ × ℝ)
        (L : d6 ≃L[ℝ] (ℝ × ℝ)),
      HasFDerivAt phi L.toContinuousLinearMap (alpha 0) ∧ phi (alpha 0) = 0 ∧
      L.symm (1, 0) = deriv alpha 0 ∧ L.symm (0, 1) = deriv beta 0 ∧
      (∀ᶠ z in 𝓝 (alpha 0), z ∈ closure U ↔ 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2)) ∧
    ∃ (phi : d6 → ℝ × ℝ)
      (L : d6 ≃L[ℝ] (ℝ × ℝ)),
      HasFDerivAt phi L.toContinuousLinearMap (alpha A) ∧ phi (alpha A) = 0 ∧
      L.symm (1, 0) = -deriv alpha A ∧ L.symm (0, 1) = -deriv beta B ∧
      (∀ᶠ z in 𝓝 (alpha A), z ∈ closure U ↔ 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) := by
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
  have hcompact : IsCompact (closure U) :=
    dQc.of_isClosed_subset isClosed_closure hsub
  obtain ⟨R, v0, v1, hv0, hv1⟩ := uEQ
    ha hb hA hB hai hbi dAI bVF hbase j6 nZ bAl bAk
    hU hV hUV cW hfV hcompact
  have hangle := uER N R ha hb hA hB hai hbi
    hbase j6 nZ aVI aVJ aUs aXb hU hV hUV cW hfV
    hclosure aNL v0 v1 hv0 hv1
  have hbound := hangle.trans
    (gvg N hK hcompact hsub)
  have hn0 := oEq
    N.metric R.coordinates R.basis v0.1
  have hn1 := oEq
    N.metric R.coordinates R.basis v1.1
  have ceI : avo N.metric R.coordinates R.basis v0.1 <
      Real.pi := by linarith only [hbound, hn1, cQ]
  have dOX : avo N.metric R.coordinates R.basis v1.1 <
      Real.pi := by linarith only [hbound, hn0, cQ]
  obtain ⟨aSF, L0, hd0, hz0, uES, uET, hr0, hf0⟩ :=
    oEr R N.metric ha hb hA hB hai hbi
      hbase bAl hU hV hUV cW hfV v0 hv0 ceI
  obtain ⟨bLI, L1, hd1, hz1, uEU, uEV, hr1, hf1⟩ :=
    uEW R N.metric ha hb hA hB hai hbi
      j6 bAk hU hV hUV cW hfV v1 hv1 dOX
  refine ⟨?_, ⟨aSF, L0, hd0, hz0, uES, uET, hr0⟩,
    bLI, L1, hd1, hz1, uEU, uEV, hr1⟩
  rwa [hf0, hf1] at hbound
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
namespace PoincareMT
theorem uEY
    (G : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (aVI : G.og alpha (Icc 0 A))
    (aVJ : G.og beta (Icc 0 B)) (j6 : beta B = alpha A)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B)) :
    deriv alpha A ≠ deriv beta B := by
  have oEs {eta : ℝ → d6} {T : ℝ}
      (hg : G.og eta (Icc 0 T)) :
      G.og (fun t => eta (T - t)) (Icc 0 T) := by
    intro t ht
    have h := hg.bip (-1) T t
      (show -1 * t + T ∈ Icc 0 T from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    simpa only [neg_one_mul, sub_eq_add_neg, add_comm] using h
  have axW : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha (A - s) = beta (B - t) → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B) := by
    intro s hs t ht he
    rcases nZ (A - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (B - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ he with h | h
    · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
  have hne := oEt G hA hB
    (oEs aVI) (oEs aVJ) (by simpa only [sub_zero] using j6) axW
  intro he
  apply hne
  simpa only [deriv_comp_const_sub, sub_zero] using congrArg Neg.neg he
theorem uEZ
    (N : ajz) {K : ℝ} (hK : N.aW9 K)
    (cQ : max K 0 * aAU N.metric < Real.pi)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V)
    (hUV : Disjoint U V) (hcover : U ∪ V = (frontier U)ᶜ)
    (cW : frontier U = frontier V) (hsub : closure U ⊆ ap4)
    {alpha beta : ℝ → d6} (ha : Qb ℝ ∞ alpha)
    (hb : Qb ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (aVI : N.metric.og alpha (Icc 0 A))
    (aVJ : N.metric.og beta (Icc 0 B))
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (aUs : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (aXb : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    (cZ6 : MapsTo alpha (Icc 0 A) (closure U))
    (cZ7 : MapsTo beta (Icc 0 B) (closure U))
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : HasFDerivAt phi L.toContinuousLinearMap (alpha 0)) (hzero : phi (alpha 0) = 0)
    (aij : ∀ᶠ z in 𝓝 (alpha 0),
      z ∈ closure U → 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) :
    Qa ℝ (![-deriv alpha A, -deriv beta B] : Fin 2 → d6) := by
  have a7r : deriv alpha A ≠ -deriv beta B := by
    intro he
    obtain ⟨gamma, hleft, _, hg, ow, hg0, hgT, himage⟩ :=
      oEu N.metric ha hb
        aVI aVJ hA hB j6.symm he
    have iJ : gamma =ᶠ[𝓝 (0 : ℝ)] alpha := by
      filter_upwards [Iio_mem_nhds hA] with t ht
      exact hleft t ht.le
    have uE0 : N.metric.inner (gamma 0) (deriv gamma 0 : d6)
        (deriv gamma 0 : d6) = 1 := by
      rw [hg0, iJ.deriv_eq]
      exact aUs 0 ⟨le_rfl, hA.le⟩
    have hunit : ∀ t ∈ Icc 0 (A + B),
        N.metric.inner (gamma t) (deriv gamma t) (deriv gamma t) = 1 := by
      intro t ht
      simpa only [a4e] using
        ery N (add_pos hA hB) ow Subset.rfl
          (by simpa only [a4e] using uE0) t ht
    have abP : MapsTo gamma (Icc 0 (A + B)) (closure U) := by
      apply mapsTo_iff_image_subset.mpr
      rw [himage]
      exact union_subset (mapsTo_iff_image_subset.mp cZ6) (mapsTo_iff_image_subset.mp cZ7)
    have hinj := h8S N hK cQ
      hU hV hpV hbV hUV hcover cW hsub hg ow hunit abP L
      (hg0.symm ▸ jw) (hg0.symm ▸ hzero) (hg0.symm ▸ aij)
    exact (add_pos hA hB).ne (hinj ⟨le_rfl, (add_pos hA hB).le⟩
      ⟨(add_pos hA hB).le, le_rfl⟩ (hg0.trans (hbase.symm.trans hgT.symm)))
  have hne := uEY N.metric hA hB aVI aVJ j6 nZ
  have huB : N.metric.inner (alpha A) (deriv beta B : d6)
      (deriv beta B : d6) = 1 := by
    rw [← j6]
    exact aXb B ⟨hB.le, le_rfl⟩
  apply oDH N.metric (alpha A)
    (-deriv alpha A) (-deriv beta B)
  · simpa only [map_neg, neg_apply, neg_neg] using aUs A ⟨hA.le, le_rfl⟩
  · simpa only [map_neg, neg_apply, neg_neg] using huB
  · intro he
    exact hne (neg_injective he)
  · intro he
    apply a7r
    simpa only [neg_neg] using congrArg Neg.neg he
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oG6
    (N : ajz) {K : ℝ} (hK : N.aW9 K)
    (cQ : max K 0 * aAU N.metric < Real.pi)
    {a b : ℝ} (hinj : InjOn (r9 1) (Icc a b))
    {C U V : Set d6} (hC : IsCompact C)
    (kO : ∀ p ∈ Ioo a b, r9 1 p ∉ C)
    (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V)
    (hdisj : Disjoint U V) (hcover : U ∪ V = (frontier U)ᶜ)
    (hfU : frontier U = r9 1 '' Icc a b ∪ C)
    (hfV : frontier V = frontier U) (hsub : closure U ⊆ ap4)
    (e : d6 → d6) (he : Qb ℝ ∞ e)
    (normal : ℝ → d6)
    (hbase : ∀ p ∈ Ioo a b, e !₂[p, 0] = r9 1 p)
    (hderiv : ∀ p ∈ Ioo a b, HasDerivAt (fun t => e !₂[p, t]) (normal p) 0)
    (as2 : ∀ p ∈ Ioo a b, 0 < inner ℝ (r9 1 p) (normal p))
    (hunit : ∀ p ∈ Ioo a b,
      N.metric.inner (r9 1 p) (normal p) (normal p) = 1)
    {R : ℝ} (hR : 0 < R) (bhd : ℝ → ℝ)
    (aq5 : ∀ p ∈ Ioo a b, 0 < bhd p ∧
      (bhd p = R ∨ ‖e !₂[p, bhd p]‖ = 1 ∨
        ‖e !₂[p, bhd p]‖ = 2))
    (ow : ∀ p ∈ Ioo a b, N.metric.og
      (fun t => e !₂[p, t]) (Icc 0 (bhd p))) :
    ∃ height : ℝ → ℝ, Measurable height ∧
      (∀ p ∉ Ioo a b, height p = 0) ∧
      (∀ p ∈ Ioo a b, 0 < height p ∧ height p ≤ R ∧ height p ≤ bhd p ∧
        (∀ t ∈ Ioo (0 : ℝ) (height p), e !₂[p, t] ∈ U) ∧
        e !₂[p, height p] ∈ closure U ∧
        (height p = R ∨ e !₂[p, height p] ∈ frontier U)) ∧
      ∀ p ∈ Ioo a b, InjOn (fun t => e !₂[p, t]) (Icc 0 (height p)) := by
  obtain ⟨height, hh, hzero, kS⟩ :=
    uP6 hinj hC kO
      hU hV hdisj hfU hfV hsub e he.continuous normal hbase hderiv as2
      hR bhd aq5
  refine ⟨height, hh, hzero, kS, ?_⟩
  intro p hp
  let q : ℝ → d6 := fun t => e !₂[p, t]
  have hq : Qb ℝ ∞ q := he.comp (by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun _ : ℝ => p)
      exact contDiff_const
    · change ContDiff ℝ ∞ (fun t : ℝ => t)
      exact contDiff_id)
  have hq0 : q 0 = r9 1 p := hbase p hp
  have hqd0 : deriv q 0 = normal p := (hderiv p hp).deriv
  have bHB : ‖q 0‖ = 1 := by
    rw [hq0]
    exact bg7 p
  have uP8 : 0 < inner ℝ (q 0) (deriv q 0) := by
    rw [hq0, hqd0]
    exact as2 p hp
  have uP9 : N.metric.inner (q 0) (jV (n := 2) q 0)
      (jV (n := 2) q 0) = 1 := by
    rw [a4e, hqd0]
    erw [hq0]
    exact hunit p hp
  have hIcc : Icc (0 : ℝ) (height p) ⊆ Icc 0 (bhd p) :=
    Icc_subset_Icc le_rfl (kS p hp).2.2.1
  have oM := ery N
    (kS p hp).1 (ow p hp) hIcc uP9
  apply uPZ N hK cQ hU hV hpV hbV
    hdisj hcover hfV.symm hsub hq (fun t ht => ow p hp t (hIcc ht))
    (kS p hp).1 bHB uP8
  · intro t ht
    simpa only [a4e] using oM t ht
  · exact (kS p hp).2.2.2.1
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
theorem uNC
    (N : ajz) {U V : Set d6}
    (R : bLO (closure U))
    {base alpha beta : ℝ → d6} {D A B : ℝ}
    (hc : Qb ℝ ∞ base) (ha : Qb ℝ ∞ alpha) (hb : Qb ℝ ∞ beta)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hci : InjOn base (Icc 0 D)) (hai : InjOn alpha (Icc 0 A))
    (hbi : InjOn beta (Icc 0 B))
    (cHR : ∀ t ∈ Ioo 0 D, deriv base t ≠ 0)
    (bqE : base 0 = alpha 0) (bqF : base D = beta 0)
    (nZ : alpha A = beta B)
    (aM6 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base s = alpha t → s = 0 ∧ t = 0)
    (aO8 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base s = beta t → s = D ∧ t = 0)
    (ao6 : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, alpha s = beta t → s = A ∧ t = B)
    (cfT : deriv base 0 ≠ 0) (eMt : deriv base D ≠ 0)
    (bvA : N.metric.inner (base 0) (deriv base 0) (deriv alpha 0) = 0)
    (ffu : N.metric.inner (base D) (deriv base D) (deriv beta 0) = 0)
    (eNJ : N.metric.og alpha (Icc 0 A))
    (iaY : N.metric.og beta (Icc 0 B))
    (ia1 : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (ffv : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    {a b : ℝ} (aHQ : a ≤ b)
    (bte : InjOn (r9 1) (Icc a b))
    (agL : base '' Icc 0 D = r9 1 '' Icc a b)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hfV : frontier V = frontier U)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (bvB : 0 < inner ℝ (base 0) (deriv alpha 0))
    (fMc : 0 < inner ℝ (base D) (deriv beta 0))
    (hsub : closure U ⊆ ap4)
    (v0 v1 vT : Euler.ali R.coordinates R.basis)
    (hv0 : v0.1 = base 0) (hv1 : v1.1 = base D) (hvT : vT.1 = alpha A) :
    avo N.metric R.coordinates R.basis vT.1 ≤
      (∫ x in closure U, N.connection.aF x / 2 ∂N.metric.e6) +
        aMs N.metric N.connection 1 a b := by
  classical
  let Q (i : Fin R.count) := N.metric.fbu
    (awf (R.coordinates i) (R.basis i))
    (ce0 (R.coordinates i) (R.basis i) (R.yF i))
    (cyV (R.coordinates i) (R.basis i) (R.smooth i))
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 D) : ‖base t‖ = 1 := by
    have hp : base t ∈ r9 1 '' Icc a b := by
      rw [← agL]
      exact mem_image_of_mem base ht
    obtain ⟨s, _, hs⟩ := hp
    rw [← hs, bg7]
  have bfC (t : ℝ) (ht : t ∈ Ioo 0 A) : deriv alpha t ≠ 0 := by
    intro hz
    have hu := ia1 t (Ioo_subset_Icc_self ht)
    simp only [hz, map_zero] at hu
    norm_num at hu
  have bi5 (t : ℝ) (ht : t ∈ Ioo 0 B) : deriv beta t ≠ 0 := by
    intro hz
    have hu := ffv t (Ioo_subset_Icc_self ht)
    simp only [hz, map_zero] at hu
    norm_num at hu
  have hangle := uNM N R Q hc ha hb
    hD hA hB hci hai hbi cHR bfC bi5 bqE bqF nZ aM6 aO8 ao6
    cfT eMt bvA ffu hU hV hUV cW hfV hclosure aNL
    (hnorm 0 ⟨le_rfl, hD.le⟩) (hnorm D ⟨hD.le, le_rfl⟩) bvB fMc hsub
    v0 v1 vT hv0 hv1 hvT
  let gamma (e : Bool) := if e then beta else base
  let T (e : Bool) := if e then B else D
  have hg (e : Bool) : Continuous (gamma e) := by
    cases e
    · exact hc.continuous
    · exact hb.continuous
  have hba : ∀ s ∈ Icc 0 B, ∀ t ∈ Icc 0 A, beta s = alpha t → s = B ∧ t = A := by
    intro s hs t ht he
    exact (ao6 t ht s hs he.symm).symm
  have arA : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ alpha '' Icc 0 A := by
    change frontier U = base '' Icc 0 D ∪ beta '' Icc 0 B ∪ alpha '' Icc 0 A
    exact cW.trans (by ac_rfl)
  let eta (e : Bool) := if e then alpha else beta
  let L (e : Bool) := if e then A else B
  have he (e : Bool) : Qb ℝ ∞ (eta e) := by
    cases e
    · exact hb
    · exact ha
  have bPc (e : Bool) : N.metric.og (eta e) (Icc 0 (L e)) := by
    cases e
    · exact iaY
    · exact eNJ
  have hei (e : Bool) : InjOn (eta e) (Icc 0 (L e)) := by
    cases e
    · exact hbi
    · exact hai
  have dAK (e : Bool) : ∀ t ∈ Icc 0 (L e),
      N.metric.inner (eta e t) (deriv (eta e) t) (deriv (eta e) t) = 1 := by
    cases e
    · exact ffv
    · exact ia1
  have alR (p : Fin R.count × Fin 3)
      (hp : ∀ q : Fin R.count × Fin 3,
        au9 R.face q.1 q.2 = au9 R.face p.1 p.2 → q = p) :
      ((R.face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆
        r9 1 '' Icc a b ∨
      ∃ e, ((R.face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆ eta e '' Icc 0 (L e) := by
    rcases oGM R gamma alpha T hg
        ha.continuous aO8 aM6 hba hU hV hUV arA hfV
        v0 v1 vT hv0 hv1 (hvT.trans nZ) p hp with hs | hs | hs
    · exact Or.inl (hs.trans agL.subset)
    · exact Or.inr ⟨false, hs⟩
    · exact Or.inr ⟨true, hs⟩
  have aqn := oGN N R Q
    aHQ bte eta L he bPc hei dAK alR
  linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Qc ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
  {P : oY.ac5 F circumference}
  {Q : oY.ac5 P.flow auxiliary} {time : ℝ}
  {ad9 agM : ℝ → P.charts.Point}
  {A : agw (P.flow.metric time) ad9 agM} {r epsilon : ℝ}
omit [CompactSpace M] in
theorem la5
    (S : cz4 P Q time ad9 agM A r epsilon) :
    S.separated.minimum.area = aMt (Q.flow.metric time)
      ((anB Q (Q.circle.quotient 0) ∘ S.approximation.first) ∘
        S.separated.eNj.map)
      ((anB Q (Q.circle.quotient S.separated.offset) ∘
        S.approximation.second) ∘ S.separated.feL.map) := by
  rw [juN (S.a9X.of_le (by simp))
    (S.approximation.jwe.comp (anB Q (Q.circle.quotient 0)))
    (S.eNi.of_le (by simp))
    (S.approximation.jwf.comp
      (anB Q (Q.circle.quotient S.separated.offset)))
    S.separated.eNj S.separated.feL]
  exact S.separated.la7
theorem uw0
    (S : cz4 P Q time ad9 agM A r epsilon)
    (htime : time ∈ Icc a b) (hr : 0 < r) (hepsilon : 0 < epsilon)
    (hC2 : ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) 2 S.separated.minimum.map
      {p : aW | p 1 ∈ Icc (0 : ℝ) 1})
    {K mu : ℝ}
    (hsec : ∀ p u v, (Q.flow.connection time).oH p u v ≤ K)
    (mK : ∀ N : ajz,
      N.aW9 K →
      r / 4 < aki N.metric 1 0 acA →
      N.bdL (7 / 800) (r / 4) →
      aAU N.metric < mu →
        (3 / 4 : ℝ) * aki N.metric 1 0 acA ≤
          aki N.metric 2 0 acA)
    (aeW : S.separated.minimum.area < mu) :
    (3 / 4 : ℝ) * aik P.flow (fun y _ => ad9 y) time ≤
      aik P.flow (fun y _ => agM y) time + 2 * epsilon := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  obtain ⟨delta, hdelta, _hquarter, aIF⟩ :=
    uyb S htime hr hC2 (half_pos hepsilon)
  obtain ⟨T, uyc, uyd⟩ := aIF (delta / 2) (half_pos hdelta)
    (half_lt_self hdelta)
  have h := uxT Q.flow time S.separated.minimum
    S.separated.modulus_pos (la5 S) S.separated.conformal
    S.separated.gu3 S.separated.clj
    (fun p hp => (S.separated.gu4 p hp).2.2) T hsec mK aeW
  have nW := (abs_lt.mp uyc).1
  have apz := (abs_lt.mp uyd).2
  linarith only [h, nW, apz, hepsilon]
end PoincareMT.M64.aES
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem v50
    (P : aJL.{u}) :
    ∃ btK : ℝ, 0 < btK ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ btK →
        ∃ C₁ : ℝ, 0 < C₁ ∧
          ∀ {M : Type u} [TopologicalSpace M]
            [ChartedSpace (Qc ℝ (Fin 3)) M]
            [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
            [T2Space M] [T3Space M] [SecondCountableTopology M]
            [ConnectedSpace M],
            ∀ K : oz 3 M,
              IsCompact (Set.univ : Set M) →
              Nonempty (lCd K epsilon C₁) := by
  classical
  obtain ⟨btK, h₃, _, inW⟩ :=
    a0P.wcB P
  refine ⟨btK, h₃, ?_⟩
  intro epsilon hepsilon hε
  obtain ⟨C₁, hC₁, hcases⟩ := inW epsilon hepsilon hε
  refine ⟨C₁, hC₁, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K hcompact
  refine ⟨⟨hepsilon, hC₁, ?_⟩⟩
  by_cases aeV : aWx K
  · have b1Q := iny (aeV 0 le_rfl)
    obtain ⟨Q⟩ := wcz K hcompact b1Q
    exact ⟨.round b1Q Q⟩
  · rcases hcases K aeV hcompact with cQ | aEM
    · obtain ⟨small⟩ := cQ
      exact ⟨.o9P small⟩
    · obtain ⟨A, B, _, _, _, _, S, _, _, _⟩ := aEM
      exact ⟨.eR0 S⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Poincare.Gluing PoincareMT.adN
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
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
structure fhx (D : bL7 H T A1 hA1 phi G q a) where
  subsequence : ℕ → ℕ
  ahP : StrictMono subsequence
  coefficients : ℝ × Qc ℝ (Fin 3) →
    Qc ℝ (Fin 3) →L[ℝ] Qc ℝ (Fin 3) →L[ℝ] ℝ
  dnu : ContDiffOn ℝ ∞ coefficients
    (Icc (-(a / 8)) 0 ×ˢ D.aUA)
  aX1 : ∀ m L, IsCompact L → L ⊆ Icc (-(a / 8)) 0 ×ˢ D.aUA →
    TendstoUniformlyOn
      (fun k => iteratedFDerivWithin ℝ m
        (fun z => ((D.bhu (subsequence k)).metric z.1).c7
          (D.cmh (subsequence k)) z.2) (Icc (-(a / 8)) 0 ×ˢ D.aUA))
      (iteratedFDerivWithin ℝ m coefficients (Icc (-(a / 8)) 0 ×ˢ D.aUA)) atTop L
  flow : letI := D.bje.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := D.bje.isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    bY 3 D.aUA (Icc (-(a / 8)) 0)
  dnv :
    letI := D.bje.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := D.bje.isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ t ∈ Icc (-(a / 8)) 0, ∀ (x : D.aUA) v w,
      (flow.metric t).inner x v w = coefficients (t, x) v w
  gyN :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    letI := D.bje.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := D.bje.isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ (x : D.aUA) v w, (flow.metric 0).inner x v w =
      G.adP.c7 (extChartAt (𝓡 3) q).symm x v w
variable (D : bL7 H T A1 hA1 phi G q a)
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2400000 in
theorem vlK {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ k t, t ∈ Icc (-(a / 8)) 0 → ∀ x : ak9 (D.b9 k),
      ((D.bhu k).connection t).iQ x ≤ K)
    (hderiv : ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ k t, t ∈ Icc (-(a / 8)) 0 →
      ∀ x ∈ D.domain, ((D.bhu k).connection t).aah m
        (D.parametrization k x) ≤ B) : Nonempty (fhx D) := by
  classical
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let := D.bje.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := D.bje.isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let U : Unit → Set (Qc ℝ (Fin 3)) := fun _ => D.aUA
  let hU : ∀ i, IsOpen (U i) := fun _ => D.bje
  let J := Icc (-(a / 8)) 0
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by linarith [D.iO])
  have hzero : (0 : ℝ) ∈ J := ⟨by linarith [D.iO], le_rfl⟩
  obtain ⟨eta, jh, B, hB, qO, yP⟩ := D.vlY hK kq hderiv
  have dnw : ∀ m L, IsCompact L → L ⊆ J ×ˢ D.aUA → TendstoUniformlyOn
      (fun k => iteratedFDerivWithin ℝ m
        (fun z => ((D.bhu (eta k)).metric z.1).c7
          (D.cmh (eta k)) z.2) (J ×ˢ D.aUA))
      (iteratedFDerivWithin ℝ m B (J ×ˢ D.aUA)) atTop L := by
    intro m L hL hsub
    apply (qO m L hL hsub).congr
    apply Eventually.of_forall
    intro k
    have heq : EqOn
        (fun z => ((D.bhu (eta k)).metric z.1).c7
          (D.parametrization (eta k)) z.2)
        (fun z => ((D.bhu (eta k)).metric z.1).c7
          (D.cmh (eta k)) z.2) (J ×ˢ D.aUA) :=
      fun z hz => (D.oUy (eta k) z.1 hz.2).symm
    exact (heq.iteratedFDerivWithin m).mono hsub
  have hpoint (t : ℝ) (ht : t ∈ J) (x : Qc ℝ (Fin 3))
      (hx : x ∈ D.aUA) :
      Tendsto (fun k => ((D.bhu (eta k)).metric t).c7
        (D.cmh (eta k)) x) atTop (𝓝 (B (t, x))) := by
    have nQ := dnw 0 {(t, x)} isCompact_singleton
      (singleton_subset_iff.mpr ⟨ht, hx⟩)
    have hcoeff := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → ℝ × Qc ℝ (Fin 3))).comp_tendstoUniformlyOn nQ
    simpa only [Function.comp_apply, iteratedFDerivWithin_zero_apply] using
      hcoeff.tendsto_at (mem_singleton (t, x))
  obtain ⟨alpha, _, aal, _, hell⟩ := D.oUq hK kq
  have hex : ∀ t : J, ∃ g : a7w U hU (),
      ∀ (x : D.aUA) v w, g.inner x v w = B (t, x) v w := by
    intro t
    apply gxE U hU
      (fun k => ((D.bhu (eta k)).metric t).c7
        (D.cmh (eta k))) (fun x => B (t, x)) ()
    · exact hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x hx => ⟨t.property, hx⟩)
    · intro k x _ v w
      exact ((D.bhu (eta k)).metric t).symm _ _ _
    · intro x hx v w
      exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ (_ →L[ℝ] ℝ) v).continuous.tendsto _).comp
          (hpoint t t.property x hx))
    · intro x hx
      refine ⟨alpha, aal, ?_⟩
      filter_upwards [jh.tendsto_atTop.eventually hell] with k hk
      intro v
      rw [D.oUy (eta k) t hx]
      exact (hk t t.property x (D.lp9 hx) v).1
  choose cRp idN using hex
  let g : ℝ → a7w U hU () := fun t =>
    if ht : t ∈ J then cRp ⟨t, ht⟩ else cRp ⟨0, hzero⟩
  have hcoeff : ∀ t ∈ J, ∀ (x : D.aUA) v w, (g t).inner x v w = B (t, x) v w := by
    intro t ht x v w
    simpa only [g, dif_pos ht] using idN ⟨t, ht⟩ x v w
  have hg : RiemannianMetric.ahF g J :=
    idO U hU () g B hB hcoeff
  obtain ⟨F, hF⟩ := llC U hU hJ
    (fun k => D.bhu (eta k)) () (fun k => D.if2 (eta k))
    (fun k => D.oUt (eta k)) g hg B hcoeff dnw
  refine ⟨{
    subsequence := eta
    ahP := jh
    coefficients := B
    dnu := hB
    aX1 := dnw
    flow := F
    dnv := ?_
    gyN := ?_ }⟩
  · simpa only [hF] using hcoeff
  · intro x v w
    rw [hF, hcoeff 0 hzero, yP x x.property]
end PoincareMT.nF.adv.bL7
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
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
def fO7 (k : ℕ) : ℝ :=
  (E (D.bfP k + H.shift)).flow.scalar
    ⟨(E (D.bfP k + H.shift)).time, (E (D.bfP k + H.shift)).basepoint⟩
theorem jDn (k : ℕ) : 0 < D.fO7 k :=
  H.aez (D.bfP k)
theorem vmv (jw : StrictMono phi) :
    Tendsto D.fO7 atTop atTop := by
  have hi : StrictMono D.bfP :=
    jw.comp (G.ahP.comp (fun _ _ h => Nat.add_lt_add_right h D.offset))
  exact H.oUI.comp hi.tendsto_atTop
def lqf (k : ℕ) (t : ℝ) (ht : t ∈ Icc (-(a / 8)) 0)
    (x : ak9 (D.b9 k)) : (E (D.bfP k + H.shift)).flow.point :=
  zS.fhf (D.b9 k) (D.fO7 k)
    (D.jDn k) (a / 8) (D.fOY k) t ht x
def jDo (k : ℕ) (t : ℝ) (ht : t ∈ Icc (-(a / 8)) 0)
    (x : ak9 (D.b9 k)) : ℝ :=
  aO.agn
    ((E (D.bfP k + H.shift)).flow.connection (D.lqf k t ht x).1)
    (D.lqf k t ht x).2 / D.fO7 k
set_option maxHeartbeats 1200000 in
theorem vmw (P : kD.{u})
    (jw : StrictMono phi) {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ k t, t ∈ Icc (-(a / 8)) 0 → ∀ x : ak9 (D.b9 k),
      ((D.bhu k).connection t).iQ x ≤ K)
    (t : ℝ) (ht : t ∈ Icc (-(a / 8)) 0)
    (x : ∀ k, ak9 (D.b9 k)) :
    Tendsto (fun k => D.jDo k t ht (x k)) atTop (𝓝 0) := by
  apply Real.vdn (B := 9 * K) (by positivity)
    (D.vmv jw)
  · exact Eventually.of_forall fun _ => le_max_right _ _
  · apply Eventually.of_forall
    intro k
    exact zS.oSP
      (D.b9 k) (D.raw k) (D.fO7 k) (D.jDn k) P
      (a / 8) (by linarith [D.iO]) (D.fOY k) t ht (x k) (kq k t ht (x k))
  · apply Eventually.of_forall
    intro k
    have htime := zS.oSM
      (D.b9 k) (D.fO7 k) (D.jDn k)
      (a / 8) (D.fOY k) t ht (x k)
    exact ((E (D.bfP k + H.shift)).amQ _ htime
      (D.lqf k t ht (x k)).2).2
theorem vmx (P : kD.{u})
    (k : ℕ) (t : ℝ) (ht : t ∈ Icc (-(a / 8)) 0)
    (x : ak9 (D.b9 k)) (v w : TangentSpace (𝓡 3) x) :
    -D.jDo k t ht x * M04.aj1 ((D.bhu k).metric t) x v w ≤
      ((D.bhu k).connection t).jW x v w v w :=
  zS.oSO (D.b9 k) (D.raw k)
    (D.fO7 k) (D.jDn k) P (a / 8)
    (by linarith [D.iO]) (D.fOY k) t ht x v w
end PoincareMT.nF.adv.bL7
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 2400000 in
theorem vmd :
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
          ∀ D₀ : aO G.adP,
            ∃ j : ℕ, ∃ L : d9 G.adP,
              L.epsilon = 3 * epsilon / 2 ∧ L.center = G.base ∧
              L.scale = (4 * max C 2)⁻¹ ∧ L.connection = D₀ ∧
              L.carrier ⊆ G.exhaustion j ∧
              ∀ᶠ k in atTop, j ≤ k ∧ ∃ N : d9
                ((E (W.ac2 (G.subsequence k) + H.shift)).flow.metric
                  (E (W.ac2 (G.subsequence k) + H.shift)).time),
                N.epsilon = 2 * epsilon ∧
                N.center = ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.center ∧
                N.scale = ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.scale ∧
                N.connection =
                  ((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.connection ∧
                N.carrier = (H.aD8 W.iG W.radius W.radius_pos
                  W.ac2 G k) '' L.region (-(2 * epsilon)⁻¹) (2 * epsilon)⁻¹ ∧
                N.lK = (H.aD8 W.iG W.radius W.radius_pos
                  W.ac2 G k) '' L.lK ∧
                ∀ z : e8, N.cO z =
                  H.aD8 W.iG W.radius W.radius_pos
                    W.ac2 G k (L.cO z) := by
  obtain ⟨l8, hpos, cQ, oC⟩ := vme.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H hepsilon W G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀
  obtain ⟨j, hj⟩ := oC H hepsilon W G D₀
  obtain ⟨k₀, _, L, gyP, cIt, gyQ, lqc, ctX, _⟩ := hj.exists
  have aYS : 0 < epsilon := by linarith [L.epsilon_pos]
  have lX : L.epsilon < 2 * epsilon := by rw [gyP]; linarith
  have kF : 2 * epsilon < 1 / 2 := by linarith [hepsilon.trans cQ]
  refine ⟨j, L, gyP, cIt, gyQ, lqc, ctX, ?_⟩
  exact (eventually_ge_atTop j).and
    (H.vmf W.iG W.radius W.radius_pos
      W.ac2 G L j ctX cIt gyQ (2 * epsilon) lX kF)
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 3200000 in
theorem oT7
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
          ∀ (D0 : aO G.adP) (q : G.f9.carrier)
            (L : d9 G.adP), L.center = G.base →
            ∀ (sigma : ℕ → ℕ), StrictMono sigma →
            ∀ (f : ℕ → aZ → ℝ),
              (∀ k, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f k)) →
              (∀ k z, |f k z| < epsilon⁻¹ / 32) →
              (∀ k, (H.aD8 W.iG W.radius W.radius_pos
                W.ac2 G (sigma k)) '' L.lK =
                  range (fun z =>
                    ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
                      (z, f k z))) →
              (∀ᶠ k in atTop, (G.embedding (sigma k) q).val.val ∉
                ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK
                  (f k)) →
              ∃ J : ∀ k, zS
                (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow
                (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time epsilon,
                (∀ k, (J k).center = (G.embedding (sigma k) q).val.val) ∧
                0 < (D0.aF q)⁻¹ ∧
                Tendsto (fun k =>
                  (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.scalar
                    ⟨(E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time,
                      (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).basepoint⟩ *
                        (J k).scale ^ 2) atTop (𝓝 (D0.aF q)⁻¹) ∧
                ∃ eta : ℝ, 0 < eta ∧ eta < W.radius ∧ ∀ᶠ k in atTop,
                  ∀ x ∈ (J k).carrier,
                    |((J k).dD x).2| ≤ 3 * epsilon⁻¹ / 4 →
                    ∃ hx : x ∈ (W.iG
                      (W.ac2 (G.subsequence (sigma k)))).aeb,
                      ((H.aAj W.iG (W.ac2 (G.subsequence (sigma k)))).edist
                        (H.aGj W.iG (W.ac2 (G.subsequence (sigma k))))
                        ⟨x, hx⟩).toReal < W.radius - eta := by
  obtain ⟨aLY, aja, a2H, ads⟩ :=
    vk9.{u}
  obtain ⟨avU, aAO, _, aSb⟩ :=
    oUr P
  refine ⟨min aLY avU, lt_min aja aAO,
    (min_le_left _ _).trans a2H, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q L hL sigma oO f hf hbound bdH kH
  have dQm : epsilon ≤ aLY := hepsilon.trans (min_le_left _ _)
  have eP0 : epsilon ≤ avU := hepsilon.trans (min_le_right _ _)
  have kF : epsilon < 1 / 2 := (dQm.trans a2H).trans_lt (by norm_num)
  obtain ⟨J0, hcenter, ha, hconv, jg⟩ :=
    aSb H W.iG eP0 W.radius W.radius_pos W.ac2 G D0 q
  let J := fun k => J0 (sigma k)
  let N := fun k => bPt (J k) kF
  let a := (D0.aF q)⁻¹
  let aSa := Real.sqrt (a / 2)
  have bhb : 0 < aSa := Real.sqrt_pos.mpr (half_pos ha)
  have hfloor : ∀ᶠ k in atTop, aSa ≤ Real.sqrt
      ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.scalar
        ⟨(E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time,
          (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).basepoint⟩) *
            (N k).scale := by
    filter_upwards [oO.tendsto_atTop.eventually jg] with k hk
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) (J k).iO.le, ?_⟩
    rw [mul_pow, Real.sq_sqrt (H.aez _).le]
    exact hk.1
  have hbase (k : ℕ) :
      (H.aGj W.iG (W.ac2 (G.subsequence (sigma k)))).val ∈
        range (fun z =>
          ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
            (z, f k z)) := by
    have hb : G.base ∈ L.lK := hL ▸ L.aay
    have hh := mem_image_of_mem
      (H.aD8 W.iG W.radius W.radius_pos
        W.ac2 G (sigma k)) hb
    rw [bdH k] at hh
    simpa only [H.lp2, aGj] using hh
  have ae0 : ∀ᶠ k in atTop,
      (H.aGj W.iG (W.ac2 (G.subsequence (sigma k)))).val ∈
        range (fun z =>
          ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.cO
            (z, f k z)) ∧
      (N k).center ∉
        ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.avK (f k) := by
    filter_upwards [kH] with k hk
    refine ⟨hbase k, ?_⟩
    change (J0 (sigma k)).center ∉ _
    rwa [hcenter]
  obtain ⟨eta, jh, d8w, aby⟩ := ads H W dQm G D0 q sigma oO N
    (fun _ => rfl) (fun k => hcenter (sigma k)) f hf hbound ae0 aSa bhb hfloor
  exact ⟨J, (fun k => hcenter (sigma k)), ha, hconv.comp oO.tendsto_atTop,
    eta, jh, d8w, aby⟩
end PoincareMT.nF.adv
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.lN.Uniqueness
noncomputable def fmo
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Diffeomorph (𝓡 3) (𝓡 3) cZ cZ ∞ where
  toFun := aav A
  invFun := aav A⁻¹
  left_inv := by
    intro x
    simpa only [inv_inv] using jRN A⁻¹ x
  right_inv := jRN A
  contMDiff_toFun := contMDiff_iff_contDiff.mpr
    (Matrix.toEuclideanLin A.1).toContinuousLinearMap.contDiff
  contMDiff_invFun := contMDiff_iff_contDiff.mpr
    (Matrix.toEuclideanLin (A⁻¹).1).toContinuousLinearMap.contDiff
theorem eUu (P : aov)
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    (x : cZ) :
    D.aF x = D.aF (‖x‖ • EuclideanSpace.single (2 : Fin 3) 1) ∧
      g.edist 0 x = g.edist 0 (‖x‖ • EuclideanSpace.single (2 : Fin 3) 1) := by
  obtain ⟨A, hA⟩ := fmm x
  let e := fmo A
  have he : ame g g e 1 := by
    intro y u v
    change g.inner (aav A y)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) y u)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) y v) = _
    simpa only [one_mul] using nY A y u v
  have H := P.bkE cZ cZ g g e 1 zero_lt_one he
  have hAx : e (‖x‖ • EuclideanSpace.single (2 : Fin 3) 1) = x := hA
  have hAz : e 0 = 0 := (Matrix.toEuclideanLin A.1).map_zero
  constructor
  · have hs := H.scalar_eq D D (‖x‖ • EuclideanSpace.single (2 : Fin 3) 1)
    rw [hAx, div_one] at hs
    exact hs
  · have hd := H.edist_eq 0 (‖x‖ • EuclideanSpace.single (2 : Fin 3) 1)
    rw [hAz, hAx, Real.sqrt_one, ENNReal.ofReal_one, one_mul] at hd
    exact hd
end PoincareMT.lN.Uniqueness
namespace PoincareMT.agj
open lN.Uniqueness
theorem xbq (P : aov)
    {g₀ : k5} (E : agj g₀) :
    ∃ B H : ℝ, 0 < B ∧ 0 < H ∧ ∀ t ∈ Ico 0 E.flow.base.lifetime,
      ∀ x : cZ, x ≠ 0 → H ≤ (E.flow.connection t).aF x →
      arC (E.flow.metric t) ‖x‖ *
        Real.sqrt ((E.flow.connection t).aF x) ≤ B := by
  obtain ⟨B, H, hB, hH, hbound⟩ := E.xbW P
  refine ⟨B, H, hB, hH, ?_⟩
  intro t ht x hx tW
  have hs := (eUu P (E.flow.connection t)
    (E.apb t ht) x).1
  rw [hs] at tW ⊢
  exact hbound t ht ‖x‖ (norm_pos_iff.mpr hx) tW
end PoincareMT.agj
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qLa
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ))
    (e : α → Qd (lY ι κ L) V3)
    (hi : Fintype.card ι = 2) :
    ccO ι κ L e := by
  classical
  intro hdim hindex hdis eBH he D hD
  let := hdis
  let := eBH
  obtain ⟨bD⟩ := hD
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
  obtain ⟨d,mEj,kO⟩ :=
    bD.aaqH he hdim hi c hno K
      (fun z => (g z : lY ι κ L)) hf abw hgi hreal
  exact aaqI L hdim hindex he bD
    (by omega) d K (fun z => (g z : lY ι κ L)) abw hgi hreal
    mEj hmax kO
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qK9
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ))
    (e : α → Qd (lY ι κ L) V3)
    (hzero : Fintype.card ι = 0) :
    ccO ι κ L e := by
  intro hdim hindex hdis eBH he D hD
  let := hdis
  let := eBH
  obtain ⟨bD⟩ := hD
  obtain ⟨charts,N,hN,cW,hne,hI,yI,ano⟩ :=
    aaqG L hdim hindex he bD
  obtain ⟨F,C,_,_,hFR,hF,_,hFD⟩ :=
    aaqS L hzero he bD hN (hne.mono inter_subset_left)
  obtain ⟨hopen,auI,hI',fE2,plM⟩ :=
    aaqT he hI hN cW yI ano F hFR hF
      hFD.image_subset
  exact ⟨range (fun c : charts => F.transOpenPartialHomeomorph c.val),
    F ⁻¹' N,hopen,auI,hI'.range,fE2.iML,plM.eBG⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry Geometry.dgc
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.aarb
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)} (bD : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    ∃ (charts : Set (OpenPartialHomeomorph (lY ι κ L) V3))
      (N : Set (lY ι κ L)),
      let a := (Subtype.val : charts → OpenPartialHomeomorph (lY ι κ L) V3)
      let R := p7 ι κ L
      IsOpen N ∧ D ∪ frontier R ⊆ N ∧
      alo a (closure (R \ D)) ∧ j3 a R ∧
      Nonempty (aiV ι κ L a D) ∧
      aIT e a (ContinuousMap.id R) ((Subtype.val : R → lY ι κ L) ⁻¹' N) ∧
      aIT a e (ContinuousMap.id R) ((Subtype.val : R → lY ι κ L) ⁻¹' N) ∧
      aIT e a (ContinuousMap.id (univ : Set (lY ι κ L)))
        ((Subtype.val : ↥(univ : Set (lY ι κ L)) → lY ι κ L) ⁻¹' N) ∧
      aIT a e (ContinuousMap.id (univ : Set (lY ι κ L)))
        ((Subtype.val : ↥(univ : Set (lY ι κ L)) → lY ι κ L) ⁻¹' N) := by
  classical
  let R := p7 ι κ L
  let E := closure (R \ D)
  obtain ⟨t₀,f,K,H,g,hf,hfi,hK,hH,hg,abw,ν,hν,c,hno,hmax,_⟩ :=
    bD.aaNA L hdim hi he
  let := hν
  have hgi : InjOn (fun z => (g z : lY ι κ L)) K.space := by
    intro x hx y hy hxy
    have heq : H.symm ⟨x,hx⟩ = H.symm ⟨y,hy⟩ :=
      Subtype.ext ((hg ⟨x,hx⟩).symm.trans (hxy.trans (hg ⟨y,hy⟩)))
    exact congrArg Subtype.val (H.symm.injective heq)
  have hreal : ∀ x ∈ E, f x ∈ K.space ∧ (g (f x) : lY ι κ L) = x := by
    intro x hx
    have hh := hH ⟨x,hx⟩
    refine ⟨hh ▸ (H ⟨x,hx⟩).property,?_⟩
    rw [←hh,hg]
    exact congrArg Subtype.val (H.symm_apply_apply ⟨x,hx⟩)
  obtain ⟨cut,_,_,_,_,P,hP,hEP,heP,τ,hτ,F,W,heB,aCk,_,e0j,hW,
    iMK,_,_,_,hDW,hFc,hF,_,hcap,kS,hdis,
    atlas,_,ha,hrep,hI,hDc,_,_,_⟩ :=
    bD.aaNB L hdim hi he c K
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
  obtain ⟨Q,t,hQ,cD7,hO,cW,hne,a,hret,hIa,_,_⟩ :=
    bD.aaNs L cut he hdim hi hP heP hEP heB aCk phi
      (hFc.prodMk continuous_const) aDI d7e (fun i => cap i (F '' cut.ports i))
      (by simpa only [phi,image_comp] using hcap) hdis
      (by simpa only [phi,image_comp,inter_comm] using iMK)
      (by simpa only [phi,image_comp] using hW)
      (by simpa only [phi,image_comp] using hDW) atlas ha cP0
      (by simpa only [phi,image_comp] using hI)
      (by simpa only [phi,image_comp] using hDc)
  have hint := (bD.bQQ he hdim hi).2.2.2.2.1
  have auI : D ∪ frontier R ⊆ (⋃ i : t,Q i)ᶜ := by
    intro x hx hbad
    obtain ⟨i,hiQ⟩ := mem_iUnion.mp hbad
    have hxE := (hQ i).2.2.2 hiQ
    rw [hint] at hxE
    rcases hx with hx | hx
    · exact hxE.2 hx
    · exact hx.2 hxE.1
  obtain ⟨haR,yI,ano,aEL,fXs⟩ :=
    j3.aaCJ e a he hIa.1 hO
      (fun _ hx => auI (Or.inr hx)) Sum.inl hret
  have eUT : Nonempty (aiV ι κ L
      (Subtype.val : range a → OpenPartialHomeomorph (lY ι κ L) V3) D) := by
    exact ⟨bD.iOj hO (fun _ hx => auI (Or.inl hx))
      (fun i => ⟨a (Sum.inl i),mem_range_self _⟩) hret⟩
  exact ⟨range a,(⋃ i : t,Q i)ᶜ,hO,auI,hIa.range,haR.range,eUT,
    yI.iML,ano.eBG,aEL.iML,fXs.eBG⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 1600000
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Ann" => m9 8 1
theorem aiV.aarc
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qd (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (hI : alo e (closure (p7 ι κ L \ D))) :
    alo e (p7 ι κ L) := by
  classical
  refine ⟨he,?_⟩
  intro S hSR ⟨s⟩
  by_contra hn
  let X := lY ι κ L
  let R := p7 ι κ L
  let E := closure (R \ D)
  obtain ⟨d,hd,_,hmin,_,aT9,aaGU⟩ :=
    b.aaGV he hdim hi hI s hSR hn
  obtain ⟨⟨s₀⟩,keM,hn₀,hDQ,hQ,hCQ,hG,hGs,hpres,hGc,hdegree,mD⟩ := hd
  obtain ⟨aQP,m,n,P,dgw,cQV,acg,hP,hdis,ahb,cW,kL,hint,rP,beB,_⟩ := aT9
  obtain ⟨K,B,p,hK,_,hp,hpi,hps,_,hpp,_⟩ := aaGU
  obtain ⟨f,hf,f7d,fWu,J,hJ,hJs,bmC,asx,hfi,hfE,aBq,hfbc,ftQ,
      cVm,C,M,awT,aqe,k,A,U,u0,u1,hu,hA,hU,hC,hAJ,hfA,dIb,hAE,
      hAq,hUC,hAS,hAF,hAI,i,j,c,d₀,hc,hd₀,hcd,h0,h1,hspan,ad7⟩ :=
    b.aaGW he hdim hi hI
      s₀ keM hn₀ d.2.1 d.2.2 hDQ hQ hCQ hG hGs hpres hGc hdegree mD hmin
      K hK p hp hpi hps hpp aQP dgw cQV n P acg hP hdis ahb
      cW kL hint rP beB
  let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hER : E ⊆ R := closure_minimal sdiff_subset he.closed
  have hAR : (f ∘ a.symm) '' A ⊆ interior R := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases hzU : z ∈ U
    · exact hspan.2.1 ⟨z,hzU,rfl⟩
    by_cases hzC : z ∈ M.pieces k
    · exact keM (hAS.symm.subset ⟨z,hzC,rfl⟩).2
    · exact interior_mono hER (hAI ⟨z,⟨hz,fun h => h.elim hzU hzC⟩,rfl⟩).1
  obtain ⟨W,H,j₀,T,hW,hWS,_,_,bDX,_,_,_,hH,hj₀,aRy,hPO,_,hjU,hjC,hmark,_⟩ :=
    ad7 (interior R) isOpen_interior hAR
  have dX1 : ∀ x ∈ d.1 ∩ frontier E,∃ Q₀ : Qd X V3,
      x ∈ Q₀.source ∧ Q₀ x = 0 ∧
      (∀ a,(e a).symm.trans Q₀ ∈ jz V3) ∧
      (∀ y ∈ Q₀.source,y ∈ d.1 ↔ Q₀ y 1 = 0) ∧
      ∀ y ∈ Q₀.source,y ∈ frontier E ↔ Q₀ y 0 = 0 := by
    intro x hx
    obtain ⟨Q₀,hxQ,_,_,hQ0,akn,_,hQS,hQE⟩ :=
      mD (d.2.1 x) (hGs.symm.subset (mem_image_of_mem d.2.1 hx))
        univ isOpen_univ (mem_univ _)
    exact ftB d.2.1 hQ Q₀ akn
      (hCQ hx) hxQ hQ0 hQS hQE
  obtain ⟨S',r,⟨s'⟩,hSR',hn',hr,hri,mJF,hr0,hr1,htrace,hnew,bn2⟩ :=
    b.aaGX he hdim hi s₀ keM hn₀
      hW hWS dX1 T bDX hPO hA hU hC hu hUC H hH aRy hj₀ hjU hjC hmark
  have axW : d.1 ∩ frontier E = d.1 ∩ frontier D := by
    ext x
    exact and_congr_right (fun hx => b.dX0 he hdim hi (keM hx))
  have hPA : ∀ i,(P i).boundary ℝ ⊆ Ann := by
    intro i z hz
    exact arO.mpr ⟨(ahb i z hz).1.le,(ahb i z hz).2.le⟩
  exact aaGY he s' hSR' hn' d.2.1 hDQ hQ
    aQP dgw cQV (cW.trans b.ball.aoY) n P hP hPA hdis
    (acg.trans axW.symm) d.2.2 hGs i j hspan.1 r hr hri
    (mJF.trans inter_subset_right) htrace
    (by rw [hr0,h0]; exact mem_image_of_mem aQP hc)
    (by rw [hr1,h1]; exact mem_image_of_mem aQP hd₀) hnew bn2 hmin
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY
open PoincareMT.aY.dO.afx
open Poincare.Topology.Orientation.ProjectivePlane
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Q" => sphere (0 : V2) 1
open Classical in
theorem acol
    {X ι : Type} [TopologicalSpace X] [T2Space X] (O : aqA X)
    (E : Bool → Type) [∀ b, NormedAddCommGroup (E b)]
    [∀ b, NormedSpace ℝ (E b)] [∀ b, FiniteDimensional ℝ (E b)]
    {e : ι → Qd X V3} {R : Set X}
    (F : Bool → Set X)
    (hR : IsCompact R) (hI : alo e R) (hconn : IsPreconnected R)
    (hF : ∀ b, F b ⊆ frontier R)
    (bt9 : Disjoint (F false) (F true))
    (x : ∀ b, F b)
    (xO : ∀ b, connectedComponentIn (frontier R) (x b : X) = F b)
    (K : ∀ b, SimplicialComplex ℝ (E b)) (hK : ∀ b, (K b).faces.Finite)
    (hpure : ∀ b, ∀ s ∈ (K b).faces, ∃ t ∈ (K b).faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ b, ∀ s ∈ (K b).faces, s.card = 2 →
      {t : Finset (E b) | t ∈ (K b).faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ b, ∀ q ∈ (K b).vertices, IsConnected ((K b).link q).space)
    (hcount : ∀ b, (K b).aiu = 0)
    (aHC : ∀ b, (K b).space ≃ₜ F b)
    (a : ∀ b, E b → X) (ha : ∀ b, e5 e (a b) (K b).space)
    (hav : ∀ b, ∀ z : (K b).space, a b z = (aHC b z : X))
    (j : Bool → V1 × V2 → X)
    (hj : ∀ b, e5 e (j b) source)
    (hji : ∀ b, InjOn (j b) source) (hjR : ∀ b, MapsTo (j b) source R)
    (hjp : ∀ b (z : source), j b z ∈ frontier R ↔ (z : V1 × V2).1 ∈ sphere (0 : V1) 1)
    (dzD : ∀ b c (z : Q), j b (endpoint c, z) ∈ F c)
    (p : X) (hpoint : ((j false '' source) ∩ (j true '' source)) ∩ F false = {p})
    (fq : ∀ y ∈ (j false '' source) ∩ (j true '' source), y ∈ frontier R →
      ∃ B : aes e (j false '' source) (j true '' source) y true,
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) :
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
  have aqt (b : Bool) (y : X) (hy : y ∈ F b) :
      connectedComponentIn (frontier R) y = F b := by
    have hyc : y ∈ connectedComponentIn (frontier R) (x b : X) :=
      (xO b).symm ▸ hy
    exact (connectedComponentIn_eq hyc).symm.trans (xO b)
  obtain ⟨f, g, q, hf, hg, hfi, hgi, hfR, hgR, hfp, hgp, hfm, hgm,
      hfl, hgl, hq, bFu, hinterior⟩ :=
    acom F hF bt9 aqt
      hI.1.cover hI.1.compatible j hj hji hjR hjp dzD p hpoint fq
  exact dO.Annuli.cqa.acn6
    O E F hR hI hconn hF
    (hI.1.i1s hR (hF true (x true).property) (xO true))
    bt9 aqt K hK hpure k9 abz hcount aHC a ha hav
    hf hg hfi hgi hfR hgR hfp hgp hfm hgm hfl hgl q hq bFu hinterior
end PoincareMT.aY
end
