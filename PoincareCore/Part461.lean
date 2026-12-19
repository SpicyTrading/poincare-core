/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import PoincareCore.Part460
local notation:max "Qa" => ContDiff
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => IsCompact
local notation:max "Qe" => TopologicalSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qe M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Qb ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem ugd
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (hn : 1 ≤ n)
    {c0 c1 : ℝ → ℝ → P.charts.Point}
    (hc0 : akG P.flow c0 (Icc a b))
    (hc1 : akG P.flow c1 (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b)
    (a5p : aKM P (fun x => c0 x t) t)
    (bku : aKM P (fun x => c1 x t) t)
    (A0 : agw (P.flow.metric t) (fun x => c0 x t) (fun x => c1 x t))
    {delta : ℝ} (hdelta : 0 < delta) (cQ : delta < auxiliary) :
    let d0 := fun x s => anB Q (Q.circle.quotient 0) (c0 x s)
    let d1 := fun x s => anB Q (Q.circle.quotient delta) (c1 x s)
    let mu := bLC Q d0 d1
    (∀ K : ℝ, 0 ≤ K → (∀ x : M, (F.connection t).iQ x ≤ K) →
      czQ mu ((2 * (n : ℝ) - 1) * K * mu t) t) ∧
    (∀ K0 K1 K2 : ℝ, 0 ≤ K0 → awg F K0 K1 K2 →
      czQ mu ((2 * (n : ℝ) - 1) * K0 * mu t) t) := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  let d0 := fun x s => anB Q (Q.circle.quotient 0) (c0 x s)
  let d1 := fun x s => anB Q (Q.circle.quotient delta) (c1 x s)
  let d := fun u : Bool => if u then d1 else d0
  have hd0 : akG Q.flow d0 (Icc a b) :=
    juD Q (Q.circle.quotient 0) hc0
  have hd1 : akG Q.flow d1 (Icc a b) :=
    juD Q (Q.circle.quotient delta) hc1
  have hd (u : Bool) : akG Q.flow (d u) (Icc a b) := by
    cases u
    · exact hd0
    · exact hd1
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨r, hr, aie, ajd, A, hAc, hAi, hs0, hs1, ai4, aD2, -, hinj⟩ :=
    ovr P Q t (fun x => c0 x t) (fun x => c1 x t)
      (hc0.wA_regular t ht') (hc1.wA_regular t ht') (hc0.periodic t ht')
      (hc1.periodic t ht') a5p bku A0 hdelta cQ
  let sigma := fun u : Bool => if u then ajd else aie
  have oO (u : Bool) : ContDiff ℝ 1 (sigma u).map := by
    cases u
    · exact hs0
    · exact hs1
  obtain ⟨B0, hB0⟩ := oua Q.flow hd0 hd1 ht'
    aie ajd A
  have yI (rate : ℝ)
      (hcomp : ∀ eta : ℝ, 0 < eta → ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∃ B : agw (Q.flow.metric (t + h))
            (fun x => d0 x (t + h)) (fun x => d1 x (t + h)),
          B.area ≤ A.area + h * (rate * A.area + eta)) :
      czQ (bLC Q d0 d1)
        (rate * bLC Q d0 d1 t) t := by
    apply ugH B0 (hB0.trans ai4)
    intro eta jh
    filter_upwards [hcomp eta jh] with h hh
    obtain ⟨B, hB⟩ := hh
    refine ⟨B, ?_⟩
    rw [hB0]
    change B.area ≤ A.area + h * (rate * aMt (Q.flow.metric t)
      (fun x => d0 x t) (fun x => d1 x t) + eta)
    have ugI : A.area = aMt (Q.flow.metric t)
        (fun x => d0 x t) (fun x => d1 x t) := ai4
    rw [← ugI]
    exact hB
  constructor
  · intro K hK kq
    exact yI ((2 * (n : ℝ) - 1) * K)
      (ugJ P Q hn d hd ht sigma oO A hr
        ai4 hAc hAi aD2 (fun p hp => (hinj p hp).2.2) hK kq)
  · intro K0 K1 K2 hK0 af6
    exact yI ((2 * (n : ℝ) - 1) * K0)
      (ugK P Q hn d hd ht sigma oO A hr
        ai4 hAc hAi aD2 (fun p hp => (hinj p hp).2.2) hK0 af6)
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
open Classical in
theorem uEX
    (N : ajz) {U V : Set d6}
    (R : bLO (closure U))
    (Q : ∀ i, RiemannianMetric.a5j N.metric
      (awf (R.coordinates i) (R.basis i)))
    {alpha beta : ℝ → d6} (ha : Qa ℝ ∞ alpha)
    (hb : Qa ℝ ∞ beta) {A B : ℝ}
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (aVI : N.metric.og alpha (Icc 0 A))
    (aVJ : N.metric.og beta (Icc 0 B))
    (aUs : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (aXb : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U)
    (v0 v1 : Euler.ali R.coordinates R.basis)
    (hv0 : v0.1 = alpha 0) (hv1 : v1.1 = alpha A) :
    (∑ p : Fin R.count × Fin 3, if ∀ q : Fin R.count × Fin 3,
        au9 R.face q.1 q.2 = au9 R.face p.1 p.2 → q = p then
      a31 N.connection (R.coordinates p.1) (R.basis p.1)
        (Q p.1) (p.2 + 1) ((p.2 + 1) + 1) else 0) = 0 := by
  have htrace : frontier (⋃ i, (R.face i).carrier) = frontier U := by
    rw [R.cover, (caC hU hV hUV hfV.symm).2]
  have hAB : alpha '' Icc 0 A ∩ beta '' Icc 0 B ⊆ {v0.1, v1.1} := by
    rintro z ⟨⟨s, hs, hsz⟩, ⟨t, ht, htz⟩⟩
    rcases nZ s hs t ht (hsz.trans htz.symm) with h | h
    · exact Or.inl (hsz.symm.trans ((congrArg alpha h.1).trans hv0.symm))
    · exact Or.inr (hsz.symm.trans ((congrArg alpha h.1).trans hv1.symm))
  apply Finset.sum_eq_zero
  intro p _
  split_ifs with hp
  · have himage : ((R.face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆
        alpha '' Icc 0 A ∪ beta '' Icc 0 B := by
      rw [← cW, ← htrace]
      exact gvt R.face R.coordinates R.basis
        R.source R.boundary R.intersections p hp
    have alR := jxb
      R.face R.coordinates R.basis R.source R.carrier R.boundary R.intersections p hp
      (isCompact_Icc.image ha.continuous).isClosed
      (isCompact_Icc.image hb.continuous).isClosed himage v0 v1 hAB
    have bFz : (fun t : ℝ => R.coordinates p.1
        (AffineMap.lineMap (R.basis p.1 (p.2 + 1))
          (R.basis p.1 ((p.2 + 1) + 1)) t)) '' Icc (0 : ℝ) 1 =
        ((R.face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 := by
      rw [go5, R.boundary, image_comp]
      congr 1
      unfold affineSegment
      apply image_congr
      intro t _
      simp only [adz, AffineMap.lineMap_apply_module]
      module
    have hne : p.2 + 1 ≠ (p.2 + 1) + 1 := by
      have h (k : Fin 3) : k + 1 ≠ (k + 1) + 1 := by fin_cases k <;> decide
      exact h p.2
    rcases alR with hac | hbc
    · apply jxc N.connection
        (R.coordinates p.1) (R.basis p.1) (R.smooth p.1) (R.yF p.1)
        (R.source p.1) (Q p.1) hne ha aVI hai aUs
      rwa [bFz]
    · apply jxc N.connection
        (R.coordinates p.1) (R.basis p.1) (R.smooth p.1) (R.yF p.1)
        (R.source p.1) (Q p.1) hne hb aVJ hbi aXb
      rwa [bFz]
  · rfl
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
open Classical in
theorem uE2
    {U V : Set d6} (R : bLO (closure U))
    (g : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} (ha : Qa ℝ ∞ alpha)
    (hb : Qa ℝ ∞ beta) {A B : ℝ}
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (bfC : ∀ t ∈ Ioo 0 A, deriv alpha t ≠ 0)
    (bi5 : ∀ t ∈ Ioo 0 B, deriv beta t ≠ 0)
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U)
    (v : Euler.ali R.coordinates R.basis)
    (hv0 : v.1 ≠ alpha 0) (hv1 : v.1 ≠ alpha A) :
    avo g R.coordinates R.basis v.1 =
      if v.1 ∈ frontier U then Real.pi else 2 * Real.pi := by
  have ayv {eta : ℝ → d6} {a b p : ℝ}
      (he : Qa ℝ ∞ eta) (hei : InjOn eta (Icc a b)) (hp : p ∈ Ioo a b)
      (hr : deriv eta p ≠ 0) {K : Set d6} (hK : Qd K)
      (hpK : eta p ∉ K) (hf : frontier U = eta '' Icc a b ∪ K)
      (hv : v.1 = eta p) :
      avo g R.coordinates R.basis v.1 = Real.pi :=
    h9q R.face R.coordinates R.basis R.smooth
      R.yF R.source R.carrier R.boundary R.bH3
      R.intersections R.bmb g he hei hp hr hK hpK
      hU hV hUV hf hfV R.cover v hv
  by_cases fq : v.1 ∈ frontier U
  · rw [if_pos fq]
    rw [cW] at fq
    rcases fq with ⟨p, hp, hpv⟩ | ⟨p, hp, hpv⟩
    · have hp0 : 0 < p := lt_of_le_of_ne hp.1 (fun h =>
        hv0 (hpv.symm.trans (congrArg alpha h.symm)))
      have hpA : p < A := lt_of_le_of_ne hp.2 (fun h =>
        hv1 (hpv.symm.trans (congrArg alpha h)))
      have hpK : alpha p ∉ beta '' Icc 0 B := by
        rintro ⟨t, ht, he⟩
        rcases nZ p hp t ht he.symm with h | h
        · exact hp0.ne' h.1
        · exact hpA.ne h.1
      exact ayv ha hai ⟨hp0, hpA⟩ (bfC p ⟨hp0, hpA⟩)
        (isCompact_Icc.image hb.continuous) hpK cW hpv.symm
    · have hp0 : 0 < p := lt_of_le_of_ne hp.1 (fun h =>
        hv0 (hpv.symm.trans ((congrArg beta h.symm).trans hbase)))
      have hpB : p < B := lt_of_le_of_ne hp.2 (fun h =>
        hv1 (hpv.symm.trans ((congrArg beta h).trans j6)))
      have hpK : beta p ∉ alpha '' Icc 0 A := by
        rintro ⟨t, ht, he⟩
        rcases nZ t ht p hp he with h | h
        · exact hp0.ne' h.2
        · exact hpB.ne h.2
      exact ayv hb hbi ⟨hp0, hpB⟩ (bi5 p ⟨hp0, hpB⟩)
        (isCompact_Icc.image ha.continuous) hpK
        (cW.trans (union_comm _ _)) hpv.symm
  · rw [if_neg fq]
    have htrace : frontier (⋃ i, (R.face i).carrier) = frontier U := by
      rw [R.cover, (caC hU hV hUV hfV.symm).2]
    have wD : v.1 ∈ ⋃ i, (R.face i).carrier := by
      obtain ⟨⟨i, k⟩, hik⟩ := v.2
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [R.carrier]
      exact ⟨R.basis i k, subset_convexHull ℝ _ (mem_range_self k), hik⟩
    have lU : v.1 ∈ interior (⋃ i, (R.face i).carrier) := by
      by_contra h
      exact fq (htrace ▸ ⟨subset_closure wD, h⟩)
    exact h9r R.face R.coordinates R.basis
      R.smooth R.yF R.source R.carrier R.boundary R.bH3
      R.intersections R.bmb g v lU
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
theorem uC0
    {I : Type*} [Finite I] (face : I → auq d6)
    (F : I → Qc d6 d6)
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
    {g : RiemannianMetric 2 d6} (D : aO g)
    {gamma : ℝ → d6} (hg : Qa ℝ ∞ gamma) {T : ℝ}
    (hT : 0 < T) (j6 : gamma 0 = gamma T) (hginj : InjOn gamma (Ico 0 T))
    (ow : g.og gamma (Icc 0 T))
    (hunit : ∀ p ∈ Icc 0 T, g.inner (gamma p) (deriv gamma p) (deriv gamma p) = 1)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    (hclosure : closure U ∪ closure V = univ) (aNL : IsPreconnected V)
    (hcover : (⋃ i, (face i).carrier) = closure U) :
    Real.pi ≤ ∫ x in closure U, D.aF x / 2 ∂g.e6 := by
  classical
  have hp : gamma 0 ∈ closure U := frontier_subset_closure (by
    rw [hfU]
    exact ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
  obtain ⟨i, _⟩ := mem_iUnion.mp (hcover.symm ▸ hp)
  let _ : Nonempty I := ⟨i⟩
  have atM := h9o
    face F b hsource o7 fq cW hinter hU hV hdisj
      (hfU.trans hfV.symm) hclosure hcover aNL
  have fe3 : (1 : ℝ) ≤ (Nat.card (Euler.ali F b) : ℝ) -
      Nat.card (aSA face) + Nat.card I := by exact_mod_cast atM
  have hinj (i : I) (k : Fin 3) : InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1) :=
    gvN (face i) (F i) (b i)
      (hsource i) (fq i) k
  have acn := uMO
    face F b hF hFi hsource o7 fq hinj hinter cW D hg hT j6 hginj
      ow hunit hU hV hdisj hfU hfV hcover
  nlinarith [Real.pi_pos]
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
theorem oEw
    {U V : Set d6} (R : bLO (closure U))
    (g : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} (ha : Qa ℝ ∞ alpha)
    (hb : Qa ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0)
    (hind : LinearIndependent ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    {W : Set d6} (hW : Qd W) (hpW : alpha 0 ∉ W)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B ∪ W)
    (hfV : frontier V = frontier U)
    (q : Euler.ali R.coordinates R.basis) (hq : q.1 = alpha 0)
    (hangle : avo g R.coordinates R.basis q.1 < Real.pi) :
    ∃ (phi : d6 → ℝ × ℝ)
      (L : d6 ≃L[ℝ] (ℝ × ℝ)),
      HasFDerivAt phi L.toContinuousLinearMap (alpha 0) ∧ phi (alpha 0) = 0 ∧
      L.symm (1, 0) = deriv alpha 0 ∧ L.symm (0, 1) = deriv beta 0 ∧
      (∀ᶠ z in 𝓝 (alpha 0), z ∈ closure U ↔ 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2) := by
  obtain ⟨phi, L, positive, hd, hzero, hu, hv, wD⟩ :=
    oD6 ha hb hA hB hai hbi hbase hind
      hW hpW hU hV hUV hfU hfV
  have ayv := lc2 R.face R.coordinates R.basis
    R.smooth R.yF R.source R.carrier R.boundary R.bH3
    R.intersections R.bmb g q L (hq.symm ▸ hd) (hq.symm ▸ hzero)
    positive (by simpa only [hq, R.cover] using wD)
  have hpos : positive = true := by
    cases positive
    · simp only [Bool.false_eq_true, if_false] at ayv
      have hle : g.agT q.1 (L.symm (1, 0)) (L.symm (0, 1)) ≤ Real.pi :=
        Real.arccos_le_pi _
      exfalso
      linarith
    · rfl
  refine ⟨phi, L, hd, hzero, hu, hv, ?_⟩
  simpa only [hpos, if_true] using wD
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem lfv
    {I : Type*} [Fintype I] (g : RiemannianMetric 2 d6)
    (F : I → Qc d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6) (q : d6) :
    0 ≤ avo g F b q := by
  unfold avo
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact Real.arccos_nonneg _
  · exact le_rfl
open Classical in
theorem uKK
    {U V : Set d6} (R : bLO (closure U))
    (g : RiemannianMetric 2 d6)
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T : Bool → ℝ) {S speed : ℝ} (hg : ∀ e, ContDiff ℝ ∞ (gamma e))
    (hs : ContDiff ℝ ∞ sigma) (hT : ∀ e, 0 < T e) (hS : 0 < S) (oM : 0 < speed)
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
    (l7 : ∀ e, ∀ t ∈ Ioo (0 : ℝ) (T e), deriv (gamma e) t ≠ 0)
    (bFv : ∀ t ∈ Ioo (0 : ℝ) S, deriv sigma t ≠ 0)
    (cfT : deriv (gamma false) 0 ≠ 0)
    (horth : g.inner (gamma false 0) (deriv (gamma false) 0) (deriv sigma 0) = 0)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hfU : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U) (hnorm : ‖gamma false 0‖ = 1)
    (as2 : 0 < inner ℝ (gamma false 0) (deriv sigma 0))
    (hsub : closure U ⊆ ap4)
    (v0 v1 : Euler.ali R.coordinates R.basis)
    (hv0 : v0.1 = gamma false 0) (hv1 : v1.1 = gamma true (T true)) :
    let _ := Fintype.ofFinite (Euler.ali R.coordinates R.basis)
    (∑ v : Euler.ali R.coordinates R.basis,
      ((if v.1 ∈ frontier U then Real.pi else 2 * Real.pi) -
        avo g R.coordinates R.basis v.1)) ≤
      3 * Real.pi / 2 := by
  classical
  let _ := Fintype.ofFinite (Euler.ali R.coordinates R.basis)
  let defect (v : Euler.ali R.coordinates R.basis) :=
    (if v.1 ∈ frontier U then Real.pi else 2 * Real.pi) -
      avo g R.coordinates R.basis v.1
  change (∑ v, defect v) ≤ _
  have htrace : frontier (⋃ i, (R.face i).carrier) = frontier U := by
    rw [R.cover, (caC hU hV hUV hfV.symm).2]
  have fLQ {eta : ℝ → d6} {a b p : ℝ}
      (he : ContDiff ℝ ∞ eta) (hei : InjOn eta (Icc a b)) (hp : p ∈ Ioo a b)
      (hr : deriv eta p ≠ 0) {K : Set d6} (hK : IsCompact K)
      (hpK : eta p ∉ K) (hf : frontier U = eta '' Icc a b ∪ K)
      (v : Euler.ali R.coordinates R.basis) (hv : v.1 = eta p) :
      avo g R.coordinates R.basis v.1 = Real.pi :=
    h9q R.face R.coordinates R.basis R.smooth
      R.yF R.source R.carrier R.boundary R.bH3
      R.intersections R.bmb g he hei hp hr hK hpK
      hU hV hUV hf hfV R.cover v hv
  have hzero (v : Euler.ali R.coordinates R.basis)
      (epO : v.1 ≠ gamma false 0) (b0S : v.1 ≠ gamma true (T true)) : defect v = 0 := by
    by_cases cQZ : v.1 ∈ frontier U
    · have ayv : avo g R.coordinates R.basis v.1 =
          Real.pi := by
        by_cases lfw : v.1 = gamma false (T false)
        · have hpK : gamma false (T false) ∉ sigma '' Icc 0 S := by
            rintro ⟨t, ht, he⟩
            exact (hT false).ne'
              (has (T false) ⟨(hT false).le, le_rfl⟩ t ht he.symm).1
          exact oGA R.face R.coordinates R.basis
            R.smooth R.yF R.source R.carrier R.boundary R.bH3
            R.intersections R.bmb g v (hg false) (hg true)
            (hT false) (hT true) oM (hinj false) (hinj true) hjoin hreg aks
            (isCompact_Icc.image hs.continuous) hpK hU hV hUV hfU hfV R.cover lfw
        · rw [hfU] at cQZ
          rcases cQZ with (hva | hvb) | hvs
          · obtain ⟨p, hp, hpv⟩ := hva
            have hp0 : 0 < p := lt_of_le_of_ne hp.1 (fun h =>
              epO (hpv.symm.trans (congrArg (gamma false) h.symm)))
            have hpT : p < T false := lt_of_le_of_ne hp.2 (fun h =>
              lfw (hpv.symm.trans (congrArg (gamma false) h)))
            have hpK : gamma false p ∉ gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S := by
              rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
              · exact hpT.ne (hab p hp t ht he.symm).1
              · exact hp0.ne' (has p hp t ht he.symm).1
            exact fLQ (hg false) (hinj false) ⟨hp0, hpT⟩
              (l7 false p ⟨hp0, hpT⟩)
              ((isCompact_Icc.image (hg true).continuous).union
                (isCompact_Icc.image hs.continuous)) hpK
              (hfU.trans (union_assoc _ _ _)) v hpv.symm
          · obtain ⟨p, hp, hpv⟩ := hvb
            have hp0 : 0 < p := lt_of_le_of_ne hp.1 (fun h =>
              lfw (hpv.symm.trans ((congrArg (gamma true) h.symm).trans hjoin.symm)))
            have hpT : p < T true := lt_of_le_of_ne hp.2 (fun h =>
              b0S (hpv.symm.trans (congrArg (gamma true) h)))
            have hpK : gamma true p ∉ gamma false '' Icc 0 (T false) ∪ sigma '' Icc 0 S := by
              rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
              · exact hp0.ne' (hab t ht p hp he).2
              · exact hpT.ne (hbs p hp t ht he.symm).1
            exact fLQ (hg true) (hinj true) ⟨hp0, hpT⟩
              (l7 true p ⟨hp0, hpT⟩)
              ((isCompact_Icc.image (hg false).continuous).union
                (isCompact_Icc.image hs.continuous)) hpK (hfU.trans (by ac_rfl)) v hpv.symm
          · obtain ⟨p, hp, hpv⟩ := hvs
            have hp0 : 0 < p := lt_of_le_of_ne hp.1 (fun h =>
              epO (hpv.symm.trans ((congrArg sigma h.symm).trans hstart)))
            have hpS : p < S := lt_of_le_of_ne hp.2 (fun h =>
              b0S (hpv.symm.trans ((congrArg sigma h).trans j6)))
            have hpK : sigma p ∉
                gamma false '' Icc 0 (T false) ∪ gamma true '' Icc 0 (T true) := by
              rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
              · exact hp0.ne' (has t ht p hp he).2
              · exact hpS.ne (hbs t ht p hp he).2
            exact fLQ hs hsi ⟨hp0, hpS⟩ (bFv p ⟨hp0, hpS⟩)
              ((isCompact_Icc.image (hg false).continuous).union
                (isCompact_Icc.image (hg true).continuous)) hpK
              (hfU.trans (union_comm _ _)) v hpv.symm
      simp only [defect, if_pos cQZ, ayv, sub_self]
    · have eN0 : v.1 ∈ ⋃ i, (R.face i).carrier := by
        obtain ⟨⟨i, k⟩, hik⟩ := v.2
        apply mem_iUnion.mpr
        refine ⟨i, ?_⟩
        rw [R.carrier]
        exact ⟨R.basis i k, subset_convexHull ℝ _ (mem_range_self k), hik⟩
      have hvint : v.1 ∈ interior (⋃ i, (R.face i).carrier) := by
        by_contra h
        exact cQZ (htrace ▸ ⟨subset_closure eN0, h⟩)
      have ayv := h9r R.face R.coordinates R.basis
        R.smooth R.yF R.source R.carrier R.boundary R.bH3
        R.intersections R.bmb g v hvint
      simp only [defect, if_neg cQZ, ayv, sub_self]
  have hpW : gamma false 0 ∉ gamma true '' Icc 0 (T true) := by
    rintro ⟨t, ht, he⟩
    exact (hT false).ne (hab 0 ⟨le_rfl, (hT false).le⟩ t ht he.symm).1
  have iaC := jxM R.face R.coordinates R.basis
    R.smooth R.yF R.source R.carrier R.boundary R.bH3
    R.intersections R.bmb g (hg false) hs (hT false) hS
    (hinj false) hsi hstart cfT horth (isCompact_Icc.image (hg true).continuous)
    hpW hU hV hUV (hfU.trans (by ac_rfl)) hfV hnorm as2 hsub R.cover v0 hv0
  have dQj : v0.1 ∈ frontier U := by
    rw [hfU]
    exact Or.inl (Or.inl ⟨0, ⟨le_rfl, (hT false).le⟩, hv0.symm⟩)
  have hmem1 : v1.1 ∈ frontier U := by
    rw [hfU]
    exact Or.inl (Or.inr ⟨T true, ⟨(hT true).le, le_rfl⟩, hv1.symm⟩)
  have iaD : defect v0 = Real.pi / 2 := by
    dsimp only [defect]
    rw [if_pos dQj, iaC]
    ring
  have uKL : defect v1 ≤ Real.pi := by
    dsimp only [defect]
    rw [if_pos hmem1]
    exact sub_le_self _ (lfv g R.coordinates R.basis v1.1)
  have hne : v0 ≠ v1 := by
    intro h
    have he : sigma 0 = sigma S := hstart.trans (hv0.symm.trans
      ((congrArg Subtype.val h).trans (hv1.trans j6.symm)))
    exact hS.ne (hsi ⟨le_rfl, hS.le⟩ ⟨hS.le, le_rfl⟩ he)
  have hsum : (∑ v, defect v) = ∑ v ∈ ({v0, v1} : Finset _), defect v := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    apply hzero
    · intro h
      exact hv (Finset.mem_insert.mpr (Or.inl (Subtype.ext (h.trans hv0.symm))))
    · intro h
      exact hv (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_singleton.mpr (Subtype.ext (h.trans hv1.symm)))))
  rw [hsum, Finset.sum_pair hne, iaD]
  linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix
open Poincare.Topology.Plane.Curves
namespace PoincareMT
private theorem reverse_inj {gamma : ℝ → d6} {T : ℝ}
    (hi : InjOn gamma (Icc 0 T)) : InjOn (fun t => gamma (T - t)) (Icc 0 T) := by
  intro s hs t ht he
  have h := hi ⟨by linarith [hs.2], by linarith [hs.1]⟩
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ he
  linarith
private theorem dAJ (gamma : ℝ → d6) (T : ℝ) :
    (fun t => gamma (T - t)) '' Icc 0 T = gamma '' Icc 0 T := by
  change (gamma ∘ fun t => T - t) '' Icc 0 T = _
  rw [image_comp, image_const_sub_Icc]
  simp only [sub_self, sub_zero]
theorem uKT
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T : Bool → ℝ) {S speed : ℝ} (hg : ∀ e, ContDiff ℝ ∞ (gamma e))
    (hs : ContDiff ℝ ∞ sigma) (oM : 0 < speed)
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
    (l7 : ∀ e, ∀ t ∈ Ioo 0 (T e), deriv (gamma e) t ≠ 0)
    (bFv : ∀ t ∈ Ioo 0 S, deriv sigma t ≠ 0)
    (bAl : LinearIndependent ℝ
      (![deriv (gamma false) 0, deriv sigma 0] : Fin 2 → d6))
    (bAk : LinearIndependent ℝ
      (![-deriv (gamma true) (T true), -deriv sigma S] : Fin 2 → d6))
    {U : Set d6}
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (acX : ∀ e, ∀ t ∈ Ioo 0 (T e), ∀ᶠ r in 𝓝[>] (0 : ℝ),
      gamma e t + r • ((-1 : ℝ) • ajJ (deriv (gamma e) t)) ∈ U) :
    let g (e : Bool) (t : ℝ) := gamma (!e) (T (!e) - t)
    let s (t : ℝ) := sigma (S - t)
    let L (e : Bool) := T (!e)
    (∀ e, ContDiff ℝ ∞ (g e)) ∧ ContDiff ℝ ∞ s ∧
      (∀ e, InjOn (g e) (Icc 0 (L e))) ∧ InjOn s (Icc 0 S) ∧
      s 0 = g false 0 ∧ s S = g true (L true) ∧
      g false (L false) = g true 0 ∧
      deriv (g false) (L false) ≠ 0 ∧
      deriv (g true) 0 = speed⁻¹ • deriv (g false) (L false) ∧
      (∀ x ∈ Icc 0 (L false), ∀ y ∈ Icc 0 (L true),
        g false x = g true y → x = L false ∧ y = 0) ∧
      (∀ x ∈ Icc 0 (L false), ∀ y ∈ Icc 0 S, g false x = s y → x = 0 ∧ y = 0) ∧
      (∀ x ∈ Icc 0 (L true), ∀ y ∈ Icc 0 S,
        g true x = s y → x = L true ∧ y = S) ∧
      (∀ e, ∀ t ∈ Ioo 0 (L e), deriv (g e) t ≠ 0) ∧
      (∀ t ∈ Ioo 0 S, deriv s t ≠ 0) ∧
      LinearIndependent ℝ (![deriv (g false) 0, deriv s 0] : Fin 2 → d6) ∧
      LinearIndependent ℝ
        (![-deriv (g true) (L true), -deriv s S] : Fin 2 → d6) ∧
      frontier U = g false '' Icc 0 (L false) ∪ g true '' Icc 0 (L true) ∪ s '' Icc 0 S ∧
      ∀ e, ∀ t ∈ Ioo 0 (L e), ∀ᶠ r in 𝓝[>] (0 : ℝ),
        g e t + r • ajJ (deriv (g e) t) ∈ U := by
  intro g s L
  have hd (e : Bool) (t : ℝ) : deriv (g e) t = -deriv (gamma (!e)) (T (!e) - t) := by
    change deriv (fun t => gamma (!e) (T (!e) - t)) t = _
    rw [deriv_comp_const_sub]
  have hds (t : ℝ) : deriv s t = -deriv sigma (S - t) := by
    change deriv (fun t => sigma (S - t)) t = _
    rw [deriv_comp_const_sub]
  refine ⟨fun e => (hg (!e)).comp (contDiff_const.sub contDiff_id),
    hs.comp (contDiff_const.sub contDiff_id), fun e => reverse_inj (hinj (!e)),
    reverse_inj hsi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [s, g, Bool.not_false, sub_zero] using j6
  · simpa only [s, g, L, Bool.not_true, sub_self] using hstart
  · simpa only [g, L, Bool.not_false, Bool.not_true, sub_self, sub_zero] using hjoin.symm
  · rw [hd]
    change -deriv (gamma true) (T true - T true) ≠ 0
    rw [sub_self, aks]
    exact neg_ne_zero.mpr (smul_ne_zero oM.ne' hreg)
  · rw [hd, hd]
    change -deriv (gamma false) (T false - 0) =
      speed⁻¹ • (-deriv (gamma true) (T true - T true))
    rw [sub_zero, sub_self, aks, smul_neg, smul_smul, inv_mul_cancel₀ oM.ne', one_smul]
  · intro x hx y hy he
    change x ∈ Icc 0 (T true) at hx
    change y ∈ Icc 0 (T false) at hy
    have hh := hab (T false - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      (T true - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ he.symm
    exact ⟨by change x = T true; linarith [hh.2], by linarith [hh.1]⟩
  · intro x hx y hy he
    change x ∈ Icc 0 (T true) at hx
    have hh := hbs (T true - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (S - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ he
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  · intro x hx y hy he
    change x ∈ Icc 0 (T false) at hx
    have hh := has (T false - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (S - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ he
    exact ⟨by change x = T false; linarith [hh.1], by linarith [hh.2]⟩
  · intro e t ht
    rw [hd]
    exact neg_ne_zero.mpr (l7 (!e) _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  · intro t ht
    rw [hds]
    exact neg_ne_zero.mpr (bFv _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  · rw [hd, hds]
    simpa only [Bool.not_false, sub_zero] using bAk
  · rw [hd, hds]
    simpa only [L, Bool.not_true, sub_self, neg_neg] using bAl
  · change frontier U = (fun t => gamma true (T true - t)) '' Icc 0 (T true) ∪
      (fun t => gamma false (T false - t)) '' Icc 0 (T false) ∪
      (fun t => sigma (S - t)) '' Icc 0 S
    rw [dAJ, dAJ, dAJ]
    exact cW.trans (by ac_rfl)
  · intro e t ht
    simpa only [g, deriv_comp_const_sub, map_neg, neg_one_smul] using
      acX (!e) (T (!e) - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem oGM
    {U V : Set d6} (R : bLO (closure U))
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T : Bool → ℝ) {S : ℝ} (hg : ∀ e, Continuous (gamma e)) (hs : Continuous sigma)
    (hab : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 (T true),
      gamma false x = gamma true y → x = T false ∧ y = 0)
    (has : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 S,
      gamma false x = sigma y → x = 0 ∧ y = 0)
    (hbs : ∀ x ∈ Icc 0 (T true), ∀ y ∈ Icc 0 S,
      gamma true x = sigma y → x = T true ∧ y = S)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hfU : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U)
    (v0 vj v1 : Euler.ali R.coordinates R.basis)
    (hv0 : v0.1 = gamma false 0) (hvj : vj.1 = gamma false (T false))
    (hv1 : v1.1 = gamma true (T true))
    (p : Fin R.count × Fin 3)
    (hp : ∀ q : Fin R.count × Fin 3,
      au9 R.face q.1 q.2 = au9 R.face p.1 p.2 → q = p) :
    ((R.face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆ gamma false '' Icc 0 (T false) ∨
      ((R.face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆ gamma true '' Icc 0 (T true) ∨
      ((R.face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆ sigma '' Icc 0 S := by
  have htrace : frontier (⋃ i, (R.face i).carrier) = frontier U := by
    rw [R.cover, (caC hU hV hUV hfV.symm).2]
  have himage : ((R.face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆
      gamma false '' Icc 0 (T false) ∪
        (gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S) := by
    rw [← union_assoc, ← hfU, ← htrace]
    exact gvt R.face R.coordinates R.basis
      R.source R.boundary R.intersections p hp
  have fO : (gamma false '' Icc 0 (T false)) ∩
      (gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S) ⊆ {v0.1, vj.1} := by
    rintro z ⟨⟨x, hx, hxz⟩, hz⟩
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hz with ⟨y, hy, hyz⟩ | ⟨y, hy, hyz⟩
    · exact Or.inr (hxz.symm.trans ((congrArg (gamma false)
        (hab x hx y hy (hxz.trans hyz.symm)).1).trans hvj.symm))
    · exact Or.inl (hxz.symm.trans ((congrArg (gamma false)
        (has x hx y hy (hxz.trans hyz.symm)).1).trans hv0.symm))
  rcases jxb R.face R.coordinates R.basis
      R.source R.carrier R.boundary R.intersections p hp
      (isCompact_Icc.image (hg false)).isClosed
      ((isCompact_Icc.image (hg true)).union (isCompact_Icc.image hs)).isClosed
      himage v0 vj fO with hleft | hright
  · exact Or.inl hleft
  · right
    apply jxb R.face R.coordinates R.basis
      R.source R.carrier R.boundary R.intersections p hp
      (isCompact_Icc.image (hg true)).isClosed (isCompact_Icc.image hs).isClosed
      hright v1 v1
    rintro z ⟨⟨x, hx, hxz⟩, ⟨y, hy, hyz⟩⟩
    exact mem_insert_of_mem _ (mem_singleton_iff.mpr (hxz.symm.trans
      ((congrArg (gamma true) (hbs x hx y hy (hxz.trans hyz.symm)).1).trans hv1.symm)))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
open Classical in
theorem uNG
    {U V : Set d6} (R : bLO (closure U))
    (g : RiemannianMetric 2 d6)
    {base alpha beta : ℝ → d6} {D A B : ℝ}
    (hc : Qa ℝ ∞ base) (ha : Qa ℝ ∞ alpha) (hb : Qa ℝ ∞ beta)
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
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hfV : frontier V = frontier U)
    (v : Euler.ali R.coordinates R.basis)
    (hv0 : v.1 ≠ base 0) (hv1 : v.1 ≠ base D) (hvT : v.1 ≠ alpha A) :
    avo g R.coordinates R.basis v.1 =
      if v.1 ∈ frontier U then Real.pi else 2 * Real.pi := by
  have fLQ {eta : ℝ → d6} {a b p : ℝ}
      (he : Qa ℝ ∞ eta) (hei : InjOn eta (Icc a b)) (hp : p ∈ Ioo a b)
      (hr : deriv eta p ≠ 0) {K : Set d6} (hK : Qd K)
      (hpK : eta p ∉ K) (hf : frontier U = eta '' Icc a b ∪ K)
      (hv : v.1 = eta p) :
      avo g R.coordinates R.basis v.1 = Real.pi :=
    h9q R.face R.coordinates R.basis R.smooth
      R.yF R.source R.carrier R.boundary R.bH3
      R.intersections R.bmb g he hei hp hr hK hpK
      hU hV hUV hf hfV R.cover v hv
  by_cases cQZ : v.1 ∈ frontier U
  · rw [if_pos cQZ]
    rw [cW] at cQZ
    rcases cQZ with hvc | hva | hvb
    · obtain ⟨p, hp, hpv⟩ := hvc
      have hp0 : 0 < p := lt_of_le_of_ne hp.1 (fun h =>
        hv0 (hpv.symm.trans (congrArg base h.symm)))
      have hpD : p < D := lt_of_le_of_ne hp.2 (fun h =>
        hv1 (hpv.symm.trans (congrArg base h)))
      have hpK : base p ∉ alpha '' Icc 0 A ∪ beta '' Icc 0 B := by
        rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
        · exact hp0.ne' (aM6 p hp t ht he.symm).1
        · exact hpD.ne (aO8 p hp t ht he.symm).1
      exact fLQ hc hci ⟨hp0, hpD⟩ (cHR p ⟨hp0, hpD⟩)
        ((isCompact_Icc.image ha.continuous).union (isCompact_Icc.image hb.continuous))
        hpK cW hpv.symm
    · obtain ⟨p, hp, hpv⟩ := hva
      have hp0 : 0 < p := lt_of_le_of_ne hp.1 (fun h =>
        hv0 (hpv.symm.trans ((congrArg alpha h.symm).trans bqE.symm)))
      have hpA : p < A := lt_of_le_of_ne hp.2 (fun h =>
        hvT (hpv.symm.trans (congrArg alpha h)))
      have hpK : alpha p ∉ base '' Icc 0 D ∪ beta '' Icc 0 B := by
        rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
        · exact hp0.ne' (aM6 t ht p hp he).2
        · exact hpA.ne (ao6 p hp t ht he.symm).1
      exact fLQ ha hai ⟨hp0, hpA⟩ (bfC p ⟨hp0, hpA⟩)
        ((isCompact_Icc.image hc.continuous).union (isCompact_Icc.image hb.continuous))
        hpK (cW.trans (by ac_rfl)) hpv.symm
    · obtain ⟨p, hp, hpv⟩ := hvb
      have hp0 : 0 < p := lt_of_le_of_ne hp.1 (fun h =>
        hv1 (hpv.symm.trans ((congrArg beta h.symm).trans bqF.symm)))
      have hpB : p < B := lt_of_le_of_ne hp.2 (fun h =>
        hvT (hpv.symm.trans ((congrArg beta h).trans nZ.symm)))
      have hpK : beta p ∉ base '' Icc 0 D ∪ alpha '' Icc 0 A := by
        rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
        · exact hp0.ne' (aO8 t ht p hp he).2
        · exact hpB.ne (ao6 t ht p hp he).2
      exact fLQ hb hbi ⟨hp0, hpB⟩ (bi5 p ⟨hp0, hpB⟩)
        ((isCompact_Icc.image hc.continuous).union (isCompact_Icc.image ha.continuous))
        hpK (cW.trans (by ac_rfl)) hpv.symm
  · rw [if_neg cQZ]
    have htrace : frontier (⋃ i, (R.face i).carrier) = frontier U := by
      rw [R.cover, (caC hU hV hUV hfV.symm).2]
    have eN0 : v.1 ∈ ⋃ i, (R.face i).carrier := by
      obtain ⟨⟨i, k⟩, hik⟩ := v.2
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [R.carrier]
      exact ⟨R.basis i k, subset_convexHull ℝ _ (mem_range_self k), hik⟩
    have hvint : v.1 ∈ interior (⋃ i, (R.face i).carrier) := by
      by_contra h
      exact cQZ (htrace ▸ ⟨subset_closure eN0, h⟩)
    exact h9r R.face R.coordinates R.basis
      R.smooth R.yF R.source R.carrier R.boundary R.bH3
      R.intersections R.bmb g v hvint
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Bundle Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uLN
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → Qc d6 d6)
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
    (g : RiemannianMetric 2 d6)
    {alpha beta : ℝ → d6} (ha : Qa ℝ ∞ alpha)
    (hb : Qa ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0) (bfC : deriv alpha 0 ≠ 0)
    (horth : g.inner (alpha 0) (deriv alpha 0) (deriv beta 0) = 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U)
    (hnorm : ‖alpha 0‖ = 1)
    (as2 : 0 < inner ℝ (alpha 0) (deriv beta 0))
    (hsub : closure U ⊆ ap4)
    (hcover : (⋃ i, (face i).carrier) = closure U)
    (q : Euler.ali F b) (hq : q.1 = alpha 0) :
    avo g F b q.1 = Real.pi / 2 := by
  let W : Set d6 :=
    alpha '' Icc (A / 2) A ∪ beta '' Icc (B / 2) B
  have iaN : 0 < A / 2 := by linarith
  have dQA : 0 < B / 2 := by linarith
  have hW : Qd W :=
    (isCompact_Icc.image ha.continuous).union (isCompact_Icc.image hb.continuous)
  have hpW : alpha 0 ∉ W := by
    intro hp
    rcases hp with hp | hp
    · obtain ⟨t, ht, ht0⟩ := hp
      have h0 : (0 : ℝ) ∈ Icc 0 A := ⟨le_rfl, hA.le⟩
      have ht' : t ∈ Icc 0 A := ⟨(by linarith [ht.1]), ht.2⟩
      have : t = 0 := hai ht' h0 ht0
      linarith [ht.1]
    · obtain ⟨t, ht, ht0⟩ := hp
      have h0 : (0 : ℝ) ∈ Icc 0 B := ⟨le_rfl, hB.le⟩
      have ht' : t ∈ Icc 0 B := ⟨(by linarith [ht.1]), ht.2⟩
      have : t = 0 := hbi ht' h0 (ht0.trans hbase.symm)
      linarith [ht.1]
  have ldZ : Icc (0 : ℝ) A = Icc 0 (A / 2) ∪ Icc (A / 2) A := by
    ext t
    constructor
    · intro ht
      rcases le_total t (A / 2) with fIO | lf4
      · exact Or.inl ⟨ht.1, fIO⟩
      · exact Or.inr ⟨lf4, ht.2⟩
    · rintro (ht | ht)
      · exact ⟨ht.1, ht.2.trans (by linarith)⟩
      · exact ⟨(by linarith [ht.1]), ht.2⟩
  have ld0 : Icc (0 : ℝ) B = Icc 0 (B / 2) ∪ Icc (B / 2) B := by
    ext t
    constructor
    · intro ht
      rcases le_total t (B / 2) with fIO | lf4
      · exact Or.inl ⟨ht.1, fIO⟩
      · exact Or.inr ⟨lf4, ht.2⟩
    · rintro (ht | ht)
      · exact ⟨ht.1, ht.2.trans (by linarith)⟩
      · exact ⟨(by linarith [ht.1]), ht.2⟩
  have bLD : frontier U =
      alpha '' Icc 0 (A / 2) ∪ beta '' Icc 0 (B / 2) ∪ W := by
    rw [hfU, ldZ, ld0, image_union, image_union]
    change (_ ∪ _) ∪ (_ ∪ _) = _ ∪ _ ∪ (_ ∪ _)
    ac_rfl
  apply jxM face F b hF hFi hsource o7
    fq hinj hinter cW g ha hb iaN dQA
    (hai.mono (Icc_subset_Icc le_rfl (by linarith)))
    (hbi.mono (Icc_subset_Icc le_rfl (by linarith))) hbase bfC horth
    hW hpW hU hV hdisj bLD hfV hnorm as2 hsub hcover q hq
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type*} [Qe M]
  [ChartedSpace (Qb ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
structure h8z
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 agM : ℝ → P.charts.Point)
    (source : agw (P.flow.metric time) ad9 agM) (epsilon : ℝ) where
  offset : ℝ
  offset_pos : 0 < offset
  uye : offset < auxiliary
  cQF : agw (Q.flow.metric time)
    (anB Q (Q.circle.quotient 0) ∘ ad9)
    (anB Q (Q.circle.quotient offset) ∘ agM)
  uyf : cQF.map = cHD Q source.map offset
  jwq : cQF.area < source.area + epsilon
  modulus : ℝ
  modulus_pos : 0 < modulus
  eNj : aZI
  feL : aZI
  minimum : agw (Q.flow.metric time)
    ((anB Q (Q.circle.quotient 0) ∘ ad9) ∘ eNj.map)
    ((anB Q (Q.circle.quotient offset) ∘ agM) ∘ feL.map)
  gu3 : ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) 1 minimum.map
    {p : aW | p 1 ∈ Icc (0 : ℝ) 1}
  clj : ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) ∞ minimum.map
    aHP
  jwp : Qa ℝ 1 eNj.map
  la6 : Qa ℝ 1 feL.map
  la7 : minimum.area = aMt (Q.flow.metric time)
    (anB Q (Q.circle.quotient 0) ∘ ad9)
    (anB Q (Q.circle.quotient offset) ∘ agM)
  conformal : ∀ᵐ p ∂volume.restrict pJ,
    modulus * xZ (Q.flow.metric time) minimum.map p 0 0 =
      modulus⁻¹ * xZ (Q.flow.metric time) minimum.map p 1 1 ∧
    xZ (Q.flow.metric time) minimum.map p 0 1 = 0
  uyg : ∃ c : ℝ, c ≠ 0 ∧ Q.circle.quotient c = Q.circle.quotient offset ∧
    ∀ p, p 1 ∈ Icc (0 : ℝ) 1 → (minimum.map p).2 = Q.circle.quotient (c * p 1)
  gu4 : ∀ p ∈ pJ,
    0 < cHF (Q.flow.metric time) minimum.map p 0 0 ∧
    0 < cHF (Q.flow.metric time) minimum.map p 1 1 ∧
    Function.Injective
      (mfderivWithin (𝓡 2) (𝓡 ((n + 1) + 1)) minimum.map pJ p)
namespace h8z
variable {P : oY.ac5 F circumference}
  {Q : oY.ac5 P.flow auxiliary} {time : ℝ}
  {ad9 agM : ℝ → P.charts.Point}
  {A : agw (P.flow.metric time) ad9 agM} {epsilon : ℝ}
theorem uyh (R : h8z P Q time ad9 agM A epsilon) :
    R.minimum.area ≤ R.cQF.area := by
  rw [R.la7]
  exact fJ2 R.cQF
end h8z
theorem uyi [T2Space M] [CompactSpace M]
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    {ad9 agM : ℝ → P.charts.Point}
    (axj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (aTx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM)
    (hp0 : Function.Periodic ad9 c9) (hp1 : Function.Periodic agM c9)
    (a5p : aKM P ad9 time) (bku : aKM P agM time)
    (A : agw (P.flow.metric time) ad9 agM)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Nonempty (h8z P Q time ad9 agM A epsilon) := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let K := volume.real pJ +
    ∫ z in pJ, agl (P.flow.metric time) A.map z
  have hK : 0 ≤ K := add_nonneg ENNReal.toReal_nonneg
    (integral_nonneg (fun z => ckr (P.flow.metric time) A.map z))
  have hK1 : 0 < K + 1 := by linarith
  let delta := min (auxiliary / 2) (epsilon / (2 * (K + 1)))
  have hdelta : 0 < delta := lt_min (half_pos Q.circle.positive)
    (div_pos hepsilon (mul_pos (by norm_num) hK1))
  have cQ : delta < auxiliary :=
    (min_le_left _ _).trans_lt (by linarith [Q.circle.positive])
  have yJ : delta * K < epsilon := by
    have hbound : delta * (2 * (K + 1)) ≤ epsilon :=
      (le_div_iff₀ (mul_pos (by norm_num) hK1)).mp (min_le_right _ _)
    nlinarith [mul_nonneg hdelta.le hK]
  obtain ⟨C, bvz, gt3⟩ := ovq Q time A delta
  have cz5 : C.area < A.area + epsilon := by
    rw [abs_of_pos hdelta] at gt3
    change C.area ≤ A.area + delta * K at gt3
    linarith
  obtain ⟨m, hm, aie, ajd, B, hBc, hBi, hs0, hs1, hmin, abP, zW, ajq⟩ :=
    ovr P Q time ad9 agM axj aTx
      hp0 hp1 a5p bku A hdelta cQ
  exact ⟨{
    offset := delta
    offset_pos := hdelta
    uye := cQ
    cQF := C
    uyf := bvz
    jwq := cz5
    modulus := m
    modulus_pos := hm
    eNj := aie
    feL := ajd
    minimum := B
    gu3 := hBc
    clj := hBi
    jwp := hs0
    la6 := hs1
    la7 := hmin
    conformal := abP
    uyg := zW
    gu4 := ajq }⟩
structure cz4
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 agM : ℝ → P.charts.Point)
    (A : agw (P.flow.metric time) ad9 agM) (r epsilon : ℝ) where
  approximation : laV P time ad9 agM A r (epsilon / 2)
  separated : h8z P Q time approximation.first approximation.second
    approximation.annulus (epsilon / 2)
namespace cz4
variable {P : oY.ac5 F circumference}
  {Q : oY.ac5 P.flow auxiliary} {time : ℝ}
  {ad9 agM : ℝ → P.charts.Point}
  {A : agw (P.flow.metric time) ad9 agM} {r epsilon : ℝ}
theorem jwq
    (S : cz4 P Q time ad9 agM A r epsilon) :
    S.separated.cQF.area < A.area + epsilon := by
  have h0 := S.approximation.eK5
  have h1 := S.separated.jwq
  linarith
theorem uwZ
    (S : cz4 P Q time ad9 agM A r epsilon) :
    S.separated.minimum.area < A.area + epsilon :=
  S.separated.uyh.trans_lt S.jwq
theorem a9X
    (S : cz4 P Q time ad9 agM A r epsilon) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 ((n + 1) + 1)) ∞
      (anB Q (Q.circle.quotient 0) ∘ S.approximation.first) :=
  (csI Q _).comp S.approximation.bWC
theorem eNi
    (S : cz4 P Q time ad9 agM A r epsilon) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 ((n + 1) + 1)) ∞
      (anB Q (Q.circle.quotient S.separated.offset) ∘
        S.approximation.second) :=
  (csI Q _).comp S.approximation.caB
end cz4
variable [T2Space M] [CompactSpace M]
theorem uwY
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    {time : ℝ} (htime : time ∈ Icc a b)
    {ad9 agM : ℝ → P.charts.Point}
    (axj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (aTx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM)
    (hp0 : Function.Periodic ad9 c9) (hp1 : Function.Periodic agM c9)
    (a5p : aKM P ad9 time) (bku : aKM P agM time)
    (A : agw (P.flow.metric time) ad9 agM)
    {r : ℝ} (hr : 0 < r)
    (uj : r ≤ aik P.flow (fun y _ => ad9 y) time)
    (aqn : ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
      akH P.flow (fun y _ => ad9 y) time alpha beta ≤ r →
      aNF P.flow (fun y _ => ad9 y) time alpha beta < (1 / 200 : ℝ))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Nonempty (cz4 P Q time ad9 agM A r epsilon) := by
  obtain ⟨S⟩ := uxx P htime axj aTx hp0 hp1
    a5p bku A hr uj aqn (half_pos hepsilon)
  obtain ⟨R⟩ := uyi P Q time
    (S.bWC.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (S.caB.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    S.jwe S.jwf S.jwg S.laW S.annulus
    (half_pos hepsilon)
  exact ⟨⟨S, R⟩⟩
theorem uwX (P : oY.ac5 F circumference) :
    Nonempty (oY.ac5 P.flow 1) := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : SecondCountableTopology P.charts.Point :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (Qb ℝ (Fin (n + 1))) P.charts.Point
  exact oY.k6M P.flow 1 (by norm_num)
end PoincareMT.M64.aES
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
theorem wbG
    (P : aXn.{u}) :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qe M]
        [ChartedSpace (Qb ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [ConnectedSpace M]
        (K : oz 3 M) (H : avV (K.flow.metric 0)),
        H.X = univ →
        H.vP = range (fun N : amh K 0 H.epsilon => N.adU) →
        (∀ A ∈ H.caps, ∀ x ∈ A.carrier, x ∉ A.core →
          ∃ N : amh K 0 H.epsilon, N.center = x) →
        H.epsilon ≤ atS → Qd (univ : Set M) →
        (∃ p : M, c16 H.aan *
          (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ) ≤
            au4 (K.flow.metric 0) univ) →
        ∃ A ∈ H.caps, ∃ B ∈ H.caps,
          (∀ D ∈ H.caps, A.carrier ⊆ D.carrier →
            Disjoint (frontier A.carrier) D.vQ) ∧
          (∀ D ∈ H.caps, B.carrier ⊆ D.carrier →
            Disjoint (frontier B.carrier) D.vQ) ∧
          Disjoint B.vQ A.carrier ∧ Disjoint A.vQ B.carrier ∧
          ∃ T : aaz (K.flow.metric 0) A.epsilon,
            A.boW H T ∧ ∃ b : ℤ, T.shape = .finite 0 b ∧
              A.carrier ∪ (T.aeA : Set M) ∪ B.carrier = univ ∧
              ∀ x : M, x ∉ A.core → x ∉ B.core →
                (¬ ∃ N : amh K 0 H.epsilon, N.center = x) →
                ∃ D ∈ H.caps, x ∈ D.core ∧ D.vQ ⊆ (T.aeA : Set M) := by
  classical
  obtain ⟨aLZ, h₁, cQ, hchain⟩ :=
    pdr.{u}
  obtain ⟨a9d, h₂, _, lEx⟩ := wb1 P
  obtain ⟨btK, h₃, _, dwZ⟩ :=
    avV.jKY.{u}
  obtain ⟨eap, h₄, _, eae⟩ :=
    nJ.jKj.{u}
  obtain ⟨eaq, h₅, _, afW⟩ :=
    nJ.gC9.{u}
  obtain ⟨ear, h₆, _, lEy⟩ :=
    avV.pds.{u}
  obtain ⟨inQ, h₇, _, lZ⟩ :=
    nJ.pdu.{u}
  let atS := min aLZ
    (min a9d (min btK (min eap (min eaq (min ear inQ)))))
  refine ⟨atS,
    lt_min h₁ (lt_min h₂ (lt_min h₃ (lt_min h₄ (lt_min h₅ (lt_min h₆ h₇))))),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K H hX aHH ad6 hε hcompact abo
  have lEz : H.epsilon ≤ aLZ ∧ H.epsilon ≤ a9d ∧
      H.epsilon ≤ btK ∧ H.epsilon ≤ eap ∧ H.epsilon ≤ eaq ∧
      H.epsilon ≤ ear ∧ H.epsilon ≤ inQ := by
    simpa only [atS, le_min_iff] using hε
  obtain ⟨hε₁, hε₂, hε₃, hε₄, hε₅, hε₆, hε₇⟩ := lEz
  have hcover (x : M) :
      (∃ N : amh K 0 H.epsilon, N.center = x) ∨
        (∃ A ∈ H.caps, x ∈ A.core) := by
    rcases H.cAT x (by rw [hX]; exact mem_univ x) with
      ⟨N, hN, hcenter⟩ | hcap
    · rw [aHH] at hN
      obtain ⟨S, rfl⟩ := hN
      exact Or.inl ⟨S, S.bhz.symm.trans hcenter⟩
    · exact Or.inr hcap
  have lEB (A B : nJ (K.flow.metric 0)) (hA : A ∈ H.caps)
      (hB : B ∈ H.caps) : ¬ A.carrier ∪ B.carrier = univ := by
    intro oL
    obtain ⟨p, hp⟩ := abo
    exact not_lt_of_ge hp (A.lEC B
      (K.flow.connection 0) H.axN (H.bFU A hA)
      (H.bFU B hB) oL p)
  have kO (A D : nJ (K.flow.metric 0)) (hA : A ∈ H.caps)
      (hD : D ∈ H.caps)
      (hmax : ∀ B ∈ H.caps, A.carrier ⊆ B.carrier →
        Disjoint (frontier A.carrier) B.vQ)
      (x : M) (hxD : x ∈ D.core) (hxA : x ∉ A.carrier) :
      Disjoint D.vQ A.carrier := by
    by_contra hn
    obtain ⟨oL, _, _⟩ := lEy H A D hε₆ hA hD hmax
      x (by rw [hX]; exact mem_univ x) hxD hxA
      (not_disjoint_iff_nonempty_inter.mp hn)
    exact lEB A D hA hD
      (eq_univ_of_univ_subset (by simpa only [hX] using oL))
  obtain ⟨p, hp⟩ := lEx K H.epsilon_pos hε₂ hcompact
  obtain ⟨A₀, hA₀, lED⟩ := (hcover p).resolve_left hp
  obtain ⟨A, hA, lEE, dpe⟩ := dwZ H hε₃ A₀ hA₀
  have hpA : p ∈ A.core := by
    by_contra hn
    exact hp (ad6 A hA p (lEE (A₀.aWy lED)) hn)
  obtain ⟨T, hT, hfree⟩ := hchain H hε₁ A hA
  obtain ⟨iG, _, _, _, o7⟩ := eae A
    ((H.aPS A hA).trans_le hε₄) H T hT
  have kZ : A.carrier ∪ (T.aeA : Set M) ≠ univ := by
    intro oL
    exact iG.dcu ((o7.trans oL).symm ▸ hcompact)
  have hnonempty : (A.carrier ∪ (T.aeA : Set M)).Nonempty :=
    ⟨p, Or.inl (A.aWy hpA)⟩
  have lEF : (frontier (A.carrier ∪ (T.aeA : Set M))).Nonempty := by
    by_contra hn
    rcases frontier_eq_empty_iff.mp (not_nonempty_iff_eq_empty.mp hn) with hempty | oL
    · exact hnonempty.ne_empty hempty
    · exact kZ oL
  obtain ⟨y, hy⟩ := lEF
  obtain ⟨b, hb, hnext, _⟩ := afW A ((H.aPS A hA).trans_le hε₅)
    T hT.bJc hT.nonnegative hT.bPP hT.dpc y hy
  have hshape := hT.lEG hb hnext
  have hyA : y ∉ A.carrier := by
    intro hyA
    exact ((A.rO.union T.aeA.isOpen).frontier_eq ▸ hy).2 (Or.inl hyA)
  have inU : ¬ ∃ N : amh K 0 H.epsilon, N.center = y := by
    rintro ⟨N, hN⟩
    apply hfree y ⟨by rw [hX]; exact mem_univ y, hy⟩
    refine ⟨N.adU, ?_, N.bhz.trans hN⟩
    rw [aHH]
    exact mem_range_self N
  obtain ⟨B₀, hB₀, lEH⟩ := (hcover y).resolve_left inU
  obtain ⟨B, hB, hB₀B, cRM⟩ := dwZ H hε₃ B₀ hB₀
  have hyB : y ∈ B.core := by
    by_contra hn
    exact inU (ad6 B hB y (hB₀B (B₀.aWy lEH)) hn)
  have hBA := kO A B hA hB dpe y hyB hyA
  have lEI : p ∉ B.core := fun hpB =>
    disjoint_left.mp hBA (B.aUF hpB) (A.aWy hpA)
  have hpB : p ∉ B.carrier := fun hpB => hp (ad6 B hB p hpB lEI)
  have hAB := kO B A hB hA cRM p hpA hpB
  have oL : A.carrier ∪ (T.aeA : Set M) ∪ B.carrier = univ :=
    (lZ A B ((H.aPS A hA).trans_le hε₇)
      ((H.aPS B hB).trans (H.aPS A hA).symm)
      H T hT b hshape hBA ⟨y, hy, hyB⟩).1.trans
        (PreconnectedSpace.connectedComponent_eq_univ _)
  refine ⟨A, hA, B, hB, dpe, cRM, hBA, hAB, T, hT, b, hshape, oL, ?_⟩
  intro x hxA hxB fS1
  have lEJ : x ∉ A.carrier := fun hx => fS1 (ad6 A hA x hx hxA)
  have lEK : x ∉ B.carrier := fun hx => fS1 (ad6 B hB x hx hxB)
  obtain ⟨D, hD, hxD⟩ := (hcover x).resolve_left fS1
  have hDA := kO A D hA hD dpe x hxD lEJ
  have hDB := kO B D hB hD cRM x hxD lEK
  refine ⟨D, hD, hxD, ?_⟩
  intro z hz
  have lEL : z ∈ A.carrier ∪ (T.aeA : Set M) ∪ B.carrier := by
    rw [oL]
    exact mem_univ z
  rcases lEL with (hzA | hzT) | hzB
  · exact (disjoint_left.mp hDA hz hzA).elim
  · exact hzT
  · exact (disjoint_left.mp hDB hz hzB).elim
end PoincareMT.a0P
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
theorem wdD
    (P : aJL.{u}) :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qe M]
        [ChartedSpace (Qb ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [ConnectedSpace M]
        (K : oz 3 M) (H : avV (K.flow.metric 0)),
        H.X = univ →
        H.vP = range (fun N : amh K 0 H.epsilon => N.adU) →
        (∀ A ∈ H.caps, ∀ x ∈ A.carrier, x ∉ A.core →
          ∃ N : amh K 0 H.epsilon, N.center = x) →
        H.epsilon ≤ atS → Qd (univ : Set M) →
        (∃ p : M, c16 H.aan *
          (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ) ≤
            au4 (K.flow.metric 0) univ) →
        ∃ A ∈ H.caps, ∃ B ∈ H.caps,
          (∀ D ∈ H.caps, A.carrier ⊆ D.carrier →
            Disjoint (frontier A.carrier) D.vQ) ∧
          (∀ D ∈ H.caps, B.carrier ⊆ D.carrier →
            Disjoint (frontier B.carrier) D.vQ) ∧
          Disjoint B.vQ A.carrier ∧ Disjoint A.vQ B.carrier ∧
          ∃ T : aaz (K.flow.metric 0) A.epsilon,
            A.boW H T ∧ ∃ b : ℤ, T.shape = .finite 0 b ∧
              A.carrier ∪ (T.aeA : Set M) ∪ B.carrier = univ ∧
              ∀ x : M, x ∉ A.core → x ∉ B.core →
                (¬ ∃ N : amh K 0 H.epsilon, N.center = x) →
                ∃ D ∈ H.caps, x ∈ D.core ∧ D.vQ ⊆ (T.aeA : Set M) := by
  classical
  obtain ⟨aLZ, h₁, cQ, hchain⟩ :=
    pdr.{u}
  obtain ⟨a9d, h₂, _, lEx⟩ := wef P
  obtain ⟨btK, h₃, _, dwZ⟩ :=
    avV.jKY.{u}
  obtain ⟨eap, h₄, _, eae⟩ :=
    nJ.jKj.{u}
  obtain ⟨eaq, h₅, _, afW⟩ :=
    nJ.gC9.{u}
  obtain ⟨ear, h₆, _, lEy⟩ :=
    avV.pds.{u}
  obtain ⟨inQ, h₇, _, lZ⟩ :=
    nJ.pdu.{u}
  let atS := min aLZ
    (min a9d (min btK (min eap (min eaq (min ear inQ)))))
  refine ⟨atS,
    lt_min h₁ (lt_min h₂ (lt_min h₃ (lt_min h₄ (lt_min h₅ (lt_min h₆ h₇))))),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K H hX aHH ad6 hε hcompact abo
  have lEz : H.epsilon ≤ aLZ ∧ H.epsilon ≤ a9d ∧
      H.epsilon ≤ btK ∧ H.epsilon ≤ eap ∧ H.epsilon ≤ eaq ∧
      H.epsilon ≤ ear ∧ H.epsilon ≤ inQ := by
    simpa only [atS, le_min_iff] using hε
  obtain ⟨hε₁, hε₂, hε₃, hε₄, hε₅, hε₆, hε₇⟩ := lEz
  have hcover (x : M) :
      (∃ N : amh K 0 H.epsilon, N.center = x) ∨
        (∃ A ∈ H.caps, x ∈ A.core) := by
    rcases H.cAT x (by rw [hX]; exact mem_univ x) with
      ⟨N, hN, hcenter⟩ | hcap
    · rw [aHH] at hN
      obtain ⟨S, rfl⟩ := hN
      exact Or.inl ⟨S, S.bhz.symm.trans hcenter⟩
    · exact Or.inr hcap
  have lEB (A B : nJ (K.flow.metric 0)) (hA : A ∈ H.caps)
      (hB : B ∈ H.caps) : ¬ A.carrier ∪ B.carrier = univ := by
    intro oL
    obtain ⟨p, hp⟩ := abo
    exact not_lt_of_ge hp (A.lEC B
      (K.flow.connection 0) H.axN (H.bFU A hA)
      (H.bFU B hB) oL p)
  have kO (A D : nJ (K.flow.metric 0)) (hA : A ∈ H.caps)
      (hD : D ∈ H.caps)
      (hmax : ∀ B ∈ H.caps, A.carrier ⊆ B.carrier →
        Disjoint (frontier A.carrier) B.vQ)
      (x : M) (hxD : x ∈ D.core) (hxA : x ∉ A.carrier) :
      Disjoint D.vQ A.carrier := by
    by_contra hn
    obtain ⟨oL, _, _⟩ := lEy H A D hε₆ hA hD hmax
      x (by rw [hX]; exact mem_univ x) hxD hxA
      (not_disjoint_iff_nonempty_inter.mp hn)
    exact lEB A D hA hD
      (eq_univ_of_univ_subset (by simpa only [hX] using oL))
  obtain ⟨p, hp⟩ := lEx K H.epsilon_pos hε₂ hcompact
  obtain ⟨A₀, hA₀, lED⟩ := (hcover p).resolve_left hp
  obtain ⟨A, hA, lEE, dpe⟩ := dwZ H hε₃ A₀ hA₀
  have hpA : p ∈ A.core := by
    by_contra hn
    exact hp (ad6 A hA p (lEE (A₀.aWy lED)) hn)
  obtain ⟨T, hT, hfree⟩ := hchain H hε₁ A hA
  obtain ⟨iG, _, _, _, o7⟩ := eae A
    ((H.aPS A hA).trans_le hε₄) H T hT
  have kZ : A.carrier ∪ (T.aeA : Set M) ≠ univ := by
    intro oL
    exact iG.dcu ((o7.trans oL).symm ▸ hcompact)
  have hnonempty : (A.carrier ∪ (T.aeA : Set M)).Nonempty :=
    ⟨p, Or.inl (A.aWy hpA)⟩
  have lEF : (frontier (A.carrier ∪ (T.aeA : Set M))).Nonempty := by
    by_contra hn
    rcases frontier_eq_empty_iff.mp (not_nonempty_iff_eq_empty.mp hn) with hempty | oL
    · exact hnonempty.ne_empty hempty
    · exact kZ oL
  obtain ⟨y, hy⟩ := lEF
  obtain ⟨b, hb, hnext, _⟩ := afW A ((H.aPS A hA).trans_le hε₅)
    T hT.bJc hT.nonnegative hT.bPP hT.dpc y hy
  have hshape := hT.lEG hb hnext
  have hyA : y ∉ A.carrier := by
    intro hyA
    exact ((A.rO.union T.aeA.isOpen).frontier_eq ▸ hy).2 (Or.inl hyA)
  have inU : ¬ ∃ N : amh K 0 H.epsilon, N.center = y := by
    rintro ⟨N, hN⟩
    apply hfree y ⟨by rw [hX]; exact mem_univ y, hy⟩
    refine ⟨N.adU, ?_, N.bhz.trans hN⟩
    rw [aHH]
    exact mem_range_self N
  obtain ⟨B₀, hB₀, lEH⟩ := (hcover y).resolve_left inU
  obtain ⟨B, hB, hB₀B, cRM⟩ := dwZ H hε₃ B₀ hB₀
  have hyB : y ∈ B.core := by
    by_contra hn
    exact inU (ad6 B hB y (hB₀B (B₀.aWy lEH)) hn)
  have hBA := kO A B hA hB dpe y hyB hyA
  have lEI : p ∉ B.core := fun hpB =>
    disjoint_left.mp hBA (B.aUF hpB) (A.aWy hpA)
  have hpB : p ∉ B.carrier := fun hpB => hp (ad6 B hB p hpB lEI)
  have hAB := kO B A hB hA cRM p hpA hpB
  have oL : A.carrier ∪ (T.aeA : Set M) ∪ B.carrier = univ :=
    (lZ A B ((H.aPS A hA).trans_le hε₇)
      ((H.aPS B hB).trans (H.aPS A hA).symm)
      H T hT b hshape hBA ⟨y, hy, hyB⟩).1.trans
        (PreconnectedSpace.connectedComponent_eq_univ _)
  refine ⟨A, hA, B, hB, dpe, cRM, hBA, hAB, T, hT, b, hshape, oL, ?_⟩
  intro x hxA hxB fS1
  have lEJ : x ∉ A.carrier := fun hx => fS1 (ad6 A hA x hx hxA)
  have lEK : x ∉ B.carrier := fun hx => fS1 (ad6 B hB x hx hxB)
  obtain ⟨D, hD, hxD⟩ := (hcover x).resolve_left fS1
  have hDA := kO A D hA hD dpe x hxD lEJ
  have hDB := kO B D hB hD cRM x hxD lEK
  refine ⟨D, hD, hxD, ?_⟩
  intro z hz
  have lEL : z ∈ A.carrier ∪ (T.aeA : Set M) ∪ B.carrier := by
    rw [oL]
    exact mem_univ z
  rcases lEL with (hzA | hzT) | hzB
  · exact (disjoint_left.mp hDA hz hzA).elim
  · exact hzT
  · exact (disjoint_left.mp hDB hz hzB).elim
end PoincareMT.a0P
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Metric Poincare.Analysis.Calculus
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
def dRD : Set (Qb ℝ (Fin 3)) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  exact closedBall (extChartAt (𝓡 3) q q) D.radius
theorem oUp : Qd D.dRD := isCompact_closedBall _ _
theorem fO2 : D.dRD ⊆ D.domain :=
  closedBall_subset_ball (by linarith [D.radius_pos])
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1600000 in
theorem vly (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ x ∈ D.dRD,
      ‖iteratedFDeriv ℝ m
        (((D.bhu k).metric 0).c7 (D.parametrization k)) x‖ ≤ B := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  have htarget : D.dRD ⊆ (extChartAt (𝓡 3) q).target :=
    D.fO2.trans (ball_subset_closedBall.trans D.target)
  obtain ⟨B, hB, hbound⟩ := G.oPp q m D.dRD
    D.oUp htarget
  refine ⟨B, zero_le_one.trans hB, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat D.offset).eventually hbound] with k hk
  intro x hx
  rw [baA D.aHN (D.gyN k) m
    (D.fO2 hx)]
  exact hk x hx
set_option maxHeartbeats 1600000 in
theorem vlz :
    ∃ alpha beta : ℝ, 0 < alpha ∧ 0 < beta ∧ ∀ᶠ k in atTop, ∀ x ∈ D.dRD,
      ∀ v : Qb ℝ (Fin 3),
        alpha * ‖v‖ ^ 2 ≤ ((D.bhu k).metric 0).c7
          (D.parametrization k) x v v ∧
        ((D.bhu k).metric 0).c7
          (D.parametrization k) x v v ≤ beta * ‖v‖ ^ 2 := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  have htarget : D.dRD ⊆ (extChartAt (𝓡 3) q).target :=
    D.fO2.trans (ball_subset_closedBall.trans D.target)
  obtain ⟨alpha, beta, ha, hb, hbound⟩ := G.oPo
    q D.dRD D.oUp htarget
  refine ⟨alpha, beta, ha, hb, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat D.offset).eventually hbound] with k hk
  intro x hx v
  rw [D.gyN k (D.fO2 hx)]
  exact hk x hx v
set_option maxHeartbeats 1600000 in
theorem oUq {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ k t, t ∈ Icc (-(a / 8)) 0 → ∀ x : ak9 (D.b9 k),
      ((D.bhu k).connection t).iQ x ≤ K) :
    ∃ alpha beta : ℝ, 0 < alpha ∧ 0 ≤ beta ∧ ∀ᶠ k in atTop,
      ∀ t ∈ Icc (-(a / 8)) 0, ∀ x ∈ D.dRD, ∀ v : Qb ℝ (Fin 3),
        alpha * ‖v‖ ^ 2 ≤ ((D.bhu k).metric t).c7
          (D.parametrization k) x v v ∧
        ((D.bhu k).metric t).c7
          (D.parametrization k) x v v ≤ beta * ‖v‖ ^ 2 := by
  obtain ⟨alpha, beta, ha, hb, yP⟩ := D.vlz
  refine ⟨Real.exp (-2 * (3 : ℝ) * K * (a / 8)) * alpha,
    Real.exp (2 * (3 : ℝ) * K * (a / 8)) * beta,
    mul_pos (Real.exp_pos _) ha, (mul_pos (Real.exp_pos _) hb).le, ?_⟩
  filter_upwards [yP] with k hk
  intro t ht x hx v
  exact jBd (D.bhu k) (by linarith [D.iO]) hK
    (D.parametrization k) x (fun s hs => kq k s hs _) (hk x hx) ht v
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1600000 in
theorem vlA {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ k t, t ∈ Icc (-(a / 8)) 0 → ∀ x : ak9 (D.b9 k),
      ((D.bhu k).connection t).iQ x ≤ K)
    (hderiv : ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ k t, t ∈ Icc (-(a / 8)) 0 →
      ∀ x ∈ D.domain, ((D.bhu k).connection t).aah m
        (D.parametrization k x) ≤ B) :
    ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      ∀ z ∈ Icc (-(a / 8)) 0 ×ˢ D.dRD,
        ‖iteratedFDerivWithin ℝ m
          (fun z => ((D.bhu k).metric z.1).c7
            (D.parametrization k) z.2) (Icc (-(a / 8)) 0 ×ˢ D.domain) z‖ ≤ B := by
  obtain ⟨alpha, beta, ha, hb, hell⟩ := D.oUq hK kq
  apply jBe atTop
    (by linarith [D.iO] : 0 < a / 8) D.bhu
    (fun _ => D.domain) (fun _ => D.dRD) D.parametrization
    (fun _ => D.aHN) (fun _ => D.fO2)
    D.da6 (fun k _ hx => D.idH k hx)
    ha hb hell
  · intro m
    obtain ⟨B, hB, hbound⟩ := hderiv m
    exact ⟨B, hB.le, Eventually.of_forall (fun k t ht x hx =>
      hbound k t (Ioo_subset_Icc_self ht) x (D.fO2 hx))⟩
  · exact D.vly
end PoincareMT.nF.adv.bL7
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
open iG
open PoincareMT.Proofs.nF.bvM
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem lqe (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ) :
    (E (k + H.shift)).flow.scalar
        ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩ *
        ((T k).list.node 0).2.scale ^ 2 = ((4 * max C 2)⁻¹) ^ 2 := by
  have hs := congrArg (fun r : ℝ => r ^ 2) (H.vkq T k)
  simpa only [baG, mul_pow, Real.sq_sqrt (H.aez k).le] using hs
theorem oUF (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ)
    (q : aZ) (s : ℝ) :
    (H.aBk k).c7
        (aqY ((T k).list.node 0).2 q s) =
      fun x => ((4 * max C 2)⁻¹) ^ 2 •
        bmL ((T k).list.node 0).2 q s x := by
  funext x
  change RiemannianMetric.c7 (M13.ado _ _ _)
    (aqY ((T k).list.node 0).2 q s) x = _
  rw [ifj, H.lqe]
theorem vmi (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (k : ℕ)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (v : Qb ℝ (Fin 3)) :
    (((4 * max C 2)⁻¹) ^ 2 * (1 - epsilon)) * ‖v‖ ^ 2 ≤
      (H.aBk k).c7
        (aqY ((T k).list.node 0).2 q s) 0 v v := by
  have oQ := (T k).dBY.1
  have hsN : s ∈ Ioo (-((T k).list.node 0).2.epsilon⁻¹)
      ((T k).list.node 0).2.epsilon⁻¹ := by simpa only [oQ] using hs
  have h := (jCC ((T k).list.node 0).2 q hsN v).1
  rw [oQ] at h
  rw [H.oUF]
  simpa only [smul_apply, smul_eq_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left h (sq_nonneg ((4 * max C 2)⁻¹))
theorem vmh
    (H : adv E) (T : ∀ k, aqf (H.segment k))
    {ι : Type*} (k : ι → ℕ) (q : ι → aZ) (s : ι → ℝ)
    (hs : ∀ i, s i ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (m : ℕ) (hm : m ≤ ⌊epsilon⁻¹⌋₊) :
    akd m
      (fun i => (H.aBk (k i)).c7
        (aqY ((T (k i)).list.node 0).2 (q i) (s i)))
      (fun _ => (0 : Qb ℝ (Fin 3))) := by
  let : AddMonoid (aaI.aaT 3) :=
    (inferInstance : NormedAddCommGroup (aaI.aaT 3)).toAddMonoid
  let N := fun i => ((T (k i)).list.node 0).2
  have oQ (i : ι) : (N i).epsilon = epsilon := (T (k i)).dBY.1
  have bfj := (T 0).dBY.1
  have hpos : 0 < epsilon := bfj ▸ ((T 0).list.node 0).2.epsilon_pos
  have cQ : epsilon ≤ 1 := by
    have h := bfj ▸ ((T 0).list.node 0).2.aiJ
    linarith
  have hj := gym N hpos cQ oQ m hm q s hs
  have hc (i : ι) : ContDiffAt ℝ ∞ (bmL (N i) (q i) (s i)) 0 := by
    apply (eti (N i) (q i) (s i)).contDiffAt
    apply (bTf (N i) (q i) (s i)).mem_nhds
    apply cgq
    simpa only [oQ i] using hs i
  let L : aaI.aaT 3 →L[ℝ] aaI.aaT 3 :=
    ((4 * max C 2)⁻¹) ^ 2 • ContinuousLinearMap.id ℝ (aaI.aaT 3)
  have abK := hj.clm (G := aaI.aaT 3) hc L
  apply abK.congr_germ
  intro i
  filter_upwards [] with x
  change ((4 * max C 2)⁻¹) ^ 2 • bmL (N i) (q i) (s i) x = _
  exact (congrFun (H.oUF T (k i) (q i) (s i)) x).symm
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
open PoincareMT.Proofs.nF.bFS
set_option maxHeartbeats 2400000 in
theorem vmm :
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
            j ≤ k ∧ ∃ V : cgp G.adP (3 * epsilon / 2),
              V.center = G.base ∧ V.scale = (4 * max C 2)⁻¹ ∧ V.connection = D₀ ∧
              V.carrier ⊆ G.exhaustion j ∧ ∀ z : e8,
                V.cO z =
                  (H.aD8 W.iG W.radius W.radius_pos
                    W.ac2 G k).symm
                      (((W.iG (W.ac2 (G.subsequence k))).list.node 0).2.cO
                        z) := by
  obtain ⟨l8, hpos, cQ, w7⟩ := oUC.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H hepsilon W G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀
  obtain ⟨j, hj⟩ := w7 H hepsilon W G
  have aYS : 0 < epsilon :=
    (H.segment 0).byi ▸ (H.segment 0).cover.epsilon_pos
  let eta := 3 * epsilon / 2
  have byr : epsilon ≤ eta := by dsimp only [eta]; linarith
  have dnW : eta < 1 / 2 := by dsimp only [eta]; linarith [hepsilon.trans cQ]
  have hinv : eta⁻¹ ≤ 3 * epsilon⁻¹ / 4 := by
    have heq : eta⁻¹ = (2 / 3 : ℝ) * epsilon⁻¹ := by
      dsimp only [eta]
      field_simp [aYS.ne']
    rw [heq]
    nlinarith [inv_pos.mpr aYS]
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun k => subset_closure.trans (G.bkG k))
  obtain ⟨vmq, if3⟩ := H.vkR W.iG W.radius
    W.radius_pos W.ac2 G D₀
  refine ⟨j, ?_⟩
  filter_upwards [hj] with k hk
  let i := W.ac2 (G.subsequence k)
  let N := ((W.iG i).list.node 0).2
  have b1r : N.epsilon = epsilon := (W.iG i).dBY.1
  have fO6 : N.epsilon ≤ eta := by
    rw [b1r]
    exact byr
  let R := N.dbk eta fO6 dnW
  let e := H.aD8 W.iG W.radius W.radius_pos W.ac2 G k
  have nT : R.carrier ⊆ (fun x => (G.embedding k x).val.val) '' G.exhaustion j := by
    intro x hx
    change x ∈ N.carrier ∧ (N.dD x).2 ∈ Ioo (-eta⁻¹) eta⁻¹ at hx
    have ju : |(N.dD x).2| ≤ 3 * N.epsilon⁻¹ / 4 := by
      rw [b1r]
      exact (abs_lt.mpr hx.2).le.trans hinv
    exact hk.2 x hx.1 ju
  have hcap : R.carrier ⊆ e.target := by
    rw [H.jDl]
    exact nT.trans (image_mono (hmono hk.1))
  have hbase : G.base ∈ e.source := by
    rw [H.dnU]
    exact G.a1H k
  have hcenter : e.symm R.center = G.base := by
    have z8 : R.center = e G.base := by
      change N.center = e G.base
      rw [H.lp2]
      exact (W.iG i).dnR.2.2
    rw [z8]
    exact e.left_inv hbase
  have hscalar : 0 < D₀.aF (e.symm R.center) := by
    rw [hcenter]
    exact vmq
  let V := fhb e R hcap D₀ hscalar
  refine ⟨hk.1, V, hcenter, ?_, rfl, ?_, fun _ => rfl⟩
  · change (D₀.aF (e.symm R.center)) ^ (-1 / 2 : ℝ) = _
    rw [hcenter]
    exact if3
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := nT hy
    have hxe : x ∈ e.source := by
      rw [H.dnU]
      exact hmono hk.1 hx
    have hexy : e x = y := hxy
    have hleft : e.symm (e x) = x := e.left_inv hxe
    rw [← hexy, hleft]
    exact hx
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 1600000 in
theorem oUg :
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
          ∀ (_D0 : aO G.adP) (q : G.f9.carrier)
            (sigma : ℕ → ℕ), StrictMono sigma →
            ∀ (J : ∀ k, d9
              ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.metric
                (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time)),
              (∀ k, (J k).epsilon = epsilon) →
              (∀ k, (J k).center = (G.embedding (sigma k) q).val.val) →
              ∀ᶠ k in atTop, ∀ P : d9
                ((E (W.ac2 (G.subsequence (sigma k)) + H.shift)).flow.metric
                  (E (W.ac2 (G.subsequence (sigma k)) + H.shift)).time),
                P.epsilon ≤ oB →
                (W.cmg (G.subsequence (sigma k))).val ∈ P.carrier →
                Disjoint P.carrier
                  ((W.iG (W.ac2 (G.subsequence (sigma k)))).list.node 0).2.carrier ∧
                Disjoint P.carrier (J k).carrier := by
  obtain ⟨dB1, a8C, fPf, tW⟩ := oVh.{u}
  obtain ⟨aLY, aja, _, hratio⟩ := iG.cIg.{u}
  refine ⟨min dB1 aLY, lt_min a8C aja,
    (min_le_left _ _).trans fPf, ?_⟩
  intro epsilon C A E H W hepsilon G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 q sigma oO J oQ hcenter
  let nu := fun k => W.ac2 (G.subsequence (sigma k))
  obtain ⟨B, _, hB⟩ := H.jDg
    W.iG W.radius W.radius_pos W.ac2 G D0 {q} isCompact_singleton
  have lqN := G.ahP.comp oO
  have vof := lqN.tendsto_atTop.eventually
    (tW H W (max (2 * B) (32 * (max C 2) ^ 2)))
  filter_upwards [oO.tendsto_atTop.eventually hB, vof] with k hk igj
  have dnT : (H.bCQ (nu k)).aF (J k).center ≤ B := by
    rw [hcenter]
    exact (le_abs_self _).trans (hk q (mem_singleton q))
  have c7I : ∀ x ∈ (J k).carrier,
      (H.bCQ (nu k)).aF x ≤ 2 * B := by
    intro x hx
    have z8 := hratio _ _
      ((E (nu k + H.shift)).flow.connection (E (nu k + H.shift)).time) (J k)
      ((oQ k).trans_le (hepsilon.trans (min_le_right _ _))) x hx (J k).center
      ((J k).abQ (J k).aay)
    have hh : (H.bCQ (nu k)).aF x ≤
        2 * (H.bCQ (nu k)).aF (J k).center := by
      rw [H.b57, H.b57, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right z8 (H.aez (nu k)).le
    linarith only [hh, dnT]
  have vog : ∀ x ∈ ((W.iG (nu k)).list.node 0).2.carrier,
      (H.bCQ (nu k)).aF x ≤ 32 * (max C 2) ^ 2 := by
    intro x hx
    let N0 := ((W.iG (nu k)).list.node 0).2
    have z8 := hratio _ _
      ((E (nu k + H.shift)).flow.connection (E (nu k + H.shift)).time) N0
      ((W.iG (nu k)).dBY.1.trans_le
        (hepsilon.trans (min_le_right _ _))) x hx N0.center
      (N0.abQ N0.aay)
    change (E (nu k + H.shift)).flow.scalar ⟨(E (nu k + H.shift)).time, x⟩ ≤
      2 * (E (nu k + H.shift)).flow.scalar ⟨(E (nu k + H.shift)).time, N0.center⟩ at z8
    rw [(W.iG (nu k)).dnR.2.2, (H.segment (nu k)).ctV] at z8
    rw [H.b57]
    apply (div_le_iff₀ (H.aez (nu k))).mpr
    nlinarith only [z8]
  intro P fhw hp
  have hP := igj P (fhw.trans (min_le_left _ _)) hp
  constructor
  · apply Set.disjoint_left.mpr
    intro x hxP hx0
    exact (not_lt_of_ge ((vog x hx0).trans (le_max_right _ _))) (hP x hxP)
  · apply Set.disjoint_left.mpr
    intro x hxP hxJ
    exact (not_lt_of_ge ((c7I x hxJ).trans (le_max_left _ _))) (hP x hxP)
end PoincareMT.nF.adv
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
universe u
namespace PoincareMT
theorem wAW :
    ff2.{u} :=
  wAX
    { m04 := aXQ
      m11 := fOK 3
      m12 := etr 3
      m13 := cIH 3
      m14 := jEH 3
      m15 := (ipE 3).generalized
      dpz := lJB.dpz }
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN
private theorem pAs (q : aZ)
    (v : TangentSpace (𝓡 2) q) :
    inner ℝ q.val (mvfderiv (𝓡 2) (fun p : aZ => p.val) q v) = 0 := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hmem : mvfderiv (𝓡 2) (fun p : aZ => p.val) q v ∈
      (mvfderiv (𝓡 2) (fun p : aZ => p.val) q).range := ⟨v, rfl⟩
  rw [range_mvfderiv_subtypeVal] at hmem
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
theorem pAt (a b : ℝ)
    (z : amy) (v : aiK z) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (fun y : amy => (a + b * y.2) • y.1.val) z v =
      (a + b * z.2) •
        mvfderiv (𝓡 2) (fun p : aZ => p.val) z.1 v.1 +
          (b * v.2) • z.1.val := by
  change EuclideanSpace ℝ (Fin 2) × ℝ at v
  let : Fact (Module.finrank ℝ cZ = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let f : amy → ℝ := fun y => a + b * y.2
  let q : amy → cZ := fun y => y.1.val
  have hf : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) f z
      (b • ContinuousLinearMap.snd ℝ (Qb ℝ (Fin 2)) ℝ) := by
    simpa only [zero_add] using!
      (hasMFDerivAt_const (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) a z).add
        ((hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) z).const_smul b)
  have hq : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) q z :=
    ((contMDiff_coe_sphere (m := ∞) (n := 2) (E := cZ)).comp
      contMDiff_fst).mdifferentiable (by simp) z
  have hfd : mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) f z v = b * v.2 := by
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) f z v = _
    rw [hf.mfderiv]
    rfl
  have hqd : mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) q z v =
      mvfderiv (𝓡 2) (fun p : aZ => p.val) z.1 v.1 := by
    have h := mfderiv_comp_apply z
      ((contMDiff_coe_sphere (m := ∞) (n := 2) (E := cZ)).mdifferentiable
        (by simp) z.1) (mdifferentiableAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))) v
    change @Eq cZ _ _ at h
    rw [mfderiv_fst] at h
    exact h
  change mvfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (f • q) z v = _
  rw [mvfderiv_smul hf.mdifferentiableAt hq]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, hfd, hqd, f, q]
namespace Uniqueness
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
theorem xbg (a b : ℝ)
    (z : amy) (hz : 0 < a + b * z.2)
    (v w : aiK z) :
    oP (dUk g nY hcomplete)
      (fun y : amy => (a + b * y.2) • y.1.val) z v w =
      avv g nY hcomplete (a + b * z.2) ^ 2 *
        inner ℝ
          (mvfderiv (𝓡 2) (fun p : aZ => p.val) z.1 v.1)
          (mvfderiv (𝓡 2) (fun p : aZ => p.val) z.1 w.1) +
        b ^ 2 * v.2 * w.2 := by
  let r := a + b * z.2
  have hnorm : ‖r • z.1.val‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hz, norm_eq_of_mem_sphere, mul_one]
  have hne : r • z.1.val ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne hz.ne')
  have hv := pAs z.1 v.1
  have hv' : inner ℝ (mvfderiv (𝓡 2) (fun p : aZ => p.val) z.1 v.1)
      z.1.val = 0 := (real_inner_comm _ _).trans hv
  have hw := pAs z.1 w.1
  have hunit : inner ℝ z.1.val z.1.val = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  rw [oP, pAt,
    pAt,
    jQ0 g nY hcomplete hne]
  rw [hnorm, ← gGo g nY hcomplete r]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hv, hv', hw, hunit, mul_zero, add_zero, zero_add]
  field_simp [show r ≠ 0 from hz.ne']
  dsimp only [r]
  ring
end Uniqueness
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable (g : RiemannianMetric 3 cZ) (D : aO g)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g) (hsec : D.ahW)
include D hsec
theorem pz2 {s : ℝ} (hs : 0 ≤ s) :
    avv g nY hcomplete s ≤ s := by
  let f := avv g nY hcomplete
  have hanti : AntitoneOn (fun r => f r - r) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := fun r => aCS g
        ((aAl g nY hcomplete).symm r) - 1)
      (((cbY g nY hcomplete).continuous.sub
        continuous_id).continuousOn) ?_ ?_
    · intro r hr
      have hr' : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
      exact ((eUp g nY hcomplete hr').sub
        (hasDerivAt_id r)).hasDerivWithinAt
    · intro r hr
      have hr' : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
      exact sub_nonpos.mpr (itG D nY hsec
        (chC g nY hcomplete hr'))
  have h := hanti (mem_Ici.mpr le_rfl) hs hs
  simpa only [f, itI, zero_sub, neg_zero, sub_nonpos] using h
theorem pz3 {s : ℝ} (hs : 0 ≤ s) :
    cB8 g nY hcomplete s ≤ 1 := by
  rcases hs.eq_or_lt with rfl | hs'
  · rw [jRa]
  · apply (mul_le_mul_iff_of_pos_left hs').mp
    rw [gGo, mul_one]
    exact pz2 g D nY hcomplete hsec hs'.le
theorem w9x (x v : cZ) :
    (dUk g nY hcomplete).inner x v v ≤ inner ℝ v v := by
  by_cases hx : x = 0
  · subst x
    rw [lRp]
  rw [jQ0 g nY hcomplete hx]
  let q := cB8 g nY hcomplete ‖x‖
  have hq0 : 0 ≤ q := (jQ4 g nY hcomplete _).le
  have hq1 : q ≤ 1 := pz3 g D nY hcomplete hsec
    (norm_nonneg x)
  have hsq : q ^ 2 ≤ 1 := by nlinarith only [hq0, hq1]
  have r8 : inner ℝ x v * inner ℝ x v / ‖x‖ ^ 2 ≤ inner ℝ v v := by
    apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr
    simpa only [real_inner_self_eq_norm_sq, mul_comm] using real_inner_mul_inner_self_le x v
  have h := mul_le_mul_of_nonneg_left r8 (sub_nonneg.mpr hsq)
  change q ^ 2 * inner ℝ v v + (1 - q ^ 2) *
    (inner ℝ x v * inner ℝ x v) / ‖x‖ ^ 2 ≤ inner ℝ v v
  calc
    _ = q ^ 2 * inner ℝ v v + (1 - q ^ 2) *
        (inner ℝ x v * inner ℝ x v / ‖x‖ ^ 2) := by ring
    _ ≤ q ^ 2 * inner ℝ v v + (1 - q ^ 2) * inner ℝ v v := add_le_add_right h _
    _ = _ := by ring
theorem w9y (x v : cZ) :
    g.cV (a9i g nY hcomplete x)
      (mfderiv (𝓡 3) (𝓡 3) (a9i g nY hcomplete) x v) ≤
        ‖v‖ := by
  calc
    _ = Real.sqrt ((dUk g nY hcomplete).inner x v v) := by
      rw [RiemannianMetric.cV, mfderiv_eq_fderiv]
      convert! congrArg Real.sqrt (gGn
        g nY hcomplete x v v).symm using 1
    _ ≤ Real.sqrt (inner ℝ v v) := Real.sqrt_le_sqrt
      (w9x g D nY hcomplete hsec x v)
    _ = ‖v‖ := by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "V" => EuclideanSpace ℝ (Fin 3)
@[instance_reducible] private noncomputable def xaE :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
attribute [local instance] xaE
@[instance_reducible] private noncomputable def xaF :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
attribute [local instance] xaF
theorem xaG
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
    (sigma : ℕ → ℕ) (oO : Tendsto sigma atTop atTop)
    (adQ : ℕ → V) (cfy : ∀ k, adQ k ∈ K)
    (p : V) (hp : p ∈ K) (dlV : Tendsto adQ atTop (𝓝 p)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    let Q k := (afJ P E t x ht hR).scale (L.subsequence (sigma k))
    let hQ k := (afJ P E t x ht hR).aez (L.subsequence (sigma k))
    let y k := ((L.embedding (sigma k)).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩
        ((extChartAt (𝓡 3) q).symm (adQ k))).val
    Tendsto (fun k => (M13.aol
      (E.flow.connection (t (L.subsequence (sigma k))))
        (Q k) (hQ k)).aah 1 (y k)) atTop
      (𝓝 ((L.limit.flow.connection 0).aah 1
        ((extChartAt (𝓡 3) q).symm p))) := by
  classical
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  let c := extChartAt (𝓡 3) (show L.limit.carrier.carrier from q)
  have hc (z : V) (hz : z ∈ c.target) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm (n := ∞)
      (show L.limit.carrier.carrier from q)).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3)
          (show L.limit.carrier.carrier from q)).mem_nhds hz)
  have hci (z : V) (hz : z ∈ c.target) :
      (mfderiv (𝓡 3) (𝓡 3) c.symm z).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm
        (I := 𝓡 3) (x := (show L.limit.carrier.carrier from q)) hz
  obtain ⟨g, D, hcoeff, hnorm⟩ := gGJ
    (L.limit.flow.metric 0) (L.limit.flow.connection 0) c.symm
    (isOpen_extChartAt_target (show L.limit.carrier.carrier from q)) (hKU hp).1 hc hci
  let B (k : ℕ) (a b : Fin 3) (z : V) :=
    bGk E.flow.base.flow L.limit.rS
      (t (L.subsequence k)) ((afJ P E t x ht hR).scale (L.subsequence k))
      (fun w => ((L.embedding k).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ w).val) q a b (0, z)
  let H (a b : Fin 3) (z : V) :=
    (L.limit.flow.metric 0).c7 c.symm z
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)
  let Q k := (afJ P E t x ht hR).scale (L.subsequence (sigma k))
  let hQ k := (afJ P E t x ht hR).aez (L.subsequence (sigma k))
  let y k := ((L.embedding (sigma k)).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩ (c.symm (adQ k))).val
  have hreal : ∀ᶠ k : ℕ in atTop,
      ∃ gd : Σ g' : RiemannianMetric 3 V, aO g',
        (∀ᶠ z in 𝓝 (adQ k), ∀ a b : Fin 3,
          gd.1.jd z (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b) = B (sigma k) a b z) ∧
        gd.2.aah 1 (adQ k) =
          (M13.aol (E.flow.connection (t (L.subsequence (sigma k))))
            (Q k) (hQ k)).aah 1 (y k) := by
    filter_upwards [oO.eventually (eventually_ge_atTop j)] with k hk
    have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time (sigma k)) 0 :=
      ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩
    obtain ⟨gk, Dk, hco, hno⟩ := xaH
      E.flow.base.flow (L.embedding (sigma k)) (L.exhaustion.ak0 (sigma k)) hzero
      ((L.embedding (sigma k)).forward 0 hzero L.limit.base).property q (hKU (cfy k)).1
      (L.exhaustion.avu hk (hKU (cfy k)).2)
    exact ⟨⟨gk, Dk⟩, hco, hno⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have eUt (a b : Fin 3) :
      (fun z => g.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 p] H a b := by
    filter_upwards [hcoeff] with z hz
    exact congrArg (fun A : V →L[ℝ] V →L[ℝ] ℝ =>
      A (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) hz
  have qO (r : ℕ) : Tendsto
      (fun k => iteratedFDeriv ℝ r (gd k).1.jd (adQ k)) atTop
        (𝓝 (iteratedFDeriv ℝ r g.jd p)) := by
    apply jRm
    intro a b
    rw [(eUt a b).iteratedFDeriv ℝ r |>.self_of_nhds]
    have zL : Tendsto (fun k => iteratedFDeriv ℝ r (B (sigma k) a b) (adQ k) -
        iteratedFDeriv ℝ r (H a b) (adQ k)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro eta jh
      obtain ⟨N, _, hN⟩ := gGx P E t x ht hR L q
        j r K hK hKU eta jh
      filter_upwards [oO.eventually (eventually_ge_atTop N)] with k hk
      have hnk := hN (sigma k) hk a b (adQ k) (cfy k)
      change ‖iteratedFDeriv ℝ r (B (sigma k) a b) (adQ k) -
        iteratedFDeriv ℝ r (H a b) (adQ k)‖ < eta at hnk
      simpa only [dist_zero_right] using hnk
    have d7 := ((L.limit.flow.metric 0).apf
      (show L.limit.carrier.carrier from q)).contDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3)
          (show L.limit.carrier.carrier from q)).mem_nhds (hKU hp).1)
    have kJ : ContDiffAt ℝ ∞ (H a b) p :=
      (d7.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a))).clm_apply
        (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ b))
    have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
    have oq := (kJ.continuousAt_iteratedFDeriv hr).tendsto.comp dlV
    have nQ : Tendsto (fun k => iteratedFDeriv ℝ r (B (sigma k) a b) (adQ k)) atTop
        (𝓝 (iteratedFDeriv ℝ r (H a b) p)) := by
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using zL.add oq
    apply nQ.congr'
    filter_upwards [hgd] with k hk
    have heq : (fun z => (gd k).1.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 (adQ k)] B (sigma k) a b :=
      hk.1.mono (fun z hz => hz a b)
    exact ((heq.iteratedFDeriv ℝ r).self_of_nhds).symm
  have h := xaI
    (fun k => (gd k).2) D adQ p (fun r _ => qO r)
  rw [hnorm] at h
  exact h.congr' (hgd.mono (fun _ hk => hk.2))
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem xcS
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (epsilon D : ℝ)
    (aeG : ∀ (t : ℕ → ℝ) (x : ℕ → cZ)
      (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
      (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k))
        atTop atTop),
      (∀ k, ((E.flow.metric (t k)).edist 0 (x k)).toReal *
        Real.sqrt ((E.flow.connection (t k)).aF (x k)) ≤ D) →
      ∀ (L : ab9 (afJ P E t x ht hR)
        (acV ⊤)) (kappa : ℝ),
      bPZ L.limit kappa →
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ k in atTop, ∀ C ≥ C₀,
        Nonempty (bm4 E.atlas E.flow
          (t (L.subsequence k)) epsilon C (x (L.subsequence k)))) :
    ∃ C₀ H : ℝ, 0 < C₀ ∧ 0 < H ∧ ∀ C ≥ C₀,
      ∀ t, ∀ _ht : t ∈ Ico 0 E.flow.base.lifetime, ∀ x : cZ,
        H ≤ (E.flow.connection t).aF x →
        ((E.flow.metric t).edist 0 x).toReal *
          Real.sqrt ((E.flow.connection t).aF x) ≤ D →
        Nonempty (bm4 E.atlas E.flow t epsilon C x) := by
  classical
  obtain ⟨delta, hdelta, ae8⟩ := jRB P
  obtain ⟨b0r, b0s, hextract⟩ := jRk P
  let eta := min delta b0r
  have jh : 0 < eta := lt_min hdelta b0s
  obtain ⟨pBd, H, lcy, hH, adX⟩ :=
    ae8 eta jh (min_le_left _ _) E
  by_contra hnone
  push Not at hnone
  have ao3 (k : ℕ) := hnone ((k : ℝ) + 1) (H + (k : ℝ) + 1)
    (by positivity) (by positivity)
  choose C hC t ht x hscalar azo hbad using ao3
  have hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k))
      atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (b - H - 1)] with k hk
    linarith [hscalar k]
  have bsQ : Tendsto C atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (b - 1)] with k hk
    linarith [hC k]
  have bFZ : ∀ k, esK
      ((afJ P E t x ht hR).flow k) eta pBd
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
    hextract eta pBd jh (min_le_right _ _) lcy g₀ E t x ht hR bFZ
  obtain ⟨C₀, _hC₀, hcap⟩ := aeG t x ht hR azo L kappa A.certificate
  have abo : ∀ᶠ k in atTop, C₀ ≤ C (L.subsequence k) :=
    (bsQ.comp L.ahP.tendsto_atTop).eventually_ge_atTop C₀
  obtain ⟨k, hk, hc⟩ := (hcap.and abo).exists
  exact (hbad (L.subsequence k)).false (hk (C (L.subsequence k)) hc).some
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.aiF
theorem w9o (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (x : cZ) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (F.connection t).aF x v =
      mvfderiv (𝓡 3) (connection F t).aF ((ase ht).symm x)
        (mfderiv (𝓡 3) (𝓡 3) (ase ht).symm x v) := by
  have hfun : (F.connection t).aF =
      (connection F t).aF ∘ (ase ht).symm :=
    funext (fun y => (scalar_eq P F ht y).symm)
  rw [hfun]
  exact mvfderiv_comp_apply x
    ((Proofs.M09.b1D P.curvature (connection F t)).mdifferentiable
      (by simp) _)
    ((ase ht).symm.contMDiff.mdifferentiable (by simp) _) v
theorem pz0 (P : aov)
    {g₀ : k5} (E : agj g₀) :
    ∃ A H : ℝ, 0 < A ∧ 0 < H ∧ ∀ t ∈ Ico 0 E.flow.base.lifetime,
      ∀ x : cZ, H ≤ (E.flow.connection t).aF x →
      (∀ v : TangentSpace (𝓡 3) x, (E.flow.metric t).inner x v v = 1 →
        |mvfderiv (𝓡 3) (E.flow.connection t).aF x v| ≤
          A * (E.flow.connection t).aF x ^ (3 / 2 : ℝ)) ∧
      |(E.flow.connection t).laplacian (E.flow.connection t).aF x +
          2 * (E.flow.connection t).z6 x| ≤
        A * ((E.flow.connection t).aF x) ^ 2 := by
  obtain ⟨deltaU, fNJ, hunit⟩ := jRB P
  obtain ⟨jRC, A, it8, hA, hbounds⟩ := pyZ P
  let epsilon := min jRC deltaU
  have he : 0 < epsilon := lt_min it8 fNJ
  obtain ⟨C, H, _hC, hH, ae8⟩ := hunit epsilon he (min_le_right _ _) E
  refine ⟨max A C, H, hA.trans_le (le_max_left _ _), hH, ?_⟩
  intro t ht x hR
  have hb := hbounds epsilon C (min_le_left _ _) E.atlas g₀ E.flow t
    ((ase ht).symm x) (ae8 t ht x hR)
  refine ⟨?_, hb.2⟩
  intro v hv
  have fSO := (amg E.flow.base.flow ht x v v).trans hv
  have h := hb.1 (mfderiv (𝓡 3) (𝓡 3) (ase ht).symm x v) fSO
  have hscalar : ((aNe E.flow.base.flow).connection t).aF
      ((ase ht).symm x) = (E.flow.connection t).aF x :=
    scalar_eq P E.flow.base.flow ht x
  rw [hscalar] at h
  exact (congrArg abs (w9o P E.flow.base.flow ht x v)).trans_le h
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN.Uniqueness
private theorem w33 {A : Type*} {f K : A → ℝ → ℝ}
    (hf : ∀ a, Qa ℝ ∞ (f a)) (hK : ∀ a, Qa ℝ ∞ (K a))
    (w34 : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a r, 0 ≤ r →
      |iteratedDeriv j (K a) r| ≤ C)
    (hf0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ a r, 0 ≤ r → |f a r| ≤ C)
    (hf1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ a r, 0 ≤ r → |deriv (f a) r| ≤ C)
    (azn : ∀ a r, 0 ≤ r → deriv (deriv (f a)) r = -(K a r * f a r)) :
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a r, 0 ≤ r → |iteratedDeriv j (f a) r| ≤ C := by
  classical
  choose B hB0 hB using w34
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      rcases j with _ | _ | k
      · simpa only [iteratedDeriv_zero] using hf0
      · simpa only [zero_add, iteratedDeriv_one] using hf1
      · have hU : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            (i < k + 2 → ∀ a r, 0 ≤ r → |iteratedDeriv i (f a) r| ≤ C) := by
          intro i
          by_cases hi : i < k + 2
          · obtain ⟨C, hC, hCb⟩ := ih i hi
            exact ⟨C, hC, fun _ => hCb⟩
          · exact ⟨0, le_rfl, fun h => (hi h).elim⟩
        choose U hU0 hUb using hU
        let C := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * U (k - i)
        have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB0 i)) (hU0 _))
        have hpos (a : A) (r : ℝ) (hr : 0 < r) :
            |iteratedDeriv (k + 2) (f a) r| ≤ C := by
          have heq : deriv (deriv (f a)) =ᶠ[𝓝 r] fun s => -(K a s * f a s) := by
            filter_upwards [eventually_gt_nhds hr] with s hs
            exact azn a s hs.le
          have nQ := Filter.EventuallyEq.iteratedDeriv_eq k heq
          have hrec : iteratedDeriv (k + 2) (f a) r =
              -iteratedDeriv k (fun s => K a s * f a s) r := by
            simpa only [iteratedDeriv_succ', iteratedDeriv_fun_neg] using nQ
          rw [hrec, abs_neg]
          have hmul := norm_iteratedFDeriv_mul_le (hK a) (hf a) r
            (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
          simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hmul
          apply hmul.trans
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hB i a r hr.le) (Nat.cast_nonneg _))
            (hUb (k - i) (by omega) a r hr.le) (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (hB0 i))
        refine ⟨C, hC, ?_⟩
        intro a r hr
        have hcont := (hf a).continuous_iteratedDeriv (k + 2)
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl (k + 2))
        have hclosed : IsClosed {s : ℝ | |iteratedDeriv (k + 2) (f a) s| ≤ C} :=
          isClosed_le hcont.abs continuous_const
        exact closure_minimal (s := Ioi (0 : ℝ)) (fun s hs => hpos a s hs)
          hclosed (by rwa [closure_Ioi])
theorem w35
    (P : kD.{0}) {g₀ : k5}
    (H : aHV g₀) (G : ao0 g₀)
    {T : ℝ} (hT : 0 < T) (aFN : T < G.lifetime)
    (nY : ∀ t ∈ Ico 0 G.lifetime,
      ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        (G.flow.metric t).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) =
            (G.flow.metric t).inner x u v) :
    ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t (ht : t ∈ Icc 0 T), ∀ r ≥ 0,
      |iteratedDeriv j (avv (G.flow.metric t)
        (nY t ⟨ht.1, ht.2.trans_lt aFN⟩)
        (G.complete P ⟨ht.1, ht.2.trans_lt aFN⟩)) r| ≤ C := by
  let A := ↥(Icc (0 : ℝ) T)
  have htime (a : A) : a.1 ∈ Ico 0 G.lifetime := ⟨a.2.1, a.2.2.trans_lt aFN⟩
  let f (a : A) := avv (G.flow.metric a.1)
    (nY a.1 (htime a)) (G.complete P (htime a))
  let K (a : A) := chD (G.flow.metric a.1)
    (nY a.1 (htime a)) (G.complete P (htime a)) (G.flow.connection a.1) 0
  have hf (a : A) : Qa ℝ ∞ (f a) :=
    cbY _ _ _
  have hKs (a : A) : Qa ℝ ∞ (K a) := jQ6 _ _ _ _ 0
  have hKb (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a r, 0 ≤ r →
      |iteratedDeriv j (K a) r| ≤ C := by
    obtain ⟨C, hC, hCb⟩ := w32 P H G hT aFN j
    refine ⟨C, hC.le, fun a r hr => ?_⟩
    exact w36 _ _ _ _ j (hCb a.1 a.2) hr
  have hscalar : 0 < H.bDf := H.cJv
  have hf0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ a r, 0 ≤ r → |f a r| ≤ C := by
    refine ⟨2 * H.bDf + 1, by positivity, ?_⟩
    intro a r hr
    rcases hr.eq_or_lt with rfl | hr
    · simp only [f, itI, abs_zero]
      positivity
    · have bXG := itK P H G (htime a)
        (nY a.1 (htime a)) r hr
      change 0 < f a r ∧ f a r ^ 2 ≤ 2 * H.bDf ∧ _ at bXG
      rw [abs_of_pos bXG.1]
      nlinarith only [bXG.2.1, sq_nonneg (f a r - 1)]
  have hf1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ a r, 0 ≤ r → |deriv (f a) r| ≤ C := by
    refine ⟨1, zero_le_one, ?_⟩
    intro a r hr
    rcases hr.eq_or_lt with rfl | hr
    · rw [show deriv (f a) 0 = 1 from (jQ1 _ _ _).deriv]
      norm_num
    · have bXG := itK P H G (htime a)
        (nY a.1 (htime a)) r hr
      exact (abs_of_nonneg bXG.2.2.1).le.trans bXG.2.2.2.1
  have azn (a : A) (r : ℝ) (hr : 0 ≤ r) : deriv (deriv (f a)) r = -(K a r * f a r) :=
    w37 _ _ _ _ hr
  intro j
  obtain ⟨C, hC, hCb⟩ := w33 hf hKs hKb hf0 hf1 azn j
  refine ⟨C + 1, by positivity, ?_⟩
  intro t ht r hr
  exact (hCb ⟨t, ht⟩ r hr).trans (by linarith)
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
set_option maxHeartbeats 1600000
open Set Geometry Geometry.dgc
namespace PoincareMT.aY
universe u
local notation "V3" => (Fin 3 → ℝ)
theorem qNH
    {X κ : Type u} {ι E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype κ] [DecidableEq κ]
    {e : ι → Qc X V3} {R U : Set X}
    (hR : Qd R) (he : j3 e R) (c : aA6 e R κ)
    {f : X → E} (K₀ : SimplicialComplex ℝ E) (g : E → X)
    (abw : e5 e g K₀.space) (hgi : InjOn g K₀.space)
    (hreal : ∀ x ∈ R,f x ∈ K₀.space ∧ g (f x) = x)
    (hno : ank e f c.carrier)
    (hmax : ∀ (ν : Type u) [Fintype ν] (d : aA6 e R ν),
      ank e f d.carrier → Fintype.card ν ≤ Fintype.card κ)
    (hU : IsOpen U) (hSU : ∀ i,c.spheres i ⊆ U) :
    ∃ cut : aA6 e R κ,cut.spheres = c.spheres ∧
      c.carrier ⊆ cut.carrier ∧ closure (⋃ i,cut.collar i) ⊆ U ∧
      ank e f cut.carrier ∧
      ∃ P : Set X,Qd P ∧ R ⊆ interior P ∧ j3 e P ∧
∃ (τ : Type u) (_ : Fintype τ) (F : X → (τ → ℝ × V3))
  (W : Set ((τ → ℝ × V3) × ((κ × Bool) → ℝ))),
  let A : κ × Bool → Set ((τ → ℝ × V3) × ((κ × Bool) → ℝ)) :=
    fun j => cap j (F '' cut.ports j)
  let D := lift '' (F '' cut.carrier) ∪ ⋃ j, A j
      let bnn := P \ ⋃ i,cut.collar i
      j3 e bnn ∧ frontier bnn = frontier P ∪ ⋃ j,cut.ports j ∧
      Qd bnn ∧
      InjOn F bnn ∧
      W = (lift '' (F '' bnn) ∪ ⋃ j,A j) \ lift '' (F '' frontier P) ∧
      (∀ j,A j ∩ lift '' (F '' bnn) = lift '' (F '' cut.ports j)) ∧
      (∀ x ∈ bnn,∃ (j : ι) (V : Set X) (a : (τ → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e j).source ∧ EqOn (a ∘ F) (e j) V) ∧
      (∃ K : SimplicialComplex ℝ (τ → ℝ × V3),K.faces.Finite ∧ K.space = F '' bnn) ∧
      Disjoint (lift '' (F '' frontier P)) (⋃ j,A j) ∧
  D ⊆ W ∧
  Continuous F ∧
  (∀ j, k7 (F ∘ (e j).symm) (e j).target) ∧
  InjOn F cut.carrier ∧
  (∀ j, c8 V3 (A j) (lift '' (F '' cut.ports j))) ∧
  (∀ j, A j ∩ lift '' (F '' cut.carrier) = lift '' (F '' cut.ports j)) ∧
  Pairwise (fun i j => Disjoint (A i) (A j)) ∧
  ∃ atlas : W → Qc W V3,
    (∀ p : W, p ∈ (atlas p).source) ∧ j3 atlas Set.univ ∧
    (∀ p : W, ∃ (B : Set ((τ → ℝ × V3) × ((κ × Bool) → ℝ)))
      (a : ((τ → ℝ × V3) × ((κ × Bool) → ℝ)) → V3)
      (a' : V3 → ((τ → ℝ × V3) × ((κ × Bool) → ℝ))),
      fF a B ∧
      fF a' (Metric.closedBall (0 : V3) 1) ∧
      (∀ x ∈ (atlas p).source, (x : (τ → ℝ × V3) × ((κ × Bool) → ℝ)) ∈ B ∧
        atlas p x = a x) ∧
      (atlas p).target ⊆ interior (Metric.closedBall (0 : V3) 1) ∧
      ∀ y ∈ (atlas p).target,
        ((atlas p).symm y : (τ → ℝ × V3) × ((κ × Bool) → ℝ)) = a' y) ∧
    let v : W → ((τ → ℝ × V3) × ((κ × Bool) → ℝ)) := Subtype.val
    j3 atlas (v ⁻¹' D) ∧ Qd (v ⁻¹' D) ∧
    frontier (v ⁻¹' D) = v ⁻¹' (lift '' (F '' frontier R)) ∧
    (∀ j, Nonempty (adW atlas
      (v ⁻¹' A j) (v ⁻¹' lift '' (F '' cut.ports j)))) ∧
    (∀ j, v ⁻¹' A j ⊆ interior (v ⁻¹' D)) ∧
    ∀ (S : Set W), oG atlas S → S ⊆ interior (v ⁻¹' D) →
      (¬ ∃ A' : Set W, A' ⊆ v ⁻¹' D ∧ Nonempty (adW atlas A' S)) →
      ∃ (G : W ≃ₜ W) (V : Set W),
        Qd V ∧ V ⊆ interior (v ⁻¹' D) ∧ EqOn G id Vᶜ ∧
        (∀ i j, (atlas i).symm.trans (G.toOpenPartialHomeomorph.trans (atlas j)) ∈
          jz V3) ∧
        (∀ i j, (atlas i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (atlas j)) ∈
          jz V3) ∧
        Nonempty (oG atlas (G '' S)) ∧
        Disjoint (G '' S) (v ⁻¹' ⋃ j, A j) ∧
      ∃ (T : Set X) (_sT : oG e T),
        T ⊆ interior cut.carrier ∧
        lift '' (F '' T) = v '' (G '' S) ∧
        (¬ ∃ A' : Set X, A' ⊆ cut.carrier ∧ Nonempty (adW e A' T)) ∧
        ∃ (d : aA6 e R (Option κ)) (x : X),
          d.spheres = (fun i : Option κ => i.elim T cut.spheres) ∧
          (∀ i, d.collar (some i) = cut.collar i) ∧
          (∀ i j, d.ports (some i,j) = cut.ports (i,j)) ∧
          d.carrier = cut.carrier \ d.collar none ∧
          closure (d.collar none) ⊆ interior cut.carrier ∧
          Nonempty (eBo e cut.carrier T (d.collar none)
            (fun j => d.ports (none,j))) ∧
          x ∈ d.carrier ∧
          aE2 e f (connectedComponentIn d.carrier x) ∧
          (∀ j : Bool, ¬ ∃ A' : Set X, A' ⊆ d.carrier ∧
            Nonempty (adW e A' (d.ports (none,j)))) ∧
          ∃ j : Bool, d.ports (none,j) ⊆ connectedComponentIn d.carrier x ∧
            ((d.ports (none,!j) ⊆ connectedComponentIn d.carrier x ∧
              connectedComponentIn cut.carrier x =
                connectedComponentIn d.carrier x ∪ closure (d.collar none)) ∨
             (Disjoint (d.ports (none,!j)) (connectedComponentIn d.carrier x) ∧
              ∃ y ∈ d.ports (none,!j),
                connectedComponentIn cut.carrier x =
                  (connectedComponentIn d.carrier x ∪ connectedComponentIn d.carrier y) ∪
                    closure (d.collar none) ∧
                Disjoint (connectedComponentIn d.carrier y)
                  (connectedComponentIn d.carrier x))) := by
  classical
  have hSopen (i : κ) : c.spheres i ⊆ c.collar i := by
    intro x hx
    have h := (c.dfU i (⟨x,hx⟩, ⟨(1/2 : ℝ), by norm_num⟩)).mpr
      (by norm_num)
    rwa [c.center i ⟨x,hx⟩] at h
  obtain ⟨P,hP,hRP,heP,tN,N,HB,cN,δ,H,sB,t,F,K,HQ,C,
    oq,bvf,coP,hmark,hO,gRX,hQo,ftw,iOf,hQi,mIl,kd8,
    avM,iOg,mIm,kd9,qRg,mIn,hSQ,hFc,hF,hFi,hK,hKs,hHQ,r8,
    hball,aph,cU8,kea,mIo,mIp,hC,hCs,hDW,
    cut,dTS,dXW,bkA,flh,atlas,hcenter,bIQ,hrep,heD,hD,hDf,
    iMQ,iMR,kO⟩ :=
    aaBg c.spheres c.dHG c.fsB hR he
      c.fsC (hU.inter (isOpen_iUnion c.dXo))
      (fun i x hx => ⟨hSU i hx,subset_iUnion c.collar i (hSopen i hx)⟩)
  let O := ⋃ i, cN i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2))
  have o7 : cut.carrier = R \ O := by
    simp only [aA6.carrier, dXW, O]
  have hmono : c.carrier ⊆ cut.carrier := by
    rw [o7]
    intro x hx
    exact ⟨hx.1, fun h => hx.2 (gRX (subset_closure h)).1.2⟩
  have e0k := c.aanF cut dTS hmono hR.isClosed
    K₀ g abw hgi hreal hno
  have eB5 : cut.carrier ⊆ P \ O := by
    rw [o7]
    exact fun x hx => ⟨interior_subset (hRP hx.1),hx.2⟩
  have bza (j : κ × Bool) : cut.ports j ⊆ cut.carrier := by
    intro x hx
    apply cut.b2Y.closed.frontier_subset
    rw [cut.cLv]
    exact Or.inr (mem_iUnion.mpr ⟨j,hx⟩)
  have aaBh (j : κ × Bool) :
      cap j (F '' cut.ports j) ∩ lift '' (F '' cut.carrier) =
        lift '' (F '' cut.ports j) := by
    apply Subset.antisymm
    · intro x hx
      have hh : x ∈ cap j (F '' cut.ports j) ∩ lift '' K.space :=
        ⟨hx.1, image_mono (image_mono eB5 |>.trans hKs.symm.subset) hx.2⟩
      simpa only [bkA] using (aph j).subset (by simpa only [bkA] using hh)
    · intro x hx
      exact ⟨by simpa only [bkA] using (hball j).1 (by simpa only [bkA] using hx),
        image_mono (image_mono (bza j)) hx⟩
  have hsupport : closure (⋃ i,cut.collar i) ⊆ U := by
    simpa only [dXW,O] using gRX.trans (inter_subset_left.trans inter_subset_left)
  have iMN : InjOn F (P \ ⋃ i,cut.collar i) := by
    simpa only [dXW,O] using hFi
  have iMO (j : κ × Bool) :
      cap j (F '' cut.ports j) ∩ lift '' (F '' (P \ ⋃ i,cut.collar i)) =
        lift '' (F '' cut.ports j) := by
    simpa only [bkA,dXW,O,← hKs] using aph j
  refine ⟨cut,dTS,hmono,hsupport,e0k,P,hP,hRP,heP,t,inferInstance,F,_,
    (by simpa only [dXW,O] using ftw),
    (by simpa only [dXW,bkA,O] using iOf),
    (by simpa only [dXW,O] using hQo),
    iMN,?_,iMO,?_,?_,?_,?_,hFc,hF,hFi.mono eB5,
    ?_,aaBh,?_,atlas,hcenter,bIQ,hrep,?_,?_,?_,?_,?_,?_⟩
  · rw [hCs,hKs]
    simp only [dXW,bkA]
  · simpa only [dXW,O] using r8
  · exact ⟨K,hK,by simpa only [dXW,O] using hKs⟩
  · simpa only [bkA] using kea
  · simpa only [o7,bkA,O] using hDW
  · simpa only [bkA] using hball
  · simpa only [bkA] using cU8
  · simpa only [o7,bkA,O] using heD
  · simpa only [o7,bkA,O] using hD
  · simpa only [o7,bkA,O] using hDf
  · simpa only [bkA] using iMQ
  · simpa only [o7,bkA,O] using iMR
  · intro S sS hS hnontrivial
    obtain ⟨G,V,hV,hVD,hfix,anu,apS,hGS,aSe,aqe⟩ := kO S sS
    refine ⟨G,V,hV,?_,hfix,anu,apS,hGS,?_,?_⟩
    · simpa only [o7,bkA,O] using hVD
    · simpa only [bkA] using aSe
    obtain ⟨T,⟨sT⟩,hT,himage,hnot⟩ := aqe (by simpa only [o7,bkA,O] using hS)
    have hT' : T ⊆ interior cut.carrier := by simpa only [o7,O] using hT
    have cF2 : ¬ ∃ A' : Set X, A' ⊆ cut.carrier ∧ Nonempty (adW e A' T) := by
      simpa only [o7,O] using hnot (by simpa only [o7,bkA,O] using hnontrivial)
    obtain ⟨d,x,hdS,hdO,hdB,hdC,c0t,hx,bQN,z8,aE3⟩ :=
      cut.qQ4 f hmax sT hT'
        isOpen_univ (subset_univ T)
    have e0m := c0t.trans inter_subset_right
    refine ⟨T,sT,hT',himage,cF2,d,x,hdS,hdO,hdB,hdC,e0m,z8,hx,bQN,?_,?_⟩
    · rintro j ⟨A',hA',⟨bA'⟩⟩
      obtain ⟨A'',hA'',_,_,hsub⟩ := aE3 j A' bA' hA'
      exact cF2 ⟨A'',hsub,hA''⟩
    · obtain ⟨j,hj⟩ :=
        cut.kb1 d hdC e0m e0k hx bQN
      obtain ⟨y,hy,oA,hcases⟩ :=
        cut.aaob d hdC e0m hx j hj
      refine ⟨j,hj,?_⟩
      rcases hcases with aap | ⟨abZ,hdis⟩
      · exact Or.inl aap
      · exact Or.inr ⟨abZ,y,hy,oA,hdis⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
universe u v
local notation "V3" => (Fin 3 → ℝ)
theorem qNu
    {ι : Type u} {κ : Type v} {α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hindex : Fintype.card ι ≤ 2)
    (he : j3 e (p7 ι κ L))
    {D : Set (lY ι κ L)} (bD : aiV ι κ L e D) :
    let R := p7 ι κ L
    ∃ (t : Finset R) (f : lY ι κ L → (t → ℝ × V3))
      (K : SimplicialComplex ℝ (t → ℝ × V3)) (H : R ≃ₜ K.space)
      (g : (t → ℝ × V3) → R),
      (∀ j, k7 (f ∘ (e j).symm) (e j).target) ∧ InjOn f R ∧
      K.faces.Finite ∧ (∀ x : R, (H x : t → ℝ × V3) = f x) ∧
      (∀ z : K.space, (g z : lY ι κ L) = H.symm z) ∧
      e5 e (fun z => (g z : lY ι κ L)) K.space ∧
      ∃ (ν : Type (max u v)) (_ : Fintype ν) (c : aA6 e R ν),
        ank e f c.carrier ∧
        (∀ (μ : Type (max u v)) [Fintype μ] (d : aA6 e R μ),
          ank e f d.carrier → Fintype.card μ ≤ Fintype.card ν) ∧
        ∀ (T : Set (lY ι κ L)), oG e T →
          T ⊆ interior c.carrier →
          ∃ (d : aA6 e R (Option ν)) (x : lY ι κ L),
            d.spheres = (fun j : Option ν => j.elim T c.spheres) ∧
            (∀ j, d.collar (some j) = c.collar j) ∧
            (∀ j b, d.ports (some j,b) = c.ports (j,b)) ∧
            d.carrier = c.carrier \ d.collar none ∧
            closure (d.collar none) ⊆ interior c.carrier ∧ x ∈ d.carrier ∧
            aE2 e f (connectedComponentIn d.carrier x) ∧
            Disjoint (connectedComponentIn d.carrier x) (frontier R) ∧
            frontier (connectedComponentIn d.carrier x) =
              (⋃ j : {j : Option ν × Bool // d.ports j ⊆ connectedComponentIn d.carrier x}, d.ports j) ∧
            ∃ b : Bool, d.ports (none,b) ⊆ connectedComponentIn d.carrier x := by
  classical
  have hR : IsCompact (p7 ι κ L) := bDR ι κ L
  have hquot : IsConnected (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup)) := by
    have h := (isConnected_univ : IsConnected (univ : Set (κ → ℝ))).image
      (QuotientAddGroup.mk : (κ → ℝ) → ((κ → ℝ) ⧸ L.toAddSubgroup))
      QuotientAddGroup.continuous_mk.continuousOn
    simpa only [image_univ, range_eq_univ.mpr QuotientAddGroup.mk_surjective] using h
  have hRc : IsConnected (p7 ι κ L) :=
    ((convex_closedBall (0 : ι → ℝ) 1).isConnected
      ⟨0,mem_closedBall_self zero_le_one⟩).prod hquot
  obtain ⟨t,f,K,H,g,hf,hfi,hK,hH,hg,abw,hm⟩ :=
    qNO hR he bD.a0c bD.ball hRc
  rcases hm with hm | ⟨ν,hν,c,hno,hmax,_⟩
  · exact False.elim ((aaqU L hdim hindex) hm)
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
    refine ⟨hh ▸ (H ⟨x,hx⟩).property, ?_⟩
    rw [←hh,hg]
    exact congrArg Subtype.val (H.symm_apply_apply ⟨x,hx⟩)
  refine ⟨t,f,K,H,g,hf,hfi,hK,hH,hg,abw,ν,hν,c,hno,hmax,?_⟩
  intro T sT hT
  obtain ⟨d,x,hdS,hdO,hdB,hdC,c0t,hx,bQN⟩ :=
    c.mEs f hmax sT hT isOpen_univ (subset_univ T)
  have e0m := c0t.trans inter_subset_right
  obtain ⟨_,_,_,aHg,cW⟩ := d.qNx
    L he hdim hindex K (fun z => (g z : lY ι κ L)) abw hgi hreal hx bQN
  exact ⟨d,x,hdS,hdO,hdB,hdC,e0m,hx,bQN,aHg,cW,
    c.kb1 d hdC e0m hno hx bQN⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
universe u v
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.aaNA
    {ι : Type u} {κ : Type v} {α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (he : j3 e (p7 ι κ L))
    {D : Set (lY ι κ L)} (bD : aiV ι κ L e D) :
    let R := closure (p7 ι κ L \ D)
    ∃ (t : Finset R) (f : lY ι κ L → (t → ℝ × V3))
      (K : SimplicialComplex ℝ (t → ℝ × V3)) (H : R ≃ₜ K.space)
      (g : (t → ℝ × V3) → R),
      (∀ j, k7 (f ∘ (e j).symm) (e j).target) ∧ InjOn f R ∧
      K.faces.Finite ∧ (∀ x : R, (H x : t → ℝ × V3) = f x) ∧
      (∀ z : K.space, (g z : lY ι κ L) = H.symm z) ∧
      e5 e (fun z => (g z : lY ι κ L)) K.space ∧
      ∃ (ν : Type (max u v)) (_ : Fintype ν) (c : aA6 e R ν),
        ank e f c.carrier ∧
        (∀ (μ : Type (max u v)) [Fintype μ] (d : aA6 e R μ),
          ank e f d.carrier → Fintype.card μ ≤ Fintype.card ν) ∧
        ∀ (T : Set (lY ι κ L)), oG e T →
          T ⊆ interior c.carrier →
          ∃ (d : aA6 e R (Option ν)) (x : lY ι κ L),
            d.spheres = (fun j : Option ν => j.elim T c.spheres) ∧
            (∀ j, d.collar (some j) = c.collar j) ∧
            (∀ j b, d.ports (some j,b) = c.ports (j,b)) ∧
            d.carrier = c.carrier \ d.collar none ∧
            closure (d.collar none) ⊆ interior c.carrier ∧ x ∈ d.carrier ∧
            aE2 e f (connectedComponentIn d.carrier x) ∧
            Disjoint (connectedComponentIn d.carrier x) (frontier R) ∧
            frontier (connectedComponentIn d.carrier x) =
              (⋃ j : {j : Option ν × Bool // d.ports j ⊆ connectedComponentIn d.carrier x}, d.ports j) ∧
            ∃ b : Bool, d.ports (none,b) ⊆ connectedComponentIn d.carrier x := by
  classical
  let R := closure (p7 ι κ L \ D)
  obtain ⟨hR,hsub,_,_,_,hreg,_⟩ := bD.bQQ he hdim hi
  have heR := bD.dX2 he hdim hi
  have hRc := bD.mKj he hdim hi
  have hne : (interior R).Nonempty := by
    by_contra hn
    have hh : interior R = ∅ := not_nonempty_iff_eq_empty.mp hn
    have a2v : closure (interior R) = R := hreg
    have hh' : R = ∅ := by rw [← a2v,hh,closure_empty]
    exact hRc.nonempty.ne_empty hh'
  obtain ⟨B,hB,⟨bB⟩⟩ := heR.aay0 hne
  obtain ⟨t,f,K,H,g,hf,hfi,hK,hH,hg,abw,hm⟩ :=
    qNO hR heR (hB.trans interior_subset) bB hRc
  have hgi : InjOn (fun z => (g z : lY ι κ L)) K.space := by
    intro x hx y hy hxy
    have heq : H.symm ⟨x,hx⟩ = H.symm ⟨y,hy⟩ :=
      Subtype.ext ((hg ⟨x,hx⟩).symm.trans (hxy.trans (hg ⟨y,hy⟩)))
    exact congrArg Subtype.val (H.symm.injective heq)
  have hreal : ∀ x ∈ R,
      f x ∈ K.space ∧ (g (f x) : lY ι κ L) = x := by
    intro x hx
    have hh := hH ⟨x,hx⟩
    refine ⟨hh ▸ (H ⟨x,hx⟩).property, ?_⟩
    rw [←hh,hg]
    exact congrArg Subtype.val (H.symm_apply_apply ⟨x,hx⟩)
  rcases hm with hm | ⟨ν,hν,c,hno,hmax,_⟩
  · obtain ⟨n,S,sS,_,_,hSf⟩ := hm.iL2 hR.isClosed K
      (fun z => (g z : lY ι κ L)) abw hgi hreal
    obtain ⟨x,hx⟩ := (bD.keB he hdim hi).nonempty
    obtain ⟨i,hiS⟩ := mem_iUnion.mp (hSf.subset hx)
    exact False.elim (bD.mLe he hdim hi
      ((subset_iUnion S i).trans hSf.symm.subset) ⟨sS i⟩)
  let := hν
  refine ⟨t,f,K,H,g,hf,hfi,hK,hH,hg,abw,ν,hν,c,hno,hmax,?_⟩
  intro T sT hT
  obtain ⟨d,x,hdS,hdO,hdB,hdC,c0t,hx,bQN⟩ :=
    c.mEs f hmax sT hT isOpen_univ (subset_univ T)
  have e0m := c0t.trans inter_subset_right
  obtain ⟨_,_,_,aHg,cW⟩ := d.mC6
    (fun S s hS => bD.mLe he hdim hi hS ⟨s⟩) K (fun z => (g z : lY ι κ L)) abw hgi hreal hx bQN
  exact ⟨d,x,hdS,hdO,hdB,hdC,e0m,hx,bQN,aHg,cW,
    c.kb1 d hdC e0m hno hx bQN⟩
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
local notation "Rim" => sphere (0 : V2) 1
local notation "Ann" => m9 8 1
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem aiV.aaJY
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qc (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (hI : alo e (closure (p7 ι κ L \ D)))
    (s : oG e S) (hSR : S ⊆ interior (p7 ι κ L))
    (hn : ¬ ∃ B,B ⊆ p7 ι κ L ∧ Nonempty (adW e B S))
    (aQP : P2 → lY ι κ L)
    (dgw : e5 e aQP Ann) (cQV : InjOn aQP Ann)
    {m : ℕ} (n : Fin m → ℕ) (P : ∀ i,Polygon P2 (n i+3))
    (acg : aQP '' (⋃ i,(P i).boundary ℝ) = S ∩ frontier D)
    (hP : ∀ i,Function.Injective (P i) ∧ (P i).vH)
    (hdis : Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)))
    (ahb : ∀ i z,z ∈ (P i).boundary ℝ → -1 < depth 8 z ∧ depth 8 z < 1)
    (cW : aQP '' Ann ⊆ frontier D)
    (kL : frontier D ∩ interior (p7 ι κ L) ⊆ aQP '' Ann)
    (hint : aQP '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
      interior (p7 ι κ L))
    (rP : ∀ z : Ann,aQP z ∈ frontier (p7 ι κ L) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    (beB : ∀ i,dO.aeD 8 1 ⊆ (P i).inside)
    {K J q : Set P2} {p f : P2 → lY ι κ L}
    (M : aIt K J p f q)
    (hJ : c8 P2 J q)
    (awT : ∀ i,c8 ℝ (M.pieces i) (M.pieces i ∩ q))
    (hf : e5 e f J) (hfi : InjOn f J)
    (hfE : MapsTo f J (closure (p7 ι κ L \ D)))
    (aBq : ∀ x ∈ J,f x ∈ frontier (closure (p7 ι κ L \ D)) ↔ x ∈ q)
    (cVm : ¬∃ F : C(J,frontier (closure (p7 ι κ L \ D))),
      ∀ x : J,(x : P2) ∈ q → (F x : lY ι κ L) = f x)
    (aSN : p '' K = S ∩ closure (p7 ι κ L \ D)) :
    ∃ k,∃ A U : Set P2,∃ a b : P2,
      a ≠ b ∧ c8 P2 A (U ∪ M.pieces k) ∧
      c8 ℝ U {a,b} ∧ c8 ℝ (M.pieces k) {a,b} ∧
      A ⊆ J ∧ e5 e f A ∧ InjOn f A ∧
      f '' A ⊆ closure (p7 ι κ L \ D) ∧
      A ∩ q = U ∧ U ∩ M.pieces k = {a,b} ∧
      f '' A ∩ S = f '' M.pieces k ∧
      f '' A ∩ frontier (closure (p7 ι κ L \ D)) = f '' U ∧
      f '' (A \ (U ∪ M.pieces k)) ⊆ interior (closure (p7 ι κ L \ D)) \ S ∧
      ∃ i j : Fin m,∃ c d : P2,
        c ∈ (P i).boundary ℝ ∧ d ∈ (P j).boundary ℝ ∧ c ≠ d ∧
        f a = aQP c ∧ f b = aQP d ∧
        ((i = j ∧ f '' U ∩ aQP '' (P i).boundary ℝ = {f a,f b}) ∨
          (i ≠ j ∧ f '' U ⊆ interior (p7 ι κ L) ∧
            f '' U ⊆ closure (p7 ι κ L \ D) ∩ D)) := by
  classical
  let X := lY ι κ L
  let R := p7 ι κ L
  let E := closure (R \ D)
  have kS : (S ∩ frontier D).Nonempty := by
    by_contra h
    exact hn (s.qTx he (bDR ι κ L)
      b.ball b.a0c hI (hSR.trans interior_subset)
      (disjoint_left.mpr (fun x hxS hxD => h ⟨x,hxS,hxD⟩)))
  obtain ⟨x,hxS,hxD⟩ := kS
  obtain ⟨z,hz,_⟩ := acg.symm.subset ⟨hxS,hxD⟩
  obtain ⟨i₀,hzi⟩ := mem_iUnion.mp hz
  have hPS (i : Fin m) : aQP '' (P i).boundary ℝ ⊆ S := by
    intro x hx
    exact (acg.subset ((image_mono (subset_iUnion _ i)) hx)).1
  have aSZ : c8 P2 Disk Rim :=
    (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨H,_,aRy⟩ := aSZ.buh hJ
  let j : C(Disk,E) := ⟨fun z => ⟨f (H z),hfE (H z).property⟩,
    (hf.continuousOn.domRestrict.comp H.continuous).subtype_mk _⟩
  have cLj (z : Rim) : (j ⟨z,sphere_subset_closedBall z.property⟩ : X) ∈ frontier E := by
    apply (aBq _ (H _).property).mpr
    exact (aRy ⟨z,sphere_subset_closedBall z.property⟩).mp z.property
  have hjno : ¬∃ F : C(Disk,frontier E),∀ z : Rim,
      (F ⟨z,sphere_subset_closedBall z.property⟩ : X) = j ⟨z,sphere_subset_closedBall z.property⟩ := by
    rintro ⟨F,hF⟩
    apply cVm
    refine ⟨F.comp ⟨H.symm,H.symm.continuous⟩,?_⟩
    intro z hz
    have hzr : (H.symm z : V2) ∈ Rim := (aRy (H.symm z)).mpr (by rwa [H.apply_symm_apply])
    have hh := hF ⟨H.symm z,hzr⟩
    change (F (H.symm z) : X) = f (H (H.symm z)) at hh
    change (F (H.symm z) : X) = f z
    simpa only [H.apply_symm_apply] using hh
  obtain ⟨x,⟨z,rfl⟩,hxP⟩ := b.aaHD
    he hdim hi aQP dgw.continuousOn cQV cW kL hint rP
      (P i₀) (hP i₀).2 (hP i₀).1 (ahb i₀) (beB i₀) j cLj hjno
  have nZ : (f '' J ∩ S).Nonempty :=
    ⟨j ⟨z,sphere_subset_closedBall z.property⟩,
      ⟨H ⟨z,sphere_subset_closedBall z.property⟩,(H _).property,rfl⟩,hPS i₀ hxP⟩
  obtain ⟨k,A,U,a,b₀,hab,hA,hU,hC,hAJ,hfA,dIb,hAE,hAq,hUC,hAS,hAF,hAI⟩ :=
    aaJR M hJ awT hf hfi hfE aBq aSN nZ
  have haU : a ∈ U := hU.1 (by simp)
  have hbU : b₀ ∈ U := hU.1 (by simp)
  have haC : a ∈ M.pieces k := hC.1 (by simp)
  have hbC : b₀ ∈ M.pieces k := hC.1 (by simp)
  have hUA : U ⊆ A := subset_union_left.trans hA.1
  have hCA : M.pieces k ⊆ A := subset_union_right.trans hA.1
  have ao4 (u : P2) (huU : u ∈ U) (huC : u ∈ M.pieces k) :
      ∃ i : Fin m,∃ c ∈ (P i).boundary ℝ,f u = aQP c := by
    have huS : f u ∈ S := (hAS.symm.subset ⟨u,huC,rfl⟩).2
    have huF : f u ∈ frontier E := (hAF.symm.subset ⟨u,huU,rfl⟩).2
    have huD : f u ∈ frontier D :=
      (b.dX0 he hdim hi (hSR huS)).mp huF
    obtain ⟨c,hc,hcu⟩ := acg.symm.subset ⟨huS,huD⟩
    obtain ⟨i,hci⟩ := mem_iUnion.mp hc
    exact ⟨i,c,hci,hcu.symm⟩
  obtain ⟨i,c,hc,hac⟩ := ao4 a haU haC
  obtain ⟨j,d,hd,hbd⟩ := ao4 b₀ hbU hbC
  have hcd : c ≠ d := by
    intro h
    exact hab (dIb (hUA haU) (hUA hbU) (hac.trans ((congrArg aQP h).trans hbd.symm)))
  refine ⟨k,A,U,a,b₀,hab,hA,hU,hC,hAJ,hfA,dIb,hAE,hAq,hUC,hAS,hAF,hAI,
    i,j,c,d,hc,hd,hcd,hac,hbd,?_⟩
  by_cases hij : i = j
  · left
    refine ⟨hij,?_⟩
    apply Subset.antisymm
    · rintro x ⟨⟨u,hu,rfl⟩,hup⟩
      obtain ⟨v,hv,hvu⟩ := hAS.subset ⟨⟨u,hUA hu,rfl⟩,hPS i hup⟩
      have bW7 := dIb (hCA hv) (hUA hu) hvu
      have f3v := hUC.subset ⟨hu,bW7 ▸ hv⟩
      rcases f3v with ha | hb
      · exact Or.inl (congrArg f ha)
      · exact Or.inr (congrArg f hb)
    · intro x hx
      rcases hx with ha | hb
      · rw [ha]
        exact ⟨⟨a,haU,rfl⟩,c,hc,hac.symm⟩
      · rw [hb]
        exact ⟨⟨b₀,hbU,rfl⟩,d,hij.symm ▸ hd,hbd.symm⟩
  · right
    refine ⟨hij,?_⟩
    exact b.aaFN he hdim hi
      aQP dgw.continuousOn cQV cW kL hint rP
      (P i) (P j) (hP i).2 (hP i).1 (hP j).2 (hP j).1
      (ahb i) (ahb j) (beB i) (beB j) (hdis hij)
      (union_subset (hPS i) (hPS j)) hA (hUC.symm ▸ hU) hfA.continuousOn dIb hAS hAF
      ⟨f a,⟨a,haU,rfl⟩,c,hc,hac.symm⟩
      ⟨f b₀,⟨b₀,hbU,rfl⟩,d,hd,hbd.symm⟩
theorem aiV.aaHr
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
        ((i = j ∧ (f ∘ a.symm) '' U ∩ aQP '' (P i).boundary ℝ = {(f ∘ a.symm) u0,(f ∘ a.symm) u1}) ∨
          (i ≠ j ∧ (f ∘ a.symm) '' U ⊆ interior (p7 ι κ L) ∧
            (f ∘ a.symm) '' U ⊆ closure (p7 ι κ L \ D) ∩ D)) ∧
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
    cVm,C,M,awT,aqe⟩ :=
    b.aaJk he hdim hi s hSR hn Q G
      hDQ hQ hCQ hG hGs hpres hGc hdegree mD hmin K hK p hp hpi hps hpp
  have hcases := b.aaJY he hdim hi hI s hSR hn
    aQP dgw cQV n P acg hP hdis ahb cW kL hint rP beB
    M bmC awT asx hfi hfE aBq cVm hps
  obtain ⟨k,A,U,u0,u1,hu,hA,hU,hC,hAJ,hfA,dIb,hAE,hAq,hUC,hAS,hAF,hAI,
    i,j,c,d,hc,hd,hcd,h0,h1,hcase⟩ := hcases
  have dX1 : ∀ x ∈ S ∩ frontier E,∃ H : OpenPartialHomeomorph X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source,y ∈ frontier E ↔ H y 0 = 0 := by
    intro x hx
    obtain ⟨T,hxT,_,_,hT0,hT,_,hTS,hTE⟩ :=
      mD (Q x) (hGs.symm.subset (mem_image_of_mem Q hx)) univ isOpen_univ (mem_univ _)
    exact ftB Q hQ T hT (hCQ hx) hxT hT0 hTS hTE
  have ciq : ∀ x ∈ S ∩ frontier E,x ∈ (f ∘ a.symm) '' J.space →
      ∃ B : aes e ((f ∘ a.symm) '' J.space) (S ∩ E) x true,
        (∀ z ∈ B.coordinates.source,B.chart.symm z ∈ E ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source,B.chart.symm z ∈ frontier E ↔ (B.coordinates z).1.2 = 0 := by
    intro x hx hxf
    obtain ⟨B,hBE,hBF⟩ := hfbc x hx hxf
    exact B.ftG hBE hBF
  refine ⟨f,hf,f7d,fWu,J,hJ,hJs,bmC,asx,hfi,hfE,aBq,hfbc,ftQ,
    cVm,C,M,awT,aqe,k,A,U,u0,u1,hu,hA,hU,hC,hAJ,hfA,dIb,hAE,hAq,hUC,hAS,hAF,hAI,
    i,j,c,d,hc,hd,hcd,h0,h1,hcase,?_⟩
  intro O hO hAO
  exact b.qSe he hdim hi s hSR dX1
    hA hu hUC hfA dIb (image_subset_iff.mp hAE) hAF hAS
    (image_mono hAJ) ciq hO hAO
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Poincare.Topology.Orientation.ProjectivePlane
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
theorem acko
    {X ι : Type} [Qe X] [T2Space X]
    (O : aqA X)
    {e : ι → Qc X V3} {R W : Set X}
    {C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W Ann Ann C D f₀ f₁)
    (hR : Qd R) (he : j3 e R)
    (hf₀ : e5 e f₀ Ann) (hf₁ : e5 e f₁ Ann)
    (hi₀ : InjOn f₀ Ann) (hi₁ : InjOn f₁ Ann)
    (hR₀ : MapsTo f₀ Ann R) (hR₁ : MapsTo f₁ Ann R)
    (hp₀ : ∀ z ∈ Ann, f₀ z ∈ frontier R ↔ z ∈ frontier Ann)
    (hp₁ : ∀ z ∈ Ann, f₁ z ∈ frontier R ↔ z ∈ frontier Ann)
    (bjM : (C ∩ {z : P2 | depth 8 z = -1}).Nonempty)
    (frh : (C ∩ {z : P2 | depth 8 z = 1}).Nonempty)
    (bKd : (D ∩ {z : P2 | depth 8 z = -1}).Nonempty)
    (dG4 : (D ∩ {z : P2 | depth 8 z = 1}).Nonempty)
    (nZ : Ann ∩ f₀ ⁻¹' (f₁ '' Ann) = C) :
    ∃ (k : Bool → P2 → X) (w : ℝ) (ρ : Bool → ℝ)
      (P : ∀ side, uY e (R \ U.map '' akT (1 / 2))
        (k side ∘ aBM.toRectangle))
      (F : Bool → V2 × ℝ → X),
      (∀ side, e5 e (k side) Rect) ∧
      (∀ side, IsEmbedding (fun z : Rect => k side z)) ∧
      (∀ side, MapsTo (k side) Rect (R \ U.map '' akT (1 / 2))) ∧
      (∀ side, ∀ z ∈ Rect,
        k side z ∈ frontier (R \ U.map '' akT (1 / 2)) ↔ z ∈ frontier Rect) ∧
      (∀ side, k side '' Rect =
        (if side then f₁ '' Ann else f₀ '' Ann) ∩ (R \ U.map '' akT (1 / 2))) ∧
      (∀ side, ∀ z ∈ Rect, k side z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1) ∧
      (∀ side, ∀ t ∈ I, k side (0, t) =
        a2n U (1 / 2) (true, if side then false else true) (0, t)) ∧
      (∀ side, ∀ t ∈ I, k side (1, t) =
        a2n U (1 / 2) (false, if side then true else false) (0, t)) ∧
      Disjoint (k false '' Rect) (k true '' Rect) ∧
      0 < w ∧ (∀ side, 0 < ρ side) ∧ (∀ side, ρ side < 1 / 2) ∧
      (∀ side, w / ρ side ≤ 1) ∧
      (∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
        (P side).map (z, s) = F side (z, (w / ρ side) * s)) ∧
      (∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
        F side (aCo b t, s) =
          aIW U (1 / 2) (ρ side) 0 1 side b (s, t)) ∧
      (∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
        F side (z, s) ∈ U.map '' arn (1 / 2) ↔
          ∃ b : Bool, ∃ t ∈ I, z = aCo b t) ∧
      Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)) ∧
      ∀ side, ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : ↥(R \ U.map '' akT (1 / 2)) → X) ⁻¹'
          ((P side).map '' (Disk ×ˢ Ioo (-v) v))) := by
  classical
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨V, eq6, _, _, _, hVopen⟩ :=
    aht.af0.ackp U hr hr1.le
  obtain ⟨M₀, k₀, hk₀, hki₀, hkQ₀, hkp₀, acks, _, dB8, aJg, iFK, iFL⟩ :=
    aht.af0.acjb
      U V eq6 hR he hf₀ hi₀ hR₀ hp₀ bjM frh
  obtain ⟨M₁, k₁, hk₁, hki₁, hkQ₁, hkp₁, ackv, _, b58, ctT, gdW, rxw⟩ :=
    aht.af0.acjd
      U V eq6 hR he hf₁ hi₁ hR₁ hp₁ bKd dG4
  rw [hVopen] at hkQ₀ hkQ₁ hkp₀ hkp₁ dB8 b58
  let k : Bool → P2 → X := fun side => if side then k₁ else k₀
  have hk : ∀ side, e5 e (k side) Rect := by
    intro side
    cases side <;> assumption
  have hki : ∀ side, IsEmbedding (fun z : Rect => k side z) := by
    intro side
    cases side <;> assumption
  have hkQ : ∀ side, MapsTo (k side) Rect (R \ U.map '' akT (1 / 2)) := by
    intro side
    cases side <;> assumption
  have hkp : ∀ side, ∀ z ∈ Rect,
      k side z ∈ frontier (R \ U.map '' akT (1 / 2)) ↔ z ∈ frontier Rect := by
    intro side
    cases side <;> assumption
  have himage : ∀ side, k side '' Rect =
      (if side then f₁ '' Ann else f₀ '' Ann) ∩ (R \ U.map '' akT (1 / 2)) := by
    intro side
    cases side <;> assumption
  have cW : ∀ side, ∀ z ∈ Rect, k side z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1 := by
    intro side
    cases side <;> assumption
  have hleft : ∀ side, ∀ t ∈ I, k side (0, t) =
      a2n U (1 / 2) (true, if side then false else true) (0, t) := by
    intro side
    cases side <;> assumption
  have hright : ∀ side, ∀ t ∈ I, k side (1, t) =
      a2n U (1 / 2) (false, if side then true else false) (0, t) := by
    intro side
    cases side <;> assumption
  have hkdis : Disjoint (k false '' Rect) (k true '' Rect) := by
    change Disjoint (k₀ '' Rect) (k₁ '' Rect)
    rw [acks, ackv]
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact disjoint_left.mp M₀.ndI hx
      (nZ.subset ⟨M₀.ejW hx, ⟨y, M₁.ejW hy, hxy⟩⟩)
  obtain ⟨A, hA, hAs⟩ := _root_.dO.c4T
    (L := 8) (d := 1) (by norm_num) (by norm_num)
  let : CompactSpace A.space := isCompact_iff_compactSpace.mp (A.adC hA)
  have hsource : ∀ side : Bool, A.space = if side then Ann else Ann := by
    intro side
    simpa using hAs
  have hf : ∀ side : Bool, e5 e (if side then f₁ else f₀) A.space := by
    intro side
    rw [hAs]
    cases side <;> assumption
  have hinj (side : Bool) : InjOn (if side then f₁ else f₀) A.space := by
    rw [hAs]
    cases side <;> assumption
  have hemb (side : Bool) : IsEmbedding (fun z : A.space => (if side then f₁ else f₀) z) :=
    ((hf side).continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy => Subtype.ext (hinj side x.property y.property hxy))).isEmbedding
  have kZ : ∀ side : Bool, ∀ z ∈ A.space,
      (if side then f₁ else f₀) z ∈ frontier R ↔ z ∈ frontier A.space := by
    intro side
    rw [hAs]
    cases side <;> assumption
  obtain ⟨w, ρ, P, F, hw, hρ, hρr, hwρ, hmark, amI, ahi, hdis, hopen⟩ :=
    ackw O hR he U
      (fun _ => A) (fun _ => hA) hsource hf hemb kZ hr hr1 k
      hk hki hkQ hkp himage hleft hright hkdis
  exact ⟨k, w, ρ, P, F, hk, hki, hkQ, hkp, himage, cW, hleft, hright, hkdis,
    hw, hρ, hρr, hwρ, hmark, amI, ahi, hdis, hopen⟩
end PoincareMT.aY.dO.Annuli.aqN
end
