/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Find
import PoincareCore.Part459
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => IsCompact
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => MeasurableSpace
local notation:max "Qf" => LinearIndependent
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => IsManifold
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qa M] [CompactSpace M] [T2Space M]
  [Qd (Qc ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem ovr
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 agM : ℝ → P.charts.Point)
    (axj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (aTx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM)
    (hp0 : Function.Periodic ad9 c9)
    (hp1 : Function.Periodic agM c9)
    (a5p : aKM P ad9 time) (bku : aKM P agM time)
    (A0 : agw (P.flow.metric time) ad9 agM)
    {delta : ℝ} (hdelta : 0 < delta) (cQ : delta < auxiliary) :
    let c0 := anB Q (Q.circle.quotient 0) ∘ ad9
    let c1 := anB Q (Q.circle.quotient delta) ∘ agM
    ∃ r : ℝ, 0 < r ∧ ∃ aie ajd : aZI,
      ∃ A : agw (Q.flow.metric time) (c0 ∘ aie.map) (c1 ∘ ajd.map),
        ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) 1 A.map
          {p : aW | p 1 ∈ Icc (0 : ℝ) 1} ∧
        ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) ∞ A.map aHP ∧
        ContDiff ℝ 1 aie.map ∧ ContDiff ℝ 1 ajd.map ∧
        A.area = aMt (Q.flow.metric time) c0 c1 ∧
        (∀ᵐ p ∂volume.restrict pJ,
          r * xZ (Q.flow.metric time) A.map p 0 0 =
            r⁻¹ * xZ (Q.flow.metric time) A.map p 1 1 ∧
          xZ (Q.flow.metric time) A.map p 0 1 = 0) ∧
        (∃ c : ℝ, c ≠ 0 ∧ Q.circle.quotient c = Q.circle.quotient delta ∧
          ∀ p, p 1 ∈ Icc (0 : ℝ) 1 → (A.map p).2 = Q.circle.quotient (c * p 1)) ∧
        ∀ p ∈ pJ,
          0 < cHF (Q.flow.metric time) A.map p 0 0 ∧
          0 < cHF (Q.flow.metric time) A.map p 1 1 ∧
          Function.Injective
            (mfderivWithin (𝓡 2) (𝓡 ((n + 1) + 1)) A.map pJ p) := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  let c0 := anB Q (Q.circle.quotient 0) ∘ ad9
  let c1 := anB Q (Q.circle.quotient delta) ∘ agM
  obtain ⟨r, hr, aie, ajd, A, hAc, hAi, hs0, hs1, ai4, aD2⟩ :=
    ugR P Q time ad9 agM axj aTx
      hp0 hp1 a5p bku A0 hdelta cQ
  have hc0 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 ((n + 1) + 1)) 1 c0 :=
    ((csI Q (Q.circle.quotient 0)).of_le (by simp)).comp
      (axj.of_le (by norm_num))
  have hc1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 ((n + 1) + 1)) 1 c1 :=
    ((csI Q (Q.circle.quotient delta)).of_le (by simp)).comp
      (aTx.of_le (by norm_num))
  have fH6 : Function.Periodic c0 c9 :=
    fun x => congrArg (anB Q (Q.circle.quotient 0)) (hp0 x)
  have k7Q : Function.Periodic c1 c9 :=
    fun x => congrArg (anB Q (Q.circle.quotient delta)) (hp1 x)
  have hmin : A.area = aMt (Q.flow.metric time)
      (c0 ∘ aie.map) (c1 ∘ ajd.map) := by
    rw [juN hc0 fH6 hc1 k7Q aie ajd]
    exact ai4
  obtain ⟨c, hc, hcq, zW⟩ := uhr Q time A hr hmin
    aD2 hAc.continuousOn hAi (fun _ => rfl) hdelta cQ (fun _ => rfl)
  have hsub : ay3 ⊆ aHP :=
    fun _ hp => hp 1 (mem_univ _)
  have afm : pJ ⊆ {p : aW | p 1 ∈ Icc (0 : ℝ) 1} :=
    fun _ hp => ⟨hp.2.2.1, hp.2.2.2⟩
  exact ⟨r, hr, aie, ajd, A, hAc, hAi, hs0, hs1, ai4, aD2,
    ⟨c, hc, hcq, zW⟩, uhs Q time A hr
      (hAc.mono afm) (hAi.mono hsub) aD2 hc (fun p hp => zW p (afm hp))⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uEQ
    {alpha beta : ℝ → d6} (ha : ContDiff ℝ ∞ alpha)
    (hb : ContDiff ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (bfC : ∀ t ∈ Ioo 0 A, deriv alpha t ≠ 0)
    (bi5 : ∀ t ∈ Ioo 0 B, deriv beta t ≠ 0)
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (bAl : Qf ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    (bAk : Qf ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (cW : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U) (hcompact : Qb (closure U)) :
    ∃ R : bLO (closure U),
      ∃ v0 v1 : Euler.ali R.coordinates R.basis,
        v0.1 = alpha 0 ∧ v1.1 = alpha A := by
  have hinter : alpha '' Icc 0 A ∩ beta '' Icc 0 B ⊆ {alpha 0, alpha A} := by
    rintro p ⟨⟨s, hs, hsp⟩, ⟨t, ht, htp⟩⟩
    rcases nZ s hs t ht (hsp.trans htp.symm) with h | h
    · exact Or.inl (hsp.symm.trans (congrArg alpha h.1))
    · exact Or.inr (hsp.symm.trans (congrArg alpha h.1))
  obtain ⟨m, face, C, b, hC, hCi, hsource, o7, fq, afW,
      axW, hcover, v0, v1, hv0, hv1⟩ :=
    oEp ha hb hA hB hai hbi bfC bi5
      hinter hbase j6 bAl bAk hU hV hUV cW hfV hcompact
  exact ⟨⟨m, face, C, b, hC, hCi, hsource, o7, fq,
    afW, axW, hcover⟩, v0, v1, hv0, hv1⟩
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
theorem uMO
    {I : Type*} [Finite I] (face : I → auq d6)
    (F : I → Qg d6 d6)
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
    {g : RiemannianMetric 2 d6} (D : aO g)
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T : ℝ}
    (hT : 0 < T) (j6 : gamma 0 = gamma T) (hginj : InjOn gamma (Ico 0 T))
    (ow : g.og gamma (Icc 0 T))
    (hunit : ∀ p ∈ Icc 0 T, g.inner (gamma p) (deriv gamma p) (deriv gamma p) = 1)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    (hcover : (⋃ i, (face i).carrier) = closure U) :
    2 * Real.pi * ((Nat.card (Euler.ali F b) : ℝ) -
        Nat.card (aSA face) + Nat.card I) - Real.pi ≤
      ∫ x in closure U, D.aF x / 2 ∂g.e6 := by
  classical
  let _ := Fintype.ofFinite I
  let Q (i : I) := g.fbu (awf (F i) (b i))
    (ce0 (F i) (b i) (hFi i))
    (cyV (F i) (b i) (hF i))
  have htrace : frontier (⋃ i, (face i).carrier) = gamma '' Icc 0 T := by
    rw [hcover, (caC hU hV hdisj (hfU.trans hfV.symm)).2, hfU]
  have himage (i : I) (k : Fin 3) :
      (fun t : ℝ => F i (AffineMap.lineMap (b i (k + 1)) (b i ((k + 1) + 1)) t)) ''
        Icc (0 : ℝ) 1 = ((face i).boundary k).map '' Icc (0 : ℝ) 1 := by
    rw [go5, fq, image_comp]
    congr 1
    unfold affineSegment
    apply image_congr
    intro t _
    simp only [adz, AffineMap.lineMap_apply_module]
    module
  have aqn : (∑ p : I × Fin 3, if ∀ q : I × Fin 3,
      au9 face q.1 q.2 = au9 face p.1 p.2 → q = p then
        a31 D (F p.1) (b p.1) (Q p.1)
          (p.2 + 1) ((p.2 + 1) + 1) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hp
    · apply uMP D (F p.1) (b p.1)
        (hF p.1) (hFi p.1) (hsource p.1) (Q p.1)
        (by have h (k : Fin 3) : k + 1 ≠ (k + 1) + 1 := by fin_cases k <;> decide
            exact h p.2) hg ow j6 hginj hunit
      rw [himage, ← htrace]
      exact gvt face F b hsource fq hinter p hp
    · rfl
  have l7 (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) T) : deriv gamma p ≠ 0 := by
    intro hz
    have hu := hunit p (Ioo_subset_Icc_self hp)
    simp only [hz, map_zero] at hu
    norm_num at hu
  simpa only [aqn, add_zero] using
    uMQ face F b hF hFi hsource
      o7 fq hinj hinter cW D Q hg hT j6 hginj l7 hU hV hdisj hfU hfV hcover
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle Matrix
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem jxM
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → Qg d6 d6)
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
    {alpha beta : ℝ → d6} (ha : ContDiff ℝ ∞ alpha)
    (hb : ContDiff ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0) (bfC : deriv alpha 0 ≠ 0)
    (horth : g.inner (alpha 0) (deriv alpha 0) (deriv beta 0) = 0)
    {W U V : Set d6} (hW : Qb W) (hpW : alpha 0 ∉ W)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B ∪ W)
    (hfV : frontier V = frontier U)
    (hnorm : ‖alpha 0‖ = 1) (as2 : 0 < inner ℝ (alpha 0) (deriv beta 0))
    (hsub : closure U ⊆ ap4)
    (hcover : (⋃ i, (face i).carrier) = closure U)
    (q : Euler.ali F b) (hq : q.1 = alpha 0) :
    avo g F b q.1 = Real.pi / 2 := by
  have bi5 : deriv beta 0 ≠ 0 := by
    intro h
    simp only [h, inner_zero_right, lt_self_iff_false] at as2
  have hind : Qf ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6) := by
    rw [linearIndependent_fin2]
    refine ⟨bi5, ?_⟩
    intro a heq
    change a • deriv beta 0 = deriv alpha 0 at heq
    have hbb := g.pos (alpha 0) (deriv beta 0) bi5
    have hp := horth
    rw [← heq, map_smul, smul_apply, smul_eq_mul] at hp
    have ha0 : a = 0 := (mul_eq_zero.mp hp).resolve_right hbb.ne'
    apply bfC
    simpa only [ha0, zero_smul] using heq.symm
  obtain ⟨phi, L, hd, hzero, hu, hv, wD⟩ :=
    uEg ha hb hA hB hai hbi hbase hind
      hW hpW hU hV hdisj hfU hfV hnorm as2 hsub
  have hf := lc2 face F b hF hFi hsource o7
    fq hinj hinter cW g q L (hq.symm ▸ hd) (hq.symm ▸ hzero) true
      (by simpa only [hq, hcover, if_true] using wD)
  simp only [if_true, hu, hv, hq] at hf
  rw [hq] at hf
  rw [hq]
  apply hf.trans
  simp only [RiemannianMetric.agT, map_smul, smul_apply, smul_eq_mul,
    horth, mul_zero, Real.arccos_zero]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
namespace bLO
theorem bH3 {K : Set d6}
    (R : bLO K) (i : Fin R.count) (k : Fin 3) :
    InjOn ((R.face i).boundary k).map (Icc (0 : ℝ) 1) :=
  jw2 R.face R.coordinates R.basis
    R.source R.boundary i k
end bLO
theorem oGH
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
    (bAl : Qf ℝ
      (![deriv (gamma false) 0, deriv sigma 0] : Fin 2 → d6))
    (bAk : Qf ℝ
      (![-deriv (gamma true) (T true), -deriv sigma S] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U) (hcompact : Qb (closure U))
    (acX : ∀ e, ∀ t ∈ Ioo (0 : ℝ) (T e), ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma e t + z • ajJ (deriv (gamma e) t) ∈ U) :
    ∃ R : bLO (closure U),
      ∃ v0 vj v1 : Euler.ali R.coordinates R.basis,
        v0.1 = gamma false 0 ∧ vj.1 = gamma false (T false) ∧ v1.1 = gamma true (T true) ∧
        ∀ g : RiemannianMetric 2 d6,
          avo g R.coordinates R.basis vj.1 = Real.pi := by
  obtain ⟨C, b, ⟨D⟩⟩ := uKY gamma sigma T hg hs hT hS oM
    hinj hsi hstart j6 hjoin hreg aks hab has hbs l7 bFv bAl bAk
    hU hV hUV cW hfV acX
  obtain ⟨R, v0, vj, v1, hv0, hvj, hv1⟩ := D.d7h hU hcompact cW
  have hpK : gamma false (T false) ∉ sigma '' Icc 0 S := by
    rintro ⟨y, hy, he⟩
    exact (hT false).ne' (has (T false) ⟨(hT false).le, le_rfl⟩ y hy he.symm).1
  refine ⟨R, v0, vj, v1, hv0, hvj, hv1, ?_⟩
  intro g
  exact oGA R.face R.coordinates R.basis
    R.smooth R.yF R.source R.carrier R.boundary R.bH3
    R.intersections R.bmb g vj (hg false) (hg true)
    (hT false) (hT true) oM (hinj false) (hinj true) hjoin hreg aks
    (isCompact_Icc.image hs.continuous) hpK hU hV hUV cW hfV R.cover hvj
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace bY.aMS bY.aTa
  oz.cbE oz.dDq
theorem wbP
    (P : aXn.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∀ kappa : ℝ, 0 < kappa →
          ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
            ∀ {M : Type u} [Qa M]
              [Qd (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
              [Qe M] [BorelSpace M] [T2Space M] [T3Space M]
              [SecondCountableTopology M] [ConnectedSpace M]
              (K : oz 3 M) (p : M),
              aBl K.flow kappa → Qb (univ : Set M) →
              aRm K →
              D < Real.sqrt ((K.flow.connection 0).aF p) *
                au4 (K.flow.metric 0) univ →
              (∃ N : amh K 0 epsilon, N.center = p) ∨
              cbF K epsilon C p := by
  classical
  obtain ⟨cHi, hL, cQ, abE⟩ :=
    wbL P
  obtain ⟨b1j, hN, _, eSo⟩ := wbI P
  refine ⟨min cHi b1j, lt_min hL hN,
    (min_le_left _ _).trans cQ, ?_⟩
  intro epsilon hepsilon hε kappa aaS
  obtain ⟨C₀, hC₀, amp⟩ :=
    eSo epsilon hepsilon (hε.trans (min_le_right _ _))
  obtain ⟨C, hC, inH⟩ := abE kappa aaS C₀ hC₀
  suffices h : ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        [Qe M] [BorelSpace M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [ConnectedSpace M]
        (K : oz 3 M) (p : M),
        aBl K.flow kappa → Qb (univ : Set M) →
        aRm K →
        D < Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) univ →
        (∃ N : amh K 0 epsilon, N.center = p) ∨
        cbF K epsilon C p by
    obtain ⟨D, hD, h⟩ := h
    exact ⟨C, D, hC, hD, h⟩
  by_contra hbad
  obtain ⟨S, _, hno, hdiam, ach, hcap⟩ :=
    wbO P aaS hbad
  obtain ⟨G, _, lEc, lEd, dDs, cSu⟩ :=
    inH epsilon hepsilon (hε.trans (min_le_left _ _)) S hno hdiam ach hcap
  let L : oz 3 (ULift.{u} G.limit.carrier.carrier) := G.limit.flow.ulift
  have lEe : ¬ Qb (univ : Set (ULift.{u} G.limit.carrier.carrier)) := by
    intro hcompact
    apply lEc
    simpa only [image_univ, EquivLike.range_eq_univ] using
      hcompact.image (Homeomorph.ulift : ULift.{u} G.limit.carrier.carrier ≃ₜ
        G.limit.carrier.carrier).continuous
  have inI : aRm L :=
    G.limit.flow.lEf lEd
  rcases amp L lEe inI (ULift.up G.limit.base) with ⟨N, hN⟩ | hA
  · exact dDs ⟨G.limit.flow.inJ N, by simp [hN]⟩
  · exact cSu hA.of_ulift
theorem wbH
    (P : aXn.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
          ∀ {M : Type u} [Qa M]
            [Qd (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
            [Qe M] [BorelSpace M] [T2Space M] [T3Space M]
            [SecondCountableTopology M] [ConnectedSpace M]
            (K : oz 3 M),
            ¬ aWx K → Qb (univ : Set M) →
            aRm K →
            (∀ x : M, au4 (K.flow.metric 0) univ <
              D * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ)) ∨
            (∀ p : M,
              (∃ N : amh K 0 epsilon, N.center = p) ∨
              cbF K epsilon C p) := by
  classical
  obtain ⟨l8, hε₀, cQ, eSo⟩ :=
    wbP P
  obtain ⟨kappa, aaS, hnc⟩ := P.boU
  refine ⟨l8, hε₀, cQ, ?_⟩
  intro epsilon hepsilon hε
  obtain ⟨C, D, hC, hD, abo⟩ := eSo epsilon hepsilon hε kappa aaS
  obtain ⟨B, hB, hbound⟩ := wbQ P hD.le
  refine ⟨C, B, hC, hB, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K aLq hcompact hno
  by_cases fj8 : ∃ p : M,
      Real.sqrt ((K.flow.connection 0).aF p) *
        au4 (K.flow.metric 0) univ ≤ D
  · obtain ⟨p, hp⟩ := fj8
    exact Or.inl (hbound K p aLq hcompact hp)
  · exact Or.inr (fun p => abo K p (hnc K aLq) hcompact hno
      (lt_of_not_ge (fun hp => fj8 ⟨p, hp⟩)))
end PoincareMT.a0P
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qa M]
  [Qd (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qe M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
theorem pd3
    (P : aJL.{u})
    (K : oz 3 M) (hcompact : Qb (univ : Set M)) :
    aRm K := by
  let : CompactSpace M := ⟨hcompact⟩
  exact K.pcU 0
    (K.gC7 P.dDf hcompact 0 le_rfl)
theorem jKN
    (P : aJL.{u})
    (K : oz 3 M) (hcompact : Qb (univ : Set M))
    (aLq : ¬ aWx K) :
    Nonempty (aDp .bFK (univ : Set M)) ∨
      Nonempty (aDp .boG (univ : Set M)) := by
  obtain ⟨kind, ⟨model⟩⟩ := wds P K hcompact aLq
    (pd3 P K hcompact)
  let : CompactSpace M := ⟨hcompact⟩
  cases kind with
  | bFK => exact Or.inl ⟨model⟩
  | boG => exact Or.inr ⟨model⟩
  | cmQ =>
      exact (model.pdC
        (K.flow.metric 0) (K.flow.connection 0) (K.complete 0 le_rfl)
        (K.gC7 P.dDf hcompact 0 le_rfl)
        rfl).elim
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
theorem pdr :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qd (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        [Qe M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ H : avV g, H.epsilon ≤ atS →
        ∀ A ∈ H.caps, ∃ T : aaz g A.epsilon,
          A.boW H T ∧
          ∀ x ∈ H.X ∩ frontier (A.carrier ∪ (T.aeA : Set M)),
            ¬ ∃ N ∈ H.vP, N.center = x := by
  obtain ⟨aLZ, h₁, cQ, dwZ⟩ :=
    nJ.pei.{u}
  obtain ⟨a9d, h₂, _, afW⟩ :=
    nJ.gC9.{u}
  obtain ⟨btK, h₃, _, bLA⟩ :=
    nJ.pej.{u}
  refine ⟨min aLZ (min a9d btK), lt_min h₁ (lt_min h₂ h₃),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g H hε A hA
  obtain ⟨T, hT, hmax⟩ := dwZ H (hε.trans (min_le_left _ _)) A hA
  refine ⟨T, hT, ?_⟩
  rintro x hx ⟨N, hN, hcenter⟩
  obtain ⟨b, hb, hnext, mo⟩ := afW A
    ((H.aPS A hA).trans_le
      (hε.trans ((min_le_right _ _).trans (min_le_left _ _))))
    T hT.bJc hT.nonnegative hT.bPP hT.dpc x hx.2
  have hout : x ∉ A.carrier ∪ (T.aeA : Set M) :=
    ((A.rO.union T.aeA.isOpen).frontier_eq ▸ hx.2).2
  have hNX : N.center ∈ H.X \ A.carrier := by
    rw [hcenter]
    exact ⟨hx.1, fun h => hout (Or.inl h)⟩
  obtain ⟨S, hext, hS, hnew⟩ := bLA H
    (hε.trans ((min_le_right _ _).trans (min_le_right _ _))) A hA T hT N hN hNX
    b hb hnext (hcenter.symm ▸ mo)
    (by rw [hcenter]; exact fun h => hout (Or.inr h))
  exact hnext ((hmax S hS hext).1 hnew)
end PoincareMT.a0P
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv
set_option maxHeartbeats 2400000 in
theorem vk5
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E) (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 → ∀ (A1 : ℝ) (hA1 : 0 < A1) (phi : ℕ → ℕ)
          (G : asG
            (fun k => H.apK T A1 (phi k))
            (fun k => H.aAk T A1 hA1 (phi k))),
          letI := G.f9.topologicalSpace
          letI := G.f9.chartedSpace
          letI := G.f9.isManifold
          ∀ (D₀ : aO G.adP) (q : G.f9.carrier),
            let a := (D₀.aF q)⁻¹
            ∃ D : bL7 H T A1 hA1 phi G q a,
              (∃ K : ℝ, 0 < K ∧ ∀ k t, t ∈ Icc (-(a / 8)) 0 →
                ∀ x : ak9 (D.b9 k),
                  ((D.bhu k).connection t).iQ x ≤ K) ∧
              ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ k t, t ∈ Icc (-(a / 8)) 0 →
                ∀ x ∈ D.domain,
                  ((D.bhu k).connection t).aah m
                    (D.parametrization k x) ≤ B := by
  obtain ⟨c9i, aNG, vk6, z4⟩ :=
    vk7 P
  obtain ⟨bPd, am1, _, K, hK, hbounds⟩ :=
    vha P.bfE
  refine ⟨min c9i bPd, lt_min aNG am1,
    (min_le_left _ _).trans vk6, ?_⟩
  intro epsilon C A E H T hepsilon A1 hA1 phi G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀ q
  let a := (D₀.aF q)⁻¹
  obtain ⟨D⟩ := z4 H T (hepsilon.trans (min_le_left _ _)) A1 hA1 phi G D₀ q
  have ha : 0 < a := D.iO
  obtain ⟨B, hB, hsource⟩ := hbounds epsilon (D.b9 0).epsilon_pos
    (hepsilon.trans (min_le_right _ _))
  have hbound (k : ℕ) := hsource (E (D.bfP k + H.shift)).flow
    (E (D.bfP k + H.shift)).time (D.b9 k) (D.raw k)
    ((E (D.bfP k + H.shift)).flow.scalar
      ⟨(E (D.bfP k + H.shift)).time, (E (D.bfP k + H.shift)).basepoint⟩)
    (H.aez (D.bfP k)) (a / 2) (half_pos ha) (D.lpT k)
    (a / 8) (by linarith) (D.fOY k)
  refine ⟨D, ⟨K / (a / 2), div_pos hK (half_pos ha), ?_⟩, ?_⟩
  · intro k t ht x
    exact (hbound k).1 t ht x
  · intro m
    refine ⟨(Real.sqrt (a / 2))⁻¹ ^ (m + 2) * B m, ?_, ?_⟩
    · exact mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (half_pos ha))) _) (hB m)
    intro k t ht x hx
    apply (hbound k).2 m t ht (D.parametrization k x)
    have hpoint : (D.parametrization k x).val = (D.af8 k ⟨x, hx⟩).val.val := by
      rw [show D.parametrization k x = D.fOZ k ⟨x, hx⟩ from
        D.oUd k ⟨x, hx⟩]
      rfl
    rw [hpoint]
    exact D.oUe k ⟨x, hx⟩
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nF
theorem aqf.dBY
    {epsilon C A D₀ D : ℝ}
    {E : amR.{u} epsilon C A D₀ D}
    {S : a70 E} (T : aqf S) :
    (T.list.node 0).2.epsilon = epsilon ∧
      (T.list.node 0).2.carrier ⊆ T.aeb := by
  have hlen : 0 < T.list.nodes.length := List.length_pos_iff.mpr T.list.nonempty
  have hzero : (0 : ℤ) ∈ T.list.active := by
    change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    constructor <;> omega
  refine ⟨T.list.cgy hzero, ?_⟩
  intro x hx
  change x ∈ T.iG.carrier
  rw [T.aCZ]
  have aaD : (0 : ℤ) ∈ T.chain.shape.active := by
    rw [T.fOP]
    exact hzero
  change x ∈ ⋃ i : {i // i ∈ T.chain.shape.active}, (T.chain.b9 i.1).carrier
  refine mem_iUnion.mpr ⟨⟨0, aaD⟩, ?_⟩
  simpa only [T.ePW, T.list.etE] using hx
namespace adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem vmr (H : adv E)
    (T : ∀ k, aqf (H.segment k))
    (cQ : epsilon ≤ (1 / 1000 : ℝ)) {aBE : ℝ}
    (dRC : (7 / 4 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹ ≤ aBE) (k : ℕ) :
    ((T k).list.node 0).2.carrier ⊆ (Subtype.val : (T k).aeb →
      ((E (k + H.shift)).flow.slice (E (k + H.shift)).time).carrier) ''
        (H.aJJ T aBE k : Set (T k).aeb) := by
  let N := ((T k).list.node 0).2
  obtain ⟨hepsilon, hNT⟩ := (T k).dBY
  have hcenter := (T k).dnR.2.2
  intro x hx
  refine ⟨⟨x, hNT hx⟩, ?_, rfl⟩
  have hdist := H.vkc T k cQ N hepsilon hcenter hNT hx
  change (H.aAj T k).edist (H.aGj T k) ⟨x, hNT hx⟩ < ENNReal.ofReal aBE
  apply hdist.trans_le
  apply ENNReal.ofReal_le_ofReal
  apply le_trans ?_ dRC
  have hε : 0 < epsilon := hepsilon ▸ N.epsilon_pos
  have hB : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  nlinarith only [mul_pos (inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 4) hB))
    (inv_pos.mpr hε)]
set_option maxHeartbeats 2400000 in
theorem oUC :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E), epsilon ≤ l8 →
        ∀ (W : baH H)
          (G : asG
            (fun k => H.apK W.iG W.radius (W.ac2 k))
            (fun k => H.aAk W.iG W.radius W.radius_pos (W.ac2 k))),
          let i := fun k => W.ac2 (G.subsequence k)
          ∃ j : ℕ, ∀ᶠ k in atTop, j ≤ k ∧
            let N := ((W.iG (i k)).list.node 0).2
            ∀ x ∈ N.carrier, |(N.dD x).2| ≤ 3 * N.epsilon⁻¹ / 4 →
              x ∈ (fun y => (G.embedding k y).val.val) '' G.exhaustion j := by
  obtain ⟨l8, hpos, cQ, aao⟩ :=
    oT6.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H hepsilon W G
  let i := fun k => W.ac2 (G.subsequence k)
  dsimp only
  have aYS : 0 < epsilon :=
    (H.segment 0).byi ▸ (H.segment 0).cover.epsilon_pos
  have hCpos : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hdelta : 0 < (4 * max C 2)⁻¹ * epsilon⁻¹ / 32 := by positivity
  have abo : (7 / 4 : ℝ) * (4 * max C 2)⁻¹ * epsilon⁻¹ ≤ W.radius :=
    aao (E := E) H hepsilon W
  obtain ⟨j, aR7⟩ :=
    G.gxK ((4 * max C 2)⁻¹ * epsilon⁻¹ / 32) hdelta
  refine ⟨j, ?_⟩
  filter_upwards [aR7] with k hk
  let N := ((W.iG (i k)).list.node 0).2
  obtain ⟨b1r, _⟩ := (W.iG (i k)).dBY
  have hcenter := (W.iG (i k)).dnR.2.2
  have aFj := H.vmr W.iG
    (hepsilon.trans cQ) abo (i k)
  refine ⟨hk.1, ?_⟩
  intro x hx ju
  obtain ⟨y, hy, hxy⟩ := aFj hx
  have l7 := H.vmc W.iG W.radius
    W.radius_pos (i k) N b1r hcenter aFj ⟨y, hy⟩
    (by simpa only [hxy] using hx) (by simpa only [hxy] using ju)
  obtain ⟨q, hq, hqz⟩ := hk.2 l7
  refine ⟨q, hq, ?_⟩
  exact (congrArg (fun z : H.aJJ W.iG W.radius (i k) => z.val.val)
    hqz).trans hxy
end adv
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open PoincareMT.ip1
universe u
namespace PoincareMT
theorem x9N : eyc.{u} := by
  refine {
    dpJ := gAR
    pUX := ?_
  }
  intro M _ _ _ _ _ _ a b ha hab F oC
  exact pnR ha hab F oC
theorem lJB :
    l6I.{u} :=
  x9B x9N
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem gGJ
    {M : Type*} [Qa M] [Qd V M]
    [Qh (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g) (f : V → M)
    {U : Set V} (hU : IsOpen U) {p : V} (hp : p ∈ U)
    (hf : ∀ z ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f z)
    (hi : ∀ z ∈ U, (mfderiv (𝓡 3) (𝓡 3) f z).IsInvertible) :
    ∃ (g' : RiemannianMetric 3 V) (D' : aO g'),
      (∀ᶠ z in 𝓝 p, g'.jd z = g.c7 f z) ∧
      D'.aah 1 p = D.aah 1 (f p) := by
  obtain ⟨g', D', W, hWo, hpW, hWU, hcoeff⟩ :=
    RiemannianMetric.aIZ hU hp (g.c7 f)
      (fun z hz => (g.aii (hf z hz)).contDiffWithinAt)
      (fun z _ v w => g.symm (f z) _ _)
      (fun z hz v hv => by
        apply g.pos (f z)
        intro heq
        apply hv
        apply (hi z hz).injective
        exact heq.trans (map_zero (mfderiv (𝓡 3) (𝓡 3) f z)).symm)
  have d7 (z : V) (hz : z ∈ W) (u v : V) :
      g'.inner z u v = g.inner (f z)
        (mfderiv (𝓡 3) (𝓡 3) f z u) (mfderiv (𝓡 3) (𝓡 3) f z v) :=
    congrArg (fun A : V →L[ℝ] V →L[ℝ] ℝ => A u v) (hcoeff z hz)
  refine ⟨g', D', Filter.mem_of_superset (hWo.mem_nhds hpW) hcoeff, ?_⟩
  exact D'.ckG D hWo
    (fun z hz => (hf z (hWU hz)).contMDiffWithinAt)
    (fun z hz => hi z (hWU hz)) d7 1 hpW
namespace aiF
theorem xaH {J : Set ℝ}
    (F : bY 3 cZ J)
    {C : l5} {a Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI (aNe F) C a Q I U)
    (hU : IsOpen U) (hzero : (0 : ℝ) ∈ I) (htime : a + 0 / Q ∈ J)
    (q : C.carrier) {p : V}
    (hp : p ∈ (extChartAt (𝓡 3) q).target)
    (hpU : (extChartAt (𝓡 3) q).symm p ∈ U) :
    let f : C.carrier → cZ := fun z => (e.forward 0 hzero z).val
    let y := f ((extChartAt (𝓡 3) q).symm p)
    ∃ (g : RiemannianMetric 3 V) (D : aO g),
      (∀ᶠ z in 𝓝 p, ∀ i j : Fin 3,
        g.jd z (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j) =
            bGk F C a Q f q i j (0, z)) ∧
      D.aah 1 p =
        (M13.aol (F.connection a) Q e.iO).aah 1 y := by
  let c := extChartAt (𝓡 3) q
  let f : C.carrier → cZ := fun z => (e.forward 0 hzero z).val
  let phi := dqj F e hU 0 hzero htime
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) hU
  have hf (z : V) (hz : z ∈ W) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (c.symm z) :=
    phi.contMDiffOn_toFun.contMDiffAt (hU.mem_nhds hz.2)
  have hc (z : V) (hz : z ∈ W) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hz.1)
  have hi (z : V) (hz : z ∈ W) :
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) z).IsInvertible := by
    have hfi : (mfderiv (𝓡 3) (𝓡 3) f (c.symm z)).IsInvertible :=
      let hlocal : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (c.symm z) :=
        ⟨phi, hz.2, fun _ _ => rfl⟩
      ⟨hlocal.mfderivToContinuousLinearEquiv (by simp), rfl⟩
    have hci : (mfderiv (𝓡 3) (𝓡 3) c.symm z).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hz.1
    rw [mfderiv_comp z ((hf z hz).mdifferentiableAt (by simp))
      ((hc z hz).mdifferentiableAt (by simp))]
    exact hfi.comp hci
  obtain ⟨g, D, hcoeff, hnorm⟩ := gGJ
    (M13.ado (F.metric a) Q e.iO)
    (M13.aol (F.connection a) Q e.iO)
    (f ∘ c.symm) hW ⟨hp, hpU⟩ (fun z hz => (hf z hz).comp z (hc z hz)) hi
  refine ⟨g, D, ?_, hnorm⟩
  filter_upwards [hcoeff, hW.mem_nhds ⟨hp, hpU⟩] with z hz hzW i j
  have heq := congrArg (fun B : V →L[ℝ] V →L[ℝ] ℝ =>
    B (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) hz
  have nT := ewH F C a Q f q i j
    (0, z) hzW.1 (hf z hzW)
  simp only [zero_div, add_zero] at nT
  exact heq.trans nT.symm
end aiF
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
theorem xeh
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    {kappa : ℝ} (A : bPZ L.limit kappa)
    {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ k, ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k)) ≤ D)
    {s : ℝ} (hs : 0 < s) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ᶠ k in atTop,
      let Q := (afJ P E t x ht hR).scale (L.subsequence k)
      let g := E.flow.metric (t (L.subsequence k))
      let Dk := E.flow.connection (t (L.subsequence k))
      ∀ y ∈ g.ball 0 (s / Real.sqrt Q),
        m * Q ≤ Dk.aF y ∧ Dk.aF y ≤ M * Q ∧
        aje g Dk y ≤ M * (Q * Real.sqrt Q) ∧
        |Dk.laplacian Dk.aF y + 2 * Dk.z6 y| ≤ M * Q ^ 2 := by
  obtain ⟨m, M, hm, hM, hbound⟩ :=
    xei P E t x ht hR L A
      (show 0 < D + s + 1 by positivity)
  refine ⟨m, M, hm, hM, ?_⟩
  filter_upwards [hbound] with k hk
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (afJ P E t x ht hR).aez (L.subsequence k)
  let g := E.flow.metric (t (L.subsequence k))
  let G : RiemannianMetric 3 cZ := M13.ado g Q hQ
  let z := x (L.subsequence k)
  have hroot : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have htip : G.edist z 0 ≤ ENNReal.ofReal D := by
    have heq := M13.b0d g G
      (Diffeomorph.refl (𝓡 3) cZ ∞) Q hQ
      (M13.aNS g Q hQ) 0 z
    change G.edist 0 z = ENNReal.ofReal (Real.sqrt Q) * g.edist 0 z at heq
    have hnorm : (g.edist 0 z).toReal * Real.sqrt Q ≤ D := by
      simpa only [g, z, Q, cCa] using hd (L.subsequence k)
    have hcomm : G.edist z 0 = G.edist 0 z :=
      @edist_comm cZ G.toEMetricSpace.toPseudoEMetricSpace z 0
    rw [hcomm, heq,
      ← ENNReal.ofReal_toReal (g.edist_ne_top 0 z),
      ← ENNReal.ofReal_mul hroot.le, mul_comm]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hball := M13.homothety_ball_image g G
    (Diffeomorph.refl (𝓡 3) cZ ∞) Q hQ
    (M13.aNS g Q hQ) 0 (s / Real.sqrt Q)
  change id '' g.ball 0 (s / Real.sqrt Q) =
    G.ball 0 (Real.sqrt Q * (s / Real.sqrt Q)) at hball
  rw [image_id, mul_div_cancel₀ s hroot.ne'] at hball
  dsimp only
  intro y hy
  have hyG : y ∈ G.ball 0 s := hball ▸ hy
  apply hk y
  change G.edist z y < ENNReal.ofReal (D + s + 1)
  calc
    G.edist z y ≤ G.edist z 0 + G.edist 0 y :=
      @edist_triangle cZ G.toEMetricSpace.toPseudoEMetricSpace z 0 y
    _ ≤ ENNReal.ofReal D + ENNReal.ofReal s := add_le_add htip hyG.le
    _ = ENNReal.ofReal (D + s) := (ENNReal.ofReal_add hD hs.le).symm
    _ < ENNReal.ofReal (D + s + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg hD hs.le)).mpr (by linarith)
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem jRB (P : aov) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      ∀ {g₀ : k5} (E : agj g₀),
      ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
        ∀ t, ∀ ht : t ∈ Ico 0 E.flow.base.lifetime, ∀ x : cZ,
          H ≤ (E.flow.connection t).aF x →
          aRg (F := aNe E.flow.base.flow)
            t ((ase ht).symm x) epsilon C := by
  classical
  obtain ⟨dqn, cOy, hcap⟩ := w9Z P
  obtain ⟨b0r, b0s, hextract⟩ := jRk P
  obtain ⟨xb4, lTn, ayf⟩ := pyY P
  refine ⟨min dqn (min b0r (min xb4 (1 / 24))),
    lt_min cOy (lt_min b0s (lt_min lTn (by norm_num))), ?_⟩
  intro epsilon he cQH g₀ E
  have heC := cQH.trans (min_le_left _ _)
  have heA := cQH.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heK := cQH.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have xb5 : epsilon ≤ 1 / 24 := cQH.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨NC⟩ := E.cSE
  obtain ⟨C₀, hC₀, ae8⟩ := ayf epsilon he heK
  let C := 8 * C₀ + 16 / NC.kappa
  have hC : 0 < C := add_pos (mul_pos (by norm_num) hC₀)
    (div_pos (by norm_num) NC.aqS)
  suffices ∃ H : ℝ, 0 < H ∧
      ∀ t, ∀ ht : t ∈ Ico 0 E.flow.base.lifetime, ∀ x : cZ,
        H ≤ (E.flow.connection t).aF x →
        aRg (F := aNe E.flow.base.flow)
          t ((ase ht).symm x) epsilon C by
    obtain ⟨H, hH, adX⟩ := this
    exact ⟨C, H, hC, hH, adX⟩
  by_contra hnone
  push Not at hnone
  obtain ⟨t, x, ht, hR, _hhigh, hbad, bFZ⟩ :=
    w69 P E epsilon C 1 zero_lt_one hnone
  have htone : Tendsto t atTop (𝓝 1) := by
    simpa only [E.aNY] using E.flow.base.lRB t x ht hR
  obtain ⟨kappa, _hkappa, L, ⟨A⟩⟩ :=
    hextract epsilon C he heA hC g₀ E t x ht hR bFZ
  let : Qa L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : Qe L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : Qd (Qc ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : Qh (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  rcases ae8 g₀ E t x ht hR L kappa A.certificate 0 le_rfl L.limit.base with
      ⟨N, hcenter, j, agz⟩ | ⟨N, j, agz⟩
  · obtain ⟨k, hk⟩ := (xb6 P E t x ht hR L kappa
      A.certificate epsilon N xb5 hcenter j agz C).exists
    exact hbad (L.subsequence k) hk
  · obtain ⟨k, hk⟩ := (hcap E NC t x ht htone hR L kappa A.certificate epsilon C₀ N
      heC j agz).exists
    exact hbad (L.subsequence k) hk
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g) (D : aO g)
theorem w4u {s : ℝ} (hs : 0 < s) :
    chD g nY hcomplete D 0 s =
      -deriv (deriv (avv g nY hcomplete)) s /
        avv g nY hcomplete s := by
  let r := (aAl g nY hcomplete).symm s
  let e (i : Fin 3) : cZ := EuclideanSpace.single i 1
  have hr : 0 < r := chC g nY hcomplete hs
  have kq : chD g nY hcomplete D 0 s =
      a0W g r / ai8 g r := by
    change D.jW (r • e 2)
      ((Real.sqrt (aEZ g r))⁻¹ • e 0)
      ((Real.sqrt (ai8 g r))⁻¹ • e 2)
      ((Real.sqrt (aEZ g r))⁻¹ • e 0)
      ((Real.sqrt (ai8 g r))⁻¹ • e 2) = _
    rw [D.bnX, D.bxr,
      D.bN8, D.bst,
      (eUj D nY hr).2.1]
    field_simp [(Real.sqrt_pos.mpr (a1W g r)).ne',
      (Real.sqrt_pos.mpr (az8 g r)).ne',
      (az8 g r).ne']
    rw [Real.sq_sqrt (a1W g r).le,
      Real.sq_sqrt (az8 g r).le]
    ring
  rw [kq, gGl g hr,
    (fWe g nY hcomplete hs).deriv]
  rfl
theorem w37 {s : ℝ} (hs : 0 ≤ s) :
    deriv (deriv (avv g nY hcomplete)) s =
      -(chD g nY hcomplete D 0 s *
        avv g nY hcomplete s) := by
  have hpos (r : ℝ) (hr : 0 < r) :
      deriv (deriv (avv g nY hcomplete)) r =
        -(chD g nY hcomplete D 0 r *
          avv g nY hcomplete r) := by
    rw [w4u g nY hcomplete D hr]
    field_simp [(cTg g nY hcomplete hr).ne']
  have hfs := cbY g nY hcomplete
  have kJ := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hfs).2).2
  have heq : IsClosed {r : ℝ |
      deriv (deriv (avv g nY hcomplete)) r =
        -(chD g nY hcomplete D 0 r *
          avv g nY hcomplete r)} :=
    isClosed_eq kJ.continuous
      (((jQ6 g nY hcomplete D 0).continuous.mul
        hfs.continuous).neg)
  have hsubset : Ioi 0 ⊆ {r : ℝ |
      deriv (deriv (avv g nY hcomplete)) r =
        -(chD g nY hcomplete D 0 r *
          avv g nY hcomplete r)} := fun r hr => hpos r hr
  exact closure_minimal hsubset heq (by rwa [closure_Ioi])
theorem w36 (m : ℕ) {C : ℝ}
    (hC : ∀ x : cZ, D.aah m x ≤ C)
    {s : ℝ} (hs : 0 ≤ s) :
    |iteratedDeriv m (chD g nY hcomplete D 0) s| ≤ C := by
  have hpos (r : ℝ) (hr : 0 < r) :
      |iteratedDeriv m (chD g nY hcomplete D 0) r| ≤ C := by
    rw [w4v g nY hcomplete D m hr]
    exact (w4w g nY hcomplete D m r).trans (hC _)
  have hcont := (jQ6 g nY hcomplete D 0).continuous_iteratedDeriv
    m (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  have hclosed : IsClosed {r : ℝ |
      |iteratedDeriv m (chD g nY hcomplete D 0) r| ≤ C} :=
    isClosed_le hcont.abs continuous_const
  exact closure_minimal (s := Ioi (0 : ℝ)) (fun r hr => hpos r hr)
    hclosed (by rwa [closure_Ioi])
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
open fmd
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
include nY in
theorem w3E {x : cZ} (hx : x ≠ 0)
    {k : ℝ} (hk : 0 < k) (l : ℝ) (u v : cZ) :
    g.inner (k • x) (k • u + (l * inner ℝ x u) • x)
      (k • v + (l * inner ℝ x v) • x) =
    aEZ g (k * ‖x‖) * k ^ 2 * inner ℝ u v +
      (ai8 g (k * ‖x‖) * (k + l * ‖x‖ ^ 2) ^ 2 -
        aEZ g (k * ‖x‖) * k ^ 2) *
          (inner ℝ x u * inner ℝ x v) / ‖x‖ ^ 2 := by
  rw [lRm g nY (smul_ne_zero hk.ne' hx),
    _root_.norm_smul, Real.norm_eq_abs, abs_of_pos hk]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm u x]
  field_simp [hk.ne', norm_ne_zero_iff.mpr hx]
  ring
variable (hcomplete : mC g)
noncomputable def dUk : RiemannianMetric 3 cZ :=
  lRl g (gGm g nY hcomplete).symm
theorem gGn (x u v : cZ) :
    (dUk g nY hcomplete).inner x u v =
      g.inner (a9i g nY hcomplete x)
        (fderiv ℝ (a9i g nY hcomplete) x u)
        (fderiv ℝ (a9i g nY hcomplete) x v) := by
  rw [dUk, w3r]
  rfl
theorem jQ0 {x : cZ} (hx : x ≠ 0)
    (u v : cZ) :
    (dUk g nY hcomplete).inner x u v =
      cB8 g nY hcomplete ‖x‖ ^ 2 * inner ℝ u v +
        (1 - cB8 g nY hcomplete ‖x‖ ^ 2) *
          (inner ℝ x u * inner ℝ x v) / ‖x‖ ^ 2 := by
  let r := ‖x‖
  let q := (aAl g nY hcomplete).symm r
  let k := ddb g nY hcomplete r
  let l := byQ (deriv (ddb g nY hcomplete)) r
  let Q := cB8 g nY hcomplete r
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hk : 0 < k := w3F g nY hcomplete hr
  have hkq : k * r = q := by
    simpa only [mul_comm] using lRn g nY hcomplete r
  have oM : k + l * r ^ 2 = (Real.sqrt (ai8 g q))⁻¹ := by
    simpa only [mul_comm] using
      w3G g nY hcomplete r
  have hrad : ai8 g q * (k + l * r ^ 2) ^ 2 = 1 := by
    rw [oM, inv_pow, Real.sq_sqrt (az8 g q).le]
    exact mul_inv_cancel₀ (az8 g q).ne'
  have hQ : Q = k * Real.sqrt (aEZ g q) := by
    apply mul_left_cancel₀ hr.ne'
    calc
      r * Q = avv g nY hcomplete r :=
        gGo g nY hcomplete r
      _ = q * Real.sqrt (aEZ g q) := rfl
      _ = r * (k * Real.sqrt (aEZ g q)) := by rw [← hkq]; ring
  have hang : aEZ g q * k ^ 2 = Q ^ 2 := by
    rw [hQ, mul_pow, Real.sq_sqrt (a1W g q).le]
    ring
  rw [gGn, lRo,
    lRo]
  change g.inner (k • x) (k • u + (l * inner ℝ x u) • x)
    (k • v + (l * inner ℝ x v) • x) = _
  rw [w3E g nY hx hk]
  change aEZ g (k * r) * k ^ 2 * inner ℝ u v +
    (ai8 g (k * r) * (k + l * r ^ 2) ^ 2 -
      aEZ g (k * r) * k ^ 2) *
        (inner ℝ x u * inner ℝ x v) / r ^ 2 = _
  rw [hkq, hrad, hang]
include nY in
private theorem w3H (u v : cZ) :
    g.inner 0 u v = ai8 g 0 * inner ℝ u v := by
  have h := eUk g nY 0 u v
  rw [zero_smul, px0 g nY] at h
  rw [h]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  ring
theorem lRp (u v : cZ) :
    (dUk g nY hcomplete).inner 0 u v = inner ℝ u v := by
  rw [gGn, px1,
    px2, px2,
    w3H g nY]
  rw [real_inner_smul_left, real_inner_smul_right]
  have hs := Real.sq_sqrt (az8 g 0).le
  have hc : ai8 g 0 *
      (Real.sqrt (ai8 g 0))⁻¹ ^ 2 = 1 := by
    rw [inv_pow, hs]
    exact mul_inv_cancel₀ (az8 g 0).ne'
  calc
    _ = (ai8 g 0 *
        (Real.sqrt (ai8 g 0))⁻¹ ^ 2) * inner ℝ u v := by ring
    _ = _ := by rw [hc, one_mul]
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
universe u
local notation "V3" => (Fin 3 → ℝ)
theorem qNO
    {X : Type u} {ι : Type*} [MetricSpace X]
    {e : ι → Qg X V3} {R D : Set X}
    (hR : Qb R) (he : j3 e R) (hDR : D ⊆ R)
    (b : adW e D (frontier D)) (hRc : IsConnected R) :
    ∃ (t : Finset R) (f : X → (t → ℝ × V3))
      (K : SimplicialComplex ℝ (t → ℝ × V3)) (H : R ≃ₜ K.space)
      (g : (t → ℝ × V3) → R),
      (∀ j,k7 (f ∘ (e j).symm) (e j).target) ∧ InjOn f R ∧
      K.faces.Finite ∧ (∀ x : R,(H x : t → ℝ × V3) = f x) ∧
      (∀ z : K.space,(g z : X) = H.symm z) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      (aE2 e f R ∨
        ∃ (κ : Type u) (_ : Fintype κ) (c : aA6 e R κ),
          ank e f c.carrier ∧
          (∀ (ν : Type u) [Fintype ν] (d : aA6 e R ν),
            ank e f d.carrier →
              Fintype.card ν ≤ Fintype.card κ) ∧
          ∀ (T : Set X),oG e T → T ⊆ interior c.carrier →
            ∃ (d : aA6 e R (Option κ)) (x : X),
              d.spheres = (fun i : Option κ => i.elim T c.spheres) ∧
              (∀ i,d.collar (some i) = c.collar i) ∧
              (∀ i b,d.ports (some i,b) = c.ports (i,b)) ∧
              d.carrier = c.carrier \ d.collar none ∧
              closure (d.collar none) ⊆ interior c.carrier ∧
              x ∈ d.carrier ∧
              aE2 e f (connectedComponentIn d.carrier x) ∧
              ∃ b : Bool,d.ports (none,b) ⊆ connectedComponentIn d.carrier x) := by
  classical
  obtain ⟨t,f,K,_,H,g,_,hf,hK,_,_,_,_,_,hH,_,hg,abw,_⟩ :=
    mDR hR he hDR b
  have hfi : InjOn f R := by
    intro x hx y hy hxy
    have hEq : H ⟨x,hx⟩ = H ⟨y,hy⟩ := Subtype.ext
      ((hH ⟨x,hx⟩).trans (hxy.trans (hH ⟨y,hy⟩).symm))
    exact congrArg Subtype.val (H.injective hEq)
  refine ⟨t,f,K,H,g,hf,hfi,hK,hH,hg,abw,?_⟩
  by_cases bQN : aE2 e f R
  · exact Or.inl bQN
  right
  obtain ⟨N,hN⟩ := aaAW hR he hDR b hRc
  have hbound {κ : Type u} [Fintype κ] (c : aA6 e R κ)
      (hc : ank e f c.carrier) : Fintype.card κ + 1 ≤ N :=
    hN (t → ℝ × V3) κ f hf hfi c.spheres c.dHG c.fsC c.fsB
      c.collar c.product c.dfT c.b2Y c.dXo c.cwh c.dXn
      c.dfU c.dXp c.dsZ c.ports c.bDP c.cU3
      c.ciG c.cLv hc
  let P : ℕ → Prop := fun n => ∃ (κ : Type u) (_ : Fintype κ)
    (c : aA6 e R κ), Fintype.card κ = n ∧
      ank e f c.carrier
  have hzero : P 0 := by
    let κ : Type u := ULift.{u} Empty
    let S : κ → Set X := fun _ => ∅
    obtain ⟨c,_,_⟩ := qLA S
      (fun i => i.down.elim) (fun i => i.down.elim)
      hR he (fun i => i.down.elim) isOpen_univ (fun _ => subset_univ _)
    have o7 : c.carrier = R := by simp [aA6.carrier]
    refine ⟨κ,inferInstance,c,by simp [κ],?_⟩
    rw [o7]
    intro x hx
    simpa only [hRc.isPreconnected.connectedComponentIn hx] using bQN
  obtain ⟨κ,hκ,c,hcard,hno⟩ := Nat.findGreatest_spec (Nat.zero_le N) hzero
  let := hκ
  have hmax : ∀ (ν : Type u) [Fintype ν] (d : aA6 e R ν),
      ank e f d.carrier → Fintype.card ν ≤ Fintype.card κ := by
    intro ν _ d hd
    rw [hcard]
    exact Nat.le_findGreatest (by have h := hbound d hd; omega)
      (show P (Fintype.card ν) from ⟨ν,inferInstance,d,rfl,hd⟩)
  refine ⟨κ,hκ,c,hno,hmax,?_⟩
  intro T sT hT
  obtain ⟨d,x,hS,hO,hB,o7,hclosed,hx,oq⟩ :=
    c.mEs f hmax sT hT isOpen_univ (subset_univ T)
  have lU := hclosed.trans inter_subset_right
  exact ⟨d,x,hS,hO,hB,o7,lU,hx,oq,
    c.kb1 d o7 lU hno hx oq⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem aiV.qSe
    {ι κ α F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (s : oG e S)
    (hSR : S ⊆ interior (p7 ι κ L)) :
    let X := lY ι κ L
    let E := closure (p7 ι κ L \ D)
    ∀ (_hcross : ∀ x ∈ S ∩ frontier E,
      ∃ H : OpenPartialHomeomorph X V3,
        x ∈ H.source ∧ H x = 0 ∧
        (∀ i, (e i).symm.trans H ∈ jz V3) ∧
        (∀ y ∈ H.source, y ∈ S ↔ H y 1 = 0) ∧
        ∀ y ∈ H.source, y ∈ frontier E ↔ H y 0 = 0)
      {d U C : Set F} (_hd : c8 (ℝ × ℝ) d (U ∪ C))
      {a c : F} (_hac : a ≠ c) (_hUC : U ∩ C = {a,c})
      {f : F → X} (_hf : e5 e f d) (_hfi : InjOn f d)
      (_hfE : MapsTo f d E)
      (_hfront : f '' d ∩ frontier E = f '' U)
      (_hsphere : f '' d ∩ S = f '' C)
      {M : Set X} (_hfM : f '' d ⊆ M)
      (_hboundary : ∀ x ∈ S ∩ frontier E, x ∈ M →
        ∃ B : aes e M (S ∩ E) x true,
          (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ E ↔ 0 ≤ (B.coordinates z).1.2) ∧
          ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier E ↔ (B.coordinates z).1.2 = 0)
      {O : Set X} (_hO : IsOpen O) (_hfO : f '' d ⊆ O),
    ∃ (W : Set X) (H : Disk ≃ₜ d) (j : V2 → X)
      (P : uY e (E ∩ W) j),
      j3 e W ∧ frontier W = S ∧
      IsCompact (E ∩ W) ∧ j3 e (E ∩ W) ∧
      frontier (E ∩ W) = (E ∩ W) ∩ (frontier E ∪ S) ∧
      IsCompact (D ∩ W) ∧ j3 e (D ∩ W) ∧
      frontier (D ∩ W) = (D ∩ W) ∩ (frontier D ∪ S) ∧
      H.f8 ∧ (∀ z : Disk, j z = f (H z)) ∧
      (∀ z : Disk, (z : V2) ∈ Rim ↔ (H z : F) ∈ U ∪ C) ∧
      MapsTo P.map (Disk ×ˢ I) O ∧
      P.map '' (Disk ×ˢ {(0 : ℝ)}) = f '' d ∧
      (∀ z : Disk, j z ∈ frontier E ↔ (H z : F) ∈ U) ∧
      (∀ z : Disk, j z ∈ S ↔ (H z : F) ∈ C) ∧
      (∀ z ∈ Rim, ∀ t ∈ I,
        (P.map (z,t) ∈ frontier E ↔ j z ∈ frontier E) ∧
        (P.map (z,t) ∈ S ↔ j z ∈ S)) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : ↥(E ∩ W) → X) ⁻¹' (P.map '' (Disk ×ˢ Ioo (-v) v))) := by
  intro X E mD d U C hd a c hac hUC f hf hfi hfE cW aaW M hfM fq O hO hfO
  obtain ⟨W,hW,hWS,hN,heN,hfN,kZ,bDX,hDW,heDW,aaFV⟩ :=
    b.aaFW he hdim hi s hSR mD hd hf hfi hfE cW aaW
  obtain ⟨H,j,P,hH,hj,aRy,hPO,_,hcenter,hopen⟩ :=
    dO.Annuli.aaFX hN heN hd hf hfi hfN kZ hO hfO
  have hmark {T : Set X} {A : Set F} (hAd : A ⊆ d)
      (kS : f '' d ∩ T = f '' A) (z : Disk) :
      j z ∈ T ↔ (H z : F) ∈ A := by
    rw [hj z]
    constructor
    · intro hz
      obtain ⟨w,hw,heq⟩ := kS.subset ⟨⟨H z,(H z).property,rfl⟩,hz⟩
      exact hfi (hAd hw) (H z).property heq ▸ hw
    · intro hz
      exact (kS.symm.subset ⟨H z,hz,rfl⟩).2
  have hjF := hmark (subset_union_left.trans hd.1) cW
  have hjS := hmark (subset_union_right.trans hd.1) aaW
  have hjW (z : Disk) : j z ∈ frontier W ↔ (H z : F) ∈ C := hWS.symm ▸ hjS z
  have hjM : j '' Disk ⊆ M := by
    rintro x ⟨z,hz,rfl⟩
    rw [hj ⟨z,hz⟩]
    exact hfM ⟨H ⟨z,hz⟩,(H ⟨z,hz⟩).property,rfl⟩
  have aaFY : ∀ x ∈ frontier W ∩ frontier E, x ∈ M →
      ∃ B : aes e M (frontier W ∩ E) x true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ E ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier E ↔ (B.coordinates z).1.2 = 0 := by
    rw [hWS]
    exact fq
  obtain ⟨P',hsub,hmarks,hopen'⟩ := P.aaFZ
    heN isClosed_closure hW hopen hd hac hUC H aRy hjF hjW hjM aaFY
  have hP'O : MapsTo P'.map (Disk ×ˢ I) O := by
    intro z hz
    obtain ⟨w,hw,heq⟩ := hsub ⟨z,hz,rfl⟩
    exact heq ▸ hPO hw
  have cP5 : P'.map '' (Disk ×ˢ {(0 : ℝ)}) = f '' d := by
    rw [←hcenter]
    apply image_congr
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact (P'.central z hz).trans (P.central z hz).symm
  refine ⟨W,H,j,P',hW,hWS,hN,heN,bDX,hDW,heDW,aaFV,
    hH,hj,aRy,hP'O,cP5,hjF,hjS,?_,hopen'⟩
  intro z hz t ht
  simpa only [hWS] using hmarks z hz t ht
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 800000
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab3c {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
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
                  (FundamentalGroup.map (ContinuousMap.inclusion hS₁) x₁)).range) := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  rcases ab2A e d hI hd phi jw F with
    rigidity | stage
  · exact Or.inl rigidity
  obtain ⟨n, hmin, a, ha, b, hb, psi, aad, ⟨cWZ⟩, ⟨auY⟩,
    he, cW, hIR, hIS, gdg, ao6, _,
    ⟨a7o, a7p, lower, upper, hcount, cL9, c51, gYb, gYc⟩,
    s, r, hr, J, c, H, g, hJ, _, hi, hzero, hopen, hg, _, ad7, _,
    ⟨side, failure⟩⟩ := stage
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbp : b < p := by linarith [hb.2]
  have hne : (a : C0) ≠ (b : C0) := by
    have haI : a ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith [ha.1, ha.2]
    have hbI : b ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith [hb.1, hb.2]
    exact fun h => hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp h)
  have hK (t : Bool) : IsCompact (J t).space := (J t).adC (hJ t)
  have hcover := ab2P
    psi auY ha0 hab hbp he cW (fun t => (J t).space) hK hr c hi hopen H hzero g hg ad7
  obtain ⟨r', hr', _, as2⟩ := ab2y
    psi ha0 hab hbp (fun t => (J t).space) hK hr c hi hopen H hzero g hg ad7
  obtain ⟨K', c', H', g', hK', hi', hopen', bCC, gXF, hg', hzero', lkC⟩ :=
    as2 side
  let R := rG psi ⁻¹' AddCircle.nV p
    (if side then b else a) (if side then a + p else b)
  have hcomp := ejM p (rG psi) ha0 hab hbp cW
  have hR : R = if side then
      (interior (rG psi ⁻¹' AddCircle.nV p a b))ᶜ
      else rG psi ⁻¹' AddCircle.nV p a b := by
    cases side
    · rfl
    · exact hcomp.symm
  have i0A : alo e R := by
    rw [hR]
    cases side
    · exact hIR
    · exact hIS
  have a2j : ∀ z : R, Function.Injective
      (FundamentalGroup.map (VanKampen.inclusion R) z) := by
    rw [hR]
    cases side <;> exact ao6 _ (by simp)
  refine Or.inr ⟨psi, aad, ⟨cWZ⟩, ⟨auY⟩, R, a, b, hne,
    i0A.1.closed.isCompact, i0A, hcover side, failure, ?_⟩
  intro x hx P
  obtain ⟨hPc, bUU, hIP, amM, iA, iB, hAP, hBP, hdis, hAF, hBF,
    rqZ, rq0, _, _, je0, jYv, xA, xB, _, _, k, hcomm, _⟩ :=
    ab3d hI hd aad cWZ auY ha hb he cW
      gdg lower upper cL9 c51 gYb gYc (by simpa only [hcount] using hmin)
      side K' hK' c' hr' hi' hopen' i0A a2j bCC gXF H' g' hg' hzero' lkC x hx
  have rq1 (z : lower.components iA) : Function.Injective (FundamentalGroup.map
      (VanKampen.inclusion (lower.components iA)) z) := by
    change Function.Injective (FundamentalGroup.map
      ((VanKampen.inclusion P).comp (ContinuousMap.inclusion hAP)) z)
    rw [FundamentalGroup.map_comp]
    exact (amM _).comp (je0 z)
  have rq2 (z : upper.components iB) : Function.Injective (FundamentalGroup.map
      (VanKampen.inclusion (upper.components iB)) z) := by
    change Function.Injective (FundamentalGroup.map
      ((VanKampen.inclusion P).comp (ContinuousMap.inclusion hBP)) z)
    rw [FundamentalGroup.map_comp]
    exact (amM _).comp (jYv z)
  obtain ⟨A, hA⟩ := hIP.1.rqW e hPc hAF xA
    (rqZ xA xA.property) (gYb iA xA) (rq1 xA)
  obtain ⟨B, hB⟩ := hIP.1.rqW e hPc hBF xB
    (rq0 xB xB.property) (gYc iB xB) (rq2 xB)
  have bpA : frontier P = P ∩ frontier R :=
    i0A.1.e42 i0A.1.closed.isCompact hx
  refine ⟨hPc, bUU, hIP, ?_, lower.components iA, upper.components iB,
    hAP, hBP, xA, xB, hAF, hBF, hdis, rqZ xA xA.property, rq0 xB xB.property,
    gYb iA, gYc iB, rq1, rq2, ?_, ?_, ⟨A, B, hA, hB⟩, k, hcomm⟩
  · intro z
    rw [bpA]
    exact ⟨fun h => ⟨z.property, h⟩, And.right⟩
  · exact fun z hz => (lower.component iA).2.2.1 hz
  · exact fun z hz => (upper.component iB).2.2.1 hz
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Poincare.Topology.Orientation.ProjectivePlane
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
theorem ackw
    {X ι : Type} [Qa X] [T2Space X]
    (O : aqA X)
    {e : ι → Qg X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (hR : Qb R) (he : j3 e R)
    (U : af0 e R W S T C D f₀ f₁)
    (K : Bool → SimplicialComplex ℝ P2) (hK : ∀ side, (K side).faces.Finite)
    (hKs : ∀ side, (K side).space = if side then T else S)
    (hf : ∀ side, e5 e (if side then f₁ else f₀) (K side).space)
    (hi : ∀ side, IsEmbedding (fun z : (K side).space => (if side then f₁ else f₀) z))
    (kZ : ∀ side, ∀ z ∈ (K side).space,
      (if side then f₁ else f₀) z ∈ frontier R ↔ z ∈ frontier (K side).space)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (k : Bool → P2 → X)
    (hk : ∀ side, e5 e (k side) Rect)
    (hki : ∀ side, IsEmbedding (fun z : Rect => k side z))
    (hkQ : ∀ side, MapsTo (k side) Rect (R \ U.map '' akT r))
    (aRx : ∀ side, ∀ z ∈ Rect,
      k side z ∈ frontier (R \ U.map '' akT r) ↔ z ∈ frontier Rect)
    (aMM : ∀ side, k side '' Rect =
      (if side then f₁ '' T else f₀ '' S) ∩ (R \ U.map '' akT r))
    (hleft : ∀ side, ∀ t ∈ I,
      k side (0, t) = a2n U r (true, if side then false else true) (0, t))
    (hright : ∀ side, ∀ t ∈ I,
      k side (1, t) = a2n U r (false, if side then true else false) (0, t))
    (hkdis : Disjoint (k false '' Rect) (k true '' Rect)) :
    ∃ (w : ℝ) (ρ : Bool → ℝ)
      (P : ∀ side, uY e (R \ U.map '' akT r)
        (k side ∘ aBM.toRectangle))
      (F : Bool → V2 × ℝ → X),
      0 < w ∧ (∀ side, 0 < ρ side) ∧ (∀ side, ρ side < r) ∧
      (∀ side, w / ρ side ≤ 1) ∧
      (∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
        (P side).map (z, s) = F side (z, (w / ρ side) * s)) ∧
      (∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
        F side (aCo b t, s) = aIW U r (ρ side) 0 1 side b (s, t)) ∧
      (∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
        F side (z, s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t) ∧
      Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)) ∧
      ∀ side, ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
          ((P side).map '' (Disk ×ˢ Ioo (-v) v))) := by
  classical
  have hδ : 0 < r / 2 := half_pos hr
  have hδr : r / 2 < r := half_lt_self hr
  have aQl (side : Bool) := ackf
    (t₀ := 0) (t₁ := 1) U hR he hδ hδr hr1 (Or.inl ⟨rfl, rfl⟩) side
    (hk side) (hki side) (hkQ side) (aRx side) (aMM side)
    (by simpa using hleft side) (by simpa using hright side)
  choose o ρ F hρ hρr hF hFi hFQ hcenter duP amI ahi using aQl
  let j : Bool → V2 → X := fun side => k side ∘ aBM.toRectangle
  have z4 (side : Bool) := aBM.rw8
    (hk side) (hki side) (hkQ side) (aRx side)
  have hj : ∀ side, e5 e (j side) Disk := fun side => (z4 side).1
  have hji : ∀ side, IsEmbedding (fun z : Disk => j side z) := fun side => (z4 side).2.1
  have hjQ : ∀ side, MapsTo (j side) Disk (R \ U.map '' akT r) :=
    fun side => (z4 side).2.2.1
  have brJ : ∀ side, ∀ z : Disk,
      j side z ∈ frontier (R \ U.map '' akT r) ↔ (z : V2) ∈ Rim :=
    fun side => (z4 side).2.2.2.1
  have brG (side : Bool) : j side '' Disk =
      (if side then f₁ '' T else f₀ '' S) ∩ (R \ U.map '' akT r) :=
    (z4 side).2.2.2.2.1.trans (aMM side)
  have ackx : Disjoint (j false '' Disk) (j true '' Disk) := by
    simpa only [j, image_comp, aBM.toRectangle_image] using hkdis
  have hQc := aht.af0.dKq U hR he hr hr1.le
  have hQ := aht.af0.i1Z U hR he hr hr1
  obtain ⟨w, hw, P, acky, hdis, hmark, hopen⟩ :=
    acjl hQc hQ j hj hji hjQ brJ ackx
      F hF hFi hFQ hcenter duP ρ hρ
  have hwρ (side : Bool) : w / ρ side ≤ 1 := (acky side).trans (by norm_num)
  obtain ⟨P', F', _, _, c7g, ackz, m4A, aKY, hopen', _, _⟩ :=
    ackA O hR he U K hK hKs hf hi kZ
      hr hr1 hw P brG F ρ o hρ hwρ hmark amI ahi hdis
      (fun side v hv hv1 => (hopen side v hv hv1).1)
  exact ⟨w, ρ, P', F', hw, hρ, hρr, hwρ, c7g, ackz, m4A, aKY, hopen'⟩
end PoincareMT.aY.dO.Annuli.aqN
end
