/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.Deriv.Shift
import PoincareCore.Part486
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oEn
    (N : ajz) {K delta r q mu h9b h : ℝ}
    (hK : N.aW9 K) (hdelta : 0 < delta) (aGb : delta < 1 / 100)
    (hq : 0 < q) (hqr : 2 * q ≤ r) (hhq : h ≤ q / 100)
    (aqn : N.bdL delta r) (aix : 100 * delta / q ≤ h9b)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (oq : Real.sqrt (max K 1) * q ≤ 1 / 2)
    (bAi : aAU N.metric < (1 - delta) ^ 2 * h * (q / 10))
    (e : d6 → d6) (he : ContDiff ℝ ∞ e)
    (normal : ℝ → d6) (height : ℝ → ℝ)
    (hbase : ∀ p, e !₂[p, 0] = r9 1 p)
    (hderiv : ∀ p, HasDerivAt (fun t => e !₂[p, t]) (normal p) 0)
    (a0A : ∀ p, N.metric.inner (r9 1 p) (normal p) (normal p) = 1)
    (bvA : ∀ p, N.metric.inner (r9 1 p)
      (deriv (r9 1) p) (normal p) = 0)
    (bvB : ∀ p, 0 < inner ℝ (r9 1 p) (normal p))
    (aq5 : ∀ p, 0 < height p ∧
      (height p = h ∨ ‖e !₂[p, height p]‖ = 1 ∨ ‖e !₂[p, height p]‖ = 2))
    (beR : ∀ p, N.metric.og (fun t => e !₂[p, t]) (Icc 0 (height p)))
    (d7 : ∀ p, aD1 N.metric N.connection 1 p ≤ h9b →
      ∀ t ∈ Icc 0 (height p), ∀ v : d6,
        (1 - delta) ^ 2 *
          (aot N.metric 1 p ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
          N.metric.inner (e !₂[p, t])
            (fderiv ℝ e !₂[p, t] v) (fderiv ℝ e !₂[p, t] v))
    {a b A B : ℝ} (hab : a < b) (p8 : b - a < acA)
    (hAh : A ≤ h) (hBh : B ≤ h) (b5H : A ≤ height a) (eNQ : B ≤ height b)
    (hai : InjOn (fun t => e !₂[a, t]) (Icc 0 A))
    (hbi : InjOn (fun t => e !₂[b, t]) (Icc 0 B))
    (a5w : ∀ t ∈ Ioc 0 A, 1 < ‖e !₂[a, t]‖ ∧ ‖e !₂[a, t]‖ ≤ 2)
    (a6C : ∀ t ∈ Ioc 0 B, 1 < ‖e !₂[b, t]‖ ∧ ‖e !₂[b, t]‖ ≤ 2)
    (nZ : ∃ t ∈ Icc 0 A, ∃ s ∈ Icc 0 B, e !₂[a, t] = e !₂[b, s]) :
    (aki N.metric 1 a b ≤ 2 * q ∧
      Real.cos (Real.sqrt (max K 1) * (q / 10)) * aki N.metric 1 a b ≤
      (Real.sin (Real.sqrt (max K 1) * (q / 10)) / Real.sqrt (max K 1)) *
        aMs N.metric N.connection 1 a b) ∨
    (aki N.metric 1 b (a + acA) ≤ 2 * q ∧
      Real.cos (Real.sqrt (max K 1) * (q / 10)) *
        aki N.metric 1 b (a + acA) ≤
      (Real.sin (Real.sqrt (max K 1) * (q / 10)) / Real.sqrt (max K 1)) *
        aMs N.metric N.connection 1 b (a + acA)) := by
  let u : ℝ × ℝ → d6 := fun z => e !₂[z.1, z.2]
  have hu : ContDiff ℝ ∞ u := he.comp (by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd)
  have hsmooth (p : ℝ) : ContDiff ℝ ∞ (fun t => e !₂[p, t]) := he.comp (by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id)
  have hunit (p : ℝ) : ∀ t ∈ Icc 0 (height p), N.metric.inner (e !₂[p, t])
      (deriv (fun s => e !₂[p, s]) t) (deriv (fun s => e !₂[p, s]) t) = 1 := by
    have hzero : N.metric.inner (e !₂[p, 0])
        (jV (n := 2) (fun t => e !₂[p, t]) 0)
        (jV (n := 2) (fun t => e !₂[p, t]) 0) = 1 := by
      rw [a4e, (hderiv p).deriv, hbase p]
      exact a0A p
    have hu := ery N (aq5 p).1 (beR p) Subset.rfl hzero
    simpa only [a4e] using hu
  obtain ⟨s, t, U, V, hs, hsA, ht, htB, hst, fO, hU, hV, _, hpV, _, hbV,
      hd, hc, hfV, _, hsub, cW⟩ :=
    uEi hu hbase hab p8 hai hbi
      a5w a6C nZ
  let bch : ℝ → d6 := fun t => e !₂[a, t]
  let bi3 : ℝ → d6 := fun t => e !₂[b, t]
  have hi₁ : InjOn bch (Icc 0 s) := hai.mono (Icc_subset_Icc_right hsA)
  have hi₂ : InjOn bi3 (Icc 0 t) := hbi.mono (Icc_subset_Icc_right htB)
  have hg₁ : N.metric.og bch (Icc 0 s) :=
    fun v hv => beR a v ⟨hv.1, hv.2.trans (hsA.trans b5H)⟩
  have hg₂ : N.metric.og bi3 (Icc 0 t) :=
    fun v hv => beR b v ⟨hv.1, hv.2.trans (htB.trans eNQ)⟩
  have hu₁ : ∀ v ∈ Icc 0 s, N.metric.inner (bch v) (deriv bch v) (deriv bch v) = 1 :=
    fun v hv => hunit a v ⟨hv.1, hv.2.trans (hsA.trans b5H)⟩
  have hu₂ : ∀ v ∈ Icc 0 t, N.metric.inner (bi3 v) (deriv bi3 v) (deriv bi3 v) = 1 :=
    fun v hv => hunit b v ⟨hv.1, hv.2.trans (htB.trans eNQ)⟩
  have ho₁ : N.metric.inner (r9 1 a)
      (deriv (r9 1) a) (deriv bch 0) = 0 := by
    rw [(hderiv a).deriv]
    exact bvA a
  have ho₂ : N.metric.inner (r9 1 b)
      (deriv (r9 1) b) (deriv bi3 0) = 0 := by
    rw [(hderiv b).deriv]
    exact bvA b
  have hn₁ : 0 < inner ℝ (r9 1 a) (deriv bch 0) := by
    rw [(hderiv a).deriv]
    exact bvB a
  have hn₂ : 0 < inner ℝ (r9 1 b) (deriv bi3 0) := by
    rw [(hderiv b).deriv]
    exact bvB b
  rcases cW with cW | cW
  · exact Or.inl (oDF N (hsmooth a) (hsmooth b)
      hab hs ht hi₁ hi₂ (hbase a) (hbase b) hst fO ho₁ ho₂ hg₁ hg₂ hu₁ hu₂
      (fun v hv => (a5w v ⟨hv.1, hv.2.trans hsA⟩).1)
      (fun v hv => (a6C v ⟨hv.1, hv.2.trans htB⟩).1) hn₁ hn₂
      p8 hq hqr (hsA.trans hAh) (htB.trans hBh) hhq
      hU hV hpV.isConnected.isPreconnected hbV hd hc hfV cW hsub
      hK hdelta aGb aqn aeW aed oq aix bAi
      e he normal height hbase hderiv a0A bvA bvB aq5 beR d7)
  · have hshift : bch 0 = r9 1 (a + acA) := by
      simpa only [cs4 1 a] using hbase a
    have d6O : deriv (r9 1) (a + acA) =
        deriv (r9 1) a := by
      have hs : (fun p => r9 1 (p + acA)) =
          r9 1 := funext (cs4 1)
      rw [← deriv_comp_add_const, hs]
    have uLp : N.metric.inner (r9 1 (a + acA))
        (deriv (r9 1) (a + acA)) (deriv bch 0) = 0 := by
      change N.metric.jd (r9 1 (a + acA))
        (deriv (r9 1) (a + acA)) (deriv bch 0) = 0
      rw [cs4 1 a, d6O]
      exact ho₁
    have uLq : 0 < inner ℝ (r9 1 (a + acA)) (deriv bch 0) := by
      simpa only [cs4 1 a] using hn₁
    have a1l : ∀ x ∈ Icc 0 t, ∀ y ∈ Icc 0 s,
        bi3 x = bch y → x = t ∧ y = s := by
      intro x hx y hy heq
      exact (fO y hy x hx heq.symm).symm
    exact Or.inr (oDF N (hsmooth b) (hsmooth a)
      (by linarith only [p8]) ht hs hi₂ hi₁ (hbase b) hshift hst.symm a1l
      ho₂ uLp hg₂ hg₁ hu₂ hu₁
      (fun v hv => (a6C v ⟨hv.1, hv.2.trans htB⟩).1)
      (fun v hv => (a5w v ⟨hv.1, hv.2.trans hsA⟩).1) hn₂ uLq
      (by linarith only [hab]) hq hqr (htB.trans hBh) (hsA.trans hAh) hhq
      hU hV hpV.isConnected.isPreconnected hbV hd hc hfV cW hsub
      hK hdelta aGb aqn aeW aed oq aix bAi
      e he normal height hbase hderiv a0A bvA bvB aq5 beR d7)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
open aiF
theorem w2E
    (P : aov) {g₀ : k5}
    (E : agj g₀) (epsilon : ℝ)
    (he : 0 < epsilon) (aSk : epsilon < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 E.flow.base.lifetime,
      ∀ x : cZ,
        c2u E.atlas E.flow t x epsilon C := by
  apply xcR P E epsilon he aSk
  intro D hD
  apply xcS P E epsilon D
  intro t x ht hR hd L kappa A
  obtain ⟨s, _F, hs, _hF, aMH⟩ :=
    xcT P E t x ht hR L A he aSk hD hd
  exact xcU P E t x ht hR L A he aSk hD hd hs aMH
end PoincareMT.lN.Uniqueness
end
