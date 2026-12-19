/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part485
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem oDF
    (N : ajz) {bch bi3 : ℝ → d6}
    (ha : ContDiff ℝ ∞ bch) (hb : ContDiff ℝ ∞ bi3)
    {a b A B r q h : ℝ} (hab : a < b) (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn bch (Icc 0 A)) (hbi : InjOn bi3 (Icc 0 B))
    (ha0 : bch 0 = r9 1 a)
    (hb0 : bi3 0 = r9 1 b) (nZ : bch A = bi3 B)
    (ao6 : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B, bch s = bi3 t → s = A ∧ t = B)
    (bCA : N.metric.inner (r9 1 a)
      (deriv (r9 1) a) (deriv bch 0) = 0)
    (bCB : N.metric.inner (r9 1 b)
      (deriv (r9 1) b) (deriv bi3 0) = 0)
    (aVI : N.metric.og bch (Icc 0 A))
    (aVJ : N.metric.og bi3 (Icc 0 B))
    (aUs : ∀ t ∈ Icc 0 A, N.metric.inner (bch t) (deriv bch t) (deriv bch t) = 1)
    (aXb : ∀ t ∈ Icc 0 B, N.metric.inner (bi3 t) (deriv bi3 t) (deriv bi3 t) = 1)
    (a5w : ∀ t ∈ Ioc 0 A, 1 < ‖bch t‖)
    (a6C : ∀ t ∈ Ioc 0 B, 1 < ‖bi3 t‖)
    (bvC : 0 < inner ℝ (r9 1 a) (deriv bch 0))
    (bAj : 0 < inner ℝ (r9 1 b) (deriv bi3 0))
    (p8 : b - a < acA)
    (hq : 0 < q) (hqr : 2 * q ≤ r) (hAh : A ≤ h) (hBh : B ≤ h) (hhq : h ≤ q / 100)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (hfV : frontier V = frontier U)
    (cW : frontier U = r9 1 '' Icc a b ∪
      (bch '' Icc 0 A ∪ bi3 '' Icc 0 B))
    (hsub : closure U ⊆ ap4)
    {K delta mu : ℝ} (hK : N.aW9 K)
    (hdelta : 0 < delta) (aGb : delta < 1 / 100) (aqn : N.bdL delta r)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (oq : Real.sqrt (max K 1) * q ≤ 1 / 2)
    {h9b : ℝ} (aix : 100 * delta / q ≤ h9b)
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
            (fderiv ℝ e !₂[p, t] v) (fderiv ℝ e !₂[p, t] v)) :
    aki N.metric 1 a b ≤ 2 * q ∧
    Real.cos (Real.sqrt (max K 1) * (q / 10)) * aki N.metric 1 a b ≤
      (Real.sin (Real.sqrt (max K 1) * (q / 10)) / Real.sqrt (max K 1)) *
        aMs N.metric N.connection 1 a b := by
  have tO : aki N.metric 1 a b ≤ 2 * q := by
    by_contra atN
    exact uDe N hK hdelta aGb hq hqr
      (hA.trans_le hAh) hhq aqn aix aeW aed oq bAi
      hU hV hpV hbV hUV hcover hfV.symm hsub hab p8 (lt_of_not_ge atN)
      ha hb hA.le hB.le hAh hBh hai hbi ha0 hb0 a5w a6C aUs aXb cW
      e he normal height hbase hderiv a0A bvA bvB aq5 beR d7
  exact ⟨tO, (uDf N ha hb hab hA hB hai hbi ha0 hb0
    nZ ao6 bCA bCB aVI aVJ aUs aXb a5w a6C bvC bAj
    p8 tO hq hqr hAh hBh hhq hU hV hpV hbV hUV hcover hfV cW hsub
    hK hdelta aGb aqn aeW aed oq).2.2⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uCI
    (N : ajz) {K delta r q mu alpha h : ℝ}
    (hK : N.aW9 K) (hdelta : 0 < delta) (aGb : delta < 1 / 100)
    (hq : 0 < q) (hqr : 2 * q ≤ r) (hh : 0 < h) (hhq : h ≤ q / 100)
    (aqn : N.bdL delta r) (aal : 100 * delta / q ≤ alpha)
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
    (d7 : ∀ p, aD1 N.metric N.connection 1 p ≤ alpha →
      ∀ t ∈ Icc 0 (height p), ∀ v : d6,
        (1 - delta) ^ 2 *
          (aot N.metric 1 p ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
          N.metric.inner (e !₂[p, t])
            (fderiv ℝ e !₂[p, t] v) (fderiv ℝ e !₂[p, t] v))
    {a : ℝ} (ha : a ∈ Ico (0 : ℝ) acA)
    (adX : aD1 N.metric N.connection 1 a ≤ alpha)
    (hcap : height a ≤ h)
    (lU : ∀ t ∈ Ioo 0 (height a), 1 < ‖e !₂[a, t]‖ ∧ ‖e !₂[a, t]‖ < 2)
    (hinj : InjOn (fun t => e !₂[a, t]) (Icc 0 (height a)))
    (a95 : ∀ t b : ℝ, e !₂[a, t] = r9 1 b →
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, t]) →
      LinearIndependent ℝ
        (![deriv (r9 1) b, fderiv ℝ e !₂[a, t] !₂[0, 1]] :
          Fin 2 → d6)) : ‖e !₂[a, height a]‖ ≠ 1 := by
  intro hinner
  have hneq : e !₂[a, height a] ≠ r9 1 a := by
    intro heq
    have ht := hinj ⟨(aq5 a).1.le, le_rfl⟩ ⟨le_rfl, (aq5 a).1.le⟩
      (heq.trans (hbase a).symm)
    exact (ne_of_gt (aq5 a).1) ht
  obtain ⟨b, hab, p8, hb⟩ := uCJ ha hinner hneq
  have hreg : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, height a]) := by
    have hc : 0 < 1 - delta := by linarith only [aGb]
    have hi := gvh N hc
      (x := !₂[a, height a]) (by
        simpa only [Matrix.cons_val_zero] using
          d7 a adX (height a) ⟨(aq5 a).1.le, le_rfl⟩)
    simpa only [TangentSpace, mfderiv_eq_fderiv] using hi
  have yP : LinearIndependent ℝ
      (![deriv (r9 1) b,
        deriv (fun t => e !₂[a, t]) (height a)] : Fin 2 → d6) := by
    rw [lb3
      (he.differentiable (by simp) !₂[a, height a])]
    exact a95 (height a) b hb hreg
  have hsmooth : ContDiff ℝ ∞ (fun t => e !₂[a, t]) := he.comp (by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id)
  exact uCK N hK hdelta aGb hq hqr hh hhq
    aqn aal aeW aed oq bAi hsmooth hab p8 (aq5 a).1 hcap
    hinj (hbase a) hb lU (beR a)
    (by rw [(hderiv a).deriv, hbase a]; exact a0A a)
    (by rw [(hderiv a).deriv]; exact bvA a)
    (by rw [(hderiv a).deriv]; exact bvB a) yP
    e he normal height hbase hderiv a0A bvA bvB aq5 beR d7
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem xcR
    (P : aov) {g₀ : k5}
    (E : agj g₀) (epsilon : ℝ)
    (he : 0 < epsilon) (aSk : epsilon < 1 / 2)
    (hbounded : ∀ D : ℝ, 0 ≤ D → ∃ C₀ H : ℝ, 0 < C₀ ∧ 0 < H ∧
      ∀ C ≥ C₀, ∀ t, ∀ _ht : t ∈ Ico 0 E.flow.base.lifetime,
        ∀ x : cZ, H ≤ (E.flow.connection t).aF x →
          ((E.flow.metric t).edist 0 x).toReal *
              Real.sqrt ((E.flow.connection t).aF x) ≤ D →
            Nonempty (bm4 E.atlas E.flow t epsilon C x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 E.flow.base.lifetime,
      ∀ x : cZ,
        c2u E.atlas E.flow t x epsilon C := by
  obtain ⟨B, hB, acH⟩ := aiF.xbe
    P E epsilon he aSk
  obtain ⟨C₀, H, hC₀, _hH, iJ⟩ := hbounded B hB.le
  obtain ⟨c, hc, apU⟩ := E.pxy P
  let M := max B H
  have hM : 0 < M := hB.trans_le (le_max_left _ _)
  let theta := max (1 / 2 : ℝ) (1 - c / M)
  have lX : 0 < theta := (by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (le_max_left _ _)
  have lS5 : theta < 1 := max_lt (by norm_num)
    (sub_lt_self 1 (div_pos hc hM))
  have a79 : theta < E.flow.base.lifetime := E.aNY.symm ▸ lS5
  obtain ⟨C₁, _hC₁, z5⟩ := w9p P E lX a79 he aSk
  refine ⟨max C₀ C₁, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro t ht x
  by_cases pAZ : t ≤ theta
  · exact z5 (max C₀ C₁) (le_max_right _ _) t ⟨ht.1, pAZ⟩ x
  · have xdE : theta ≤ t := (lt_of_not_ge pAZ).le
    have htone : t < 1 := E.aNY ▸ ht.2
    have hden : 0 < 1 - t := sub_pos.mpr htone
    have lB : 1 - t ≤ c / M := by
      have h := (le_max_right (1 / 2 : ℝ) (1 - c / M)).trans xdE
      linarith only [h]
    have ad7 : M * (1 - t) ≤ c := calc
      M * (1 - t) ≤ M * (c / M) := mul_le_mul_of_nonneg_left lB hM.le
      _ = c := mul_div_cancel₀ c hM.ne'
    have tW : M ≤ (E.flow.connection t).aF x :=
      ((le_div_iff₀ hden).mpr ad7).trans (apU t ht x)
    by_cases hdist : B ≤ ((E.flow.metric t).edist 0 x).toReal *
        Real.sqrt ((E.flow.connection t).aF x)
    · obtain ⟨N⟩ := acH t ht x ((le_max_left B H).trans tW) hdist
      exact c2u.jNE N
    · obtain ⟨N⟩ := iJ (max C₀ C₁) (le_max_left _ _) t ht x
        ((le_max_right B H).trans tW) (le_of_not_ge hdist)
      exact c2u.cap N
end PoincareMT.lN.Uniqueness
end
