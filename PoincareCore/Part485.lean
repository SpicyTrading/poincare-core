/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.Deriv.Shift
import PoincareCore.Part484
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uCK
    (N : ajz) {K delta r q mu alpha h : ℝ}
    (hK : N.aW9 K) (hdelta : 0 < delta) (aGb : delta < 1 / 100)
    (hq : 0 < q) (hqr : 2 * q ≤ r) (hh : 0 < h) (hhq : h ≤ q / 100)
    (aqn : N.bdL delta r) (aal : 100 * delta / q ≤ alpha)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (oq : Real.sqrt (max K 1) * q ≤ 1 / 2)
    (bAi : aAU N.metric < (1 - delta) ^ 2 * h * (q / 10))
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma)
    {a b T : ℝ} (hab : a < b) (p8 : b - a < acA)
    (hT : 0 < T) (hTh : T ≤ h) (hgi : InjOn gamma (Icc 0 T))
    (h0 : gamma 0 = r9 1 a)
    (h1 : gamma T = r9 1 b)
    (lU : ∀ t ∈ Ioo 0 T, 1 < ‖gamma t‖ ∧ ‖gamma t‖ < 2)
    (ow : N.metric.og gamma (Icc 0 T))
    (hunit : N.metric.inner (gamma 0) (deriv gamma 0) (deriv gamma 0) = 1)
    (horth : N.metric.inner (r9 1 a)
      (deriv (r9 1) a) (deriv gamma 0) = 0)
    (as2 : 0 < inner ℝ (r9 1 a) (deriv gamma 0))
    (yP : LinearIndependent ℝ
      (![deriv (r9 1) b, deriv gamma T] : Fin 2 → d6))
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
            (fderiv ℝ e !₂[p, t] v) (fderiv ℝ e !₂[p, t] v)) : False := by
  obtain ⟨U, V, hU, hV, _, hpV, _, hbV, hUV, hcover, hfV, _, hsub, cW⟩ :=
    uC4 hab p8 hT hg.continuous
      hgi h0 h1 lU
  rcases cW with cW | cW
  · have hfU : frontier U = r9 1 '' Icc (min a b) (max a b) ∪
        gamma '' Icc 0 T := by simpa only [min_eq_left hab.le, max_eq_right hab.le] using cW
    exact lb6 N hK hdelta aGb hq hqr hh hhq
      aqn aal aeW aed oq bAi hg hT hTh hgi h0 h1
      (fun t ht => (lU t ht).1) ow hunit horth as2 yP
      (by simpa only [abs_of_pos (sub_pos.mpr hab)] using p8)
      hU hV hpV.isConnected.isPreconnected hbV hUV hcover hfV.symm hsub hfU
      e he normal height hbase hderiv a0A bvA bvB aq5 beR d7
  · have hba : b < a + acA := by linarith only [p8]
    have hfU : frontier U =
        r9 1 '' Icc (min (a + acA) b) (max (a + acA) b) ∪
          gamma '' Icc 0 T := by
      simpa only [min_eq_right hba.le, max_eq_left hba.le] using cW
    have d6O : deriv (r9 1) (a + acA) =
        deriv (r9 1) a := by
      have hs : (fun p => r9 1 (p + acA)) =
          r9 1 := funext (cs4 1)
      rw [← deriv_comp_add_const, hs]
    exact lb6 N hK hdelta aGb hq hqr hh hhq
      aqn aal aeW aed oq bAi hg hT hTh hgi
      (by simpa only [cs4 1 a] using h0) h1
      (fun t ht => (lU t ht).1) ow hunit
      (by
        change N.metric.jd (r9 1 (a + acA))
          (deriv (r9 1) (a + acA)) (deriv gamma 0) = 0
        rw [cs4 1 a, d6O]
        exact horth)
      (by simpa only [cs4 1 a] using as2) yP
      (by rw [abs_of_neg (sub_neg.mpr hba)]; linarith only [hab])
      hU hV hpV.isConnected.isPreconnected hbV hUV hcover hfV.symm hsub hfU
      e he normal height hbase hderiv a0A bvA bvB aq5 beR d7
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uDe
    (N : ajz) {K delta r q mu alpha h : ℝ}
    (hK : N.aW9 K) (hdelta : 0 < delta) (aGb : delta < 1 / 100)
    (hq : 0 < q) (hqr : 2 * q ≤ r) (hh : 0 < h) (hhq : h ≤ q / 100)
    (aqn : N.bdL delta r) (aal : 100 * delta / q ≤ alpha)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (oq : Real.sqrt (max K 1) * q ≤ 1 / 2)
    (bAi : aAU N.metric < (1 - delta) ^ 2 * h * (q / 10))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (cW : frontier U = frontier V)
    (hsub : closure U ⊆ ap4)
    {a b : ℝ} (hab : a < b) (p8 : b - a < acA)
    (atN : 2 * q < aki N.metric 1 a b)
    {bch bi3 : ℝ → d6}
    (d6Q : ContDiff ℝ ∞ bch) (jwS : ContDiff ℝ ∞ bi3)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAh : A ≤ h) (hBh : B ≤ h)
    (b5E : InjOn bch (Icc 0 A)) (fK4 : InjOn bi3 (Icc 0 B))
    (d6R : bch 0 = r9 1 a)
    (fK5 : bi3 0 = r9 1 b)
    (fK6 : ∀ t ∈ Ioc 0 A, 1 < ‖bch t‖)
    (jwT : ∀ t ∈ Ioc 0 B, 1 < ‖bi3 t‖)
    (a6p : ∀ t ∈ Icc 0 A,
      N.metric.inner (bch t) (deriv bch t) (deriv bch t) = 1)
    (a8I : ∀ t ∈ Icc 0 B,
      N.metric.inner (bi3 t) (deriv bi3 t) (deriv bi3 t) = 1)
    (hfU : frontier U = r9 1 '' Icc a b ∪
      (bch '' Icc 0 A ∪ bi3 '' Icc 0 B))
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
            (fderiv ℝ e !₂[p, t] v) (fderiv ℝ e !₂[p, t] v)) : False := by
  obtain ⟨l, u, hal, hlu, hub, uj, _⟩ :=
    oDI N hab hq atN
  obtain ⟨p, hp, w, hw, s, hs, uDk, hsi, hprefix, hpoint, yP⟩ :=
    uDl N hK hdelta aGb hq
      (by linarith only [hqr, hq]) hh hhq aqn aal aeW aed oq bAi
      hU hV hpV hbV hUV hcover cW hsub hal.le hlu hub.le p8 uj
      d6Q jwS hA hB hAh hBh b5E fK4 d6R fK5 fK6 jwT
      a6p a8I hfU e he normal height (fun p _ => hbase p) (fun p _ => hderiv p)
      (fun p _ => a0A p) (fun p _ => bvA p) (fun p _ => bvB p)
      (fun p _ => aq5 p) (fun p _ => beR p) (fun p _ => d7 p)
  have hpab : p ∈ Ioo a b := ⟨hal.trans hp.1, hp.2.trans hub⟩
  let ray : ℝ → d6 := fun t => e !₂[p, t]
  have acX : ContDiff ℝ ∞ ray := he.comp (by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id)
  have h0 : ray 0 = r9 1 p := hbase p
  have hd0 : deriv ray 0 = normal p := (hderiv p).deriv
  have hpw : p ≠ w := by
    intro heq
    have aAW : ray 0 = ray s := h0.trans ((congrArg _ heq).trans hpoint.symm)
    exact hs.1.ne (hsi ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ aAW)
  have rP :
      (ray 0 = r9 1 (min p w) ∧
        ray s = r9 1 (max p w)) ∨
      (ray 0 = r9 1 (max p w) ∧
        ray s = r9 1 (min p w)) := by
    rcases le_total p w with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact Or.inl ⟨h0, hpoint⟩
    · rw [min_eq_right h, max_eq_left h]
      exact Or.inr ⟨h0, hpoint⟩
  have agL : r9 1 '' Icc a b ⊆ frontier U := by
    rw [hfU]
    exact subset_union_left
  obtain ⟨W, Y, hW, hY, _, hpY, _, hbY, hd, hc, hfW, hfY, _, _, _, hsubW⟩ :=
    lcp hU hV hpV hbV hUV hcover cW hsub
      agL (le_min hpab.1.le hw.1) (min_lt_max.mpr hpw) (max_le hpab.2.le hw.2)
      p8 hs.1 acX.continuous hsi rP hprefix
  apply lb6 N hK hdelta aGb hq hqr hh hhq
    aqn aal aeW aed oq bAi acX hs.1 hs.2 hsi h0 hpoint
    (fun t ht => (feX hU hsub _
      (hprefix t ht)).1)
    (fun t ht => beR p t ⟨ht.1, ht.2.trans uDk⟩)
    (by rw [h0, hd0]; exact a0A p)
    (by rw [hd0]; exact bvA p)
    (by rw [hd0]; exact bvB p) yP
    (by rw [abs_lt]; constructor <;> linarith only [p8, hpab.1, hpab.2, hw.1, hw.2])
    hW hY hpY.isConnected.isPreconnected hbY hd
    (by simpa only [hfW] using hc) (hfW.trans hfY.symm) hsubW hfW
    e he normal height hbase hderiv a0A bvA bvB aq5 beR d7
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem w9p
    (P : aov) {g₀ : k5}
    (E : agj g₀) {theta epsilon : ℝ}
    (lX : 0 < theta) (a79 : theta < E.flow.base.lifetime)
    (he : 0 < epsilon) (aSk : epsilon < 1 / 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ t ∈ Icc 0 theta, ∀ x : cZ,
      c2u E.atlas E.flow t x epsilon C := by
  classical
  obtain ⟨K, hK, abY⟩ := w9q E
    ⟨lX.le, a79⟩ he aSk
  let a (p : ℝ × cZ) := acJ (E.flow.metric p.1) ‖p.2‖
  have ha : ContinuousOn a (Icc 0 theta ×ˢ K) :=
    (lRx E.flow.base lX.le a79).comp
      (continuousOn_fst.prodMk continuousOn_snd.norm)
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  obtain ⟨Y, hY⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn ha
  obtain ⟨C₀, hC₀, adJ⟩ := w9r P E lX a79
    he aSk (abs_nonneg Y)
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC t ht x
  by_cases hx : x ∈ K
  · obtain ⟨N⟩ := adJ C hC t ht x (by
      have h := hY (t, x) ⟨ht, hx⟩
      change |acJ (E.flow.metric t) ‖x‖| ≤ Y at h
      exact (le_abs_self _).trans (h.trans (le_abs_self Y)))
    exact c2u.cap N
  · exact abY x hx t ht C
end PoincareMT.lN.Uniqueness
end
