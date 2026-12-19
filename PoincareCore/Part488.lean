/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part487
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
theorem uED
    (N : ajz) {K delta r q mu alpha h : ℝ}
    (hK : N.aW9 K) (hdelta : 0 < delta) (aGb : delta < 1 / 100)
    (hq : 0 < q) (hqr : 2 * q ≤ r) (hhq : h ≤ q / 100)
    (aqn : N.bdL delta r) (aal : 100 * delta / q ≤ alpha)
    (cQ : 4 * (q / 10) * alpha < 1)
    (fO : 2 * q < aki N.metric 1 0 acA)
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
    (hcap : ∀ p, height p ≤ h)
    (hinterior : ∀ p, ∀ t ∈ Ioo 0 (height p), 1 < ‖e !₂[p, t]‖ ∧ ‖e !₂[p, t]‖ < 2)
    (beR : ∀ p, N.metric.og (fun t => e !₂[p, t]) (Icc 0 (height p)))
    (d7 : ∀ p, aD1 N.metric N.connection 1 p ≤ alpha →
      ∀ t ∈ Icc 0 (height p), ∀ v : d6,
        (1 - delta) ^ 2 *
          (aot N.metric 1 p ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
          N.metric.inner (e !₂[p, t])
            (fderiv ℝ e !₂[p, t] v) (fderiv ℝ e !₂[p, t] v))
    {a : ℝ} (ha : aD1 N.metric N.connection 1 a ≤ alpha) :
    InjOn (fun t => e !₂[a, t]) (Icc 0 (height a)) := by
  have uLn : 0 < alpha := (div_pos (mul_pos (by norm_num) hdelta) hq).trans_le aal
  obtain ⟨l, u, hla, hau, p8, o8, kq⟩ :=
    uHO N
      (ha.trans_lt (by linarith only [uLn] : alpha < 2 * alpha))
      (sub_pos.mpr fO)
  have aaS : 0 < Real.sqrt (max K 1) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_right K 1))
  have hangle : Real.sqrt (max K 1) * (q / 10) ≤ Real.pi / 4 := by
    nlinarith only [oq, Real.pi_gt_three]
  have aFj : 2 * (q / 10) * (2 * alpha) < 1 := by nlinarith only [cQ]
  have aeP (p A : ℝ) (hA : A < h)
      (lU : ∀ t ∈ Ioc 0 A, 1 < ‖e !₂[p, t]‖ ∧ ‖e !₂[p, t]‖ < 2) :
      A ≤ height p := by
    by_contra hn
    have hlt : height p < A := lt_of_not_ge hn
    have hi := lU (height p) ⟨(aq5 p).1, hlt.le⟩
    rcases (aq5 p).2 with heq | heq | heq
    · linarith only [heq, hlt, hA]
    · rw [heq] at hi
      exact (lt_irrefl (1 : ℝ)) hi.1
    · rw [heq] at hi
      exact (lt_irrefl (2 : ℝ)) hi.2
  have aj4 (p w : ℝ) (hp : p ∈ Ioo l u) (hw : w ∈ Ioo l u) (hpw : p < w)
      (A B : ℝ) (hA : A ∈ Ioo 0 h) (hB : B ∈ Ioo 0 h)
      (hiA : InjOn (fun t => e !₂[p, t]) (Icc 0 A))
      (hiB : InjOn (fun t => e !₂[w, t]) (Icc 0 B))
      (d7i : ∀ t ∈ Ioc 0 A, 1 < ‖e !₂[p, t]‖ ∧ ‖e !₂[p, t]‖ < 2)
      (dAO : ∀ t ∈ Ioc 0 B, 1 < ‖e !₂[w, t]‖ ∧ ‖e !₂[w, t]‖ < 2) :
      e !₂[p, A] ≠ e !₂[w, B] := by
    intro nZ
    have hfocus := oEn N
      hK hdelta aGb hq hqr hhq aqn aal aeW aed oq bAi
      e he normal height hbase hderiv a0A bvA bvB aq5 beR d7
      hpw (by linarith only [p8, hp.1, hw.2]) hA.2.le hB.2.le
      (aeP p A hA.2 d7i) (aeP w B hB.2 dAO) hiA hiB
      (fun t ht => ⟨(d7i t ht).1, (d7i t ht).2.le⟩)
      (fun t ht => ⟨(dAO t ht).1, (dAO t ht).2.le⟩)
      ⟨A, ⟨hA.1.le, le_rfl⟩, B, ⟨hB.1.le, le_rfl⟩, nZ⟩
    have uj := (fLD N one_ne_zero
      hp.1.le hpw.le hw.2.le).1
    have hleft := c0d N 1 l p hp.1.le
    exact uHB N hpw (by positivity) aaS hangle aFj
      (fun x hx => kq x ⟨hp.1.le.trans hx.1, hx.2.trans hw.2.le⟩)
      (by linarith only [uj, hleft, o8]) hfocus
  have hreg : ∀ t ∈ Icc 0 (height a),
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[a, t]) := by
    intro t ht
    have hc : 0 < 1 - delta := by linarith only [aGb]
    have hi := gvh N hc
      (x := !₂[a, t]) (by
        simpa only [Matrix.cons_val_zero] using d7 a ha t ht)
    simpa only [TangentSpace, mfderiv_eq_fderiv] using hi
  apply uLo he hbase (aq5 a).1 (hcap a)
    (by rw [(hderiv a).deriv]; exact bvB a) (hinterior a) hreg isOpen_Ioo ⟨hla, hau⟩
  intro p hp w hw hpw A hA B hB hiA hiB d7i dAO
  rcases lt_or_gt_of_ne hpw with hpw | hwp
  · exact aj4 p w hp hw hpw A B hA hB hiA hiB d7i dAO
  · exact (aj4 w p hw hp hwp B A hB hA hiB hiA dAO d7i).symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
theorem w2C (P : aov) :
    eOw := by
  refine ⟨?_⟩
  intro g₀ E
  have hunique (G : ao0 g₀) (t : ℝ)
      (ht : t ∈ Set.Ico 0 E.flow.base.lifetime ∩ Set.Ico 0 G.lifetime) :=
    E.w2D P.curvature G ht
  refine ⟨{
    aNY := E.aNY
    complete := E.complete
    pn8 := ?_
    pn9 := fun G t ht => hunique G.base t ht
    poa := hunique
    clO := E.pxy P
    canonical := lN.Uniqueness.w2E P E
  }⟩
  intro G
  exact E.flow.w2F G (fun t ht => hunique G.base t ht)
end PoincareMT
end
