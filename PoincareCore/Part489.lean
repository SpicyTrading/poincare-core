/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part488
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uCu
    (N : ajz) {K delta r q mu alpha h : ℝ}
    (hK : N.aW9 K) (hdelta : 0 < delta) (aGb : delta < 1 / 100)
    (hq : 0 < q) (hqr : 2 * q ≤ r) (hh : 0 < h) (hhq : h ≤ q / 100)
    (aqn : N.bdL delta r) (aal : 100 * delta / q ≤ alpha)
    (cQ : 4 * (q / 10) * alpha < 1)
    (cll : q / 10 ≤ 3 * q / (1600 * delta))
    (fO : 2 * q < aki N.metric 1 0 acA)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (oq : Real.sqrt (max K 1) * q ≤ 1 / 2)
    (bAi : aAU N.metric < (1 - delta) ^ 2 * h * (q / 10))
    (e : d6 → d6) (he : ContDiff ℝ ∞ e)
    (normal : ℝ → d6) (height : ℝ → ℝ) (ju : Measurable height)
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
    (himage : ∀ p, ∀ t ∈ Icc 0 (height p), e !₂[p, t] ∈ ap4)
    (beR : ∀ p, N.metric.og (fun t => e !₂[p, t]) (Icc 0 (height p)))
    (d7 : ∀ p, aD1 N.metric N.connection 1 p ≤ alpha →
      ∀ t ∈ Icc 0 (height p), ∀ v : d6,
        (1 - delta) ^ 2 *
          (aot N.metric 1 p ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
          N.metric.inner (e !₂[p, t])
            (fderiv ℝ e !₂[p, t] v) (fderiv ℝ e !₂[p, t] v)) :
    (3 / 4 : ℝ) * aki N.metric 1 0 acA <
      aki N.metric 2 0 acA := by
  classical
  have bov : delta < 1 := aGb.trans (by norm_num)
  have acX (p : ℝ) (hp : aD1 N.metric N.connection 1 p ≤ alpha) :
      InjOn (fun t => e !₂[p, t]) (Icc 0 (height p)) :=
    uED N hK hdelta aGb hq hqr hhq aqn aal
      cQ fO aeW aed oq bAi e he normal height hbase hderiv
      a0A bvA bvB aq5 hcap hinterior beR d7 hp
  obtain ⟨Good, aMv, _, dAH, _, _, a95⟩ :=
    lb4 e he
      (bqB 1) MeasurableSet.univ
  have hinner (p : ℝ) (hp : p ∈ Ico (0 : ℝ) acA)
      (hk : aD1 N.metric N.connection 1 p ≤ alpha)
      (hg : p ∈ Good) : ‖e !₂[p, height p]‖ ≠ 1 :=
    uCI N hK hdelta aGb hq hqr hh hhq
      aqn aal aeW aed oq bAi e he normal height hbase hderiv
      a0A bvA bvB aq5 beR d7 hp hk (hcap p) (hinterior p)
      (acX p hk) (a95 p hg)
  let H : ℝ → ℝ := Good.piecewise height 0
  have hH : Measurable H := ju.piecewise aMv measurable_const
  have bRP (p : ℝ) : 0 ≤ H p := by
    by_cases hp : p ∈ Good <;> simp only [H, piecewise, hp, ite_true, ite_false,
      Pi.zero_apply]
    · exact (aq5 p).1.le
    · exact le_rfl
  have bqD (p : ℝ) : H p ≤ height p := by
    by_cases hp : p ∈ Good <;> simp only [H, piecewise, hp, ite_true, ite_false,
      Pi.zero_apply]
    · exact le_rfl
    · exact (aq5 p).1.le
  have oEm (p : ℝ) (hp : p ∈ Ico (0 : ℝ) acA)
      (hk : aD1 N.metric N.connection 1 p ≤ alpha) :
      ∀ t ∈ Ioc 0 (H p), 1 < ‖e !₂[p, t]‖ ∧ ‖e !₂[p, t]‖ ≤ 2 := by
    intro t ht
    have hg : p ∈ Good := by
      by_contra hn
      have hzero : H p = 0 := by simp only [H, piecewise, hn, ite_false, Pi.zero_apply]
      linarith only [ht.1, ht.2, hzero]
    have a0p : t ≤ height p := ht.2.trans (bqD p)
    rcases lt_or_eq_of_le a0p with hlt | heq
    · exact ⟨(hinterior p t ⟨ht.1, hlt⟩).1, (hinterior p t ⟨ht.1, hlt⟩).2.le⟩
    · subst t
      have hi := himage p (height p) ⟨(aq5 p).1.le, le_rfl⟩
      exact ⟨lt_of_le_of_ne hi.1 (Ne.symm (hinner p hp hk hg)), hi.2⟩
  have jh (x : d6) : !₂[x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  have aMg (x : d6)
      (hxk : aD1 N.metric N.connection 1 (x 0) ≤ alpha)
      (hxt : x 1 ∈ Icc 0 (H (x 0))) (v : d6) :
      (1 - delta) ^ 2 *
          (aot N.metric 1 (x 0) ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
        N.metric.inner (e x) (mfderiv (𝓡 2) (𝓡 2) e x v)
          (mfderiv (𝓡 2) (𝓡 2) e x v) := by
    have hm := d7 (x 0) hxk (x 1) ⟨hxt.1, hxt.2.trans (bqD (x 0))⟩ v
    change (1 - delta) ^ 2 *
        (aot N.metric 1 (x 0) ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
      N.metric.jd (e !₂[x 0, x 1])
        (fderiv ℝ e !₂[x 0, x 1] v) (fderiv ℝ e !₂[x 0, x 1] v) at hm
    simp only [TangentSpace, mfderiv_eq_fderiv]
    change (1 - delta) ^ 2 *
        (aot N.metric 1 (x 0) ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
      N.metric.jd (e x) (fderiv ℝ e x v) (fderiv ℝ e x v)
    simpa only [jh] using hm
  have hreg (p : ℝ) (hp : aD1 N.metric N.connection 1 p ≤ alpha) :
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[p, H p]) := by
    have hi := gvh N (sub_pos.mpr bov)
      (x := !₂[p, H p]) (by
        simpa only [Matrix.cons_val_zero] using
          d7 p hp (H p) ⟨bRP p, bqD p⟩)
    simpa only [TangentSpace, mfderiv_eq_fderiv] using hi
  apply uEE N e he hH bRP
    aMv dAH hdelta aGb hq (by linarith only [hq, fO])
    (fun p w hpw hwP hl => aqn p w hpw hwP (hl.trans (by linarith only [hq, hqr])))
    aal hh (by positivity) (Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_right K 1)))
    (by nlinarith only [oq, Real.pi_gt_three]) cll bAi
    (fun p _ hp => (acX p hp).mono (Icc_subset_Icc_right (bqD p)))
    ?_ (fun x _ hxk hxt => aMg x hxk hxt) ?_ (fun p _ hp _ => hreg p hp) ?_
  · intro p hp hpk w hw hwk hpw nZ
    have hf := oEn N
      hK hdelta aGb hq hqr hhq aqn aal aeW aed oq bAi
      e he normal height hbase hderiv a0A bvA bvB aq5 beR d7
      hpw (by linarith only [hp.1, hw.2])
      ((bqD p).trans (hcap p)) ((bqD w).trans (hcap w))
      (bqD p) (bqD w)
      ((acX p hpk).mono (Icc_subset_Icc_right (bqD p)))
      ((acX w hwk).mono (Icc_subset_Icc_right (bqD w)))
      (oEm p hp hpk) (oEm w hw hwk) nZ
    exact hf.imp And.right And.right
  · intro x _ _ ht
    simpa only [jh] using himage (x 0) (x 1) ⟨ht.1, ht.2.trans (bqD (x 0))⟩
  · intro p hp hpk ht hg
    have aYL : H p = height p := by simp only [H, piecewise, hg, ite_true]
    rw [aYL] at ht ⊢
    rcases (aq5 p).2 with hlast | hi | ho
    · exact (ht.ne hlast).elim
    · exact (hinner p hp hpk hg hi).elim
    · exact ho
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
namespace PoincareMT
theorem w2z : aov := by
  obtain ⟨l8, hpos, cQ, _short, long⟩ :=
    jOZ.limits
  refine {
    curvature := aXQ
    w2A := ?_
    dEa := fun H => flA H
    a4h := (cIH 3).a4h
    bkE := (cIH 3).bkE
    jQP := lMN
    iqg := ⟨l8, hpos, cQ, long⟩
  }
  intro M _ _ _ _ _ _
  exact (gAR (n := 2) (M := M)).2.1
theorem w2B :
    eOw :=
  w2C w2z
end PoincareMT
end
