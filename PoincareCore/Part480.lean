/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part479
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oG7
    (N : ajz) {K delta r q mu alpha h : ℝ}
    (hK : N.aW9 K) (hdelta : 0 < delta) (aGb : delta < 1 / 100)
    (hq : 0 < q) (hqr : q ≤ r) (hh : 0 < h) (hhq : h ≤ q / 100)
    (aqn : N.bdL delta r) (aal : 100 * delta / q ≤ alpha)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (oq : Real.sqrt (max K 1) * q ≤ 1 / 2)
    (bAi : aAU N.metric < (1 - delta) ^ 2 * h * (q / 10))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (cW : frontier U = frontier V)
    (hsub : closure U ⊆ ap4)
    {a b l u : ℝ} (hal : a ≤ l) (hlu : l < u) (hub : u ≤ b)
    (p8 : b - a < acA) (uj : aki N.metric 1 l u = q)
    (agL : r9 1 '' Icc a b ⊆ frontier U)
    (e : d6 → d6) (he : ContDiff ℝ ∞ e)
    (normal : ℝ → d6) {height : ℝ → ℝ} (ju : Measurable height)
    {Good : Set ℝ} (aMv : MeasurableSet Good) (dAH : Good =ᵐ[volume] univ)
    (mo : ∀ p ∈ Ioo l u, p ∈ Good → 0 < height p)
    (hnonneg : ∀ p ∈ Ioo l u, 0 ≤ height p)
    (hcap : ∀ p ∈ Ioo l u, height p ≤ h)
    (hbase : ∀ p ∈ Ioo l u, e !₂[p, 0] = r9 1 p)
    (hderiv : ∀ p ∈ Ioo l u, HasDerivAt (fun t => e !₂[p, t]) (normal p) 0)
    (a0A : ∀ p ∈ Ioo l u,
      N.metric.inner (r9 1 p) (normal p) (normal p) = 1)
    (horth : ∀ p ∈ Ioo l u, N.metric.inner (r9 1 p)
      (deriv (r9 1) p) (normal p) = 0)
    (as2 : ∀ p ∈ Ioo l u, 0 < inner ℝ (r9 1 p) (normal p))
    (ow : ∀ p ∈ Ioo l u,
      N.metric.og (fun t => e !₂[p, t]) (Icc 0 (height p)))
    (acX : ∀ p ∈ Ioo l u, InjOn (fun t => e !₂[p, t]) (Icc 0 (height p)))
    (abP : ∀ p ∈ Ioo l u, ∀ t ∈ Icc 0 (height p), e !₂[p, t] ∈ closure U)
    (lU : ∀ p ∈ Ioo l u,
      aD1 N.metric N.connection 1 p ≤ alpha →
      ∀ t ∈ Ioc 0 (height p), 1 < ‖e !₂[p, t]‖)
    (kS : ∀ p ∈ Ioo l u, 0 < height p → height p < h →
      e !₂[p, height p] ∈ frontier U)
    (d7 : ∀ p ∈ Ioo l u,
      aD1 N.metric N.connection 1 p ≤ alpha →
      ∀ t ∈ Icc 0 (height p), ∀ v : d6,
        (1 - delta) ^ 2 *
          (aot N.metric 1 p ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
          N.metric.inner (e !₂[p, t])
            (fderiv ℝ e !₂[p, t] v) (fderiv ℝ e !₂[p, t] v)) :
    ∃ Z : Set ℝ, MeasurableSet Z ∧
      (∀ p ∈ Z, p ∈ Ioo l u ∧
        aD1 N.metric N.connection 1 p ≤ alpha ∧
        0 < height p ∧ height p < h) ∧
      InjOn (fun p => e !₂[p, height p]) Z ∧
      (∀ p ∈ Z, Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[p, height p])) ∧
      (∀ p ∈ Z, e !₂[p, height p] ∈ frontier U) ∧
      87 * q / 100 < ∫ p in Z, aot N.metric 1 p := by
  classical
  have hc : 0 < 1 - delta := by linarith
  have aaS : 0 < Real.sqrt (max K 1) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_right K 1))
  have hangle : Real.sqrt (max K 1) * (q / 10) ≤ Real.pi / 4 := by
    nlinarith only [oq, Real.pi_gt_three]
  have cll : q / 10 ≤ q / (400 * delta) := by
    apply (le_div_iff₀ (by positivity : 0 < 400 * delta)).mpr
    nlinarith only [mul_lt_mul_of_pos_left aGb hq, hq]
  have uPR : N.bdL delta q :=
    fun p w hpw uPS uPT => aqn p w hpw uPS (uPT.trans hqr)
  have uPU : u ≤ l + acA := by linarith only [p8, hal, hub]
  have hsmooth (p : ℝ) : ContDiff ℝ ∞ (fun t => e !₂[p, t]) := he.comp (by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id)
  have hunit (p : ℝ) (hp : p ∈ Ioo l u) (hpos : 0 < height p) :
      ∀ t ∈ Icc 0 (height p), N.metric.inner (e !₂[p, t])
        (deriv (fun s => e !₂[p, s]) t) (deriv (fun s => e !₂[p, s]) t) = 1 := by
    have hzero : N.metric.inner (e !₂[p, 0])
        (jV (n := 2) (fun t => e !₂[p, t]) 0)
        (jV (n := 2) (fun t => e !₂[p, t]) 0) = 1 := by
      rw [a4e, (hderiv p hp).deriv, hbase p hp]
      exact a0A p hp
    have hu := ery N hpos (ow p hp) Subset.rfl hzero
    simpa only [a4e] using hu
  have hfocus : ∀ p ∈ Ioo l u,
      aD1 N.metric N.connection 1 p ≤ alpha →
      ∀ w ∈ Ioo l u,
        aD1 N.metric N.connection 1 w ≤ alpha → p < w →
        (∃ t ∈ Icc 0 (height p), ∃ s ∈ Icc 0 (height w), e !₂[p, t] = e !₂[w, s]) →
        Real.cos (Real.sqrt (max K 1) * (q / 10)) *
          aki N.metric 1 p w ≤
          (Real.sin (Real.sqrt (max K 1) * (q / 10)) / Real.sqrt (max K 1)) *
            aMs N.metric N.connection 1 p w := by
    rintro p hp hk w hw hkw hpw ⟨t, ht, s, hs, heq⟩
    have htpos : 0 < t := by
      by_contra hn
      have ht0 : t = 0 := le_antisymm (le_of_not_gt hn) ht.1
      rw [ht0, hbase p hp] at heq
      by_cases hs0 : s = 0
      · rw [hs0, hbase w hw] at heq
        exact hpw.ne (cHI
          (show u - l < acA by linarith only [p8, hal, hub])
          (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hw) heq)
      have d63 := lU w hw hkw s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
      rw [← heq, bg7] at d63
      exact (lt_irrefl (1 : ℝ)) d63
    have agR : 0 < s := by
      by_contra hn
      have hs0 : s = 0 := le_antisymm (le_of_not_gt hn) hs.1
      rw [hs0, hbase w hw] at heq
      have d63 := lU p hp hk t ⟨htpos, ht.2⟩
      rw [heq, bg7] at d63
      exact (lt_irrefl (1 : ℝ)) d63
    have tO := (fLD N one_ne_zero
      hp.1.le hpw.le hw.2.le).1
    rw [uj] at tO
    apply uPV N (hsmooth p) (hsmooth w)
      hpw htpos agR
      ((acX p hp).mono (Icc_subset_Icc_right ht.2))
      ((acX w hw).mono (Icc_subset_Icc_right hs.2)) (hbase p hp) (hbase w hw) heq
      (by rw [(hderiv p hp).deriv]; exact horth p hp)
      (by rw [(hderiv w hw).deriv]; exact horth w hw)
      (fun x hx => ow p hp x ⟨hx.1, hx.2.trans ht.2⟩)
      (fun x hx => ow w hw x ⟨hx.1, hx.2.trans hs.2⟩)
      (fun x hx => hunit p hp (htpos.trans_le ht.2) x ⟨hx.1, hx.2.trans ht.2⟩)
      (fun x hx => hunit w hw (agR.trans_le hs.2) x ⟨hx.1, hx.2.trans hs.2⟩)
      (fun x hx => lU p hp hk x ⟨hx.1, hx.2.trans ht.2⟩)
      (fun x hx => lU w hw hkw x ⟨hx.1, hx.2.trans hs.2⟩)
      (by rw [(hderiv p hp).deriv]; exact as2 p hp)
      (by rw [(hderiv w hw).deriv]; exact as2 w hw)
      (by linarith only [hp.1, hw.2, hal, hub, p8])
      (tO.trans (sub_le_self _ (c0d N 1 l p hp.1.le)))
      hq hqr (ht.2.trans (hcap p hp)) (hs.2.trans (hcap w hw)) hhq
      hU hV hpV hbV hUV hcover cW hsub
    · exact (image_mono (Icc_subset_Icc (hal.trans hp.1.le) (hw.2.le.trans hub))).trans
        agL
    · intro x hx
      exact abP p hp x ⟨hx.1, hx.2.trans ht.2⟩
    · intro x hx
      exact abP w hw x ⟨hx.1, hx.2.trans hs.2⟩
    · exact hK
    · exact hdelta
    · exact aGb
    · exact aqn
    · exact aeW
    · exact aed
    · exact oq
  obtain ⟨E, _, _, _, _, hZ0, _, dAX, _, _, jko⟩ :=
    uHK N e (he.differentiable (by simp)) ju
      hlu uPU uj hdelta aGb hq uPR aal
      hh (by positivity : 0 < q / 10) aaS hangle cll bAi
      (fun p hp _ => hnonneg p hp) (fun p hp _ => acX p hp) hfocus
      (by
        intro x hx hk ht v
        have er1 : !₂[x 0, x 1] = x := by ext i; fin_cases i <;> rfl
        have hm := d7 (x 0) hx hk (x 1) ht v
        erw [er1] at hm
        simpa only [mfderiv_eq_fderiv] using! hm)
      (by
        intro x hx _ ht
        have er1 : !₂[x 0, x 1] = x := by ext i; fin_cases i <;> rfl
        simpa only [er1] using hsub (abP (x 0) hx (x 1) ht))
  let S := (Ioo l u ∩
    {p | aD1 N.metric N.connection 1 p ≤ alpha}) \ E
  let Z0 := S ∩ {p | height p < h}
  change MeasurableSet Z0 at hZ0
  change InjOn (fun p => e !₂[p, height p]) Z0 at dAX
  change 87 * q / 100 < ∫ p in Z0, aot N.metric 1 p at jko
  let Z := Z0 ∩ Good
  have hZ : MeasurableSet Z := hZ0.inter aMv
  have uPW : Z =ᵐ[volume] Z0 := inter_ae_eq_left_of_ae_eq_univ dAH
  have al5 : 87 * q / 100 < ∫ p in Z, aot N.metric 1 p := by
    rw [setIntegral_congr_set uPW]
    exact jko
  have daG (p : ℝ) (hp : p ∈ Z) : p ∈ Ioo l u ∧
      aD1 N.metric N.connection 1 p ≤ alpha ∧
      0 < height p ∧ height p < h :=
    ⟨hp.1.1.1.1, hp.1.1.1.2, mo p hp.1.1.1.1 hp.2, hp.1.2⟩
  refine ⟨Z, hZ, daG, dAX.mono inter_subset_left, ?_, ?_, al5⟩
  · intro p hp
    have hd := daG p hp
    have hi := gvh N hc
      (x := !₂[p, height p]) (by
        simpa only [Matrix.cons_val_zero] using
          d7 p hd.1 hd.2.1 (height p) ⟨hd.2.2.1.le, le_rfl⟩)
    simpa only [TangentSpace, mfderiv_eq_fderiv] using hi
  · intro p hp
    have hd := daG p hp
    exact kS p hd.1 hd.2.2.1 hd.2.2.2
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
universe u
namespace PoincareMT
theorem xlb : alX.{u} := {
  m04 := aXQ
  ordinary := jOY 3
  m11 := fOK 3
  m12 := etr 3
  m13 := cIH 3
  m14 := jEH 3
  m15 := (ipE 3).generalized
  lVk := jOZ.lVl
  dpz := lJB.dpz
}
theorem xlc : dQU.{u} :=
  xld xlb
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem xRF : c2Y.{u} := by
  refine {
    m04 := aXQ
    pOK := ?_
    m29 := PoincareMT.gxe.wWB
      (jA3 ⟨aXQ, gF0⟩)
    m30 := jOZ
  }
  intro N _ _ _ _ _ _ _ _ _ K
  exact (PoincareMT.isw
    (gF2 (N := N))).eT6 K
theorem pBl : fnM.{u} :=
  xRy xRF
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
theorem wNl :
    byI := by
  have h12 : aaM.{0} 3 :=
    etr 3
  have h13 : avd.{0} 3 :=
    cIH 3
  have h14 : cAx.{0} 3 :=
    jEH 3
  let C22 : gFi.{0} 3 :=
    Classical.choice (jOX 3)
  refine {
    dpJ := ?_
    curvature := aXQ
    dEa := fun H => flA H
    eTv := jOY 3
    dno := h12.a4h
    ev3 := h13.a4h
    bkE := h13.bkE
    exponential := ?_
    d7W := ?_
    cnb_generalized :=
      (ipE 3).generalized.uniform
    iqf := @C22.iq7
    lKH := lMN
    iqg := ?_
  }
  · intro n M _ _ _ _ _ _
    exact gAR
  · intro X _ time I G
    obtain ⟨Q⟩ := h14.conclusion X time I G
    exact ⟨Q.exponential⟩
  · intro X _ time I G O
    obtain ⟨Q⟩ := h14.conclusion X time I G
    exact Q.d7W O
  · obtain ⟨l8, hpos, hle, _short, atN⟩ :=
      jOZ.{0}.limits
    exact ⟨l8, hpos, hle, atN⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN.Uniqueness
theorem w9z
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta : ℝ}
    (lX : 0 < theta) (a79 : theta < E.flow.base.lifetime)
    (t s : ℕ → ℝ) (ht : ∀ k, t k ∈ Icc 0 theta) (hs : ∀ k, 0 < s k)
    {t₀ : ℝ} (ht₀ : t₀ < 1) (bOp : Tendsto t atTop (𝓝 t₀))
    (btU : Tendsto s atTop atTop) (m : ℕ) :
    Tendsto (fun k => iteratedDeriv m
      (aQE P E.flow.base E.apb (t k)) (s k))
      atTop (𝓝 (if m = 0 then Real.sqrt (2 * (1 - t₀)) else 0)) := by
  cases m with
  | zero =>
    have h := (Real.continuous_sqrt.tendsto (2 * (1 - t₀))).comp
      (lSV P E lX a79 t s ht hs
        ht₀ bOp btU)
    have hpos (k : ℕ) : 0 ≤ aQE P E.flow.base E.apb
        (t k) (s k) := by
      have htime : t k ∈ Ico 0 E.flow.base.lifetime :=
        ⟨(ht k).1, (ht k).2.trans_lt a79⟩
      rw [bXP P E.flow.base E.apb htime]
      exact (cTg (E.flow.base.flow.metric (t k))
        (E.apb (t k) htime) (E.flow.base.complete P htime) (hs k)).le
    simpa only [iteratedDeriv_zero, ite_true, Function.comp_def, Real.sqrt_sq (hpos _)] using h
  | succ m =>
    simpa only [Nat.add_one_ne_zero, ite_false] using
      lSU P E lX a79 t s ht btU m
theorem w9A
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta : ℝ}
    (lX : 0 < theta) (a79 : theta < E.flow.base.lifetime)
    (t s : ℕ → ℝ) (ht : ∀ k, t k ∈ Icc 0 theta) (hs : ∀ k, 0 < s k)
    {t₀ : ℝ} (ht₀ : t₀ < 1) (bOp : Tendsto t atTop (𝓝 t₀))
    (btU : Tendsto s atTop atTop) (m : ℕ) :
    Tendsto (fun k => iteratedDeriv m
      (fun r => aQE P E.flow.base E.apb (t k) r ^ 2) (s k))
      atTop (𝓝 (if m = 0 then 2 * (1 - t₀) else 0)) := by
  let f k := aQE P E.flow.base E.apb (t k)
  have nQ := w9z P E lX a79 t s ht hs
    ht₀ bOp btU
  by_cases hm : m = 0
  · subst m
    simpa only [iteratedDeriv_zero, ite_true] using
      lSV P E lX a79 t s ht hs
        ht₀ bOp btU
  · rw [if_neg hm]
    have hf (k : ℕ) : ContDiffAt ℝ m (f k) (s k) := by
      have htime : t k ∈ Ico 0 E.flow.base.lifetime :=
        ⟨(ht k).1, (ht k).2.trans_lt a79⟩
      change ContDiffAt ℝ m (aQE P E.flow.base E.apb (t k)) (s k)
      rw [bXP P E.flow.base E.apb htime]
      exact (cbY _ _ _).contDiffAt.of_le
        (by exact_mod_cast le_top (a := (m : ℕ∞)))
    have hterm (i : ℕ) (_hi : i ∈ Finset.range (m + 1)) :
        Tendsto (fun k => (m.choose i : ℝ) * iteratedDeriv i (f k) (s k) *
          iteratedDeriv (m - i) (f k) (s k)) atTop (𝓝 0) := by
      have h := ((nQ i).const_mul (m.choose i : ℝ)).mul (nQ (m - i))
      have hzero : (m.choose i : ℝ) *
          (if i = 0 then Real.sqrt (2 * (1 - t₀)) else 0) *
          (if m - i = 0 then Real.sqrt (2 * (1 - t₀)) else 0) = 0 := by
        by_cases hi0 : i = 0
        · simp only [hi0, ite_true, Nat.sub_zero, if_neg hm, mul_zero]
        · simp only [if_neg hi0, mul_zero, zero_mul]
      simpa only [hzero, f] using h
    have hsum := tendsto_finsetSum (Finset.range (m + 1)) hterm
    simp only [Finset.sum_const_zero] at hsum
    apply hsum.congr'
    apply Eventually.of_forall
    intro k
    change _ = iteratedDeriv m (fun r => f k r ^ 2) (s k)
    simpa only [pow_two] using (iteratedDeriv_fun_mul (hf k) (hf k)).symm
theorem w9B
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta : ℝ}
    (lX : 0 < theta) (a79 : theta < E.flow.base.lifetime)
    (t s : ℕ → ℝ) (ht : ∀ k, t k ∈ Icc 0 theta)
    {t₀ : ℝ} (ht₀ : t₀ < 1) (bOp : Tendsto t atTop (𝓝 t₀))
    (btU : Tendsto s atTop atTop) (m : ℕ) :
    Tendsto (fun k => iteratedDeriv m
      (fun r => aQE P E.flow.base E.apb (t k) r ^ 2) (s k))
      atTop (𝓝 (if m = 0 then 2 * (1 - t₀) else 0)) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (btU.eventually_gt_atTop 0)
  apply (tendsto_add_atTop_iff_nat n).mp
  exact w9A P E lX a79
    (fun k => t (k + n)) (fun k => s (k + n)) (fun k => ht (k + n))
    (fun k => hn (k + n) (Nat.le_add_left _ _)) ht₀
    (bOp.comp (tendsto_add_atTop_nat n)) (btU.comp (tendsto_add_atTop_nat n)) m
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem xbs
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ B : ℝ, 0 < B ∧ ∀ t, ∀ ht : t ∈ Ico 0 E.flow.base.lifetime,
      ∀ x : cZ, B ≤ (E.flow.connection t).aF x →
        B ≤ ((E.flow.metric t).edist 0 x).toReal *
          Real.sqrt ((E.flow.connection t).aF x) →
        fWx E t ht x epsilon := by
  classical
  obtain ⟨delta, hdelta, ae8⟩ := jRB P
  obtain ⟨b0r, b0s, hextract⟩ := jRk P
  let eta := min delta b0r
  have jh : 0 < eta := lt_min hdelta b0s
  obtain ⟨C, H, hC, hH, adX⟩ := ae8 eta jh (min_le_left _ _) E
  by_contra hnone
  push Not at hnone
  have ao3 (k : ℕ) := hnone (H + (k : ℝ) + 1) (by positivity)
  choose t ht x hscalar azo hbad using ao3
  have hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k))
      atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (b - H - 1)] with k hk
    linarith [hscalar k]
  have hd : Tendsto (fun k => ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k))) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (b - H - 1)] with k hk
    linarith [azo k]
  have bFZ : ∀ k, esK
      ((afJ P E t x ht hR).flow k) eta C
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
    hextract eta C jh (min_le_right _ _) hC g₀ E t x ht hR bFZ
  obtain ⟨k, hk⟩ := (xbt P E t x ht hR hd L
    A.certificate epsilon he).exists
  exact hbad (L.subsequence k) hk
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem jRR (g : RiemannianMetric 3 cZ)
    (Q : ℝ) (hQ : 0 < Q) (r : ℝ) :
    acJ (M13.ado g Q hQ) r =
      Real.sqrt Q * acJ g r := by
  change (∫ s in (0 : ℝ)..r, aUO (M13.ado g Q hQ) s) =
    Real.sqrt Q * ∫ s in (0 : ℝ)..r, aUO g s
  simp_rw [pA0]
  exact intervalIntegral.integral_const_mul _ _
theorem xes (g : RiemannianMetric 3 cZ)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    (hcomplete : mC g) (Q : ℝ) (hQ : 0 < Q) (s : ℝ) :
    avv (M13.ado g Q hQ)
      (b6S nY Q hQ)
      (cCc g hcomplete Q hQ) s =
      Real.sqrt Q * avv g nY hcomplete (s / Real.sqrt Q) := by
  let G := M13.ado g Q hQ
  let alH := b6S nY Q hQ
  let hc := cCc g hcomplete Q hQ
  let R := aAl g nY hcomplete
  let S := aAl G alH hc
  have yQ : S.symm s = R.symm (s / Real.sqrt Q) := by
    apply S.injective
    rw [OrderIso.apply_symm_apply]
    change s = acJ (M13.ado g Q hQ)
      (R.symm (s / Real.sqrt Q))
    rw [jRR]
    change s = Real.sqrt Q * R (R.symm (s / Real.sqrt Q))
    rw [OrderIso.apply_symm_apply]
    field_simp [(Real.sqrt_pos.mpr hQ).ne']
  change arC G (S.symm s) = _
  rw [yQ, iuc]
  rfl
end PoincareMT.lN.Uniqueness
namespace PoincareMT.lN.aiF
open Uniqueness
theorem fWx.original {g₀ : k5}
    {E : agj g₀} {t : ℝ}
    {ht : t ∈ Ico 0 E.flow.base.lifetime} {x : cZ} {epsilon : ℝ}
    (h : fWx E t ht x epsilon) :
    let Q := (E.flow.connection t).aF x
    let b := (Real.sqrt Q)⁻¹
    let a := acJ (E.flow.metric t) ‖x‖
    0 < a - b * epsilon⁻¹ ∧ acF epsilon 0
      (bDn (fun u => Q * avv (E.flow.metric t)
        (E.apb t ht) (E.complete t ht) (a + b * u) ^ 2) 1) := by
  let g := E.flow.metric t
  let Q := (E.flow.connection t).aF x
  let hQ := E.ahx ht x
  let G := M13.ado g Q hQ
  let alH := b6S (E.apb t ht) Q hQ
  let hc := cCc g (E.complete t ht) Q hQ
  let a := acJ g ‖x‖
  let b := (Real.sqrt Q)⁻¹
  change 0 < a - b * epsilon⁻¹ ∧ _
  change 0 < acJ G ‖x‖ - epsilon⁻¹ ∧ _ at h
  have yT : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hinner : 0 < a - b * epsilon⁻¹ := by
    have hi := h.1
    rw [jRR] at hi
    have hid : Real.sqrt Q * (a - b * epsilon⁻¹) =
        Real.sqrt Q * a - epsilon⁻¹ := by
      dsimp only [b]
      field_simp [yT.ne']
    apply (mul_pos_iff_of_pos_left yT).mp
    rw [hid]
    exact hi
  refine ⟨hinner, ?_⟩
  have heq : (fun u => avv G alH hc
      (acJ G ‖x‖ + u) ^ 2) =
      (fun u => Q * avv g (E.apb t ht)
        (E.complete t ht) (a + b * u) ^ 2) := by
    funext u
    rw [xes g (E.apb t ht) (E.complete t ht),
      jRR, mul_pow, Real.sq_sqrt hQ.le]
    congr 2
    dsimp only [a, b]
    field_simp [yT.ne']
  rw [← heq]
  exact h.2
theorem fWx.cHP {g₀ : k5}
    {E : agj g₀} {t : ℝ}
    {ht : t ∈ Ico 0 E.flow.base.lifetime} {x : cZ} {epsilon : ℝ}
    (he : 0 < epsilon) (aSk : epsilon < 1 / 2)
    (h : fWx E t ht x epsilon) :
    (E.flow.connection t).aF x *
      avv (E.flow.metric t) (E.apb t ht)
        (E.complete t ht) (acJ (E.flow.metric t) ‖x‖) ^ 2 < 4 := by
  simpa only [mul_zero, add_zero] using
    xdT he aSk h.original.2
end PoincareMT.lN.aiF
end
