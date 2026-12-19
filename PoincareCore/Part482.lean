/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part481
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uQa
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
    {beta : ℝ → d6} (aam : ContDiff ℝ ∞ beta)
    {T : ℝ} (hT : 0 < T) (hTh : T ≤ h) (fL3 : InjOn beta (Icc 0 T))
    (rP : (beta 0 = r9 1 a ∧
        beta T = r9 1 b) ∨
      (beta 0 = r9 1 b ∧ beta T = r9 1 a))
    (jyw : ∀ t ∈ Ioo 0 T, 1 < ‖beta t‖)
    (lg7 : N.metric.og beta (Icc 0 T))
    (lg8 : N.metric.inner (beta 0) (deriv beta 0) (deriv beta 0) = 1)
    (hfU : frontier U = r9 1 '' Icc a b ∪ beta '' Icc 0 T)
    (e : d6 → d6) (he : ContDiff ℝ ∞ e)
    (normal : ℝ → d6) (bhd : ℝ → ℝ)
    (hbase : ∀ p ∈ Ioo a b, e !₂[p, 0] = r9 1 p)
    (hderiv : ∀ p ∈ Ioo a b, HasDerivAt (fun t => e !₂[p, t]) (normal p) 0)
    (a0A : ∀ p ∈ Ioo a b,
      N.metric.inner (r9 1 p) (normal p) (normal p) = 1)
    (horth : ∀ p ∈ Ioo a b, N.metric.inner (r9 1 p)
      (deriv (r9 1) p) (normal p) = 0)
    (as2 : ∀ p ∈ Ioo a b, 0 < inner ℝ (r9 1 p) (normal p))
    (aq5 : ∀ p ∈ Ioo a b, 0 < bhd p ∧
      (bhd p = h ∨ ‖e !₂[p, bhd p]‖ = 1 ∨
        ‖e !₂[p, bhd p]‖ = 2))
    (ow : ∀ p ∈ Ioo a b,
      N.metric.og (fun t => e !₂[p, t]) (Icc 0 (bhd p)))
    (d7 : ∀ p ∈ Ioo a b,
      aD1 N.metric N.connection 1 p ≤ alpha →
      ∀ t ∈ Icc 0 (bhd p), ∀ v : d6,
        (1 - delta) ^ 2 *
          (aot N.metric 1 p ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
          N.metric.inner (e !₂[p, t])
            (fderiv ℝ e !₂[p, t] v) (fderiv ℝ e !₂[p, t] v)) :
    ∃ p ∈ Ioo l u, ∃ w ∈ Icc a b, ∃ s ∈ Ioc 0 h,
      s ≤ bhd p ∧ InjOn (fun t => e !₂[p, t]) (Icc 0 s) ∧
      (∀ t ∈ Ioo 0 s, e !₂[p, t] ∈ U) ∧ e !₂[p, s] = r9 1 w ∧
      LinearIndependent ℝ
        (![deriv (r9 1) w, deriv (fun t => e !₂[p, t]) s] :
          Fin 2 → d6) := by
  classical
  have hab : a < b := hal.trans_lt (hlu.trans_le hub)
  have hlocal : Ioo l u ⊆ Ioo a b := fun _ hp => ⟨hal.trans_lt hp.1, hp.2.trans_le hub⟩
  have hc : 0 < 1 - delta := by linarith
  have cQ : max K 0 * aAU N.metric < Real.pi := by
    have abK := mul_le_mul_of_nonneg_left aeW.le (le_max_right K 0)
    linarith [Real.pi_pos]
  have bte := cHI p8
  have agL : r9 1 '' Icc a b ⊆ frontier U := by
    rw [hfU]
    exact subset_union_left
  have kO : ∀ p ∈ Ioo a b, r9 1 p ∉ beta '' Icc 0 T := by
    rintro p hp ⟨t, ht, hpoint⟩
    have hpa : r9 1 p ≠ r9 1 a := by
      intro heq
      exact hp.1.ne' (bte (Ioo_subset_Icc_self hp) ⟨le_rfl, hab.le⟩ heq)
    have hpb : r9 1 p ≠ r9 1 b := by
      intro heq
      exact hp.2.ne (bte (Ioo_subset_Icc_self hp) ⟨hab.le, le_rfl⟩ heq)
    by_cases ht0 : t = 0
    · subst t
      rcases rP with h | h
      · exact hpa (hpoint.symm.trans h.1)
      · exact hpb (hpoint.symm.trans h.1)
    by_cases htT : t = T
    · subst t
      rcases rP with h | h
      · exact hpb (hpoint.symm.trans h.2)
      · exact hpa (hpoint.symm.trans h.2)
    have hn := jyw t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htT⟩
    rw [hpoint, bg7] at hn
    exact (lt_irrefl (1 : ℝ)) hn
  obtain ⟨f, hf, _, kS, acX⟩ :=
    oG6 N hK cQ bte
      (isCompact_Icc.image aam.continuous) kO hU hV hpV hbV hUV hcover
      hfU cW.symm hsub e he normal hbase hderiv as2 a0A hh bhd aq5 ow
  obtain ⟨Good, aMv, _, dAH, _, _, a95⟩ :=
    lb4 e he
      (bqB 1) MeasurableSet.univ
  let H : ℝ → ℝ := Good.piecewise f 0
  have hH : Measurable H := hf.piecewise aMv measurable_const
  have aYL (p : ℝ) (hp : p ∈ Good) : H p = f p := piecewise_eq_of_mem Good f 0 hp
  have a92 (p : ℝ) (hp : p ∉ Good) : H p = 0 := piecewise_eq_of_notMem Good f 0 hp
  have bRP (p : ℝ) (hp : p ∈ Ioo a b) : 0 ≤ H p := by
    by_cases hg : p ∈ Good
    · rw [aYL p hg]
      exact (kS p hp).1.le
    · rw [a92 p hg]
  have bEw (p : ℝ) (hp : p ∈ Ioo a b) : H p ≤ f p := by
    by_cases hg : p ∈ Good
    · rw [aYL p hg]
    · rw [a92 p hg]
      exact (kS p hp).1.le
  have cQ2 (p : ℝ) (hp : p ∈ Ioo a b) : H p ≤ bhd p :=
    (bEw p hp).trans (kS p hp).2.2.1
  have dAW (p : ℝ) (hp : p ∈ Ioo a b) : H p ≤ h :=
    (bEw p hp).trans (kS p hp).2.1
  have iaP (p t : ℝ) (ht : 0 < t) (htH : t ≤ H p) : p ∈ Good := by
    by_contra hp
    rw [a92 p hp] at htH
    exact (not_lt_of_ge htH) ht
  have hprefix (p : ℝ) (hp : p ∈ Ioo a b) {s : ℝ} (hs : s ≤ H p) :
      ∀ t ∈ Ioo 0 s, e !₂[p, t] ∈ U := by
    intro t ht
    exact (kS p hp).2.2.2.1 t ⟨ht.1, ht.2.trans_le (hs.trans (bEw p hp))⟩
  have hclosed (p : ℝ) (hp : p ∈ Ioo a b) (t : ℝ) (ht : t ∈ Icc 0 (H p)) :
      e !₂[p, t] ∈ closure U := by
    by_cases ht0 : t = 0
    · rw [ht0, hbase p hp]
      exact frontier_subset_closure (agL (mem_image_of_mem _ (Ioo_subset_Icc_self hp)))
    by_cases htf : t = f p
    · rw [htf]
      exact (kS p hp).2.2.2.2.1
    exact subset_closure ((kS p hp).2.2.2.1 t
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne (ht.2.trans (bEw p hp)) htf⟩)
  have lf3 : ∀ t ∈ Icc 0 T,
      N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1 := by
    have hu := ery N hT lg7 Subset.rfl
      (by simpa only [a4e] using lg8)
    simpa only [a4e] using hu
  by_contra hno
  apply uPP N hK hdelta aGb hq hqr hh hhq
    aqn aal aeW aed oq bAi hU hV hpV hbV hUV hcover cW hsub
    hal hlu hub p8 uj aam hT.le hTh fL3 lf3 hfU e he normal hH
    aMv dAH
    (fun p hp hg => by rw [aYL p hg]; exact (kS p (hlocal hp)).1)
    (fun p hp => bRP p (hlocal hp)) (fun p hp => dAW p (hlocal hp))
    (fun p hp => hbase p (hlocal hp)) (fun p hp => hderiv p (hlocal hp))
    (fun p hp => a0A p (hlocal hp)) (fun p hp => horth p (hlocal hp))
    (fun p hp => as2 p (hlocal hp))
    (fun p hp t ht => ow p (hlocal hp) t ⟨ht.1, ht.2.trans (cQ2 p (hlocal hp))⟩)
    (fun p hp => (acX p (hlocal hp)).mono (Icc_subset_Icc_right (bEw p (hlocal hp))))
    (fun p hp => hclosed p (hlocal hp))
  · intro p hp hk t ht
    have hpP := hlocal hp
    have hnle : 1 ≤ ‖e !₂[p, t]‖ := (hsub (hclosed p hpP t ⟨ht.1.le, ht.2⟩)).1
    by_contra hn
    have hnorm : ‖e !₂[p, t]‖ = 1 := le_antisymm (le_of_not_gt hn) hnle
    have hnot : e !₂[p, t] ∉ U := by
      intro hu
      have hs := (feX hU hsub _ hu).1
      rw [hnorm] at hs
      exact (lt_irrefl (1 : ℝ)) hs
    have afW : e !₂[p, t] ∈ frontier U := by
      rw [frontier, hU.interior_eq]
      exact ⟨hclosed p hpP t ⟨ht.1.le, ht.2⟩, hnot⟩
    have hpoint : ∃ w ∈ Icc a b, e !₂[p, t] = r9 1 w := by
      rw [hfU] at afW
      rcases afW with ⟨w, hw, heq⟩ | ⟨s, hs, heq⟩
      · exact ⟨w, hw, heq.symm⟩
      by_cases hs0 : s = 0
      · subst s
        rcases rP with hd | hd
        · exact ⟨a, ⟨le_rfl, hab.le⟩, heq.symm.trans hd.1⟩
        · exact ⟨b, ⟨hab.le, le_rfl⟩, heq.symm.trans hd.1⟩
      by_cases hsT : s = T
      · subst s
        rcases rP with hd | hd
        · exact ⟨b, ⟨hab.le, le_rfl⟩, heq.symm.trans hd.2⟩
        · exact ⟨a, ⟨le_rfl, hab.le⟩, heq.symm.trans hd.2⟩
      have oIR := jyw s
        ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hsT⟩
      rw [heq, hnorm] at oIR
      exact ((lt_irrefl (1 : ℝ)) oIR).elim
    obtain ⟨w, hw, hpoint⟩ := hpoint
    have l7 : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[p, t]) := by
      have hi := gvh N hc
        (x := !₂[p, t]) (by
          simpa only [Matrix.cons_val_zero] using
            d7 p hpP hk t ⟨ht.1.le, ht.2.trans (cQ2 p hpP)⟩)
      simpa only [TangentSpace, mfderiv_eq_fderiv] using hi
    have hind : LinearIndependent ℝ
        (![deriv (r9 1) w, deriv (fun s => e !₂[p, s]) t] :
          Fin 2 → d6) := by
      rw [lb3 (he.differentiable (by simp) !₂[p, t])]
      exact a95 p (iaP p t ht.1 ht.2) t w hpoint l7
    exact hno ⟨p, hp, w, hw, t, ⟨ht.1, ht.2.trans (dAW p hpP)⟩,
      ht.2.trans (cQ2 p hpP),
      (acX p hpP).mono (Icc_subset_Icc_right (ht.2.trans (bEw p hpP))),
      hprefix p hpP ht.2, hpoint, hind⟩
  · intro p hp hpos hlt
    have hg := iaP p (H p) hpos le_rfl
    have hd := kS p (hlocal hp)
    rw [aYL p hg] at hlt ⊢
    exact hd.2.2.2.2.2.resolve_left hlt.ne
  · intro p hp hk t ht
    exact d7 p (hlocal hp) hk t ⟨ht.1, ht.2.trans (cQ2 p (hlocal hp))⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle Matrix
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uDl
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
    (normal : ℝ → d6) (bhd : ℝ → ℝ)
    (hbase : ∀ p ∈ Ioo a b, e !₂[p, 0] = r9 1 p)
    (hderiv : ∀ p ∈ Ioo a b, HasDerivAt (fun t => e !₂[p, t]) (normal p) 0)
    (a0A : ∀ p ∈ Ioo a b,
      N.metric.inner (r9 1 p) (normal p) (normal p) = 1)
    (horth : ∀ p ∈ Ioo a b, N.metric.inner (r9 1 p)
      (deriv (r9 1) p) (normal p) = 0)
    (as2 : ∀ p ∈ Ioo a b, 0 < inner ℝ (r9 1 p) (normal p))
    (aq5 : ∀ p ∈ Ioo a b, 0 < bhd p ∧
      (bhd p = h ∨ ‖e !₂[p, bhd p]‖ = 1 ∨
        ‖e !₂[p, bhd p]‖ = 2))
    (ow : ∀ p ∈ Ioo a b,
      N.metric.og (fun t => e !₂[p, t]) (Icc 0 (bhd p)))
    (d7 : ∀ p ∈ Ioo a b,
      aD1 N.metric N.connection 1 p ≤ alpha →
      ∀ t ∈ Icc 0 (bhd p), ∀ v : d6,
        (1 - delta) ^ 2 *
          (aot N.metric 1 p ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
          N.metric.inner (e !₂[p, t])
            (fderiv ℝ e !₂[p, t] v) (fderiv ℝ e !₂[p, t] v)) :
    ∃ p ∈ Ioo l u, ∃ w ∈ Icc a b, ∃ s ∈ Ioc 0 h,
      s ≤ bhd p ∧ InjOn (fun t => e !₂[p, t]) (Icc 0 s) ∧
      (∀ t ∈ Ioo 0 s, e !₂[p, t] ∈ U) ∧ e !₂[p, s] = r9 1 w ∧
      LinearIndependent ℝ
        (![deriv (r9 1) w, deriv (fun t => e !₂[p, t]) s] :
          Fin 2 → d6) := by
  classical
  have hab : a < b := hal.trans_lt (hlu.trans_le hub)
  have hlocal : Ioo l u ⊆ Ioo a b := fun _ hp => ⟨hal.trans_lt hp.1, hp.2.trans_le hub⟩
  have hc : 0 < 1 - delta := by linarith
  have cQ : max K 0 * aAU N.metric < Real.pi := by
    have abK := mul_le_mul_of_nonneg_left aeW.le (le_max_right K 0)
    linarith [Real.pi_pos]
  have bte := cHI p8
  have agL : r9 1 '' Icc a b ⊆ frontier U := by
    rw [hfU]
    exact subset_union_left
  have jxX {gamma : ℝ → d6} {T x : ℝ}
      (hstart : gamma 0 = r9 1 x)
      (lU : ∀ t ∈ Ioc 0 T, 1 < ‖gamma t‖)
      {z : d6} (hz : z ∈ gamma '' Icc 0 T) (hn : ‖z‖ = 1) :
      z = r9 1 x := by
    obtain ⟨t, ht, heq⟩ := hz
    by_cases ht0 : t = 0
    · subst t
      exact heq.symm.trans hstart
    have hgt := lU t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
    rw [heq, hn] at hgt
    exact ((lt_irrefl (1 : ℝ)) hgt).elim
  have kO : ∀ p ∈ Ioo a b, r9 1 p ∉
      bch '' Icc 0 A ∪ bi3 '' Icc 0 B := by
    intro p hp hmem
    rcases hmem with hm | hm
    · have hp0 := jxX d6R fK6 hm (bg7 p)
      exact hp.1.ne' (bte (Ioo_subset_Icc_self hp) ⟨le_rfl, hab.le⟩ hp0)
    · have hp0 := jxX fK5 jwT hm (bg7 p)
      exact hp.2.ne (bte (Ioo_subset_Icc_self hp) ⟨hab.le, le_rfl⟩ hp0)
  obtain ⟨f, hf, _, kS, acX⟩ :=
    oG6 N hK cQ bte
      ((isCompact_Icc.image d6Q.continuous).union
        (isCompact_Icc.image jwS.continuous)) kO hU hV hpV hbV hUV hcover
      hfU cW.symm hsub e he normal hbase hderiv as2 a0A hh bhd aq5 ow
  obtain ⟨Good, aMv, _, dAH, _, _, a95⟩ :=
    lb4 e he
      (bqB 1) MeasurableSet.univ
  let H : ℝ → ℝ := Good.piecewise f 0
  have hH : Measurable H := hf.piecewise aMv measurable_const
  have aYL (p : ℝ) (hp : p ∈ Good) : H p = f p := piecewise_eq_of_mem Good f 0 hp
  have a92 (p : ℝ) (hp : p ∉ Good) : H p = 0 := piecewise_eq_of_notMem Good f 0 hp
  have bRP (p : ℝ) (hp : p ∈ Ioo a b) : 0 ≤ H p := by
    by_cases hg : p ∈ Good
    · rw [aYL p hg]
      exact (kS p hp).1.le
    · rw [a92 p hg]
  have bEw (p : ℝ) (hp : p ∈ Ioo a b) : H p ≤ f p := by
    by_cases hg : p ∈ Good
    · rw [aYL p hg]
    · rw [a92 p hg]
      exact (kS p hp).1.le
  have cQ2 (p : ℝ) (hp : p ∈ Ioo a b) : H p ≤ bhd p :=
    (bEw p hp).trans (kS p hp).2.2.1
  have dAW (p : ℝ) (hp : p ∈ Ioo a b) : H p ≤ h :=
    (bEw p hp).trans (kS p hp).2.1
  have iaP (p t : ℝ) (ht : 0 < t) (htH : t ≤ H p) : p ∈ Good := by
    by_contra hp
    rw [a92 p hp] at htH
    exact (not_lt_of_ge htH) ht
  have hprefix (p : ℝ) (hp : p ∈ Ioo a b) {s : ℝ} (hs : s ≤ H p) :
      ∀ t ∈ Ioo 0 s, e !₂[p, t] ∈ U := by
    intro t ht
    exact (kS p hp).2.2.2.1 t ⟨ht.1, ht.2.trans_le (hs.trans (bEw p hp))⟩
  have hclosed (p : ℝ) (hp : p ∈ Ioo a b) (t : ℝ) (ht : t ∈ Icc 0 (H p)) :
      e !₂[p, t] ∈ closure U := by
    by_cases ht0 : t = 0
    · rw [ht0, hbase p hp]
      exact frontier_subset_closure (agL (mem_image_of_mem _ (Ioo_subset_Icc_self hp)))
    by_cases htf : t = f p
    · rw [htf]
      exact (kS p hp).2.2.2.2.1
    exact subset_closure ((kS p hp).2.2.2.1 t
      ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne (ht.2.trans (bEw p hp)) htf⟩)
  by_contra hno
  apply uMa N hK hdelta aGb hq hqr hh hhq
    aqn aal aeW aed oq bAi hU hV hpV hbV hUV hcover cW hsub
    hal hlu hub p8 uj d6Q jwS hA hB hAh hBh b5E fK4
    a6p a8I hfU e he normal hH
    aMv dAH
    (fun p hp hg => by rw [aYL p hg]; exact (kS p (hlocal hp)).1)
    (fun p hp => bRP p (hlocal hp)) (fun p hp => dAW p (hlocal hp))
    (fun p hp => hbase p (hlocal hp)) (fun p hp => hderiv p (hlocal hp))
    (fun p hp => a0A p (hlocal hp)) (fun p hp => horth p (hlocal hp))
    (fun p hp => as2 p (hlocal hp))
    (fun p hp t ht => ow p (hlocal hp) t ⟨ht.1, ht.2.trans (cQ2 p (hlocal hp))⟩)
    (fun p hp => (acX p (hlocal hp)).mono (Icc_subset_Icc_right (bEw p (hlocal hp))))
    (fun p hp => hclosed p (hlocal hp))
  · intro p hp hk t ht
    have hpP := hlocal hp
    have hnle : 1 ≤ ‖e !₂[p, t]‖ := (hsub (hclosed p hpP t ⟨ht.1.le, ht.2⟩)).1
    by_contra hn
    have hnorm : ‖e !₂[p, t]‖ = 1 := le_antisymm (le_of_not_gt hn) hnle
    have hnot : e !₂[p, t] ∉ U := by
      intro hu
      have hs := (feX hU hsub _ hu).1
      rw [hnorm] at hs
      exact (lt_irrefl (1 : ℝ)) hs
    have afW : e !₂[p, t] ∈ frontier U := by
      rw [frontier, hU.interior_eq]
      exact ⟨hclosed p hpP t ⟨ht.1.le, ht.2⟩, hnot⟩
    have hpoint : ∃ w ∈ Icc a b, e !₂[p, t] = r9 1 w := by
      rw [hfU] at afW
      rcases afW with ⟨w, hw, heq⟩ | kH
      · exact ⟨w, hw, heq.symm⟩
      rcases kH with hs | hs
      · exact ⟨a, ⟨le_rfl, hab.le⟩, jxX d6R fK6 hs hnorm⟩
      · exact ⟨b, ⟨hab.le, le_rfl⟩, jxX fK5 jwT hs hnorm⟩
    obtain ⟨w, hw, hpoint⟩ := hpoint
    have l7 : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e !₂[p, t]) := by
      have hi := gvh N hc
        (x := !₂[p, t]) (by
          simpa only [Matrix.cons_val_zero] using
            d7 p hpP hk t ⟨ht.1.le, ht.2.trans (cQ2 p hpP)⟩)
      simpa only [TangentSpace, mfderiv_eq_fderiv] using hi
    have hind : LinearIndependent ℝ
        (![deriv (r9 1) w, deriv (fun s => e !₂[p, s]) t] :
          Fin 2 → d6) := by
      rw [lb3 (he.differentiable (by simp) !₂[p, t])]
      exact a95 p (iaP p t ht.1 ht.2) t w hpoint l7
    exact hno ⟨p, hp, w, hw, t, ⟨ht.1, ht.2.trans (dAW p hpP)⟩,
      ht.2.trans (cQ2 p hpP),
      (acX p hpP).mono (Icc_subset_Icc_right (ht.2.trans (bEw p hpP))),
      hprefix p hpP ht.2, hpoint, hind⟩
  · intro p hp hpos hlt
    have hg := iaP p (H p) hpos le_rfl
    have hd := kS p (hlocal hp)
    rw [aYL p hg] at hlt ⊢
    exact hd.2.2.2.2.2.resolve_left hlt.ne
  · intro p hp hk t ht
    exact d7 p (hlocal hp) hk t ⟨ht.1, ht.2.trans (cQ2 p (hlocal hp))⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
universe u
namespace PoincareMT
namespace afB
variable (S : afB.{u})
  (B : aG5.{u} S.setup.C)
noncomputable def jY7 : ℝ := (B.bo6 + 1)⁻¹
theorem ysC : 0 < S.jY7 B := by
  apply inv_pos.mpr
  linarith [B.fWU]
noncomputable def jY8 : ℝ :=
  min (B.delta S.setup.n5 S.constants)
    (S.jY7 B / (2 * S.setup.epsilon))
theorem ysD : 0 < S.jY8 B :=
  lt_min (B.avI _ _) (div_pos (S.ysC B)
    (mul_pos (by norm_num) S.setup.epsilon_pos))
noncomputable def evR : afB.{u} :=
  (S.bXE (S.jY8 B) (S.ysD B)).ysE
    (S.eUK B) (S.lVN B)
noncomputable def pmE : bfZ (S.evR B) := by
  have hA : S.ewV ≤ S.eUK B := by
    have kF := S.pEH B
    have hpos := S.lVN B
    linarith
  have hC : S.setup.C ≤ S.eUK B := by
    rw [S.aiz.ivI]
    apply max_le
    · exact S.ysx.trans hA
    · have aPF := S.ysy
      have hone := S.p1v
      have kF := S.pEH B
      linarith
  refine {
    component := B
    jYn := ?_
    iA1 := ?_
    jYo := S.ysz.trans hA
    jYp := S.ysA.trans hA
    jYq := hC
    jYr := ?_
  }
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · have j8 : min S.bd7 (S.jY8 B) ≤
        S.jY7 B / (2 * S.setup.epsilon) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2)
      S.setup.epsilon_pos)).mp j8
    change 2 * min S.bd7 (S.jY8 B) * S.setup.epsilon ≤
      S.jY7 B
    nlinarith
  · have kF := S.xmF B
    have hpos := S.lVN B
    change B.constant ≤ S.eUK B
    linarith
end afB
noncomputable def bfZ.bXE
    {S : afB.{u}} (A : bfZ S)
    (d : ℝ) (hd : 0 < d) : bfZ (S.bXE d hd) where
  component := A.component
  jYn := (min_le_left _ _).trans A.jYn
  iA1 := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left S.bd7 d) (by norm_num : (0 : ℝ) ≤ 2))
      S.setup.epsilon_pos.le
    exact h.trans A.iA1
  jYo := A.jYo
  jYp := A.jYp
  jYq := A.jYq
  jYr := A.jYr
theorem btn.ysF (P : btn.{u}) :
    ecb.{u} := {
  acO := P.m32.gIL.m04.acO 3
  azp := P.m32.gIL.m04.azp 3
  ay4 := P.m32.gIL.m04.ay4 3
  bfE := P.m32.gIL.m04.bfE 3
  aj0 := P.m32.gIL.m04.aj0 3
}
theorem ff3.wEt
    (E : ff3.{u}) (P : btn.{u})
    (G46 : ff2.{u})
    (G47 : dQU.{u})
    (S : afB.{u}) (d : ℝ) (hd : 0 < d) :
    ∃ B : aG5.{u} S.setup.C,
      ∃ N : aKm
          ((S.evR B).bXE d hd),
        ∃ C : a0R
            ((S.evR B).bXE d hd) N,
          Nonempty (lKz
            ((S.evR B).bXE d hd) N C) := by
  obtain ⟨B⟩ := G47.pIw P.ysF S.setup.C S.setup.eca
  let maV := (S.evR B).bXE d hd
  obtain ⟨N⟩ := G46.induction maV
  obtain ⟨C⟩ := G47.induction maV N
  exact ⟨B, N, C, E.l86 P maV
    ((S.pmE B).bXE d hd) N C⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
def gGF (P : kD.{0})
    {g₀ : k5} (E : agj g₀)
    (t a epsilon : ℝ) : Prop :=
  let Q := (E.flow.connection t).aF
    (bea P E.flow.base E.apb t a •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  let b := (Real.sqrt Q)⁻¹
  0 < a - b * epsilon⁻¹ ∧ acF epsilon 0 (bDn
    (fun u => Q * aQE P E.flow.base E.apb t (a + b * u) ^ 2) 1)
theorem w8k
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta epsilon : ℝ}
    (lX : 0 < theta) (a79 : theta < E.flow.base.lifetime) (he : 0 < epsilon)
    (t a : ℕ → ℝ) (ht : ∀ k, t k ∈ Icc 0 theta)
    {t₀ : ℝ} (ht₀ : t₀ < 1) (bOp : Tendsto t atTop (𝓝 t₀))
    (bEX : Tendsto a atTop atTop) :
    ∀ᶠ k in atTop, gGF P E (t k) (a k) epsilon := by
  let Q k := (E.flow.connection (t k)).aF
    (bea P E.flow.base E.apb (t k) (a k) •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  let b k := (Real.sqrt (Q k))⁻¹
  let B k := bDn (fun u => Q k *
    aQE P E.flow.base E.apb (t k) (a k + b k * u) ^ 2) 1
  let K : Set e8 := univ ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hseq : ∀ (idx : ℕ → ℕ), Tendsto idx atTop atTop →
      ∀ (z : ℕ → e8), (∀ k, z k ∈ K) →
      ∀ z₀ ∈ K, Tendsto z atTop (𝓝 z₀) →
        Tendsto (fun k => ah1 0 (B (idx k))
          ⌊epsilon⁻¹⌋₊ (z k)) atTop (𝓝 0) := by
    intro idx hidx z _hz z₀ _hz₀ hlim
    exact w8l P E lX a79
      (t ∘ idx) (a ∘ idx) (fun k => (z k).2) (fun k => ht (idx k)) ht₀
      (bOp.comp hidx) (bEX.comp hidx)
      ((continuous_snd.tendsto z₀).comp hlim) (fun k => (z k).1) ⌊epsilon⁻¹⌋₊
  obtain ⟨n, hn⟩ := aiF.gGw
    (F := fun k z => ah1 0 (B k) ⌊epsilon⁻¹⌋₊ z)
    (G := fun _ => 0) hK continuousOn_const hseq (by positivity : 0 < epsilon ^ 2 / 2)
  have dAl : Tendsto Q atTop (𝓝 (1 / (1 - t₀))) :=
    lSE P E ⟨lX.le, a79⟩ t a ht ht₀ bOp bEX
  have hb : Tendsto b atTop (𝓝 ((Real.sqrt (1 / (1 - t₀)))⁻¹)) :=
    ((Real.continuous_sqrt.tendsto _).comp dAl).inv₀
      (Real.sqrt_pos.mpr (one_div_pos.mpr (sub_pos.mpr ht₀))).ne'
  have w8m : Tendsto (fun k => a k - b k * epsilon⁻¹) atTop atTop := by
    simpa only [sub_eq_add_neg] using bEX.atTop_add (hb.mul_const epsilon⁻¹).neg
  filter_upwards [eventually_ge_atTop n, w8m.eventually_gt_atTop 0] with k hk hinner
  refine ⟨hinner, ?_, epsilon ^ 2 / 2, by nlinarith only [sq_pos_of_pos he], ?_⟩
  · intro q i j p _hp
    apply (lSF 1 q ?_ i j).contDiffWithinAt
    have htime : t k ∈ Ico 0 E.flow.base.lifetime :=
      ⟨(ht k).1, (ht k).2.trans_lt a79⟩
    have hf : ContDiff ℝ ∞ (aQE P E.flow.base E.apb (t k)) := by
      rw [bXP P E.flow.base E.apb htime]
      exact cbY _ _ _
    exact (contDiff_const.mul ((hf.pow 2).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))).contDiffAt
  · intro z hz
    have hh := hn k hk z ⟨mem_univ _, ⟨hz.1.le, hz.2.le⟩⟩
    rw [sub_zero] at hh
    exact le_of_lt ((le_abs_self _).trans_lt hh)
theorem w8n
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta epsilon : ℝ}
    (lX : 0 < theta) (a79 : theta < E.flow.base.lifetime) (he : 0 < epsilon) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 theta, ∀ a ≥ R,
      gGF P E t a epsilon := by
  classical
  by_contra h
  push Not at h
  choose t ht a ha hbad using fun n : ℕ => h ((n : ℝ) + 1) (by positivity)
  have bEX : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop B] with k hk
    linarith only [ha k, hk]
  obtain ⟨t₀, ht₀, phi, jw, hlim⟩ := isCompact_Icc.tendsto_subseq ht
  have adX := w8k P E lX a79 he
    (t ∘ phi) (a ∘ phi) (fun k => ht (phi k))
    (ht₀.2.trans_lt (E.aNY ▸ a79)) hlim (bEX.comp jw.tendsto_atTop)
  obtain ⟨k, hk⟩ := adX.exists
  exact hbad (phi k) hk
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
open aiF
structure jRO {g₀ : k5}
    (E : agj g₀) (t : ℝ)
    (ht : t ∈ Ico 0 E.flow.base.lifetime) (epsilon : ℝ) where
  q : aZ
  a : ℝ
  b : ℝ
  b' : ℝ
  Q : ℝ
  Q' : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  pA3 : 0 < b'
  pA4 : 0 < Q
  pA5 : 0 < Q'
  unit : Q * b ^ 2 = 1
  unit' : Q' * b' ^ 2 = 1
  pA6 : 0 < a - b * epsilon⁻¹
  pA7 : 0 < (a - b * epsilon⁻¹) - b' * epsilon⁻¹
  speed : b' < 2 * b
  scalar : (E.flow.connection t).aF
    (a9i (E.flow.metric t) (E.apb t ht)
      (E.complete t ht) (a • q.val)) = Q
  pA8 : (E.flow.connection t).aF
    (a9i (E.flow.metric t) (E.apb t ht)
      (E.complete t ht) ((a - b * epsilon⁻¹) • q.val)) = Q'
  comparison : acF epsilon 0 (bDn
    (fun u => Q * avv (E.flow.metric t)
      (E.apb t ht) (E.complete t ht) (a + b * u) ^ 2) 1)
  pA9 : acF epsilon 0 (bDn
    (fun u => Q' * avv (E.flow.metric t)
      (E.apb t ht) (E.complete t ht)
        ((a - b * epsilon⁻¹) + b' * u) ^ 2) 1)
  far : 6 * avv (E.flow.metric t)
    (E.apb t ht) (E.complete t ht) a < a
  width : avv (E.flow.metric t)
    (E.apb t ht) (E.complete t ht) a < 2 * (b * epsilon⁻¹)
  radius : avv (E.flow.metric t)
    (E.apb t ht) (E.complete t ht) a < 2 * b
theorem xd3 (P : aov)
    {g₀ : k5} (E : agj g₀)
    {epsilon : ℝ} (he : 0 < epsilon) (aSk : epsilon < 1 / 2) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, ∀ ht : t ∈ Ico 0 E.flow.base.lifetime,
      ∀ y : cZ, T ≤ (E.flow.connection t).aF y →
        T ≤ ((E.flow.metric t).edist 0 y).toReal *
          Real.sqrt ((E.flow.connection t).aF y) →
        ∃ N : jRO E t ht epsilon,
          N.a = acJ (E.flow.metric t) ‖y‖ ∧
          N.b = (Real.sqrt ((E.flow.connection t).aF y))⁻¹ ∧
          N.Q = (E.flow.connection t).aF y := by
  obtain ⟨B, hB, ach⟩ := xbs P E epsilon he
  let T := 4 * B + 16 + 4 * epsilon⁻¹
  have hel : 0 < epsilon⁻¹ := inv_pos.mpr he
  have hT : 0 < T := by dsimp only [T]; positivity
  refine ⟨T, hT, ?_⟩
  intro t ht y tW azo
  let g := E.flow.metric t
  let D := E.flow.connection t
  let alH := E.apb t ht
  let hc := E.complete t ht
  let Q := D.aF y
  let b := (Real.sqrt Q)⁻¹
  let a := acJ g ‖y‖
  have hQ : 0 < Q := E.ahx ht y
  have yT : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hb : 0 < b := inv_pos.mpr yT
  have hunit : Q * b ^ 2 = 1 := by
    dsimp only [b]
    rw [inv_pow, Real.sq_sqrt hQ.le, mul_inv_cancel₀ hQ.ne']
  have ha0 : 0 ≤ a := by
    simpa only [aXq] using
      (aRr g).monotone (norm_nonneg y)
  have hd : T ≤ a * Real.sqrt Q := by
    change T ≤ (g.edist 0 y).toReal * Real.sqrt Q at azo
    rw [dql g alH hc P, ENNReal.toReal_ofReal ha0] at azo
    exact azo
  have hTa : T * b ≤ a := by
    have h := mul_le_mul_of_nonneg_right hd hb.le
    simpa only [b, mul_assoc, mul_inv_cancel₀ yT.ne', mul_one] using h
  have hBa : B ≤ T := by dsimp only [T]; linarith only [hB, hel]
  have fO := ach t ht y (hBa.trans tW) (hBa.trans azo)
  have j6 := fO.original
  change 0 < a - b * epsilon⁻¹ ∧ _ at j6
  have ha : 0 < a := by linarith only [j6.1, mul_pos hb hel]
  have aMU : 4 * b < a - b * epsilon⁻¹ := by
    have hcoef : 4 + epsilon⁻¹ < T := by dsimp only [T]; linarith only [hB, hel]
    have h := (mul_lt_mul_of_pos_right hcoef hb).trans_le hTa
    nlinarith only [h]
  let q : aZ := ⟨EuclideanSpace.single (2 : Fin 3) (1 : ℝ), by simp⟩
  let a' := a - b * epsilon⁻¹
  let y' := a9i g alH hc (a' • q.val)
  let Q' := D.aF y'
  let b' := (Real.sqrt Q')⁻¹
  have hQ' : 0 < Q' := E.ahx ht y'
  have lTA : 0 < Real.sqrt Q' := Real.sqrt_pos.mpr hQ'
  have hb' : 0 < b' := inv_pos.mpr lTA
  have bHE : Q' * b' ^ 2 = 1 := by
    dsimp only [b']
    rw [inv_pow, Real.sq_sqrt hQ'.le, mul_inv_cancel₀ hQ'.ne']
  have hQQ' : Q < 4 * Q' := xd4 g alH hc P D
    (E.bk5 t ht) q ha hb hQ he hunit
    (fO.cHP he aSk) aMU
  have oM : b' < 2 * b := xd5 hQ' hb hb' hunit bHE hQQ'
  have b8Y : B ≤ Q' := by
    have hTQ : T ≤ Q := tW
    dsimp only [T] at hTQ
    linarith only [hTQ, hQQ', hel]
  have jMy : acJ g ‖y'‖ = a' :=
    pBa g alH hc q j6.1.le
  have xd6 : B * b' < a' := by
    have hcoef : 2 * B + epsilon⁻¹ < T := by
      dsimp only [T]
      linarith only [hB, hel]
    have h := (mul_lt_mul_of_pos_right hcoef hb).trans_le hTa
    have hh := mul_lt_mul_of_pos_left oM hB
    dsimp only [a']
    nlinarith only [h, hh]
  have xd7 : B ≤ (g.edist 0 y').toReal * Real.sqrt Q' := by
    rw [dql g alH hc P, jMy,
      ENNReal.toReal_ofReal j6.1.le]
    have h := mul_lt_mul_of_pos_right xd6 lTA
    have hid : b' * Real.sqrt Q' = 1 := inv_mul_cancel₀ lTA.ne'
    simpa only [mul_assoc, hid, mul_one] using h.le
  have kJ := (ach t ht y' b8Y xd7).original
  change 0 < acJ g ‖y'‖ - b' * epsilon⁻¹ ∧ _ at kJ
  rw [jMy] at kJ
  let f := avv g alH hc a
  have hf : 0 < f := cTg g alH hc ha
  have hfb : f < 2 * b := by
    have hbound := fO.cHP he aSk
    have hsq : f ^ 2 < 4 * b ^ 2 := by
      apply (mul_lt_mul_iff_of_pos_left hQ).mp
      nlinarith only [hbound, hunit]
    nlinarith only [hsq, hf, hb]
  have acH : 6 * f < a := by
    have hcoef : 12 < T := by dsimp only [T]; linarith only [hB, hel]
    have h := (mul_lt_mul_of_pos_right hcoef hb).trans_le hTa
    linarith only [hfb, h]
  have oT : f < 2 * (b * epsilon⁻¹) := by
    have lSN : 1 < epsilon⁻¹ := (one_lt_inv₀ he).mpr (by linarith only [aSk])
    have h := mul_lt_mul_of_pos_left lSN (mul_pos (by norm_num : (0 : ℝ) < 2) hb)
    nlinarith only [hfb, h]
  let N : jRO E t ht epsilon := {
    q := q
    a := a
    b := b
    b' := b'
    Q := Q
    Q' := Q'
    a_pos := ha
    b_pos := hb
    pA3 := hb'
    pA4 := hQ
    pA5 := hQ'
    unit := hunit
    unit' := bHE
    pA6 := j6.1
    pA7 := kJ.1
    speed := oM
    scalar := w8L g alH hc P D q y
    pA8 := rfl
    comparison := j6.2
    pA9 := kJ.2
    far := acH
    width := oT
    radius := hfb
  }
  exact ⟨N, rfl, rfl, rfl⟩
end PoincareMT.lN.Uniqueness
end
