/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part482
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
theorem uPO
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
    {a b T : ℝ} (hab : a < b) (p8 : b - a < acA)
    (atN : r < aki N.metric 1 a b)
    {beta : ℝ → d6} (aam : ContDiff ℝ ∞ beta)
    (hT : 0 < T) (hTh : T ≤ h) (fL3 : InjOn beta (Icc 0 T))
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
            (fderiv ℝ e !₂[p, t] v) (fderiv ℝ e !₂[p, t] v)) : False := by
  classical
  let P (c d Tc : ℝ) (gamma : ℝ → d6)
      (W Y : Set d6) : Prop :=
    r < aki N.metric 1 c d ∧
    a ≤ c ∧ c < d ∧ d ≤ b ∧ W ⊆ U ∧
    IsOpen W ∧ IsOpen Y ∧ IsPreconnected Y ∧
    ¬ Bornology.IsBounded Y ∧ Disjoint W Y ∧
    W ∪ Y = (frontier W)ᶜ ∧ frontier W = frontier Y ∧
    closure W ⊆ ap4 ∧
    ContDiff ℝ ∞ gamma ∧ 0 < Tc ∧ Tc ≤ h ∧ InjOn gamma (Icc 0 Tc) ∧
    ((gamma 0 = r9 1 c ∧ gamma Tc = r9 1 d) ∨
      (gamma 0 = r9 1 d ∧ gamma Tc = r9 1 c)) ∧
    (∀ t ∈ Ioo 0 Tc, 1 < ‖gamma t‖) ∧ N.metric.og gamma (Icc 0 Tc) ∧
    N.metric.inner (gamma 0) (deriv gamma 0) (deriv gamma 0) = 1 ∧
    frontier W = r9 1 '' Icc c d ∪ gamma '' Icc 0 Tc
  let D : Set ℝ := {L | ∃ (c d Tc : ℝ) (gamma : ℝ → d6)
    (W Y : Set d6), P c d Tc gamma W Y ∧
      L = aki N.metric 1 c d}
  have uQo : D.Nonempty := by
    refine ⟨aki N.metric 1 a b, a, b, T, beta, U, V, ?_, rfl⟩
    exact ⟨atN, le_rfl, hab, le_rfl, Subset.rfl, hU, hV, hpV, hbV,
      hUV, hcover, cW, hsub, aam, hT, hTh, fL3, rP,
      jyw, lg7, lg8, hfU⟩
  have uQp : BddBelow D := by
    refine ⟨r, ?_⟩
    rintro L ⟨c, d, Tc, gamma, W, Y, hP, rfl⟩
    exact hP.1.le
  have uQq : ∀ L ∈ D, ∃ L' ∈ D, L' ≤ L - q / 10 := by
    rintro L ⟨c, d, Tc, gamma, W, Y, hP, hL⟩
    rcases hP with ⟨uQr, hac, hcd, hdb, hWU, hW, hY, hpY, hbY, hd,
      hc, hf, hs, hg, hTc, uQs, hgi, hge, lU, hgg, hgu, hfW⟩
    have biy : Ioo c d ⊆ Ioo a b :=
      fun _ hp => ⟨hac.trans_lt hp.1, hp.2.trans_le hdb⟩
    have lg9 : d - c < acA := (sub_le_sub hdb hac).trans_lt p8
    have agL : r9 1 '' Icc c d ⊆ frontier W := by
      rw [hfW]
      exact subset_union_left
    obtain ⟨l, u, hcl, hlu, hud, uj, agO⟩ :=
      oDI N hcd hq (hqr.trans_lt uQr)
    obtain ⟨p, hp, w, hw, s, eOb, uQt, hsi, hprefix, hpoint, yP⟩ :=
      uQa N hK hdelta aGb hq
        (by linarith only [hqr, hq]) hh hhq aqn aal aeW aed oq bAi
        hW hY hpY hbY hd hc hf hs hcl.le hlu hud.le lg9 uj
        hg hTc uQs hgi hge lU hgg hgu hfW e he normal bhd
        (fun p hp => hbase p (biy hp))
        (fun p hp => hderiv p (biy hp))
        (fun p hp => a0A p (biy hp))
        (fun p hp => horth p (biy hp))
        (fun p hp => as2 p (biy hp))
        (fun p hp => aq5 p (biy hp))
        (fun p hp => ow p (biy hp))
        (fun p hp => d7 p (biy hp))
    have hpC : p ∈ Ioo c d := ⟨hcl.trans hp.1, hp.2.trans hud⟩
    have hpP := biy hpC
    let ray : ℝ → d6 := fun t => e !₂[p, t]
    have acX : ContDiff ℝ ∞ ray := he.comp (by
      apply (contDiff_piLp 2).mpr
      intro i
      fin_cases i
      · exact contDiff_const
      · exact contDiff_id)
    have h0 : ray 0 = r9 1 p := hbase p hpP
    have hd0 : deriv ray 0 = normal p := (hderiv p hpP).deriv
    have oIU : N.metric.og ray (Icc 0 s) :=
      fun t ht => ow p hpP t ⟨ht.1, ht.2.trans uQt⟩
    have oIV : N.metric.inner (ray 0) (deriv ray 0) (deriv ray 0) = 1 := by
      rw [h0, hd0]
      exact a0A p hpP
    have uQu : N.metric.inner (r9 1 p)
        (deriv (r9 1) p) (deriv ray 0) = 0 := by
      rw [hd0]
      exact horth p hpP
    have uQv : 0 < inner ℝ (r9 1 p) (deriv ray 0) := by
      rw [hd0]
      exact as2 p hpP
    have jG := uGh N hW hY hpY hbY
      hd hc hf hs agL (Ioo_subset_Icc_self hpC) hw lg9 eOb.1 acX hsi h0
      hpoint hprefix oIU oIV uQu uQv yP hK aqn aeW aed
    obtain ⟨W', Y', hW', hY', _, uQw, _, uQx, hd', hc', lha, uQy, _, aGe,
        _, hsub', bdl⟩ :=
      uQn N hW hY hpY hbY hd hc hf hs agL lg9
        (Ioo_subset_Icc_self hpC) hw eOb.1 acX.continuous hsi h0 hpoint hprefix
        (agO p (Ioo_subset_Icc_self hp)).1 (agO p (Ioo_subset_Icc_self hp)).2
    have hpw : p ≠ w := by
      intro heq
      have he := h0.trans ((congrArg (r9 1) heq).trans hpoint.symm)
      exact eOb.1.ne (hsi ⟨le_rfl, eOb.1.le⟩ ⟨eOb.1.le, le_rfl⟩ he)
    have eOc :
        (ray 0 = r9 1 (min p w) ∧
          ray s = r9 1 (max p w)) ∨
        (ray 0 = r9 1 (max p w) ∧
          ray s = r9 1 (min p w)) := by
      rcases le_total p w with h | h
      · rw [min_eq_left h, max_eq_right h]
        exact Or.inl ⟨h0, hpoint⟩
      · rw [min_eq_right h, max_eq_left h]
        exact Or.inr ⟨h0, hpoint⟩
    have uQz : aki N.metric 1 (min p w) (max p w) ∈ D := by
      refine ⟨min p w, max p w, s, ray, W', Y', ?_, rfl⟩
      exact ⟨jG, hac.trans (le_min hpC.1.le hw.1), min_lt_max.mpr hpw,
        (max_le hpC.2.le hw.2).trans hdb, aGe.trans hWU,
        hW', hY', uQw.isConnected.isPreconnected, uQx, hd',
        by simpa only [lha] using hc', lha.trans uQy.symm, hsub', acX,
        eOb.1, eOb.2, hsi, eOc,
        fun t ht => (feX hW hs _
          (hprefix t ht)).1, oIU, oIV, lha⟩
    exact ⟨aki N.metric 1 (min p w) (max p w), uQz,
      by simpa only [hL] using bdl⟩
  obtain ⟨L, hLD, iJ⟩ := exists_lt_of_csInf_lt uQo
    (lt_add_of_pos_right (sInf D) (show 0 < q / 10 by positivity))
  obtain ⟨L', uQA, aRe⟩ := uQq L hLD
  have hinf : sInf D ≤ L' := csInf_le uQp uQA
  linarith
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped ENNReal
universe u
namespace PoincareMT
theorem wBe
    (S : afB.{u}) (P : btn.{u})
    (V49 : fM6.{u})
    (G46 : ff2.{u})
    (G47 : dQU.{u})
    (E48 : ff3.{u}) :
    ∃ d : ℝ, ∃ hd : 0 < d,
      ∃ B : aG5.{u} S.setup.C,
        ∃ N : aKm
            ((S.evR B).bXE d hd),
          ∃ C : a0R
              ((S.evR B).bXE d hd) N,
            ∃ _E : lKz
                ((S.evR B).bXE d hd) N C,
              let S' := (S.evR B).bXE d hd
              d ≤ S'.constants.a2X ∧ S'.bd7 ≤ d ∧
              S'.n5 = S.n5 ∧
              S'.constants = S.constants ∧ S'.setup.epsilon = S.setup.epsilon ∧
              (∀ (F : kW.{u}) (V : cBK F),
                F.n5 = S'.n5 →
                F.aj5 = S'.constants →
                (∀ T ∈ F.lG, F.parameters.delta T ≤ d) →
                Nonempty (cbQ F V)) ∧
              (∀ (fUp : ℝ) (V₀ : ℝ≥0∞) (hMin : ℝ),
                0 < fUp → V₀ ≠ (⊤ : ℝ≥0∞) → 0 < hMin →
                ∃ n : ℕ, ∀ (F : kW.{u}) (O : adG F),
                  F.n5 = S'.n5 →
                  F.aj5 = S'.constants → O.H ≤ fUp →
                  ea4 F O →
                  m7 (F.metric 0) Set.univ ≤ V₀ →
                  (∀ T ∈ F.lG ∩ abg O,
                    F.parameters.delta T ≤ d ∧ hMin ≤ F.parameters.h T) →
                  ∀ A : Finset ℝ,
                    (↑A : Set ℝ) ⊆ F.lG ∩ abg O →
                      A.card ≤ n) := by
  obtain ⟨d, hd, j4, _hseed, chk, count⟩ := wEr S V49
  obtain ⟨B, N, C, E⟩ := E48.wEt P G46 G47 S d hd
  obtain ⟨E⟩ := E
  exact ⟨d, hd, B, N, C, E, j4, min_le_right _ _, rfl, rfl, rfl, chk, count⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem w86
    (P : kD.{0}) {g₀ : k5}
    (E : agj g₀) {theta epsilon : ℝ}
    (lX : 0 < theta) (a79 : theta < E.flow.base.lifetime)
    (he : 0 < epsilon) (aSk : epsilon < 1 / 2) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 theta, ∀ a ≥ R,
      let Q := (E.flow.connection t).aF
        (bea P E.flow.base E.apb t a •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      let b := (Real.sqrt Q)⁻¹
      let a' := a - b * epsilon⁻¹
      let Q' := (E.flow.connection t).aF
        (bea P E.flow.base E.apb t a' •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      let b' := (Real.sqrt Q')⁻¹
      gGF P E t a epsilon ∧
      gGF P E t a' epsilon ∧
      b < 2 ∧ b' < 2 * b ∧
      6 * aQE P E.flow.base E.apb t a < a ∧
      aQE P E.flow.base E.apb t a < 2 * (b * epsilon⁻¹) := by
  have htone : theta < 1 := E.aNY ▸ a79
  obtain ⟨Rn, hRn, ach⟩ := w8n
    P E lX a79 he
  obtain ⟨Rs, hRs, hscalar⟩ := pzV
    P E ⟨lX.le, a79⟩ (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨Rf, hRf, aao⟩ := w87
    P E lX a79 (half_pos (sub_pos.mpr htone))
  let F := 2 * E.bf0.bDf + 1
  have hF : 0 < F := by
    dsimp only [F]
    linarith only [E.bf0.cJv]
  have hel : 0 < epsilon⁻¹ := inv_pos.mpr he
  have lSN : 1 < epsilon⁻¹ := (one_lt_inv₀ he).mpr (by linarith only [aSk])
  let R := Rn + Rs + Rf + 2 * epsilon⁻¹ + 6 * F + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨R, hR, ?_⟩
  intro t ht a ha
  let Q := (E.flow.connection t).aF
    (bea P E.flow.base E.apb t a •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  let b := (Real.sqrt Q)⁻¹
  let a' := a - b * epsilon⁻¹
  let Q' := (E.flow.connection t).aF
    (bea P E.flow.base E.apb t a' •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  let b' := (Real.sqrt Q')⁻¹
  let f := aQE P E.flow.base E.apb t a
  change gGF P E t a epsilon ∧
    gGF P E t a' epsilon ∧ b < 2 ∧ b' < 2 * b ∧
    6 * f < a ∧ f < 2 * (b * epsilon⁻¹)
  have htime : t ∈ Ico 0 E.flow.base.lifetime := ⟨ht.1, ht.2.trans_lt a79⟩
  have pzW : Rn ≤ a := by dsimp only [R] at ha; linarith only [ha, hRs, hRf, hel, hF]
  have w88 : Rs ≤ a := by dsimp only [R] at ha; linarith only [ha, hRn, hRf, hel, hF]
  have w89 : Rf ≤ a := by dsimp only [R] at ha; linarith only [ha, hRn, hRs, hel, hF]
  have hapos : 0 < a := hRn.trans_le pzW
  have hQ : 0 < Q := E.ahx htime _
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hQ)
  have hunit : Q * b ^ 2 = 1 := by
    dsimp only [b]
    rw [inv_pow, Real.sq_sqrt hQ.le, mul_inv_cancel₀ hQ.ne']
  have hs := hscalar t ht a w88
  change |(1 - t) * Q - 1| < 1 / 4 at hs
  have bkN := (abs_lt.mp hs).1
  have btx := (abs_lt.mp hs).2
  have w9a : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt htone)
  have dCO : (1 / 4 : ℝ) < Q := by
    have hmul : (1 - t) * Q ≤ Q := by nlinarith only [ht.1, hQ]
    linarith only [hmul, bkN]
  have cY6 : b < 2 := by
    have h := mul_lt_mul_of_pos_right dCO (sq_pos_of_pos hb)
    rw [hunit] at h
    nlinarith only [h, hb]
  have biW : b * epsilon⁻¹ < 2 * epsilon⁻¹ :=
    mul_lt_mul_of_pos_right cY6 hel
  have w9b : Rn ≤ a' := by
    dsimp only [a']
    dsimp only [R] at ha
    linarith only [ha, biW, hRs, hRf, hF]
  have w9c : Rs ≤ a' := by
    dsimp only [a']
    dsimp only [R] at ha
    linarith only [ha, biW, hRn, hRf, hF]
  have hQ' : 0 < Q' := E.ahx htime _
  have hb' : 0 < b' := inv_pos.mpr (Real.sqrt_pos.mpr hQ')
  have bHE : Q' * b' ^ 2 = 1 := by
    dsimp only [b']
    rw [inv_pow, Real.sq_sqrt hQ'.le, mul_inv_cancel₀ hQ'.ne']
  have hs' := hscalar t ht a' w9c
  change |(1 - t) * Q' - 1| < 1 / 4 at hs'
  have w9d := (abs_lt.mp hs').1
  have hQQ' : Q < 4 * Q' := by
    apply (mul_lt_mul_iff_of_pos_left w9a).mp
    nlinarith only [btx, w9d]
  have oM : b' < 2 * b := by
    have h := mul_lt_mul_of_pos_right hQQ' (sq_pos_of_pos hb)
    rw [hunit] at h
    have hsq : b' ^ 2 < 4 * b ^ 2 := by
      apply (mul_lt_mul_iff_of_pos_left hQ').mp
      nlinarith only [h, bHE]
    nlinarith only [hsq, hb', hb]
  have bXG := itK P E.bf0 E.flow.base
    htime (E.apb t htime) a hapos
  have hfpos : 0 < f := by
    simpa only [f, bXP P E.flow.base E.apb htime] using
      bXG.1
  have aDS : f ≤ F := by
    have eqb : f ^ 2 ≤ 2 * E.bf0.bDf := by
      simpa only [f, bXP P E.flow.base E.apb htime] using
        bXG.2.1
    dsimp only [F]
    nlinarith only [eqb, sq_nonneg (f - 1)]
  have acH : 6 * f < a := by
    dsimp only [R] at ha
    linarith only [ha, aDS, hRn, hRs, hRf, hel]
  have fWu := aao t ht a w89
  change |f ^ 2 - 2 * (1 - t)| < (1 - theta) / 2 at fWu
  have eqb : f ^ 2 < (5 / 2) * (1 - t) := by
    have h := (abs_lt.mp fWu).2
    linarith only [h, ht.2]
  have hQf : Q * f ^ 2 < 4 := by
    have h := mul_lt_mul_of_pos_left eqb hQ
    nlinarith only [h, btx]
  have hfb : f < 2 * b := by
    have hsq : f ^ 2 < 4 * b ^ 2 := by
      apply (mul_lt_mul_iff_of_pos_left hQ).mp
      nlinarith only [hQf, hunit]
    nlinarith only [hsq, hfpos, hb]
  have oT : f < 2 * (b * epsilon⁻¹) := by
    have h := mul_lt_mul_of_pos_left lSN (mul_pos (by norm_num : (0 : ℝ) < 2) hb)
    nlinarith only [hfb, h]
  exact ⟨ach t ht a pzW, ach t ht a' w9b, cY6, oM, acH, oT⟩
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
open Uniqueness
theorem xcU
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    {kappa : ℝ} (A : bPZ L.limit kappa)
    {epsilon D s F : ℝ} (he : 0 < epsilon) (aSk : epsilon < 1 / 2)
    (hD : 0 ≤ D)
    (hd : ∀ k, ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k)) ≤ D)
    (hs : 0 < s)
    (aMH : ∀ᶠ k in atTop,
      ∃ N : jRO E (t (L.subsequence k)) (ht _) epsilon,
        acJ (E.flow.metric (t (L.subsequence k))) ‖x (L.subsequence k)‖ <
          N.a - N.b * epsilon⁻¹ ∧
        (N.a + N.b * epsilon⁻¹) *
          Real.sqrt ((afJ P E t x ht hR).scale (L.subsequence k)) ≤ s ∧
        avv (E.flow.metric (t (L.subsequence k)))
          (E.apb _ (ht _)) (E.complete _ (ht _)) N.a *
            Real.sqrt ((afJ P E t x ht hR).scale (L.subsequence k)) ≤ F) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ k in atTop, ∀ C ≥ C₀,
      Nonempty (bm4 E.atlas E.flow
        (t (L.subsequence k)) epsilon C (x (L.subsequence k))) := by
  obtain ⟨m, M, hm, hM, hball⟩ :=
    xeh P E t x ht hR L A hD hd hs
  obtain ⟨Ca, hCa, aVy⟩ := xeb hm hM hs
  let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ (k : ℕ) : 0 < Q k :=
    (afJ P E t x ht hR).aez (L.subsequence k)
  have iur : Tendsto Q atTop atTop := by
    simpa only [Q, cCa, Function.comp_def] using
      hR.comp L.ahP.tendsto_atTop
  have htone : Tendsto (t ∘ L.subsequence) atTop (𝓝 1) := by
    simpa only [E.aNY] using
      (E.flow.base.lRB t x ht hR).comp
        L.ahP.tendsto_atTop
  obtain ⟨Cv, _hCv, eUw⟩ := xen P E
    (t ∘ L.subsequence) Q (fun k => ht _) hQ htone iur (3 * F)
  refine ⟨max Ca Cv, hCa.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hball, eUw, aMH] with k hk lP xeo
  obtain ⟨N, hcenter, hsize, amZ⟩ := xeo
  intro C hC
  have jRQ : Ca ≤ C := (le_max_left Ca Cv).trans hC
  have lS3 : Cv ≤ C := (le_max_right Ca Cv).trans hC
  have hCpos : 0 < C := hCa.trans_le jRQ
  let g := E.flow.metric (t (L.subsequence k))
  let Dk := E.flow.connection (t (L.subsequence k))
  let R := N.a + N.b * epsilon⁻¹
  have aja : 0 < R := add_pos N.a_pos (mul_pos N.b_pos (inv_pos.mpr he))
  have b2d : R ≤ s / Real.sqrt (Q k) :=
    (le_div_iff₀ (Real.sqrt_pos.mpr (hQ k))).mpr hsize
  have hbounds (y : cZ) (hy : y ∈ g.ball 0 R) :
      m * Q k ≤ Dk.aF y ∧ Dk.aF y ≤ M * Q k ∧
      aje g Dk y ≤ M * (Q k * Real.sqrt (Q k)) ∧
      |Dk.laplacian Dk.aF y + 2 * Dk.z6 y| ≤ M * Q k ^ 2 :=
    hk y (hy.trans_le (ENNReal.ofReal_le_ofReal b2d))
  obtain ⟨hratio, bs4, z9, awQ, ay2⟩ :=
    aVy C jRQ g Dk (Q k) R (hQ k) aja b2d hbounds
  refine ⟨pAa P E (t (L.subsequence k)) (ht _)
    (x (L.subsequence k)) N.q N.a N.b N.b' N.Q N.Q' epsilon C
    N.b_pos N.pA3 N.pA4 N.pA5 he aSk hCpos N.unit N.unit'
    N.pA6 N.pA7 N.speed hcenter N.scalar N.pA8
    N.comparison N.pA9 N.far N.width hratio bs4 z9
    ?_ awQ ay2⟩
  intro y _hy r hr aSD bn5
  apply lP C lS3 y r hr _ bn5
  have h := mul_le_mul_of_nonneg_right aSD (Real.sqrt_nonneg (Q k))
  nlinarith only [h, amZ]
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
open Uniqueness
local notation "V" => cZ
theorem xcT
    (P : aov) {g₀ : k5}
    (E : agj g₀) (t : ℕ → ℝ) (x : ℕ → V)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) {kappa : ℝ}
    (A : bPZ L.limit kappa)
    {epsilon D : ℝ} (he : 0 < epsilon) (aSk : epsilon < 1 / 2) (hD : 0 ≤ D)
    (hd : ∀ k, ((E.flow.metric (t k)).edist 0 (x k)).toReal *
      Real.sqrt ((E.flow.connection (t k)).aF (x k)) ≤ D) :
    ∃ aZH F : ℝ, 0 < aZH ∧ 0 < F ∧ ∀ᶠ k in atTop,
      ∃ N : jRO E (t (L.subsequence k)) (ht _) epsilon,
        acJ (E.flow.metric (t (L.subsequence k))) ‖x (L.subsequence k)‖ <
          N.a - N.b * epsilon⁻¹ ∧
        (N.a + N.b * epsilon⁻¹) *
          Real.sqrt ((afJ P E t x ht hR).scale (L.subsequence k)) ≤ aZH ∧
        avv (E.flow.metric (t (L.subsequence k)))
          (E.apb _ (ht _)) (E.complete _ (ht _)) N.a *
          Real.sqrt ((afJ P E t x ht hR).scale (L.subsequence k)) ≤ F := by
  obtain ⟨T, hT, aMH⟩ := xd3 P E he aSk
  let J := T + epsilon⁻¹ + 1
  have hel : 0 < epsilon⁻¹ := inv_pos.mpr he
  have hJ : 0 < J := by dsimp only [J]; positivity
  obtain ⟨y, m, U, B, hm, _hU, hB, hcenter⟩ :=
    xdU P E t x ht hR L A hD hJ hd
  let fWy := Real.sqrt m
  have xep : 0 < fWy := Real.sqrt_pos.mpr hm
  let aZH := D + B + fWy⁻¹ * epsilon⁻¹ + 1
  let F := 2 * fWy⁻¹
  have fJN : 0 < aZH := by dsimp only [aZH]; positivity
  have hF : 0 < F := by dsimp only [F]; positivity
  have jg : Tendsto (fun k => (afJ P E t x ht hR).scale (L.subsequence k))
      atTop atTop := by
    simpa only [cCa, Function.comp_def] using
      hR.comp L.ahP.tendsto_atTop
  refine ⟨aZH, F, fJN, hF, ?_⟩
  filter_upwards [hcenter, jg.eventually_ge_atTop (T / m)] with k hk abo
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (afJ P E t x ht hR).aez (L.subsequence k)
  let g : RiemannianMetric 3 V := E.flow.metric (t (L.subsequence k))
  let G : RiemannianMetric 3 V := M13.ado g Q hQ
  let alH := E.apb (t (L.subsequence k)) (ht _)
  let hc := E.complete (t (L.subsequence k)) (ht _)
  let z := x (L.subsequence k)
  let y' := ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val
  let R := (E.flow.connection (t (L.subsequence k))).aF y'
  have aja : 0 < R := E.ahx (ht _) y'
  have lTB : 0 < Real.sqrt R := Real.sqrt_pos.mpr aja
  have pBb : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  change m * Q ≤ R ∧ R ≤ U * Q ∧
    J + acJ g ‖z‖ * Real.sqrt R < acJ g ‖y'‖ * Real.sqrt R ∧
    G.edist z y' < ENNReal.ofReal B at hk
  have tW : T ≤ R := calc
    T = T / m * m := (div_mul_cancel₀ T hm.ne').symm
    _ ≤ Q * m := mul_le_mul_of_nonneg_right abo hm.le
    _ = m * Q := mul_comm _ _
    _ ≤ R := hk.1
  have dPW : 0 ≤ acJ g ‖z‖ := by
    simpa only [aXq] using
      (aRr g).monotone (norm_nonneg z)
  have lTC : 0 ≤ acJ g ‖y'‖ := by
    simpa only [aXq] using
      (aRr g).monotone (norm_nonneg y')
  have acH : T ≤ (g.edist 0 y').toReal * Real.sqrt R := by
    rw [dql g alH hc P, ENNReal.toReal_ofReal lTC]
    have hh := hk.2.2.1
    have hnonneg := mul_nonneg dPW lTB.le
    dsimp only [J] at hh
    linarith only [hh, hnonneg, hel]
  obtain ⟨N, hNa, hNb, _hNQ⟩ := aMH (t (L.subsequence k)) (ht _) y' tW acH
  have ffv : N.b * Real.sqrt R = 1 := by rw [hNb]; exact inv_mul_cancel₀ lTB.ne'
  have hbase : acJ g ‖z‖ < N.a - N.b * epsilon⁻¹ := by
    apply (mul_lt_mul_iff_of_pos_right lTB).mp
    have zF : (N.a - N.b * epsilon⁻¹) * Real.sqrt R =
        N.a * Real.sqrt R - epsilon⁻¹ := by
      rw [sub_mul]
      congr 1
      calc
        _ = (N.b * Real.sqrt R) * epsilon⁻¹ := by ring
        _ = _ := by rw [ffv, one_mul]
    rw [zF, hNa]
    have hh := hk.2.2.1
    dsimp only [J] at hh
    linarith only [hh, hT]
  have htip : G.edist 0 z ≤ ENNReal.ofReal D := by
    have heq := M13.b0d g G (Diffeomorph.refl (𝓡 3) V ∞) Q hQ
      (M13.aNS g Q hQ) 0 z
    change G.edist 0 z = ENNReal.ofReal (Real.sqrt Q) * g.edist 0 z at heq
    have hh : (g.edist 0 z).toReal * Real.sqrt Q ≤ D := by
      simpa only [g, z, Q, cCa] using hd (L.subsequence k)
    rw [heq, ← ENNReal.ofReal_toReal (g.edist_ne_top 0 z),
      ← ENNReal.ofReal_mul pBb.le, mul_comm]
    exact ENNReal.ofReal_le_ofReal hh
  have azo : G.edist 0 y' ≤ ENNReal.ofReal (D + B) := calc
    _ ≤ G.edist 0 z + G.edist z y' :=
      @edist_triangle V G.toEMetricSpace.toPseudoEMetricSpace 0 z y'
    _ ≤ ENNReal.ofReal D + ENNReal.ofReal B := add_le_add htip hk.2.2.2.le
    _ = _ := (ENNReal.ofReal_add hD hB.le).symm
  have xer : N.a * Real.sqrt Q ≤ D + B := by
    rw [dql G
      (b6S alH Q hQ)
      (cCc g hc Q hQ) P, jRR] at azo
    have hh := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hD hB.le)).mp azo
    rw [hNa]
    simpa only [mul_comm] using hh
  have pBc : N.b * Real.sqrt Q ≤ fWy⁻¹ := by
    have yT : fWy * Real.sqrt Q ≤ Real.sqrt R := by
      simpa only [fWy, Real.sqrt_mul hm.le] using Real.sqrt_le_sqrt hk.1
    have h := mul_le_mul_of_nonneg_right yT N.b_pos.le
    rw [mul_comm (Real.sqrt R), ffv] at h
    have hh : (N.b * Real.sqrt Q) * fWy ≤ 1 := by nlinarith only [h]
    simpa only [one_div] using (le_div_iff₀ xep).mpr hh
  refine ⟨N, hbase, ?_, ?_⟩
  · have hw := mul_le_mul_of_nonneg_right pBc hel.le
    dsimp only [aZH]
    nlinarith only [xer, hw]
  · have hf := mul_lt_mul_of_pos_right N.radius pBb
    dsimp only [F]
    nlinarith only [hf, pBc]
end PoincareMT.lN.aiF
end
