/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part483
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
theorem lb6
    (N : ajz) {K delta r q mu alpha h : ℝ}
    (hK : N.aW9 K) (hdelta : 0 < delta) (aGb : delta < 1 / 100)
    (hq : 0 < q) (hqr : 2 * q ≤ r) (hh : 0 < h) (hhq : h ≤ q / 100)
    (aqn : N.bdL delta r) (aal : 100 * delta / q ≤ alpha)
    (aeW : aAU N.metric < mu)
    (aed : max K 0 * mu + delta ≤ Real.pi / 2)
    (oq : Real.sqrt (max K 1) * q ≤ 1 / 2)
    (bAi : aAU N.metric < (1 - delta) ^ 2 * h * (q / 10))
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma)
    {x y T : ℝ} (hT : 0 < T) (hTh : T ≤ h) (hgi : InjOn gamma (Icc 0 T))
    (h0 : gamma 0 = r9 1 x)
    (h1 : gamma T = r9 1 y)
    (lU : ∀ t ∈ Ioo 0 T, 1 < ‖gamma t‖)
    (ow : N.metric.og gamma (Icc 0 T))
    (hunit : N.metric.inner (gamma 0) (deriv gamma 0) (deriv gamma 0) = 1)
    (horth : N.metric.inner (r9 1 x)
      (deriv (r9 1) x) (deriv gamma 0) = 0)
    (as2 : 0 < inner ℝ (r9 1 x) (deriv gamma 0))
    (yP : LinearIndependent ℝ
      (![deriv (r9 1) y, deriv gamma T] : Fin 2 → d6))
    (p8 : |y - x| < acA)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hUV : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (cW : frontier U = frontier V)
    (hsub : closure U ⊆ ap4)
    (hfU : frontier U = r9 1 '' Icc (min x y) (max x y) ∪
      gamma '' Icc 0 T)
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
  by_cases tO : aki N.metric 1 (min x y) (max x y) ≤ r
  · have hclosed : closure U ∪ closure V = univ := by
      apply eq_univ_of_forall
      intro p
      by_cases hp : p ∈ frontier U
      · exact Or.inl (frontier_subset_closure hp)
      · have hp' : p ∈ U ∪ V := by simpa only [hcover, mem_compl_iff] using hp
        exact hp'.elim (fun h => Or.inl (subset_closure h))
          (fun h => Or.inr (subset_closure h))
    exact lcW N hg hT hgi h0 h1 lU
      ow hunit horth as2 yP p8 hU hV hUV hfU cW.symm hclosed hpV
      hsub hK aqn aeW aed tO
  have hxy : x ≠ y := by
    intro hxy
    have aAW : gamma 0 = gamma T := by rw [h0, h1, hxy]
    exact hT.ne (hgi ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ aAW)
  have rP :
      (gamma 0 = r9 1 (min x y) ∧
        gamma T = r9 1 (max x y)) ∨
      (gamma 0 = r9 1 (max x y) ∧
        gamma T = r9 1 (min x y)) := by
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy, max_eq_right hxy]
      exact Or.inl ⟨h0, h1⟩
    · rw [min_eq_right hxy, max_eq_left hxy]
      exact Or.inr ⟨h0, h1⟩
  exact uPO N hK hdelta aGb hq hqr hh hhq
    aqn aal aeW aed oq bAi hU hV hpV hbV hUV hcover cW hsub
    (min_lt_max.mpr hxy) (by simpa only [max_sub_min_eq_abs] using p8)
    (lt_of_not_ge tO) hg hT hTh hgi rP lU ow hunit hfU e he normal height
    (fun p _ => hbase p) (fun p _ => hderiv p) (fun p _ => a0A p)
    (fun p _ => bvA p) (fun p _ => bvB p) (fun p _ => aq5 p)
    (fun p _ => beR p) (fun p _ => d7 p)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
universe u
namespace PoincareMT
theorem wA5 : jzD.{u} := by
  constructor
  intro _m28 m34 m35 m36 m44 _m15 _m43 m45 m46 m47 m48 P m49 m50 epsilon hepsilon
  obtain ⟨S₀, cQ⟩ := m45.eaT m34 m35 m36 m44 epsilon hepsilon
  obtain ⟨d, hd, B, N, C, _E, _hupper, aqD, _hstandard, _hconstants,
      jMZ, chk, count⟩ :=
    wBe S₀ P m49 m46 m47 m48
  let S := (S₀.evR B).bXE d hd
  let A : bfZ S := (S₀.pmE B).bXE d hd
  have aix : (auj.schedule S N C).Delta 0 ≤ d := aqD
  refine ⟨S.constants, auj.schedule S N C, ?_, ?_, ?_⟩
  · change 2 * S.setup.epsilon ≤ epsilon
    rw [jMZ]
    exact cQ
  · intro delta _hmono _hpositive j8 F H pref
    exact M51.wBf S N C A P m50 d aix chk count
      delta j8 F H pref
  · intro M _ _ _ _ _ _ _ _ _ _ I hRP delta hmono mo j8
    exact M51.wBg S N C A P m50 d aix chk count
      I hRP delta hmono mo j8
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
local notation "V" => cZ
theorem w9r
    (P : aov) {g₀ : k5}
    (E : agj g₀) {theta epsilon Y : ℝ}
    (lX : 0 < theta) (a79 : theta < E.flow.base.lifetime)
    (he : 0 < epsilon) (aSk : epsilon < 1 / 2) (hY : 0 ≤ Y) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ t ∈ Icc 0 theta, ∀ x : V,
      acJ (E.flow.metric t) ‖x‖ ≤ Y →
        Nonempty (bm4 E.atlas E.flow t epsilon C x) := by
  obtain ⟨A, hA, rP⟩ := w86
    P.curvature E lX a79 he aSk
  let a := A + Y + 2 * epsilon⁻¹ + 1
  have hel : 0 < epsilon⁻¹ := inv_pos.mpr he
  have ha : 0 < a := by dsimp only [a]; positivity
  have hAa : A ≤ a := by dsimp only [a]; linarith only [hY, hel]
  let aZH := a + 2 * epsilon⁻¹
  have fJN : 0 < aZH := by dsimp only [aZH]; positivity
  obtain ⟨K, hK, o7⟩ := xad
    P.curvature E ⟨lX.le, a79⟩ aZH
  obtain ⟨B, hB, hbounds⟩ := xae E
    ⟨lX.le, a79⟩ hK
  let F := 2 * E.bf0.bDf + 1
  have hF : 0 < F := by
    dsimp only [F]
    linarith only [E.bf0.cJv]
  obtain ⟨Cv, hCv, eUw⟩ := xaf P E
    ⟨lX.le, a79⟩ ha.le (show 0 ≤ 3 * F by positivity)
  let d := B ^ (-1 / 2 : ℝ)
  let v := B ^ (-3 / 2 : ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos hB _
  have hv : 0 < v := Real.rpow_pos_of_pos hB _
  let dzm := aZH ^ 3 * (Real.pi * 4 / 3)
  have ohb : 0 < dzm := by dsimp only [dzm]; positivity
  let Cd := 2 * aZH / d + 1
  let Cm := dzm / v + 1
  have hCd : 0 < Cd := by dsimp only [Cd]; positivity
  have hCm : 0 < Cm := by dsimp only [Cm]; positivity
  let C₀ := Cv + B ^ 2 + B + Cd + Cm + 1
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, hC₀, ?_⟩
  intro C hC t ht x hx
  have hCpos : 0 < C := hC₀.trans_le hC
  have lS3 : Cv ≤ C := by dsimp only [C₀] at hC; nlinarith only [hC, hB, hCd, hCm]
  have hBC : B ≤ C := by dsimp only [C₀] at hC; nlinarith only [hC, hCv, hCd, hCm]
  have xag : B ^ 2 < C := by
    dsimp only [C₀] at hC
    linarith only [hC, hCv, hB, hCd, hCm]
  have pz9 : Cd ≤ C := by dsimp only [C₀] at hC; nlinarith only [hC, hCv, hB, hCm]
  have jQp : Cm ≤ C := by dsimp only [C₀] at hC; nlinarith only [hC, hCv, hB, hCd]
  have htime : t ∈ Ico 0 E.flow.base.lifetime := ⟨ht.1, ht.2.trans_lt a79⟩
  let g := E.flow.metric t
  let D := E.flow.connection t
  let alH := E.apb t htime
  let hc := E.complete t htime
  let Q := D.aF
    (bea P.curvature E.flow.base E.apb t a •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  let b := (Real.sqrt Q)⁻¹
  let a' := a - b * epsilon⁻¹
  let Q' := D.aF
    (bea P.curvature E.flow.base E.apb t a' •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  let b' := (Real.sqrt Q')⁻¹
  let R := a + b * epsilon⁻¹
  have hQ : 0 < Q := E.ahx htime _
  have hQ' : 0 < Q' := E.ahx htime _
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hQ)
  have hb' : 0 < b' := inv_pos.mpr (Real.sqrt_pos.mpr hQ')
  have hunit : Q * b ^ 2 = 1 := by
    dsimp only [b]
    rw [inv_pow, Real.sq_sqrt hQ.le, mul_inv_cancel₀ hQ.ne']
  have bHE : Q' * b' ^ 2 = 1 := by
    dsimp only [b']
    rw [inv_pow, Real.sq_sqrt hQ'.le, mul_inv_cancel₀ hQ'.ne']
  obtain ⟨j6, bvD, cY6, oM, acH, oT⟩ := rP t ht a hAa
  change 0 < a' ∧ acF epsilon 0 (bDn
    (fun u => Q * aQE P.curvature E.flow.base E.apb t
      (a + b * u) ^ 2) 1) at j6
  change 0 < a' - b' * epsilon⁻¹ ∧ acF epsilon 0 (bDn
    (fun u => Q' * aQE P.curvature E.flow.base E.apb t
      (a' + b' * u) ^ 2) 1) at bvD
  have hfeq : aQE P.curvature E.flow.base E.apb t =
      avv g alH hc := by
    convert! bXP P.curvature E.flow.base E.apb htime using 1
  rw [hfeq] at j6 bvD acH oT
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRR : R ≤ aZH := by
    have h := mul_le_mul_of_nonneg_right cY6.le hel.le
    dsimp only [R, aZH]
    linarith only [h]
  have hcenter : acJ g ‖x‖ < a' := by
    have h := mul_lt_mul_of_pos_right cY6 hel
    dsimp only [a', a]
    linarith only [hx, h, hA]
  have lU (y : V) (hy : y ∈ g.ball 0 R) : y ∈ K := by
    have hrad : acJ g ‖y‖ < R := by
      change g.edist 0 y < ENNReal.ofReal R at hy
      rw [dql g alH hc P] at hy
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by
        simpa only [aXq] using
          (aRr g).monotone (norm_nonneg y)) |>.mp hy
    exact o7 t ht y (hrad.le.trans hRR)
  have hbound (y : V) (hy : y ∈ g.ball 0 R) := hbounds t ht y (lU y hy)
  have hzero : (0 : V) ∈ g.ball 0 R := by
    change g.edist 0 0 < ENNReal.ofReal R
    rw [show g.edist 0 0 = 0 from @edist_self V g.toEMetricSpace.toPseudoEMetricSpace 0]
    exact ENNReal.ofReal_pos.mpr hR
  let S := aem g D (g.ball 0 R)
  have hbounded : BddAbove (range fun z : g.ball 0 R => D.aF z.1) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (hbound z z.property).2.1
  have aAO : 0 < S := (E.ahx htime 0).trans_le
    (le_csSup hbounded ⟨⟨0, hzero⟩, rfl⟩)
  have hSB : S ≤ B := by
    change sSup (range fun z : g.ball 0 R => D.aF z.1) ≤ B
    apply csSup_le (s := range fun z : g.ball 0 R => D.aF z.1)
      ⟨D.aF 0, ⟨⟨0, hzero⟩, rfl⟩⟩
    rintro _ ⟨z, rfl⟩
    exact (hbound z z.property).2.1
  have hdS : d ≤ S ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos aAO hSB (by norm_num)
  have hvS : v ≤ S ^ (-3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos aAO hSB (by norm_num)
  have hdiam : 2 * R ≤ C * S ^ (-1 / 2 : ℝ) := by
    have xah : 2 * aZH / d < C := by dsimp only [Cd] at pz9; linarith only [pz9]
    exact (mul_le_mul_of_nonneg_left hRR (by norm_num)).trans
      (((div_lt_iff₀ hd).mp xah).le.trans
        (mul_le_mul_of_nonneg_left hdS hCpos.le))
  have hvol : R ^ 3 * (Real.pi * 4 / 3) < C * S ^ (-3 / 2 : ℝ) := by
    have xai : dzm / v < C := by dsimp only [Cm] at jQp; linarith only [jQp]
    have xaj : R ^ 3 * (Real.pi * 4 / 3) ≤ dzm :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRR 3) (by positivity)
    exact xaj.trans_lt (((div_lt_iff₀ hv).mp xai).trans_le
      (mul_le_mul_of_nonneg_left hvS hCpos.le))
  let q : aZ := ⟨EuclideanSpace.single (2 : Fin 3) (1 : ℝ), by simp⟩
  have hscalar (s : ℝ) (hs : 0 < s) :
      D.aF (a9i g alH hc (s • q.val)) =
        D.aF (bea P.curvature E.flow.base E.apb
          t s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    rw [(eUu P D alH _).1,
      lRN, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
      norm_eq_of_mem_sphere, mul_one]
    congr 2
    convert! (fmk P.curvature E.flow.base E.apb htime s).symm
      using 1
  refine ⟨pAa P E t htime x q a b b' Q Q' epsilon C
    hb hb' hQ hQ' he aSk hCpos hunit bHE j6.1 bvD.1 oM hcenter
    (hscalar a ha) (hscalar a' j6.1) j6.2 bvD.2 acH oT ?_ hdiam hvol ?_ ?_ ?_⟩
  · intro y hy z hz
    have hratio : B < C * B⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (lt_div_iff₀ hB).mpr
      simpa only [pow_two] using xag
    exact (hbound z hz).2.1.trans_lt (hratio.trans_le
      (mul_le_mul_of_nonneg_left (hbound y hy).1 hCpos.le))
  · intro y hy r hr aSD _hscale
    have aDS : avv g alH hc a ≤ F := by
      have h := itK P.curvature E.bf0 E.flow.base
        htime alH a ha
      have hsq : avv g alH hc a ^ 2 ≤
          2 * E.bf0.bDf := h.2.1
      dsimp only [F]
      nlinarith only [hsq, sq_nonneg (avv g alH hc a - 1)]
    exact eUw C lS3 t ht y (by
      change acJ g ‖y‖ ≤ a
      have hw : 0 < b * epsilon⁻¹ := mul_pos hb hel
      linarith only [hy, hw]) r hr
      (aSD.trans (mul_le_mul_of_nonneg_left aDS (by norm_num)))
  · intro y hy
    exact (hbound y hy).2.2.1.trans_le (mul_le_mul_of_nonneg_right hBC
      (Real.rpow_nonneg (E.ahx htime y).le _))
  · intro y hy
    exact (hbound y hy).2.2.2.trans_le (mul_le_mul_of_nonneg_right hBC (sq_nonneg _))
end PoincareMT.lN.Uniqueness
end
