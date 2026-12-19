/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part398
import PoincareCore.Part401
import PoincareCore.Part399
import PoincareCore.Part402
import PoincareCore.Part400
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => ConnectedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => MeasurableSpace
local notation:max "Qh" => BorelSpace
local notation:max "Qi" => OpenPartialHomeomorph
local notation:max "Qj" => MetricSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 800000
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.aaz
theorem vbw :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qf (𝓡 3) ∞ M] [Qg M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      closure (⋃ i ∈ C.shape.active,
        (C.b9 i).region (-(3 * epsilon⁻¹ / 4)) (3 * epsilon⁻¹ / 4)) ⊆
        ⋃ i ∈ C.shape.active, (C.b9 i).carrier := by
  obtain ⟨oB, he0, cgi, adh⟩ :=
    d9.jBG.{u} (α := 1 / 2) (by norm_num)
  refine ⟨oB, he0, cgi, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C he x hx
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qc (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  by_contra atQ
  obtain ⟨i0, hi0⟩ := C.aBj
  let D := (C.b9 i0).connection
  let L := epsilon⁻¹
  have aqp : 0 < epsilon := C.aaX i0 hi0 ▸ (C.b9 i0).epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have hroot : 0 < Real.sqrt (1 - epsilon) := Real.sqrt_pos.mpr (by linarith [he.trans cgi])
  have hscalar (N : d9 g) (z : M) :
      N.connection.aF z = D.aF z := by
    unfold aO.aF aO.e4
    simp_rw [N.connection.eO5 D z]
  let K := |D.aF x| + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  let rho := Real.sqrt (1 / (2 * K))
  have jD : 0 < rho := Real.sqrt_pos.mpr (by positivity)
  have ePk : rho ^ 2 = 1 / (2 * K) := Real.sq_sqrt (by positivity)
  have bS6 : rho ^ 2 * K = 1 / 2 := by
    rw [ePk]
    field_simp
  have jg {i : ℤ} (hi : i ∈ C.shape.active) {z : M}
      (hz : z ∈ (C.b9 i).carrier) (hzK : D.aF z < K) :
      rho ≤ (C.b9 i).scale := by
    have h := adh (C.b9 i) (by rw [C.aaX i hi]; exact he) z hz
    rw [hscalar] at h
    have jG : (1 : ℝ) / 2 < (C.b9 i).scale ^ 2 * D.aF z := by
      linarith [(abs_lt.mp h).1]
    have j4 := mul_lt_mul_of_pos_left hzK (sq_pos_of_pos (C.b9 i).iO)
    by_contra hn
    have hsq : (C.b9 i).scale ^ 2 < rho ^ 2 :=
      (sq_lt_sq₀ (C.b9 i).iO.le jD.le).mpr (lt_of_not_ge hn)
    have hprod := mul_lt_mul_of_pos_right hsq hK
    rw [bS6] at hprod
    linarith
  let d := rho * Real.sqrt (1 - epsilon) * (L / 4)
  have hd : 0 < d := mul_pos (mul_pos jD hroot) (div_pos hL (by norm_num))
  let W := {z | D.aF z < K} ∩ {z | g.edist z x < ENNReal.ofReal d}
  have hW : IsOpen W :=
    (isOpen_lt D.ayr continuous_const).inter
      (isOpen_lt (continuous_id.edist continuous_const) continuous_const)
  have hxW : x ∈ W := by
    refine ⟨?_, ?_⟩
    · change D.aF x < |D.aF x| + 1
      linarith [le_abs_self (D.aF x)]
    · change edist x x < ENNReal.ofReal d
      simpa only [edist_self] using ENNReal.ofReal_pos.mpr hd
  obtain ⟨z, hzW, hzV⟩ := mem_closure_iff.mp hx W hW hxW
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hzV
  have fEC : x ∉ (C.b9 i).carrier := by
    intro hxi
    exact atQ (mem_iUnion₂.mpr ⟨i, hi, hxi⟩)
  have lmW := jg hi hzi.1 hzW.1
  have mJ : |((C.b9 i).dD z).2| < 3 * L / 4 :=
    abs_lt.mpr hzi.2
  have ahb : L / 4 ≤ L - |((C.b9 i).dD z).2| := by linarith
  have vbx : 0 < L - |((C.b9 i).dD z).2| := by linarith
  have jG := (C.b9 i).ctK z x
  simp only [d9.aDE, if_pos hzi.1, if_neg fEC, sub_zero,
    C.aaX i hi] at jG
  rw [abs_of_pos vbx] at jG
  have bOo : d ≤ (C.b9 i).scale * Real.sqrt (1 - epsilon) *
      (L - |((C.b9 i).dD z).2|) := by
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right lmW hroot.le) ahb
      (by positivity) (mul_nonneg (C.b9 i).iO.le hroot.le)
  exact (not_le_of_gt hzW.2) ((ENNReal.ofReal_le_ofReal bOo).trans jG)
theorem jBT :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qf (𝓡 3) ∞ M] [Qg M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
        ((C.b9 (i + 1)).center ∈
              closure ((C.b9 i).region 0 epsilon⁻¹) ∧
            (C.b9 (i + 1)).center ∉ (C.b9 i).carrier) ∨
          ((C.b9 i).center ∈
              closure ((C.b9 (i + 1)).region (-epsilon⁻¹) 0) ∧
            (C.b9 i).center ∉ (C.b9 (i + 1)).carrier)) →
      frontier (⋃ i ∈ C.shape.active, (C.b9 i).carrier) ⊆
        match C.shape with
        | .finite a b =>
            closure ((C.b9 a).region (-epsilon⁻¹) 0) ∪
              closure ((C.b9 b).region 0 epsilon⁻¹)
        | .forward a => closure ((C.b9 a).region (-epsilon⁻¹) 0)
        | .backward b => closure ((C.b9 b).region 0 epsilon⁻¹)
        | .aD7 => ∅ := by
  obtain ⟨dbc, hM, gxS, agG⟩ := vbw.{u}
  obtain ⟨avU, hS, _, jg⟩ :=
    d9.b1i.{u} (α := 1 / 100) (by norm_num)
  let B := Real.sqrt 2 * (Real.pi + 1)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hden : 0 < 1000 * (B + 1) := by positivity
  refine ⟨min dbc (min avU (1 / (1000 * (B + 1)))),
    lt_min hM (lt_min hS (div_pos zero_lt_one hden)),
    (min_le_left _ _).trans gxS, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C he bcq
  classical
  obtain ⟨i0, hi0⟩ := C.aBj
  have aqp : 0 < epsilon := C.aaX i0 hi0 ▸ (C.b9 i0).epsilon_pos
  let L := epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr aqp
  have heM : epsilon ≤ dbc := he.trans (min_le_left _ _)
  have heS : epsilon ≤ avU :=
    (he.trans (min_le_right _ _)).trans (min_le_left _ _)
  have cgi : epsilon ≤ 1 / 200 := heM.trans gxS
  have cQ : epsilon ≤ 1 / (1000 * (B + 1)) :=
    (he.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hBL : B ≤ L / 1000 := by
    have h := (le_div_iff₀ hden).mp cQ
    have hBe : B * epsilon ≤ 1 / 1000 := by nlinarith
    calc
      B ≤ (1 / 1000) / epsilon := (le_div_iff₀ aqp).mpr hBe
      _ = L / 1000 := by dsimp only [L]; ring
  have hb : (99 : ℝ) / 100 ≤ Real.sqrt (1 - epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hp : Real.sqrt (1 + epsilon) ≤ (101 : ℝ) / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hpair (N R : d9 g) (hNe : N.epsilon = epsilon)
      (hRe : R.epsilon = epsilon) (hinter : (N.carrier ∩ R.carrier).Nonempty)
      (hQ : N.region (L / 2) L ⊆ R.carrier ∧
        R.region (-L) (-L / 2) ⊆ N.carrier)
      (ars : N.carrier ∩ R.carrier ⊆
        N.region (-L / 2) L ∩ R.region (-L) (L / 2))
      (hy : R.center ∈ closure (N.region 0 L)) (aoF : R.center ∉ N.carrier) :
      N.region (L / 2) L ⊆ R.region (-(3 * L / 4)) (3 * L / 4) ∧
      R.region (-L) (-L / 2) ⊆ N.region (-(3 * L / 4)) (3 * L / 4) := by
    have hr : 0 < N.scale := N.iO
    have hratio := (jg N R (by rw [hNe]; exact heS)
      (by rw [hRe]; exact heS) hinter).2
    have b5Z : (99 : ℝ) / 100 * N.scale ≤ R.scale :=
      ((lt_div_iff₀ N.iO).mp
        (show (99 : ℝ) / 100 < R.scale / N.scale by
          linarith [(abs_lt.mp hratio).1])).le
    have c9h : (9801 : ℝ) / 10000 * N.scale ≤
        R.scale * Real.sqrt (1 - epsilon) := by
      calc
        _ = ((99 / 100) * N.scale) * (99 / 100) := by ring
        _ ≤ _ := mul_le_mul b5Z hb (by norm_num) R.iO.le
    have hc := (R.aDr R.center).mp R.aay
    have dRp {z : M} (hz : z ∈ R.carrier) :
        ENNReal.ofReal ((9801 : ℝ) / 10000 * N.scale * |(R.dD z).2|) ≤
          g.edist z R.center := by
      have hdiff : R.aDE z - R.aDE R.center =
          -|(R.dD z).2| := by
        simp only [d9.aDE, if_pos hz, if_pos hc.1, hc.2,
          abs_zero, sub_zero]
        ring
      have hd := R.ctK z R.center
      rw [hdiff, abs_neg, abs_abs, hRe] at hd
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right c9h (abs_nonneg _))).trans hd
    have j4 {z : M} (hz : z ∈ N.carrier) {t : ℝ} (ht : 0 < t)
        (ju : L - (N.dD z).2 ≤ t * L) :
        g.edist z R.center ≤
          ENNReal.ofReal (N.scale * (101 / 100) * (t * L + L / 1000)) := by
      have hu := N.dRq hz (by simpa only [hNe] using hy) aoF
      rw [hNe] at hu
      apply hu.trans (ENNReal.ofReal_le_ofReal ?_)
      change N.scale * Real.sqrt (1 + epsilon) *
        (L - (N.dD z).2 + B) ≤ _
      calc
        _ ≤ N.scale * Real.sqrt (1 + epsilon) * (t * L + B) :=
          mul_le_mul_of_nonneg_left (add_le_add ju le_rfl)
            (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
        _ ≤ N.scale * (101 / 100) * (t * L + B) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp N.iO.le)
            (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hBL) (by positivity)
    constructor
    · intro z hz
      have hzR := hQ.1 hz
      refine ⟨hzR, ?_⟩
      apply abs_lt.mp
      by_contra hn
      have abo : 3 * L / 4 ≤ |(R.dD z).2| := le_of_not_gt hn
      have hu : g.edist z R.center ≤
          ENNReal.ofReal ((50601 : ℝ) / 100000 * N.scale * L) := by
        convert j4 hz.1 (t := 1 / 2) (by norm_num) (by linarith [hz.2.1]) using 1
        congr 1
        ring
      have hd : ENNReal.ofReal ((735075 : ℝ) / 1000000 * N.scale * L) ≤
          g.edist z R.center := by
        apply (ENNReal.ofReal_le_ofReal ?_).trans (dRp hzR)
        calc
          _ = ((9801 : ℝ) / 10000 * N.scale) * (3 * L / 4) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left abo (by positivity)
      have hstrict : ENNReal.ofReal ((50601 : ℝ) / 100000 * N.scale * L) <
          ENNReal.ofReal ((735075 : ℝ) / 1000000 * N.scale * L) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        nlinarith [mul_pos N.iO hL]
      exact (not_le_of_gt hstrict) (hd.trans hu)
    · intro z hz
      have hzN := hQ.2 hz
      have hover := ars ⟨hzN, hz.1⟩
      refine ⟨hzN, by linarith [hover.1.2.1], ?_⟩
      by_contra hn
      have tW : 3 * L / 4 ≤ (N.dD z).2 := le_of_not_gt hn
      have hu : g.edist z R.center ≤
          ENNReal.ofReal ((25351 : ℝ) / 100000 * N.scale * L) := by
        convert j4 hzN (t := 1 / 4) (by norm_num) (by linarith) using 1
        congr 1
        ring
      have o8 : L / 2 ≤ |(R.dD z).2| := by
        have bLR : (R.dD z).2 < -L / 2 := hz.2.2
        rw [abs_of_neg (by linarith : (R.dD z).2 < 0)]
        linarith
      have hd : ENNReal.ofReal ((49005 : ℝ) / 100000 * N.scale * L) ≤
          g.edist z R.center := by
        apply (ENNReal.ofReal_le_ofReal ?_).trans (dRp hz.1)
        calc
          _ = ((9801 : ℝ) / 10000 * N.scale) * (L / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left o8 (by positivity)
      have hstrict : ENNReal.ofReal ((25351 : ℝ) / 100000 * N.scale * L) <
          ENNReal.ofReal ((49005 : ℝ) / 100000 * N.scale * L) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        nlinarith [mul_pos N.iO hL]
      exact (not_le_of_gt hstrict) (hd.trans hu)
  have aE3 (i : ℤ) (hi : i ∈ C.shape.active) (fOa : i + 1 ∈ C.shape.active) :
      (C.b9 i).region (L / 2) L ⊆
          (C.b9 (i + 1)).region (-(3 * L / 4)) (3 * L / 4) ∧
        (C.b9 (i + 1)).region (-L) (-L / 2) ⊆
          (C.b9 i).region (-(3 * L / 4)) (3 * L / 4) := by
    have hQ := C.aBY i hi fOa
    have ars := C.aGi i hi fOa
    rcases bcq i hi fOa with yI | aEm
    · exact hpair (C.b9 i) (C.b9 (i + 1))
        (C.aaX i hi) (C.aaX (i + 1) fOa)
        (C.aX5 i hi fOa) hQ ars yI.1 yI.2
    · have hinter : ((C.b9 (i + 1)).reverse.carrier ∩
          (C.b9 i).reverse.carrier).Nonempty := by
        simpa only [d9.reverse, inter_comm] using C.aX5 i hi fOa
      have hQr : (C.b9 (i + 1)).reverse.region (L / 2) L ⊆
          (C.b9 i).reverse.carrier ∧
          (C.b9 i).reverse.region (-L) (-L / 2) ⊆
          (C.b9 (i + 1)).reverse.carrier := by
        constructor
        · change (C.b9 (i + 1)).reverse.region (L / 2) L ⊆ (C.b9 i).carrier
          rw [d9.bFP]
          simpa only [neg_div, L] using hQ.2
        · change (C.b9 i).reverse.region (-L) (-L / 2) ⊆ (C.b9 (i + 1)).carrier
          rw [d9.bFP]
          simpa only [neg_div, neg_neg, L] using hQ.1
      have hwr : (C.b9 (i + 1)).reverse.carrier ∩ (C.b9 i).reverse.carrier ⊆
          (C.b9 (i + 1)).reverse.region (-L / 2) L ∩
            (C.b9 i).reverse.region (-L) (L / 2) := by
        intro z hz
        have hw := ars ⟨hz.2, hz.1⟩
        constructor
        · simpa only [d9.bFP, neg_div, neg_neg] using hw.2
        · simpa only [d9.bFP, neg_div, neg_neg] using hw.1
      have hyr : (C.b9 i).reverse.center ∈
          closure ((C.b9 (i + 1)).reverse.region 0 L) := by
        change (C.b9 i).center ∈ closure ((C.b9 (i + 1)).reverse.region 0 L)
        rw [d9.bFP]
        simpa only [neg_zero, L] using aEm.1
      have h := hpair (C.b9 (i + 1)).reverse (C.b9 i).reverse
        (C.aaX (i + 1) fOa) (C.aaX i hi)
        hinter hQr hwr hyr aEm.2
      constructor
      · simpa only [d9.bFP, neg_div, neg_neg] using h.2
      · simpa only [d9.bFP, neg_div, neg_neg] using h.1
  let U := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let V := ⋃ i ∈ C.shape.active, (C.b9 i).region (-(3 * L / 4)) (3 * L / 4)
  let E : Set M := match C.shape with
    | .finite a b => closure ((C.b9 a).region (-L) 0) ∪
        closure ((C.b9 b).region 0 L)
    | .forward a => closure ((C.b9 a).region (-L) 0)
    | .backward b => closure ((C.b9 b).region 0 L)
    | .aD7 => ∅
  have hE : IsClosed E := by
    cases hs : C.shape <;> simp only [E, hs]
    · exact isClosed_closure.union isClosed_closure
    · exact isClosed_closure
    · exact isClosed_closure
    · exact isClosed_empty
  have hcover : U ⊆ V ∪ E := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
    have jU := (C.b9 i).aa3 z hzi
    rw [C.aaX i hi] at jU
    by_cases jG : -(3 * L / 4) < ((C.b9 i).dD z).2
    · by_cases j4 : ((C.b9 i).dD z).2 < 3 * L / 4
      · exact Or.inl (mem_iUnion₂.mpr ⟨i, hi, hzi, jG, j4⟩)
      have hpos : z ∈ (C.b9 i).region (L / 2) L :=
        ⟨hzi, by linarith, jU.2.2⟩
      by_cases hn : i + 1 ∈ C.shape.active
      · exact Or.inl (mem_iUnion₂.mpr ⟨i + 1, hn, (aE3 i hi hn).1 hpos⟩)
      have kF : z ∈ closure ((C.b9 i).region 0 L) :=
        subset_closure ⟨hzi, by linarith [hpos.2.1], jU.2.2⟩
      right
      cases hs : C.shape with
      | finite a b =>
          have hii : i ∈ Icc a b := by simpa only [hs, ae6.active] using hi
          have hnn : ¬i + 1 ∈ Icc a b := by simpa only [hs, ae6.active] using hn
          have hib : i = b := by rcases hii with ⟨_, _⟩; simp only [mem_Icc] at hnn; omega
          simpa only [E, hs, hib, mem_union] using Or.inr kF
      | forward a =>
          have hii : a ≤ i := by simpa only [hs, ae6.active, mem_Ici] using hi
          exact False.elim (hn (by simpa only [hs, ae6.active, mem_Ici] using
            (show                   a ≤ i + 1 by omega)))
      | backward b =>
          have hii : i ≤ b := by simpa only [hs, ae6.active, mem_Iic] using hi
          have hnn : ¬i + 1 ≤ b := by simpa only [hs, ae6.active, mem_Iic] using hn
          have hib : i = b := by omega
          simpa only [E, hs, hib] using kF
      | aD7 => exact False.elim (hn (by simp only [hs, ae6.active, mem_univ]))
    · have hneg : z ∈ (C.b9 i).region (-L) (-L / 2) :=
        ⟨hzi, jU.2.1, by linarith⟩
      by_cases hp : i - 1 ∈ C.shape.active
      · have hnext : i - 1 + 1 ∈ C.shape.active := by simpa only [sub_add_cancel] using hi
        have aeH := (aE3 (i - 1) hp hnext).2
        rw [sub_add_cancel] at aeH
        exact Or.inl (mem_iUnion₂.mpr ⟨i - 1, hp, aeH hneg⟩)
      have kF : z ∈ closure ((C.b9 i).region (-L) 0) :=
        subset_closure ⟨hzi, jU.2.1, by linarith [hneg.2.2]⟩
      right
      cases hs : C.shape with
      | finite a b =>
          have hii : i ∈ Icc a b := by simpa only [hs, ae6.active] using hi
          have hpp : ¬i - 1 ∈ Icc a b := by simpa only [hs, ae6.active] using hp
          have hia : i = a := by rcases hii with ⟨_, _⟩; simp only [mem_Icc] at hpp; omega
          simpa only [E, hs, hia, mem_union] using Or.inl kF
      | forward a =>
          have hii : a ≤ i := by simpa only [hs, ae6.active, mem_Ici] using hi
          have hpp : ¬a ≤ i - 1 := by simpa only [hs, ae6.active, mem_Ici] using hp
          have hia : i = a := by omega
          simpa only [E, hs, hia] using kF
      | backward b =>
          have hii : i ≤ b := by simpa only [hs, ae6.active, mem_Iic] using hi
          exact False.elim (hp (by simpa only [hs, ae6.active, mem_Iic] using
            (show                   i - 1 ≤ b by omega)))
      | aD7 => exact False.elim (hp (by simp only [hs, ae6.active, mem_univ]))
  have hU : IsOpen U := isOpen_iUnion (fun i => isOpen_iUnion (fun _ => (C.b9 i).rO))
  intro x hx
  have hout : x ∉ U := by
    have h := hx.2
    change x ∉ interior U at h
    simpa only [hU.interior_eq] using h
  have hmem := closure_mono hcover hx.1
  rw [closure_union, hE.closure_eq] at hmem
  exact hmem.resolve_left (fun h => hout (agG C heM h))
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem bys : T2Space (G.Horizontal x) :=
  FiberBundle.t2Space (Qa ℝ (Fin n)) G.Horizontal x
attribute [local instance] bys
theorem jGe (E : acB G T x)
    (Z W : G.Horizontal x) {s : ℝ} (hs : (Z, s) ∈ E.domain) :
    mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun r : ℝ => E.gamma (Z + r • W) s) 0 (1 : ℝ) =
      (E.differential Z s hs W).val := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have w8 : HasDerivAt (fun r : ℝ => Z + r • W) W 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add Z
  have fJ3 : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, G.Horizontal x))
      (fun r : ℝ => Z + r • W) 0 (1 : ℝ) = W := by
    rw [mfderiv_eq_fderiv, w8.hasFDerivAt.fderiv]
    change (1 : ℝ) • W = W
    exact one_smul ℝ W
  have hchain := mfderiv_comp_apply_of_eq (x := (0 : ℝ))
    ((iil E hs).mdifferentiableAt (by simp))
    w8.differentiableAt.mdifferentiableAt (by simp only [zero_smul, add_zero]) (1 : ℝ)
  rw [fJ3] at hchain
  exact hchain.trans (E.d8Y Z s hs W).symm
theorem o0q (E : acB G T x)
    (Z W : G.Horizontal x) {b c : ℝ} {U : Set ℝ} (hU : IsOpen U) (hzero : 0 ∈ U)
    (akt : ∀ r ∈ U, (Z + r • W, b) ∈ E.domain) (hc : c ∈ Ioo 0 b)
    (hZ : (Z, c) ∈ E.domain) (hker : E.differential Z c hZ W = 0)
    (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j)
    (hlift : ContMDiffAt (gI n) (gI n) ∞ lift (E.gamma Z c)) :
    deriv (fun r : ℝ => (lift (E.gamma (Z + r • W) c)).2.val) 0 = 0 := by
  have hF : MDifferentiableAt (𝓘(ℝ, ℝ)) (gI n)
      (fun r : ℝ => E.gamma (Z + r • W) c) 0 := by
    have h := (jF0 E Z W hU akt hc hzero).comp 0
      (contMDiffAt_const.prodMk contMDiffAt_id)
    exact h.mdifferentiableAt (by simp)
  have hq : MDifferentiableAt (gI n) (𝓡 n)
      (fun q => (lift q).2.val) (E.gamma Z c) :=
    (contMDiff_subtype_val.contMDiffAt.comp _
      (contMDiff_snd.contMDiffAt.comp _ hlift)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) hq hF
    (by simp only [zero_smul, add_zero]) (1 : ℝ)
  rw [jGe E Z W hZ, hker] at hchain
  have vHj : mfderiv (𝓘(ℝ, ℝ)) (𝓡 n)
      (fun r : ℝ => (lift (E.gamma (Z + r • W) c)).2.val) 0 (1 : ℝ) = 0 :=
    hchain.trans (map_zero _)
  have hmf : mfderiv (𝓘(ℝ, ℝ)) (𝓡 n)
      (fun r : ℝ => (lift (E.gamma (Z + r • W) c)).2.val) 0 =
      fderiv ℝ (fun r : ℝ => (lift (E.gamma (Z + r • W) c)).2.val) 0 := mfderiv_eq_fderiv
  have hd : fderiv ℝ (fun r : ℝ => (lift (E.gamma (Z + r • W) c)).2.val) 0 (1 : ℝ) = 0 :=
    (congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) => L 1) hmf).symm.trans vHj
  exact fderiv_apply_one_eq_deriv.symm.trans hd
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {f : ℝ × ℝ → G.Point} {U : Set ℝ} {T b c : ℝ}
  {j : G.jN.index}
  {lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
    G.jN.wA j}
namespace cbk
variable (D : cbk f U T 0 b c 0 j lift)
noncomputable def cue (z : ℝ × Qa ℝ (Fin n)) : ℝ :=
  doC G D.family (Icc 0 b) 0 c z
noncomputable def cmC (y : Qa ℝ (Fin n)) : ℝ :=
  doC G D.family (Icc 0 b) c b (0, y)
noncomputable def cost (z : ℝ × Qa ℝ (Fin n)) : ℝ :=
  D.cue (z.1, (lift (f (c, z.1))).2.val + z.2) +
    D.cmC ((lift (f (c, z.1))).2.val + z.2)
theorem fQx (j5 : aaM.{u} n)
    (hc : c ∈ Ioo 0 b) {z : ℝ × Qa ℝ (Fin n)} (hz : z ∈ D.parameters) :
    ContDiffAt ℝ ∞ D.cue z :=
  (jF3 j5 (hc.1.trans hc.2) D.cgK
    D.smooth (Ioo_subset_Icc_self hc) z hz).contDiffAt (D.cgK.mem_nhds hz)
theorem fQy (j5 : aaM.{u} n)
    (hc : c ∈ Ioo 0 b) {y : Qa ℝ (Fin n)} (hy : (0, y) ∈ D.parameters) :
    ContDiffAt ℝ ∞ D.cmC y :=
  ((vFJ j5 (hc.1.trans hc.2) D.cgK
    D.smooth (Ioo_subset_Icc_self hc) ⟨(hc.1.trans hc.2).le, le_rfl⟩ (0, y) hy).contDiffAt
      (D.cgK.mem_nhds hy)).comp y (contDiffAt_const.prodMk contDiffAt_id)
theorem lww (j5 : aaM.{u} n) (hc : c ∈ Ioo 0 b) :
    ContDiffAt ℝ ∞ D.cost (0, 0) := by
  have ha : ContDiffAt ℝ ∞
      (fun z : ℝ × Qa ℝ (Fin n) => (lift (f (c, z.1))).2.val + z.2) (0, 0) :=
    (D.av5.comp (0, 0) contDiffAt_fst).add contDiffAt_snd
  have hP := D.fQx j5 hc D.aCc
  have hS := D.fQy j5 hc D.aCc
  have hP' : ContDiffAt ℝ ∞ D.cue (0, (lift (f (c, 0))).2.val + 0) := by
    simpa only [add_zero] using hP
  have hS' : ContDiffAt ℝ ∞ D.cmC ((lift (f (c, 0))).2.val + 0) := by
    simpa only [add_zero] using hS
  have d9e := hP'.comp (0, 0) (contDiffAt_fst.prodMk ha)
  have hScomp := hS'.comp (0, 0) ha
  exact d9e.add hScomp
end cbk
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x y : G.Point} {Z : G.Horizontal x}
theorem jF5
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (P : aIj G T τ x y Z) (W : G.Horizontal x)
    {s : ℝ} (hs : s ∈ nU 0 τ)
    (V : G.Horizontal (P.adZ.curve s)) :
    bAC G P.adZ (bTq jo j5 P W)
      s V = 0 := by
  let Q := bTq jo j5 P W
  have hab : 0 < Real.sqrt τ := Real.sqrt_pos.mpr P.path.ad4
  have hC : nU 0 τ = Icc 0 (Real.sqrt τ) := by
    simp only [nU, Real.sqrt_zero]
  obtain ⟨A, hA, hAs⟩ := FiberBundle.gzI
    (I := gI n) (F := Qa ℝ (Fin n)) V
  have hAE : Nonempty (ahK G P.adZ.curve
      (nU 0 τ) (fun r => A (P.adZ.curve r))) := by
    rw [hC]
    apply dok hab
    rw [← hC]
    exact hA.comp_contMDiffOn (P.adZ.smooth.mono P.adZ.adn)
  obtain ⟨EA⟩ := hAE
  have hcont := (gz4 P.adZ Q EA jo j5).continuousOn
  have hz : EqOn (fun r => bAC G P.adZ Q r (A (P.adZ.curve r)))
      (fun _ => 0) (Ioo 0 (Real.sqrt τ)) := fun _ hr =>
    vGb jo j5 P W hr _
  have hclosed := hz.of_subset_closure hcont continuousOn_const
    (by rw [hC]; exact Ioo_subset_Icc_self)
    (by rw [hC, closure_Ioo hab.ne])
  simpa only [hAs] using hclosed hs
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point}
theorem o0M (E : acB G T x) (hτ : 0 ≤ τ) :
    IsOpen {Z | c1m G T τ x E Z} := by
  rw [isOpen_iff_mem_nhds]
  intro Z hZ
  obtain ⟨hZD, hbij, U, hU, hZU, hmin⟩ := hZ
  let q₀ : (G.slices (T - τ)).Point :=
    ⟨E.gamma Z (Real.sqrt τ), by simpa only [Real.sq_sqrt hτ] using E.clock Z _ hZD⟩
  let S := U ∩ {W | (W, Real.sqrt τ) ∈ E.domain}
  have hS : IsOpen S := hU.inter (fiC E (Real.sqrt τ))
  have hSD : ∀ W ∈ S, (W, Real.sqrt τ) ∈ E.domain := fun _ hW => hW.2
  obtain ⟨e, hZe, heS, _, _, vGE⟩ :=
    o0N E hτ q₀ hS hSD ⟨hZU, hZD⟩ hbij
  apply mem_of_superset (e.open_source.mem_nhds hZe)
  intro W hW
  obtain ⟨hWD, ijq⟩ := vGE W hW
  exact ⟨hWD, ijq, U, hU, (heS hW).1, hmin⟩
theorem eQy (E : acB G T x)
    {Z : G.Horizontal x} (hZ : c1m G T τ x E Z) :
    caV G T τ x E Z := by
  obtain ⟨_, _, U, _, hZU, hmin⟩ := hZ
  exact hmin Z hZU
theorem vGF (E : acB G T x)
    (hτ : 0 ≤ τ) {Z : G.Horizontal x} (hZ : c1m G T τ x E Z) :
    ∃ U : Set (G.Horizontal x), IsOpen U ∧ Z ∈ U ∧
      U ⊆ {W | c1m G T τ x E W} ∧
      ∀ W ∈ U, caV G T τ x E W := by
  have aBd := hZ
  obtain ⟨_, _, U, hU, hZU, hmin⟩ := hZ
  exact ⟨U ∩ {W | c1m G T τ x E W},
    hU.inter (o0M E hτ), ⟨hZU, aBd⟩,
    inter_subset_right, fun W hW => hmin W hW.1⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {C : Type u} [Qb C]
  [Qd (Qa ℝ (Fin n)) C] [Qf (𝓡 n) ∞ C]
  [T3Space C] [Qe C] [SecondCountableTopology C]
  [Qg C] [Qh C] {K : mO}
  {e : auf G.e9 (G.oZ.interval K) C}
  {g : aPa e} {F : bY n C K.domain} {iE : ℝ}
  (t₀ : (G.oZ.interval K).Point) (c₀ : C)
  (D : ctB G C K e g F t₀.val iE)
  (v8 : aR5.{u, u} G.wC G.oZ)
include D v8
theorem o15
    (E : acB G t₀.val (e.tol9 (t₀, c₀)))
    (A : apa F t₀.val iE c₀) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (hvalid : t₀.val - τ ∈ K.domain) (W : Qc (𝓡 n) c₀)
    (hW : (g.abS t₀ c₀ W, Real.sqrt τ) ∈ E.domain)
    (U : Set (Qc (𝓡 n) c₀)) (hU : IsOpen U) (hWU : W ∈ U)
    (akt : ∀ V ∈ U, (g.abS t₀ c₀ V, Real.sqrt τ) ∈ E.domain)
    (heq : ∀ V ∈ U, E.gamma (g.abS t₀ c₀ V) (Real.sqrt τ) =
      e.tol9 (⟨t₀.val - τ, hvalid⟩, A.gamma V τ)) :
    Function.Bijective (E.differential (g.abS t₀ c₀ W) (Real.sqrt τ) hW) ↔
      Function.Bijective (A.aGm W τ) := by
  let x := e.tol9 (t₀, c₀)
  have : T2Space (G.Horizontal x) := FiberBundle.t2Space (Qa ℝ (Fin n)) G.Horizontal x
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨metric⟩
  let fQM := (F.metric t₀.val).toRiemannianMetric
  let : NormedAddCommGroup (Qc (𝓡 n) c₀) :=
    (fQM.toCore c₀).toNormedAddCommGroupOfTopology
      (fQM.continuousAt c₀) (fQM.isVonNBounded c₀)
  let : InnerProductSpace ℝ (Qc (𝓡 n) c₀) :=
    .ofCoreOfTopology (fQM.toCore c₀)
      (fQM.continuousAt c₀) (fQM.isVonNBounded c₀)
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : C → Type _) :=
    ⟨fQM⟩
  let L := g.abS t₀ c₀
  let t : (G.oZ.interval K).Point := ⟨t₀.val - τ, hvalid⟩
  let f := dCF D v8 t
  let q₀ := f (A.gamma W τ)
  let B := dCz E τ hτ.le q₀
  have hB := (jF8 E hτ.le q₀ hW).mdifferentiableAt (by simp)
  have hA := (Proofs.M09.ijv A W τ hτ hmax)
    |>.mdifferentiableAt (by simp)
  have hf := (jGv D v8 t).mdifferentiableAt
    (x := A.gamma W τ) (by simp)
  have hlocal : (fun V => B (L V)) =ᶠ[𝓝 W] fun V => f (A.gamma V τ) := by
    filter_upwards [hU.mem_nhds hWU] with V hV
    apply Subtype.ext
    exact (gAq E hτ.le q₀ (akt V hV)).trans (heq V hV)
  have hd := hlocal.mfderiv_eq (I := 𝓘(ℝ, Qc (𝓡 n) c₀)) (I' := 𝓡 n)
  have hleft := mfderiv_comp W hB L.mdifferentiableAt
  have hright := mfderiv_comp W hf hA
  rw [L.mfderiv_eq] at hleft
  have hcomp : (mfderiv (𝓘(ℝ, G.Horizontal (e.tol9 (t₀, c₀)))) (𝓡 n)
      B (L W)).comp L.toContinuousLinearMap =
      (mfderiv (𝓡 n) (𝓡 n) f (A.gamma W τ)).comp (A.aGm W τ) :=
    hleft.symm.trans (hd.trans hright)
  have hfb : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f (A.gamma W τ)) := by
    let d := (fQN D v8).cH7 t
    exact (d.mfderivToContinuousLinearEquiv (by simp) (A.gamma W τ)).bijective
  have hiff := (Function.Bijective.of_comp_iff
    (mfderiv (𝓘(ℝ, G.Horizontal (e.tol9 (t₀, c₀)))) (𝓡 n) B (L W)) L.bijective).symm
  have vJR := Function.Bijective.of_comp_iff' hfb (A.aGm W τ)
  have acM : Function.Bijective
      (mfderiv (𝓘(ℝ, G.Horizontal (e.tol9 (t₀, c₀)))) (𝓡 n) B (L W)) ↔
      Function.Bijective (A.aGm W τ) := by
    rw [hiff]
    change Function.Bijective ((mfderiv
      (𝓘(ℝ, G.Horizontal (e.tol9 (t₀, c₀)))) (𝓡 n) B (L W)).comp
      L.toContinuousLinearMap) ↔ _
    rw [hcomp]
    exact vJR
  exact (lw0 E hτ.le q₀ hW).symm.trans acM
end PoincareMT.k6
end
section
noncomputable section
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 8
open Set Filter TopologicalSpace PoincareMT
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace Poincare.air.alU
abbrev avh (n : ℕ) := Qa ℝ (Fin (n + 1))
structure ar7 {X : Type*} [Qj X] {p : X}
    (mK : ap7 p) (n : ℕ) where
  metric : RiemannianMetric (n + 1) (avh n)
  connection : aO metric
  potential : avh n → ℝ
  smooth : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ potential
  ajB : Qi (avh n) (AsymptoticCone p mK)
  positive : ∀ x ∈ ajB.source, 0 < potential x
  k8 : ∀ x ∈ ajB.source, ∀ v w,
    connection.k8 potential x v w = metric.inner x v w
  fTK : ∀ x ∈ ajB.source, connection.aiZ potential x = 2 * potential x
  flat : ∀ x ∈ ajB.source, connection.iQ x = 0
  radial : ∀ x ∈ ajB.source,
    (alk mK (ajB x) : ℝ) ^ 2 / 2 = potential x
  distance : ∀ x ∈ ajB.source, ∀ y ∈ ajB.source,
    dist (ajB x) (ajB y) = (metric.edist x y).toReal
namespace ar7
variable {X : Type*} [Qj X] {p : X} {mK : ap7 p} {n : ℕ}
  (d : ar7 mK n)
def source : Opens (avh n) := ⟨d.ajB.source, d.ajB.open_source⟩
theorem regular : ∀ x ∈ d.source,
    mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) d.potential x ≠ 0 := by
  intro x hx hd
  have hg : d.connection.gradient d.potential x = 0 :=
    (d.metric.dw2 d.potential x).mpr hd
  have hz : d.connection.aiZ d.potential x = 0 := by
    simp only [aO.aiZ, hg, map_zero]
  rw [d.fTK x hx] at hz
  linarith [d.positive x hx]
abbrev Level := akZ d.potential d.source (1 / 2)
local instance sW8 :
    Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
instance ae62 : Qd (Qa ℝ (Fin n)) d.Level :=
  ahu d.smooth d.source d.regular n (1 / 2)
instance ae63 : Qf (𝓡 n) ∞ d.Level :=
  alx d.smooth d.source d.regular n (1 / 2)
def target : Opens (at4 p mK) :=
  ⟨{z | z.1 ∈ d.ajB.target}, wsI mK d.ajB⟩
def aRo : d.Level ≃ₜ d.target :=
  (wsE d.potential d.source (1 / 2)).trans
    (wsJ mK d.ajB d.potential d.radial)
theorem lIl (z : d.Level) :
    (d.aRo z).1.1 = d.ajB (aai d.potential d.source (1 / 2) z) := rfl
def cm3 (z₀ : d.Level) :
    Qi d.Level (at4 p mK) :=
  d.aRo.toOpenPartialHomeomorph.trans
    (d.target.openPartialHomeomorphSubtypeCoe ⟨d.aRo z₀⟩)
@[simp] theorem wsp (z₀ : d.Level) : (d.cm3 z₀).source = univ := by
  simp [cm3]
@[simp] theorem ae64 (z₀ : d.Level) : (d.cm3 z₀).target = d.target := by
  simp [cm3]
theorem wsq (z₀ z : d.Level) :
    d.cm3 z₀ z = (d.aRo z).1 := rfl
def chart (z : d.Level) :
    Qi (at4 p mK) (Qa ℝ (Fin n)) :=
  ((chartAt (Qa ℝ (Fin n)) z).symm.trans (d.cm3 z)).symm
theorem mem_chart_source (z : d.Level) : (d.aRo z).1 ∈ (d.chart z).source := by
  let J := d.target.openPartialHomeomorphSubtypeCoe ⟨d.aRo z⟩
  have hsource : chartAt (Qa ℝ (Fin n)) z z ∈ (d.chart z).symm.source := by
    refine ⟨mem_chart_target (Qa ℝ (Fin n)) z, ?_⟩
    change (chartAt (EuclideanSpace ℝ (Fin n)) z).symm
      (chartAt (Qa ℝ (Fin n)) z z) ∈
        (d.aRo.toOpenPartialHomeomorph.trans J).source
    rw [(chartAt (EuclideanSpace ℝ (Fin n)) z).left_inv (_root_.mem_chart_source _ z)]
    change z ∈ Set.univ ∩ d.aRo ⁻¹' J.source
    simp [J]
  have hvalue : (d.chart z).symm (chartAt (Qa ℝ (Fin n)) z z) =
      (d.aRo z).1 := by
    change (d.aRo ((chartAt (EuclideanSpace ℝ (Fin n)) z).symm
      (chartAt (Qa ℝ (Fin n)) z z))).1 = _
    rw [(chartAt (EuclideanSpace ℝ (Fin n)) z).left_inv (_root_.mem_chart_source _ z)]
  exact hvalue ▸ (d.chart z).symm.map_source hsource
end ar7
def wsK {X : Type*} [Qj X] {p : X}
    (mK : ap7 p) (n : ℕ) :
    Set (Qi (at4 p mK) (Qa ℝ (Fin n))) :=
  {C | ∃ (d : ar7 mK n) (z : d.Level), C = d.chart z}
theorem wsL
    {X : Type*} [Qj X] {p : X} (mK : ap7 p)
    {n : ℕ} (g : RiemannianMetric (n + 1) (avh n)) (D : aO g)
    (f : avh n → ℝ)
    (H : Qi (avh n) (AsymptoticCone p mK))
    (oq : ∀ x ∈ H.source,
      0 < f x ∧ ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f x ∧
        D.iQ x = 0 ∧
        (∀ v w, D.k8 f x v w = g.inner x v w) ∧ D.aiZ f x = 2 * f x)
    (ads : ∀ x ∈ H.source, (alk mK (H x) : ℝ) ^ 2 / 2 = f x)
    (azo : ∀ x ∈ H.source, ∀ y ∈ H.source, dist (H x) (H y) = (g.edist x y).toReal)
    {x : avh n} (hx : x ∈ H.source) :
    ∃ d : ar7 mK n,
      x ∈ d.source ∧ d.potential x = f x ∧ d.ajB x = H x := by
  obtain ⟨ψ, hψ, jnH⟩ := Poincare.Manifold.cXY H.open_source
    (fun y hy => (oq y hy).2.1.contMDiffWithinAt) hx
  have iJ : ∀ᶠ y in 𝓝 x, y ∈ H.source := H.open_source.mem_nhds hx
  obtain ⟨V, asj, hVo, hxV⟩ := mem_nhds_iff.mp (jnH.and iJ)
  have hVH : V ⊆ H.source := fun y hy => (asj hy).2
  have heq (y : avh n) (hy : y ∈ V) : ψ =ᶠ[𝓝 y] f := by
    filter_upwards [hVo.mem_nhds hy] with z hz
    exact (asj hz).1
  let H' := H.restr V
  have eSR : H'.source = V := by
    rw [OpenPartialHomeomorph.restr_source, hVo.interior_eq, inter_eq_right.mpr hVH]
  have oR (y : avh n) (hy : y ∈ V) : D.gradient ψ y = D.gradient f y := by
    simp only [aO.gradient, Poincare.aMc (heq y hy)]
  let d : ar7 mK n := {
    metric := g
    connection := D
    potential := ψ
    smooth := hψ
    ajB := H'
    positive := fun y hy => by
      have hyV : y ∈ V := eSR ▸ hy
      rw [(asj hyV).1]
      exact (oq y (hVH hyV)).1
    k8 := fun y hy v w => by
      have hyV : y ∈ V := eSR ▸ hy
      rw [D.dMH (heq y hyV)]
      exact (oq y (hVH hyV)).2.2.2.1 v w
    fTK := fun y hy => by
      have hyV : y ∈ V := eSR ▸ hy
      change g.inner y (D.gradient ψ y) (D.gradient ψ y) = 2 * ψ y
      rw [oR y hyV, (asj hyV).1]
      exact (oq y (hVH hyV)).2.2.2.2
    flat := fun y hy => (oq y (hVH (eSR ▸ hy))).2.2.1
    radial := fun y hy =>
      (ads y (hVH (eSR ▸ hy))).trans (asj (eSR ▸ hy)).1.symm
    distance := fun y hy z hz => azo y (hVH (eSR ▸ hy)) z (hVH (eSR ▸ hz)) }
  exact ⟨d, by change x ∈ H'.source; rwa [eSR], jnH.self_of_nhds, rfl⟩
@[instance_reducible] def aZX {X : Type*} [MetricSpace X] {p : X}
    (mK : ap7 p) (n : ℕ)
    (hcover : ∀ x : at4 p mK,
      ∃ (d : ar7 mK n) (z : d.Level),
        (d.aRo z).1 = x) :
    Qd (Qa ℝ (Fin n)) (at4 p mK) where
  atlas := wsK mK n
  chartAt x := (hcover x).choose.chart (hcover x).choose_spec.choose
  mem_chart_source x := by
    have h := (hcover x).choose.mem_chart_source (hcover x).choose_spec.choose
    rwa [(hcover x).choose_spec.choose_spec] at h
  chart_mem_atlas x := ⟨(hcover x).choose, (hcover x).choose_spec.choose, rfl⟩
end Poincare.air.alU
universe u
namespace PoincareMT.bY
open Poincare.air.alU
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [SecondCountableTopology M] [Qe M] [NoncompactSpace M]
  [Qd (Qa ℝ (Fin (n + 1))) M] [Qf (𝓡 (n + 1)) ∞ M]
  [Qg M] [Qh M]
  (hC : ai0.{u}) (F : bY (n + 1) M (Iic 0))
  (hcomplete : ∀ t ≤ 0, mC (F.metric t))
  (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
  {K : ℝ} (hK : 0 ≤ K)
  (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
  {κ : ℝ} (hκ : 0 < κ)
  (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
    (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
      (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
    ENNReal.ofReal (κ * r ^ (n + 1)) ≤ (F.metric t).e6 ((F.metric t).ball x r))
  (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
  (hzero : ∀ C : ℝ, 0 < C → ∃ L : ℝ, ∀ x : M,
    L ≤ ((F.metric t₀).edist p x).toReal →
    (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C)
include hC hK hbound hκ ark hzero
theorem jMj :
    letI := (F.metric t₀).toMetricSpace
    let hsec : (F.connection t₀).ahW := fun x v w =>
      (F.connection t₀).aLF
        x (yZ t₀ ht₀ x) v w
    let mK := (F.metric t₀).a4u
      (F.connection t₀) (hcomplete t₀ ht₀) hsec p
    ∀ x : at4 p mK,
      ∃ (d : ar7 mK n) (z : d.Level),
        (d.aRo z).1 = x := by
  let := (F.metric t₀).toMetricSpace
  let hsec : (F.connection t₀).ahW := fun x v w =>
    (F.connection t₀).aLF
      x (yZ t₀ ht₀ x) v w
  let mK := (F.metric t₀).a4u
    (F.connection t₀) (hcomplete t₀ ht₀) hsec p
  dsimp only
  intro x
  obtain ⟨l, hl⟩ := ipe mK x
  obtain ⟨η, hη⟩ := dTB mK l
  have dpp : aZY mK (1, η) = x.1 := by
    have hv := congrArg Subtype.val hl
    rw [← hη] at hv
    exact hv
  obtain ⟨g, D, f, r, δ, hr, _, _, _, _, hf0, oq,
    H, _, _, hH0, a6S, fPf, ads, azo, _⟩ :=
    F.wsM hC hcomplete yZ
      hK hbound hκ ark (Nat.le_add_left 1 n) t₀ ht₀ p hzero η
  have eSS : ∀ y ∈ H.source,
      0 < f y ∧ ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f y ∧
        D.iQ y = 0 ∧
        (∀ v w, D.k8 f y v w = g.inner y v w) ∧ D.aiZ f y = 2 * f y := by
    intro y hy
    exact oq y (Metric.closedBall_subset_closedBall (by linarith : r ≤ 2 * r) (fPf hy))
  obtain ⟨d, bV4, hdf0, wsN⟩ := wsL
    mK g D f H eSS (fun y hy => (ads y hy).symm) azo a6S
  let z : d.Level := ⟨⟨0, bV4⟩, hdf0.trans hf0⟩
  refine ⟨d, z, Subtype.ext ?_⟩
  rw [d.lIl]
  exact wsN.trans (hH0.trans dpp)
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter Poincare.air.alU
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
theorem wwW
    {n : ℕ} {M ι : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g₀ : RiemannianMetric n M) (gk : ι → RiemannianMetric n M)
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (p : M) (q : ι → M)
    (Φ : ι → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞)
    {r S : ℝ} (hr : 0 < r) (azm : r < 1 / 8) (hrS : r < S)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (htarget : ∀ k, (Φ k).target = (gk k).ball (q k) S)
    (hcenter : ∀ k, Φ k 0 = q k)
    (ads : ∀ k x, x ∈ Metric.ball 0 S →
      (gk k).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    (L : ι → ℝ) (hL : ∀ k, 0 < L k)
    (jg : ∀ k x y, ((gk k).edist x y).toReal = (g₀.edist x y).toReal / L k) :
    letI := g₀.toMetricSpace
    ∀ (mK : ap7 p)
      (ψ : ι → aWB g r → a4v mK (1 / 2) 2)
      (e : aWB g r → a4v mK (1 / 2) 2)
      {l : Filter ι} [l.NeBot] (ε τ : ι → ℝ),
      (∀ k, 0 < τ k) → Tendsto ε l (𝓝 0) →
      (∀ k (x : aWB g r),
        Φ k x.val ∈ bDd p (L k) (1 / 2) 2) →
      (∀ k (x : aWB g r),
        a1S mK (L k) (τ k) (Φ k x.val) (ψ k x)) →
      (∀ k (x y : bDd p (L k) (1 / 2) 2)
        (z w : a4v mK (1 / 2) 2),
        a1S mK (L k) (τ k) x z →
        a1S mK (L k) (τ k) y w →
        |(g₀.edist (x : M) (y : M)).toReal / L k - dist z w| ≤ ε k) →
      Isometry e → TendstoUniformly ψ e l →
      Tendsto (fun k => ((gk k).edist p (q k)).toReal) l (𝓝 1) →
      Metric.ball (e ⟨0, Metric.mem_closedBall_self hr.le⟩ : AsymptoticCone p mK) r ⊆
        range (fun x => (e x : AsymptoticCone p mK)) := by
  let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
  let cSH : MetricSpace A :=
    MetricSpace.induced Subtype.val Subtype.val_injective g.toMetricSpace
  let : PseudoEMetricSpace A :=
    @PseudoMetricSpace.toPseudoEMetricSpace A cSH.toPseudoMetricSpace
  let := g₀.toMetricSpace
  intro mK ψ e l hl ε τ hτ hε himage b1Y hdist he hlim eSZ
  let c : A → aWB g r := fun x => ⟨x.val, x.property⟩
  have hc : Isometry c := fun _ _ => rfl
  have aR7 := g₀.pkM gk g p q Φ
    hr hrS hsource htarget hcenter ads L hL jg mK
    (fun k x => ψ k (c x)) (fun x => e (c x)) ε τ hτ hε
    (fun k x => himage k (c x)) (fun k x => b1Y k (c x)) hdist
    (he.comp hc) (hlim.comp c) eSZ
  rw [min_eq_left (show r ≤ 1 / 4 by linarith)] at aR7
  intro z hz
  obtain ⟨x, hx⟩ := aR7 hz
  exact ⟨c x, hx⟩
theorem wwX
    {n : ℕ} {M ι : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g₀ : RiemannianMetric n M)
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (p : M)
    {r : ℝ} (hr : 0 < r) :
    letI := g₀.toMetricSpace
    ∀ (mK : ap7 p) (η : awm p)
      (Φ : ι → EuclideanSpace ℝ (Fin n) → M)
      (ψ : ι → aWB g r → a4v mK (1 / 2) 2)
      (e : aWB g r → a4v mK (1 / 2) 2)
      {l : Filter ι} [l.NeBot] (L τ : ι → ℝ),
      (∀ k, 0 < L k) → Tendsto τ l (𝓝 0) →
      (∀ k, Φ k 0 = ai6 η (L k)) →
      (∀ k x, a1S mK (L k) (τ k) (Φ k x.val) (ψ k x)) →
      TendstoUniformly ψ e l →
      (e ⟨0, Metric.mem_closedBall_self hr.le⟩ : AsymptoticCone p mK) =
        aZY mK (1, η) := by
  let := g₀.toMetricSpace
  intro mK η Φ ψ e l hl L τ hL hτ hcenter hrel hlim
  let o : aWB g r := ⟨0, Metric.mem_closedBall_self hr.le⟩
  have adD := pkj mK η
    (Eventually.of_forall hL) hτ (Eventually.of_forall (fun k => by
      simpa only [o, hcenter] using hrel k o))
  exact tendsto_nhds_unique
    (continuous_subtype_val.tendsto _ |>.comp (hlim.tendsto_at o)) adD
theorem wwU
    {n : ℕ} {M ι : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g₀ : RiemannianMetric n M) (gk : ι → RiemannianMetric n M)
    (g : ℕ → RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (p : M)
    {r S : ℝ} (hr : 0 < r) (azm : r < 1 / 8) (hrS : r < S)
    (L : ι → ℝ) (hL : ∀ k, 0 < L k)
    (jg : ∀ k x y, ((gk k).edist x y).toReal = (g₀.edist x y).toReal / L k) :
    letI := g₀.toMetricSpace
    ∀ (mK : ap7 p) (η : ℕ → awm p)
      (Φ : ι → ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞)
      (ψ : ι → ∀ j, aWB (g j) r → a4v mK (1 / 2) 2)
      (e : ∀ j, aWB (g j) r → a4v mK (1 / 2) 2)
      {l : Filter ι} [l.NeBot] (ε τ : ι → ℝ),
      (∀ k j, (Φ k j).source = Metric.ball 0 S) →
      (∀ k j, (Φ k j).target = (gk k).ball (ai6 (η j) (L k)) S) →
      (∀ k j, Φ k j 0 = ai6 (η j) (L k)) →
      (∀ k j x, x ∈ Metric.ball 0 S →
        (gk k).edist (ai6 (η j) (L k)) (Φ k j x) = ENNReal.ofReal ‖x‖) →
      (∀ k, 0 < τ k) → Tendsto ε l (𝓝 0) → Tendsto τ l (𝓝 0) →
      (∀ k j (x : aWB (g j) r),
        Φ k j x.val ∈ bDd p (L k) (1 / 2) 2) →
      (∀ k j (x : aWB (g j) r),
        a1S mK (L k) (τ k) (Φ k j x.val) (ψ k j x)) →
      (∀ k (x y : bDd p (L k) (1 / 2) 2)
        (z w : a4v mK (1 / 2) 2),
        a1S mK (L k) (τ k) x z →
        a1S mK (L k) (τ k) y w →
        |(g₀.edist (x : M) (y : M)).toReal / L k - dist z w| ≤ ε k) →
      (∀ j, Isometry (e j)) → (∀ j, TendstoUniformly (fun k => ψ k j) (e j) l) →
      ∀ j,
        (e j ⟨0, Metric.mem_closedBall_self hr.le⟩ : AsymptoticCone p mK) =
          aZY mK (1, η j) ∧
        Metric.ball (aZY mK (1, η j)) r ⊆
          range (fun x => (e j x : AsymptoticCone p mK)) := by
  let := g₀.toMetricSpace
  intro mK η Φ ψ e l hl ε τ hsource htarget hcenter ads
    hτ hε evM himage hrel hdist he hlim j
  have eSZ : Tendsto
      (fun k => ((gk k).edist p (ai6 (η j) (L k))).toReal) l (𝓝 1) := by
    have hconstant : (fun k => ((gk k).edist p (ai6 (η j) (L k))).toReal) =
        fun _ => (1 : ℝ) := by
      funext k
      rw [jg]
      have wwY : (g₀.edist p (ai6 (η j) (L k))).toReal = L k := by
        change dist p (ai6 (η j) (L k)) = L k
        simpa only [b6D, zero_sub, abs_neg, abs_of_pos (hL k)] using
          cm4 (η j) (le_refl 0) (hL k).le
      rw [wwY, div_self (hL k).ne']
    rw [hconstant]
    exact tendsto_const_nhds
  have pll := g₀.wwX (g j) p hr
    mK (η j) (fun k => Φ k j) (fun k => ψ k j) (e j) L τ hL evM
    (fun k => hcenter k j) (fun k x => hrel k j x) (hlim j)
  refine ⟨pll, ?_⟩
  rw [← pll]
  exact g₀.wwW gk (g j) p
    (fun k => ai6 (η j) (L k)) (fun k => Φ k j) hr azm hrS
    (fun k => hsource k j) (fun k => htarget k j) (fun k => hcenter k j)
    (fun k => ads k j) L hL jg mK (fun k => ψ k j) (e j)
    ε τ hτ hε (fun k => himage k j) (fun k => hrel k j) hdist (he j) (hlim j) eSZ
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
  {r : ℝ} (hr : 0 < r)
include hr in
private theorem lI1 :
    Metric.ball (0 : Qa ℝ (Fin n)) (r / 4) ⊆ Metric.closedBall 0 r :=
  (Metric.ball_subset_ball (by linarith : r / 4 ≤ r)).trans Metric.ball_subset_closedBall
def cBD {B : Type*} (e : aWB g r → B) :
    Metric.ball (0 : Qa ℝ (Fin n)) (r / 4) → B :=
  fun x => e ⟨x.val, lI1 hr x.property⟩
theorem plg {B : Type*} [Qj B]
    (e : aWB g r → B) (he : Isometry e)
    (x y : Metric.ball (0 : Qa ℝ (Fin n)) (r / 4)) :
    dist (g.cBD hr e x) (g.cBD hr e y) =
      (g.edist x.val y.val).toReal :=
  he.dist_eq _ _
private theorem lI2
    (hbound : ∀ x v : Qa ℝ (Fin n),
      ‖v‖ / 2 ≤ g.cV x v ∧ g.cV x v ≤ 3 * ‖v‖ / 2)
    (x y : aWB g r) :
    ‖y.val - x.val‖ / 2 ≤ dist x y ∧ dist x y ≤ 3 * ‖y.val - x.val‖ / 2 := by
  obtain ⟨hlo, hhi⟩ := g.eKC hbound x.val y.val
  constructor
  · simpa only [aWB.dist_eq,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ ‖y.val - x.val‖ / 2)] using
      ENNReal.toReal_mono        (g.edist_ne_top _ _) hlo
  · simpa only [aWB.dist_eq,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * ‖y.val - x.val‖ / 2)] using
      ENNReal.toReal_mono        ENNReal.ofReal_ne_top hhi
theorem wwB {B : Type*} [Qj B]
    (hbound : ∀ x v : Qa ℝ (Fin n),
      ‖v‖ / 2 ≤ g.cV x v ∧ g.cV x v ≤ 3 * ‖v‖ / 2)
    (e : aWB g r → B) (he : Isometry e)
    (hcover : Metric.ball (e ⟨0, Metric.mem_closedBall_self hr.le⟩) r ⊆ range e) :
    Topology.IsOpenEmbedding (g.cBD hr e) := by
  have hemb : Topology.IsEmbedding (g.cBD hr e) :=
    he.isEmbedding.comp ((aWB.toClosedBallHomeomorph g r).symm.isEmbedding.comp
      (Topology.IsEmbedding.inclusion (lI1 hr)))
  refine ⟨hemb, Metric.isOpen_iff.mpr ?_⟩
  rintro _ ⟨x, rfl⟩
  let x' : aWB g r := ⟨x.val, lI1 hr x.property⟩
  let o : aWB g r := ⟨0, Metric.mem_closedBall_self hr.le⟩
  have hx : ‖x.val‖ < r / 4 := by
    simpa only [Metric.mem_ball, dist_zero_right] using x.property
  have hdist : dist (e x') (e o) < r := by
    have h := (lI2 g hbound o x').2
    simp only [o, x', sub_zero] at h
    rw [he.dist_eq, dist_comm]
    linarith
  let δ := min ((r - dist (e x') (e o)) / 2) ((r / 4 - ‖x.val‖) / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  have fCP : dist z (e x') < δ := hz
  have hδ₁ : δ ≤ (r - dist (e x') (e o)) / 2 := min_le_left _ _
  have hδ₂ : δ ≤ (r / 4 - ‖x.val‖) / 4 := min_le_right _ _
  have fTT : z ∈ Metric.ball (e o) r := by
    rw [Metric.mem_ball]
    have adp := dist_triangle z (e x') (e o)
    linarith
  obtain ⟨y, hy⟩ := hcover fTT
  have vil : ‖y.val - x.val‖ / 2 ≤ dist z (e x') := by
    have h := (lI2 g hbound x' y).1
    rw [← he.dist_eq, hy, dist_comm] at h
    exact h
  have cRs : ‖y.val‖ < r / 4 := by
    have adp := norm_add_le (y.val - x.val) x.val
    rw [sub_add_cancel] at adp
    linarith
  refine ⟨⟨y.val, ?_⟩, ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right] using cRs
  · exact hy
theorem wwA {B : Type*} [Qj B]
    (hbound : ∀ x v : Qa ℝ (Fin n),
      ‖v‖ / 2 ≤ g.cV x v ∧ g.cV x v ≤ 3 * ‖v‖ / 2)
    (e : aWB g r → B) (he : Isometry e)
    (hcover : Metric.ball (e ⟨0, Metric.mem_closedBall_self hr.le⟩) r ⊆ range e) :
    Metric.ball (e ⟨0, Metric.mem_closedBall_self hr.le⟩) (r / 8) ⊆
      range (g.cBD hr e) := by
  intro z hz
  obtain ⟨y, hy⟩ := hcover (Metric.ball_subset_ball (by linarith : r / 8 ≤ r) hz)
  let o : aWB g r := ⟨0, Metric.mem_closedBall_self hr.le⟩
  have h := (lI2 g hbound o y).1
  simp only [o, sub_zero] at h
  rw [← he.dist_eq, hy, dist_comm] at h
  have fCP : dist z (e o) < r / 8 := hz
  have cRs : ‖y.val‖ < r / 4 := by linarith
  refine ⟨⟨y.val, ?_⟩, ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right] using cRs
  · exact hy
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
open RiemannianMetric
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem wpH
    {m : ℕ} (hm : 0 < m) {M : Type u}
    [Qb M] [T3Space M] [SecondCountableTopology M]
    [Qe M] [NoncompactSpace M] [Qg M] [Qh M]
    [Qd (Qa ℝ (Fin (m + 1))) M] [Qf (𝓡 (m + 1)) ∞ M]
    (hC : ai0.{u}) (F : bY (m + 1) M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ (m + 1)) ≤
        (F.metric t).e6 ((F.metric t).ball x r))
    {t₀ t₁ : ℝ} (ht₀ : t₀ < 0) (ht₁ : t₁ ≤ 0) (fkN : t₀ ≤ t₁)
    (p : M) (z9 : 0 < (F.metric t₁).aEt p)
    (aFo : ¬ BddAbove (range (fun x =>
      ((F.metric t₀).edist p x).toReal ^ 2 * (F.connection t₀).aF x))) :
    ∃ C : d5.{u} m, NoncompactSpace C.carrier ∧
      ∃ H : bY m C.carrier (Iic 0), ∃ base : C.carrier, ∃ κ' : ℝ,
        0 < κ' ∧
        (∀ t ≤ 0, C.aio (H.metric t)) ∧
        (∀ t ≤ 0, ∀ x, (H.connection t).aaO x) ∧
        (∀ t ≤ 0, ∀ x,
          (H.connection t).iQ x ≤ 4 * (((m + 1 : ℕ) : ℝ)) ^ 2) ∧
        0 < (H.connection 0).aF base ∧
        0 < (H.metric 0).aEt base ∧
        (∀ t ≤ 0, ∀ x, ∀ r : ℝ, 0 < r →
          ENNReal.ofReal (κ' * r ^ m) ≤ (H.metric t).e6 ((H.metric t).ball x r)) ∧
        (∀ t ≤ 0, ∀ x, ∀ r : ℝ, 0 < r →
          (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (H.metric t).ball x r,
            (H.connection s).iQ y ≤ r⁻¹ ^ 2) →
          ENNReal.ofReal (κ' * r ^ m) ≤ (H.metric t).e6 ((H.metric t).ball x r)) := by
  obtain ⟨C, δ, hδ, _, G, base, hc, hop, hb, hs, hv,
      _, f, _, _, _, hf, hu, hz, _⟩ :=
    wxC hm hC F
      hcomplete yZ hK hbound hκ ark ht₀ ht₁ fkN p z9 aFo
  let : Qe C.carrier := connectedSpace_iff_univ.mpr C.connected
  let gD4 : bY (m + 1) C.carrier (Iic 0) :=
    Poincare.Geometry.bY.ad8.asr G
      (fun _ ht => ht.trans_lt hδ) ordConnected_Iic
      ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  have plv : ∀ t ≤ 0, mC (gD4.metric t) :=
    fun t ht => hc t (ht.trans_lt hδ)
  have plw : ∀ t ≤ 0, ∀ x, (gD4.connection t).aaO x :=
    fun t ht => hop t (ht.trans_lt hδ)
  have plx : ∀ t ≤ 0, ∀ x,
      (gD4.connection t).iQ x ≤ 4 * (((m + 1 : ℕ) : ℝ)) ^ 2 :=
    fun t ht => hb t (ht.trans_lt hδ)
  have hB : 0 ≤ 4 * (((m + 1 : ℕ) : ℝ)) ^ 2 := by positivity
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf (⊤ : Opens C.carrier)
    (fun x _ => awM hu x) m 0
  let := alx hf (⊤ : Opens C.carrier)
    (fun x _ => awM hu x) m 0
  let H := gD4.ij6 hC plv plw hB plx hf hu hz
  obtain ⟨hk, _, hconn, hnc, hcomp, kq, hnorm,
      ⟨y, hscalar, z9⟩, ahJ, fTD⟩ :=
    gD4.wxD hC plv plw hB plx
      hf hu hz hm base hs hv
  let : Qe (aty f) := hconn
  let D : d5.{u} m := d5.btL m (aty f)
  exact ⟨D, hnc, H, y, (gD4.metric 0).aEt base / 2 ^ (m + 2),
    hk, hcomp, kq, hnorm, hscalar, z9, ahJ, fTD⟩
end PoincareMT.bY
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aMS bY.aTa
  bY.aK7 bY.aK8 bY.aK9
  cbE ezf
local instance aftw {n : ℕ} (C : d5 n) :
    Qe C.carrier := connectedSpace_iff_univ.mpr C.connected
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qg M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qe M]
  {K : oz 3 M} {S : afq K}
theorem zgY
    (P : byO.{u}) (L : awI S)
    {t₀ : ℝ} (ht₀ : t₀ < 0) (p : L.convergence.limit.carrier.carrier)
    (aFo : ¬ BddAbove
      (range (L.convergence.limit.flow.connection t₀).aF))
    {η : ℝ} (hη : 0 < η) :
    ∃ (q : ℕ → L.convergence.limit.carrier.carrier) (r : ℕ → ℝ)
      (hQ : ∀ i, 0 < (L.convergence.limit.flow.connection t₀).aF (q i)),
      let F := L.convergence.limit.flow
      let Q := fun i => (F.connection t₀).aF (q i)
      let R := fun i => r i * Real.sqrt (Q i)
      let H := fun i =>
        (F.ulift : bY 3 (ULift.{u} L.convergence.limit.carrier.carrier) (Iio 0)).cCS
          (Q i) (hQ i) t₀
      (∀ i, 0 < r i ∧
        (∀ x ∈ (F.metric t₀).ball (q i) (r i), (F.connection t₀).aF x ≤ 4 * Q i) ∧
        ∀ s ≤ t₀, ∀ x ∈ (F.metric t₀).ball (q i) (r i),
          (F.connection s).iQ x ≤ 36 * Q i) ∧
      Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop ∧
      Tendsto Q atTop atTop ∧ Tendsto R atTop atTop ∧
      Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal * Real.sqrt (Q i)) atTop atTop ∧
      Tendsto (fun i => r i / ((F.metric t₀).edist p (q i)).toReal) atTop (𝓝 0) ∧
      (∀ i, ((H i).connection 0).aF (ULift.up (q i)) = 1) ∧
      ∃ ν : ℝ, 0 < ν ∧
        (∀ᶠ i in atTop, ENNReal.ofReal ν ≤
          ((H i).metric 0).e6 (((H i).metric 0).ball (ULift.up (q i)) 1)) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < η ∧
          ∃ G : al3
            (fun _ => (d5.btL 3
              (ULift.{u} L.convergence.limit.carrier.carrier)).shrink)
            (fun i t => (H i).shrink.metric (t - δ))
            (fun i => equivShrink (ULift.{u} L.convergence.limit.carrier.carrier)
              (ULift.up (q i))) δ,
            (∀ t ∈ Iio δ, G.f9.aio (G.m4.metric t)) ∧
            (1 / 2 : ℝ) ≤ 9 * (G.m4.connection 0).iQ G.base ∧
            (0 < (G.m4.connection 0).iQ G.base ∧
             (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
               (G.m4.connection t).iQ x ≤ 36) ∧
             (∀ t ∈ Iio δ, ∀ x : G.f9.carrier,
               (G.m4.connection t).aaO x) ∧
             (letI := G.f9.aTE (G.m4.metric 0)
              ∃ gamma : ℝ → G.f9.carrier, Isometry gamma ∧ gamma 0 = G.base)) ∧
            let V := (G.m4.ulift :
              bY 3 (ULift.{u} G.f9.carrier) (Iio δ))
            ∃ C : d5.{u} 2,
              letI : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
              ∃ A : oz 2 C.carrier,
                A.kappa = K.kappa / 1458 ∧
                Nonempty (bC7 A) ∧
                ∃ e : (C.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯
                    ULift.{u} G.f9.carrier,
                  (∀ t ≤ 0, ∀ (z : C.carrier × ℝ)
                    (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
                    (V.metric t).inner (e z)
                      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
                      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
                        (A.flow.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
                  (∀ t ≤ 0, ∀ x,
                    (A.flow.connection t).iQ (e.symm x).1 =
                      (V.connection t).iQ x) := by
  let : ConnectedSpace L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  obtain ⟨q, r, hQ, adh, hd, hQt, hRt, hdQ, hratio, aC5,
    ν, hν, z9, δ, hδ, aBe, hδη, G, hcomplete, bBU, aBm, hbound,
    hop, w8⟩ :=
      L.zgZ
        P.curvature ht₀ p aFo hη
  refine ⟨q, r, hQ, adh, hd, hQt, hRt, hdQ, hratio, aC5,
    ν, hν, z9, δ, hδ, aBe, hδη, G, hcomplete, bBU,
    ⟨aBm, hbound, hop, w8⟩, ?_⟩
  exact L.zgR
    P ht₀ q (fun i => (L.convergence.limit.flow.connection t₀).aF (q i))
    hQ hδ G hcomplete aBm hbound hop w8
end awI
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem dTt {n : ℕ}
    {B B' : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ}
    (h : ∀ a b : Fin n, B (EuclideanSpace.basisFun (Fin n) ℝ a)
      (EuclideanSpace.basisFun (Fin n) ℝ b) =
        B' (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)) :
    B = B' := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro a
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  exact h a
theorem aNa.dpg₉₉
    {n : ℕ} {T' T : ℝ} {C D : d5 n}
    {F : anZ n T' T C} {G : anZ n T' T D} {U : Set C.carrier}
    (e : aNa F G (Ioo T' T ×ˢ U)) (hU : IsOpen U)
    (q : C.carrier) (p : ℝ × Qa ℝ (Fin n)) (ht : p.1 ∈ Ioo T' T)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target ∧ (extChartAt (𝓡 n) q).symm p.2 ∈ U)
    (gE : RiemannianMetric n (Qa ℝ (Fin n))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p.2, ∀ a b : Fin n,
      gE.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      C.ahT q (aL1 F G e) a b (p.1, x)) :
    DE.aF p.2 = (G.flow.connection p.1).aF
      ((e.toFun (p.1, (extChartAt (𝓡 n) q).symm p.2)).2) := by
  let c := extChartAt (𝓡 n) q
  let f : C.carrier → D.carrier := fun y ↦ (e.toFun (p.1, y)).2
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) hU
  have hc (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx.1).contMDiffAt
      (extChartAt_target_mem_nhds' hx.1)
  have hf (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ f (c.symm x) :=
    e.aVQ hU ht hx.2
  have hd (x : Qa ℝ (Fin n)) (hx : x ∈ W) :
      mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x =
        (mfderiv (𝓡 n) (𝓡 n) f (c.symm x)).comp
          (mfderiv (𝓡 n) (𝓡 n) c.symm x) :=
    mfderiv_comp x ((hf x hx).mdifferentiableAt (by simp))
      ((hc x hx).mdifferentiableAt (by simp))
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp (inter_mem (hW.mem_nhds hp) h)
  apply DE.av9 (G.flow.connection p.1) hVo
    (fun x hx ↦ ((hf x (hV hx).1).comp x (hc x (hV hx).1)).contMDiffWithinAt)
    (x := p.2) (hx := hpV)
  intro x hx
  have hB : gE.jd x =
      (G.w9 p.1).c7 (f ∘ c.symm) x := by
    apply dTt
    intro a b
    rw [(hV hx).2 a b]
    change _ = (G.w9 p.1).inner (f (c.symm x))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ a))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ b))
    rw [hd x (hV hx).1]
    rfl
  exact fun u v ↦ congrArg (fun B ↦ B u v) hB
namespace adL
theorem cRr₉₉
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S) (t : ℝ) (ht : t ∈ Ioo T' T)
    (x : G.f9.carrier) :
    Tendsto (fun k ↦ ((S.flow (G.subsequence k)).flow.connection t).aF
      ((G.embedding k).toFun (t, x)).2) atTop
      (𝓝 ((G.m4.flow.connection t).aF x)) := by
  classical
  let c := extChartAt (𝓡 n) x
  let p := c x
  have hp : p ∈ c.target := c.map_source (mem_extChartAt_source x)
  have hcx : (extChartAt (𝓡 n) x).symm p = x := c.left_inv (mem_extChartAt_source x)
  obtain ⟨g, D, V, hVo, hpV, _, heq⟩ := G.f9.bDa
    (G.m4.w9 t) x t p hp
  have hg : ∀ᶠ y in 𝓝 p, ∀ a b : Fin n,
      g.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      G.f9.ahT x
        (fun _ y v w ↦ (G.m4.w9 t).inner y v w) a b (t, y) :=
    Filter.Eventually.mono (hVo.mem_nhds hpV) heq
  have hreal : ∀ᶠ k : ℕ in atTop,
      ∃ gd : Σ g : RiemannianMetric n (Qa ℝ (Fin n)), aO g,
        ∀ᶠ y in 𝓝 p, ∀ a b : Fin n,
          gd.1.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b) =
          G.f9.ahT x
            (aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k))
            a b (t, y) := by
    filter_upwards [G.jLA x (t, p) ht hp]
      with k hk
    obtain ⟨gk, Dk, Vk, dcz, eSE, heqk⟩ := hk
    exact ⟨⟨gk, Dk⟩, Filter.Eventually.mono (dcz.mem_nhds eSE) heqk⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have hscalar := aO.d3a
    (l := atTop) (fun k ↦ (gd k).2) D p (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (by
      intro r _ a b
      simp only [OrthonormalBasis.coe_toBasis]
      erw [G.f9.bXw
        x _ t p g hg r a b]
      apply (G.gDx x r a b (t, p) ht hp).congr'
      filter_upwards [hgd] with k hk
      exact (G.f9.bXw
        x _ t p (gd k).1 hk r a b).symm)
  have hlim : D.aF p = (G.m4.flow.connection t).aF x := by
    simpa only [hcx] using G.f9.dpg
      (G.m4.w9 t) (G.m4.flow.connection t) x t p hp g D hg
  rw [hlim] at hscalar
  apply hscalar.congr'
  obtain ⟨j, hj⟩ := G.aoZ (isCompact_singleton (x := x))
  filter_upwards [hgd, eventually_ge_atTop j] with k hk hjk
  simpa only [hcx] using (G.embedding k).dpg
    (G.ae9 k) x (t, p) ht
    ⟨hp, by rw [hcx]; exact G.auQ hjk (hj (mem_singleton x))⟩
    (gd k).1 (gd k).2 hk
end adL
namespace al3
theorem cRr
    {n : ℕ} {C : ℕ → d5.{0} n} {T : ℝ}
    (F : ∀ k, bY n (C k).carrier (Iio T)) {p : ∀ k, (C k).carrier}
    (G : al3 C (fun k ↦ (F k).metric) p T)
    (hT : 0 < T) (t : ℝ) (ht : t < T) (x : G.f9.carrier) :
    Tendsto (fun k ↦ ((F (G.subsequence k)).connection t).aF
      (G.embedding k x)) atTop (𝓝 ((G.m4.connection t).aF x)) := by
  obtain ⟨a, b, ha, hb, hbT, htime⟩ := cmY hT
    isCompact_singleton (singleton_subset_iff.mpr ht)
  have hsub : ∀ k : ℕ, Ioo a b ⊆ Iio T := fun _ _ hs ↦ hs.2.trans hbT
  let W := G.window F (ha.trans hb) hbT.le 0 hsub
  have h := W.cRr t (htime (mem_singleton t)) x
  simpa only [W, window, eyR, d5.beo,
    Poincare.Geometry.bY.ad8.asr, aNa.cvw,
    Nat.add_zero, id_eq] using h
theorem zfa
    {n : ℕ} {C : ℕ → d5.{0} n} {T : ℝ}
    (F : ∀ k, bY n (C k).carrier (Iio T)) {p : ∀ k, (C k).carrier}
    (G : al3 C (fun k ↦ (F k).metric) p T)
    (hT : 0 < T) (t : ℝ) (ht : t < T) {c : ℝ}
    (jG : ∀ k, ∀ x : (C k).carrier, c ≤ ((F k).connection t).aF x)
    (x : G.f9.carrier) : c ≤ (G.m4.connection t).aF x := by
  apply ge_of_tendsto (G.cRr F hT t ht x)
  exact Eventually.of_forall fun k ↦ jG (G.subsequence k) (G.embedding k x)
end al3
end PoincareMT
universe u
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qg M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qe M]
  {S : akq 3 M} (G : apL S)
theorem ze8
    (hC : kD.{u}) (q : ℕ → M)
    (L : al3
      (fun _ ↦ afq.a4G (M := M))
      (fun _ ↦ G.aED.shrink.metric)
      (fun k ↦ equivShrink M (q k)) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ∀ x : L.f9.carrier,
      c / (1 - t) ≤ (L.m4.connection t).aF x := by
  obtain ⟨c, hc, jG⟩ := G.zd7 hC
  refine ⟨c, hc, fun t ht x ↦ ?_⟩
  let F' (_k : ℕ) : bY 3
      (afq.a4G (n := 3) (M := M)).carrier (Iio 1) :=
    G.aED.shrink
  have hs : ∀ k, ∀ y : (afq.a4G (n := 3) (M := M)).carrier,
      c / (1 - t) ≤ ((F' k).connection t).aF y := by
    intro k y
    change c / (1 - t) ≤ (G.aED.shrink.connection t).aF y
    rw [bY.dw6]
    exact jG t ht _
  exact al3.zfa
    (C := fun _ ↦ afq.a4G (n := 3) (M := M))
    (p := fun k ↦ equivShrink M (q k)) F' L (by norm_num) t ht hs x
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1000000
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle ENNReal Topology
noncomputable section
universe u
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qg M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qe M]
  {S : akq 3 M} (G : apL S)
private theorem iFY {I : Set ℝ} (hI : IsCompact I) (hI1 : I ⊆ Iio 1) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ b < 1 ∧ I ⊆ Ioo a b := by
  obtain ⟨l, hl⟩ := hI.bddBelow
  by_cases hne : I.Nonempty
  · obtain ⟨u, hu⟩ := hI.exists_isGreatest hne
    refine ⟨min (-1) (l - 1), max (1 / 2) ((u + 1) / 2),
      (min_le_left _ _).trans_lt (by norm_num),
      lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_, ?_⟩
    · apply max_lt (by norm_num)
      have := hI1 hu.1
      change u < 1 at this
      linarith
    · intro t ht
      constructor
      · have := min_le_right (-1 : ℝ) (l - 1)
        linarith [hl ht]
      · have := le_max_right (1 / 2 : ℝ) ((u + 1) / 2)
        have hut : u < 1 := hI1 hu.1
        linarith [hu.2 ht]
  · exact ⟨-1, 1 / 2, by norm_num, by norm_num, by norm_num,
      fun _ ht => (hne ⟨_, ht⟩).elim⟩
theorem qif (hC : kD.{u}) (q : ℕ → M) :
    ∃ L : al3
        (fun _ => afq.a4G (M := M))
        (fun _ => G.aED.shrink.metric)
        (fun k => equivShrink M (q k)) 1,
      L.f9.aio (L.m4.metric 0) := by
  classical
  let H := G.j3J q (-1) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨σ, hσ, R, ρ, a, b, N, azl, hcovers⟩ :=
    H.fTA (by omega)
  let seq := H.sequence.subsequence σ
  let cover : ∀ k j, j ≤ k → axo (seq.flow k).flow.metric
      (seq.flow k).base (-1) (1 / 2) ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j) :=
    fun k j hjk => (hcovers k j hjk).choose
  have z8 : ∀ i : ℕ,
      let raw := fun k (z : ℝ × Qa ℝ (Fin 3)) =>
        ((seq.flow k).flow.metric z.1).c7
          ((cover k (min (Nat.unpair i).1 k) (min_le_right _ _)).chart
            ⟨(Nat.unpair i).2 % (N (min (Nat.unpair i).1 k) + 1),
              Nat.mod_lt _ (Nat.succ_pos _)⟩) z.2
      a2s (Iio 1 ×ˢ Metric.ball 0 (ρ (Nat.unpair i).1)) raw ∧
      (∀ K : Set (ℝ × Qa ℝ (Fin 3)), IsCompact K →
        K ⊆ Iio 1 ×ˢ Metric.ball 0 (ρ (Nat.unpair i).1) → ∀ d : ℕ, ∃ B : ℝ,
          ∀ᶠ k in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ d (raw k) z‖ ≤ B) ∧
      (∀ t ∈ Iio 1, ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
        ∀ x ∈ Metric.ball 0 (ρ (Nat.unpair i).1), ∀ v,
          c * ‖v‖ ^ 2 ≤ raw k (t, x) v v) := by
    intro i
    let j := (Nat.unpair i).1
    let l : Fin (N j + 1) :=
      ⟨(Nat.unpair i).2 % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let b5Y := fun k j (hk : j ≤ k) (z : ℝ × Qa ℝ (Fin 3)) =>
      ((seq.flow k).flow.metric z.1).c7
        ((cover k j hk).chart
          ⟨(Nat.unpair i).2 % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) z.2
    let raw := fun k => b5Y k (min j k) (min_le_right _ _)
    change a2s (Iio 1 ×ˢ Metric.ball 0 (ρ j)) raw ∧ _
    have agz (k : ℕ) (hk : j ≤ k) : raw k =
        fun z => ((seq.flow k).flow.metric z.1).c7
          ((cover k j hk).chart l) z.2 := by
      funext z
      change b5Y k (min j k) (min_le_right _ _) z = b5Y k j hk z
      simp only [min_eq_left hk]
    refine ⟨?_, ?_, ?_⟩
    · intro K hK hKΩ
      have hKI : Prod.fst '' K ⊆ Iio 1 := by
        rintro t ⟨z, hz, rfl⟩
        exact (hKΩ hz).1
      obtain ⟨s, t, hs, ht, ht1, htime⟩ := iFY (hK.image continuous_fst) hKI
      let W := G.j3J (q ∘ σ) s t hs ht ht1
      filter_upwards [eventually_ge_atTop j] with k hkj
      refine ⟨Ioo s t ×ˢ Metric.ball 0 (R j), isOpen_Ioo.prod Metric.isOpen_ball, ?_, ?_⟩
      · intro z hz
        exact ⟨htime (mem_image_of_mem Prod.fst hz),
          Metric.ball_subset_ball (by linarith [(azl j).1, (azl j).2.1])
            (hKΩ hz).2⟩
      · rw [agz k hkj]
        exact W.gDI k (cover k j hkj) l
    · intro K hK hKΩ d
      have hKI : Prod.fst '' K ⊆ Iio 1 := by
        rintro t ⟨z, hz, rfl⟩
        exact (hKΩ hz).1
      obtain ⟨s, t, hs, ht, ht1, htime⟩ := iFY (hK.image continuous_fst) hKI
      let W := G.j3J (q ∘ σ) s t hs ht ht1
      obtain ⟨B, _, qO⟩ := W.lHt
        (kD.local_derivative_estimates_small hC)
        H.aTF (hK.image continuous_fst) htime
        (N := N j) (by positivity : 0 < (j : ℝ) + 1)
        (azl j).1 (azl j).2.1 (azl j).2.2.1 (azl j).2.2.2 d
      refine ⟨B, ?_⟩
      filter_upwards [qO, eventually_ge_atTop j] with k hk hkj
      intro z hz
      change ‖iteratedFDeriv ℝ d (raw k) z‖ ≤ B
      rw [agz k hkj]
      exact hk (cover k j hkj) l z.1 (mem_image_of_mem Prod.fst hz) z.2
        (Metric.ball_subset_closedBall (hKΩ hz).2)
    · intro t ht
      obtain ⟨s, b', hs, hb', hb1, htime⟩ :=
        iFY isCompact_singleton (singleton_subset_iff.mpr ht)
      let W := G.j3J (q ∘ σ) s b' hs hb' hb1
      obtain ⟨c, d, hc, _, aBS⟩ := W.gDH
        H.aTF (N := N j) (by positivity : 0 < (j : ℝ) + 1)
        (azl j).1 (azl j).2.1 (azl j).2.2.1 (azl j).2.2.2
      refine ⟨c, hc, ?_⟩
      filter_upwards [aBS, eventually_ge_atTop j] with k hk hkj
      intro x hx v
      change c * ‖v‖ ^ 2 ≤ raw k (t, x) v v
      rw [agz k hkj]
      exact (hk (cover k j hkj) l t (htime (mem_singleton t)) x
        (Metric.closedBall_subset_closedBall (by linarith [(azl j).1])
          (Metric.ball_subset_closedBall hx)) v).1
  let aeN (k : ℕ) : bY 3 (seq.carrier k).carrier (Iio 1) :=
    G.aED.shrink
  have htime : ∀ s t : ℝ, t < 1 → ∀ᶠ _k : ℕ in atTop, Icc s t ⊆ Iio 1 := by
    intro s t ht
    exact Filter.Eventually.of_forall fun _ _ hx => hx.2.trans_lt ht
  obtain ⟨L, hL⟩ := axo.ioM
    aeN (fun _ => rfl) (by norm_num : (0 : ℝ) < 1) htime cover
    (fun j => (azl j).1)
    (fun j => by linarith [(azl j).1, (azl j).2.1])
    (fun j => (azl j).2.2.1) z8
  exact ⟨L.c2f hσ, hL⟩
variable {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
theorem qil :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, t < 1 → ∀ x : L.f9.carrier,
      (L.m4.connection t).iQ x ≤ B / (1 - t) := by
  obtain ⟨B, hB, hbound⟩ := G.qia
  refine ⟨B, hB, fun t ht x => ?_⟩
  obtain ⟨a, b, ha, hb, hb1, htime⟩ :=
    iFY isCompact_singleton (singleton_subset_iff.mpr ht)
  let W := L.window (J := fun _ => Iio 1)
    (C := fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink) (ha.trans hb) hb1.le 0
    (fun _ _ hs => hs.2.trans hb1)
  apply le_of_tendsto (W.gDE t (htime (mem_singleton t)) x)
  apply Filter.Eventually.of_forall
  intro k
  change (G.aED.shrink.connection t).iQ _ ≤ B / (1 - t)
  rw [bY.cQ5]
  exact (le_abs_self _).trans (hbound t ht _)
theorem ze3 :
    ∀ t : ℝ, t < 1 → ∀ x : L.f9.carrier,
      (L.m4.connection t).aaO x := by
  apply al3.eSK
    (C := fun _ => afq.a4G (M := M))
    (J := fun _ => Iio 1) (fun _ => G.aED.shrink) L
    (by norm_num : (0 : ℝ) < 1)
    (fun a b hb => Filter.Eventually.of_forall fun _ _ ht => ht.2.trans_lt hb)
  intro t ht
  apply Filter.Eventually.of_forall
  intro k x
  exact (G.aED.fMl t x).mpr
    (G.qh8 t ht _)
theorem mmH
    (hcomplete : L.f9.aio (L.m4.metric 0)) :
    ∀ t : ℝ, t < 1 → L.f9.aio (L.m4.metric t) := by
  obtain ⟨B, hB, hbound⟩ := G.qil L
  intro t ht
  obtain ⟨a, b, ha, hb, hb1, htime⟩ :=
    iFY isCompact_singleton (singleton_subset_iff.mpr ht)
  let W := L.f9.beo L.m4 L.base
    (fun _ hs => hs.2.trans hb1 : Ioo a b ⊆ Iio 1) (ha.trans hb)
  apply W.jyC ⟨ha, hb⟩ hcomplete ?_
    t (htime (mem_singleton t))
  intro A _
  refine ⟨B / (1 - b), div_nonneg hB (sub_pos.mpr hb1).le, ?_⟩
  intro s _ u hu x _
  exact (hbound u (hu.2.trans hb1) x).trans
    (div_le_div_of_nonneg_left hB (sub_pos.mpr hb1) (by linarith [hu.2]))
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators InnerProductSpace
universe u
namespace PoincareMT.bY.Splitting
open RiemannianMetric Poincare.Geometry.bY.ad8
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M] [Qe M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private theorem qjl (t : ℝ) (ht : t < 0) :
    ∃ a b : ℝ, a < b ∧ b < 0 ∧ t ∈ Icc a b ∧ (-1 : ℝ) ∈ Icc a b := by
  refine ⟨min t (-1) - 1, max t (-1), ?_, max_lt ht (by norm_num), ?_, ?_⟩
  · have h₁ := min_le_left t (-1)
    have h₂ := le_max_left t (-1)
    linarith
  · exact ⟨by linarith [min_le_left t (-1)], le_max_left t (-1)⟩
  · exact ⟨by linarith [min_le_right t (-1)], le_max_right t (-1)⟩
theorem zic
    (hC : kD.{u}) (F : bY n M (Iio 0))
    (hsec : ∀ t < 0, (F.connection t).ahW)
    (hdim : ∀ t < 0, ∀ x,
      at3 (F.connection t) x = at3 (F.connection (-1)) x)
    (t : ℝ) (ht : t < 0) (x : M) :
    bcv (F.connection t) x = bcv (F.connection (-1)) x := by
  obtain ⟨a, b, hab, hb, hta, hma⟩ := qjl t ht
  let F' := asr F (show Icc a b ⊆ Iio 0 from fun s hs => hs.2.trans_lt hb)
    ordConnected_Icc ⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩
  have hsec' (s : ℝ) (hs : s ∈ Icc a b) :
      (F'.connection s).ahW := hsec s (hs.2.trans_lt hb)
  have bsr (s : ℝ) (hs : s ∈ Icc a b) (y : M) :
      at3 (F'.connection s) y = at3 (F'.connection a) y :=
    (hdim s (hs.2.trans_lt hb) y).trans (hdim a (hab.trans hb) y).symm
  exact (qjh hC hab F' hsec' bsr t hta x).trans
    (qjh hC hab F' hsec' bsr (-1) hma x).symm
theorem zid
    (hC : kD.{u}) (F : bY n M (Iio 0))
    (hsec : ∀ t < 0, (F.connection t).ahW)
    (hdim : ∀ t < 0, ∀ x,
      at3 (F.connection t) x = at3 (F.connection (-1)) x)
    {r : M → ℝ} (hr : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ r)
    (hu : aJ6 (F.connection (-1)) r)
    (hz : aIC (F.connection (-1)) r) :
    ∀ t < 0,
      (F.connection t).gradient r = (F.connection (-1)).gradient r ∧
        aJ6 (F.connection t) r ∧ aIC (F.connection t) r := by
  let V := (F.connection (-1)).gradient r
  have hV := (F.connection (-1)).bp1 hr
  have jQG (x : M) : (F.connection (-1)).connection V x = 0 := by
    ext v
    exact fEU hr hz x v
  have hn0 (x : M) : V x ∈ bcv (F.connection (-1)) x := by
    rw [a9b]
    exact lx7 (F.connection (-1))
      (hC.acO n M (F.metric (-1)) (F.connection (-1))) V hV jQG x
  have hn (t : ℝ) (ht : t < 0) (x : M) (v : Qc (𝓡 n) x) :
      (F.connection t).e4 x (V x) v = 0 := by
    apply (a9b (F.connection t) x (V x)).mp
    rw [zic hC F hsec hdim t ht x]
    exact hn0 x
  have hpar (t : ℝ) (ht : t < 0) (x : M) :
      (F.connection t).connection V x = 0 := by
    obtain ⟨a, b, hab, hb, hta, hma⟩ := qjl t ht
    let F' := asr F (show Icc a b ⊆ Iio 0 from fun s hs => hs.2.trans_lt hb)
      ordConnected_Icc ⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩
    have hconn := o2R hC hab F'
      (fun s hs => hsec s (hs.2.trans_lt hb)) V hV
      (fun s hs y => hn s (hs.2.trans_lt hb) y (V y))
    exact (hconn t hta x).trans ((hconn (-1) hma x).symm.trans (jQG x))
  have d7 (t : ℝ) (ht : t < 0) (x : M) (v : Qc (𝓡 n) x) :
      (F.metric t).inner x (V x) v = (F.metric (-1)).inner x (V x) v := by
    have hd (s : ℝ) (hs : s < 0) :
        HasDerivAt (fun q => (F.metric q).inner x (V x) v) 0 s := by
      simpa only [hn s hs x v, mul_zero] using
        (F.equation s hs x (V x) v).hasDerivAt (isOpen_Iio.mem_nhds hs)
    exact isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio (0 : ℝ)).isPreconnected
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) ht (by norm_num : (-1 : ℝ) < 0)
  have oR (t : ℝ) (ht : t < 0) : (F.connection t).gradient r = V := by
    funext x
    apply (F.metric t).akx x |>.injective
    ext v
    rw [(F.connection t).c7j]
    exact ((F.metric t).aha r x v).trans
      ((d7 t ht x v).trans ((F.metric (-1)).aha r x v)).symm
  intro t ht
  refine ⟨oR t ht, ?_, ?_⟩
  · intro x
    rw [oR t ht, d7 t ht x (V x)]
    exact hu x
  · intro x v w
    rw [(F.connection t).aHf (hr x), oR t ht,
      hpar t ht x]
    simp
end PoincareMT.bY.Splitting
namespace PoincareMT.aO
open bY.Splitting
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem zie
    (D : aO g) (hD : D.adt) (x : M)
    (N : Qc (𝓡 3) x) (hN : g.inner x N N = 1)
    (hzero : ∀ u v w, D.jW x N u v w = 0)
    (u v : Qc (𝓡 3) x) :
    D.e4 x u v = (D.aF x / 2) *
      (g.inner x u v - g.inner x N u * g.inner x N v) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 3) x) := by
    unfold TangentSpace
    infer_instance
  have hframe : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => N)) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have hij : i = j := Subtype.ext (i.2.trans j.2.symm)
    rw [if_pos hij]
    exact hN
  obtain ⟨b, hb⟩ := hframe.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (TangentSpace (𝓡 3) x) = Fintype.card (Fin 3) from
      finrank_euclideanSpace_fin)
  have hb0 : b 0 = N := hb 0 (by simp)
  have z₁ (u v w) : D.jW x (b 0) u v w = 0 := by rw [hb0]; exact hzero u v w
  have z₂ (u v w) : D.jW x u (b 0) v w = 0 := by
    rw [D.awa, z₁, neg_zero]
  have z₃ (u v w) : D.jW x u v (b 0) w = 0 := by
    rw [(hD.2.2.2.1 x u v (b 0) w).2.1, z₁]
  have d₁ (u v w) : D.jW x u u v w = 0 := by
    linarith [D.awa x u u v w]
  have d₂ (u v w) : D.jW x u v w w = 0 := by
    linarith [D.ayW x u v w w]
  let K := D.jW x (b 1) (b 2) (b 1) (b 2)
  have hswap : D.jW x (b 2) (b 1) (b 2) (b 1) = K := by
    rw [D.awa, D.ayW x (b 1) (b 2), neg_neg]
  have awc (i j : Fin 3) : D.e4 x (b i) (b j) =
      if i = j ∧ i ≠ 0 then K else 0 := by
    rw [D.gKQ hD x b]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ, z₁, z₂, z₃, d₁, d₂, hswap, K]
  have hR : D.aF x = 2 * K := by
    rw [D.e8P x b]
    simp [Fin.sum_univ_succ, z₁, z₂, d₁, hswap, K]
    ring
  have zif (i j : Fin 3) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  rw [hR, ← hb0, ← bS8 D x u v, ← b.sum_repr' u, ← b.sum_repr' v]
  simp [Fin.sum_univ_succ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    bS8, awc, zif]
  ring
theorem lmD
    (D : aO g) (hD : D.adt)
    {r : M → ℝ} (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r)
    (hu : RiemannianMetric.aJ6 D r)
    (hz : RiemannianMetric.aIC D r)
    (x : M) (u v : Qc (𝓡 3) x) :
    D.e4 x u v = (D.aF x / 2) *
      (g.inner x u v - mvfderiv (𝓡 3) r x u * mvfderiv (𝓡 3) r x v) := by
  have h := D.zie hD x (D.gradient r x)
    (hu x) (RiemannianMetric.g99 hr hz x) u v
  simpa only [D.c7j, g.aha] using h
end PoincareMT.aO
namespace PoincareMT.bY.Splitting
open RiemannianMetric
variable {M : Type u} [Qb M] [T2Space M] [Qe M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
theorem zhI
    (hC : kD.{u}) (F : bY 3 M (Iio 0))
    (hsec : ∀ t < 0, (F.connection t).ahW)
    (hdim : ∀ t < 0, ∀ x,
      at3 (F.connection t) x = at3 (F.connection (-1)) x)
    (hscalar : ∀ t < 0, ∀ x, (F.connection t).aF x = -(t⁻¹))
    {r : M → ℝ} (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r)
    (hu : aJ6 (F.connection (-1)) r)
    (hz : aIC (F.connection (-1)) r)
    (t : ℝ) (ht : t < 0) (x : M) (u v : Qc (𝓡 3) x) :
    (F.metric t).inner x u v =
      (-t) * ((F.metric (-1)).inner x u v -
        mvfderiv (𝓡 3) r x u * mvfderiv (𝓡 3) r x v) +
          mvfderiv (𝓡 3) r x u * mvfderiv (𝓡 3) r x v := by
  let c := mvfderiv (𝓡 3) r x u * mvfderiv (𝓡 3) r x v
  have hp := zid hC F hsec hdim hr hu hz
  have hd (s : ℝ) (hs : s < 0) :
      HasDerivAt (fun q => (F.metric q).inner x u v - c)
        (((F.metric s).inner x u v - c) / s) s := by
    have hR := (F.connection s).lmD
      (hC.acO 3 M (F.metric s) (F.connection s)) hr
      (hp s hs).2.1 (hp s hs).2.2 x u v
    have hder := ((F.equation s hs x u v).hasDerivAt
      (isOpen_Iio.mem_nhds hs)).sub_const c
    rw [hR, hscalar s hs x] at hder
    convert hder using 1 <;> first | rfl | (dsimp [c]; ring)
  have hquot (s : ℝ) (hs : s < 0) :
      HasDerivAt (fun q => ((F.metric q).inner x u v - c) / q) 0 s := by
    have hder := (hd s hs).div (hasDerivAt_id s) hs.ne
    convert hder using 1 <;> first | rfl | simp [hs.ne]
  have heq := isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio (0 : ℝ)).isPreconnected
    (fun s hs => (hquot s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hquot s hs).deriv) ht (by norm_num : (-1 : ℝ) < 0)
  have hmul := (div_eq_iff ht.ne).mp heq
  simp only [div_neg, div_one] at hmul
  dsimp [c] at hmul ⊢
  nlinarith
end PoincareMT.bY.Splitting
namespace PoincareMT.apL
open bY.Splitting RiemannianMetric
variable {M : Type u} [Qb M] [T3Space M] [Qe M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qg M] [Qh M] [SecondCountableTopology M]
  {S : akq 3 M} (G : apL S)
theorem zhH
    (hscalar : ∀ x : M, S.connection.aF x = 1)
    (t : ℝ) (ht : t < 0) (x : M) :
    (G.flow.connection t).aF x = -(t⁻¹) := by
  obtain ⟨E⟩ := G.ccu t ht
  rw [E.aF (abs_pos.mpr ht.ne) S.connection, hscalar, mul_one,
    abs_of_neg ht, inv_neg]
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Splitting
open RiemannianMetric
variable {M : Type u} [Qb M] [T2Space M] [T3Space M]
  [Qe M] [SecondCountableTopology M] [Qg M] [Qh M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
def gM4 (F : bY 3 M (Iic 0)) {r : M → ℝ}
    (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r)
    (hu : aJ6 (F.connection 0) r) (φ : M → ℝ) (κ : ℝ) : Prop :=
  letI : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  letI := ahu hr (⊤ : Opens M)
    (fun x _ => awM hu x) 2 0
  letI := alx hr (⊤ : Opens M)
    (fun x _ => awM hu x) 2 0
  ∃ hconn : Qe (aty r),
    letI := hconn
    ∃ A : oz 2 (aty r),
      A.kappa = κ / 2 ∧
      A.flow.metric 0 = arI hr (⊤ : Opens M)
        (fun x _ => awM hu x) 0 (F.metric 0) ∧
      Nonempty (bC7 A) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) 2 (φ ∘ aFs r) ∧
      (∀ (y : aty r) (a b : Qc (𝓡 2) y),
        (A.flow.connection 0).e4 y a b +
          (A.flow.connection 0).k8 (φ ∘ aFs r) y a b =
            (1 / 2 : ℝ) * (A.flow.metric 0).inner y a b) ∧
      ∃ e : (aty r × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M,
        (∀ t ≤ 0, ∀ (z : aty r × ℝ)
          (a b : Qc ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
          (F.metric t).inner (e z)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z a)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z b) =
              (A.flow.metric t).inner z.1 a.1 b.1 + a.2 * b.2) ∧
        (∀ q, (e.symm q).2 = r q)
theorem zhW
    (hP : byO.{u})
    (F : bY 3 M (Iic 0))
    (hc : ∀ t ≤ 0, mC (F.metric t))
    (hop : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ) (hnc : aBl F κ)
    (hscalar : ∃ x, 0 < (F.connection 0).aF x)
    {r φ : M → ℝ} (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r)
    (hu : aJ6 (F.connection 0) r)
    (hz : aIC (F.connection 0) r)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) 2 φ)
    (adR : ∀ (x : M) (a b : Qc (𝓡 3) x),
      (F.connection 0).e4 x a b + (F.connection 0).k8 φ x a b =
        (1 / 2 : ℝ) * (F.metric 0).inner x a b) :
    gM4 F hr hu φ κ := by
  have hp := vLV hP.curvature (by norm_num : 1 ≤ 3) F
    hc hop ⟨K, hK, hbound⟩ r hr hu hz
  let ckf := fun t ht => (hp t ht).2.1
  let dSq := fun t ht => (hp t ht).2.2
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun q (_ : q ∈ (⊤ : Opens M)) => awM hu q
  let := ahu hr (⊤ : Opens M) hreg 2 0
  let := alx hr (⊤ : Opens M) hreg 2 0
  let H := F.dSr hr (show (0 : ℝ) ∈ Iic 0 by simp) ckf dSq
  obtain ⟨hne, hconn, hcN, j37, zhX, zhY⟩ :=
    F.ij8 hr (show (0 : ℝ) ∈ Iic 0 by simp)
      ckf dSq hc hop hbound
  let : Qe (aty r) := hconn
  let : Nonempty (aty r) := hne
  obtain ⟨_, _, _, Φ, e, h0, hΦ, hs, he, _, _, jU, _⟩ :=
    g97 (hc 0 le_rfl) hr hu hz
  let : NoncompactSpace M := e.toHomeomorph.isClosedEmbedding.noncompactSpace
  have aya := F.lyu
    hP.curvature hc hop hK hbound hscalar
  have aBm : ∀ t ≤ 0, ∃ y, (H.connection t).iQ y ≠ 0 := by
    intro t ht
    obtain ⟨x, hx⟩ := aya t ht
    obtain ⟨y, hy⟩ := zhY t ht x hx
    refine ⟨y, fun hz => ?_⟩
    have hb := (H.connection t).bkD y
    rw [hz, mul_zero] at hb
    exact hy.not_ge ((le_abs_self _).trans hb)
  let A : oz 2 (aty r) :=
    { flow := H
      kappa := κ / 2
      aqS := by positivity
      complete := hcN
      au2 := j37
      a72 := fun t ht => ⟨K, hK, fun y => by
        rw [abs_of_nonneg (show 0 ≤ (H.connection t).iQ y from
          Real.sqrt_nonneg _)]
        exact zhX t ht y⟩
      a6N := aBm
      asd := F.lyv hc hr
        ckf dSq (fun t ht => (hp t ht).1) hnc }
  refine ⟨hconn, A, rfl, rfl, hP.jQc.eT6 A, ?_, ?_,
    e, ?_, jU⟩
  · exact hφ.comp ((aTb hr (⊤ : Opens M) hreg 2 0).of_le
      (by norm_cast : (2 : ℕ∞ω) ≤ ∞))
  · exact qjf hr hu hz hφ adR
  · intro t ht z a b
    have hΦt (q : M) : IsMIntegralCurve (fun s => Φ s q) ((F.connection t).gradient r) := by
      rw [(hp t ht).1]
      exact hΦ q
    have heq : (e : aty r × ℝ → M) =
        (fun z => Φ z.2 (aFs r z.1)) := funext he
    rw [heq]
    exact nXK hr (ckf t ht) (dSq t ht) hs hΦt h0 z a b
end PoincareMT.bY.Splitting
namespace PoincareMT.apL
open bY.Splitting RiemannianMetric
variable {M : Type u} [Qb M] [T2Space M] [T3Space M]
  [Qe M] [SecondCountableTopology M]
  [Qg M] [Qh M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {S : akq 3 M} (G : apL S)
theorem qje
    (hP : byO.{u})
    (x : M) (v w : TangentSpace (𝓡 3) x)
    (hv : S.metric.inner x v v = 1) (hw : S.metric.inner x w w = 1)
    (hvw : S.metric.inner x v w = 0)
    (hzero : S.connection.jW x v w v w = 0) :
    ∃ hc : IsCoveringMap (am7 (G.amX.connection 0)),
      (∀ y : M, Nat.card (am7
        (G.amX.connection 0) ⁻¹' {y}) = 2) ∧
      letI := azN (G.amX.connection 0) hc
      letI := aEW (G.amX.connection 0) hc
      letI := gM2 hc
      letI := cuA (G.amX.connection 0) hc
      letI : MeasurableSpace (auR (G.amX.connection 0)) :=
        borel (auR (G.amX.connection 0))
      letI : BorelSpace (auR (G.amX.connection 0)) := ⟨rfl⟩
      ∀ p : auR (G.amX.connection 0),
      let C := Poincare.atD (EuclideanSpace ℝ (Fin 3)) p
      let F := (bDb G.amX hc).baq p
      letI : SecondCountableTopology C := (F.metric 0).secondCountableTopology
      let r : C → ℝ := bYc
        (G.amX.connection 0) S.potential ∘ Subtype.val
      let projection : C → M := fun q => am7
        (G.amX.connection 0) q.1
      Function.Surjective projection ∧
      ∃ hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r,
      ∃ hu : aJ6 (F.connection 0) r,
        gM4 F hr hu (S.potential ∘ projection) S.kappa := by
  obtain ⟨hc, hcard, ad5⟩ :=
    G.gM3 hP.curvature x v w hv hw hvw hzero
  refine ⟨hc, hcard, ?_⟩
  let := azN (G.amX.connection 0) hc
  let := aEW (G.amX.connection 0) hc
  let : T2Space (auR (G.amX.connection 0)) :=
    gM2 hc
  let := cuA (G.amX.connection 0) hc
  let : MeasurableSpace (auR (G.amX.connection 0)) :=
    borel (auR (G.amX.connection 0))
  let : BorelSpace (auR (G.amX.connection 0)) := ⟨rfl⟩
  let L := bDb G.amX hc
  let r := bYc (G.amX.connection 0) S.potential
  obtain ⟨hc0, hr, hu, hz, _⟩ := ad5
  intro p
  let C := Poincare.atD (EuclideanSpace ℝ (Fin 3)) p
  let F := (bDb G.amX hc).baq p
  let kJ : SecondCountableTopology C := (F.metric 0).secondCountableTopology
  let rC : C → ℝ := bYc
    (G.amX.connection 0) S.potential ∘ Subtype.val
  let projection : C → M := fun q => am7
    (G.amX.connection 0) q.1
  let : SecondCountableTopology C := kJ
  have hsurj := ivd
    (G.amX.connection 0) hc hcard p
  obtain ⟨_, _, hrC, huC, hzC⟩ :=
    j35 (L.connection 0) hr hu hz hc0 p
  change aJ6 (F.connection 0) rC at huC
  change aIC (F.connection 0) rC at hzC
  refine ⟨hsurj, hrC, huC, ?_⟩
  have hcomplete (t : ℝ) (ht : t ≤ 0) : mC (F.metric t) :=
    L.ffz p t
      (zhr G.amX hc hcard t
        (G.eXS.complete t ht))
  have hop (t : ℝ) (ht : t ≤ 0) (q : C) :
      (F.connection t).aaO q :=
    (L.er4 p t q).mpr
      ((lDO G.amX hc t q.1).mpr
        (G.eXS.au2 t ht _))
  obtain ⟨K, hK, hbound⟩ := G.qie
  have hnorm (t : ℝ) (ht : t ≤ 0) (q : C) :
      (F.connection t).iQ q ≤ K := by
    rw [L.ffA p t q,
      qi9]
    exact (le_abs_self _).trans (hbound t ht _)
  have zhZ (t : ℝ) (ht : t ≤ 0) :
      a9p (L.metric t) (L.connection t) S.kappa :=
    a9p.mbZ (L.connection t) (G.amX.connection t)
      (bAQ (G.amX.connection 0) hc)
      hc (fun _ _ _ => rfl) (G.zei t ht)
  have zh0 (t : ℝ) (ht : t ≤ 0) :
      a9p (F.metric t) (F.connection t) S.kappa :=
    a9p.aFF (L.connection t) (zhZ t ht) p
  have zh1 : aBl F S.kappa := by
    intro r₀ hr₀ t ht q r₀' hr hrr kq
    exact (zh0 t ht).2 q r₀' hr
      (kq t ⟨by nlinarith [sq_pos_of_pos hr], le_rfl⟩)
  have hscalar : ∃ q, 0 < (F.connection 0).aF q := by
    obtain ⟨y, hy⟩ := G.eXS.a6N 0 le_rfl
    obtain ⟨q, hq⟩ := hsurj y
    change am7 (G.amX.connection 0) q.1 = y at hq
    refine ⟨q, ?_⟩
    rw [L.c0u p 0 q,
      mm0, hq]
    exact (lt_of_le_of_ne (Real.sqrt_nonneg _) hy.symm).trans_le
      ((G.amX.connection 0).cq0
        (hP.curvature.acO 3 M _ _) y
        (G.eXS.au2 0 le_rfl y))
  have hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ projection :=
    fj5
      (G.amX.connection 0) hc p
  have d7 (q : C) (a b : TangentSpace (𝓡 3) q) :
      (F.metric 0).inner q a b = (G.amX.metric 0).inner (projection q)
        (mfderiv (𝓡 3) (𝓡 3) projection q a) (mfderiv (𝓡 3) (𝓡 3) projection q b) := by
    change _ = (G.amX.metric 0).inner (projection q)
      (mfderiv (𝓡 3) (𝓡 3)
        (am7 (G.amX.connection 0) ∘ Subtype.val) q a)
      (mfderiv (𝓡 3) (𝓡 3)
        (am7 (G.amX.connection 0) ∘ Subtype.val) q b)
    rw [mfderiv_comp q
      ((bAQ
        (G.amX.connection 0) hc).mdifferentiable (by simp) q.1)
      ((Poincare.auM (𝓡 3) C).mdifferentiable (by simp) q)]
    rfl
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) 2 (S.potential ∘ projection) :=
    S.b2G.comp (hπ.contMDiff.of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞))
  have adR (q : C) (a b : TangentSpace (𝓡 3) q) :
      (F.connection 0).e4 q a b +
        (F.connection 0).k8 (S.potential ∘ projection) q a b =
          (1 / 2 : ℝ) * (F.metric 0).inner q a b := by
    rw [(F.connection 0).bgB (G.amX.connection 0)
      isOpen_univ hπ.contMDiff.contMDiffOn (fun q _ => d7 q) (mem_univ q),
      (F.connection 0).gMU
        (G.amX.connection 0) (hπ.contMDiff q)
        (Eventually.of_forall fun y => ⟨hπ.mfderivToContinuousLinearEquiv (by simp) y, rfl⟩)
        (Eventually.of_forall d7) (S.b2G (projection q)), d7]
    exact G.qjg (projection q) _ _
  exact zhW hP F hcomplete hop hK hnorm
    S.aqS zh1 hscalar hrC huC hzC hφ adR
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
theorem fXI {beta gamma : ℝ}
    (cQ : gamma ≤ 1 / 1200) (aam : |beta - 1| ≤ (16 / 5 : ℝ) * gamma) :
    0 < beta ∧ 0 < beta ^ (-1 / 2 : ℝ) ∧
      (99 / 100 : ℝ) ≤ beta ^ (-1 / 2 : ℝ) ∧
      beta ^ (-1 / 2 : ℝ) ≤ (101 / 100 : ℝ) ∧
      beta * (beta ^ (-1 / 2 : ℝ)) ^ 2 = 1 := by
  have hb := abs_le.mp aam
  have hlo : (374 / 375 : ℝ) ≤ beta := by linarith
  have hhi : beta ≤ (376 / 375 : ℝ) := by linarith
  have hpos : 0 < beta := by linarith
  have aaY : 0 < beta ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
  have jg : beta * (beta ^ (-1 / 2 : ℝ)) ^ 2 = 1 := by
    rw [← Real.rpow_mul_natCast hpos.le (-1 / 2) 2]
    norm_num only [neg_div, neg_mul, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_neg_one]
    exact mul_inv_cancel₀ hpos.ne'
  have afeo : (374 / 375 : ℝ) * (beta ^ (-1 / 2 : ℝ)) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sq_nonneg (beta ^ (-1 / 2 : ℝ)))]
  have afep : 1 ≤ (376 / 375 : ℝ) * (beta ^ (-1 / 2 : ℝ)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sq_nonneg (beta ^ (-1 / 2 : ℝ)))]
  refine ⟨hpos, aaY, ?_, ?_, jg⟩ <;> nlinarith
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem fnb (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 1200) (q : aZ)
    {c : ℝ} (hc : c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    |N.scale ^ 2 * N.connection.aF (N.cO (q, c)) - 1| ≤
      (16 / 5 : ℝ) * N.epsilon := by
  have hQ : 0 < N.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr N.iO)
  have h := jTH N (by linarith only [cQ]) g
    N.connection hQ (le_refl (0 : ℝ)) N.aj0.close
    (N.cO (q, c)) (N.a4z hc)
  simpa only [sub_zero, div_one, inv_pow, div_inv_eq_mul, mul_comm] using h
theorem xyq (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 1200) (q : aZ) :
    ContinuousOn (fun c : ℝ =>
      (N.scale ^ 2 * N.connection.aF (N.cO (q, c))) ^ (-1 / 2 : ℝ))
      (Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) := by
  have jU : ContinuousOn (fun c : ℝ => N.cO (q, c))
      (Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    N.acz.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun c hc => ⟨mem_univ _, hc⟩)
  have hR := (nD.atH N.connection).continuous.comp_continuousOn jU
  apply (continuousOn_const.mul hR).rpow_const
  intro c hc
  exact Or.inl (fXI cQ
    (fnb N cQ q hc)).1.ne'
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.je
open Proofs.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
theorem xFM
    {gamma epsilon beta lambda : ℝ} (kN : 0 < gamma)
    (cQ : gamma ≤ 1 / 1200) (hepsilon : 0 < epsilon)
    (aHs : 6 * gamma ≤ epsilon)
    (B : e8 → V →L[ℝ] V →L[ℝ] ℝ)
    (lZ : acF gamma 0 (fun z v w => B z v w))
    (g1 : RiemannianMetric 3 E) (D1 : aO g1)
    (q : aZ) {U : Set E} (hU : IsOpen U)
    (hcoeff : ∀ x ∈ U, ∀ i j : Fin 3,
      g1.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh (fun z v w => B z v w) (chartAt E2 q)
        (lN.wP x) i j)
    (c : ℝ) (hc : c ∈ Ioo (-gamma⁻¹) gamma⁻¹)
    (hx : lN.wP.symm (0, c) ∈ U)
    (hscalar : beta = D1.aF (lN.wP.symm (0, c)))
    (aaY : 0 ≤ lambda) (jg : beta * lambda ^ 2 = 1)
    (hdomain : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      lambda * s + c ∈ Ioo (-gamma⁻¹) gamma⁻¹) :
    acF epsilon 0 (fun z v w => beta * awJ lambda c
      (fun z v w => B z v w) z v w) := by
  let D0 := lN.eUl 0 zero_lt_one
  obtain ⟨bound, hbound, nQ⟩ := lZ.2
  have yJ := lXC kN (by linarith only [cQ])
    (le_refl (0 : ℝ)) (fun z v w => B z v w) lZ g1 D1 D0 q hU hcoeff c hc hx
  have habs : |beta - 1| ≤ 4 * gamma := by
    norm_num only [sub_zero, div_one] at yJ
    rw [← hscalar] at yJ
    linarith only [yJ, kN]
  have jG : 1 - 4 * gamma ≤ beta := by linarith [(abs_le.mp habs).1]
  have j4 : beta ≤ (301 / 300 : ℝ) := by linarith [(abs_le.mp habs).2]
  have aam : 0 < beta := by linarith only [jG, cQ]
  have hcenter : (beta - 1) ^ 2 ≤ (16 / 5 : ℝ) ^ 2 * bound := by
    rw [hscalar]
    exact (xAT kN cQ (fun z v w => B z v w)
      lZ g1 D1 D0 q hU hcoeff c hc hx).trans
      (mul_le_mul_of_nonneg_left (nQ (q, c) hc) (sq_nonneg _))
  have horder : (⌊epsilon⁻¹⌋₊ : ℝ) * gamma ≤ 1 / 6 := by
    calc
      _ ≤ epsilon⁻¹ * gamma := mul_le_mul_of_nonneg_right
        (Nat.floor_le (inv_nonneg.mpr hepsilon.le)) kN.le
      _ ≤ 1 / 6 := by
        rw [inv_mul_eq_div, div_le_iff₀ hepsilon]
        linarith only [aHs]
  have d7s : ⌊epsilon⁻¹⌋₊ ≤ ⌊gamma⁻¹⌋₊ := by
    apply Nat.floor_mono
    simpa only [one_div] using one_div_le_one_div_of_le kN
      (by linarith only [aHs, kN] : gamma ≤ epsilon)
  refine ⟨?_, 36 * bound, xCf kN.le aHs hbound, ?_⟩
  · intro q' i j
    have hA : ContDiff ℝ ∞ (aCj lambda c) :=
      contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)
    have hmaps : MapsTo (aCj lambda c)
        ((chartAt E2 q').target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹)
        ((chartAt E2 q').target ×ˢ Ioo (-gamma⁻¹) gamma⁻¹) :=
      fun p hp => ⟨hp.1, hdomain p.2 hp.2⟩
    have hcomp := (lZ.1 q' i j).comp hA.contDiffOn hmaps
    have hprod : ContDiffOn ℝ ∞ (fun p : V =>
        (beta * aNf lambda i * aNf lambda j) *
          vh (fun z v w => B z v w) (chartAt E2 q')
            (aCj lambda c p) i j)
        ((chartAt E2 q').target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) :=
      contDiffOn_const.mul hcomp
    apply hprod.congr
    intro p _
    change beta * vh
      (awJ lambda c (fun z v w => B z v w)) (chartAt E2 q') p i j = _
    rw [ew6]
    ring
  · intro z hz
    have hold := (nD.dbl zero_lt_one
      (fun z v w => B z v w) d7s (ayO lambda c z)).trans
      (nQ (ayO lambda c z) (hdomain z.2 hz))
    exact xBF kN.le aam j4 jG aaY
      jg hcenter c B lZ.1 _ horder z (hdomain z.2 hz) hold
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open M36 rH M45 Proofs.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
variable {M : Type u} [Qb M]
  [Qd E M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xDG (N : d9 g)
    (q : aZ) {c : ℝ}
    (hc : c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∃ (g1 : RiemannianMetric 3 E) (D1 : aO g1) (U : Set E),
      IsOpen U ∧ lN.wP.symm (0, c) ∈ U ∧
      (∀ y ∈ U, ∀ i j : Fin 3,
        g1.inner y (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j) =
        vh (fun z v w => N.scale⁻¹ ^ 2 *
          oP g N.cO z v w) (chartAt E2 q)
          (lN.wP y) i j) ∧
      D1.aF (lN.wP.symm (0, c)) =
        N.scale ^ 2 * N.connection.aF (N.cO (q, c)) := by
  let p := lN.wP.symm ((0, c) : n6)
  let f := aku N q 0
  let V := aL0 N 0
  have hV : IsOpen V := bjo N 0
  have hp : p ∈ V := by
    change (lN.wP p).2 + 0 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply, add_zero] using hc
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f V := fun y hy =>
    (a9g N q 0 hy).contMDiffWithinAt
  have hinv : ∀ y ∈ V, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible :=
    fun y hy => chv N q 0 hy
  obtain ⟨gE, DE, U, hU, hpU, hUV, d7⟩ :=
    RiemannianMetric.aIZ hV hp (g.c7 f)
      (fun y hy => (g.aii
        (a9g N q 0 hy)).contDiffWithinAt)
      (fun y _ v w => g.symm (f y) _ _)
      (fun y hy v hv => by
        apply g.pos (f y)
        intro h
        apply hv
        exact (hinv y hy).injective (h.trans (map_zero _).symm))
  have hQ : 0 < N.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr N.iO)
  let gQ := aEY gE (N.scale⁻¹ ^ 2) hQ
  let DQ := byK gE DE (N.scale⁻¹ ^ 2) hQ
  refine ⟨gQ, DQ, U, hU, hpU, ?_, ?_⟩
  · intro y hy i j
    have baO : gQ.jd y = amj
        (fun z v w => N.scale⁻¹ ^ 2 * oP g N.cO z v w)
          q 0 y := by
      calc
        gQ.jd y = N.scale⁻¹ ^ 2 • gE.jd y := rfl
        _ = N.scale⁻¹ ^ 2 • g.c7 f y :=
          congrArg (fun B => N.scale⁻¹ ^ 2 • B) (d7 y hy)
        _ = (aEY g (N.scale⁻¹ ^ 2) hQ).c7 f y := rfl
        _ = _ := fXv N g hQ q 0 (hUV hy)
    have h := congrArg (fun B => B (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) baO
    rw [amj, bMn] at h
    simp only [RiemannianMetric.jd, aqK,
      show ((0 : E2), (0 : ℝ)) = 0 from rfl, add_zero] at h
    convert! h using 1
  · have hscalar : DE.aF p = N.connection.aF (f p) :=
      DE.av9 N.connection hU (hf.mono hUV)
        (fun y hy v w => congrArg (fun B => B v w) (d7 y hy)) hpU
    have jg : DQ.aF p = DE.aF p / (N.scale⁻¹ ^ 2) := by
      have h := M13.bgV gE gQ
        (Diffeomorph.refl (𝓡 3) E ∞) (N.scale⁻¹ ^ 2) hQ
        (c2z hQ) DE DQ p
      simpa only [Diffeomorph.coe_refl, id_eq] using h
    have hfp : f p = N.cO (q, c) := by
      have lC : aw9 q 0 p = (q, c) := by
        change ((chartAt E2 q).symm (lN.wP p).1,
          (lN.wP p).2 + 0) = (q, c)
        dsimp only [p]
        rw [ContinuousLinearEquiv.apply_symm_apply, add_zero]
        apply Prod.ext
        · rw [← aVm q]
          exact (chartAt E2 q).left_inv (mem_chart_source E2 q)
        · rfl
      exact congrArg N.cO lC
    change DQ.aF p = _
    rw [jg, hscalar, hfp, inv_pow, div_inv_eq_mul, mul_comm]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT.je
theorem xDz
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {base Q tau R : ℝ}
    (hbase : base ∈ H.generalized.interval) (hQ : 0 < Q)
    (kB : 0 < tau) (hR : 0 < R)
    (hJ : Icc (base - 2 * tau / Q) base ⊆ F.vO)
    (x : (F.slice base).carrier) :
    ∃ U : TopologicalSpace.Opens (F.slice base).carrier,
      (U : Set (F.slice base).carrier) = (F.metric base).ball x (6 * R / Real.sqrt Q) ∧
      ∃ p0 : U, p0.val = x ∧
        ((∃ htime : ∀ s ∈ Icc (-tau) 0, base + s / Q ∈ H.generalized.interval,
          ∃ d : abI H.generalized (F.slice base) base Q
              (Icc (-tau) 0) U,
            let h0 : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨neg_nonpos.mpr kB.le, le_rfl⟩
            let j := bXS U p0
              (cu4 H U htime d) h0
            (∀ y : U, j y = y.val) ∧
              (F.metric base).ball (j p0) (6 * R / Real.sqrt Q) ⊆
                range (fun y : U => j y)) ∨
          ∃ (a : ℝ) (ha : a ∈ Icc (-tau) 0),
            ∃ e : rJ F (F.slice base) base Q (Icc a 0) U,
              (∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y) ∧
              ∃ hT : base + a / Q ∈ F.lG,
                ∀ [Nonempty (F.slice (base + a / Q)).carrier],
                  ∃ i : Fin (F.event (base + a / Q) hT).w6,
                    (e.forward a ⟨le_rfl, ha.2⟩ '' (U : Set (F.slice base).carrier) ∩
                      ((F.event (base + a / Q) hT).caps i).carrier).Nonempty) := by
  let U : TopologicalSpace.Opens (F.slice base).carrier :=
    ⟨(F.metric base).ball x (6 * R / Real.sqrt Q), M04.bcl _ _ _⟩
  have hx : x ∈ U := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : (F.slice base).carrier → Type _) :=
      ⟨(F.metric base).toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3) x x < ENNReal.ofReal (6 * R / Real.sqrt Q)
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr (div_pos (mul_pos (by norm_num) hR)
      (Real.sqrt_pos.mpr hQ))
  let p0 : U := ⟨x, hx⟩
  refine ⟨U, rfl, p0, rfl, ?_⟩
  have htime : Icc (base + (-2 * tau) / Q) base ⊆ F.vO := by
    have heq : base + (-2 * tau) / Q = base - 2 * tau / Q := by ring
    rw [heq]
    exact hJ
  obtain ⟨a, ha, e, agZ, hstop⟩ := pGR F hQ
    (by linarith only [kB] : -2 * tau ≤ 0) htime U U.isOpen ⟨x, hx⟩
  by_cases atN : a < -tau
  · obtain ⟨htime, d, _hmaps, _hmetric, aro, hrange⟩ :=
      lWA H hbase kB atN U p0 e agZ
    refine Or.inl ⟨htime, d, aro, ?_⟩
    rw [hrange, aro p0]
    exact Subset.refl _
  · have tO : a ∈ Icc (-tau) 0 := ⟨le_of_not_gt atN, ha.2⟩
    have hcap := hstop.resolve_left (by
      intro hstart
      have : a < -tau := by rw [hstart]; linarith only [kB]
      exact atN this)
    exact Or.inr ⟨a, tO, e, agZ, hcap⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
theorem xyG
    (g0 : k5) {A c D : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hD : 0 < D) :
    ∃ b60 : ℝ, g0.s9.radius + 5 < b60 ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ {t Q : ℝ} (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
        0 < Q → ∀ (p : (F.slice t).carrier) (i : Fin (F.event t hT).w6)
          (z : (F.slice t).carrier),
        z ∈ (F.metric t).ball p (A / Real.sqrt Q) →
        z ∈ ((F.event t hT).caps i).carrier →
        c / (2 * (F.parameters.h t) ^ 2) ≤ (F.connection t).aF z →
        (F.connection t).aF z ≤ D * Q →
        (F.metric t).ball p (A / Real.sqrt Q) ⊆
          (F.metric t).ball ((F.event t hT).caps i).tip (b60 * F.parameters.h t) := by
  let L := 1 + 2 * D / c
  let aNg := g0.s9.radius + 5
  let b60 := aNg + 2 * A * L + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  have aZD : 0 < aNg := by
    dsimp only [aNg]
    linarith [g0.s9.radius_pos]
  refine ⟨b60, ?_, ?_⟩
  · dsimp only [b60, aNg]
    nlinarith [mul_nonneg hA hL.le]
  intro F z5 t Q hT hn hQ p i z hz bCD hfloor aR9 y hy
  let h := F.parameters.h t
  let g := F.metric t
  let tip := ((F.event t hT).caps i).tip
  have hh : 0 < h := F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have hl : 0 < (Real.sqrt Q)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hQ)
  have jg : (((Real.sqrt Q)⁻¹)⁻¹) ^ 2 = Q := by
    rw [inv_inv, Real.sq_sqrt hQ.le]
  have hratio : (Real.sqrt Q)⁻¹ ≤ L * h :=
    Proofs.je.jTN hc hD hl hh hfloor
      (by simpa only [jg] using aR9)
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : (F.slice t).carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hsymm : g.edist z p = g.edist p z := Manifold.riemannianEDist_comm
  change g.edist p z < ENNReal.ofReal (A / Real.sqrt Q) at hz
  change g.edist p y < ENNReal.ofReal (A / Real.sqrt Q) at hy
  have hzy : g.edist z y ≤ ENNReal.ofReal (2 * A / Real.sqrt Q) := by
    calc
      _ ≤ g.edist z p + g.edist p y := Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal (A / Real.sqrt Q) + ENNReal.ofReal (A / Real.sqrt Q) := by
        rw [hsymm]
        exact add_le_add hz.le hy.le
      _ = ENNReal.ofReal (2 * A / Real.sqrt Q) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have htip : g.edist tip z ≤ ENNReal.ofReal (aNg * h) := by
    have o9 := ((F.event t hT).caps i).bTI bCD
    have aao : F.n5.s9.radius + 5 = aNg :=
      congrArg (fun g : k5 => g.s9.radius + 5) z5
    change g.edist tip z ≤ ENNReal.ofReal (h * (F.n5.s9.radius + 5))
      at o9
    rw [aao] at o9
    simpa only [mul_comm] using o9
  have abK : 2 * A / Real.sqrt Q ≤ 2 * A * L * h := by
    have hbound := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 2 * A)
    simpa only [div_eq_mul_inv, mul_assoc] using hbound
  have hstrict : aNg * h + 2 * A / Real.sqrt Q < b60 * h := by
    dsimp only [b60]
    nlinarith only [abK, hh]
  change g.edist tip y < ENNReal.ofReal (b60 * h)
  calc
    _ ≤ g.edist tip z + g.edist z y := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal (aNg * h) + ENNReal.ofReal (2 * A / Real.sqrt Q) := add_le_add htip hzy
    _ = ENNReal.ofReal (aNg * h + 2 * A / Real.sqrt Q) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < b60 * h)).mpr hstrict
theorem xyH
    (S : afB.{u}) {A : ℝ} (hA : 0 ≤ A) :
    ∃ Q0 b60 delta : ℝ, 0 < Q0 ∧
      S.n5.s9.radius + 5 < b60 ∧ 0 < delta ∧
      ∀ (F : kW.{u}), F.n5 = S.n5 →
        F.aj5 = S.constants →
        F.parameters.epsilon = S.setup.epsilon → F.parameters.C = S.setup.C →
      ∀ (W : al9 F) (H : apc W) {base Q r : ℝ}
        (ht : base ∈ H.generalized.interval), 0 < base → 0 < Q →
        ai7 F → apl F (Ico 0 base) r → r⁻¹ ^ 2 ≤ Q →
      ∀ x : (H.generalized.slice base).carrier, H.generalized.scalar ⟨base, x⟩ = Q → Q0 ≤ Q →
      ∀ (hT : base ∈ F.lG), ∀ [Nonempty (F.slice base).carrier],
        F.parameters.delta base ≤ delta →
      ∀ (i : Fin (F.event base hT).w6) (y : (F.slice base).carrier),
        y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) →
        y ∈ ((F.event base hT).caps i).carrier →
        ∃ j : Fin (F.event base hT).w6,
          (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) ⊆
            (F.metric base).ball ((F.event base hT).caps j).tip
              (b60 * F.parameters.h base) := by
  have hepsilon : S.setup.epsilon ≤ S.aiz.bwf :=
    S.aiz.fXb.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨Q0, D, hQ0, hD, kS⟩ := xyI S
    S.setup.epsilon_pos hepsilon S.setup.C_pos hA
  obtain ⟨c, delta, hc, hdelta, hfloor⟩ :=
    xyJ S.apM S.constants
  obtain ⟨b60, xyK, w7⟩ :=
    xyG S.n5 hA hc hD
  refine ⟨Q0, b60, delta, hQ0, xyK, hdelta, ?_⟩
  intro F z5 bsQ he hC W H base Q r ht hbase hQ ab5 aya ap3
    x jg abo hT hn cQ i y hy bqO
  obtain ⟨j, z, hz, bCD, iuo⟩ := kS F W H ht hbase hQ he hC ab5
    aya ap3 x jg abo hT i y hy bqO
  exact ⟨j, w7 F z5 hT hQ _ j z hz bCD
    (hfloor F z5 bsQ base hT cQ j z bCD) iuo⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
theorem xEb
    (g0 : k5) {A K c : ℝ} (hA : 0 ≤ A) (hK : 0 < K) (hc : 0 < c) :
    ∃ b60 : ℝ, g0.s9.radius + 5 < b60 ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ {base Q a : ℝ} (ha : a < 0) (p : (F.slice base).carrier),
      ∀ e : rJ F (F.slice base) base Q (Icc a 0)
        ((F.metric base).ball p (A / Real.sqrt Q)),
      let acR : a ∈ Icc a 0 := ⟨le_rfl, ha.le⟩
      let birth := base + a / Q
      ∀ (hT : birth ∈ F.lG), ∀ [Nonempty (F.slice birth).carrier],
      ∀ (i : Fin (F.event birth hT).w6) (contact : (F.slice base).carrier),
      contact ∈ (F.metric base).ball p (A / Real.sqrt Q) →
      e.forward a acR contact ∈ ((F.event birth hT).caps i).carrier →
      c / (2 * (F.parameters.h birth) ^ 2) ≤
        (F.connection birth).aF (e.forward a acR contact) →
      (F.connection birth).aF (e.forward a acR contact) ≤ K * Q →
      (∀ y ∈ (F.metric base).ball p (A / Real.sqrt Q), ∀ v : TangentSpace (𝓡 3) y,
        (F.metric birth).inner (e.forward a acR y)
            (mfderiv (𝓡 3) (𝓡 3) (e.forward a acR) y v)
            (mfderiv (𝓡 3) (𝓡 3) (e.forward a acR) y v) ≤
          2 * (F.metric base).inner y v v) →
      ∀ y ∈ (F.metric base).ball p (A / Real.sqrt Q),
        e.forward a acR y ∈
          (F.metric birth).ball ((F.event birth hT).caps i).tip
            (b60 * F.parameters.h birth) := by
  let L := 1 + 2 * K / c
  let aNg := g0.s9.radius + 5
  let b60 := aNg + 4 * A * L + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  have aZD : 0 < aNg := by
    dsimp only [aNg]
    linarith [g0.s9.radius_pos]
  refine ⟨b60, by dsimp only [b60, aNg]; nlinarith [mul_nonneg hA hL.le], ?_⟩
  intro F aPF base Q a ha p e
  dsimp only
  intro hT hn i contact kS hcap hfloor aR9 d7 y hy
  let birth := base + a / Q
  let h := F.parameters.h birth
  let g := F.metric birth
  let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.le⟩
  let center := e.forward a bottom p
  let z := e.forward a bottom contact
  let w := e.forward a bottom y
  let tip := ((F.event birth hT).caps i).tip
  have hQ := e.iO
  have hh : 0 < h :=
    F.parameters.h_pos birth (F.ao7 (F.aiI hT))
  have hl : 0 < (Real.sqrt Q)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hQ)
  have jg : (((Real.sqrt Q)⁻¹)⁻¹) ^ 2 = Q := by
    rw [inv_inv, Real.sq_sqrt hQ.le]
  have hratio : (Real.sqrt Q)⁻¹ ≤ L * h :=
    Proofs.je.jTN hc hK hl hh hfloor
      (by simpa only [jg] using aR9)
  have himage := xBu p e a bottom d7
  have hdz : g.edist center z ≤ ENNReal.ofReal (2 * (A / Real.sqrt Q)) :=
    (himage (mem_image_of_mem _ kS)).le
  have hdw : g.edist center w ≤ ENNReal.ofReal (2 * (A / Real.sqrt Q)) :=
    (himage (mem_image_of_mem _ hy)).le
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : (F.slice birth).carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hsymm : g.edist z center = g.edist center z := Manifold.riemannianEDist_comm
  have hzw : g.edist z w ≤ ENNReal.ofReal (4 * A / Real.sqrt Q) := by
    calc
      _ ≤ g.edist z center + g.edist center w := Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal (2 * (A / Real.sqrt Q)) +
          ENNReal.ofReal (2 * (A / Real.sqrt Q)) := by
        rw [hsymm]
        exact add_le_add hdz hdw
      _ = ENNReal.ofReal (4 * A / Real.sqrt Q) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have htip : g.edist tip z ≤ ENNReal.ofReal (aNg * h) := by
    have o9 := ((F.event birth hT).caps i).bTI hcap
    have iv5 : F.n5.s9.radius + 5 = aNg :=
      congrArg (fun g0 : k5 => g0.s9.radius + 5) aPF
    change g.edist tip z ≤
      ENNReal.ofReal (h * (F.n5.s9.radius + 5)) at o9
    rw [iv5] at o9
    simpa only [mul_comm] using o9
  have abK : 4 * A / Real.sqrt Q ≤ (4 * A * L) * h := by
    have hr := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 4 * A)
    simpa only [div_eq_mul_inv, mul_assoc] using hr
  have hstrict : aNg * h + 4 * A / Real.sqrt Q < b60 * h := by
    dsimp only [b60]
    nlinarith only [abK, hh]
  change g.edist tip w < ENNReal.ofReal (b60 * h)
  calc
    _ ≤ g.edist tip z + g.edist z w := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal (aNg * h) + ENNReal.ofReal (4 * A / Real.sqrt Q) :=
      add_le_add htip hzw
    _ = ENNReal.ofReal (aNg * h + 4 * A / Real.sqrt Q) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < b60 * h)).mpr hstrict
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.je
open M36 rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem xHG
    {F : kW.{u}} {C : l5.{u}}
    {origin scale epsilon : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (D : rJ F C origin scale I U) (hU : IsOpen U)
    {f : e8 → C.carrier}
    (hf : ContMDiffOn Ic (𝓡 3) ∞ f (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹))
    (hcap : MapsTo f (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) U)
    {s : ℝ} (hs : s ∈ I) :
    akJ epsilon (azP D f s) := by
  have hcomp := (D.aa6 s hs).comp hf hcap
  have hb := (nD.b2g
    (F.metric (origin + s / scale)) hcomp).const_mul (beta := scale)
  apply hb.congr_cylinder
  intro z hz v w
  have hfz := (hf.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
  have hDz := ((D.aa6 s hs).contMDiffAt
    (hU.mem_nhds (hcap ⟨mem_univ _, hz⟩))).mdifferentiableAt (by simp)
  simp only [azP, dif_pos hs, oP]
  rw [mfderiv_comp z hDz hfz]
  rfl
noncomputable def dE9
    {F : kW.{u}} {T left : ℝ} {hT : T ∈ F.lG}
    [Nonempty (F.slice T).carrier] {i : Fin (F.event T hT).w6}
    (old : bPS F T hT i)
    {U : Set (F.event T hT).terminal.carrier}
    (D : rJ F (F.event T hT).terminal T
      (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) (Icc left (-1 / 2)) U)
    (s : ℝ) : abl :=
  if s ≤ -1 then azP D ((F.event T hT).vP i).b9.cO s
  else if s = 0 then
    fun z v w => ((F.event T hT).vP i).b9.scale⁻¹ ^ 2 *
      oP (F.event T hT).ani
        ((F.event T hT).vP i).b9.cO z v w
  else azP old.cylinder ((F.event T hT).vP i).b9.cO s
theorem xFa (P : alX.{u})
    {epsilon zeta K : ℝ} (hepsilon : 0 < epsilon)
    (axi : 0 < zeta) (dE7 : zeta ≤ 1 / 8) (hK : 0 < K) :
    ∃ omega aeY : ℝ,
      0 < omega ∧ omega ≤ zeta / 2 ∧ omega ≤ 1 ∧
      0 < aeY ∧ aeY ≤ epsilon ∧ aeY ≤ 1 / 200 ∧
      ∀ {F : kW.{u}} {T left R : ℝ} (hT : T ∈ F.lG),
      ∀ [Nonempty (F.slice T).carrier], ∀ (i : Fin (F.event T hT).w6)
        (old : bPS F T hT i),
      let N := ((F.event T hT).vP i).b9
      N.epsilon ≤ aeY → 0 < R → R + 1 < N.epsilon⁻¹ →
      left ≤ -1 - 4 * zeta →
      ∀ (U : TopologicalSpace.Opens (F.event T hT).terminal.carrier),
        (U : Set (F.event T hT).terminal.carrier) = N.region (-(R + 1)) (R + 1) →
        (U : Set (F.event T hT).terminal.carrier).Nonempty →
      ∀ (D : rJ F (F.event T hT).terminal T
        (N.scale⁻¹ ^ 2) (Icc left (-1 / 2)) U),
      (∀ s (hs : s ∈ Icc left (-1 / 2)) (hs' : s ∈ Ioo (-1 : ℝ) 0),
        ∀ x ∈ U, D.forward s hs x = old.cylinder.forward s hs' x) →
      (∀ s (hs : s ∈ Icc left (-1 / 2)), s ∈ Icc (-1 - 4 * zeta) (-1 + zeta) →
        ∀ x ∈ U, (F.connection (T + s / (N.scale⁻¹ ^ 2))).iQ
          (D.forward s hs x) ≤ K * (N.scale⁻¹ ^ 2)) →
      ∀ y ∈ N.carrier,
      (∀ r ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
        r + (N.dD y).2 ∈ Ioo (-R) R) →
      let k := N.connection.aF y / (N.scale⁻¹ ^ 2)
      k ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧
      MapsTo (fun u : ℝ => u / k) (Icc (-1 : ℝ) 0) (Icc (-1 - omega) 0) ∧
      dE9 old D 0 = (fun z v w => N.scale⁻¹ ^ 2 *
        oP (F.event T hT).ani N.cO z v w) ∧
      aiP epsilon (Icc (-1 : ℝ) 0)
        (fun u z v w => k * Proofs.je.awJ 1
          (N.dD y).2 (dE9 old D (u / k)) z v w) := by
  classical
  let m := Nat.floor epsilon⁻¹
  obtain ⟨lZ7, xHH, xHI, pLB, past⟩ :=
    xCn P axi dE7 hK m
  choose Cj hCj ipn using fun j => M45.gHI j
  let iw3 := 1 + ∑ j ∈ Finset.range (m + 1), Cj j
  have affv : 0 < iw3 := by
    have hs := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (m + 1)) => (hCj j).le)
    dsimp only [iw3]
    linarith only [hs]
  have xHJ (j : ℕ) (hj : j ≤ m) : Cj j ≤ iw3 := by
    have hs := Finset.single_le_sum (fun j _ => (hCj j).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    dsimp only [iw3]
    linarith only [hs]
  let ecz := max lZ7 iw3
  have xHK : 0 ≤ ecz := xHI.le.trans (le_max_left _ _)
  obtain ⟨omega, aeY, a5f, gH7, jUl, aPB, dUK, aGb,
    normalize⟩ := xzG
      hepsilon (half_pos axi) xHK pLB
  refine ⟨omega, aeY, a5f, gH7, jUl, aPB, dUK, aGb, ?_⟩
  intro F T left R hT hn i old N hdelta hR adr hleft U hU hne D hagree kq y hy sW
  let q := N.scale⁻¹ ^ 2
  let k := N.connection.aF y / q
  let B := dE9 old D
  let terminal : ℝ → abl := fun s =>
    if s = 0 then fun z v w => q * oP (F.event T hT).ani
      N.cO z v w else azP old.cylinder N.cO s
  have hterm : aiP N.epsilon (Ioc (-1 : ℝ) 0) terminal := by
    simpa only [N, (F.event T hT).bTL i, terminal, q] using old.comparison
  have pLC (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) :
      acF N.epsilon s (terminal s) := by
    rcases hterm.2 with ⟨b, hb, hbound⟩
    exact ⟨hterm.1 s hs, b, hb, hbound s hs⟩
  have xHL (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0) :
      acF N.epsilon s (azP old.cylinder N.cO s) := by
    simpa only [terminal, if_neg hs.2.ne] using pLC s ⟨hs.1, hs.2.le⟩
  have horder : m ≤ ⌊N.epsilon⁻¹⌋₊ :=
    Nat.floor_mono (inv_anti₀ N.epsilon_pos (hdelta.trans dUK))
  obtain ⟨hmem, G, yA, _hGcurv, abp⟩ :=
    past N adr horder hleft U hU hne D old.cylinder hagree xHL kq
  have iwZ {s : ℝ} (hs : s ∈ Icc (-1 - omega) (-1 : ℝ)) :
      s ∈ Icc left (-1 / 2) := by
    constructor <;> linarith only [hs.1, hs.2, hleft, gH7, axi]
  have jUx {r : ℝ} (hr : r ∈ Ioo (-R) R) :
      r ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    constructor <;> linarith only [hr.1, hr.2, adr]
  have jU : ContMDiffOn Ic (𝓡 3) ∞ N.cO (univ ×ˢ Ioo (-R) R) :=
    N.acz.mono (fun _ hp => ⟨hp.1, jUx hp.2⟩)
  have w7 : MapsTo N.cO (univ ×ˢ Ioo (-R) R) U := by
    intro z hz
    rw [hU]
    have fXK := jUx hz.2
    refine ⟨b6y N z ⟨mem_univ _, fXK⟩, ?_⟩
    rw [bPV N z ⟨mem_univ _, fXK⟩]
    constructor <;> linarith only [hz.2.1, hz.2.2]
  have aQp : B 0 = fun z v w => q * oP
      (F.event T hT).ani N.cO z v w := by
    simp only [B, dE9, show ¬(0 : ℝ) ≤ -1 by norm_num,
      if_false, if_true, N, q]
  have hsmooth : ∀ s ∈ Icc (-1 - omega) 0, ∀ (theta : aZ) (a b : Fin 3),
      ContDiffOn ℝ ∞ (fun p : V => vh (B s)
        (chartAt E₂ theta) p a b) ((chartAt E₂ theta).target ×ˢ Ioo (-R) R) := by
    intro s hs
    by_cases eVi : s ≤ -1
    · have hD := xHG (epsilon := R⁻¹) D U.isOpen
        (by simpa only [inv_inv] using jU)
        (by simpa only [inv_inv] using w7) (iwZ ⟨hs.1, eVi⟩)
      simpa only [B, dE9, if_pos eVi, akJ,
        inv_inv] using hD
    · have cva : s ∈ Ioc (-1 : ℝ) 0 := ⟨lt_of_not_ge eVi, hs.2⟩
      intro theta a b
      have h := (hterm.1 s cva theta a b).mono
        (Set.prod_mono Subset.rfl (fun _ hr => jUx hr))
      simpa only [B, dE9, if_neg eVi, terminal, N, q] using h
  have qO : ∀ s ∈ Icc (-1 - omega) 0, ∀ (theta : aZ) (r : ℝ),
      r ∈ Ioo (-R) R → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (amj (B s) theta r) (0 : E) -
          iteratedFDeriv ℝ j (apG s) (0 : E)‖ ≤
            ecz * N.epsilon + xHH * omega := by
    intro s hs theta r hr j hj
    by_cases eVi : s ≤ -1
    · let a := s + 1 - zeta
      have ha : a ∈ Icc (-zeta - omega) (-zeta) := by
        dsimp only [a]
        constructor <;> linarith only [hs.1, eVi]
      have pLD : a ∈ Icc (-(5 * zeta)) 0 := by
        constructor <;> linarith only [ha.1, ha.2, gH7, axi]
      have z8 : -1 + zeta + a = s := by dsimp only [a]; ring
      have pLE : |r| ≤ R := (abs_lt.mpr hr).le
      obtain ⟨dQ, aaV, hmap, _hOld, hbound⟩ := abp theta r pLE
      have hdomain : Metric.ball (0 : E) (1 / 2) ⊆ aL0 N r := by
        intro p hp
        have hp' : ‖p‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hp
        have hh : |ahr p| ≤ ‖p‖ := by
          change |p 2| ≤ ‖p‖
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p (2 : Fin 3)
        apply abs_lt.mp
        exact (abs_add_le _ _).trans_lt (by linarith only [hh, hp', pLE, adr])
      have heq : (G.metric a).c7 dQ =ᶠ[𝓝 (0 : E)]
          amj (B s) theta r := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with p hp
        have h := xFl N U D (-1 + zeta + a)
          (hmem pLD) (G.metric a) (fun x => (yA a pLD x).1)
          theta r dQ aaV hmap hdomain hp
        simpa only [z8, B, dE9, if_pos eVi] using h
      have h := hbound a5f.le gH7 a ha j hj
      rw [(heq.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds] at h
      simp only [z8] at h
      exact h.trans (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) N.epsilon_pos.le) le_rfl)
    · have cva : s ∈ Ioc (-1 : ℝ) 0 := ⟨lt_of_not_ge eVi, hs.2⟩
      have lZ : acF N.epsilon s (B s) := by
        simpa only [B, dE9, if_neg eVi, terminal, N, q] using
          pLC s cva
      have hbound := ipn j N.epsilon_pos ⟨cva.1.le, cva.2⟩ lZ
        (hj.trans horder) (theta, r) (jUx hr)
      have hzero : (0 : E₂) ∈ (chartAt E₂ theta).target := by
        rw [bfL]
        trivial
      have hB : ContDiffAt ℝ ∞ (amj (B s) theta r) (0 : E) := by
        apply fTd
        intro a b
        exact (hsmooth s hs theta a b).contDiffAt
          (((chartAt E₂ theta).open_target.prod isOpen_Ioo).mem_nhds ⟨hzero, hr⟩)
      rw [fun_iteratedFDeriv_sub_apply (hB.of_le (by exact_mod_cast le_top))
        ((b2f s).contDiffAt.of_le
          (by exact_mod_cast le_top))] at hbound
      apply hbound.trans
      have xHM : Cj j ≤ ecz := (xHJ j hj).trans (le_max_right _ _)
      exact (mul_le_mul_of_nonneg_right xHM N.epsilon_pos.le).trans
        (le_add_of_nonneg_right (mul_nonneg pLB a5f.le))
  have hq : 0 < q := sq_pos_of_pos (inv_pos.mpr N.iO)
  have hk : |k - 1| ≤ (16 / 5 : ℝ) * N.epsilon := by
    have h := Proofs.je.jTH N
      (hdelta.trans aGb) (F.event T hT).ani N.connection hq
      (u := 0) le_rfl N.aj0.close y hy
    simpa only [k, sub_zero, div_one] using h
  have fXN : k ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    have he := hdelta.trans aGb
    constructor <;> linarith only [(abs_le.mp hk).1, (abs_le.mp hk).2, he]
  obtain ⟨_hkPos, lB, acg⟩ := normalize N.epsilon_pos hdelta hk sW B hsmooth qO
  exact ⟨fXN, lB, aQp, acg⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open M36 rH M45 Proofs.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {C : l5.{u}}
  {g : RiemannianMetric 3 C.carrier} (N : d9 g)
  {origin scale : ℝ} {I : Set ℝ}
  (e : rJ F C origin scale I N.carrier)
theorem lYC (s : ℝ) (hs : s ∈ I)
    (q : aZ) {c : ℝ} (hc : c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∃ (g1 : RiemannianMetric 3 E) (D1 : aO g1) (W : Set E),
      IsOpen W ∧ lN.wP.symm (0, c) ∈ W ∧
      (∀ y ∈ W, ∀ i j : Fin 3,
        g1.inner y (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j) =
        vh (azP e N.cO s)
          (chartAt E2 q) (lN.wP y) i j) ∧
      D1.aF (lN.wP.symm (0, c)) =
        (F.connection (origin + s / scale)).aF
          (e.forward s hs (N.cO (q, c))) / scale := by
  let p := lN.wP.symm ((0, c) : n6)
  let V := aL0 N 0
  let f := e.forward s hs ∘ aku N q 0
  let chart := aWD e N.rO s hs
  have hV : IsOpen V := bjo N 0
  have hp : p ∈ V := by
    change (lN.wP p).2 + 0 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply, add_zero] using hc
  have hmem (y : E) (hy : y ∈ V) : aku N q 0 y ∈ N.carrier :=
    chI N q 0 hy
  have baO (y : E) (hy : y ∈ V) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (aku N q 0) y :=
    a9g N q 0 hy
  have yI (y : E) (hy : y ∈ V) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e.forward s hs) (aku N q 0 y) :=
    (e.aa6 s hs).contMDiffAt (N.rO.mem_nhds (hmem y hy))
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f V := fun y hy =>
    ((yI y hy).comp y (baO y hy)).contMDiffWithinAt
  have hchain (y : E) (hy : y ∈ V) :
      mfderiv (𝓡 3) (𝓡 3) f y =
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) (aku N q 0 y)).comp
          (mfderiv (𝓡 3) (𝓡 3) (aku N q 0) y) :=
    mfderiv_comp y ((yI y hy).mdifferentiableAt (by simp))
      ((baO y hy).mdifferentiableAt (by simp))
  have hinj (y : E) (hy : y ∈ V) :
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y) := by
    have hi : (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs)
        (aku N q 0 y)).IsInvertible :=
      ⟨(chart.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (hmem y hy)).mfderivToContinuousLinearEquiv
        (by simp), rfl⟩
    rw [hchain y hy]
    exact hi.injective.comp (chv N q 0 hy).injective
  let gQ := aEY (F.metric (origin + s / scale)) scale e.iO
  obtain ⟨g1, D1, W, hW, hpW, hWV, d7⟩ :=
    gQ.eT0 f hV hp hf hinj
  have fmV (y : E) (hy : y ∈ W) (v w : Qc (𝓡 3) y) :
      g1.inner y v w = scale * (F.metric (origin + s / scale)).inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w) :=
    congrArg (fun B => B v w) (d7 y hy)
  refine ⟨g1, D1, W, hW, hpW, ?_, ?_⟩
  · intro y hy i j
    have hcoeff : g1.inner y (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
        vh (azP e N.cO s)
          (chartAt E2 q) (aqK y + (0, 0)) i j := by
      have jU : aqK y + (0, 0) =
          (aDs y, ahr y + 0) := by
        apply Prod.ext
        · exact add_zero _
        · rfl
      rw [jU, fmV y hy]
      have hd (k : Fin 3) : mfderiv (𝓡 3) (𝓡 3) f y
          (EuclideanSpace.basisFun (Fin 3) ℝ k) =
          mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) (aku N q 0 y)
            (mfderiv (𝓡 3) (𝓡 3) (aku N q 0) y
              (EuclideanSpace.basisFun (Fin 3) ℝ k)) :=
        congrArg (fun A => A (EuclideanSpace.basisFun (Fin 3) ℝ k)) (hchain y (hWV hy))
      rw [hd i, hd j]
      simp only [dpN N q 0 (hWV hy)]
      have hP (k : Fin 3) :
          aDs (EuclideanSpace.basisFun (Fin 3) ℝ k) =
            (oK k).1 :=
        congrArg Prod.fst (b1T k)
      simp only [vh, azP, dif_pos hs,
        rJ.abL, bXy, hP]
      rfl
    simp only [aqK, show ((0 : E2), (0 : ℝ)) = 0 from rfl,
      add_zero] at hcoeff
    convert! hcoeff using 1
  · have hscalar := D1.dEn
      (F.connection (origin + s / scale)) e.iO hW (hf.mono hWV) fmV hpW
    have hpoint : aku N q 0 p = N.cO (q, c) := by
      have lC : aw9 q 0 p = (q, c) := by
        change ((chartAt E2 q).symm (lN.wP p).1,
          (lN.wP p).2 + 0) = (q, c)
        dsimp only [p]
        rw [ContinuousLinearEquiv.apply_symm_apply, add_zero]
        apply Prod.ext
        · rw [← aVm q]
          exact (chartAt E2 q).left_inv (mem_chart_source E2 q)
        · rfl
      exact congrArg N.cO lC
    change D1.aF p = _
    simpa only [f, Function.comp_apply, hpoint] using hscalar
theorem pK4 (cQ : N.epsilon ≤ 1 / 200)
    (s : ℝ) (hs : s ∈ I) (hs0 : s ≤ 0)
    (lZ : acF N.epsilon s (azP e N.cO s))
    {x : C.carrier} (hx : x ∈ N.carrier) :
    |(F.connection (origin + s / scale)).aF (e.forward s hs x) / scale -
        1 / (1 - s)| ≤ (16 / 5 : ℝ) * N.epsilon := by
  let z := N.dD x
  have hz := (N.aa3 x hx).2
  obtain ⟨g1, D1, W, hW, hpW, hcoeff, hscalar⟩ :=
    lYC N e s hs z.1 hz
  let D0 := D1.dkL (lN.ayN s (by linarith))
  have h := lXC N.epsilon_pos cQ hs0 _ lZ
    g1 D1 D0 z.1 hW hcoeff z.2 hz hpW
  rw [hscalar] at h
  have hpoint : N.cO (z.1, z.2) = x := bk7 N hx
  rwa [hpoint] at h
theorem xAJ
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (i : Fin (F.event T hT).w6) (old : bPS F T hT i)
    (cQ : F.parameters.delta T ≤ 1 / 200) (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0)
    {x : (F.event T hT).terminal.carrier} (hx : x ∈ ((F.event T hT).vP i).b9.carrier) :
    |(F.connection (T + s / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2))).aF
        (old.cylinder.forward s hs x) / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) -
      1 / (1 - s)| ≤ (16 / 5 : ℝ) * F.parameters.delta T := by
  have lZ := old.comparison.fVC (show s ∈ Ioc (-1 : ℝ) 0 from ⟨hs.1, hs.2.le⟩)
  rw [if_neg hs.2.ne] at lZ
  have hdelta := (F.event T hT).bTL i
  have h := pK4 ((F.event T hT).vP i).b9
    old.cylinder (hdelta.trans_le cQ) s hs hs.2.le (hdelta.symm ▸ lZ) hx
  simpa only [hdelta] using h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xwc
    (P : alX.{u}) {g0 : k5}
    (standard : agj g0) {epsilon c : ℝ}
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200) (hc : 0 < c) :
    ∃ azj aIQ : ℝ,
      1 / 2 < azj ∧ azj < aIQ ∧ aIQ < 1 ∧
      ∀ R : ℝ, ∃ A adu aeY : ℝ, R < A ∧
      g0.s9.radius + 5 < A ∧ 0 < adu ∧ adu ≤ 1 / 2 ∧ 0 < aeY ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ (O dqC : adG F), HEq O.anT standard.flow →
        ai7 F →
      ∀ {constants : agd} (setup : a76 constants)
        {start nO aKn : ℝ},
        cbR setup F dqC start nO aKn → aKn ≤ aeY →
        O.H ∈ abg dqC ∩ Ici start →
      ∀ (N : bfY F O.H epsilon)
        (U : TopologicalSpace.Opens (F.slice O.H).carrier),
        (U : Set (F.slice O.H).carrier) = N.b9.carrier →
      ∀ E : rJ F (F.slice O.H) O.H 1
          (Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) U,
        (∀ hs x, x ∈ U → HEq (E.forward 0 hs x) x) →
        (∀ s (hs : s ∈ Ioc (-1 : ℝ) 0)
          (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Icc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0),
          ∀ x ∈ U,
            HEq (E.forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x) (N.cylinder.forward s hs x)) →
        let a := -(N.b9.scale⁻¹ ^ 2)⁻¹
        let ha : a ∈ Icc a 0 :=
          ⟨le_rfl, neg_nonpos.mpr (inv_pos.mpr N.cylinder.iO).le⟩
        let t := O.H + a / 1
        let d := (O.H - t) / (F.parameters.h t) ^ 2
        ∀ (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
        ∀ (i : Fin (F.event t hT).w6) (contact : U),
          E.forward a ha contact.val ∈ ((F.event t hT).caps i).carrier →
          (F.parameters.h t) ^ 2 ≤ 1 →
        ∀ eta : ℝ, 0 < eta → eta ≤ adu →
          (∀ (J : Set ℝ) (V : Set (F.slice t).carrier)
            (f : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J V)
            (initial : asT F t hT i A),
            atT F O.anT A eta f initial.chart →
            ∀ (s : ℝ) (hs : s ∈ J), s ≤ aIQ →
            ∀ z ∈ F.n5.metric.ball 0 A,
              c / (2 * (1 - s) * (F.parameters.h t) ^ 2) ≤
                (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
                  (f.forward s hs (initial.chart z))) →
          bJn F O t hT i A eta aIQ →
          0 < d ∧ d < azj ∧
            ∃ closed : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2)
                (Icc 0 d)
                ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)),
              ∃ initial : asT F t hT i A,
                atT F O.anT A eta closed initial.chart ∧
                (∀ hs z, z ∈ (F.metric t).ball ((F.event t hT).caps i).tip
                  (A * F.parameters.h t) → HEq (closed.forward 0 hs z) z) ∧
                (∀ x ∈ U, E.forward a ha x ∈
                  (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)) ∧
                ∀ htop x, x ∈ U → HEq (closed.forward d htop (E.forward a ha x)) x := by
  obtain ⟨azj, aIQ, ht1, bA2, ht2, aoM⟩ := xwI P hc
  obtain ⟨A0, hA0, w7⟩ :=
    xwJ P g0 hepsilon cQ hc
  refine ⟨azj, aIQ, ht1, bA2, ht2, ?_⟩
  intro R
  let P44 : aqZ.{u} := ⟨P.m04, P.m13.a4h⟩
  obtain ⟨A, adu, aeY, _hApos, d55, aqQ, a5R, aPB, iv1⟩ :=
    PoincareMT.je.lXT P44 standard
      (by linarith only [ht1]) (bA2.trans ht2) (max A0 R)
  have bna : A0 < A := (le_max_left _ _).trans_lt d55
  have hRA : R < A := (le_max_right _ _).trans_lt d55
  have hA : g0.s9.radius + 5 < A := hA0.trans bna
  refine ⟨A, adu, aeY, hRA, hA,
    aqQ, a5R, aPB, ?_⟩
  intro F z5 O dqC oq ab5 constants setup start nO aKn
    aSb hdelta htime N U hU E agZ hagree
  dsimp only
  intro hT hn i contact kS ju eta jh auU hbound aSc
  let Q := N.b9.scale⁻¹ ^ 2
  let a := -Q⁻¹
  have hQ : 0 < Q := N.cylinder.iO
  have cJU : a < (0 : ℝ) := neg_neg_of_pos (inv_pos.mpr hQ)
  have ha : a ∈ Icc a 0 := ⟨le_rfl, cJU.le⟩
  let t := O.H + a / 1
  let h := F.parameters.h t
  let d := (O.H - t) / h ^ 2
  let V := E.forward a ha '' (U : Set (F.slice O.H).carrier)
  let W := (F.metric t).ball ((F.event t hT).caps i).tip (A * h)
  have hh : 0 < h :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have htH : t < O.H := by
    dsimp only [t]
    simpa only [div_one] using add_lt_of_neg_right O.H cJU
  have czu : F.n5.s9.radius + 5 < A := z5.symm ▸ hA
  have hfloor := wI.fm5 O hT i
    (by linarith only [ht1, bA2]) czu htH hbound aSc
    (E.forward a ha contact.val) kS
  have dE3 (x : (F.slice O.H).carrier) (hx : x ∈ U) : E.forward a ha x ∈ W := by
    have hcap := w7 z5 N U hU E agZ hagree hT i contact kS hfloor ⟨x, hx⟩
    change (F.metric t).edist ((F.event t hT).caps i).tip (E.forward a ha x) <
      ENNReal.ofReal (A0 * h) at hcap
    change (F.metric t).edist ((F.event t hT).caps i).tip (E.forward a ha x) <
      ENNReal.ofReal (A * h)
    exact hcap.trans_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right bna.le hh.le))
  have lXU := (aoM O N cQ U hU E agZ hagree hT i contact kS
    A eta czu hbound aSc).1
  have uj : O.H - t = Q⁻¹ := by dsimp only [t, a]; ring
  have cyy : d < azj := by
    dsimp only [d]
    rw [uj]
    exact (div_lt_iff₀ (sq_pos_of_pos hh)).mpr lXU
  obtain ⟨hd, f, cJV, iv2⟩ :=
    pHR E U.isOpen cJU h hh agZ
  have hyV : E.forward a ha contact.val ∈ V := mem_image_of_mem _ contact.property
  obtain ⟨e, initial, comparison, fm6⟩ := lXN
    O hT i czu V f cJV (E.forward a ha contact.val) hyV kS
      (cyy.trans bA2) aSc
  have lB : t + d / (h⁻¹ ^ 2) = O.H := by
    rw [dTP]
    dsimp only [d]
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hh).ne']
    ring
  obtain ⟨closed, hclosed, fm7, _old, _contact⟩ := iv1
    F z5 O.anT oq ab5 dqC setup aSb hdelta t hT hn i d
      hd cyy.le W V e f initial eta jh auU comparison ju
      (lB.symm ▸ htime) fm6 cJV (E.forward a ha contact.val)
      (dE3 contact.val contact.property) hyV
  refine ⟨hd, cyy, closed, initial, hclosed, fm7, dE3, ?_⟩
  intro htop x hx
  have hxW := dE3 x hx
  have hxV : E.forward a ha x ∈ V := mem_image_of_mem _ hx
  have heq : closed.forward d htop (E.forward a ha x) =
      f.forward d htop (E.forward a ha x) := by
    apply rH.ebb closed f hd.le Subset.rfl Subset.rfl
      (E.forward a ha x) hxW hxV
    exact eq_of_heq ((fm7 _ _ hxW).trans (cJV _ _ hxV).symm)
  exact (heq_of_eq heq).trans (iv2 htop x hx)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xwp {R Q epsilon : ℝ}
    (hQ : 0 < Q) (cQ : epsilon ≤ 1 / 200)
    (yJ : |R / Q - 1 / 2| ≤ (16 / 5 : ℝ) * epsilon) :
    (121 / 250 : ℝ) * Q ≤ R ∧ R ≤ (129 / 250 : ℝ) * Q := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp yJ
  have jG : (121 / 250 : ℝ) ≤ R / Q := by linarith only [hlo, cQ]
  have j4 : R / Q ≤ (129 / 250 : ℝ) := by linarith only [hhi, cQ]
  exact ⟨(le_div_iff₀ hQ).mp jG, (div_le_iff₀ hQ).mp j4⟩
theorem xxg (hC : kD.{u})
    {M : Type u} [Qb M] [Qd E M] [Qf (𝓡 3) ∞ M]
    {J : Set ℝ} (G : bY 3 M J) (T : ℝ) (N : d9 (G.metric T))
    (cQ : N.epsilon ≤ 1 / 200) {Q : ℝ} (hQ : 0 < Q)
    (lB : ∀ s ∈ Icc (-1 : ℝ) 0, T + s / Q ∈ J)
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun s z v w => Q * oP
        (G.metric (T + s / Q)) N.cO z v w))
    (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) (x : M) (hx : x ∈ N.carrier) :
    |(G.connection (T + s / Q)).aF x / Q - 1 / (1 - s)| ≤
      (16 / 5 : ℝ) * N.epsilon := by
  have hstrict (v : ℝ) (hv : v ∈ Ioc (-1 : ℝ) 0) :
      |(G.connection (T + v / Q)).aF x / Q - 1 / (1 - v)| ≤
        (16 / 5 : ℝ) * N.epsilon :=
    jTH N cQ (G.metric (T + v / Q))
      (G.connection (T + v / Q)) hQ hv.2 (acg.fVC hv) x hx
  have hmap : Continuous (fun v : ℝ => (T + v / Q, x)) := by fun_prop
  have hscalar : ContinuousOn
      (fun v : ℝ => (G.connection (T + v / Q)).aF x / Q)
      (Icc (-1 : ℝ) 0) :=
    ((hC.azp 3 M J G).continuousOn.comp hmap.continuousOn
      (fun v hv => ⟨lB v hv, mem_univ x⟩)).div_const Q
  have oq : ContinuousOn (fun v : ℝ => 1 / (1 - v)) (Icc (-1 : ℝ) 0) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun v hv => by linarith only [hv.2])
  have hclosure : closure (Ioc (-1 : ℝ) 0) = Icc (-1 : ℝ) 0 :=
    closure_Ioc (by norm_num)
  exact le_on_closure hstrict (hclosure.symm ▸ (hscalar.sub oq).abs)
    continuousOn_const (hclosure.symm ▸ hs)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open M04 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qd E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qf (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem pOC
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    {K : Set G.limit.rS.carrier} (hK : IsCompact K)
    {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ k in atTop,
      let f := bll G F R k
      let g := M13.ado
        ((F (G.subsequence k)).metric
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
      let D := M13.aol
        ((F (G.subsequence k)).connection
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
      K ⊆ G.exhaustion.space k ∧ ∀ x ∈ K,
        ‖(D.aF (f x), aje g D (f x),
            D.laplacian D.aF (f x) + 2 * D.z6 (f x)) -
          ((G.limit.flow.connection 0).aF x,
            aje (G.limit.flow.metric 0) (G.limit.flow.connection 0) x,
            (G.limit.flow.connection 0).laplacian
                (G.limit.flow.connection 0).aF x +
              2 * (G.limit.flow.connection 0).z6 x)‖ ≤ eta := by
  classical
  choose W hW hbound using xQy G P F R jh
  obtain ⟨S, _hS, hcover⟩ := hK.elim_nhds_subcover W (fun x _ => hW x)
  have htail := S.eventually_all.mpr (fun x _ => hbound x)
  obtain ⟨j, hj⟩ := G.aoZ hK
  filter_upwards [htail, eventually_ge_atTop j] with k hk hjk
  dsimp only
  refine ⟨hj.trans (G.exhaustion.avu hjk), ?_⟩
  intro x hx
  obtain ⟨q, hq, hxq⟩ : ∃ q ∈ S, x ∈ W q := by
    simpa only [mem_iUnion, exists_prop] using hcover hx
  exact hk q hq x hxq
end PoincareMT.je
end
