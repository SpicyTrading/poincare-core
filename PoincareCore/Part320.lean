/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.Clopen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Normed.Operator.NNNorm
import PoincareCore.Part311
import PoincareCore.Part312
import PoincareCore.Part313
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => IsManifold
local notation:max "Qg" => MeasurableSpace
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => NormedSpace
local notation:max "Qj" => ContDiffAt
local notation:max "Qk" => BorelSpace
local notation:max "Ql" => IsCompact
local notation:max "Qm" => IsContinuousRiemannianBundle
local notation:max "Qn" => ContDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qg M] [Qk M] [T3Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem oTj
    (K : axp g) (D : aO g)
    (hD : ∀ N ∈ K.vP, N.connection = D)
    (hfinite : g.e6 univ ≠ ⊤) {B : ℝ} (hB : 0 < B) :
    ∃ C : Set M, Ql C ∧ {x | x ∈ K.X ∧ D.aF x ≤ B} ⊆ C := by
  classical
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin 3))
      (Qd (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let S : Set M := {x | x ∈ K.X ∧ D.aF x ≤ B}
  let δ := B ^ (-1 / 2 : ℝ) / 16
  let v := dnP * δ ^ 3
  have hδ : 0 < δ := div_pos (Real.rpow_pos_of_pos hB _) (by norm_num)
  have hv : 0 < v := mul_pos loE (pow_pos hδ 3)
  have hball (q : M) (s : ℝ) : Metric.eball q (ENNReal.ofReal s) = g.ball q s := by
    ext y
    change g.edist y q < ENNReal.ofReal s ↔ g.edist q y < ENNReal.ofReal s
    rw [show g.edist y q = g.edist q y from Manifold.riemannianEDist_comm]
  have hlocal (x : M) (hx : x ∈ S) :
      ENNReal.ofReal v ≤ g.e6 (g.ball x δ) ∧
        Ql (closure (g.ball x (2 * δ))) := by
    obtain ⟨N, hN, hcenter⟩ := K.bCK x hx.1
    have cQ : N.epsilon ≤ (1 / 200 : ℝ) := by
      rw [K.aR8 N hN]
      exact K.aBZ.trans K.ca8
    have hR : 0 < D.aF x := by
      simpa only [hD N hN, hcenter] using N.aiy
    have jg : B ^ (-1 / 2 : ℝ) ≤ N.scale := by
      rw [N.aye, hD N hN, hcenter]
      exact Real.rpow_le_rpow_of_nonpos hR hx.2 (by norm_num)
    have vhG : δ ≤ N.scale / 8 := by dsimp only [δ]; linarith [N.iO]
    have htwo : 2 * δ ≤ N.scale / 8 := by dsimp only [δ]; linarith
    have hinv : 1 ≤ N.epsilon⁻¹ := (one_le_inv₀ N.epsilon_pos).mpr (by
      linarith [N.aiJ])
    have aao : 2 * δ ≤ N.scale * N.epsilon⁻¹ / 8 := by
      nlinarith [mul_le_mul_of_nonneg_left hinv N.iO.le]
    constructor
    · simpa only [hcenter] using vhx N cQ hδ vhG
    · have hc := (N.gyr N.aay).1
      rw [hcenter] at hc
      apply hc.of_isClosed_subset isClosed_closure
      apply closure_mono
      intro y hy
      exact hy.trans_le (ENNReal.ofReal_le_ofReal aao)
  obtain ⟨F, hFS, _hcard, _hsep, hcover⟩ :=
    Poincare.jno S
      (ENNReal.ofReal_pos.mpr (show 0 < 2 * δ by positivity))
      ⌈(g.e6 univ).toReal / v⌉₊ (by
        intro F hFS hsep
        have hbound := Poincare.MeasureTheory.lly
          g.e6 F (r := ENNReal.ofReal δ) (U := univ) hv hfinite
          (by
            intro x hx y hy hxy
            rw [← ENNReal.ofReal_add hδ.le hδ.le,
              show δ + δ = 2 * δ by ring]
            exact hsep hx hy hxy)
          (fun _ _ => subset_univ _) (by
            intro x hx
            rw [hball]
            exact (hlocal x (hFS hx)).1)
        exact_mod_cast hbound.trans (Nat.le_ceil ((g.e6 univ).toReal / v)))
  refine ⟨⋃ x ∈ F, closure (g.ball x (2 * δ)),
    F.finite_toSet.isCompact_biUnion (fun x hx => (hlocal x (hFS hx)).2), ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hcover x hx
  apply mem_iUnion₂.mpr
  refine ⟨y, hy, subset_closure ?_⟩
  change g.edist y x < ENNReal.ofReal (2 * δ)
  change g.edist x y < ENNReal.ofReal (2 * δ) at hxy
  simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using hxy
theorem vhH
    (K : axp g) (D : aO g)
    (hD : ∀ N ∈ K.vP, N.connection = D)
    (hfinite : g.e6 univ ≠ ⊤) (hcompact : ¬ Ql (closure K.X))
    (B : ℝ) : ∃ x ∈ K.X, B < D.aF x := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  by_contra! hbound
  obtain ⟨C, hC, hsub⟩ := oTj K D hD hfinite
    (show 0 < max B 1 from lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  apply hcompact
  apply hC.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hC.isClosed
  intro x hx
  exact hsub ⟨hx, (hbound x hx).trans (le_max_left _ _)⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qg M] [Qk M]
  [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
private theorem vuC
    (N : d9 g) {p x : M} {a : ℝ}
    (hp : p ∈ N.carrier) (ha : 0 ≤ a) (haL : a < N.epsilon⁻¹)
    (mJ : |(N.dD p).2| ≤ a) (hx : x ∉ N.carrier) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) *
      (N.epsilon⁻¹ - a)) ≤ g.edist p x := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have xg : 0 ≤ N.scale * Real.sqrt (1 - N.epsilon) :=
    mul_nonneg N.iO.le (Real.sqrt_nonneg _)
  have hbound (s : ℝ) (hs : s ∈ Ioo a N.epsilon⁻¹) :
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * (s - a)) ≤
        g.edist p x := by
    by_contra h
    have hdist : Manifold.riemannianEDist (𝓡 3) p x <
        ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * (s - a)) :=
      lt_of_not_ge h
    obtain ⟨γ, hγ0, hγ1, hγ, uj⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt hdist
    have hleft : -N.epsilon⁻¹ < -s := neg_lt_neg hs.2
    have hstart : γ 0 ∈ N.region (-s) s := by
      rw [hγ0]
      exact ⟨hp, by linarith [(abs_le.mp mJ).1, hs.1],
        by linarith [(abs_le.mp mJ).2, hs.1]⟩
    have hout : γ 1 ∉ N.cO '' (univ ×ˢ Icc (-s) s) := by
      rw [hγ1]
      exact fun hmem => hx ((N.bPx hleft hs.2).mp hmem).1
    obtain ⟨t, ht, o7, fq, -⟩ :=
      N.dCd
        (show (0 : ℝ) ≤ 1 by norm_num) hleft hs.2
        hγ.continuousOn hstart hout
    have hvalue : s - a ≤ |(N.dD (γ t)).2 -
        (N.dD (γ 0)).2| := by
      rw [hγ0]
      have hb : |(N.dD (γ t)).2| = s := by
        rcases fq with hneg | hpos
        · rw [hneg, abs_neg, abs_of_nonneg (ha.trans hs.1.le)]
        · rw [hpos, abs_of_nonneg (ha.trans hs.1.le)]
      have adp := abs_sub_abs_le_abs_sub
        (N.dD (γ t)).2 (N.dD p).2
      rw [hb] at adp
      linarith
    have hax := (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hvalue xg)).trans
      (N.ifQ ht.1.le
        (hγ.mono (Icc_subset_Icc le_rfl ht.2)) o7)
    have hmono : g.pathELength γ 0 t ≤ g.pathELength γ 0 1 :=
      Manifold.pathELength_mono le_rfl ht.2
    exact (not_lt_of_ge (hax.trans hmono)) uj
  have hclosed : IsClosed {s : ℝ |
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * (s - a)) ≤
        g.edist p x} :=
    isClosed_le (ENNReal.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.sub continuous_const))) continuous_const
  have hclosure := hclosed.closure_subset_iff.mpr (show Ioo a N.epsilon⁻¹ ⊆
      {s : ℝ | ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * (s - a)) ≤
        g.edist p x} from hbound)
  rw [closure_Ioo haL.ne] at hclosure
  exact hclosure ⟨haL.le, le_rfl⟩
theorem vqb (N : d9 g) {x y : M}
    (hx : x ∈ N.carrier) {r : ℝ} (_hr : 0 < r)
    (hrA : r < N.epsilon⁻¹ - |(N.dD x).2|)
    (hxy : g.edist x y <
      ENNReal.ofReal ((N.scale * Real.sqrt (1 - N.epsilon)) * r)) :
    y ∈ N.carrier := by
  by_contra hy
  have jU := (N.aa3 x hx).2
  have ju : |(N.dD x).2| < N.epsilon⁻¹ := by
    rw [abs_lt]
    constructor <;> linarith [jU.1, jU.2]
  have jG := vuC N
    hx (abs_nonneg _) ju (le_rfl) hy
  have xg : 0 < N.scale * Real.sqrt (1 - N.epsilon) := by
    exact mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
  have hmul : (N.scale * Real.sqrt (1 - N.epsilon)) * r <
      (N.scale * Real.sqrt (1 - N.epsilon)) *
        (N.epsilon⁻¹ - |(N.dD x).2|) := by
    exact mul_lt_mul_of_pos_left hrA xg
  have hreal : ENNReal.ofReal ((N.scale * Real.sqrt (1 - N.epsilon)) * r) <
      ENNReal.ofReal ((N.scale * Real.sqrt (1 - N.epsilon)) *
        (N.epsilon⁻¹ - |(N.dD x).2|)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hmul
  exact (not_lt_of_ge hreal.le) (jG.trans_lt hxy)
omit [Qg M] [Qk M] [T2Space M] [T3Space M] in
private theorem vuD (g : RiemannianMetric 3 M)
    (U : Set M) (x y : M) : g.edist x y ≤ adk g U x y := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply le_sInf
  rintro L ⟨γ, hγ, h0, h1, _, rfl⟩
  exact Manifold.riemannianEDist_le_pathELength hγ h0 h1 zero_le_one
theorem oVG (N : d9 g)
    (hε : N.epsilon ≤ 1 / 1000) {x : M} (hx : x ∈ N.carrier)
    {A : ℝ}
    (d8r : (N.dD x).2 ≤ A)
    {p : M} (hp : p ∈ closure (N.region ((255 : ℝ) * A / 256) A))
    :
    g.edist x p ≤ ENNReal.ofReal
      ((1.0005 : ℝ) * N.scale *
        (A - (N.dD x).2 + A / 256 + 7.1)) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin 3))
      (Qd (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  have hpoint (y : M) (hy : y ∈ N.region ((255 : ℝ) * A / 256) A) :
      g.edist x y ≤ ENNReal.ofReal
        ((1.0005 : ℝ) * N.scale *
          (A - (N.dD x).2 + A / 256 + 7.1)) := by
    have vuE : y ∈ N.carrier := hy.1
    have hax := N.cma hx vuE
    have hed := (vuD g N.carrier x y).trans hax
    have bL5 : (N.dD y).2 < A := hy.2.2
    have vuF : (255 : ℝ) * A / 256 <
        (N.dD y).2 := hy.2.1
    have hdiff : |(N.dD y).2 -
        (N.dD x).2| ≤
        A - (N.dD x).2 + A / 256 := by
      by_cases hxy : (N.dD x).2 ≤
          (N.dD y).2
      · rw [abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_neg (by linarith [hxy])]
        have o8 : (N.dD x).2 -
            (N.dD y).2 ≤ A / 256 := by
          linarith [vuF, d8r]
        linarith [o8, d8r]
    have yT : Real.sqrt (1 + N.epsilon) ≤ (1.0005 : ℝ) := by
      have hs := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by
        linarith [N.epsilon_pos])
      nlinarith [Real.sqrt_nonneg (1 + N.epsilon)]
    have hconst : Real.sqrt 2 * (Real.pi + 1) ≤ (7.1 : ℝ) := by
      have hs2 : Real.sqrt 2 ≤ (1.415 : ℝ) := by
        have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
        have hs22 : (Real.sqrt 2) ^ 2 = 2 := by norm_num
        nlinarith
      have hpi : Real.pi + 1 ≤ (5 : ℝ) := by
        nlinarith [Real.pi_le_four]
      have hnonneg : 0 ≤ Real.pi + 1 := by
        nlinarith [Real.pi_pos]
      nlinarith [mul_le_mul hs2 hpi hnonneg (by norm_num : (0 : ℝ) ≤ 1.415)]
    have hinner : |(N.dD y).2 -
          (N.dD x).2| + Real.sqrt 2 * (Real.pi + 1) ≤
        A - (N.dD x).2 + A / 256 + 7.1 := by
      linarith [hdiff, hconst]
    have hnonneg : 0 ≤ |(N.dD y).2 -
          (N.dD x).2| + Real.sqrt 2 * (Real.pi + 1) := by
      positivity
    have jg := mul_le_mul_of_nonneg_left hinner N.iO.le
    have hroot := mul_le_mul_of_nonneg_right yT hnonneg
    have xg : N.scale * Real.sqrt (1 + N.epsilon) *
          (|(N.dD y).2 - (N.dD x).2| +
            Real.sqrt 2 * (Real.pi + 1)) ≤
        (1.0005 : ℝ) * N.scale *
          (A - (N.dD x).2 + A / 256 + 7.1) := by
      calc
        N.scale * Real.sqrt (1 + N.epsilon) *
            (|(N.dD y).2 - (N.dD x).2| +
              Real.sqrt 2 * (Real.pi + 1)) ≤
            N.scale * ((1.0005 : ℝ) *
              (|(N.dD y).2 - (N.dD x).2| +
                Real.sqrt 2 * (Real.pi + 1))) := by
          simpa only [mul_assoc] using
            (mul_le_mul_of_nonneg_left hroot N.iO.le)
        _ ≤ N.scale * ((1.0005 : ℝ) *
            (A - (N.dD x).2 + A / 256 + 7.1)) := by
          have bvy := mul_le_mul_of_nonneg_left jg
            (by norm_num : (0 : ℝ) ≤ 1.0005)
          calc
            N.scale * ((1.0005 : ℝ) *
                (|(N.dD y).2 - (N.dD x).2| +
                  Real.sqrt 2 * (Real.pi + 1))) =
                (1.0005 : ℝ) * (N.scale *
                  (|(N.dD y).2 - (N.dD x).2| +
                    Real.sqrt 2 * (Real.pi + 1))) := by ring
            _ ≤ (1.0005 : ℝ) * (N.scale *
                (A - (N.dD x).2 + A / 256 + 7.1)) := bvy
            _ = N.scale * ((1.0005 : ℝ) *
                (A - (N.dD x).2 + A / 256 + 7.1)) := by ring
        _ = (1.0005 : ℝ) * N.scale *
            (A - (N.dD x).2 + A / 256 + 7.1) := by ring
    exact hed.trans (ENNReal.ofReal_le_ofReal xg)
  exact closure_minimal hpoint
    (isClosed_le (continuous_const.edist continuous_id) continuous_const) hp
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
variable {X : Type*} [Qb X]
private theorem vtN
    (bhr a4p bhs : X ≃ₜ (aZ × Ioo (0 : ℝ) 1))
    (jEn : ∀ x, amS a4p x = 0 → amS bhr x < 0)
    (c1j : ∀ x, amS bhs x = 0 → amS bhr x < 0)
    (hCH : ∀ x, amS a4p x = 0 → amS bhs x ≠ 0)
    (nW : ∃ x, amS bhr x < 0 ∧
      amS a4p x < 0 ∧ amS bhs x < 0)
    (tW : ∃ x, 0 < amS bhr x ∧
      0 < amS a4p x ∧ 0 < amS bhs x)
    {b q z p : X} (hb : amS bhr b = 0)
    (hq : amS a4p q = 0) (hz : amS bhs z = 0)
    {K P : Set X} (hK : IsPreconnected K) (hbK : b ∈ K) (hqK : q ∈ K)
    (cQK : ∀ x ∈ K, amS bhs x ≠ 0)
    (hP : IsPreconnected P) (hzP : z ∈ P) (hpP : p ∈ P)
    (ifN : ∀ x ∈ P, amS a4p x ≠ 0) :
    0 < amS a4p b ∧ amS a4p p < 0 := by
  obtain ⟨l, hlS, hlC, hlH⟩ := nW
  obtain ⟨r, hrS, hrC, hrH⟩ := tW
  have hSC : ∀ x, amS bhr x = 0 →
      amS a4p x ≠ 0 := by
    intro x hxS hxC
    have h := jEn x hxC
    rw [hxS] at h
    exact lt_irrefl _ h
  have hSH : ∀ x, amS bhr x = 0 →
      amS bhs x ≠ 0 := by
    intro x hxS hxH
    have h := c1j x hxH
    rw [hxS] at h
    exact lt_irrefl _ h
  have hbC : 0 < amS a4p b := by
    rcases gyA bhr a4p hSC
      ⟨l, hlS, hlC⟩ ⟨r, hrS, hrC⟩ with h | h
    · exact False.elim ((not_lt_of_ge (h.1 q hq).le) (jEn q hq))
    · exact h.2 b hb
  have hbH : 0 < amS bhs b := by
    rcases gyA bhr bhs hSH
      ⟨l, hlS, hlH⟩ ⟨r, hrS, hrH⟩ with h | h
    · exact False.elim ((not_lt_of_ge (h.1 z hz).le) (c1j z hz))
    · exact h.2 b hb
  have hqH : 0 < amS bhs q :=
    hK.lt_of_ne (cRG bhs).continuousOn
      cQK ⟨b, hbK, hbH⟩ hqK
  have hHC : ∀ x, amS bhs x = 0 →
      amS a4p x < 0 := by
    rcases gyA a4p bhs hCH
      ⟨l, hlC, hlH⟩ ⟨r, hrC, hrH⟩ with h | h
    · exact False.elim ((not_lt_of_ge hqH.le) (h.2 q hq))
    · exact h.1
  exact ⟨hbC, hP.gt_of_ne (cRG a4p).continuousOn
    ifN ⟨z, hzP, hHC z hz⟩ hpP⟩
end PoincareMT.nF
namespace PoincareMT.ae2
open nF
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] {U : TopologicalSpace.Opens M}
theorem vo0
    (T : ae2 (U : Set M)) {S C H F : Set M}
    (hS : at2 (U : Set M) S T.asu)
    (hC : at2 (U : Set M) C T.asu)
    (hH : at2 (U : Set M) H T.asu)
    (hF : IsConnected F) (hFU : F ⊆ (U : Set M) \ S)
    (xO : ∀ x ∈ F, connectedComponentIn ((U : Set M) \ S) x = F)
    (hSC : Disjoint S C) (hCH : Disjoint C H)
    (eP8 : ∀ x ∈ H, x ∉ S ∧ x ∉ F)
    {b q z p : U} (hbS : (b : M) ∈ S) (hqC : (q : M) ∈ C)
    (hqF : (q : M) ∉ F) (vtO : (z : M) ∈ H)
    {K P : Set U} (hK : IsPreconnected K) (hbK : b ∈ K) (hqK : q ∈ K)
    (cQK : ∀ x ∈ K, (x : M) ∉ H)
    (hP : IsPreconnected P) (hzP : z ∈ P) (hpP : p ∈ P)
    (ifN : ∀ x ∈ P, (x : M) ∉ C) :
    ∃ h : U → ℝ, Continuous h ∧
      (∀ x : U, h x = 0 ↔ (x : M) ∈ C) ∧ h b < 0 ∧ 0 < h p := by
  obtain ⟨bhr, a4p, bhs, hzS, hzC, hzH, nW, tW⟩ :=
    T.vtP hS hC hH
  have hb0 := (hzS b).mpr hbS
  have hq0 := (hzC q).mpr hqC
  have hz0 := (hzH z).mpr vtO
  have jEo : ∀ x ∈ {x : U | amS a4p x = 0},
      amS bhr x ≠ 0 := by
    intro x hxC hxS
    exact Set.disjoint_left.mp hSC ((hzS x).mp hxS) ((hzC x).mp hxC)
  have oWP : ∀ x : U, amS a4p x = 0 →
      amS bhs x ≠ 0 := by
    intro x hxC hxH
    exact Set.disjoint_left.mp hCH ((hzC x).mp hxC) ((hzH x).mp hxH)
  have gzo : ∀ x ∈ K, amS bhs x ≠ 0 :=
    fun x hx hh => cQK x hx ((hzH x).mp hh)
  have bWL : ∀ x ∈ P, amS a4p x ≠ 0 :=
    fun x hx hh => ifN x hx ((hzC x).mp hh)
  rcases lsG bhr hzS hF hFU xO
    with abH | mo
  · have hqS : 0 < amS bhr q := by
      rcases lt_or_gt_of_ne (jEo q hq0) with h | h
      · exact False.elim (hqF ((abH q).mp h))
      · exact h
    have hCpos : ∀ x : U, amS a4p x = 0 →
        0 < amS bhr x := by
      intro x hx
      exact (lsN a4p).lt_of_ne
        (cRG bhr).continuousOn jEo ⟨q, hq0, hqS⟩ hx
    have a8C : ∀ x : U, amS bhs x = 0 →
        0 < amS bhr x := by
      intro x hx
      have hout := eP8 x ((hzH x).mp hx)
      have hne : amS bhr x ≠ 0 := fun hh => hout.1 ((hzS x).mp hh)
      rcases lt_or_gt_of_ne hne with h | h
      · exact False.elim (hout.2 ((abH x).mp h))
      · exact h
    obtain ⟨hb, hp⟩ := vjz bhr a4p bhs
      hCpos a8C oWP nW tW hb0 hq0 hz0 hK hbK hqK gzo hP hzP hpP bWL
    exact ⟨amS a4p, cRG a4p, hzC, hb, hp⟩
  · have hqS : amS bhr q < 0 := by
      rcases lt_or_gt_of_ne (jEo q hq0) with h | h
      · exact h
      · exact False.elim (hqF ((mo q).mp h))
    have jEn : ∀ x : U, amS a4p x = 0 →
        amS bhr x < 0 := by
      intro x hx
      exact (lsN a4p).gt_of_ne
        (cRG bhr).continuousOn jEo ⟨q, hq0, hqS⟩ hx
    have c1j : ∀ x : U, amS bhs x = 0 →
        amS bhr x < 0 := by
      intro x hx
      have hout := eP8 x ((hzH x).mp hx)
      have hne : amS bhr x ≠ 0 := fun hh => hout.1 ((hzS x).mp hh)
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exact False.elim (hout.2 ((mo x).mp h))
    obtain ⟨hb, hp⟩ := vtN bhr a4p bhs
      jEn c1j oWP nW tW hb0 hq0 hz0 hK hbK hqK gzo hP hzP hpP bWL
    refine ⟨fun x => -amS a4p x,
      (cRG a4p).neg, ?_, neg_lt_zero.mpr hb, neg_pos.mpr hp⟩
    intro x
    exact neg_eq_zero.trans (hzC x)
end PoincareMT.ae2
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
def bhq (epsilon C : ℝ) : ℝ :=
  max C 2 + 8 * aJe + 4 / epsilon
theorem oTk {epsilon C : ℝ} (hepsilon : 0 < epsilon) :
    0 < bhq epsilon C := by
  have hB : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  have hL := cgh
  have hfrac : 0 < 4 / epsilon := div_pos (by norm_num) hepsilon
  unfold bhq
  linarith
private theorem oTl {C Q R : ℝ} (hQ : 0 < Q)
    (hsource : R = 8 * Q ∨ 32 * (max C 2) ^ 4 * Q < R) : 8 * Q ≤ R := by
  rcases hsource with nW | tW
  · rw [nW]
  · have hB : 2 ≤ max C 2 := le_max_right C 2
    have hsq : 1 ≤ (max C 2) ^ 2 := by
      nlinarith only [sq_nonneg (max C 2 - 1), hB]
    have hpow : 1 ≤ (max C 2) ^ 4 := by
      nlinarith only [sq_nonneg ((max C 2) ^ 2 - 1), hsq]
    have hcoeff : (8 : ℝ) ≤ 32 * (max C 2) ^ 4 := by nlinarith only [hpow]
    exact (mul_le_mul_of_nonneg_right hcoeff hQ.le).trans tW.le
private theorem oTm {C Q R S : ℝ}
    (j4 : S ≤ max C 2 * R) (jG : R ≤ max C 2 * S) :
    (R = 8 * Q → S ≤ 8 * max C 2 * Q) ∧
      (32 * (max C 2) ^ 4 * Q < R → 32 * (max C 2) ^ 3 * Q < S) := by
  constructor
  · intro hR
    calc
      S ≤ max C 2 * R := j4
      _ = 8 * max C 2 * Q := by rw [hR]; ring
  · intro hR
    have hB : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
    apply (mul_lt_mul_iff_right₀ hB).mp
    calc
      max C 2 * (32 * (max C 2) ^ 3 * Q) = 32 * (max C 2) ^ 4 * Q := by ring
      _ < R := hR
      _ ≤ max C 2 * S := jG
private theorem vhL
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] (g : RiemannianMetric 3 M)
    {U : Set M} {γ : ℝ → M}
    (hγ : Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1))
    (hγU : MapsTo γ (Icc (0 : ℝ) 1) U) :
    ∃ δ : ℝ → M, δ 0 = γ 1 ∧ δ 1 = γ 0 ∧
      Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 δ (Icc (0 : ℝ) 1) ∧
      MapsTo δ (Icc (0 : ℝ) 1) U ∧
      g.pathELength δ 0 1 = g.pathELength γ 0 1 := by
  have ano : MapsTo (fun t : ℝ => 1 - t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro t ht
    constructor <;> linarith only [ht.1, ht.2]
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : ℝ => 1 - t) :=
    contMDiff_const.sub contMDiff_id
  refine ⟨γ ∘ (fun t : ℝ => 1 - t), by simp, by simp,
    hγ.comp hsmooth.contMDiffOn ano, hγU.comp ano, ?_⟩
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength (𝓡 3) (γ ∘ (fun t : ℝ => 1 - t)) 0 1 =
    Manifold.pathELength (𝓡 3) γ 0 1
  simpa only [sub_self, sub_zero] using
    (Manifold.pathELength_comp_of_antitoneOn (I := 𝓡 3) (M := M) (γ := γ)
      (f := fun t : ℝ => 1 - t) zero_le_one
      (fun _ _ _ _ h => sub_le_sub_left h 1)
      ((differentiable_const (1 : ℝ)).sub differentiable_id).differentiableOn
      (by simpa only [sub_self, sub_zero] using hγ.mdifferentiableOn one_ne_zero))
theorem jCT :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (epsilon C : ℝ), 0 < epsilon → epsilon ≤ l8 →
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (D : aO g)
        (N : d9 g) (Q : ℝ) (p : M),
        0 < Q → N.epsilon = epsilon → p ∈ N.carrier →
        (D.aF p = 8 * Q ∨
          32 * (max C 2) ^ 4 * Q < D.aF p) →
        0 < D.aF N.center ∧
        D.aF N.center ≤ max C 2 * D.aF p ∧
        D.aF p ≤ max C 2 * D.aF N.center ∧
        N.scale ≤ Q ^ (-1 / 2 : ℝ) ∧
        (D.aF p = 8 * Q →
          D.aF N.center ≤ 8 * max C 2 * Q) ∧
        (32 * (max C 2) ^ 4 * Q < D.aF p →
          32 * (max C 2) ^ 3 * Q < D.aF N.center) ∧
        (∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = N.center ∧
          Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
          MapsTo γ (Icc (0 : ℝ) 1) N.carrier ∧
          g.pathELength γ 0 1 <
            ENNReal.ofReal (bhq epsilon C * Q ^ (-1 / 2 : ℝ))) ∧
        (∃ γ : ℝ → M, γ 0 = N.center ∧ γ 1 = p ∧
          Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
          MapsTo γ (Icc (0 : ℝ) 1) N.carrier ∧
          g.pathELength γ 0 1 <
            ENNReal.ofReal (bhq epsilon C * Q ^ (-1 / 2 : ℝ))) := by
  obtain ⟨l8, hpos, cQ, hratio⟩ :=
    iG.cIg.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C hepsilon aEn M _ _ _ _ g D N Q p hQ byk hp hsource
  have hP := oTl hQ hsource
  have hPpos : 0 < D.aF p := by linarith only [hP, hQ]
  have hc : N.center ∈ N.carrier := N.abQ N.aay
  have hcpos : 0 < D.aF N.center := by
    rw [← N.connection.d8o D N.center]
    exact N.aiy
  have aY0 : N.epsilon ≤ l8 := byk ▸ aEn
  have hcenter := hratio M g D N aY0 N.center hc p hp
  have hpoint := hratio M g D N aY0 p hp N.center hc
  have j4 : D.aF N.center ≤ max C 2 * D.aF p :=
    hcenter.trans (mul_le_mul_of_nonneg_right (le_max_right C 2) hPpos.le)
  have jG : D.aF p ≤ max C 2 * D.aF N.center :=
    hpoint.trans (mul_le_mul_of_nonneg_right (le_max_right C 2) hcpos.le)
  have bTi : Q ≤ D.aF N.center := by
    linarith only [hQ, hP, hpoint]
  have jg : N.scale ≤ Q ^ (-1 / 2 : ℝ) := by
    rw [N.aye, N.connection.d8o D N.center]
    exact Real.rpow_le_rpow_of_nonpos hQ bTi (by norm_num)
  have hL := cgh
  have hinv := inv_pos.mpr hepsilon
  have hcoeff : 0 ≤ 2 * epsilon⁻¹ + 4 * aJe := by positivity
  have aed : 2 * epsilon⁻¹ + 4 * aJe ≤
      bhq epsilon C := by
    have hB : 2 ≤ max C 2 := le_max_right C 2
    unfold bhq
    rw [div_eq_mul_inv]
    linarith only [hB, hL, hinv]
  obtain ⟨γ, hγ0, hγ1, hγ, hγN, caR⟩ := vhM N hp
  rw [byk] at caR
  have oTn : g.pathELength γ 0 1 <
      ENNReal.ofReal (bhq epsilon C * Q ^ (-1 / 2 : ℝ)) := by
    apply caR.trans_le
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left jg hcoeff).trans
      (mul_le_mul_of_nonneg_right aed (Real.rpow_nonneg hQ.le _))
  obtain ⟨δ, hδ0, hδ1, hδ, hδN, loS⟩ := vhL g hγ hγN
  obtain ⟨nW, tW⟩ := oTm (Q := Q) j4 jG
  refine ⟨hcpos, j4, jG, jg, nW, tW,
    ⟨γ, hγ0, hγ1, hγ, hγN, oTn⟩,
    ⟨δ, hδ0.trans hγ1, hδ1.trans hγ0, hδ, hδN, ?_⟩⟩
  rw [loS]
  exact oTn
theorem oTo
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] [Qg M] [Qk M] [T3Space M]
    {g : RiemannianMetric 3 M} (K : nJ g) (D : aO g)
    {epsilon C Q : ℝ} (hepsilon : 0 < epsilon) (hK : K.aan ≤ C)
    (hQ : 0 < Q) {p : M} (hp : p ∈ K.carrier)
    (hsource : D.aF p = 8 * Q ∨
      32 * (max C 2) ^ 4 * Q < D.aF p) :
    ∃ c ∈ K.core,
      0 < D.aF c ∧
      D.aF c < max C 2 * D.aF p ∧
      D.aF p < max C 2 * D.aF c ∧
      (D.aF p = 8 * Q → D.aF c ≤ 8 * max C 2 * Q) ∧
      (32 * (max C 2) ^ 4 * Q < D.aF p →
        32 * (max C 2) ^ 3 * Q < D.aF c) ∧
      (∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = c ∧
        Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
        MapsTo γ (Icc (0 : ℝ) 1) K.carrier ∧
        g.pathELength γ 0 1 <
          ENNReal.ofReal (bhq epsilon C * Q ^ (-1 / 2 : ℝ))) ∧
      (∃ γ : ℝ → M, γ 0 = c ∧ γ 1 = p ∧
        Qh 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
        MapsTo γ (Icc (0 : ℝ) 1) K.carrier ∧
        g.pathELength γ 0 1 <
          ENNReal.ofReal (bhq epsilon C * Q ^ (-1 / 2 : ℝ))) := by
  have hP := oTl hQ hsource
  have hQp : Q ≤ D.aF p := by linarith only [hP, hQ]
  obtain ⟨c, hc, hcpos, j4, jG, yI, aEm⟩ :=
    K.vhN D (hK.trans (le_max_left C 2)) hQ hp hQp
  have aed : max C 2 ≤ bhq epsilon C := by
    have hL := cgh
    have hfrac : 0 < 4 / epsilon := div_pos (by norm_num) hepsilon
    unfold bhq
    linarith only [hL, hfrac]
  have aR9 : ENNReal.ofReal (max C 2 * Q ^ (-1 / 2 : ℝ)) ≤
      ENNReal.ofReal (bhq epsilon C * Q ^ (-1 / 2 : ℝ)) :=
    ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right aed (Real.rpow_nonneg hQ.le _))
  obtain ⟨nW, tW⟩ := oTm (Q := Q) j4.le jG.le
  obtain ⟨γ, hγ0, hγ1, hγ, hγK, caR⟩ := yI
  obtain ⟨δ, hδ0, hδ1, hδ, hδK, loS⟩ := aEm
  exact ⟨c, hc, hcpos, j4, jG, nW, tW,
    ⟨γ, hγ0, hγ1, hγ, hγK, caR.trans_le aR9⟩,
    ⟨δ, hδ0, hδ1, hδ, hδK, loS.trans_le aR9⟩⟩
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
theorem jCU :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [T2Space M] [T3Space M]
        [Qg M] [Qk M]
        (g : RiemannianMetric 3 M) (D : aO g)
        (C Q : ℝ) (z y : M),
        0 < Q → D.aF z = 8 * Q →
        32 * (max C 2) ^ 4 * Q < D.aF y →
        (∀ (Nz Ny : d9 g),
          Nz.epsilon ≤ l8 → Ny.epsilon ≤ l8 →
          z ∈ Nz.carrier → y ∈ Ny.carrier → Disjoint Nz.carrier Ny.carrier) ∧
        (∀ (K : nJ g) (Ny : d9 g),
          K.aan ≤ C → Ny.epsilon ≤ l8 →
          z ∈ K.carrier → y ∈ Ny.carrier → Disjoint K.carrier Ny.carrier) ∧
        (∀ (Nz : d9 g) (K : nJ g),
          Nz.epsilon ≤ l8 → K.aan ≤ C →
          z ∈ Nz.carrier → y ∈ K.carrier → Disjoint Nz.carrier K.carrier) ∧
        (∀ K : nJ g, K.aan ≤ C →
          ¬ (z ∈ K.carrier ∧ y ∈ K.carrier)) ∧
        (∀ (K : nJ g) (Nz Ny : d9 g),
          K.aan ≤ max C 2 →
          Nz.epsilon ≤ l8 → Ny.epsilon ≤ l8 →
          z ∈ Nz.carrier → y ∈ Ny.carrier →
          Disjoint K.carrier Nz.carrier ∨ Disjoint K.carrier Ny.carrier) := by
  obtain ⟨l8, hpos, cQ, hratio⟩ :=
    iG.cIg.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g D C Q z y hQ hz hy
  let B := max C 2
  have hB : 2 ≤ B := le_max_right C 2
  have am1 : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hBQ : 0 < B * Q := mul_pos am1 hQ
  have vhP : B ≤ B ^ 4 := by
    have hsq : B ≤ B ^ 2 := by nlinarith only [sq_nonneg (B - 1), hB]
    nlinarith only [sq_nonneg (B ^ 2 - 1), hsq, hB]
  have tW : 32 * B * Q < D.aF y := by
    apply lt_of_le_of_lt _ hy
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left vhP (by norm_num : (0 : ℝ) ≤ 32)) hQ.le
  have b1n : Q ≤ B * Q := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_trans (by norm_num : (1 : ℝ) ≤ 2) hB) hQ.le
  have loV (N : d9 g) (hepsilon : N.epsilon ≤ l8)
      (hzN : z ∈ N.carrier) (x : M) (hx : x ∈ N.carrier) :
      D.aF x ≤ 16 * Q := by
    have h := hratio M g D N hepsilon x hx z hzN
    rw [hz] at h
    nlinarith only [h]
  have oTq (K : nJ g) (hK : K.aan ≤ B)
      (hzK : z ∈ K.carrier) (x : M) (hx : x ∈ K.carrier) :
      D.aF x < 8 * B * Q := by
    calc
      D.aF x < B * D.aF z := K.c05 D hK hzK hx
      _ = 8 * B * Q := by rw [hz]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Nz Ny hNz hNy hzN hyN
    apply Set.disjoint_left.mpr
    intro x hxz hxy
    have hl := loV Nz hNz hzN x hxz
    have hh := hratio M g D Ny hNy y hyN x hxy
    nlinarith only [hl, hh, tW, b1n]
  · intro K Ny hK hNy hzK hyN
    apply Set.disjoint_left.mpr
    intro x hxK hxy
    have hl := oTq K (hK.trans (le_max_left C 2)) hzK x hxK
    have hh := hratio M g D Ny hNy y hyN x hxy
    nlinarith only [hl, hh, tW, hBQ]
  · intro Nz K hNz hK hzN hyK
    apply Set.disjoint_left.mpr
    intro x hxz hxK
    have hl := loV Nz hNz hzN x hxz
    have hh := K.c05 D (C := B) (hK.trans (le_max_left C 2)) hxK hyK
    have hmul := mul_le_mul_of_nonneg_left hl am1.le
    nlinarith only [hh, hmul, tW, hBQ]
  · intro K hK hboth
    have h := oTq K (hK.trans (le_max_left C 2)) hboth.1 y hboth.2
    nlinarith only [h, tW, hBQ]
  · intro K Nz Ny hK hNz hNy hzN hyN
    classical
    by_cases hdisjoint : Disjoint K.carrier Nz.carrier
    · exact Or.inl hdisjoint
    · obtain ⟨x, hxK, hxz⟩ := Set.not_disjoint_iff_nonempty_inter.mp hdisjoint
      apply Or.inr
      apply Set.disjoint_left.mpr
      intro w hwK hwy
      have hl := loV Nz hNz hzN x hxz
      have hh := hratio M g D Ny hNy y hyN w hwy
      have hcap := K.c05 D (C := B) hK hxK hwK
      have hmul := mul_le_mul_of_nonneg_left hl am1.le
      nlinarith only [hh, hcap, hmul, tW]
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.auu
open nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} {X : Set M}
theorem loU (T : auu g X)
    (i j : ℤ) (hi : i ∈ T.chain.shape.active) (hj : j ∈ T.chain.shape.active)
    (hdisj : Disjoint (T.chain.b9 i).carrier (T.chain.b9 j).carrier) :
    let N : Bool → d9 g := fun b => T.chain.b9 (if b then j else i)
    ∃ K : Set M, IsCompact K ∧ K ⊆ T.carrier ∧
      ∀ γ : ℝ → M, γ 0 ∈ (N false).lK → γ 1 ∈ (N true).lK →
        ContinuousOn γ (Icc (0 : ℝ) 1) → MapsTo γ (Icc (0 : ℝ) 1) T.carrier →
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K →
          ∃ (k : Bool) (c d : ℝ), 0 ≤ c ∧ c ≤ t ∧ t ≤ d ∧ d ≤ 1 ∧
            γ c ∈ (N k).lK ∧ γ d ∈ (N k).lK ∧
            γ t ∉ (N k).region (-((N k).epsilon⁻¹ / 2)) ((N k).epsilon⁻¹ / 2) := by
  let U : TopologicalSpace.Opens M := ⟨T.carrier, T.rO⟩
  let N₀ := T.chain.b9 i
  let N₁ := T.chain.b9 j
  have hN₀ : N₀.carrier ⊆ T.carrier := by
    rw [T.aCZ_chain_union]
    exact subset_iUnion_of_subset ⟨i, hi⟩ Subset.rfl
  have hN₁ : N₁.carrier ⊆ T.carrier := by
    rw [T.aCZ_chain_union]
    exact subset_iUnion_of_subset ⟨j, hj⟩ Subset.rfl
  have fhj : Disjoint N₀.lK N₁.lK :=
    hdisj.mono N₀.abQ N₁.abQ
  obtain ⟨h₀, h₁, a, b, ha, _, _, hb, hc₀, hc₁, hz₀, hz₁,
      nW, tW, horder⟩ := T.cylinder.vhR
    (U := U) (T.bTb i hi) (T.bTb j hj) fhj
  have loW : ∃ f₀ f₁ : M → ℝ,
      ContinuousOn f₀ T.carrier ∧ ContinuousOn f₁ T.carrier ∧
      (∀ x ∈ T.carrier, f₀ x = 0 ↔ x ∈ N₀.lK) ∧
      (∀ x ∈ T.carrier, f₁ x = 0 ↔ x ∈ N₁.lK) ∧
      (∀ x ∈ N₁.lK, 0 < f₀ x) ∧
      (∀ x ∈ N₀.lK, f₁ x < 0) ∧
      ∀ x ∈ T.carrier, 0 ≤ f₀ x → f₁ x ≤ 0 →
        x ∈ T.cylinder.bTj a b := by
    rcases horder with horder | horder
    · refine ⟨h₀, h₁, hc₀, hc₁, hz₀, hz₁,
        fun x hx => horder.1 x (hN₁ (N₁.abQ hx)) hx,
        fun x hx => horder.2 x (hN₀ (N₀.abQ hx)) hx, ?_⟩
      intro x hx hf₀ hf₁
      apply (T.cylinder.b1o ha hb).mpr
      refine ⟨hx, ?_, ?_⟩
      · exact le_of_not_gt (fun h => (not_lt_of_ge hf₀) (nW x hx h).1)
      · exact le_of_not_gt (fun h => (not_lt_of_ge hf₁) (tW x hx h).2)
    · refine ⟨fun x => -h₀ x, fun x => -h₁ x, hc₀.neg, hc₁.neg,
        fun x hx => by simpa only [neg_eq_zero] using hz₀ x hx,
        fun x hx => by simpa only [neg_eq_zero] using hz₁ x hx,
        fun x hx => neg_pos.mpr (horder.1 x (hN₁ (N₁.abQ hx)) hx),
        fun x hx => neg_neg_of_pos (horder.2 x (hN₀ (N₀.abQ hx)) hx), ?_⟩
      intro x hx hf₀ hf₁
      apply (T.cylinder.b1o ha hb).mpr
      refine ⟨hx, ?_, ?_⟩
      · apply le_of_not_gt
        intro h
        have hh := (nW x hx h).2
        linarith
      · apply le_of_not_gt
        intro h
        have hh := (tW x hx h).1
        linarith
  obtain ⟨f₀, f₁, hf₀, hf₁, cAQ, bIb, vhS, nOt, w7⟩ := loW
  let fOM := T.cylinder.bTj a b
  have ifD : IsCompact fOM := T.cylinder.etu ha hb
  have oTr : fOM ⊆ T.carrier := T.cylinder.gyy ha hb
  let J := fOM ∩ f₀ ⁻¹' Ici (0 : ℝ)
  have ePO : IsClosed J :=
    (hf₀.mono oTr).preimage_isClosed_of_isClosed ifD.isClosed isClosed_Ici
  have hJ : IsCompact J := ifD.of_isClosed_subset ePO inter_subset_left
  have hJU : J ⊆ T.carrier := inter_subset_left.trans oTr
  let Middle := J ∩ f₁ ⁻¹' Iic (0 : ℝ)
  have loX : IsClosed Middle :=
    (hf₁.mono hJU).preimage_isClosed_of_isClosed ePO isClosed_Iic
  have loY : IsCompact Middle := hJ.of_isClosed_subset loX inter_subset_left
  have loZ : Middle ⊆ T.carrier := inter_subset_left.trans hJU
  have ifE {x : M} (hx : x ∈ T.carrier) (hx₀ : 0 ≤ f₀ x) (hx₁ : f₁ x ≤ 0) :
      x ∈ Middle := ⟨⟨w7 x hx hx₀ hx₁, hx₀⟩, hx₁⟩
  let D₀ := N₀.cO '' (univ ×ˢ Icc (-(N₀.epsilon⁻¹ / 2)) (N₀.epsilon⁻¹ / 2))
  let D₁ := N₁.cO '' (univ ×ˢ Icc (-(N₁.epsilon⁻¹ / 2)) (N₁.epsilon⁻¹ / 2))
  have hA₀ : 0 < N₀.epsilon⁻¹ := inv_pos.mpr N₀.epsilon_pos
  have hA₁ : 0 < N₁.epsilon⁻¹ := inv_pos.mpr N₁.epsilon_pos
  have hD₀ : IsCompact D₀ := N₀.cIn (by linarith) (by linarith)
  have hD₁ : IsCompact D₁ := N₁.cIn (by linarith) (by linarith)
  have vhT : D₀ ⊆ T.carrier :=
    (N₀.ctQ (by linarith) (by linarith)).trans hN₀
  have vhU : D₁ ⊆ T.carrier :=
    (N₁.ctQ (by linarith) (by linarith)).trans hN₁
  have vhV : N₀.region (-(N₀.epsilon⁻¹ / 2)) (N₀.epsilon⁻¹ / 2) ⊆ D₀ := by
    intro x hx
    exact ⟨N₀.dD x, ⟨mem_univ _, hx.2.1.le, hx.2.2.le⟩,
      N₀.aif hx.1⟩
  have vhW : N₁.region (-(N₁.epsilon⁻¹ / 2)) (N₁.epsilon⁻¹ / 2) ⊆ D₁ := by
    intro x hx
    exact ⟨N₁.dD x, ⟨mem_univ _, hx.2.1.le, hx.2.2.le⟩,
      N₁.aif hx.1⟩
  let K := (Middle ∪ D₀) ∪ D₁
  refine ⟨K, (loY.union hD₀).union hD₁,
    union_subset (union_subset loZ vhT) vhU, ?_⟩
  intro γ hγ₀ hγ₁ hγ hγU t ht htK
  have lo0 : γ t ∉ Middle := fun hx => htK (Or.inl (Or.inl hx))
  have vhX : γ t ∉ N₀.region (-(N₀.epsilon⁻¹ / 2)) (N₀.epsilon⁻¹ / 2) :=
    fun hx => htK (Or.inl (Or.inr (vhV hx)))
  have vhY : γ t ∉ N₁.region (-(N₁.epsilon⁻¹ / 2)) (N₁.epsilon⁻¹ / 2) :=
    fun hx => htK (Or.inr (vhW hx))
  by_cases ht₀ : f₀ (γ t) < 0
  · obtain ⟨d, hd, lo1⟩ := lo2
      hf₀ cAQ ht.1 ht.2 hγ hγU ht₀ (vhS _ hγ₁)
    exact ⟨false, 0, d, le_rfl, ht.1, hd.1.le, hd.2.le, hγ₀, lo1, vhX⟩
  · have ht₁ : 0 < f₁ (γ t) := by
      by_contra h
      exact lo0 (ifE (hγU ht) (le_of_not_gt ht₀) (le_of_not_gt h))
    obtain ⟨c, hc, ifF⟩ := lo3
      hf₁ bIb ht.1 ht.2 hγ hγU (nOt _ hγ₀) ht₁
    exact ⟨true, c, 1, hc.1.le, hc.2.le, ht.2, le_rfl, ifF, hγ₁, vhY⟩
end PoincareMT.auu
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem d9.c06 (N : d9 g) :
    IsPreconnected N.carrier := by
  have kL : N.region (-N.epsilon⁻¹) N.epsilon⁻¹ = N.carrier := by
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      exact ⟨hx, (N.aa3 x hx).2⟩
  rw [← kL]
  exact N.dRx le_rfl le_rfl
variable [Qg M] [Qk M] [T3Space M]
namespace avV
def fPi (H : avV g) : Set M :=
  {x | (∃ N ∈ H.vP, N.center ∈ H.X ∧ x ∈ N.carrier) ∨
    ∃ K ∈ H.caps, (K.core ∩ H.X).Nonempty ∧ x ∈ K.carrier}
theorem lru (H : avV g) :
    H.X ⊆ H.fPi := by
  intro x hx
  rcases H.cAT x hx with ⟨N, hN, hcenter⟩ | ⟨K, hK, lP⟩
  · exact Or.inl ⟨N, hN, hcenter ▸ hx, hcenter ▸
      N.abQ N.aay⟩
  · exact Or.inr ⟨K, hK, ⟨x, lP, hx⟩, K.d8q lP⟩
theorem vqr (H : avV g) :
    IsOpen H.fPi := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  rcases hx with ⟨N, hN, hcenter, hxN⟩ | ⟨K, hK, lP, hxK⟩
  · exact Filter.mem_of_superset (N.rO.mem_nhds hxN)
      (fun y hy => Or.inl ⟨N, hN, hcenter, hy⟩)
  · exact Filter.mem_of_superset (K.rO.mem_nhds hxK)
      (fun y hy => Or.inr ⟨K, hK, lP, hy⟩)
end avV
namespace nF
theorem vpB :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qg M] [Qk M]
        [T2Space M] [T3Space M] (g : RiemannianMetric 3 M)
        (D : aO g) (H : avV g) (Q : ℝ) (z : M),
        0 < Q → H.epsilon ≤ l8 →
        H.X = connectedComponentIn {p | 4 * Q < D.aF p} z →
        ∀ w ∈ H.fPi,
          8 * (max H.aan 2) * Q ≤ D.aF w → w ∈ H.X := by
  obtain ⟨l8, aIk, ap3, ach⟩ :=
    iG.cIg.{u}
  refine ⟨l8, aIk, ap3, ?_⟩
  intro M _ _ _ _ _ _ _ g D H Q z hQ cQ hX w hw nW
  let B := max H.aan 2
  have hB : 2 ≤ B := le_max_right H.aan 2
  have am1 : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hBQ : 0 < B * Q := mul_pos am1 hQ
  have b1n : 2 * Q ≤ B * Q := mul_le_mul_of_nonneg_right hB hQ.le
  have bRW : 8 * B * Q ≤ D.aF w := nW
  rcases hw with ⟨N, hN, hcenter, hwN⟩ | ⟨K, hK, lP, hwK⟩
  · have lrw : N.center ∈ N.carrier :=
      N.abQ N.aay
    have hepsilon : N.epsilon ≤ l8 := (H.aR8 N hN) ▸ cQ
    have ceK : N.carrier ⊆ {p | 4 * Q < D.aF p} := by
      intro p hp
      have hratio := ach M g D N hepsilon w hwN p hp
      change 4 * Q < D.aF p
      nlinarith only [bRW, hratio, hQ, b1n]
    have aor := N.c06.subset_connectedComponentIn lrw ceK
    have hcomp := connectedComponentIn_eq (hX ▸ hcenter)
    rw [← hcomp, ← hX] at aor
    exact aor hwN
  · obtain ⟨p, gy9, hpX⟩ := lP
    have hpK : p ∈ K.carrier := K.d8q gy9
    have hbound : K.aan ≤ B :=
      (H.bFU K hK).trans (le_max_left H.aan 2)
    have ceK : K.carrier ⊆ {p | 4 * Q < D.aF p} := by
      intro q hq
      have hratio := K.c05 D hbound hq hwK
      have hmul : B * (4 * Q) < B * D.aF q := by
        nlinarith only [bRW, hratio, hBQ]
      exact (mul_lt_mul_iff_right₀ am1).mp hmul
    have aor := K.c06.subset_connectedComponentIn hpK ceK
    have hcomp := connectedComponentIn_eq (hX ▸ hpX)
    rw [← hcomp, ← hX] at aor
    exact aor hwK
end nF
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
theorem vku :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (D : aO g)
        (N Q : d9 g), N.epsilon ≤ l8 →
        Q.epsilon = N.epsilon → (0.999 : ℝ) * N.scale < Q.scale →
        ∀ x ∈ N.carrier ∪ Q.carrier,
          D.aF x ≤ 4 * D.aF N.center := by
  obtain ⟨l8, hpos, cQ, hratio⟩ :=
    iG.cIg.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M _ _ _ _ g D N Q hε hQε jg x hx
  have aF8 : 0 < D.aF N.center := by
    rw [← N.connection.d8o D N.center]
    exact N.aiy
  have a3W : 0 < D.aF Q.center := by
    rw [← Q.connection.d8o D Q.center]
    exact Q.aiy
  have fI6 := iG.c0X N D
  have clL := iG.c0X Q D
  have gza : N.scale ^ 2 ≤ 2 * Q.scale ^ 2 := by
    have hsq := (sq_lt_sq₀
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.999) N.iO.le)
      Q.iO.le).mpr jg
    nlinarith only [hsq, sq_nonneg N.scale]
  have hcenter : D.aF Q.center ≤ 2 * D.aF N.center := by
    have h := mul_le_mul_of_nonneg_right gza a3W.le
    apply (mul_le_mul_iff_right₀ (pow_pos N.iO 2)).mp
    nlinarith only [h, fI6, clL]
  rcases hx with hx | hx
  · have h := hratio M g D N hε x hx N.center
      (N.abQ N.aay)
    linarith only [h, aF8]
  · have h := hratio M g D Q (by rw [hQε]; exact hε) x hx Q.center
      (Q.abQ Q.aay)
    linarith only [h, hcenter]
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} {X : Set M}
theorem lmd
    [Qg M] [Qk M] [T3Space M]
    (T : auu g X) (A : ae2 T.carrier)
    (R : M → ℝ) (hR : ContinuousOn R T.carrier)
    (hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        R y ≤ 2 * R z)
    (bjc : ∀ B : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.carrier, d < (A.inverse x).2 → B < R x)
    {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1) :
    ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ i ∈ T.chain.shape.active, ∀ y ∈ (T.chain.b9 i).carrier,
        d < (A.inverse y).2 → (T.chain.b9 i).carrier ⊆ A.tail true c := by
  have hc0 : 0 < c := lt_trans (by norm_num) hc
  have adi := A.etu hc0 hc1
  obtain ⟨B, hB⟩ := adi.bddAbove_image
    (hR.mono (A.gyy hc0 hc1))
  obtain ⟨d, hd, hd1, tW⟩ := bjc (2 * B)
  refine ⟨max c d, lt_max_of_lt_left hc, max_lt hc1 hd1, ?_⟩
  intro i hi y hyN hy
  have hNV : (T.chain.b9 i).carrier ⊆ T.carrier := by
    rw [T.aCZ_chain_union]
    exact subset_iUnion_of_subset ⟨i, hi⟩ Subset.rfl
  have hyc : c < (A.inverse y).2 := (le_max_left _ _).trans_lt hy
  have hyR : 2 * B < R y :=
    tW y (hNV hyN) ((le_max_right _ _).trans_lt hy)
  have ju : ContinuousOn (fun x => (A.inverse x).2) (T.chain.b9 i).carrier :=
    (continuous_snd.comp_continuousOn A.yF.continuousOn).mono hNV
  have kO : ∀ z ∈ (T.chain.b9 i).carrier, (A.inverse z).2 ≠ c := by
    intro z hz heq
    have vsZ : z ∈ A.bTj c c :=
      (A.b1o hc0 hc1).mpr ⟨hNV hz, heq.ge, heq.le⟩
    have hzB : R z ≤ B := hB (mem_image_of_mem R vsZ)
    have ae3E := hratio i hi y hyN z hz
    linarith
  intro z hz
  apply (A.aIl true hc0 hc1).mpr
  exact ⟨hNV hz, (T.chain.b9 i).aNT.isPreconnected.lt_of_ne
    ju kO ⟨y, hyN, hyc⟩ hz⟩
theorem lrP
    [Qg M] [Qk M] [T3Space M]
    (T : auu g X) (A : ae2 T.carrier)
    (R : M → ℝ) (hR : ContinuousOn R T.carrier)
    (hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        R y ≤ 2 * R z)
    (bjc : ∀ B : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.carrier, d < (A.inverse x).2 → B < R x)
    {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1) :
    ∃ i ∈ T.chain.shape.active, (T.chain.b9 i).carrier ⊆ A.tail true c := by
  obtain ⟨d, hd, hd1, htail⟩ :=
    lmd T A R hR hratio bjc hc hc1
  have hd0 : 0 < d := lt_trans (by norm_num) hd
  obtain ⟨y, hy⟩ := A.c07 true hd0 hd1
  have fhT := (A.aIl true hd0 hd1).mp hy
  obtain ⟨i, hyN⟩ := mem_iUnion.mp (T.aCZ_chain_union ▸ fhT.1)
  exact ⟨i.1, i.2, htail i.1 i.2 y hyN fhT.2⟩
omit [T2Space M] in
theorem jD4
    {V : TopologicalSpace.Opens M} (A : ae2 (V : Set M))
    (N : d9 g) {lambda : ℝ}
    (aaY : 1 / 2 < lambda) (gzl : lambda < 1)
    (hN : N.carrier ⊆ A.tail true lambda)
    (bvO : at2 (V : Set M) N.lK A.asu) :
    ∃ (phi : V ≃ₜ (aZ × Ioo (0 : ℝ) 1)) (a b : ℝ),
      0 < a ∧ a < 1 / 2 ∧ 1 / 2 < b ∧ b < 1 ∧
      (∀ x ∈ V, bkP phi x = 0 ↔ x ∈ N.lK) ∧
      (∀ x ∈ V, (A.inverse x).2 < a ∨ b < (A.inverse x).2 →
        bkP phi x = (A.inverse x).2 - 1 / 2) ∧
      ∀ x ∈ V, 0 ≤ bkP phi x → lambda ≤ (A.inverse x).2 := by
  obtain ⟨phi, a, b, ha, ct3, dn7, hb, hzero, yA⟩ :=
    A.etw bvO
  have dbz : 0 < lambda := lt_trans (by norm_num) aaY
  have hz (x : M) (hx : x ∈ V) :
      bkP phi x = 0 ↔ x ∈ N.lK := by
    rw [cgw phi hx]
    exact sub_eq_zero.trans (hzero ⟨x, hx⟩)
  have ht (x : M) (hx : x ∈ V)
      (hh : (A.inverse x).2 < a ∨ b < (A.inverse x).2) :
      bkP phi x = (A.inverse x).2 - 1 / 2 := by
    rw [cgw phi hx]
    change ((phi ⟨x, hx⟩).2 : ℝ) - 1 / 2 = _
    rw [yA ⟨x, hx⟩ hh]
  have dQJ : A.tail false lambda ⊆ (V : Set M) :=
    A.c0Y false dbz gzl
  have kO : ∀ x ∈ A.tail false lambda, bkP phi x ≠ 0 := by
    intro x hx heq
    have caF := (A.aIl false dbz gzl).mp hx
    have cfY := (A.aIl true dbz gzl).mp
      (hN (N.abQ ((hz x caF.1).mp heq)))
    exact (not_lt_of_ge cfY.2.le) caF.2
  obtain ⟨y, hy⟩ := A.c07 false (lt_min ha dbz)
    ((min_le_left _ _).trans_lt (ct3.trans (by norm_num)))
  have fhT := (A.aIl false (lt_min ha dbz)
    ((min_le_left _ _).trans_lt (ct3.trans (by norm_num)))).mp hy
  have hyL : y ∈ A.tail false lambda :=
    (A.aIl false dbz gzl).mpr
      ⟨fhT.1, fhT.2.trans_le (min_le_right _ _)⟩
  have bTc : bkP phi y < 0 := by
    rw [ht y fhT.1 (Or.inl (fhT.2.trans_le (min_le_left _ _)))]
    exact sub_neg.mpr ((fhT.2.trans_le (min_le_left _ _)).trans ct3)
  have abH : ∀ x ∈ A.tail false lambda, bkP phi x < 0 :=
    fun _ hx => (A.idB false dbz gzl).gt_of_ne
      ((etx phi).mono dQJ)
      kO ⟨y, hyL, bTc⟩ hx
  refine ⟨phi, a, b, ha, ct3, dn7, hb, hz, ht, ?_⟩
  intro x hx hpos
  apply le_of_not_gt
  intro nW
  exact (not_lt_of_ge hpos)
    (abH x ((A.aIl false dbz gzl).mpr ⟨hx, nW⟩))
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
theorem vmP :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (_D : aO g)
        (N N' : d9 g),
        N.epsilon ≤ l8 → N'.epsilon ≤ l8 →
        (N.carrier ∩ N'.carrier).Nonempty →
        (999 / 1000 : ℝ) * N'.scale < N.scale ∧
          N.scale < (1001 / 1000 : ℝ) * N'.scale := by
  obtain ⟨l8, hpos, cQ, lZ⟩ :=
    iG.fhs.{u} (delta := 1 / 1000000) (by norm_num)
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M _ _ _ _ g D N N' hN hN' nZ
  obtain ⟨x, hx, hx'⟩ := nZ
  have hleft := abs_lt.mp (lZ M g D N hN x hx)
  have hright := abs_lt.mp (lZ M g D N' hN' x hx')
  have hprod : 0 < N.scale ^ 2 * D.aF x := by linarith
  have hR : 0 < D.aF x :=
    (mul_pos_iff.mp hprod).resolve_right (fun h => (not_lt_of_ge (sq_nonneg _) h.1)) |>.2
  have hsq : N.scale ^ 2 < (1001 / 1000 : ℝ) ^ 2 * N'.scale ^ 2 := by
    apply (mul_lt_mul_iff_right₀ hR).mp
    nlinarith only [hleft.2, hright.1]
  have gue : N'.scale ^ 2 < (1001 / 1000 : ℝ) ^ 2 * N.scale ^ 2 := by
    apply (mul_lt_mul_iff_right₀ hR).mp
    nlinarith only [hright.2, hleft.1]
  have jg : N.scale < (1001 / 1000 : ℝ) * N'.scale := by
    nlinarith [N.iO, N'.iO]
  have bvy : N'.scale < (1001 / 1000 : ℝ) * N.scale := by
    nlinarith [N.iO, N'.iO]
  exact ⟨by nlinarith [N.iO, N'.iO], jg⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem ltg :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (_D : aO g)
        (N N' : d9 g),
        N.epsilon ≤ l8 → N'.epsilon ≤ l8 →
        (N.carrier ∩ N'.carrier).Nonempty →
        N.scale < 2 * N'.scale ∧ N'.scale < 2 * N.scale := by
  obtain ⟨l8, hpos, cQ, hscalar⟩ :=
    iG.fhs.{u} (delta := 1 / 4) (by norm_num)
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M _ _ _ _ g D N N' hN hN' nZ
  obtain ⟨y, hy, hy'⟩ := nZ
  have hleft := abs_lt.mp (hscalar M g D N hN y hy)
  have hright := abs_lt.mp (hscalar M g D N' hN' y hy')
  have hprod : 0 < N.scale ^ 2 * D.aF y := by linarith
  have hR : 0 < D.aF y := by
    rcases mul_pos_iff.mp hprod with h | h
    · exact h.2
    · exact (not_lt_of_ge (sq_nonneg N.scale) h.1).elim
  have jg : N.scale ^ 2 < 4 * N'.scale ^ 2 := by
    apply (mul_lt_mul_iff_right₀ hR).mp
    nlinarith [hleft.2, hright.1]
  have bvy : N'.scale ^ 2 < 4 * N.scale ^ 2 := by
    apply (mul_lt_mul_iff_right₀ hR).mp
    nlinarith [hright.2, hleft.1]
  constructor <;> nlinarith [N.iO, N'.iO]
private theorem vvp
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M] [Qg M] [Qk M]
    [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
    (N N' : d9 g)
    (cQ : N.epsilon ≤ 1 / (256 * aJe + 1))
    (jg : N'.scale ≤ 2 * N.scale)
    {a : ℝ} (ha : a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (q : aZ) (hy : N'.cO (q, a) ∈ N.carrier)
    (mJ : |(N.dD (N'.cO (q, a))).2| ≤
      3 * N.epsilon⁻¹ / 4) :
    range (fun p : aZ => N'.cO (p, a)) ⊆
      N.region (-(7 * N.epsilon⁻¹ / 8)) (7 * N.epsilon⁻¹ / 8) := by
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hLs : 0 < aJe := cgh
  have hlo : -N.epsilon⁻¹ < -(13 * N.epsilon⁻¹ / 16) := by linarith
  have hhi : 13 * N.epsilon⁻¹ / 16 < N.epsilon⁻¹ := by linarith
  have hinv : 256 * aJe + 1 ≤ N.epsilon⁻¹ := by
    have h := one_div_le_one_div_of_le N.epsilon_pos cQ
    simpa only [one_div, inv_inv] using h
  rintro x ⟨p, rfl⟩
  have w7 : N'.cO (p, a) ∈ N.cO ''
      (univ ×ˢ Icc (-(13 * N.epsilon⁻¹ / 16)) (13 * N.epsilon⁻¹ / 16)) := by
    by_contra hout
    obtain ⟨γ, hγ0, hγ1, hγ, caR, _, _⟩ := lrz q p
    let η : ℝ → M := fun t => N'.cO (γ t, a)
    have hη : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 η := by
      rw [← contMDiffOn_univ]
      apply (N'.acz.of_le (by simp)).comp
      · exact (hγ.prodMk contMDiff_const).contMDiffOn
      · intro t _
        exact ⟨mem_univ _, ha⟩
    have h0 : η 0 = N'.cO (q, a) := by simp only [η, hγ0]
    have h1 : η 1 = N'.cO (p, a) := by simp only [η, hγ1]
    have hstart : η 0 ∈
        N.region (-(13 * N.epsilon⁻¹ / 16)) (13 * N.epsilon⁻¹ / 16) := by
      rw [h0]
      exact ⟨hy, by linarith [(abs_le.mp mJ).1],
        by linarith [(abs_le.mp mJ).2]⟩
    obtain ⟨t, ht, hprefix, fq, _⟩ :=
      N.dCd zero_le_one hlo hhi
        hη.continuous.continuousOn hstart (by simpa only [h1] using hout)
    have yP : |(N.dD (η t)).2| = 13 * N.epsilon⁻¹ / 16 := by
      rcases fq with abH | mo
      · rw [abH, abs_neg, abs_of_pos (by positivity)]
      · rw [mo, abs_of_pos (by positivity)]
    have ae3K : |(N.dD (η 0)).2| ≤ 3 * N.epsilon⁻¹ / 4 := by
      simpa only [h0] using mJ
    have adp := abs_sub_abs_le_abs_sub
      (N.dD (η t)).2 (N.dD (η 0)).2
    rw [yP] at adp
    have o8 : N.epsilon⁻¹ / 16 ≤
        |(N.dD (η t)).2 - (N.dD (η 0)).2| := by
      linarith
    have vvq : N.scale * N.epsilon⁻¹ / 32 ≤
        (N.scale / 2) *
          |(N.dD (η t)).2 - (N.dD (η 0)).2| := by
      have h := mul_le_mul_of_nonneg_left o8 N.iO.le
      nlinarith
    let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have vvr : ENNReal.ofReal (N.scale * N.epsilon⁻¹ / 32) ≤
        g.pathELength η 0 1 :=
      (ENNReal.ofReal_le_ofReal vvq).trans
        ((fhi N ht.1.le hη.contMDiffOn hprefix).trans
          (Manifold.pathELength_mono le_rfl ht.2))
    have uj : g.pathELength η 0 1 <
        ENNReal.ofReal ((4 * aJe) * N'.scale) := by
      have hs : 0 < 4 * N'.scale := mul_pos (by norm_num) N'.iO
      have hbound := (jEt N' hγ ha 0 1).trans_lt
        (ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr hs))
          ENNReal.ofReal_ne_top caR)
      convert hbound using 1
      rw [← ENNReal.ofReal_mul hs.le]
      congr 1
      ring
    have aed : (4 * aJe) * N'.scale ≤
        N.scale * N.epsilon⁻¹ / 32 := by
      have fO := mul_le_mul_of_nonneg_left jg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hLs.le)
      have kJ := mul_le_mul_of_nonneg_left hinv N.iO.le
      nlinarith [N.iO]
    exact (not_lt_of_ge vvr)
      (uj.trans_le (ENNReal.ofReal_le_ofReal aed))
  have aae := (N.bPx hlo hhi).mp w7
  exact ⟨aae.1, by linarith [aae.2.1], by linarith [aae.2.2]⟩
theorem vvn :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qg M] [Qk M]
        [T2Space M] [T3Space M]
        (g : RiemannianMetric 3 M) (_D : aO g)
        (N N' : d9 g),
        N.epsilon ≤ l8 → N'.epsilon ≤ l8 →
        ∀ a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹, ∀ q : aZ,
          N'.cO (q, a) ∈ N.carrier →
          |(N.dD (N'.cO (q, a))).2| ≤
            3 * N.epsilon⁻¹ / 4 →
          range (fun p : aZ => N'.cO (p, a)) ⊆
            N.region (-(7 * N.epsilon⁻¹ / 8)) (7 * N.epsilon⁻¹ / 8) := by
  obtain ⟨avU, aAO, cAS, jg⟩ := ltg.{u}
  let l8 := min avU (1 / (256 * aJe + 1))
  have hLs : 0 < aJe := cgh
  have hpos : 0 < l8 := lt_min aAO (by positivity)
  refine ⟨l8, hpos, (min_le_left _ _).trans cAS, ?_⟩
  intro M _ _ _ _ _ _ _ g D N N' hN hN' a ha q hy mJ
  have hratio := jg M g D N N'
    (hN.trans (min_le_left _ _)) (hN'.trans (min_le_left _ _))
    ⟨N'.cO (q, a), hy, N'.btu (q, a) ha⟩
  exact vvp N N'
    (hN.trans (min_le_right _ _)) hratio.2.le ha q hy mJ
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.nF.iG
open PoincareMT.aaI PoincareMT.Proofs.nF.fPI
private abbrev CE := Qa ℝ (Fin 3)
private abbrev SE := Qa ℝ (Fin 2)
private abbrev cb := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev CI := (𝓡 2).prod 𝓘(ℝ, ℝ)
private theorem vuV
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ J : afh 3,
      dist J cIA < eta → ∀ i j : Fin 3,
        |byo J (cb i) (cb j) -
          inner ℝ (a6M (cb i))
            (a6M (cb j))| < delta := by
  let f : afh 3 → (Fin 3 × Fin 3) → ℝ :=
    fun J p => byo J (cb p.1) (cb p.2)
  have hf : ContinuousAt f cIA := by
    apply continuousAt_pi.mpr
    intro p
    exact (etz lsT
      (cb p.1) (cb p.2)).continuousAt
  obtain ⟨eta, jh, iJ⟩ := (Metric.continuousAt_iff.mp hf) delta hdelta
  refine ⟨eta, jh, ?_⟩
  intro J hJ i j
  have h := (dist_le_pi_dist (f J) (f cIA) (i, j)).trans_lt
    (iJ hJ)
  simpa only [f, Real.dist_eq, vtY] using h
private theorem vuW
    (E : CE →ₗ[ℝ] CE →ₗ[ℝ] ℝ) {delta : ℝ}
    (hentry : ∀ i j : Fin 3, |E (cb i) (cb j)| ≤ delta) (v : CE) :
    |E v v| ≤ 9 * delta * ‖v‖ ^ 2 := by
  have azW : (∑ i : Fin 3, v i • cb i) = v := by
    simpa only [EuclideanSpace.basisFun_repr] using cb.sum_repr v
  have hexp : E v v = ∑ i : Fin 3, ∑ j : Fin 3, v i * v j * E (cb i) (cb j) := by
    calc
      E v v = E (∑ i : Fin 3, v i • cb i) (∑ j : Fin 3, v j • cb j) := by
        rw [azW]
      _ = _ := by
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hterm (i j : Fin 3) :
      |v i * v j * E (cb i) (cb j)| ≤ delta * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_mul]
    have hi : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hj : |v j| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    have hmul := mul_le_mul
      (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) (hentry i j)
      (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    simpa only [pow_two, mul_comm delta, mul_assoc] using hmul
  rw [hexp]
  calc
    _ ≤ ∑ i : Fin 3, |∑ j : Fin 3, v i * v j * E (cb i) (cb j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, delta * ‖v‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun j _ => hterm i j))
    _ = _ := by simp; ring
private theorem vuX (z : e8) (v : CE) :
    ‖v‖ ^ 2 ≤ ada 0 z
      (avt v) (avt v) := by
  rw [show ada 0 = a1I from rfl,
    eQr, fhh]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
private theorem vuY (z : e8) (v : CE) :
    (1 / 2 : ℝ) * (ada 0 z
      (avt v) (avt v) -
        (avt v).2 ^ 2) =
      inner ℝ (a6M v) (a6M v) := by
  rw [show ada 0 = a1I from rfl,
    eQr, real_inner_self_eq_norm_sq]
  change (1 / 2 : ℝ) *
    (2 * ‖(avt v).1‖ ^ 2 +
      (avt v).2 ^ 2 - (avt v).2 ^ 2) =
    ‖(avt v).1‖ ^ 2
  ring
theorem vuZ :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (D : aO g)
        (N : d9 g), N.epsilon ≤ l8 →
        ∀ z ∈ N.acG, ∀ v : aiK z,
          |D.e4 (N.cO z)
            (mfderiv CI (𝓡 3) N.cO z v)
            (mfderiv CI (𝓡 3) N.cO z v) -
              (1 / 2 : ℝ) * (ada 0 z v v - v.2 ^ 2)| ≤
            (1 / 100 : ℝ) * ada 0 z v v := by
  obtain ⟨eta, jh, aYI⟩ :=
    vuV (delta := 1 / 900) (by norm_num)
  obtain ⟨L, hL, nQ⟩ := oWF.{u}
  refine ⟨min (1 / 200) (eta / (2 * L)),
    lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro M _ _ _ _ g D N hN z hz v
  have oQ : N.epsilon ≤ (1 / 200 : ℝ) := hN.trans (min_le_left _ _)
  have horder : 2 ≤ ⌊N.epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [inv_eq_one_div, le_div_iff₀ N.epsilon_pos]
    norm_num
    linarith
  have hdist : L * N.epsilon < eta := by
    have h := hN.trans (min_le_right _ _)
    have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hL)).mp h
    nlinarith
  have dbG := aYI _ ((nQ M g N horder z hz.2).trans_lt hdist)
  let f : CE →L[ℝ] Qd (𝓡 3) (N.cO z) :=
    (mfderiv CI (𝓡 3) N.cO z).comp
      avt.toContinuousLinearMap
  let E : CE →ₗ[ℝ] CE →ₗ[ℝ] ℝ :=
    (M13.a9V D (N.cO z)).compl₁₂ f.toLinearMap f.toLinearMap -
      (innerₗ SE).compl₁₂ a6M.toLinearMap
        a6M.toLinearMap
  have hE (a b : CE) : E a b =
      D.e4 (N.cO z)
        (mfderiv CI (𝓡 3) N.cO z (avt a))
        (mfderiv CI (𝓡 3) N.cO z (avt b)) -
      inner ℝ (a6M a) (a6M b) := rfl
  have b4C (i j : Fin 3) : |E (cb i) (cb j)| ≤ (1 / 900 : ℝ) := by
    rw [hE, ← vt0 N D z.1 hz.2]
    exact (dbG i j).le
  let w : CE := avt.symm v
  have hw : avt w = v :=
    avt.apply_symm_apply v
  have hbound := vuW E b4C w
  rw [hE, ← vuY z w, hw] at hbound
  have hnorm := vuX z w
  rw [hw] at hnorm
  exact hbound.trans (by nlinarith)
end PoincareMT.nF.iG
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
theorem u9O :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [T2Space M]
        (g : RiemannianMetric 3 M) (D : aO g) (W : Set M),
        IsOpen W → Ql (frontier W) →
          ∃ B : ℝ, ∀ N : d9 g, N.epsilon ≤ oB →
            N.center ∈ W → B < D.aF N.center → N.carrier ⊆ W := by
  obtain ⟨oB, hpos, cQ, hratio⟩ := iG.cIg.{u}
  refine ⟨oB, hpos, cQ, ?_⟩
  intro M _ _ _ _ g D W hWo cW
  obtain ⟨B0, hB0⟩ := cW.bddAbove_image D.ayr.continuousOn
  refine ⟨2 * B0, ?_⟩
  intro N oQ hcenter tW
  have hNc : N.center ∈ N.carrier := N.abQ N.aay
  have hdisj : Disjoint (frontier W) N.carrier := by
    apply disjoint_left.mpr
    intro y auv hyN
    have bgC := hB0 (mem_image_of_mem D.aF auv)
    have acM := hratio M g D N oQ N.center hNc y hyN
    linarith
  have wD : N.region (-N.epsilon⁻¹) N.epsilon⁻¹ = N.carrier := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, (N.aa3 x hx).2⟩⟩
  have hconnected : IsConnected N.carrier := by
    refine ⟨⟨N.center, hNc⟩, ?_⟩
    rw [← wD]
    exact N.dRx le_rfl le_rfl
  let : ConnectedSpace N.carrier := Subtype.connectedSpace hconnected
  have hclopen : IsClopen ((Subtype.val : N.carrier → M) ⁻¹' W) :=
    isClopen_preimage_val hWo hdisj
  have kL := hclopen.eq_univ ⟨⟨N.center, hNc⟩, hcenter⟩
  intro y hy
  have hh : (⟨y, hy⟩ : N.carrier) ∈ (univ : Set N.carrier) := mem_univ _
  rw [← kL] at hh
  exact hh
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem vFO {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x₀ : M)
    {a b : ℝ} (hab : a < b) (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (s₀ : Icc a b) (γ : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n))
    (hγ : ∀ s ∈ Icc a b, HasDerivWithinAt γ
      (M08.aSd F T x₀ (Icc a b) s (γ s)) (Icc a b) s)
    (hcenter : (γ s₀.val).1 ∈ (extChartAt (𝓡 n) x₀).target) :
    ∃ c d : ℝ, ∃ s₁ : Icc c d,
      c < d ∧ a ≤ c ∧ d ≤ b ∧ s₁.val = s₀.val ∧ Icc c d ∈ 𝓝[Icc a b] s₀.val ∧
        ∀ᶠ r in 𝓝[Icc c d] s₀.val,
          ∃ V : Set (Qa ℝ (Fin n) × Qa ℝ (Fin n)),
            IsOpen V ∧ γ r ∈ V ∧
            ∃ β : (Qa ℝ (Fin n) × Qa ℝ (Fin n)) × ℝ →
                Qa ℝ (Fin n) × Qa ℝ (Fin n),
              Qn ℝ ∞ β (V ×ˢ Icc c d) ∧ ∀ z ∈ V,
                β (z, r) = z ∧ ∀ s ∈ Icc c d,
                  (β (z, s)).1 ∈ (extChartAt (𝓡 n) x₀).target ∧
                  HasDerivWithinAt (fun t => β (z, t))
                    (M08.aSd F T x₀ (Icc c d) s (β (z, s)))
                    (Icc c d) s := by
  obtain ⟨c, d, s₁, hcd, hac, hdb, hi, iJ, hrest⟩ :=
    vEO hab s₀
      ((isOpen_extChartAt_target (I := 𝓡 n) x₀).prod isOpen_univ)
      (Function.uncurry (M08.aSd F T x₀ (Icc a b)))
      (M08.eQW F jo T x₀ (uniqueDiffOn_Icc hab) htime)
      γ hγ ⟨hcenter, mem_univ _⟩
  refine ⟨c, d, s₁, hcd, hac, hdb, hi, iJ, ?_⟩
  filter_upwards [hrest] with r hr
  obtain ⟨V, hV, hγV, β, hβ, z4⟩ := hr
  refine ⟨V, hV, hγV, β, hβ, ?_⟩
  intro z hz
  refine ⟨(z4 z hz).1, ?_⟩
  intro s hs
  obtain ⟨hmap, hd⟩ := (z4 z hz).2 s hs
  refine ⟨hmap.1, ?_⟩
  rw [gAl F jo T x₀ htime (Icc_subset_Icc hac hdb) hs hmap.1]
  exact hd
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO}
noncomputable def doF (G : wN n X time I)
    (T : ℝ) (x : G.Point) (Z : G.Horizontal x) (s : ℝ) : ℝ := by
  classical
  exact if h : eQX G T x Z s then
    ag5 G (gAn h).path else 0
variable {G : wN n X time I} {T τ : ℝ}
  {x y y' : G.Point} {Z : G.Horizontal x}
theorem vF2 (Z : G.Horizontal x) : doF G T x Z 0 = 0 := by
  unfold doF
  rw [dif_neg (show ¬ eQX G T x Z 0 from fun h => (lt_irrefl 0) h.1)]
theorem vF3
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (P : aIj G T τ x y Z)
    (Q : aIj G T τ x y' Z) :
    ag5 G P.path = ag5 G Q.path := by
  have hy := o0y jo j5 P Q
  subst y'
  apply et7 P.path Q.path
  intro r hr
  apply o0z jo j5 P Q
  simpa only [min_self] using Ioo_subset_Icc_self hr
theorem iji
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {s : ℝ} (hs : 0 < s) (P : aIj G T (s ^ 2) x y Z) :
    doF G T x Z s = ag5 G P.path := by
  have akt : eQX G T x Z s := ⟨hs, y, ⟨P⟩⟩
  unfold doF
  rw [dif_pos akt]
  exact vF3 jo j5 (gAn akt) P
theorem lwI
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (P : aIj G T τ x y Z) {r : ℝ}
    (hr : r ∈ Icc 0 (Real.sqrt τ)) :
    doF G T x Z r = ∫ s in 0..r, bI0 P.adZ s := by
  rcases eq_or_lt_of_le hr.1 with hr₀ | hr₀
  · subst r
    rw [vF2, intervalIntegral.integral_same]
  · have hsq : r ^ 2 ≤ τ := (sq_le_sq₀ hr₀.le (Real.sqrt_nonneg τ)).mpr hr.2 |>.trans_eq
      (Real.sq_sqrt P.path.ad4.le)
    let Q := ijj P (sq_pos_of_pos hr₀) hsq
    rw [iji jo j5 hr₀ Q,
      ← fPU Q.adZ, Real.sqrt_zero,
      Real.sqrt_sq hr₀.le]
    rfl
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point} {Z : G.Horizontal x}
theorem vF1
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {S : ℝ} (hS : 0 < S) (akt : (Z, S) ∈ aXj G T x)
    (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (x₀ : G.jN.wA b) {a c : ℝ} (hac : a < c)
    (hsub : Icc a c ⊆ Icc 0 S)
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : ContMDiffOn (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc a c))
    (hrec : ∀ r ∈ Icc a c,
      (G.jN.cylinder b).tol9 (β r) = aNV G T x Z r)
    (lB : ∀ r ∈ Icc a c, (β r).1.val = T - r ^ 2)
    {s : ℝ} (hs : s ∈ Ioo a c) :
    let q := fun r => (β r).2.val
    HasDerivAt (fun r => (q r, deriv q r))
      (Proofs.M09.aWu
        (M08.ac9 W.flow T x₀) (cA4 W.flow T x₀)
        (s, (q s, deriv q s))) s := by
  obtain ⟨y, ⟨P⟩⟩ := (doE hS).mp akt
  have hC : nU 0 (S ^ 2) = Icc 0 S := by
    simp only [nU, Real.sqrt_zero, Real.sqrt_sq hS.le]
  have hsub' : Icc a c ⊆ nU 0 (S ^ 2) := by
    rwa [hC]
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO
  exact vCu P.adZ b v8 hscalar W jo x₀
    hac hsub' hβ
    (fun r hr => (hrec r hr).trans (doD jo j5 P (hsub' hr)))
    lB P.extension hs (P.euler s (hsub' ⟨hs.1.le, hs.2.le⟩))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
open Set
open scoped Manifold ContDiff
namespace PoincareMT.k6
section Metric
variable {n : ℕ} (U : TopologicalSpace.Opens (Qa ℝ (Fin n)))
  (g : ℝ → RiemannianMetric n U)
noncomputable def cuf (T : ℝ) (x : U)
    (z : ℝ × Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  Proofs.M11.bTp g x (T - z.1 ^ 2, z.2)
theorem fQK (T : ℝ) (x y : U) (s : ℝ)
    (v w : Qa ℝ (Fin n)) :
    cuf U g T x (s, y.val) v w = (g (T - s ^ 2)).inner y v w :=
  dSa U g x y (T - s ^ 2) v w
theorem gAE {K J : Set ℝ}
    (hg : RiemannianMetric.ahF g K) (T : ℝ) (x : U)
    (htime : ∀ s ∈ J, T - s ^ 2 ∈ K) :
    Qn ℝ ∞ (cuf U g T x) (J ×ˢ (U : Set _)) := by
  let : Qe (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : Qi ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let : Qe
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : Qi ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  have hm := Proofs.M11.dCs g K hg x
  apply hm.comp ((contDiffOn_const.sub (contDiffOn_fst.pow 2)).prodMk contDiffOn_snd)
  intro z hz
  refine ⟨htime z.1 hz.1, ?_⟩
  change z.2 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).target
  rw [U.dov]
  exact hz.2
theorem lxF (T : ℝ) (x : U) (s : ℝ)
    {y : Qa ℝ (Fin n)} (hy : y ∈ U) (v : Qa ℝ (Fin n)) (hv : v ≠ 0) :
    0 < cuf U g T x (s, y) v v := by
  rw [show y = (⟨y, hy⟩ : U).val from rfl, fQK]
  exact (g (T - s ^ 2)).pos _ v hv
theorem vIX (T : ℝ) (x : U) {s : ℝ} (hs : 0 ≤ s)
    (z : Qa ℝ (Fin n)) :
    bTo U g T x (s ^ 2, z) =
      (2 * s) • cuf U g T x (s, z) := by
  simp only [bTo, cuf, Real.sqrt_sq hs]
end Metric
universe u
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  (θ : ℝ → (G.oZ.interval (G.jN.interval b)).Point)
  (x : G.jN.wA b)
noncomputable def cgL (z : ℝ × Qa ℝ (Fin n)) : ℝ :=
  2 * z.1 ^ 2 * afA G.wC
    ((G.jN.cylinder b).tol9
      (θ z.1, (chartAt (Qa ℝ (Fin n)) x).symm z.2))
theorem ijQ
    (j5 : aaM.{u} n) {J : Set ℝ}
    (hθ : Qh (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ θ J) :
    Qn ℝ ∞ (cgL b θ x)
      (J ×ˢ (G.jN.wA b : Set _)) := by
  have ht : Qh (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) (𝓡∂ 1) ∞
      (fun z : ℝ × Qa ℝ (Fin n) => θ z.1)
      (J ×ˢ (G.jN.wA b : Set (Qa ℝ (Fin n)))) := by
    have hf : ContDiff ℝ ∞ (Prod.fst : ℝ × Qa ℝ (Fin n) → ℝ) := contDiff_fst
    exact hθ.comp hf.contMDiff.contMDiffOn (fun _ hz => hz.1)
  have hc : Qh (𝓡 n) (𝓡 n) ∞
      (chartAt (Qa ℝ (Fin n)) x).symm
      (G.jN.wA b : Set _) := by
    simpa only [(G.jN.wA b).dov] using
      (contMDiffOn_chart_symm (I := 𝓡 n) (x := x))
  have hs : Qh (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) (𝓡 n) ∞
      (fun z : ℝ × Qa ℝ (Fin n) =>
        (chartAt (Qa ℝ (Fin n)) x).symm z.2)
      (J ×ˢ (G.jN.wA b : Set (Qa ℝ (Fin n)))) := by
    have hf : ContDiff ℝ ∞
        (Prod.snd : ℝ × Qa ℝ (Fin n) → Qa ℝ (Fin n)) := contDiff_snd
    exact hc.comp hf.contMDiff.contMDiffOn (fun _ hz => hz.2)
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hscalar := (H.bdO.comp (G.jN.cylinder b).smooth).comp_contMDiffOn
    (ht.prodMk hs)
  exact (contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul hscalar.contDiffOn
theorem vIY {s : ℝ} (hs : 0 ≤ s)
    (z : Qa ℝ (Fin n)) :
    cgL b (fun r => θ (r ^ 2)) x (s, z) =
      (2 * s) * cgH b θ x (s ^ 2, z) := by
  simp only [cgL, cgH, Real.sqrt_sq hs]
  ring
theorem o1H
    {T τ₁ τ₂ : ℝ} {q r : G.Point} (p : zH G T τ₁ τ₂ q r)
    (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b) (j5 : aaM.{u} n)
    {U : Set G.Point}
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {C : Set ℝ} (hC : C ⊆ nU τ₁ τ₂)
    (hsrc : ∀ s ∈ C, p.curve (s ^ 2) ∈ U) :
    Qn ℝ ∞
      (cuf (G.jN.wA b) (G.jN.metric b).metric T x)
      (C ×ˢ (G.jN.wA b : Set _)) ∧
    Qn ℝ ∞
      (cgL b (fun s => (lift (p.curve (s ^ 2))).1) x)
      (C ×ˢ (G.jN.wA b : Set _)) := by
  have lB (s : ℝ) (hs : s ∈ C) : (lift (p.curve (s ^ 2))).1.val = T - s ^ 2 :=
    c1u p b lift hright (c1y p (hC hs)) (hsrc s hs)
  have hθ : Qh (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞
      (fun s => (lift (p.curve (s ^ 2))).1) C := by
    apply eQR (𝓘(ℝ, ℝ))
      (G.oZ.interval (G.jN.interval b))
    have hc : Qh (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun s : ℝ => T - s ^ 2) C :=
      (contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn
    exact hc.congr lB
  refine ⟨gAE (G.jN.wA b)
    (G.jN.metric b).metric (G.jN.metric b).smooth T x ?_,
    ijQ b _ x j5 hθ⟩
  intro s hs
  rw [← lB s hs]
  exact (lift (p.curve (s ^ 2))).1.property
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b)
private noncomputable local instance cIM :
    Qe (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Qi ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qe
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qi ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem lxE (j5 : aaM.{u} n)
    {U : Set G.Point} (hlift : ContMDiffOn (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {a c : ℝ} (hac : a < c) (hAa : Real.sqrt τ₁ ≤ a) (hcB : c ≤ Real.sqrt τ₂)
    (hsrc : ∀ s ∈ Icc a c, p.curve (s ^ 2) ∈ U) :
    let v := fun s => (lift (p.curve (s ^ 2))).2.val
    ContinuousOn v (Icc a c) ∧ (∀ s ∈ Ioo a c, HasDerivAt v (deriv v s) s) ∧
      MemLp (deriv v) 2 (volume.restrict (Icc a c)) := by
  let C := Icc a c
  let θ := fun s => (lift (p.curve (s ^ 2))).1
  let u := fun s => (lift (p.curve (s ^ 2))).2
  let v := fun s => (u s).val
  let x₀ := u a
  let B := fun s => Proofs.M11.bTp (G.jN.metric b).metric x₀
    ((θ s).val, (u s).val)
  have hsub : C ⊆ nU τ₁ τ₂ := Icc_subset_Icc hAa hcB
  have cgJ : Ioo a c ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) := Ioo_subset_Ioo hAa hcB
  have hL := hlift.continuousOn.comp ((cug p).mono hsub) hsrc
  have hθ : ContinuousOn (fun s => (θ s).val) C :=
    continuous_subtype_val.comp_continuousOn hL.fst
  have hv : ContinuousOn v C := continuous_subtype_val.comp_continuousOn hL.snd
  have csX := (hlift.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
    ((gAD p).mono cgJ) (fun s hs => hsrc s (Ioo_subset_Icc_self hs))
  have hu : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) 1 u (Ioo a c) :=
    fun s hs => (csX s hs).snd
  have hval : ContMDiff (𝓡 n) (𝓡 n) 1
      (Subtype.val : G.jN.wA b → EuclideanSpace ℝ (Fin n)) := contMDiff_subtype_val
  have dmI : ContDiffOn ℝ 1 v (Ioo a c) := (hval.comp_contMDiffOn hu).contDiffOn
  have hB : ContinuousOn B C := by
    apply (Proofs.M11.dCs (G.jN.metric b).metric
      (G.jN.interval b).domain (G.jN.metric b).smooth x₀).continuousOn.comp
        (hθ.prodMk hv)
    intro s _
    refine ⟨(θ s).property, ?_⟩
    change (u s).val ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target
    rw [(G.jN.wA b).dov]
    exact (u s).property
  have hpos : ∀ s ∈ C, ∀ w : EuclideanSpace ℝ (Fin n), w ≠ 0 → 0 < B s w w := by
    intro s _ w hw
    dsimp only [B]
    rw [dSa]
    exact ((G.jN.metric b).metric (θ s).val).pos (u s) w hw
  have zQ : IntervalIntegrable (fun s => G.e9.q8.inner (p.curve (s ^ 2))
      ((2 * s) • p.zP (s ^ 2)) ((2 * s) • p.zP (s ^ 2)))
      volume a c := by
    apply (d9k p j5).mono_set
    simpa only [uIcc_of_le hac.le, uIcc_of_le (Real.sqrt_le_sqrt p.ad4.le),
      C, nU] using hsub
  have apV : IntervalIntegrable (fun s => B s (deriv v s) (deriv v s)) volume a c := by
    apply zQ.congr_uIoo
    intro s hs
    rw [uIoo_of_le hac.le] at hs
    have yT : Real.sqrt s ≠ 0 :=
      (Real.sqrt_pos.mpr ((Real.sqrt_nonneg τ₁).trans_lt (cgJ hs).1)).ne'
    have hbase : (fun r => p.curve (r ^ 2)) =ᶠ[𝓝 s]
        (fun r => (G.jN.cylinder b).tol9 (θ r, u r)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact (hright _ (hsrc r (Ioo_subset_Icc_self hr))).symm
    have htime := ((csX s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).fst.mdifferentiableAt
      (by simp)
    have oD := ((hu s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp)
    have hpoint : (G.jN.cylinder b).tol9 (θ s, u s) = p.curve (s ^ 2) :=
      hright _ (hsrc s (Ioo_subset_Icc_self hs))
    have hdensity := d86 (G := G) hbase
    rw [iiv b θ u htime oD, aD5,
      fQJ p (cgJ hs), hpoint] at hdensity
    dsimp only [B, v]
    rw [dSa]
    exact add_left_cancel (mul_left_cancel₀ yT hdensity)
  refine ⟨hv, ?_, oZs hac.le B hB hpos
    (deriv v) (aestronglyMeasurable_deriv _ _) apV⟩
  intro s hs
  exact ((dmI s hs).contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
    (by simp) |>.hasDerivAt
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
noncomputable def c1n (R : agU G p) (s : ℝ) : ℝ :=
  s ^ 3 * afA G.wC (R.curve s) +
    s * G.e9.q8.inner (R.curve s)
      (R.zP s) (R.zP s) / 4
theorem vzd
    (j5 : aaM.{u} n) (R : agU G p) :
    Qn ℝ ∞ (c1n R) (nU τ₁ τ₂) :=
  ((contDiffOn_id.pow 3).mul (iib j5 R)).add
    ((contDiffOn_id.mul (jEU R)).div_const 4)
theorem vze
    (j5 : aaM.{u} n) (R : agU G p)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    derivWithin (c1n R) (nU τ₁ τ₂) s =
      3 * s ^ 2 * afA G.wC (R.curve s) +
        s ^ 3 * derivWithin (fun r => afA G.wC (R.curve r))
          (nU τ₁ τ₂) s +
        (G.e9.q8.inner (R.curve s)
          (R.zP s) (R.zP s) +
          s * derivWithin (fun r => G.e9.q8.inner (R.curve r)
            (R.zP r) (R.zP r))
            (nU τ₁ τ₂) s) / 4 := by
  have hC := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)
  have hSd := (iib j5 R).differentiableOn (by simp) s hs
  have hEd := (jEU R).differentiableOn (by simp) s hs
  have hS := hSd.hasDerivWithinAt
  have hE := hEd.hasDerivWithinAt
  have h := (((hasDerivWithinAt_pow 3 s).mul hS).add
    (((hasDerivWithinAt_id s _).mul hE).div_const 4)).derivWithin (hC s hs)
  change derivWithin (fun r => r ^ 3 * afA G.wC (R.curve r) +
    r * G.e9.q8.inner (R.curve r)
      (R.zP r) (R.zP r) / 4) _ s = _
  simpa only [Pi.add_def, Pi.mul_def, Nat.cast_ofNat, Nat.reduceSub, one_mul, id_eq] using h
theorem oX0
    (j5 : aaM.{u} n) (R : agU G p)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP)
    (aCz : ∀ s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂),
      ∀ W, aCy G R E s W = 0) :
    bIY G p
        (fun t => aQB G (afA G.wC)
          (p.curve t)) =
      ag5 G p / 2 - c1n R (Real.sqrt τ₂) +
        c1n R (Real.sqrt τ₁) := by
  let C := nU τ₁ τ₂
  have hle : Real.sqrt τ₁ ≤ Real.sqrt τ₂ := Real.sqrt_le_sqrt p.ad4.le
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)
  have hP := vzd j5 R
  have hPi : IntervalIntegrable (derivWithin (c1n R) C)
      MeasureTheory.volume (Real.sqrt τ₁) (Real.sqrt τ₂) :=
    ((hP.derivWithin hC (m := ∞) (by simp)).continuousOn).intervalIntegrable_of_Icc hle
  have avp : (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
      derivWithin (c1n R) C s) =
        c1n R (Real.sqrt τ₂) -
          c1n R (Real.sqrt τ₁) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hP.continuousOn _ hPi
    intro s hs
    have hd := (hP.differentiableOn (by simp) s (Ioo_subset_Icc_self hs)).hasDerivWithinAt
    exact hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  let H := ct5 G p
    (fun t => aQB G (afA G.wC) (p.curve t))
  have apo := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := Real.sqrt τ₁) (b := Real.sqrt τ₂)
    (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s)
    (g := fun t => t * Real.sqrt t * H t) (continuous_pow 2).continuousOn
    (fun s _ => by simpa using hasDerivAt_pow 2 s)
    (fun s hs => by
      rw [min_eq_left hle, max_eq_right hle] at hs
      exact mul_nonneg (by norm_num) ((Real.sqrt_nonneg τ₁).trans hs.1.le))
  rw [Real.sq_sqrt p.akW, Real.sq_sqrt (p.akW.trans p.ad4.le)] at apo
  change (∫ t in τ₁..τ₂, t * Real.sqrt t * H t) = _
  rw [← apo]
  calc
    (∫ s in Real.sqrt τ₁..Real.sqrt τ₂, (s ^ 2 * Real.sqrt (s ^ 2) * H (s ^ 2)) * (2 * s)) =
        ∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
          (bI0 R s / 2 - derivWithin (c1n R) C s) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hle
      intro s hs
      have hs0 : 0 < s := (Real.sqrt_nonneg τ₁).trans_lt hs.1
      dsimp only
      rw [Real.sqrt_sq hs0.le, vze j5 R (Ioo_subset_Icc_self hs),
        oX8 j5 R E hs (aCz s hs)]
      unfold bI0
      ring
    _ = ag5 G p / 2 - c1n R (Real.sqrt τ₂) +
        c1n R (Real.sqrt τ₁) := by
      rw [intervalIntegral.integral_sub ((oXY R).div_const 2)
        hPi, intervalIntegral.integral_div, fPU R, avp]
      ring
theorem oYd
    (j5 : aaM.{u} n) {p : zH G T 0 τ₂ x y}
    (R : agU G p)
    (E : ahK G R.curve (nU 0 τ₂)
      R.zP)
    (aCz : ∀ s ∈ Ioo 0 (Real.sqrt τ₂),
      ∀ W, aCy G R E s W = 0) :
    bIY G p
        (fun t => aQB G (afA G.wC)
          (p.curve t)) =
      ag5 G p / 2 - c1n R (Real.sqrt τ₂) := by
  have h := oX0 j5 R E (by simpa only [Real.sqrt_zero] using aCz)
  simpa only [Real.sqrt_zero, c1n, zero_pow (by norm_num : 3 ≠ 0),
    zero_mul, zero_div, add_zero] using h
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  (R : agU G p)
theorem vxp
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (B : LinearMap.BilinForm ℝ (G.Horizontal (R.curve (Real.sqrt b))))
    (hB : ∀ v w, B v w = B w v) (k : ℝ)
    (hbound : ∀ (W : ∀ s, G.Horizontal (R.curve s))
      (EW : ahK G R.curve (nU a b) W),
      W (Real.sqrt a) = 0 → k * B (W (Real.sqrt b)) (W (Real.sqrt b)) ≤
        ∫ s in Real.sqrt a..Real.sqrt b, aIn R EW EW s)
    {Y Z : ∀ s, G.Horizontal (R.curve s)}
    (EY : ahK G R.curve (nU a b) Y)
    (EZ : ahK G R.curve (nU a b) Z)
    (hY : Y (Real.sqrt a) = 0) (hZ : Z (Real.sqrt a) = 0)
    (heq : (∫ s in Real.sqrt a..Real.sqrt b, aIn R EY EY s) =
      k * B (Y (Real.sqrt b)) (Y (Real.sqrt b))) :
    (∫ s in Real.sqrt a..Real.sqrt b, aIn R EY EZ s) =
      k * B (Y (Real.sqrt b)) (Z (Real.sqrt b)) := by
  apply sub_eq_zero.mp
  apply M08.jEO
    (C := (∫ s in Real.sqrt a..Real.sqrt b, aIn R EZ EZ s) -
      k * B (Z (Real.sqrt b)) (Z (Real.sqrt b)))
  intro c
  have hc := hbound (fun s => Y s + c • Z s) (ih6 EY EZ c)
    (by simp only [hY, hZ, smul_zero, add_zero])
  rw [vxv R jo j5 EY EZ c, heq] at hc
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hc
  rw [hB (Z (Real.sqrt b)) (Y (Real.sqrt b))] at hc
  nlinarith only [hc]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vJG (q : G.Point) :
    |afA G.wC q| ≤
      (n : ℝ) ^ 2 * bfH G.wC q := by
  let S := G.slices (G.e9.rW q)
  let : Qc (Qa ℝ (Fin n)) S.Point := S.chartedSpace
  exact M08.scalarCurvature_abs_le_tensorNorm
    (G.wC.at1 (G.e9.rW q)) (aOx G.slices q)
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
noncomputable def aFz (s : ℝ) : ℝ :=
  G.e9.q8.inner (p.curve (s ^ 2))
    ((2 * s) • p.zP (s ^ 2)) ((2 * s) • p.zP (s ^ 2))
noncomputable def cbn (s : ℝ) : ℝ :=
  2 * s ^ 2 * afA G.wC (p.curve (s ^ 2))
theorem lxN :
    ag5 G p = ∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
      cbn p s + (1 / 2 : ℝ) * aFz p s := by
  rw [lxJ p]
  apply intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_le_sqrt p.ad4.le)
  intro s hs
  have bz1 := (Real.sqrt_nonneg τ₁).trans hs.1.le
  simp only [cbn, aFz, a0I,
    aD5, Real.sqrt_sq bz1, map_smul, smul_apply, smul_eq_mul]
  ring
theorem o10
    (j5 : aaM.{u} n) {C : ℝ} (hC : 0 ≤ C)
    (hscalar : ∀ s ∈ nU τ₁ τ₂,
      -C ≤ afA G.wC (p.curve (s ^ 2))) :
    (∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aFz p s) ≤
      2 * ag5 G p +
        4 * τ₂ * C * (Real.sqrt τ₂ - Real.sqrt τ₁) := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have aQh : ContinuousOn (cbn p) (nU τ₁ τ₂) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul
      (H.bdO.continuous.comp_continuousOn (cug p))
  have hle := Real.sqrt_le_sqrt p.ad4.le
  have hp : IntervalIntegrable (cbn p) MeasureTheory.volume
      (Real.sqrt τ₁) (Real.sqrt τ₂) := aQh.intervalIntegrable_of_Icc hle
  have hk : IntervalIntegrable (aFz p) MeasureTheory.volume
      (Real.sqrt τ₁) (Real.sqrt τ₂) := d9k p j5
  have jG : ∀ s ∈ Icc (Real.sqrt τ₁) (Real.sqrt τ₂),
      -(2 * τ₂ * C) ≤ cbn p s := by
    intro s hs
    have ht := (c1y p hs).2
    have hR := mul_le_mul_of_nonneg_left (hscalar s hs) (by positivity : 0 ≤ 2 * s ^ 2)
    have hc := mul_le_mul_of_nonneg_right ht hC
    dsimp only [cbn]
    nlinarith
  have hi := intervalIntegral.integral_mono_on hle
    (intervalIntegrable_const (c := -(2 * τ₂ * C))) hp jG
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  have ha := lxN p
  rw [intervalIntegral.integral_add hp (hk.const_mul (1 / 2)),
    intervalIntegral.integral_const_mul] at ha
  linarith
theorem vJH
    (j5 : aaM.{u} n) {δ C : ℝ}
    (hτ : τ₂ ≤ δ) (hC : 0 ≤ C)
    (kq : ∀ q : G.Point, G.e9.rW q ∈ Icc (T - δ) T →
      bfH G.wC q ≤ C) :
    (∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aFz p s) ≤
      2 * ag5 G p +
        4 * τ₂ * ((n : ℝ) ^ 2 * C) * (Real.sqrt τ₂ - Real.sqrt τ₁) := by
  apply o10 p j5 (mul_nonneg (sq_nonneg _) hC)
  intro s hs
  have ht := c1y p hs
  have htime : G.e9.rW (p.curve (s ^ 2)) ∈ Icc (T - δ) T := by
    rw [p.ay6 _ ht]
    exact ⟨sub_le_sub_left (ht.2.trans hτ) T,
      sub_le_self _ (p.akW.trans ht.1)⟩
  exact (abs_le.mp ((vJG (p.curve (s ^ 2))).trans
    (mul_le_mul_of_nonneg_left (kq _ htime) (sq_nonneg _)))).1
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  (R : agU G p)
theorem vAr (jo : kD.{u})
    (P : Fin n → ∀ s, G.Horizontal (R.curve s))
    (hP : ∀ i, bFV R (Real.sqrt a) (Real.sqrt b) (P i))
    (EP : ∀ i, ahK G R.curve (nU a b) (P i))
    {s : ℝ} (hs : s ∈ nU a b)
    (horth : ∀ i j, G.e9.q8.inner (R.curve s) (P i s) (P j s) =
      if i = j then 1 else 0) :
    let q := aOx G.slices (R.curve s)
    let D := G.wC.at1 (G.e9.rW (R.curve s))
    (∑ i, aIn R (bmN (EP i))
      (bmN (EP i)) s) =
      ((n : ℝ) - 4 * s * (s - Real.sqrt a) *
        afA G.wC (R.curve s) +
        (s - Real.sqrt a) ^ 2 * (4 * s ^ 2 * D.z6 q +
          2 * s ^ 2 * D.laplacian D.aF q -
            arB G.wC (R.curve s) (R.zP s)
              (R.zP s))) / (Real.sqrt b - Real.sqrt a) ^ 2 := by
  obtain ⟨e, he⟩ := ltU (R.curve s) (fun i => P i s) horth
  let W : Fin n → G.Horizontal (R.curve s) := fun i =>
    as7 G R.curve (nU a b)
      (cA1 (Real.sqrt a) (Real.sqrt b) (P i))
      (bmN (EP i)) s
  have hW (i : Fin n) (v : G.Horizontal (R.curve s)) :
      G.e9.q8.inner (R.curve s) (W i) v =
        (1 / (Real.sqrt b - Real.sqrt a)) *
          G.e9.q8.inner (R.curve s) (e i) v -
        2 * s * ((s - Real.sqrt a) / (Real.sqrt b - Real.sqrt a)) *
          arB G.wC (R.curve s) (e i) v := by
    rw [he]
    have h := oXH (hP i) (EP i) hs v
    exact h.trans (by ring)
  have h := vxi R jo s e
    (by simpa only [he] using horth) ((s - Real.sqrt a) / (Real.sqrt b - Real.sqrt a))
    (1 / (Real.sqrt b - Real.sqrt a)) W hW
  have hd : Real.sqrt b - Real.sqrt a ≠ 0 :=
    sub_ne_zero.mpr (Real.sqrt_lt_sqrt p.akW p.ad4).ne'
  calc
    _ = (n : ℝ) * (1 / (Real.sqrt b - Real.sqrt a)) ^ 2 -
        4 * s * ((s - Real.sqrt a) / (Real.sqrt b - Real.sqrt a)) *
          (1 / (Real.sqrt b - Real.sqrt a)) *
            afA G.wC (R.curve s) +
        ((s - Real.sqrt a) / (Real.sqrt b - Real.sqrt a)) ^ 2 *
          (4 * s ^ 2 *
            (G.wC.at1 (G.e9.rW (R.curve s))).z6
              (aOx G.slices (R.curve s)) +
            2 * s ^ 2 *
              (G.wC.at1 (G.e9.rW (R.curve s))).laplacian
              (G.wC.at1 (G.e9.rW (R.curve s))).aF
              (aOx G.slices (R.curve s)) -
            arB G.wC (R.curve s) (R.zP s)
              (R.zP s)) := by
      simpa only [he, aIn, cA1, W] using h
    _ = _ := by
      field_simp [hd]
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators ENNReal
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private theorem lG0 (g : RiemannianMetric n M)
    (hcomplete : mC g) (x : M) (r : ℝ) :
    Ql (closure (g.ball x r)) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qm (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  apply (g.aEl hcomplete x r).of_isClosed_subset
    isClosed_closure
  apply closure_minimal
  · intro y hy
    exact le_of_lt (show g.edist x y < ENNReal.ofReal r from hy)
  · exact isClosed_le (continuous_const.edist continuous_id) continuous_const
end PoincareMT.RiemannianMetric
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [SecondCountableTopology M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
private theorem wm4
    (hC : ai0.{u}) (F : bY n M J) (C : Set M)
    {a b δ K : ℝ} (hab : a < b) (hJ : Icc a b ⊆ J) (hδ : 0 < δ)
    (hcomplete : mC (F.metric a))
    (hbound : ∀ t ∈ Icc a b, ∀ x ∈ C, (F.connection t).iQ x ≤ K)
    (hball : ∀ x ∈ C, (F.metric a).ball x 1 ⊆ C)
    (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc (a + δ) b, ∀ x ∈ C,
      (F.connection t).aah k x ≤ D := by
  let K₀ := max K 1
  have hK₀ : 0 < K₀ := lt_of_lt_of_le (by norm_num) (le_max_right K 1)
  have hT : 0 < b - a := sub_pos.mpr hab
  have hα : 0 < (b - a) * K₀ := mul_pos hT hK₀
  obtain ⟨D, aNG, axL⟩ := hC.bfE n k K₀ ((b - a) * K₀) 1
    hK₀ hα (by norm_num)
  have hshift : (fun t : ℝ => t + a) '' Icc 0 (b - a) ⊆ J := by
    rintro _ ⟨t, ht, rfl⟩
    apply hJ
    constructor <;> linarith [ht.1, ht.2]
  have hne : (Icc (0 : ℝ) (b - a)).Nontrivial :=
    ⟨0, ⟨le_rfl, hT.le⟩, b - a, ⟨hT.le, le_rfl⟩, (ne_of_gt hT).symm⟩
  let Ft := F.translate a hshift ordConnected_Icc hne
  have uj : b - a ≤ ((b - a) * K₀) / K₀ := by
    rw [mul_div_cancel_right₀ _ (ne_of_gt hK₀)]
  refine ⟨D / δ ^ ((k : ℝ) / 2), by positivity, ?_⟩
  intro t ht x hxC
  have hcompact : Ql (closure ((Ft.metric 0).ball x 1)) := by
    simpa only [Ft, translate, zero_add] using
      (F.metric a).lG0 hcomplete x 1
  have kq : ∀ s ∈ Icc 0 (b - a), ∀ y ∈ (Ft.metric 0).ball x 1,
      (Ft.connection s).iQ y ≤ K₀ := by
    intro s hs y hy
    have hy' : y ∈ (F.metric a).ball x 1 := by
      simpa only [Ft, translate, zero_add] using hy
    exact (hbound (s + a) (by constructor <;> linarith [hs.1, hs.2]) y
      (hball x hxC hy')).trans
      (le_max_left _ _)
  have ht' : t - a ∈ Ioc 0 (b - a) := by constructor <;> linarith [ht.1, ht.2]
  have hx : x ∈ (Ft.metric 0).ball x (1 / 2) := by
    simp [RiemannianMetric.ball, RiemannianMetric.edist,
      Manifold.riemannianEDist_self]
  have h := axL M (b - a) hT uj Ft x hcompact kq (t - a) ht' x hx
  change (F.connection (t - a + a)).aah k x ≤ _ at h
  rw [sub_add_cancel] at h
  apply h.trans
  apply div_le_div_of_nonneg_left aNG.le (Real.rpow_pos_of_pos hδ _)
  exact Real.rpow_le_rpow hδ.le (by linarith [ht.1]) (by positivity)
theorem ioz
    (hC : ai0.{u}) (F : bY n M J)
    {a b δ K : ℝ} (hab : a < b) (hJ : Icc a b ⊆ J) (hδ : 0 < δ)
    (hcomplete : mC (F.metric a))
    (hbound : ∀ t ∈ Icc a b, ∀ x : M, (F.connection t).iQ x ≤ K)
    (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (a + δ) b, ∀ x : M,
      (F.connection t).aah k x ≤ C := by
  obtain ⟨C, hCpos, hderiv⟩ :=
    F.wm4 hC univ hab hJ hδ
      hcomplete (fun t ht x _ => hbound t ht x) (fun _ _ _ _ => trivial) k
  exact ⟨C, hCpos, fun t ht x => hderiv t ht x (mem_univ x)⟩
theorem wmF
    (hC : ai0.{u}) (F : bY n M J)
    {a b δ K : ℝ} (hab : a < b) (hJ : Icc a b ⊆ J) (hδ : 0 < δ)
    (hcomplete : mC (F.metric a))
    (hbound : ∀ t ∈ Icc a b, ∀ x : M, (F.connection t).iQ x ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (a + δ) b, ∀ x : M, ∀ j ≤ 2,
      (F.connection t).aah j x ≤ C := by
  obtain ⟨C₀, hC₀, h₀⟩ := F.ioz
    hC hab hJ hδ hcomplete hbound 0
  obtain ⟨C₁, hC₁, h₁⟩ := F.ioz
    hC hab hJ hδ hcomplete hbound 1
  obtain ⟨C₂, hC₂, h₂⟩ := F.ioz
    hC hab hJ hδ hcomplete hbound 2
  refine ⟨C₀ + C₁ + C₂, by positivity, ?_⟩
  intro t ht x j hj
  interval_cases j <;> linarith [h₀ t ht x, h₁ t ht x, h₂ t ht x]
end PoincareMT.bY
namespace Poincare.bY.ad8
open PoincareMT
end Poincare.bY.ad8
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [ConnectedSpace M] [T3Space M]
  [SecondCountableTopology M]
set_option backward.isDefEq.respectTransparency false in
theorem y4D {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hL : an6 F T iE) (p : M)
    (G : alj F T iE p)
    (τ : ℝ) (hτ : 0 < τ) (hmax : τ < iE) :
    ∃ U : Set M, IsOpen U ∧ Dense U ∧ Set.Nonempty U ∧
      ∀ q ∈ U, Nonempty (aZQ F T iE p q τ) := by
  let U : Set M := (fun q : M ↦ (q, τ)) ⁻¹' G.cBb
  have hUopen : IsOpen U := by
    change IsOpen ((fun q : M ↦ (q, τ)) ⁻¹' G.aJi.target)
    exact G.aJi.open_target.preimage (continuous_id.prodMk continuous_const)
  let S : Set M := {q : M | ∃ Z : Qd (𝓡 n) p,
      (Z, τ) ∈ G.toapa.ahS ∧
      G.toapa.gamma Z τ = q}
  have qfp : Dense S := y6M F jo T iE aaJ
    ko acn hL p G.toapa τ hτ hmax
  have hSU : S ⊆ U := by
    intro q hq
    obtain ⟨Z, hreg, j6⟩ := hq
    have hsrc : (Z, τ) ∈ G.aJi.source := by
      rw [G.cuh]
      exact hreg
    have htarget : G.aJi (Z, τ) ∈ G.aJi.target :=
      G.aJi.map_source hsrc
    change (q, τ) ∈ G.cBb
    rw [← j6, ← G.cgM (Z, τ)]
    exact htarget
  have y6N : Dense U := qfp.mono hSU
  have y6O : U.Nonempty := by
    obtain ⟨q, hq⟩ := qfp.nonempty
    exact ⟨q, hSU hq⟩
  refine ⟨U, hUopen, y6N, y6O, ?_⟩
  intro q hq
  exact ⟨G.cBc (q, τ) hq⟩
end PoincareMT.xT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff
namespace PoincareMT.je
open Proofs.je M36 rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem pJW (k c : ℝ) (B : abl)
    (theta : aZ) (r : ℝ) :
    amj
        (fun z v w => k * awJ 1 c B z v w) theta r =
      fun p => k • amj B theta (r + c) p := by
  funext p
  apply cg4
  intro i j
  simp only [amj, bMn,
    smul_apply, smul_eq_mul, vh,
    awJ, ayO, bDr,
    Prod.fst_add, Prod.snd_add]
  congr 2 <;> simp [add_assoc]
theorem xCk {k : ℝ} (hk : k ≠ 0) (u : ℝ) :
    (fun p : E => k • apG (u / k) p -
      apG u p) =
        fun p => (k - 1) • asv p := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [apG, add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp
  ring
theorem xzP {k sigma omega : ℝ}
    (a5f : 0 ≤ omega) (iwC : omega ≤ 1)
    (oO : sigma ≤ omega / 2) (gHR : sigma ≤ 1 / 4)
    (hk : |k - 1| ≤ sigma) :
    k ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧
      MapsTo (fun u : ℝ => u / k) (Icc (-1 : ℝ) 0) (Icc (-1 - omega) 0) := by
  have hkl := (abs_le.mp hk).1
  have hku := (abs_le.mp hk).2
  have fXN : k ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    constructor <;> linarith only [hkl, hku, gHR]
  have iwo : 0 < k := by linarith only [fXN.1]
  have xDW : 0 ≤ sigma := (abs_nonneg _).trans hk
  have ad7 : 1 ≤ (1 + omega) * k := by
    have h1 := mul_le_mul_of_nonneg_left hkl (by linarith only [a5f] : 0 ≤ 1 + omega)
    have h2 := mul_le_mul_of_nonneg_left iwC xDW
    nlinarith only [h1, h2, oO]
  refine ⟨fXN, ?_⟩
  intro u hu
  constructor
  · apply (le_div_iff₀ iwo).mpr
    nlinarith only [hu.1, ad7]
  · exact div_nonpos_of_nonpos_of_nonneg hu.2 iwo.le
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff BigOperators Topology
universe u
namespace PoincareMT.je
open Proofs.je nD rH
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xBv
    {M : Type u} [TopologicalSpace M] [ChartedSpace E₃ M]
    [IsManifold (𝓡 3) ∞ M] [T3Space M]
    {T gamma : ℝ} (hT : 0 < T) (kN : 0 < gamma)
    (F : bY 3 M (Icc 0 T))
    {g : RiemannianMetric 3 M} (N : d9 g) (oQ : N.epsilon = 2 * gamma)
    {v H0 : ℝ} (hv : v ∈ Icc 0 T) (hH0 : 0 < H0)
    (acg : aiP gamma (Icc (-v * H0) 0)
      (fun u p a b => H0 *
        oP (F.metric (v + u / H0)) N.cO p a b))
    {nu : ℝ} (hnu : 0 < nu) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc 0 T, ∀ H c : ℝ,
      |s - v| < delta → |H - H0| < delta → |c| < delta →
      0 < H ∧ H ≤ H0 + 1 ∧
      (∀ r ∈ Icc (-(3 * gamma)⁻¹) (3 * gamma)⁻¹,
        r + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∧
      ∀ w ∈ Icc (0 : ℝ) 1,
        let u := -H * s * (1 - w)
        let u0 := -H0 * v * (1 - w)
        let B : abl := fun p a b => H * awJ 1 c
          (oP (F.metric (s * w)) N.cO) p a b
        let C := eU4 u u0 (fun p a b => H0 *
          awJ 1 c
            (oP (F.metric (v * w)) N.cO) p a b)
        akJ (3 * gamma) C ∧
        (∀ z : e8, z.2 ∈ Ioo (-(3 * gamma)⁻¹) (3 * gamma)⁻¹ →
          ah1 u C (Nat.floor (3 * gamma)⁻¹) z ≤ 2 * gamma ^ 2) ∧
        ∀ q : aZ, ∀ r ∈ Ioo (-(3 * gamma)⁻¹) (3 * gamma)⁻¹,
          ∀ j ≤ Nat.floor (3 * gamma)⁻¹, ∀ a b : Fin 3,
            ‖iteratedFDeriv ℝ j (fun y => vh B (chartAt E₂ q) y a b -
              vh C (chartAt E₂ q) y a b) (0, r)‖ ≤ nu := by
  have dPx : 0 < 3 * gamma := by positivity
  have hinv : (3 * gamma)⁻¹ < N.epsilon⁻¹ :=
    (inv_lt_inv₀ dPx N.epsilon_pos).mpr (by rw [oQ]; linarith)
  obtain ⟨R, xBw, lY2⟩ := exists_between hinv
  let m := Nat.floor (3 * gamma)⁻¹
  have hm : m ≤ Nat.floor N.epsilon⁻¹ := Nat.floor_mono hinv.le
  obtain ⟨eVb, b5b, zQ⟩ := xzi m
  obtain ⟨Z, hZ, acN⟩ := xBe m
  obtain ⟨iwH, lY3, oq⟩ := xBf
    hT F N lY2 hv hH0 m hm (half_pos hnu)
  let L := H0 + 1 + v
  have hL : 0 < L := by dsimp only [L]; linarith only [hH0, hv.1]
  let D := min eVb (nu / (2 * (Z + 1)))
  have hD : 0 < D := lt_min b5b (div_pos hnu (by positivity))
  let delta := min iwH (min (R - (3 * gamma)⁻¹) (D / (L + 1)))
  have hdelta : 0 < delta := lt_min lY3
    (lt_min (sub_pos.mpr xBw) (div_pos hD (by positivity)))
  have pJJ : delta ≤ iwH := min_le_left _ _
  have d6O : delta ≤ R - (3 * gamma)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have lY4 : (L + 1) * delta ≤ D := by
    have h := (le_div_iff₀ (by positivity : 0 < L + 1)).mp
      ((min_le_right _ _).trans (min_le_right _ _) : delta ≤ D / (L + 1))
    change delta * (L + 1) ≤ D at h
    simpa only [mul_comm delta (L + 1)] using h
  have hZD : Z * D ≤ nu / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (Z + 1))).mp
      (min_le_right eVb (nu / (2 * (Z + 1))))
    change D * (2 * (Z + 1)) ≤ nu at h
    nlinarith only [h, hD]
  refine ⟨delta, hdelta, ?_⟩
  intro s hs H c hsv fnl hc
  obtain ⟨hH, hHL, iJ⟩ := oq s hs H (hsv.trans_le pJJ) (fnl.trans_le pJJ)
  have hshift (r : ℝ) (hr : r ∈ Icc (-(3 * gamma)⁻¹) (3 * gamma)⁻¹) :
      r + c ∈ Ioo (-R) R := by
    apply abs_lt.mp
    have xBx : |r| ≤ (3 * gamma)⁻¹ := abs_le.mpr hr
    exact (abs_add_le r c).trans_lt (by linarith only [xBx, hc, d6O])
  have hdom (r : ℝ) (hr : r ∈ Icc (-(3 * gamma)⁻¹) (3 * gamma)⁻¹) :
      r + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨(neg_lt_neg lY2).trans (hshift r hr).1, (hshift r hr).2.trans lY2⟩
  have fcS : N.epsilon⁻¹ ≤ gamma⁻¹ := inv_anti₀ kN (by rw [oQ]; linarith)
  have pJK (r : ℝ) (hr : r ∈ Ioo (-(3 * gamma)⁻¹) (3 * gamma)⁻¹) :
      r + c ∈ Ioo (-gamma⁻¹) gamma⁻¹ :=
    ⟨(neg_le_neg fcS).trans_lt (hdom r ⟨hr.1.le, hr.2.le⟩).1,
      (hdom r ⟨hr.1.le, hr.2.le⟩).2.trans_le fcS⟩
  refine ⟨hH, hHL, hdom, ?_⟩
  intro w hw
  let u := -H * s * (1 - w)
  let u0 := -H0 * v * (1 - w)
  have hu : u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hH.le) hs.1) (sub_nonneg.mpr hw.2)
  have hu0 : u0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hH0.le) hv.1) (sub_nonneg.mpr hw.2)
  have pJL : u0 ∈ Icc (-v * H0) 0 := by
    refine ⟨?_, hu0⟩
    dsimp only [u0]
    nlinarith only [mul_nonneg (mul_nonneg hH0.le hv.1) hw.1]
  have lB : v + u0 / H0 = v * w := by dsimp only [u0]; field_simp; ring
  have pJM : |u - u0| ≤ D :=
    (xBy hH hHL hv.1 hsv.le fnl.le hw).trans
      ((mul_le_mul_of_nonneg_right (by linarith : L ≤ L + 1) hdelta.le).trans lY4)
  let raw : abl := fun p a b => H *
    oP (F.metric (s * w)) N.cO p a b
  let fXU : abl := fun p a b => H0 *
    oP (F.metric (v * w)) N.cO p a b
  let B := awJ 1 c raw
  let B0 := awJ 1 c fXU
  let C := eU4 u u0 B0
  let linear (time scale : ℝ) : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun p =>
    let A : V →L[ℝ] E₃ := mfderiv Ic (𝓡 3) N.cO p
    let G : E₃ →L[ℝ] E₃ →L[ℝ] ℝ := (F.metric time).inner (N.cO p)
    scale • G.bilinearComp A A
  have z8 : akJ N.epsilon raw :=
    (b2g
      (F.metric (s * w)) N.acz).const_mul
  have dPl : acF gamma u0 fXU := by
    obtain ⟨hf, b, hb, hbound⟩ := acg
    refine ⟨?_, b, hb, ?_⟩
    · simpa only [fXU, lB] using hf u0 pJL
    · intro z hz
      simpa only [fXU, lB] using hbound u0 pJL z hz
  have aHj : akJ (3 * gamma) B :=
    jUb (fun r hr => hdom r ⟨hr.1.le, hr.2.le⟩)
      (linear (s * w) H) z8
  have pJN : akJ (3 * gamma) B0 :=
    jUb pJK (linear (v * w) H0) dPl.1
  have bPr : akJ (3 * gamma) C :=
    xzg pJN
  change akJ (3 * gamma) C ∧
    (∀ z, z.2 ∈ Ioo (-(3 * gamma)⁻¹) (3 * gamma)⁻¹ →
      ah1 u C m z ≤ 2 * gamma ^ 2) ∧
    ∀ q r, r ∈ Ioo (-(3 * gamma)⁻¹) (3 * gamma)⁻¹ → ∀ j ≤ m, ∀ a b,
      ‖iteratedFDeriv ℝ j (fun y => vh B (chartAt E₂ q) y a b -
        vh C (chartAt E₂ q) y a b) (0, r)‖ ≤ nu
  refine ⟨bPr, ?_, ?_⟩
  · intro z hz
    have hz0 : (ayO 1 c z).2 ∈ Ioo (-gamma⁻¹) gamma⁻¹ := by
      simpa only [ayO, one_mul] using pJK z.2 hz
    have horder : m ≤ Nat.floor gamma⁻¹ := Nat.floor_mono (hinv.le.trans fcS)
    obtain ⟨b, hb, hbound⟩ := dPl.2
    have hbase := (nD.dbl (hu0.trans_lt zero_lt_one)
      fXU horder (ayO 1 c z)).trans (hbound _ hz0)
    have hax := pId
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num) hu0 (show (0 : ℝ) < 1 / 3 by norm_num)
      c (linear (v * w) H0) dPl.1 m z hz0
    norm_num only [one_pow, sub_self, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero] at hax
    have hC := zQ hu hu0 (pJM.trans (min_le_left _ _)) B0 z
    change ah1 u0 B0 m z ≤
      (4 / 3 : ℝ) * ah1 u0 fXU m (ayO 1 c z) at hax
    change ah1 u C m z ≤
      (3 / 2 : ℝ) * ah1 u0 B0 m z at hC
    nlinarith only [hbase, hb, hax, hC]
  · intro q r hr j hj a b
    let f : V → ℝ := fun y => vh B (chartAt E₂ q) y a b -
      vh B0 (chartAt E₂ q) y a b
    let g' : V → ℝ := fun y => ab6 u (chartAt E₂ q) y a b -
      ab6 u0 (chartAt E₂ q) y a b
    have heq : (fun y => vh B (chartAt E₂ q) y a b -
        vh C (chartAt E₂ q) y a b) = fun y => f y - g' y := by
      funext y
      simp only [C, pIN, f, g']
      ring
    have hmem : (0, r) ∈ (chartAt E₂ q).target ×ˢ Ioo (-(3 * gamma)⁻¹) (3 * gamma)⁻¹ := by
      refine ⟨?_, hr⟩
      rw [bfL]
      trivial
    have hnhds := ((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hmem
    have hf : ContDiffAt ℝ ∞ f (0, r) :=
      ((aHj q a b).contDiffAt hnhds).sub ((pJN q a b).contDiffAt hnhds)
    have hg : ContDiffAt ℝ ∞ g' (0, r) :=
      (fUV u q a b).contDiffAt.sub
        (fUV u0 q a b).contDiffAt
    have hV8 : ‖iteratedFDeriv ℝ j f (0, r)‖ < nu / 2 := by
      change ‖iteratedFDeriv ℝ j (fun y =>
        vh (awJ 1 c raw) (chartAt E₂ q) y a b -
        vh (awJ 1 c fXU) (chartAt E₂ q) y a b)
        (0, r)‖ < nu / 2
      rw [xBz]
      exact iJ w hw q (r + c) (Ioo_subset_Icc_self (hshift r ⟨hr.1.le, hr.2.le⟩)) j hj a b
    have d7U : ‖iteratedFDeriv ℝ j g' (0, r)‖ ≤ nu / 2 :=
      (acN u u0 q r j hj a b).trans
        ((mul_le_mul_of_nonneg_left pJM hZ).trans hZD)
    rw [heq, fun_iteratedFDeriv_sub_apply
      (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top))]
    exact (norm_sub_le _ _).trans (by linarith only [hV8, d7U])
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem cvd.l0s
    {F : uO.{u}} {G : boH F}
    {C : l5.{u}} [CompactSpace C.carrier]
    {aMI : RiemannianMetric 3 C.carrier} {center : C.carrier}
    {origin T A h c mu theta : ℝ}
    (Q : cvd G C aMI center origin T A h c mu theta)
    (j5 : aaM.{u} 3)
    (hmu : 0 < mu) (hA : 0 < A) (hh : 0 < h) (hc : 0 < c) (lX : theta < 1)
    {budget a tau foP : ℝ} (eVq : 0 ≤ budget) (ha : 0 < a)
    (kH : budget / Real.sqrt a < mu * A ^ 2 / 4)
    (htop : budget / Real.sqrt a < -(c / 2) * (Real.log (1 - theta) + Real.log 2))
    (bCO : foP < c / (2 * h ^ 2))
    {x y : G.toacL.Point} (p : zH G.toacL T 0 tau x y)
    (hscalar : ∀ s ∈ Icc 0 tau, s ≤ a →
      afA G.toacL.wC (p.curve s) ≤ foP)
    (aed : (∫ t in 0..tau, Real.sqrt t * bwk p t) ≤ budget)
    {b : ℝ} (hb : b ∈ Icc 0 tau)
    (w : (G.realization.oZ.interval
      (ap5 origin (h⁻¹ ^ 2) Q.cylinder.iO Q.interval)).Point ×
        Q.source)
    (hinner : w.2.val ∈ aMI.ball center (A * h / 2))
    (fnE : (w.1.val - origin) / h ^ 2 ≤ 1 / 2) :
    p.curve b ≠ ato G.realization Q.cylinder w := by
  by_cases hba : b ≤ a
  · intro heq
    have nW := Q.pYw hh hc lX w
    rw [← heq] at nW
    exact (not_lt_of_ge (nW.trans (hscalar b hb hba))) bCO
  · have hab : a < b := lt_of_not_ge hba
    exact Q.yiA j5 hmu hA hh hc lX eVq ha kH htop
      bCO p (hscalar a ⟨ha.le, hab.le.trans hb.2⟩ le_rfl) aed
      ⟨hab, hb.2⟩ w hinner fnE
theorem ddF.pLU
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {G : boH H.generalized}
    {origin T A h c mu theta : ℝ} {center : (F.slice origin).carrier}
    (Q : cvd G (F.slice origin) (F.metric origin) center
      origin T A h c mu theta)
    [CompactSpace (F.slice origin).carrier]
    (D : ddF H Q) (j5 : aaM.{u} 3)
    (hmu : 0 < mu) (hA : 0 < A) (hh : 0 < h) (hc : 0 < c) (lX : theta < 1)
    {budget a tau foP : ℝ} (eVq : 0 ≤ budget) (ha : 0 < a)
    (kH : budget / Real.sqrt a < mu * A ^ 2 / 4)
    (htop : budget / Real.sqrt a < -(c / 2) * (Real.log (1 - theta) + Real.log 2))
    (bCO : foP < c / (2 * h ^ 2))
    {x z : G.toacL.Point} (p : zH G.toacL T 0 tau x z)
    (hscalar : ∀ s ∈ Icc 0 tau, s ≤ a →
      afA G.toacL.wC (p.curve s) ≤ foP)
    (aed : (∫ t in 0..tau, Real.sqrt t * bwk p t) ≤ budget)
    {b : ℝ} (hb : b ∈ Ioc 0 tau) (lB : T - b = origin)
    (horigin : origin ∈ H.generalized.interval)
    (y : (H.generalized.slice origin).carrier)
    (hy : H.history.forward origin horigin y ∈ (F.metric origin).ball center (A * h / 2)) :
    p.curve b ≠ (⟨origin, y⟩ : H.generalized.point) := by
  intro heq
  obtain ⟨width, oT, iJ⟩ := D.pMX H Q hA hh horigin y hy
  rw [← heq] at iJ
  obtain ⟨r, hr, w, hinner, aBW, hw⟩ := pMY G p
    le_rfl hb.1 hb.2 oT lB iJ
  exact Q.l0s j5 hmu hA hh hc lX eVq ha
    kH htop bCO p hscalar aed ⟨hr.1.le, hr.2.le.trans hb.2⟩
    w hinner aBW hw.symm
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
theorem ylM
    (P : aBn.{u}) (P44 : aqZ.{u})
    (S : afB.{u}) (p : afC S.constants)
    (hp : S.avL p) {B c theta A eta nO : ℝ}
    (hB : 1 ≤ B) (baZ : bcJ S ≤ B) (hc : 0 < c)
    (lX : 0 < theta) (chP : theta < 1)
    (hA : S.n5.s9.radius + 5 < A) (jh : 0 < eta)
    (hr : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i))
    (hbound : ∀ (F : kW.{u}) (_hinitial : F.n5 = S.n5)
      (model : anL F.n5),
      HEq model S.apM.agW.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A),
      atT F model A eta e initial.chart →
      0 < F.parameters.h t → ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ x ∈ F.n5.metric.ball 0 A,
        c / (2 * (1 - s) * (F.parameters.h t) ^ 2) ≤
          (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
            (e.forward s hs (initial.chart x))) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
      (∀ (F : kW.{u}) (O : adG F)
        (inputs : a4C p nO cutoff F O),
        cCv p O inputs.old A eta theta) ∧
      foT.{u} p nO cutoff (cCw B nO) := by
  have agt : 0 < A := by linarith [S.n5.s9.radius_pos]
  obtain ⟨pZD, ylN, cCo, lMR⟩ :=
    l0j S p hp nO hr akr A eta theta
      agt jh lX chP
  let cutoff := min pZD (bwj p.setup.epsilon c nO)
  have aix : 0 < cutoff :=
    lt_min ylN (gIh p.setup.epsilon_pos hc hr)
  have pZE : cutoff ≤ pZD := min_le_left _ _
  have hfloor : cutoff ≤ bwj p.setup.epsilon c nO := min_le_right _ _
  have adh (F : kW.{u}) (O : adG F)
      (inputs : a4C p nO cutoff F O) :
      cCv p O inputs.old A eta theta := by
    let larger := inputs.cb3 pZE
    exact lMR F O larger.b62 larger.old larger.admissible
      larger.amQ larger.scales larger.canonical larger.overlap
  refine ⟨cutoff, aix, pZE.trans cCo, adh, ?_⟩
  apply ylx P P44 S p hp hB baZ hc
    hr akr hfloor
  intro F O inputs t hT hn ht hstart i
  have z5 : F.n5 = S.n5 := by
    rw [inputs.old.alW, hp.ayk, S.brb]
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq : HEq (O.aUS inputs.old.alW).anT
      S.apM.agW.flow :=
    (b2q O inputs.old.alW).trans bjw
  have hAF : F.n5.s9.radius + 5 < A := by
    rw [z5]
    exact hA
  apply fm5
    (O.aUS inputs.old.alW) hT i lX hAF ht.2
    (fun J U e initial comparison => hbound F z5 _ oq t hT hn i
      J U e initial comparison
        (F.parameters.h_pos t (F.ao7 (F.aiI hT))))
  exact adh F O inputs t hT ht hstart i
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal
universe u v
namespace PoincareMT.M09
export PoincareMT.xT (fiE)
end PoincareMT.M09
namespace PoincareMT.Proofs.wI
private theorem ymZ
    {n : ℕ} {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {ι : Type v} [Finite ι] {f : M → ℝ} {g : ι → M → ℝ}
    {q : M} {N : Set M} (hN : N ∈ 𝓝 q)
    (j4 : ∀ z ∈ N, ∀ i, f z ≤ g i z)
    (cek : ∀ z ∈ N, ∃ i, f z = g i z)
    (hsm : ∀ i, ContMDiffAt (𝓡 n) (𝓘(ℝ, ℝ)) 1 (g i) q) :
    ∃ S : Set (Qa ℝ (Fin n)), IsOpen S ∧ extChartAt (𝓡 n) q q ∈ S ∧
      S ⊆ (extChartAt (𝓡 n) q).target ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (f ∘ (extChartAt (𝓡 n) q).symm) S := by
  let e := extChartAt (𝓡 n) q
  have jU (i : ι) : Qj ℝ 1 (g i ∘ e.symm) (e q) := by
    have h := (contMDiffAt_iff.mp (hsm i)).2
    simpa only [e, writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_def,
      PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe, range_id,
      contDiffWithinAt_univ] using h
  have fCx : e.target ∩ e.symm ⁻¹' N ∈ 𝓝 (e q) := by
    apply inter_mem (extChartAt_target_mem_nhds (I := 𝓡 n) q)
    have hN' : N ∈ 𝓝 (e.symm (e q)) := by
      simpa only [e, extChartAt_to_inv] using hN
    exact (continuousAt_extChartAt_symm (I := 𝓡 n) q).preimage_mem_nhds hN'
  obtain ⟨S, hS, hqS, hSsub, K, zO⟩ :=
    ymP fCx
      (fun z hz i => j4 (e.symm z) hz.2 i)
      (fun z hz => cek (e.symm z) hz.2) jU
  exact ⟨S, hS, hqS, fun _ hz => (hSsub hz).1, K, zO⟩
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T tau : ℝ} {x : G.Point}
theorem ym0
    (LG : bmH G)
    (E : acB G T x) (kB : 0 < tau)
    (q0 : (G.slices (T - tau)).Point)
    {A : Set (G.slices (T - tau)).Point} (hA : IsOpen A)
    {B : Set (G.Horizontal x)} (hB : Ql B)
    (hBD : ∀ Z ∈ B, (Z, Real.sqrt tau) ∈ E.domain)
    (c3m : ∀ Z (hZB : Z ∈ B),
      ajV (E.path Z (Real.sqrt tau) (hBD Z hZB) (Real.sqrt_pos.mpr kB)))
    (hmin : ∀ q ∈ A, ∃ p : zH G T 0 tau x q.val, ajV p)
    (w7 : ∀ q ∈ A, ∀ p : zH G T 0 tau x q.val,
      ajV p → ∃ Z ∈ B,
        EqOn p.curve (fun s => E.gamma Z (Real.sqrt s)) (Icc 0 tau) ∧
        aL4 E tau kB.le q0 Z = q)
    {q : (G.slices (T - tau)).Point} (hq : q ∈ A)
    (aFj : q ∉ aL4 E tau kB.le q0 ''
      {Z | ∃ hZ : (Z, Real.sqrt tau) ∈ E.domain,
        ¬ Function.Bijective (E.differential Z (Real.sqrt tau) hZ)}) :
    ∃ S : Set (Qa ℝ (Fin n)), IsOpen S ∧ extChartAt (𝓡 n) q q ∈ S ∧
      S ⊆ (extChartAt (𝓡 n) q).target ∧
      ∃ K : ℝ≥0, LipschitzOnWith K
        ((fun q' : (G.slices (T - tau)).Point => aMx G T 0 tau x q'.val) ∘
          (extChartAt (𝓡 n) q).symm) S := by
  classical
  let metric := G.e9.q8.toRiemannianMetric
  let : Qe (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let : FiniteDimensional ℝ (G.Horizontal x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n)) G.Horizontal x
  let : T2Space (G.Horizontal x) :=
    FiberBundle.t2Space (Qa ℝ (Fin n)) G.Horizontal x
  let f := aL4 E tau kB.le q0
  let D := {Z : G.Horizontal x | (Z, Real.sqrt tau) ∈ E.domain}
  let K := {Z : G.Horizontal x // Z ∈ B ∧ f Z = q}
  have hsm : Qh (𝓘(ℝ, G.Horizontal x)) (𝓡 n) ∞ f D := fun Z hZ =>
    (eyp E kB.le q0 hZ).contMDiffWithinAt
  have hex (i : K) :
      ∃ e : OpenPartialHomeomorph (G.Horizontal x) (G.slices (T - tau)).Point,
        i.val ∈ e.source ∧ e.source ⊆ D ∧ EqOn e f e.source ∧
        Qh (𝓡 n) (𝓘(ℝ, G.Horizontal x)) ∞ e.symm e.target := by
    have hiD := hBD i.val i.property.1
    have hbij : Function.Bijective (E.differential i.val (Real.sqrt tau) hiD) := by
      by_contra hbad
      exact aFj ⟨i.val, ⟨hiD, hbad⟩, i.property.2⟩
    obtain ⟨e, hie, heD, hef, bdi, _⟩ := M09.fiE f D
      (gKm E _) hsm i.val hiD
      ((jYK E kB.le q0 hiD).mpr hbij)
    exact ⟨e, hie, heD, hef, bdi⟩
  choose e hsource heD hef hinv using hex
  have hf : ContinuousOn f B := fun Z hZ =>
    (eyp E kB.le q0 (hBD Z hZ)).continuousAt.continuousWithinAt
  obtain ⟨J, V, hV, hqV, fEh, hcover⟩ :=
    ymQ hB hf q e hsource hef
  let cost (i : J) (z : (G.slices (T - tau)).Point) :=
    E.action ((e i.val).symm z) (Real.sqrt tau)
  have j4 (z : (G.slices (T - tau)).Point) (hz : z ∈ A ∩ V) (i : J) :
      aMx G T 0 tau x z.val ≤ cost i z := by
    obtain ⟨p, hp⟩ := hmin z hz.1
    have htarget := fEh i.val i.property hz.2
    have hsrc := (e i.val).map_target htarget
    have hpoint : f ((e i.val).symm z) = z :=
      (hef i.val hsrc).symm.trans ((e i.val).right_inv htarget)
    have hfinite : btD G T 0 tau x (f ((e i.val).symm z)).val := by
      rw [hpoint]
      exact k6.gzB p hp
    have h := l9W E kB q0 (heD i.val hsrc) hfinite
    change aMx G T 0 tau x (f ((e i.val).symm z)).val ≤ cost i z at h
    rwa [hpoint] at h
  have cek (z : (G.slices (T - tau)).Point) (hz : z ∈ A ∩ V) :
      ∃ i : J, aMx G T 0 tau x z.val = cost i z := by
    obtain ⟨p, hp⟩ := hmin z hz.1
    obtain ⟨Z, hZB, _, hpoint⟩ := w7 z hz.1 p hp
    have hZV : f Z ∈ V := by
      change aL4 E tau kB.le q0 Z ∈ V
      rw [hpoint]
      exact hz.2
    obtain ⟨i, hi, hZi⟩ := hcover Z hZB hZV
    have heq : (e i).symm z = Z :=
      (congrArg (e i).symm ((hef i hZi).trans hpoint)).symm.trans ((e i).left_inv hZi)
    refine ⟨⟨i, hi⟩, ?_⟩
    change aMx G T 0 tau x z.val = E.action ((e i).symm z) (Real.sqrt tau)
    rw [heq]
    have h := l9V E kB q0 (hBD Z hZB) (c3m Z hZB)
    rw [hpoint] at h
    exact h.symm
  have aUe (i : J) : ContMDiffAt (𝓡 n) (𝓘(ℝ, ℝ)) 1 (cost i) q := by
    have hpair : Qh (𝓡 n)
        ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ))) ∞
        (fun z => ((e i.val).symm z, Real.sqrt tau)) (e i.val).target :=
      (hinv i.val).prodMk contMDiffOn_const
    have ha := (LG.exponential.dRW T x E).1.comp hpair
      (fun z hz => ⟨heD i.val ((e i.val).map_target hz), Real.sqrt_pos.mpr kB⟩)
    exact ((ha q (fEh i.val i.property hqV)).contMDiffAt
      ((e i.val).open_target.mem_nhds (fEh i.val i.property hqV))).of_le (by simp)
  exact ymZ ((hA.inter hV).mem_nhds ⟨hq, hqV⟩)
    j4 cek aUe
theorem ym1
    (jo : kD.{0})
    (j5 : aaM.{u} n)
    (LG : bmH G)
    (E : acB G T x) (H : alT G T tau x E)
    (q0 : (G.slices (T - tau)).Point)
    {A : Set (G.slices (T - tau)).Point} (hA : IsOpen A)
    {B : Set (G.Horizontal x)} (hB : Ql B)
    (hBD : ∀ Z ∈ B, (Z, Real.sqrt tau) ∈ E.domain)
    (c3m : ∀ Z (hZB : Z ∈ B),
      ajV (E.path Z (Real.sqrt tau) (hBD Z hZB) (Real.sqrt_pos.mpr H.ai5)))
    (hmin : ∀ q ∈ A, ∃ p : zH G T 0 tau x q.val, ajV p)
    (w7 : ∀ q ∈ A, ∀ p : zH G T 0 tau x q.val,
      ajV p → ∃ Z ∈ B,
        EqOn p.curve (fun s => E.gamma Z (Real.sqrt s)) (Icc 0 tau) ∧
        aL4 E tau H.ai5.le q0 Z = q) :
    m7 (G.slices (T - tau)).abN
      (A \ H.ahe '' H.carrier) = 0 :=
  ym2 jo j5 LG E H q0 hA hB hBD c3m hmin
    w7 (fun _ hq aFj => ym0 LG E
      H.ai5 q0 hA hB hBD c3m hmin w7 hq aFj)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.wI
theorem pMl
    (P : aBn.{u}) (P44 : aqZ.{u})
    (S : afB.{u}) (p : afC S.constants)
    (hp : S.avL p) {B c nO cutoff : ℝ}
    (hB : 1 ≤ B) (baZ : bcJ S ≤ B) (hc : 0 < c)
    (hr : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i))
    (aix : cutoff ≤ bwj p.setup.epsilon c nO)
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O)
    {t : ℝ} (ht : t ∈ abg O)
    (aby : wO (p.i - 1) + p.setup.epsilon ^ 2 ≤ t)
    (aeP : t < wO p.i)
    (x : (F.slice t).carrier) (mo : ¬ auT F t x)
    (nW : (F.connection t).aF x ≤ (p.r (Fin.last p.i))⁻¹ ^ 2)
    (ahL : ∀ (s : ℝ) (hs : s ∈ F.lG)
      [Nonempty (F.slice s).carrier], s ∈ abg O →
      wO (p.i - 1) ≤ s →
      ∀ i : Fin (F.event s hs).w6,
      ∀ y ∈ ((F.event s hs).caps i).carrier,
        c / (2 * (F.parameters.h s) ^ 2) ≤ (F.connection s).aF y) :
    ∃ e : rJ F (F.slice t) t 1
      (Icc (-cTP B (p.r (Fin.last p.i))) 0)
      ((F.metric t).ball x (p.r (Fin.last p.i) / (8 * B))),
      (∀ h y, y ∈ (F.metric t).ball x (p.r (Fin.last p.i) / (8 * B)) →
        HEq (e.forward 0 h y) y) ∧
      (∀ s hs y, y ∈ (F.metric t).ball x (p.r (Fin.last p.i) / (8 * B)) →
        (F.connection (t + s / 1)).aF (e.forward s hs y) ≤
          4 * (p.r (Fin.last p.i))⁻¹ ^ 2) ∧
      (∀ s hs y, y ∈ (F.metric t).ball x (p.r (Fin.last p.i) / (8 * B)) →
        (F.connection (t + s / 1)).iQ (e.forward s hs y) ≤
          52 * (p.r (Fin.last p.i))⁻¹ ^ 2) := by
  let r := p.r (Fin.last p.i)
  have dFf : 0 < r := p.r_pos _
  have c2t : r ≤ p.setup.epsilon := p.bd5 _
  have tO : cTP B r ≤ p.setup.epsilon ^ 2 :=
    (l0F hB dFf).trans
      (by nlinarith [p.setup.epsilon_pos])
  have ko : Icc (t - cTP B r) t ⊆
      abg O ∩ auk p.i := by
    intro s hs
    have hlo : wO (p.i - 1) ≤ s := by linarith [hs.1]
    refine ⟨⟨?_, hs.2.trans_lt ht.2⟩, ?_⟩
    · linarith [bro (p.i - 1)]
    · rw [auk, if_neg (Nat.ne_of_gt p.i_pos)]
      exact ⟨hlo, hs.2.trans_lt aeP⟩
  have aMu : ∃ top : ℝ, t < top ∧ top ∈ F.vO := by
    obtain ⟨top, htop, l9B⟩ := exists_between ht.2
    exact ⟨top, htop, O.adn ⟨ht.1.trans htop.le, l9B⟩⟩
  apply ylu P P44 S x inputs.amQ hB baZ
    dFf (c2t.trans (p.setup.a3g.trans (min_le_left _ _))) mo nW
    (fun s hs => O.adn (ko hs).1) aMu
  · intro s hs y hy
    have h := inputs.old.canonical (Fin.last p.i) (by simp) s (ko hs)
      (O.adn (ko hs).1) y hy
    rw [inputs.old.C_eq, hp.ayk] at h
    exact h
  · intro s hs bd8 _ i y hy
    have hw := ko (Ioc_subset_Icc_self hs)
    have cBM := hw.2
    rw [auk, if_neg (Nat.ne_of_gt p.i_pos)] at cBM
    have adq : s ∈ aOG p := by
      refine ⟨cBM.1, ?_⟩
      rw [l9L]
      linarith [cBM.2, bro p.i]
    have hdelta : F.parameters.delta s ≤ bwj F.parameters.epsilon c nO := by
      rw [inputs.old.aaX]
      exact (inputs.overlap s ⟨hw.1, adq⟩).trans aix
    have hfloor := (ixg F hw.1.1 hc hr hdelta).trans_le
      (ahL s bd8 hw.1 cBM.1 i y hy)
    have hinv : r⁻¹ ≤ nO⁻¹ := inv_anti₀ hr akr
    have aek : r⁻¹ ^ 2 ≤ nO⁻¹ ^ 2 := by
      nlinarith [inv_pos.mpr dFf, inv_pos.mpr hr]
    exact (mul_le_mul_of_nonneg_left aek (by norm_num : (0 : ℝ) ≤ 4)).trans_lt hfloor
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.nD
theorem prF {g0 : k5}
    (F : anL g0) (P : byI) :
    Nonempty (cSS F) := by
  have kF : F.base.lifetime / 2 ∈ Ico 0 F.base.lifetime := by
    constructor <;> linarith [F.base.ayl]
  obtain ⟨w1x, jQI, w1y, w1z, w1A⟩ :=
    pr1 F.base P.curvature kF
  obtain ⟨jQJ, w1B, w1C⟩ := w1D F.base P
  have yT : 0 < Real.sqrt (F.base.lifetime / 8) :=
    Real.sqrt_pos.mpr (by linarith [F.base.ayl])
  refine ⟨{
    radius := min w1x (Real.sqrt (F.base.lifetime / 8))
    radius_pos := lt_min w1y yT
    kappa := min jQI jQJ
    aqS := lt_min w1z w1B
    bound := ?_
  }⟩
  intro t ht p r hr hr0 _ kq
  by_cases htime : t ≤ F.base.lifetime / 2
  · calc
      ENNReal.ofReal (min jQI jQJ * r ^ 3) ≤ ENNReal.ofReal (jQI * r ^ 3) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hr.le _))
      _ ≤ _ := w1A t ⟨ht.1, htime⟩ p r hr (hr0.trans (min_le_left _ _))
  · calc
      ENNReal.ofReal (min jQI jQJ * r ^ 3) ≤ ENNReal.ofReal (jQJ * r ^ 3) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hr.le _))
      _ ≤ _ := w1C t ⟨(lt_of_not_ge htime).le, ht.2⟩ p r hr
        (hr0.trans (min_le_right _ _)) kq
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.rH
theorem wFv
    (P : aqZ.{u})
    {constants : agd} (setup : a76 constants)
    (standard : agj setup.n5)
    (unique : cuK setup.n5 standard)
    (start nO A eta theta : ℝ) (hr : 0 < nO)
    (hA : 0 < A) (jh : 0 < eta) (lX : 0 < theta) (a4a : theta < 1) :
    ∃ cutoff : ℝ, 0 < cutoff ∧
      ∀ (F : kW.{u}) (O : adG F),
        HEq O.anT setup.anT →
        cbR setup F O start nO cutoff →
        ayj F → ai7 F →
        apl F (abg O) nO →
        ∀ (t : ℝ) (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
          t ∈ abg O → start ≤ t → F.parameters.delta t ≤ cutoff →
          ∀ i : Fin (F.event t hT).w6,
            bJn F O t hT i A eta theta := by
  by_contra hnot
  have hinner : 0 < A + 1 := by linarith
  obtain ⟨aA4, _hpositive, cJy, X, wFX⟩ :=
    wFR P setup start nO A eta theta (A + 1)
      lX hinner hnot
  obtain ⟨c, hc, sigma, oO, hlim⟩ := wFW X
  let Y := fun n => X (sigma n)
  have poH : Tendsto (fun n => aA4 (sigma n)) atTop (𝓝 0) :=
    cJy.comp oO.tendsto_atTop
  have poI : Tendsto (fun n => (Y n).sample.eta) atTop (𝓝 0) :=
    wFX.comp oO.tendsto_atTop
  obtain ⟨R0, K, lKV, hK, T, hT, hcT, agz⟩ :=
    wE5 P setup standard unique hr hinner lX a4a
      Y poH poI hc.1 hc.2 hlim
  exact wFc P setup standard unique hA jh lX a4a
    Y poH poI hc.1 hc.2 hlim lKV hT hcT hK agz
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
theorem pyK (u : ℝ) (hu : u < 1)
    (D : aO (ayN u hu)) (q : aZ)
    (p : Qa ℝ (Fin 3)) (i a b d : Fin 3) :
    (fderiv ℝ (D.aeZ (EuclideanSpace.basisFun (Fin 3) ℝ b)
      (EuclideanSpace.basisFun (Fin 3) ℝ d)) p (EuclideanSpace.basisFun (Fin 3) ℝ i)) a =
      fderiv ℝ (fun p : n6 =>
        akc u (chartAt (Qa ℝ (Fin 2)) q) p a b d)
        (wP p) (oK i) := by
  have hv := ((EuclideanSpace.proj a : Qa ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).comp p
    ((D.bZO p (EuclideanSpace.basisFun (Fin 3) ℝ b)
      (EuclideanSpace.basisFun (Fin 3) ℝ d)).differentiableAt (by simp)).hasFDerivAt
  have heval : fderiv ℝ (fun p =>
      (D.aeZ (EuclideanSpace.basisFun (Fin 3) ℝ b)
        (EuclideanSpace.basisFun (Fin 3) ℝ d) p) a) p
          (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      (fderiv ℝ (D.aeZ (EuclideanSpace.basisFun (Fin 3) ℝ b)
        (EuclideanSpace.basisFun (Fin 3) ℝ d)) p
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) a := by
    convert! congrArg (fun L : Qa ℝ (Fin 3) →L[ℝ] ℝ =>
      L (EuclideanSpace.basisFun (Fin 3) ℝ i)) hv.fderiv using 1
  rw [← heval]
  simp_rw [lRV u hu D q]
  have hd := ((bqS hu q a b d).differentiable (by simp)
    (wP p)).hasFDerivAt.comp p wP.hasFDerivAt
  convert! congrArg (fun L : Qa ℝ (Fin 3) →L[ℝ] ℝ =>
    L (EuclideanSpace.basisFun (Fin 3) ℝ i)) hd.fderiv using 1
  exact congrArg (fderiv ℝ (fun p : n6 =>
    akc u (chartAt (Qa ℝ (Fin 2)) q) p a b d)
      (wP p)) (cTh i).symm
theorem lRW (u : ℝ) (hu : u < 1)
    (D : aO (ayN u hu)) (q : aZ)
    (s : ℝ) (b d : Fin 3) :
    D.aeZ (EuclideanSpace.basisFun (Fin 3) ℝ b)
      (EuclideanSpace.basisFun (Fin 3) ℝ d) (wP.symm (0, s)) = 0 := by
  ext a
  change (D.aeZ _ _ _) a = 0
  rw [lRV u hu D q, ContinuousLinearEquiv.apply_symm_apply,
    dBL]
theorem pyL (u : ℝ) (hu : u < 1)
    (D : aO (ayN u hu)) (q : aZ)
    (s : ℝ) (i j l a : Fin 3) :
    EuclideanSpace.proj a (D.curvature (wP.symm (0, s))
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
      (EuclideanSpace.basisFun (Fin 3) ℝ l)) =
      inner ℝ (oK a).1 (oK i).1 *
        inner ℝ (oK j).1 (oK l).1 -
      inner ℝ (oK a).1 (oK j).1 *
        inner ℝ (oK i).1 (oK l).1 := by
  let p := wP.symm ((0, s) : n6)
  have hz (v : Qa ℝ (Fin 3)) : D.aeZ v 0 p = 0 := by
    have h := congrArg (fun f : Qa ℝ (Fin 3) → Qa ℝ (Fin 3) => f p)
      (D.glB (0 : ℝ) v (0 : Qa ℝ (Fin 3)))
    simpa only [zero_smul, Pi.zero_apply] using h
  have hc := D.bZJ p (EuclideanSpace.basisFun (Fin 3) ℝ i)
    (EuclideanSpace.basisFun (Fin 3) ℝ j) (EuclideanSpace.basisFun (Fin 3) ℝ l)
  rw [lRW u hu D q s j l,
    lRW u hu D q s i l, hz, hz, add_zero, add_zero] at hc
  have hca := congrArg (fun v : Qa ℝ (Fin 3) => v a) hc
  simp only [PiLp.sub_apply] at hca
  refine Eq.trans (by exact hca) ?_
  rw [pyK u hu D q,
    pyK u hu D q]
  simp only [p, ContinuousLinearEquiv.apply_symm_apply,
    pyM hu]
  simp only [real_inner_comm]
  ring
theorem pyN (u : ℝ) (hu : u < 1)
    (D : aO (ayN u hu)) (q : aZ)
    (s : ℝ) (i j k l : Fin 3) :
    D.jW (wP.symm (0, s))
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
      (EuclideanSpace.basisFun (Fin 3) ℝ k) (EuclideanSpace.basisFun (Fin 3) ℝ l) =
      2 * (1 - u) *
        (inner ℝ (oK k).1 (oK i).1 *
          inner ℝ (oK j).1 (oK l).1 -
        inner ℝ (oK k).1 (oK j).1 *
          inner ℝ (oK i).1 (oK l).1) := by
  let p := wP.symm ((0, s) : n6)
  let w : Fin 3 → ℝ :=
    ![32 * (1 - u) / (‖(wP p).1‖ ^ 2 + 4) ^ 2,
      32 * (1 - u) / (‖(wP p).1‖ ^ 2 + 4) ^ 2, 1]
  have hg := itO u hu p
    (D.curvature p (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j) (EuclideanSpace.basisFun (Fin 3) ℝ l)) k
  have hr := congrArg (fun r : ℝ => w k * r)
    (pyL u hu D q s i j l k)
  refine Eq.trans (by exact hg) (Eq.trans (by exact hr) ?_)
  simp only [w, p, ContinuousLinearEquiv.apply_symm_apply, norm_zero, zero_pow (by omega : 2 ≠ 0),
    zero_add]
  fin_cases k <;> norm_num [oK] <;> (left; ring)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem w5I {J : Set ℝ} (F : bY 3 cZ J)
    {C : l5} {a Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI (aNe F) C a Q I U)
    {x : C.carrier} (hx : x ∈ U) :
    IsLocallyConstant (fun s : I => (e.forward s.val s.property x).val) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro s
  obtain ⟨b, y, δ, hδ, lV⟩ := e.aAZ s.val s.property x hx
  have hy : (e.forward s.val s.property x).val = y := by
    obtain ⟨_, heq⟩ := lV s.val s.property (by simpa only [sub_self, abs_zero] using hδ)
    exact congrArg Subtype.val heq
  filter_upwards [(continuous_subtype_val.tendsto s).eventually (Metric.ball_mem_nhds s.val hδ)]
    with s' hs'
  obtain ⟨_, heq⟩ := lV s'.val s'.property
    (by simpa only [Metric.mem_ball, Real.dist_eq] using hs')
  exact (congrArg Subtype.val heq).trans hy.symm
theorem lRY {J : Set ℝ} (F : bY 3 cZ J)
    {C : l5} {a Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI (aNe F) C a Q I U)
    (hI : IsPreconnected I) {x : C.carrier} (hx : x ∈ U)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (e.forward s hs x).val = (e.forward t ht x).val := by
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI
  exact (w5I F e hx).apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩
theorem w5J (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {a Q : ℝ}
    {I : Set ℝ} {U : Set (slice J a).carrier}
    (e : abI (aNe F) (slice J a) a Q I U)
    (hI : IsPreconnected I) (h₀ : 0 ∈ I)
    (hzero : ∀ x ∈ U, e.aaF 0 h₀ x = (⟨a, x⟩ : (aNe F).point))
    {s : ℝ} (hs : s ∈ I) {x : (slice J a).carrier} (hx : x ∈ U) :
    (aNe F).aPX (e.aaF s hs x) =
      (F.connection (a + s / Q)).iQ x.val := by
  have hzero' : (e.forward 0 h₀ x).val = x.val :=
    congrArg (fun p : (aNe F).point => p.2.val) (hzero x hx)
  have hsp := (lRY F e hI hx hs h₀).trans hzero'
  exact (w5K P F (e.forward s hs x).property (e.forward s hs x).val).trans
    (congrArg (F.connection (a + s / Q)).iQ hsp)
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.acF
theorem cGb {epsilon u : ℝ} {B : abl}
    (h : acF epsilon u B) (q : aZ)
    (p : n6) (hp : p.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (a b : Fin 3) :
    Qj ℝ ∞ (fun p : n6 =>
      vh B (chartAt (Qa ℝ (Fin 2)) q) p a b) p := by
  apply (h.1 q a b).contDiffAt
  apply ((chartAt (Qa ℝ (Fin 2)) q).open_target.prod isOpen_Ioo).mem_nhds
  refine ⟨?_, hp⟩
  rw [lN.bVK]
  trivial
end PoincareMT.acF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ah5
variable {length : ℝ} {center : cZ}
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem pzz (N : ah5 length center)
    (g : RiemannianMetric 3 cZ)
    (q : aZ) {p : Qa ℝ (Fin 3)}
    (hp : (lN.wP p).2 ∈ Ioo (-length) length) :
    ∃ (g' : RiemannianMetric 3 (Qa ℝ (Fin 3)))
      (_D' : aO g'),
      ∀ᶠ y in 𝓝 p, g'.jd y =
        g.c7 (N.coordinate ∘ lN.ak1 q) y := by
  let : Qe (Qa ℝ (Fin 3) →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ (Qa ℝ (Fin 3) →L[ℝ] ℝ) := inferInstance
  let : Qe
    (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ
    (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) := inferInstance
  let U : Set (Qa ℝ (Fin 3)) :=
    {y | (lN.wP y).2 ∈ Ioo (-length) length}
  let f := N.coordinate ∘ lN.ak1 q
  have hU : IsOpen U := isOpen_Ioo.preimage
    (continuous_snd.comp lN.wP.continuous)
  have hf (y : Qa ℝ (Fin 3)) (hy : y ∈ U) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ f y := N.fWo q hy
  have hi (y : Qa ℝ (Fin 3)) (hy : y ∈ U) :
      (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible := N.fmu q hy
  obtain ⟨g', D', V, hV, hpV, _, hcoeff⟩ :=
    RiemannianMetric.aIZ hU hp (g.c7 f)
      (fun y hy => (g.aii (hf y hy)).contDiffWithinAt)
      (fun y _ v w => g.symm (f y) _ _)
      (fun y hy v hv => by
        apply g.pos (f y)
        intro hz
        apply hv
        apply (hi y hy).injective
        exact hz.trans (map_zero (mfderiv (𝓡 3) (𝓡 3) f y)).symm)
  exact ⟨g', D', Filter.mem_of_superset (hV.mem_nhds hpV) hcoeff⟩
theorem lRj (N : ah5 length center)
    (g : RiemannianMetric 3 cZ) (D : aO g)
    (q : aZ) {p : Qa ℝ (Fin 3)}
    (hp : (lN.wP p).2 ∈ Ioo (-length) length) :
    ∃ (g' : RiemannianMetric 3 (Qa ℝ (Fin 3)))
      (D' : aO g'),
      (∀ᶠ y in 𝓝 p, g'.jd y =
        g.c7 (N.coordinate ∘ lN.ak1 q) y) ∧
      D'.iQ p = D.iQ (N.coordinate (lN.ak1 q p)) := by
  let : Qe (Qa ℝ (Fin 3) →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ (Qa ℝ (Fin 3) →L[ℝ] ℝ) := inferInstance
  let : Qe
    (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ
    (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) := inferInstance
  obtain ⟨g', D', heq⟩ := N.pzz g q hp
  let U : Set (Qa ℝ (Fin 3)) :=
    {y | (lN.wP y).2 ∈ Ioo (-length) length}
  let f := N.coordinate ∘ lN.ak1 q
  have hU : IsOpen U := isOpen_Ioo.preimage
    (continuous_snd.comp lN.wP.continuous)
  have hinv : ∀ᶠ y in 𝓝 p, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible :=
    Filter.mem_of_superset (hU.mem_nhds hp) (fun _ hy => N.fmu q hy)
  have d7 : ∀ᶠ y in 𝓝 p, ∀ v w : Qa ℝ (Fin 3),
      g'.inner y v w = g.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
        (mfderiv (𝓡 3) (𝓡 3) f y w) := by
    filter_upwards [heq] with y hy v w
    exact congrArg (fun B : Qa ℝ (Fin 3) →L[ℝ]
      Qa ℝ (Fin 3) →L[ℝ] ℝ => B v w) hy
  refine ⟨g', D', heq, ?_⟩
  exact aO.em8
    (n := 3) (gE := g') (h := g) (f := f) (x := p) D' D
    (N.fWo q hp) hinv d7
end PoincareMT.ah5
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.lN
private theorem w7L (a b theta : ℝ) (h : 0 < theta) :
    a ^ 2 ≤ (1 + theta) * b ^ 2 + (1 + theta⁻¹) * (a - b) ^ 2 := by
  have hid : theta * ((1 + theta) * b ^ 2 + (1 + theta⁻¹) * (a - b) ^ 2 - a ^ 2) =
      (theta * b - (a - b)) ^ 2 := by
    field_simp
    ring
  have hnonneg : 0 ≤ theta *
      ((1 + theta) * b ^ 2 + (1 + theta⁻¹) * (a - b) ^ 2 - a ^ 2) := by
    rw [hid]
    exact sq_nonneg _
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left h).mp hnonneg)
theorem w7M {u theta : ℝ}
    (hu : u < 1) (lX : 0 < theta)
    (q : aZ) (s : ℝ) {r : ℕ} (T S : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) T ≤
      (1 + theta) * akP u
        (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) S +
      (1 + theta⁻¹) * akP u
        (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) (fun a => T a - S a) := by
  simp only [cuO hu, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have hw : 0 ≤ ∏ i, ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] (a i) :=
    Finset.prod_nonneg (fun i _ => (eUs hu (a i)).le)
  convert mul_le_mul_of_nonneg_left (w7L (T a) (S a) theta lX) hw using 1
  ring
theorem w7N {u theta : ℝ}
    (hu : u < 1) (lX : 0 < theta)
    (B C : abl) (order : ℕ) (z : e8) :
    ah1 u B order z ≤
      (1 + theta) * ah1 u C order z +
        (1 + theta⁻¹) * dUm u B C order z := by
  unfold ah1 dUm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ =>
    w7M hu lX z.1 z.2 _ _)
end PoincareMT.lN
namespace PoincareMT.aiP
theorem pzA {epsilon : ℝ} {I : Set ℝ}
    {C : ℝ → abl} (hC : aiP epsilon I C)
    (hI : ∀ u ∈ I, u < 1) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ B : ℝ → abl,
      (∀ u ∈ I, akJ epsilon (B u)) →
      (∀ u ∈ I, ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
        lN.dUm u (B u) (C u) ⌊epsilon⁻¹⌋₊ z ≤ eta) →
      aiP epsilon I B := by
  obtain ⟨_, b, hb, hbound⟩ := hC
  have hlim : Tendsto (fun theta : ℝ => (1 + theta) * b) (𝓝[>] 0) (𝓝 b) := by
    have h : ContinuousAt (fun theta : ℝ => (1 + theta) * b) 0 := by fun_prop
    simpa only [add_zero, one_mul] using h.tendsto.mono_left nhdsWithin_le_nhds
  have mo : ∀ᶠ theta : ℝ in 𝓝[>] 0, 0 < theta := self_mem_nhdsWithin
  obtain ⟨theta, lX, aby⟩ :=
    (mo.and (hlim.eventually (Iio_mem_nhds hb))).exists
  let eta := (epsilon ^ 2 - (1 + theta) * b) / (2 * (1 + theta⁻¹))
  have hden : 0 < 2 * (1 + theta⁻¹) := by positivity
  have jh : 0 < eta := div_pos (sub_pos.mpr aby) hden
  have heq : 2 * (1 + theta⁻¹) * eta = epsilon ^ 2 - (1 + theta) * b := by
    exact mul_div_cancel₀ _ hden.ne'
  refine ⟨eta, jh, ?_⟩
  intro B hB zL
  refine ⟨hB, (1 + theta) * b + (1 + theta⁻¹) * eta, by linarith, ?_⟩
  intro u hu z hz
  exact (lN.w7N (hI u hu) lX
    (B u) (C u) _ z).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hbound u hu z hz) (by positivity))
        (mul_le_mul_of_nonneg_left (zL u hu z hz) (by positivity)))
end PoincareMT.aiP
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
theorem pzB
    (order : ℕ) (I : Set ℝ) (hI : Ql I) (dO9 : ∀ u ∈ I, u < 1) (l : ℝ)
    (B C : ℕ → ℝ → abl)
    (hB : ∀ k u, u ∈ I → ∀ q : aZ, ∀ s ∈ Icc (-l) l, ∀ a b : Fin 3,
      Qj ℝ ∞ (fun y => vh (B k u)
        (chartAt (Qa ℝ (Fin 2)) q) y a b) (0, s))
    (hC : ∀ k u, u ∈ I → ∀ q : aZ, ∀ s ∈ Icc (-l) l, ∀ a b : Fin 3,
      Qj ℝ ∞ (fun y => vh (C k u)
        (chartAt (Qa ℝ (Fin 2)) q) y a b) (0, s))
    (nQ : ∀ m ≤ order, ∀ a b : Fin 3, ∀ eta : ℝ, 0 < eta →
      ∃ N : ℕ, ∀ k ≥ N, ∀ u ∈ I, ∀ q : aZ, ∀ s ∈ Icc (-l) l,
        ‖iteratedFDeriv ℝ m (fun y => vh (B k u)
          (chartAt (Qa ℝ (Fin 2)) q) y a b -
          vh (C k u)
            (chartAt (Qa ℝ (Fin 2)) q) y a b) (0, s)‖ < eta)
    (eta : ℝ) (jh : 0 < eta) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ u ∈ I, ∀ z : e8,
      z.2 ∈ Icc (-l) l → dUm u (B k u) (C k u) order z < eta := by
  classical
  by_contra hn
  push Not at hn
  choose sigma oO u hu z hz hbad using hn
  have hsig : Tendsto sigma atTop atTop := tendsto_atTop_atTop.mpr
    (fun N => ⟨N, fun k hk => hk.trans (oO k)⟩)
  obtain ⟨p, hp, phi, jw, hconv⟩ := (hI.prod isCompact_Icc).tendsto_subseq
    (x := fun k => (u k, (z k).2)) (fun k => ⟨hu k, hz k⟩)
  have hut : Tendsto (u ∘ phi) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hconv
  have hst : Tendsto (fun k => (z (phi k)).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hconv
  have bOz := hsig.comp jw.tendsto_atTop
  have hcoeff (m : ℕ) (hm : m ≤ order) (a b : Fin 3) :
      Tendsto (fun k => iteratedFDeriv ℝ m (fun y =>
        vh (B (sigma (phi k)) (u (phi k)))
          (chartAt (Qa ℝ (Fin 2)) (z (phi k)).1) y a b -
        vh (C (sigma (phi k)) (u (phi k)))
          (chartAt (Qa ℝ (Fin 2)) (z (phi k)).1) y a b)
        (0, (z (phi k)).2)) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro d hd
    obtain ⟨N, hN⟩ := nQ m hm a b d hd
    obtain ⟨K, hK⟩ := eventually_atTop.mp (bOz.eventually (eventually_ge_atTop N))
    refine ⟨K, fun k hk => ?_⟩
    simpa only [dist_zero_right] using hN (sigma (phi k)) (hK k hk)
      (u (phi k)) (hu (phi k)) (z (phi k)).1 (z (phi k)).2 (hz (phi k))
  have hnorm := jRj order
    (u ∘ phi) (fun k => dO9 _ (hu (phi k))) p.1 (dO9 _ hp.1) hut
    (fun k => (z (phi k)).1)
    (fun k => B (sigma (phi k)) (u (phi k)))
    (fun k => C (sigma (phi k)) (u (phi k)))
    (fun k => (z (phi k)).2) p.2 hst
    (fun k => hB _ _ (hu (phi k)) _ _ (hz (phi k)))
    (fun k => hC _ _ (hu (phi k)) _ _ (hz (phi k))) hcoeff
  obtain ⟨k, hk⟩ := (hnorm.eventually (Iio_mem_nhds jh)).exists
  exact (not_lt_of_ge (hbad (phi k))) hk
end PoincareMT.lN
namespace PoincareMT.aiP
theorem pzD {delta epsilon eta : ℝ} {I : Set ℝ}
    {B C : ℝ → abl} (hC : aiP delta I C)
    (hd : 0 < delta) (hde : delta ≤ epsilon) (hI : ∀ u ∈ I, u < 1)
    (hB : ∀ u ∈ I, akJ epsilon (B u))
    (aby : 2 * delta ^ 2 + 2 * eta < epsilon ^ 2)
    (zL : ∀ u ∈ I, ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      lN.dUm u (B u) (C u) ⌊epsilon⁻¹⌋₊ z ≤ eta) :
    aiP epsilon I B := by
  obtain ⟨_, bound, hb, nQ⟩ := hC.pzF hd hde hI
  refine ⟨hB, 2 * bound + 2 * eta, (by linarith), ?_⟩
  intro u hu z hz
  exact (lN.w56 (hI u hu) (B u) (C u) _ z).trans
    (add_le_add (mul_le_mul_of_nonneg_left (nQ u hu z hz) (by norm_num))
      (mul_le_mul_of_nonneg_left (zL u hu z hz) (by norm_num)))
end PoincareMT.aiP
namespace PoincareMT.lN
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.aiF
theorem w65 {J : Set ℝ} (F : bY 3 cZ J)
    {a : ℝ} (ha : a ∈ J) (Q : ℝ) (hQ : 0 < Q) (I : Set ℝ)
    (U : Set (slice J a).carrier) (htime : ∀ s ∈ I, a + s / Q ∈ J)
    (s : ℝ) (hs : s ∈ I) (x : (slice J a).carrier)
    (v w : Qd (𝓡 3) x) :
    (gGA F ha Q hQ I U htime).abL s hs x v w =
      Q * (F.metric (a + s / Q)).inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (ase ha) x v)
        (mfderiv (𝓡 3) (𝓡 3) (ase ha) x w) := by
  let e := ase ha
  let e' := ase (htime s hs)
  change Q * (metric F (a + s / Q)).inner (e'.symm (e x))
    (mfderiv (𝓡 3) (𝓡 3) (e'.symm ∘ e) x v)
    (mfderiv (𝓡 3) (𝓡 3) (e'.symm ∘ e) x w) = _
  rw [e'.symm.mfderiv_comp (by simp)]
  exact congrArg (fun r : ℝ => Q * r)
    (amg F (htime s hs) (e x)
      (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w))
theorem w66 {J : Set ℝ}
    (F : bY 3 cZ J) {a : ℝ} (ha : a ∈ J)
    (Q : ℝ) (hQ : 0 < Q) (I : Set ℝ) (U : Set (slice J a).carrier)
    (htime : ∀ s ∈ I, a + s / Q ∈ J)
    (f : amy → cZ) (s : ℝ) (hs : s ∈ I) :
    avJ (gGA F ha Q hQ I U htime)
        (fun z => (ase ha).symm (f z)) s =
      fun z v w => Q * oP (F.metric (a + s / Q)) f z v w := by
  unfold avJ
  rw [dif_pos hs]
  funext z v w
  rw [w65]
  let e := ase ha
  have hc (v : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
      mfderiv (𝓡 3) (𝓡 3) e (e.symm (f z))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (fun z => e.symm (f z)) z v) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z v := by
    exact congrArg (fun L => L v)
      (e.pxB (I₁ := (𝓡 2).prod 𝓘(ℝ, ℝ)) (by simp) f z)
  change Q * (F.metric (a + s / Q)).inner (f z)
    (mfderiv (𝓡 3) (𝓡 3) e (e.symm (f z))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (fun z => e.symm (f z)) z v))
    (mfderiv (𝓡 3) (𝓡 3) e (e.symm (f z))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (fun z => e.symm (f z)) z w)) = _
  rw [hc v, hc w]
  rfl
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN.aiF
theorem kKm (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (x : cZ) :
    (connection F t).z6 ((ase ht).symm x) =
      (F.connection t).z6 x := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : cZ → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : (slice J t).carrier → Type _) :=
    ⟨(metric F t).toRiemannianMetric⟩
  let f := (ase ht).symm
  let : FiniteDimensional ℝ (Qd (𝓡 3) (f x)) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
      (Qd (𝓡 3) : (slice J t).carrier → Type _) (f x)
  let b := (F.metric t).orthonormalBasis x
  let e := M13.cyQ (F.metric t) (metric F t) f 1 zero_lt_one
    (lSi F ht) x
  have he (v : Qd (𝓡 3) x) : e v = mfderiv (𝓡 3) (𝓡 3) f x v := by
    simp only [e, M13.hnY, Real.sqrt_one, inv_one, one_smul]
  calc
    _ = ∑ i, ∑ j, ((connection F t).e4 (f x) (e (b i)) (e (b j))) ^ 2 :=
      M13.dkP (M13.a9V (connection F t) (f x))
        ((metric F t).orthonormalBasis (f x)) (b.map e)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [he, he]
      exact congrArg (fun r : ℝ => r ^ 2)
        ((dde P F ht).b86 (F.connection t) (connection F t) x (b i) (b j))
theorem jOF (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (x : cZ) :
    (connection F t).laplacian (connection F t).aF
        ((ase ht).symm x) +
        2 * (connection F t).z6 ((ase ht).symm x) =
      (F.connection t).laplacian (F.connection t).aF x +
        2 * (F.connection t).z6 x := by
  have hscalar : (connection F t).aF =
      (F.connection t).aF ∘ (ase ht) := by
    funext y
    exact scalar_eq P F ht y.val
  have hreg := Poincare.bY.ad8.fTC P.curvature J F t ht
  have ab7 := (connection F t).b89 (F.connection t)
    (f := ase ht) (x := (ase ht).symm x)
    (ase ht).contMDiffAt
    (Eventually.of_forall (M13.dNE (ase ht)))
    (Eventually.of_forall (fun _ _ _ => rfl)) hreg.contMDiffAt
  exact congrArg₂ (fun a b : ℝ => a + 2 * b)
    ((congrArg (fun f => (connection F t).laplacian f
      ((ase ht).symm x)) hscalar).trans ab7)
    (kKm P F ht x)
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
noncomputable def w67 {J : Set ℝ} (F : bY 3 cZ J)
    (hJ : J.OrdConnected) {a : ℝ} (ha : a ∈ J) (x : (slice J a).carrier)
    (Q : ℝ) (hQ : 0 < Q) (T : ℝ)
    (htime : ∀ s ∈ Icc (-T) 0, a + s / Q ∈ J) :
    flG (aNe F) ⟨a, x⟩ Q T where
  dEo := (fun s => a + s / Q) ⁻¹' J
  jO7 := by simpa only [mem_preimage, zero_div, add_zero] using ha
  lM4 := hJ.preimage_mono
    (fun _ _ h => add_le_add le_rfl (div_le_div_of_nonneg_right h hQ.le))
  embedding := gGA F ha Q hQ ((fun s => a + s / Q) ⁻¹' J) {x}
    (fun _ hs => hs)
  aL2 := lSl F ha Q hQ _ _ _ _ x
  irj := htime
  maximal I' e' _ hI _ := by
    apply Subset.antisymm _ hI
    intro s hs
    exact (e'.forward s hs x).property
noncomputable def w68 {L : ℝ}
    (F : bY 3 cZ (Ico 0 L)) {a : ℝ} (ha : a ∈ Ico 0 L)
    (x : (slice (Ico 0 L) a).carrier) (Q : ℝ) (hQ : 0 < Q) (T : ℝ)
    (hT : T ≤ Q * a) :
    flG (aNe F) ⟨a, x⟩ Q T :=
  w67 F ordConnected_Ico ha x Q hQ T
    (fun _ hs => pxK ha hQ hT hs)
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Filter Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation:max "E" n:max => EuclideanSpace ℝ (Fin n)
theorem fWj
    {M : Type*} [Qb M]
    [Qc (E 3) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g) (x : M) :
    aje g D x = g.cV x (D.gradient D.aF x) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let v := D.gradient D.aF x
  have hunit (w : Qd (𝓡 3) x) :
      g.inner x w w = 1 ↔ w ∈ Metric.sphere 0 1 := by
    change inner ℝ w w = 1 ↔ dist w 0 = 1
    rw [real_inner_self_eq_norm_sq, dist_zero_right]
    constructor
    · intro h
      nlinarith [norm_nonneg w]
    · intro h
      rw [h, one_pow]
  have heval (w : Qd (𝓡 3) x) :
      |mvfderiv (𝓡 3) D.aF x w| = ‖innerSL ℝ v w‖ := by
    rw [← D.aha]
    rfl
  have hset : range (fun w : {w : Qd (𝓡 3) x // g.inner x w w = 1} =>
      |mvfderiv (𝓡 3) D.aF x w.val|) =
      (fun w => ‖innerSL ℝ v w‖) '' Metric.sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩
      exact ⟨w, (hunit w).mp hw, (heval w).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, (hunit w).mpr hw⟩, heval w⟩
  change sSup _ = ‖v‖
  rw [hset, (innerSL ℝ v).sSup_sphere_eq_norm, innerSL_apply_norm]
theorem py1 {n : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → E n) (p : E n)
    (nQ : ∀ m ≤ 3, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => fderiv ℝ (aiq k).aF (adQ k)) atTop
      (𝓝 (fderiv ℝ D.aF p)) := by
  let C := continuousMultilinearCurryFin1 ℝ (E n) ℝ
  have heq (f : E n → ℝ) (y : E n) :
      C (iteratedFDeriv ℝ 1 f y) = fderiv ℝ f y := by
    ext v
    simp [C, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  have h := (C.continuous.tendsto _).comp
    (py2 aiq D adQ p 1 nQ)
  simpa only [Function.comp_def, heq] using h
theorem w6i
    {aa1 : ℕ → RiemannianMetric 3 (E 3)} {g : RiemannianMetric 3 (E 3)}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → E 3) (p : E 3)
    (nQ : ∀ m ≤ 3, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => aje (aa1 k) (aiq k) (adQ k)) atTop
      (𝓝 (aje g D p)) := by
  let G := E 3 →L[ℝ] E 3 →L[ℝ] ℝ
  have hzero : Tendsto (fun k => (aa1 k).jd (adQ k)) atTop
      (𝓝 (g.jd p)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ (E 3) G).continuous.tendsto _).comp
      (nQ 0 (by omega))
    simpa only [G, iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  have hi : (g.jd p).IsInvertible := by convert! g.akx p
  have hinv := (hi.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hzero
  have hdf := py1 aiq D adQ p nQ
  have oR : Tendsto
      (fun k => (aa1 k).jd (adQ k) |>.inverse
        (fderiv ℝ (aiq k).aF (adQ k))) atTop
      (𝓝 ((g.jd p).inverse (fderiv ℝ D.aF p))) :=
    (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (hinv.prodMk_nhds hdf)
  have hnorm := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
        (hzero.prodMk_nhds oR)).prodMk_nhds oR))
  have heq (g' : RiemannianMetric 3 (E 3)) (D' : aO g') (x : E 3) :
      D'.gradient D'.aF x =
        (g'.jd x).inverse (fderiv ℝ D'.aF x) := by
    simp only [aO.gradient, mvfderiv, mfderiv_eq_fderiv]
    rfl
  simp_rw [fWj, heq]
  exact hnorm
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.lN
private theorem xaB {r : ℕ}
    (G T S : Fin r → Fin 3 → ℝ) (A B : ℝ) :
    (∑ i, ∑ j, G i j * (A * T i j - B * S i j)) =
      A * (∑ i, ∑ j, G i j * T i j) - B * (∑ i, ∑ j, G i j * S i j) := by
  calc
    _ = ∑ i, ∑ j, (A * (G i j * T i j) - B * (G i j * S i j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by simp only [Finset.sum_sub_distrib, Finset.mul_sum]
theorem w8Q
    (B : ℝ → abl)
    (axC : ∀ u ≤ 0, ∀ z v w,
      B u z v w = (1 + 2 * u) * B 0 z v w - 2 * u * B (-1 / 2) z v w)
    (epsilon : ℝ) (hs0 : akJ epsilon (B 0))
    (lSK : akJ epsilon (B (-1 / 2)))
    (u : ℝ) (hu : u ≤ 0) (q : aZ) (k : ℕ)
    (p : n6)
    (hp : p ∈ (chartAt (Qa ℝ (Fin 2)) q).target ×ˢ
      Ioo (-epsilon⁻¹) epsilon⁻¹)
    (a : Fin (2 + k) → Fin 3) :
    abt u (chartAt (Qa ℝ (Fin 2)) q) (B u) k p a =
      (1 + 2 * u) * abt 0
        (chartAt (Qa ℝ (Fin 2)) q) (B 0) k p a -
      2 * u * abt (-1 / 2)
        (chartAt (Qa ℝ (Fin 2)) q) (B (-1 / 2)) k p a := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let U := c.target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹
  have hU : IsOpen U := c.open_target.prod isOpen_Ioo
  have ahj (s : ℝ) (hs : s < 1) (y : n6) (i j l : Fin 3) :
      akc s c y i j l = akc 0 c y i j l := by
    rw [ewI hs, ewI zero_lt_one]
  have hcoeff (y : n6) (i j : Fin 3) :
      vh (B u) c y i j =
        (1 + 2 * u) * vh (B 0) c y i j -
          2 * u * vh (B (-1 / 2)) c y i j :=
    axC u hu _ _ _
  have oq (y : n6) (i j : Fin 3) :
      ab6 u c y i j = (1 + 2 * u) * ab6 0 c y i j -
        2 * u * ab6 (-1 / 2) c y i j := by
    unfold ab6 vh ada
    ring
  change abt u c (B u) k p a =
    (1 + 2 * u) * abt 0 c (B 0) k p a -
      2 * u * abt (-1 / 2) c (B (-1 / 2)) k p a
  induction k generalizing p with
  | zero =>
    change vh (B u) c p (a 0) (a 1) -
      ab6 u c p (a 0) (a 1) = _
    rw [hcoeff, oq]
    change _ = (1 + 2 * u) *
      (vh (B 0) c p (a 0) (a 1) -
        ab6 0 c p (a 0) (a 1)) -
      2 * u * (vh (B (-1 / 2)) c p (a 0) (a 1) -
        ab6 (-1 / 2) c p (a 0) (a 1))
    ring
  | succ k ih =>
    have xaC (i j : Fin 3) : Qj ℝ ∞
        (fun y => vh (B 0) c y i j) p :=
      (hs0 q i j p hp).contDiffAt (hU.mem_nhds hp)
    have xaD (i j : Fin 3) : Qj ℝ ∞
        (fun y => vh (B (-1 / 2)) c y i j) p :=
      (lSK q i j p hp).contDiffAt (hU.mem_nhds hp)
    have he : (fun y => abt u c (B u) k y (fun i => a i.succ))
        =ᶠ[𝓝 p] (fun y => (1 + 2 * u) *
          abt 0 c (B 0) k y (fun i => a i.succ) -
          2 * u * abt (-1 / 2) c (B (-1 / 2)) k y
            (fun i => a i.succ)) :=
      Filter.mem_of_superset (hU.mem_nhds hp) (fun y hy => ih y hy _)
    have hd0 := (fmp zero_lt_one q (B 0)
      p xaC k (fun i => a i.succ)).differentiableAt (by simp)
    have hdh := (fmp
      (by norm_num : (-1 / 2 : ℝ) < 1) q (B (-1 / 2)) p xaD k
        (fun i => a i.succ)).differentiableAt (by simp)
    simp only [abt, awk]
    erw [he.fderiv_eq (𝕜 := ℝ)]
    rw [fderiv_fun_sub (hd0.const_mul (1 + 2 * u))
      (hdh.const_mul (2 * u)), fderiv_const_mul hd0, fderiv_const_mul hdh]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    simp_rw [ahj u (hu.trans_lt zero_lt_one),
      ahj (-1 / 2) (by norm_num : (-1 / 2 : ℝ) < 1), ih p hp]
    rw [xaB]
    dsimp only [c]
    ring!
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
theorem pAH
    (order : ℕ) (I : Set ℝ) (hI : Ql I) (dO9 : ∀ u ∈ I, u < 1) (l : ℝ)
    (B C : ℕ → ℝ → abl)
    (hB : ∀ k u, u ∈ I → ∀ q : aZ, ∀ s ∈ Ioo (-l) l, ∀ a b : Fin 3,
      Qj ℝ ∞ (fun y => vh (B k u)
        (chartAt (Qa ℝ (Fin 2)) q) y a b) (0, s))
    (hC : ∀ k u, u ∈ I → ∀ q : aZ, ∀ s ∈ Ioo (-l) l, ∀ a b : Fin 3,
      Qj ℝ ∞ (fun y => vh (C k u)
        (chartAt (Qa ℝ (Fin 2)) q) y a b) (0, s))
    (nQ : ∀ m ≤ order, ∀ a b : Fin 3, ∀ eta : ℝ, 0 < eta →
      ∃ N : ℕ, ∀ k ≥ N, ∀ u ∈ I, ∀ q : aZ, ∀ s ∈ Ioo (-l) l,
        ‖iteratedFDeriv ℝ m (fun y => vh (B k u)
          (chartAt (Qa ℝ (Fin 2)) q) y a b -
          vh (C k u)
            (chartAt (Qa ℝ (Fin 2)) q) y a b) (0, s)‖ < eta)
    (eta : ℝ) (jh : 0 < eta) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ u ∈ I, ∀ z : e8,
      z.2 ∈ Ioo (-l) l → dUm u (B k u) (C k u) order z < eta := by
  classical
  by_contra hn
  push Not at hn
  choose sigma oO u hu z hz hbad using hn
  have hsig : Tendsto sigma atTop atTop := tendsto_atTop_mono oO tendsto_id
  obtain ⟨p, hp, phi, jw, hconv⟩ := (hI.prod isCompact_Icc).tendsto_subseq
    (x := fun k => (u k, (z k).2)) (fun k => ⟨hu k, (hz k).1.le, (hz k).2.le⟩)
  have hut : Tendsto (u ∘ phi) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hconv
  have hst : Tendsto (fun k => (z (phi k)).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hconv
  have bOz := hsig.comp jw.tendsto_atTop
  have hcoeff (m : ℕ) (hm : m ≤ order) (a b : Fin 3) :
      Tendsto (fun k => iteratedFDeriv ℝ m (fun y =>
        vh (B (sigma (phi k)) (u (phi k)))
          (chartAt (Qa ℝ (Fin 2)) (z (phi k)).1) y a b -
        vh (C (sigma (phi k)) (u (phi k)))
          (chartAt (Qa ℝ (Fin 2)) (z (phi k)).1) y a b)
        (0, (z (phi k)).2)) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro d hd
    obtain ⟨N, hN⟩ := nQ m hm a b d hd
    obtain ⟨K, hK⟩ := eventually_atTop.mp (bOz.eventually (eventually_ge_atTop N))
    refine ⟨K, fun k hk => ?_⟩
    simpa only [dist_zero_right] using hN (sigma (phi k)) (hK k hk)
      (u (phi k)) (hu (phi k)) (z (phi k)).1 (z (phi k)).2 (hz (phi k))
  have hnorm := jRj order
    (u ∘ phi) (fun k => dO9 _ (hu (phi k))) p.1 (dO9 _ hp.1) hut
    (fun k => (z (phi k)).1)
    (fun k => B (sigma (phi k)) (u (phi k)))
    (fun k => C (sigma (phi k)) (u (phi k)))
    (fun k => (z (phi k)).2) p.2 hst
    (fun k => hB _ _ (hu (phi k)) _ _ (hz (phi k)))
    (fun k => hC _ _ (hu (phi k)) _ _ (hz (phi k))) hcoeff
  obtain ⟨k, hk⟩ := (hnorm.eventually (Iio_mem_nhds jh)).exists
  exact (not_lt_of_ge (hbad (phi k))) hk
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
theorem xcF (c : ℝ) (hc : 0 < c)
    (z : amy)
    (v : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (lTt c hc) z v = (v.1, c * v.2) := by
  have hd : HasFDerivAt (fun r : ℝ => c * r)
      (c • ContinuousLinearMap.id ℝ ℝ) z.2 := by
    simpa only [smul_eq_mul] using! (hasFDerivAt_id z.2).const_smul c
  have mJ := hd.hasMFDerivAt.comp z
    (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) z)
  have hprod := (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (x := z)).prodMk mJ
  have h := congrArg
    (fun L : (Qa ℝ (Fin 2) × ℝ) →L[ℝ]
        (Qa ℝ (Fin 2) × ℝ) => L v) hprod.mfderiv
  convert! h using 1
theorem xbX
    (g : RiemannianMetric 3 cZ) {length : ℝ} {x : cZ}
    (N : ah5 length x) (c l : ℝ) (hc : 0 < c) (hl : 0 < l)
    (hcl : c * l ≤ length) (z : amy) (hz : z.2 ∈ Ioo (-l) l)
    (v w : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    oP g (N.dqm c l hc hl hcl).coordinate z v w =
      oP g N.coordinate (z.1, c * z.2)
        (v.1, c * v.2) (w.1, c * w.2) := by
  let e := lTt c hc
  have hin : (e z).2 ∈ Ioo (-length) length := by
    change -length < c * z.2 ∧ c * z.2 < length
    have hlo := mul_lt_mul_of_pos_left hz.1 hc
    have hhi := mul_lt_mul_of_pos_left hz.2 hc
    constructor <;> nlinarith only [hlo, hhi, hcl]
  have hN := (N.av5 (e z) ⟨mem_univ _, hin⟩).contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hin⟩)
  have hderiv (u : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        (N.dqm c l hc hl hcl).coordinate z u =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.coordinate (z.1, c * z.2)
        (u.1, c * u.2) := by
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (N.coordinate ∘ e) z u = _
    rw [mfderiv_comp_apply z (hN.mdifferentiableAt (by simp))
      (e.contMDiff.mdifferentiable (by simp) z)]
    rw [xcF]
    rfl
  simpa only [oP] using!
    congrArg₂ (fun a b => g.inner ((N.dqm c l hc hl hcl).coordinate z) a b)
      (hderiv v) (hderiv w)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
noncomputable def bDn (A : ℝ → ℝ) (b : ℝ) : abl :=
  fun z v w => A z.2 / 2 * a1I z v w +
    (b ^ 2 - A z.2 / 2) * v.2 * w.2
theorem lSJ (A : ℝ → ℝ) (b : ℝ)
    (z : e8) (v w : aiK z) :
    bDn A b z v w =
      A z.2 * inner ℝ
        (mfderiv (𝓡 2) (𝓡 3) (fun p : aZ => p.val) z.1 v.1)
        (mfderiv (𝓡 2) (𝓡 3) (fun p : aZ => p.val) z.1 w.1) +
      b ^ 2 * v.2 * w.2 := by
  unfold bDn a1I ada
  ring
theorem lS1 (A : ℝ → ℝ) (b : ℝ)
    (q : aZ) (p : n6) (i j : Fin 3) :
    vh (bDn A b)
      (chartAt (Qa ℝ (Fin 2)) q) p i j =
        A p.2 / 2 * ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j +
          (b ^ 2 - A p.2 / 2) *
            (oK i).2 * (oK j).2 := rfl
theorem w97 (A : ℝ → ℝ) (b : ℝ)
    (q q₀ : aZ) (p : n6) (i j : Fin 3) :
    vh (bDn A b)
      (chartAt (Qa ℝ (Fin 2)) q) p i j -
        ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j =
      (A p.2 - 2) *
        ((ab6 0 (chartAt (Qa ℝ (Fin 2)) q₀) p i j -
          (oK i).2 * (oK j).2) / 2) +
      (b ^ 2 - 1) * (oK i).2 *
        (oK j).2 := by
  rw [lS1, dUl, dUl]
  ring
theorem lSF
    {A : ℝ → ℝ} (b : ℝ) (q : aZ) {p : n6}
    (hA : Qj ℝ ∞ A p.2) (i j : Fin 3) :
    Qj ℝ ∞ (fun y => vh (bDn A b)
      (chartAt (Qa ℝ (Fin 2)) q) y i j) p := by
  simp_rw [lS1]
  have h := (hA.comp p contDiffAt_snd).div_const 2
  exact (h.mul (a22 0 q i j).contDiffAt).add
    (((contDiffAt_const.sub h).mul contDiffAt_const).mul contDiffAt_const)
private theorem w98 (u : ℝ)
    (c : OpenPartialHomeomorph aZ (Qa ℝ (Fin 2)))
    (n : ℕ) : abt u c (ada u) n = 0 := by
  induction n with
  | zero =>
    funext p a
    exact sub_self _
  | succ n hn =>
    funext p a
    simp only [abt, awk, hn,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
    convert! congrArg (fun L : n6 →L[ℝ] ℝ =>
      L (oK (a 0)))
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).fderiv using 1
theorem pzX (u : ℝ) (B : abl)
    (order : ℕ) (z : e8) :
    dUm u B (ada u) order z =
      ah1 u B order z := by
  unfold dUm ah1
  simp only [w98, Pi.zero_apply, sub_zero]
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem pAv
    {g : RiemannianMetric 3 V} {h : RiemannianMetric 2 E2}
    (D : aO g) (Dh : aO h)
    (d7 : ∀ x u v : V,
      g.inner x u v = h.inner (wP x).1
        (wP u).1 (wP v).1 +
        (wP u).2 * (wP v).2)
    (x u v w : V) :
    fderiv ℝ (D.aeZ u v) x w =
      wP.symm
        (fderiv ℝ (Dh.aeZ (wP u).1
          (wP v).1) (wP x).1
            (wP w).1, 0) := by
  let H := (ContinuousLinearMap.fst ℝ E2 ℝ).comp
    wP.toContinuousLinearMap
  let J := wP.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E2 ℝ)
  let gamma := Dh.aeZ (H u) (H v)
  have he : D.aeZ u v = fun y => J (gamma (H y)) := by
    funext y
    exact jRA D Dh (Eventually.of_forall d7) u v
  have hd := J.hasFDerivAt.comp x
    (((Dh.bZO (H x) (H u) (H v)).differentiableAt
      (by simp)).hasFDerivAt.comp x H.hasFDerivAt)
  rw [he]
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using!
    congrArg (fun A : V →L[ℝ] V => A w) hd.fderiv
theorem lTe
    {g : RiemannianMetric 3 V} {h : RiemannianMetric 2 E2}
    (D : aO g) (Dh : aO h)
    (d7 : ∀ x u v : V,
      g.inner x u v = h.inner (wP x).1
        (wP u).1 (wP v).1 +
        (wP u).2 * (wP v).2)
    (x u v w : V) :
    D.curvature x u v w = wP.symm
      (Dh.curvature (wP x).1 (wP u).1
        (wP v).1 (wP w).1, 0) := by
  rw [D.bZJ, Dh.bZJ,
    pAv D Dh d7,
    pAv D Dh d7]
  simp only [jRA D Dh (Eventually.of_forall d7),
    ContinuousLinearEquiv.apply_symm_apply]
  apply wP.injective
  simp only [map_sub, map_add, ContinuousLinearEquiv.apply_symm_apply,
    Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_self]
theorem xbh
    {g : RiemannianMetric 3 V} {h : RiemannianMetric 2 E2}
    (D : aO g) (Dh : aO h)
    (d7 : ∀ x u v : V,
      g.inner x u v = h.inner (wP x).1
        (wP u).1 (wP v).1 +
        (wP u).2 * (wP v).2)
    (x u v w z : V) :
    D.jW x u v w z =
      Dh.jW (wP x).1 (wP u).1
        (wP v).1 (wP w).1
          (wP z).1 := by
  rw [aO.jW, lTe D Dh d7, d7]
  simp only [ContinuousLinearEquiv.apply_symm_apply, zero_mul, add_zero]
  rfl
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem xdF
    {g : RiemannianMetric 3 V} {h : RiemannianMetric 2 E2}
    (D : aO g) (Dh : aO h) {x : V}
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : V,
      g.inner y u v = h.inner (wP y).1
        (wP u).1 (wP v).1 +
        (wP u).2 * (wP v).2)
    {Z : V → V} (hZ : Qj ℝ ∞ Z x)
    (aum : ∀ᶠ y in 𝓝 x, ∀ v : V, D.connection Z y v = 0)
    (hpos : ∀ u v : E2,
      h.inner (wP x).1 u u = 1 →
      h.inner (wP x).1 v v = 1 →
      h.inner (wP x).1 u v = 0 →
        0 < Dh.oH (wP x).1 u v) :
    (wP (Z x)).1 = 0 := by
  let L := (ContinuousLinearMap.fst ℝ E2 ℝ).comp
    wP.toContinuousLinearMap
  let phi : E2 → V := fun y => wP.symm
    (y, (wP x).2)
  let Y : E2 → E2 := fun y => L (Z (phi y))
  have jw : ContDiff ℝ ∞ phi :=
    wP.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have aW0 : phi (wP x).1 = x :=
    wP.symm_apply_apply x
  have lSS : Qj ℝ ∞ Z (phi (wP x).1) := by
    simpa only [aW0] using hZ
  have hY : Qj ℝ ∞ Y (wP x).1 :=
    L.contDiff.contDiffAt.comp _ (lSS.comp _ jw.contDiffAt)
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Z y :=
    ((hZ.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ hy => hy.differentiableAt (by simp)
  have ht : Tendsto phi (𝓝 (wP x).1) (𝓝 x) := by
    have hc : ContinuousAt phi (wP x).1 :=
      jw.continuous.continuousAt
    simpa only [aW0] using hc.tendsto
  have xdG : ∀ᶠ y in 𝓝 (wP x).1,
      ∀ v : E2, Dh.connection Y y v = 0 := by
    filter_upwards [ht.eventually d7.eventually_nhds,
      ht.eventually aum, ht.eventually hdiff] with y hmy hpy hdy v
    have hc := w9l D Dh hmy hdy v
    have hz := hpy (wP.symm (v, 0))
    have hcz := congrArg (fun a : V => (wP a).1) hz
    have he := hc.trans hcz
    change @Eq E2 _ _ at he
    simp only [phi, ContinuousLinearEquiv.apply_symm_apply, map_zero, Prod.fst_zero] at he
    have hbase : (wP (phi y)).1 = y := by
      dsimp only [phi]
      rw [ContinuousLinearEquiv.apply_symm_apply]
    change (Dh.connection Y (wP (phi y)).1 v : E2) = 0 at he
    exact (congrArg (fun a : E2 => (Dh.connection Y a v : E2)) hbase).symm.trans he
  have hz := xbj Dh hY xdG hpos
  change L (Z (phi (wP x).1)) = 0 at hz
  rw [aW0] at hz
  exact hz
theorem xdH
    {g : RiemannianMetric 3 V} {h : RiemannianMetric 2 E2}
    (D : aO g) (Dh : aO h) {Ω : Set V}
    (hΩ : IsOpen Ω) (hconnected : IsPreconnected Ω)
    (d7 : ∀ x ∈ Ω, ∀ u v : V,
      g.inner x u v = h.inner (wP x).1
        (wP u).1 (wP v).1 +
        (wP u).2 * (wP v).2)
    {Z : V → V} (hZ : Qn ℝ ∞ Z Ω)
    (aum : ∀ x ∈ Ω, ∀ v : V, D.connection Z x v = 0)
    {x y : V} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    (wP (Z x)).2 = (wP (Z y)).2 := by
  let L := (ContinuousLinearMap.snd ℝ E2 ℝ).comp
    wP.toContinuousLinearMap
  have hs z hz := (hZ z hz).contDiffAt (hΩ.mem_nhds hz)
  have hd z hz : DifferentiableAt ℝ Z z := (hs z hz).differentiableAt (by simp)
  have hf : DifferentiableOn ℝ (fun z => L (Z z)) Ω :=
    fun z hz => (L.differentiableAt.comp z (hd z hz)).differentiableWithinAt
  have hder : Ω.EqOn (fderiv ℝ (fun z => L (Z z))) 0 := by
    intro z hz
    apply ContinuousLinearMap.ext
    intro w
    have hm : ∀ᶠ q in 𝓝 z, ∀ u v : V,
        g.inner q u v = h.inner (wP q).1
          (wP u).1 (wP v).1 +
          (wP u).2 * (wP v).2 :=
      Filter.mem_of_superset (hΩ.mem_nhds hz) fun q hq => d7 q hq
    have he := w9k D Dh hm (hd z hz) w
    have hp := congrArg (fun a : V => (wP a).2) (aum z hz w)
    change fderiv ℝ (fun y => (wP (Z y)).2) z w = 0
    simpa only [map_zero, Prod.snd_zero] using he.trans hp
  exact hΩ.is_const_of_fderiv_eq_zero hconnected hf hder hx hy
theorem xb2
    {g : RiemannianMetric 3 V} {h : RiemannianMetric 2 E2}
    (D : aO g) (Dh : aO h) {Ω : Set V}
    (hΩ : IsOpen Ω) (hconnected : IsPreconnected Ω)
    (d7 : ∀ x ∈ Ω, ∀ u v : V,
      g.inner x u v = h.inner (wP x).1
        (wP u).1 (wP v).1 +
        (wP u).2 * (wP v).2)
    {Z : V → V} (hZ : Qn ℝ ∞ Z Ω)
    (aum : ∀ x ∈ Ω, ∀ v : V, D.connection Z x v = 0)
    {x y : V} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hunit : g.inner x (Z x) (Z x) = 1)
    (hpos : ∀ u v : E2,
      h.inner (wP x).1 u u = 1 →
      h.inner (wP x).1 v v = 1 →
      h.inner (wP x).1 u v = 0 →
        0 < Dh.oH (wP x).1 u v)
    (hodd : (wP (Z y)).2 = -(wP (Z x)).2) :
    False := by
  have hh := xdF D Dh
    (Filter.mem_of_superset (hΩ.mem_nhds hx) fun z hz => d7 z hz)
    ((hZ x hx).contDiffAt (hΩ.mem_nhds hx))
    (Filter.mem_of_superset (hΩ.mem_nhds hx) fun z hz => aum z hz) hpos
  have hc := xdH D Dh hΩ hconnected d7 hZ aum hx hy
  have hz : (wP (Z x)).2 = 0 := by linarith only [hc, hodd]
  have he := d7 x hx (Z x) (Z x)
  rw [hh, hz, map_zero, zero_mul, add_zero] at he
  exact zero_ne_one (he.symm.trans hunit)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
noncomputable def bP5
    (g : RiemannianMetric 3 cZ) (r : ℝ) : ℝ :=
  deriv (aEZ g) r / (2 * aEZ g r * r)
noncomputable def cB6
    (g : RiemannianMetric 3 cZ) (r : ℝ) : ℝ :=
  (chB g r - deriv (aEZ g) r / (2 * r)) /
    ai8 g r
noncomputable def cTe
    (g : RiemannianMetric 3 cZ) (r : ℝ) : ℝ :=
  (deriv (chB g) r / (2 * r) -
    2 * chB g r * bP5 g r) /
      ai8 g r
theorem itz
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) (u v : cZ) :
    D.connection (fun _ : cZ => v) x u =
      bP5 g ‖x‖ • (inner ℝ x u • v + inner ℝ x v • u) +
      (cB6 g ‖x‖ * inner ℝ u v +
        cTe g ‖x‖ * inner ℝ x u * inner ℝ x v) • x := by
  let z : cZ :=
    bP5 g ‖x‖ • (inner ℝ x u • v + inner ℝ x v • u) +
      (cB6 g ‖x‖ * inner ℝ u v +
        cTe g ‖x‖ * inner ℝ x u * inner ℝ x v) • x
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have ha : aEZ g ‖x‖ ≠ 0 :=
    (a1W g ‖x‖).ne'
  have hb : ai8 g ‖x‖ ≠ 0 :=
    (az8 g ‖x‖).ne'
  have hpair (w : cZ) :
      g.inner x (D.connection (fun _ : cZ => v) x u) w = g.inner x z w := by
    have h := xeI D nY hx u v w
    have hz : 2 * g.inner x z w =
        deriv (aEZ g) ‖x‖ / ‖x‖ *
          (inner ℝ x u * inner ℝ v w + inner ℝ x v * inner ℝ u w -
            inner ℝ x w * inner ℝ u v) +
          deriv (chB g) ‖x‖ / ‖x‖ *
            inner ℝ x u * inner ℝ x v * inner ℝ x w +
          2 * chB g ‖x‖ * inner ℝ u v * inner ℝ x w := by
      rw [lRf g nY hx]
      simp only [z, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, conj_trivial]
      unfold cB6 cTe bP5
        chB
      field_simp [ha, hb, hn]
      ring
    linarith only [h, hz]
  let y : cZ := D.connection (fun _ : cZ => v) x u
  change y = z
  by_contra hne
  have hnonzero : y - z ≠ 0 :=
    sub_ne_zero.mpr hne
  have hzero : g.inner x (y - z) (y - z) = 0 := by
    change g.jd x (y - z) (y - z) = 0
    calc
      _ = g.jd x y (y - z) -
          g.jd x z (y - z) :=
        congrArg (fun L => L (y - z)) ((g.jd x).map_sub y z)
      _ = 0 := sub_eq_zero.mpr (hpair _)
  exact (ne_of_gt (g.pos x _ hnonzero)) hzero
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.Uniqueness
theorem pyy
    (P : kD.{0}) {g₀ : k5}
    (G : ao0 g₀) {T : ℝ} (hT : 0 ≤ T) (aFN : T < G.lifetime)
    (p x₀ : cZ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : Set cZ, Ql C ∧ x₀ ∈ C ∧
      ∀ t ∈ Icc 0 T, ∀ x ∉ interior C, A ≤ bAZ G p t x := by
  obtain ⟨K, hK, hbound⟩ := G.bf1 T hT aFN
  have hRm (t : ℝ) (ht : t ∈ Icc 0 T) (x : cZ) :
      (G.flow.connection t).iQ x ≤ K :=
    (le_abs_self _).trans (hbound t ht x)
  let a := Real.exp (3 * K * T)
  have ha : 0 < a := Real.exp_pos _
  let d₀ := ((G.flow.metric 0).edist p x₀).toReal
  have hd₀ : 0 ≤ d₀ := ENNReal.toReal_nonneg
  let R := a * (A + 1) + d₀ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let C := closure ((G.flow.metric 0).ball p R)
  have hcompact : Ql C := Proofs.M09.bri
    (G.flow.metric 0) (G.complete P ⟨le_rfl, hT.trans_lt aFN⟩) p R
  have xez : x₀ ∈ (G.flow.metric 0).ball p R := by
    change (G.flow.metric 0).edist p x₀ < ENNReal.ofReal R
    rw [← ENNReal.ofReal_toReal ((G.flow.metric 0).edist_ne_top p x₀)]
    apply (ENNReal.ofReal_lt_ofReal_iff hR).mpr
    change d₀ < R
    have hprod : 0 < a * (A + 1) := mul_pos ha (by linarith)
    dsimp [R]
    linarith
  refine ⟨C, hcompact, subset_closure xez, ?_⟩
  intro t ht x hx
  have apn : x ∉ (G.flow.metric 0).ball p R := fun hh =>
    hx ((M04.bcl (G.flow.metric 0) p R).subset_interior_closure hh)
  have hd : R ≤ ((G.flow.metric 0).edist p x).toReal := by
    have hh := ENNReal.toReal_mono ((G.flow.metric 0).edist_ne_top p x)
      (le_of_not_gt apn)
    simpa only [ENNReal.toReal_ofReal hR.le] using hh
  have acM := pBg G aFN hK hRm
    ⟨le_rfl, hT⟩ ht ht.1 p x
  have he : Real.exp (3 * K * (t - 0)) ≤ a := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using ht.2)
      (by positivity : 0 ≤ 3 * K)
  have xeA : ((G.flow.metric 0).edist p x).toReal ≤
      a * ((G.flow.metric t).edist p x).toReal :=
    acM.trans (mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg)
  have hAxd : A + 1 ≤ ((G.flow.metric t).edist p x).toReal := by
    apply le_of_mul_le_mul_left (a := a) _ ha
    have hAR : a * (A + 1) ≤ R := by dsimp [R]; linarith
    exact hAR.trans (hd.trans xeA)
  change A ≤ 1 + ((G.flow.metric t).edist p x).toReal ^ 2
  nlinarith [sq_nonneg (((G.flow.metric t).edist p x).toReal - 1)]
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff ENNReal
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
theorem nWQ
    {E F H : Type*} [Qe E] [Qi ℝ E]
    [Qe F] [Qi ℝ F]
    [Qe H] [Qi ℝ H]
    {A : F → H} (hA : ContDiff ℝ 1 A) {C : ℝ} (hC : 0 < C)
    (hDA : ∀ z, ‖fderiv ℝ A z‖ ≤ C * (1 + ‖z‖ ^ 2)) (L : E →L[ℝ] F) :
    ∃ D : ℝ, 0 < D ∧ ∀ z, ‖fderiv ℝ (A ∘ L) z‖ ≤ D * (1 + ‖z‖ ^ 2) := by
  let B := ‖L‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg L]
  have hLB : ‖L‖ ≤ B := by dsimp [B]; linarith
  refine ⟨C * B ^ 3, by positivity, fun z => ?_⟩
  rw [fderiv_comp z (hA.differentiable (by norm_num) _) L.differentiableAt, L.fderiv]
  have hz : ‖L z‖ ≤ B * ‖z‖ := (L.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right hLB (norm_nonneg z))
  have hz2 : 1 + ‖L z‖ ^ 2 ≤ B ^ 2 * (1 + ‖z‖ ^ 2) := by
    have hsq := sq_le_sq₀ (norm_nonneg (L z)) (by positivity) |>.mpr hz
    nlinarith [sq_nonneg (B - 1)]
  calc
    _ ≤ ‖fderiv ℝ A (L z)‖ * ‖L‖ := opNorm_comp_le _ _
    _ ≤ (C * (1 + ‖L z‖ ^ 2)) * B := mul_le_mul (hDA _) hLB
      (norm_nonneg _) (by positivity)
    _ ≤ (C * (B ^ 2 * (1 + ‖z‖ ^ 2))) * B := by gcongr
    _ = _ := by ring
theorem nWT
    {X E F : Type*} [Qg X]
    [Qe E] [Qi ℝ E]
    [Qe F] [Qi ℝ F]
    {μ : Measure X} [IsFiniteMeasure μ]
    {u W : X → E} (hu : MemLp u 4 μ) (hW : MemLp W 2 μ)
    {A : E → F} (hA : ContDiff ℝ 1 A) {C : ℝ} (hC : 0 < C)
    (hDA : ∀ z, ‖fderiv ℝ A z‖ ≤ C * (1 + ‖z‖ ^ 2)) :
    Integrable (fun x => fderiv ℝ A (u x) (W x)) μ := by
  have hu4 : MemLp (fun x => ‖u x‖ ^ 4) 1 μ := by
    simpa using hu.norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)
  have hW2 : MemLp (fun x => ‖W x‖ ^ 2) 1 μ := by
    simpa using hW.norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
  have hc : Continuous (fun z : E × E => fderiv ℝ A z.1 z.2) :=
    ((hA.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd
  have hm := hc.comp_aestronglyMeasurable (hu.1.prodMk hW.1)
  apply memLp_one_iff_integrable.mp
  apply ((((memLp_const (1 : ℝ)).add hu4).add hW2).const_mul C).of_le hm
  filter_upwards [] with x
  have hb := (fderiv ℝ A (u x)).le_opNorm (W x) |>.trans
    (mul_le_mul_of_nonneg_right (hDA _) (norm_nonneg _))
  have hy : (1 + ‖u x‖ ^ 2) * ‖W x‖ ≤ 1 + ‖u x‖ ^ 4 + ‖W x‖ ^ 2 := by
    nlinarith only [sq_nonneg (‖W x‖ - 1), sq_nonneg (‖W x‖ - ‖u x‖ ^ 2)]
  simp only [Pi.add_apply, Real.norm_of_nonneg (by positivity :
    0 ≤ C * (1 + ‖u x‖ ^ 4 + ‖W x‖ ^ 2))]
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hy hC.le])
end PoincareMT.q6
end
end
section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology ENNReal
open Poincare.Analysis.Sobolev.Weak
noncomputable section
namespace PoincareMT.q6
theorem nWU
    {O : Set aW} (hO : IsOpen O)
    {F DF : Fin 2 → aW → ℝ} {b : aW → ℝ}
    (hF : ∀ i, IntegrableOn (F i) O) (hDF : ∀ i, IntegrableOn (DF i) O)
    (hb : IntegrableOn b O)
    (hw : ∀ i, aaK i (DF i) (F i) O)
    (heq : ∀ phi : aW → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ O →
      (∫ x in O, ∑ i : Fin 2, F i x * fderiv ℝ phi x (EuclideanSpace.single i 1)) =
        ∫ x in O, b x * phi x) :
    ∀ᵐ x ∂volume.restrict O, (∑ i : Fin 2, DF i x) + b x = 0 := by
  have hI : IntegrableOn (fun x => (∑ i : Fin 2, DF i x) + b x) O :=
    (integrable_finsetSum _ (fun i _ => hDF i)).add hb
  rw [ae_restrict_iff' hO.measurableSet]
  apply hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (locallyIntegrableOn_of_locallyIntegrable_restrict hI.locallyIntegrable)
  intro phi hp hc hs
  have hiD (i : Fin 2) := Poincare.Analysis.Elliptic.Iteration.buY
    (hDF i).locallyIntegrable hp hc
  have hiF (i : Fin 2) : Integrable
      (fun x => F i x * fderiv ℝ phi x (EuclideanSpace.single i 1)) (volume.restrict O) :=
    Poincare.Analysis.Elliptic.Iteration.enH
      (hF i).locallyIntegrable hp hc i
  have hib := Poincare.Analysis.Elliptic.Iteration.buY hb.locallyIntegrable hp hc
  have he := heq phi hp hc hs
  rw [integral_finsetSum _ (fun i _ => hiF i)] at he
  simp_rw [hw _ phi hp hc hs, Finset.sum_neg_distrib] at he
  have hz : ∀ x, x ∉ O → phi x • ((∑ i : Fin 2, DF i x) + b x) = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simp only [smul_eq_mul, mul_add, Finset.mul_sum]
  simp_rw [mul_comm (phi _)]
  rw [integral_add (integrable_finsetSum _ (fun i _ => hiD i)) hib,
    integral_finsetSum _ (fun i _ => hiD i)]
  linarith
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
open abq ah8
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
def enL (g : RiemannianMetric n M) (f : aW → M) : Prop :=
  ∀ p z, f z ∈ (extChartAt (𝓡 n) p).source →
    let u := extChartAt (𝓡 n) p ∘ f
    let Gamma := aaZ (g.c7 (extChartAt (𝓡 n) p).symm)
    ∑ i : Fin 2, aco Gamma u (fun y => fderiv ℝ u y (b i)) (b i) z = 0
theorem sK1 (g : RiemannianMetric n M)
    (f : aW → M) (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f)
    (p q : M) (z : aW)
    (hp : f z ∈ (extChartAt (𝓡 n) p).source)
    (hq : f z ∈ (extChartAt (𝓡 n) q).source)
    (hzero : let u := extChartAt (𝓡 n) p ∘ f
      let Gamma := aaZ (g.c7 (extChartAt (𝓡 n) p).symm)
      ∑ i : Fin 2, aco Gamma u (fun y => fderiv ℝ u y (b i)) (b i) z = 0) :
    let u := extChartAt (𝓡 n) q ∘ f
    let Gamma := aaZ (g.c7 (extChartAt (𝓡 n) q).symm)
    ∑ i : Fin 2, aco Gamma u (fun y => fderiv ℝ u y (b i)) (b i) z = 0 := by
  let cp := extChartAt (𝓡 n) p
  let cq := extChartAt (𝓡 n) q
  let u := cp ∘ f
  let w := cq ∘ f
  let T := cq ∘ cp.symm
  let Gp := aaZ (g.c7 cp.symm)
  let Gq := aaZ (g.c7 cq.symm)
  have hu {y : aW} (hy : f y ∈ cp.source) : ContDiffAt ℝ ∞ u y :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (x := p) (n := ∞)
        (by simpa only [cp, extChartAt_source] using hy)).comp y (hf y))
  have hsource : ∀ᶠ y in 𝓝 z, f y ∈ cp.source ∧ f y ∈ cq.source := by
    filter_upwards [hf.continuous.continuousAt ((isOpen_extChartAt_source p).mem_nhds hp),
      hf.continuous.continuousAt ((isOpen_extChartAt_source q).mem_nhds hq)] with y hyp hyq
    exact ⟨hyp, hyq⟩
  have acP {y : aW} (hy : f y ∈ cp.source) : T ∘ u =ᶠ[𝓝 y] w := by
    filter_upwards [hf.continuous.continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hy)] with x hx
    exact congrArg cq (cp.left_inv hx)
  have aaL (i : Fin 2) :
      (fun y => fderiv ℝ T (u y) (fderiv ℝ u y (b i))) =ᶠ[𝓝 z]
        (fun y => fderiv ℝ w y (b i)) := by
    filter_upwards [hsource] with y hy
    have hqi : cp.symm (u y) ∈ cq.source := by
      change cp.symm (cp (f y)) ∈ cq.source
      rw [cp.left_inv hy.1]
      exact hy.2
    have hT : ContDiffAt ℝ ∞ T (u y) := contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (x := q) (n := ∞)
        (by simpa only [cq, extChartAt_source] using hqi)).comp _
          ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
            ((isOpen_extChartAt_target p).mem_nhds (cp.map_source hy.1))))
    have hd := (acP hy.1).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp y (hT.differentiableAt (by simp)) ((hu hy.1).differentiableAt (by simp))] at hd
    exact congrArg (fun A : aW →L[ℝ] E => A (b i)) hd
  have hterm (i : Fin 2) :
      aco Gq w (fun y => fderiv ℝ w y (b i)) (b i) z =
        fderiv ℝ T (u z) (aco Gp u (fun y => fderiv ℝ u y (b i)) (b i) z) := by
    have h := kLt (P := aW) (u := u)
      (V := fun y => fderiv ℝ u y (b i)) (p := z) g p q (cp.map_source hp)
      (by change cp.symm (cp (f z)) ∈ cq.source; rw [cp.left_inv hp]; exact hq)
      ((hu hp).differentiableAt (by simp))
      (((hu hp).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const |>.differentiableAt (by simp)) (b i)
    change aco Gq (T ∘ u)
      (fun y => fderiv ℝ T (u y) (fderiv ℝ u y (b i))) (b i) z = _ at h
    rw [e98 Gq _ (acP hp), b4D Gq w (aaL i)] at h
    exact h
  change (∑ i : Fin 2, aco Gq w (fun y => fderiv ℝ w y (b i)) (b i) z) = 0
  simp_rw [hterm]
  have hzero' : (∑ i : Fin 2, aco Gp u
      (fun y => fderiv ℝ u y (b i)) (b i) z) = 0 := hzero
  rw [← map_sum, hzero', map_zero]
theorem sK3 (g : RiemannianMetric n M) (f : aW → M)
    (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f) (hh : enL g f)
    (p : M) {z : aW} (hz : z ≠ 0)
    (hp : f (bj9 z) ∈ (extChartAt (𝓡 n) p).source) :
    let u := extChartAt (𝓡 n) p ∘ (f ∘ bj9)
    let Gamma := aaZ (g.c7 (extChartAt (𝓡 n) p).symm)
    ∑ i : Fin 2, aco Gamma u (fun y => fderiv ℝ u y (b i)) (b i) z = 0 := by
  let u := extChartAt (𝓡 n) p ∘ f
  let Gamma := aaZ (g.c7 (extChartAt (𝓡 n) p).symm)
  have hu : ContDiffAt ℝ ∞ u (bj9 z) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (x := p) (n := ∞)
      (by simpa only [extChartAt_source] using hp)).comp _ (hf _))
  have hu2 : ContDiffAt ℝ 2 u (bj9 z) :=
    hu.of_le (WithTop.coe_le_coe.mpr le_top)
  have hi := fD0 hz
  have hi2 := hi.1.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hcomp := hu2.comp z hi2
  have hbase := hh p (bj9 z) hp
  change (∑ i : Fin 2, aco Gamma u
    (fun y => fderiv ℝ u y (b i)) (b i) (bj9 z)) = 0 at hbase
  simp only [Fin.sum_univ_two, aco, ckt hu2] at hbase
  have h := kK1 Gamma hu2 hi2
    (show 0 < (2 / ‖z‖) ^ 4 by positivity) hi.2.2.1 (sK4 hz)
    (by convert hbase using 1; abel)
  change (∑ i : Fin 2, aco Gamma (u ∘ bj9)
    (fun y => fderiv ℝ (u ∘ bj9) y (b i)) (b i) z) = 0
  simp only [Fin.sum_univ_two, aco, ckt hcomp]
  convert h using 1; abel
end PoincareMT.q6
end
end
