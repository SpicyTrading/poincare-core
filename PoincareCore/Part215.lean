/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Algebra.Order.Group.OrderIso
import PoincareCore.Part210
import PoincareCore.Part211
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => MeasurableSpace
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => ConnectedSpace
local notation:max "Qh" => PartialDiffeomorph
local notation:max "Qi" => NormedAddCommGroup
local notation:max "Qj" => BorelSpace
local notation:max "Qk" => IsCompact
local notation:max "Ql" => ContMDiffOn
local notation:max "Qm" => ContDiffOn
local notation:max "Qn" => NormedSpace
local notation:max "Qo" => ContinuousOn
local notation:max "Qp" => MetricSpace
local notation:max "Qq" => ContMDiff
local notation:max "Qr" => TendstoUniformlyOn
local notation:max "Qs" => Continuous
local notation:max "Qt" => TendstoUniformly
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency true
universe u
namespace PoincareMT
theorem aeMF (P02 : bLV.{u}) :
    kEf.{u} :=
  aeMG P02
    (fun _ _ _ _ _ p hp => Proofs.M59.qRb p hp)
noncomputable def u1t (P02 : bLV.{u}) :
    aPQ.{u} :=
  aeMH (aeMF P02)
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation
noncomputable section
open Set Filter Topology MeasureTheory Function
open Poincare.GromovHausdorff Poincare.Alexandrov Poincare.apI
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle
namespace PoincareMT
private theorem stV
    {X : ℕ → axe.{0}} {Y : axe.{0}}
    (h : aVe X Y) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop) :
    aVe (fun j => X (φ j)) Y := by
  intro r hr
  obtain ⟨δ, hδ, hpos, ⟨⟨C, hC⟩, hdist⟩⟩ := h r hr
  exact ⟨fun j => δ (φ j), hδ.comp hφ, fun j => hpos (φ j),
    ⟨C, fun j => hC (φ j)⟩, hdist.comp hφ⟩
private theorem stW
    {m k : ℕ} {δ H : ℝ} (A : a2u m k δ H)
    (x y : A.cN4.carrier) :
    ∃ γ : ℝ → A.cN4.carrier, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s-t| * dist x y := by
  obtain ⟨_, _, γ, _, h0, h1, hmin⟩ :=
    A.metric.bzJ A.complete x y
  refine ⟨γ, h0, h1, ?_⟩
  intro s hs t ht
  change (A.metric.edist (γ s) (γ t)).toReal = |s-t| * (A.metric.edist x y).toReal
  rw [hmin s hs t ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
private theorem stX
    {m k : ℕ} {δ H : ℝ} (hm : 2 ≤ m) (hH : 0 ≤ H)
    (A : a2u m k δ H) (q : afj A.joint A.domain A.value)
    {r : ℝ} (hr : 0 < r) (azm : r ≤ 1/64)
    (hq : (A.metric.edist A.a0i
      (abe A.joint A.domain A.value q)).toReal < 4/3) :
    ∃ B : a2u m k δ H, ∃ F : A.carrier ≃ B.carrier,
      F (abe A.joint A.domain A.value q) = B.a0i ∧
      (∀ x y, (A.metric.edist x y).toReal =
        (4*r)*(B.metric.edist (F x) (F y)).toReal) ∧
      (∀ z ∈ B.cN1, F.symm z ∈ A.cN1) ∧
      A.metric.emF A.aoa A.domain A.regular
        A.value A.error (abe A.joint A.domain A.value q) (4*r) (8*r) ≤
          B.cj9 := by
  classical
  let : Qp A.carrier := A.metric.toMetricSpace
  let gkX : ℝ := ((4*r)^2)⁻¹
  have hr4 : 0 < 4*r := by positivity
  have stY : 1 ≤ gkX := by
    apply (one_le_inv₀ (sq_pos_of_pos hr4)).mpr
    nlinarith
  have yT : Real.sqrt gkX = (4*r)⁻¹ := by
    dsimp [gkX]
    rw [Real.sqrt_inv, Real.sqrt_sq hr4.le]
  have h1 : 1 / Real.sqrt gkX = 4*r := by rw [yT, one_div, inv_inv]
  have h2 : 2 / Real.sqrt gkX = 8*r := by rw [yT, div_inv_eq_mul]; ring
  have kGX : ∀ z : A.carrier,
      A.metric.edist (abe A.joint A.domain A.value q) z ≤
        ENNReal.ofReal (2 / Real.sqrt gkX) → z ∈ A.domain := by
    intro z hz
    apply A.buffer z
    rw [h2] at hz
    have hz' : dist (abe A.joint A.domain A.value q) z ≤ 8*r := by
      exact (ENNReal.toReal_le_toReal (A.metric.edist_ne_top _ _) ENNReal.ofReal_ne_top).mpr hz
        |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
    have hpz : dist A.a0i z ≤ 2 := by
      have ht := dist_triangle A.a0i
        (abe A.joint A.domain A.value q) z
      change dist A.a0i (abe A.joint A.domain A.value q) < 4/3 at hq
      linarith
    exact (ENNReal.toReal_le_toReal (A.metric.edist_ne_top _ _) ENNReal.ofReal_ne_top).mp
      (by simpa [a2u.a0i] using hpz)
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) A.aoa A.domain A.regular A.value
  let := akU (m := m) A.aoa A.domain A.regular A.value
  obtain ⟨B, eM, eL, d7, hdist, hpoint, hf, hh, hvalue, hdomain,
    hinc, c7e, yJ, hratio⟩ := ssO hm hH A q stY kGX
  let : Qp B.carrier := B.metric.toMetricSpace
  let := ajb (m := m) B.aoa B.domain B.regular B.value
  let := akU (m := m) B.aoa B.domain B.regular B.value
  have jg (x y : A.carrier) :
      (A.metric.edist x y).toReal = (4*r)*(B.metric.edist (eM x) (eM y)).toReal := by
    have he := congrArg ENNReal.toReal (hdist x y)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), yT] at he
    rw [he, ← mul_assoc, mul_inv_cancel₀ hr4.ne', one_mul]
  refine ⟨B, eM.toEquiv, hpoint.symm, jg, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    let v := eL.symm w
    have nNy : eM (abe A.joint A.domain A.value v) =
        abe B.joint B.domain B.value w := by
      rw [← hinc, eL.apply_symm_apply]
    have hinv : eM.symm (abe B.joint B.domain B.value w) =
        abe A.joint A.domain A.value v := by rw [← nNy, eM.symm_apply_apply]
    refine ⟨v, ?_, hinv.symm⟩
    have hqw := jg (abe A.joint A.domain A.value q)
      (abe A.joint A.domain A.value v)
    rw [← hpoint, nNy] at hqw
    have ht := dist_triangle A.a0i
      (abe A.joint A.domain A.value q) (abe A.joint A.domain A.value v)
    change dist A.a0i (abe A.joint A.domain A.value q) < 4/3 at hq
    change dist B.a0i (abe B.joint B.domain B.value w) ≤ 3/2 at hw
    change dist (abe A.joint A.domain A.value q)
      (abe A.joint A.domain A.value v) =
      (4*r)*dist B.a0i (abe B.joint B.domain B.value w) at hqw
    change dist A.a0i (abe A.joint A.domain A.value v) ≤ 3/2
    nlinarith
  · simpa only [h1,h2] using hratio
theorem stZ
    {m k : ℕ} {δ H : ℝ} (hm : 2 ≤ m) (hH : 0 ≤ H)
    (A : ℕ → a2u m k δ H)
    (S : aQW.{0})
    (K : TopologicalSpace.NonemptyCompacts S.aoy.carrier)
    (hlim : d2C A S K)
    (hdiv : Tendsto (fun j => (A j).cj9) atTop atTop)
    (y : K) (hy : dist S.aoy.base y.val ≤ (5/4 : ℝ))
    (ref q : ∀ j, afj (A j).joint (A j).domain (A j).value)
    (href : Tendsto (fun j => ((A j).metric.edist (A j).a0i
      (abe (A j).joint (A j).domain (A j).value (ref j))).toReal)
      atTop (𝓝 (dist S.aoy.base y.val)))
    (eG8 : aVe
      (fun j => (A j).metric.toBasedMetricSpace
        (abe (A j).joint (A j).domain (A j).value (ref j)))
      (S.aoy.bsk y.val))
    (jeN : Tendsto (fun j => ((A j).metric.edist
      (abe (A j).joint (A j).domain (A j).value (ref j))
      (abe (A j).joint (A j).domain (A j).value (q j))).toReal) atTop (𝓝 0))
    {θ c aJv b ρ : ℝ}
    (hθ : 0 < θ) (bN7 : θ < Real.pi/2)
    (hc : 0 ≤ c) (hcθ : c < Real.cos (2*θ))
    (aeB : c < aJv) (hb : 0 < b) (hρ : 0 < ρ)
    (aLC : ∀ z : S.aoy.carrier,
      0 < dist y.val z → dist y.val z ≤ b → aNs aJv y.val z)
    (aKC : ∀ j, letI := (A j).metric.toMetricSpace
      ∀ z ∈ (A j).cN1,
        dist (abe (A j).joint (A j).domain (A j).value (ref j)) z ≤ ρ →
        aoR c b
          (abe (A j).joint (A j).domain (A j).value (q j)) ≤
            2*aoR c b z)
    (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (hazero : Tendsto a atTop (𝓝 0))
    (adD : ∀ j, a j = (letI := (A j).metric.toMetricSpace
      aoR c b (abe (A j).joint (A j).domain (A j).value (q j))))
    (aFj : Tendsto (fun j =>
      (A j).metric.emF (A j).aoa
        (A j).domain (A j).regular (A j).value (A j).error
        (abe (A j).joint (A j).domain (A j).value (q j))
        (4*a j) (8*a j)) atTop atTop) :
    ∃ A' : ℕ → a2u m k δ H,
    ∃ S' : aQW.{0},
    ∃ K' : TopologicalSpace.NonemptyCompacts S'.aoy.carrier,
      d2C A' S' K' ∧
      Tendsto (fun j => (A' j).cj9) atTop atTop ∧
      dxa θ (K : Set S.aoy.carrier) <
        dxa θ (K' : Set S'.aoy.carrier) := by
  classical
  let incl := fun j => abe (A j).joint (A j).domain (A j).value
  let (j : ℕ) : MetricSpace (A j).carrier := (A j).metric.toMetricSpace
  have adX : ∀ᶠ j in atTop, a j ≤ 1/64 ∧
      dist (A j).a0i (incl j (q j)) < 4/3 := by
    have hsum := href.add jeN
    have aMU : dist S.aoy.base y.val + 0 < (4/3 : ℝ) := by linarith
    filter_upwards [hazero.eventually_lt_const (by norm_num : (0:ℝ)<1/64),
      hsum.eventually_lt_const aMU] with j hj hk
    refine ⟨hj.le, ?_⟩
    exact (dist_triangle (A j).a0i (incl j (ref j)) (incl j (q j))).trans_lt hk
  obtain ⟨J,hJ⟩ := eventually_atTop.1 adX
  let shift := fun j : ℕ => j+J
  have hshift : StrictMono shift := by intro i j hij; dsimp [shift]; omega
  have c7f (j : ℕ) := stX hm hH (A (shift j))
    (q (shift j)) (ha (shift j)) (hJ (shift j) (by dsimp [shift]; omega)).1
      (hJ (shift j) (by dsimp [shift]; omega)).2
  choose B F hcenter jg adi hratio using c7f
  have kGY : Tendsto (fun j => (B j).cj9) atTop atTop :=
    tendsto_atTop_mono hratio (aFj.comp hshift.tendsto_atTop)
  obtain ⟨φ,hφ,T,L,hnew⟩ := nM2 (by omega : 1 ≤ m+k) B
  let ξ := fun j => shift (φ j)
  have hξ : StrictMono ξ := hshift.comp hφ
  let : ProperSpace S.aoy.carrier := hlim.1
  let : ProperSpace (S.aoy.bsk y.val).carrier := hlim.1
  let : ProperSpace T.aoy.carrier := hnew.1
  let Z := fun j => (B (φ j)).cN4
  let (j : ℕ) : ProperSpace (Z j).carrier :=
    (B (φ j)).metric.a0j (B (φ j)).complete
  obtain ⟨s,t,ε,bZz,ced,hεpos,emG,hs,ht,Q,hQ,hL,aeWv,yI,wL⟩ := hnew.2.2.2
  obtain ⟨N,hN⟩ :=
    RiemannianMetric.e8F.{0}
      (m+k) hθ
  have st1 := hN (fun j => (A j).metric) (fun j => (A j).a0i)
    (fun j => (A j).connection) (fun j => (A j).complete)
    (fun j => (A j).a6h) hlim.2.2.1
  have st2 := hN (fun j => (B (φ j)).metric) (fun j => (B (φ j)).a0i)
    (fun j => (B (φ j)).connection) (fun j => (B (φ j)).complete)
    (fun j => (B (φ j)).a6h) hnew.2.2.1
  refine ⟨(fun j => B (φ j)),T,L,hnew,kGY.comp hφ.tendsto_atTop,?_⟩
  apply RiemannianMetric.stb
    (V := S.aoy.bsk y.val) (Y := T.aoy)
    (fun j => (A (ξ j)).metric) (fun j => (A (ξ j)).connection)
    (fun j => (A (ξ j)).complete) (fun j => (A (ξ j)).a6h)
    (fun j => incl (ξ j) (ref (ξ j))) (fun j => incl (ξ j) (q (ξ j)))
    (stV eG8 ξ hξ.tendsto_atTop)
    hθ bN7 hc hcθ aeB hb hρ aLC (jeN.comp hξ.tendsto_atTop)
    (fun j => (A (ξ j)).cN1) (fun j => aKC (ξ j))
    4 (by norm_num) (fun j => 4*a (ξ j)) (fun j => mul_pos (by norm_num) (ha (ξ j)))
    (by simpa only [Function.comp_def, mul_zero] using
      (tendsto_const_nhds.mul (hazero.comp hξ.tendsto_atTop)))
    (fun j => by rw [adD])
    (fun j => F (φ j)) (fun j => hcenter (φ j)) (fun j => jg (φ j))
    (fun j => stW (B (φ j))) hnew.2.1
    (by norm_num : (0:ℝ)≤3/2)
    (fun j => (by norm_num : (0:ℝ)<3/2).trans (hs j)) ht bZz ced Q hQ
    (L : Set T.aoy.carrier) L.nonempty hL emG ?_
    (K : Set S.aoy.carrier) y.property st1 st2
  intro j z
  obtain ⟨x,hx⟩ := wL j z
  refine ⟨⟨x.val, Metric.mem_ball'.mpr
    (((B (φ j)).e8E x.val x.property).trans_lt (hs j))⟩,
      adi (φ j) x.val x.property, ?_⟩
  exact hx
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
noncomputable section
open Set Filter Topology MeasureTheory
open Poincare.GromovHausdorff Poincare.Alexandrov
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem sqZ
    (n : ℕ) (hn : 2 ≤ n) (θ : ℝ) (hθ : 0 < θ) :
    ∃ N : ℕ,
      ∀ _hfail : ¬ ∃ C : ℝ, 0 < C ∧
        ∀ (M : Type u) [Qb M] [Qe M] [Qj M]
          [T3Space M] [Qc (Qa ℝ (Fin n)) M]
          [Qd (𝓡 n) ∞ M]
          (g : RiemannianMetric n M) (D : aO g),
          mC g →
          (∀ x (v w : Qf (𝓡 n) x), -1 ≤ D.oH x v w) →
          ∀ p : M, (∫ x in g.ball p 1, D.aF x ∂g.e6) ≤ C,
      ∃ A : ℕ → cX0 n, ∃ S : aQW.{0},
        ProperSpace S.aoy.carrier ∧
        (∀ x y : S.aoy.carrier, ∃ γ : ℝ → S.aoy.carrier,
          γ 0 = x ∧ γ 1 = y ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            dist (γ s) (γ t) = |s - t| * dist x y) ∧
        aVe
          (fun j => (A j).metric.toBasedMetricSpace (A j).point) S.aoy ∧
        Tendsto (fun j => (A j).eG7) atTop atTop ∧
        bsn S.aoy.carrier ∧
        bdk S.aoy.carrier θ N ∧
        (∀ α : ℝ, 0 < α → ∃ L : ℕ,
          bdk S.aoy.carrier α L) ∧
        cF0 S.aoy.carrier θ ≤ N ∧
        ∀ (A' : ℕ → cX0 n) (S' : aQW.{0}),
          ProperSpace S'.aoy.carrier →
          (∀ x y : S'.aoy.carrier, ∃ γ : ℝ → S'.aoy.carrier,
            γ 0 = x ∧ γ 1 = y ∧
            ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
              dist (γ s) (γ t) = |s - t| * dist x y) →
          aVe
            (fun j => (A' j).metric.toBasedMetricSpace (A' j).point) S'.aoy →
          Tendsto (fun j => (A' j).eG7) atTop atTop →
          cF0 S'.aoy.carrier θ ≤
            cF0 S.aoy.carrier θ := by
  classical
  obtain ⟨N, hN⟩ :=
    RiemannianMetric.e8F.{0} n hθ
  refine ⟨N, ?_⟩
  intro aKA
  let ranks : Set ℕ := {k | ∃ A : ℕ → cX0 n,
    ∃ S : aQW.{0},
      ProperSpace S.aoy.carrier ∧
      (∀ x y : S.aoy.carrier, ∃ γ : ℝ → S.aoy.carrier,
        γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y) ∧
      aVe
        (fun j => (A j).metric.toBasedMetricSpace (A j).point) S.aoy ∧
      Tendsto (fun j => (A j).eG7) atTop atTop ∧
      cF0 S.aoy.carrier θ = k}
  have hnonempty : ranks.Nonempty := by
    obtain ⟨A, hA, _⟩ := sr7 aKA
    have abo : ∀ C : ℝ, ∃ j, C < (A j).eG7 := by
      intro C
      obtain ⟨j, hj⟩ := exists_nat_gt C
      exact ⟨j, hj.trans (hA j)⟩
    obtain ⟨φ, S, _, kZ, ow, hconv, hdiv⟩ :=
      sqF
        (fun j => (A j).metric) (fun j => (A j).point) (by omega)
        (fun j => (A j).complete) (fun j => (A j).connection)
        (fun j => (A j).a6h) abo
    exact ⟨cF0 S.aoy.carrier θ,
      (fun j => A (φ j)), S, kZ, ow, hconv, hdiv, rfl⟩
  have hbound : ∀ k ∈ ranks, k ≤ N := by
    rintro k ⟨A, S, kZ, _, hconv, _, hk⟩
    let : ProperSpace S.aoy.carrier := kZ
    let : Nonempty S.aoy.carrier := ⟨S.aoy.base⟩
    have azd := hN (fun j => (A j).metric) (fun j => (A j).point)
      (fun j => (A j).connection) (fun j => (A j).complete)
      (fun j => (A j).a6h) hconv
    rw [← hk]
    exact (jeD azd).2.2
  have hbounded : BddAbove ranks := ⟨N, hbound⟩
  obtain ⟨A, S, kZ, ow, hconv, hdiv, hrank⟩ :=
    Nat.sSup_mem hnonempty hbounded
  let : ProperSpace S.aoy.carrier := kZ
  let : Nonempty S.aoy.carrier := ⟨S.aoy.base⟩
  have azd := hN (fun j => (A j).metric) (fun j => (A j).point)
    (fun j => (A j).connection) (fun j => (A j).complete)
    (fun j => (A j).a6h) hconv
  have kq := RiemannianMetric.jeE
    (fun j => (A j).metric) (fun j => (A j).point) (fun j => (A j).connection)
    (fun j => (A j).complete) (fun j => (A j).a6h) hconv
  refine ⟨A, S, kZ, ow, hconv, hdiv, kq, azd, ?_,
    (jeD azd).2.2, ?_⟩
  · intro α hα
    obtain ⟨L, hL⟩ :=
      RiemannianMetric.e8F.{0} n hα
    exact ⟨L, hL (fun j => (A j).metric) (fun j => (A j).point)
      (fun j => (A j).connection) (fun j => (A j).complete)
      (fun j => (A j).a6h) hconv⟩
  · intro A' S' a3J cqJ c68 fCw
    rw [hrank]
    exact le_csSup hbounded ⟨A', S', a3J, cqJ, c68, fCw, rfl⟩
end PoincareMT
end
end
section
noncomputable section
open Set Filter Topology MeasureTheory
open Poincare.GromovHausdorff Poincare.Alexandrov Poincare.apI
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
theorem sq4
    (n : ℕ) (hn : 2 ≤ n) (θ : ℝ) (hθ : 0 < θ) (bN7 : θ < Real.pi / 2) :
    ∃ N : ℕ,
      ∀ {M : ℕ → Type} [∀ j, TopologicalSpace (M j)]
        [∀ j, T3Space (M j)] [∀ j, PreconnectedSpace (M j)]
        [∀ j, MeasurableSpace (M j)] [∀ j, BorelSpace (M j)]
        [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M j)]
        [∀ j, IsManifold (𝓡 n) ∞ (M j)],
      ∀ (g : ∀ j, PoincareMT.RiemannianMetric n (M j))
        (D : ∀ j, PoincareMT.aO (g j))
        (hcomplete : ∀ j, PoincareMT.mC (g j))
        (hsec : ∀ j (x : M j) (v w : TangentSpace (𝓡 n) x),
          -1 ≤ (D j).oH x v w)
        (p q : ∀ j, M j)
        {V : axe.{0}} [ProperSpace V.carrier],
      aVe (fun j => (g j).toBasedMetricSpace (p j)) V →
      ∀ {σ aMd c aJv b ρ cap : ℝ},
      0 < σ → 0 ≤ c → c < Real.cos (2 * θ) → aMd < c → c < aJv →
      0 < ρ → ρ < σ * b / 2 → b ≤ cap →
      (∀ y : V.carrier, 0 < dist V.base y → dist V.base y ≤ b →
        aNs aJv V.base y) →
      ∀ B : V.carrier → ℝ,
      (∀ x : V.carrier, ∀ a : ℝ, 0 ≤ a → 2 * a ≤ cap →
        (∀ y : V.carrier, 0 < dist x y → dist x y < 2 * a →
          aNs aMd x y) → a ≤ B x) →
      (∀ y : V.carrier, y ≠ V.base → σ * B y ≤ dist y V.base) →
      (∀ j, ((g j).edist (p j) (q j)).toReal ≤ ρ) →
      (∀ j, letI := (g j).toMetricSpace
        aoR c b (q j) ≤ aoR c b (p j)) →
      (∀ j, letI := (g j).toMetricSpace
        ∀ z : M j, dist (p j) z ≤ ρ →
          aoR c b (q j) ≤ 2 * aoR c b z) →
      let a : ℕ → ℝ := fun j => letI := (g j).toMetricSpace; aoR c b (q j)
      Tendsto (fun j => ∫ x in (g j).ball (q j) (4 * a j),
        (D j).aF x ∂(g j).e6) atTop atTop →
      ∃ φ : ℕ → ℕ, ∃ hpos : ∀ j, 0 < a (φ j),
      let G := fun j => ac3 (g (φ j)) ((4 * a (φ j)) ^ 2)⁻¹
        (inv_pos.mpr (sq_pos_of_pos (mul_pos (by norm_num) (hpos j))))
      let DS := fun j => asA (g (φ j)) (D (φ j))
        ((4 * a (φ j)) ^ 2)⁻¹
        (inv_pos.mpr (sq_pos_of_pos (mul_pos (by norm_num) (hpos j))))
      ∃ S : aQW.{0},
        StrictMono φ ∧ (∀ j, 4 * a (φ j) ≤ 1) ∧
        ProperSpace S.aoy.carrier ∧
        (∀ x y : S.aoy.carrier, ∃ γ : ℝ → S.aoy.carrier,
          γ 0 = x ∧ γ 1 = y ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            dist (γ s) (γ t) = |s - t| * dist x y) ∧
        aVe
          (fun j => (G j).toBasedMetricSpace (q (φ j))) S.aoy ∧
        bsn S.aoy.carrier ∧
        bdk V.carrier θ N ∧
        bdk S.aoy.carrier θ N ∧
        (∀ k : ℕ, bEv θ V.base k →
          ∀ y : S.aoy.carrier, bEv θ y (k + 1)) ∧
        cF0 V.carrier θ <
          cF0 S.aoy.carrier θ ∧
        Tendsto (fun j => ∫ x in (G j).ball (q (φ j)) 1,
          (DS j).aF x ∂(G j).e6) atTop atTop := by
  classical
  obtain ⟨N, hN⟩ := ssU n (by omega) θ hθ bN7
  refine ⟨N, ?_⟩
  intro M _ _ _ _ _ _ _ g D hcomplete hsec p q V _ cX3
    σ aMd c aJv b ρ cap hσ hc hcθ aec aeB hρ hρb bBN aLC
    B hmax cj4 aV6 cqL aKC
  dsimp only
  intro hdiv
  let a : ℕ → ℝ := fun j => letI := (g j).toMetricSpace; aoR c b (q j)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hdiv.eventually (eventually_gt_atTop 0))
  let ψ : ℕ → ℕ := fun j => j + J
  have hψ : StrictMono ψ := fun i j hij => Nat.add_lt_add_right hij J
  have hpos (j : ℕ) : 0 < a (ψ j) := by
    by_contra! hj
    let : ConnectedSpace (M (ψ j)) := { toNonempty := ⟨p (ψ j)⟩ }
    let := (g (ψ j)).toMetricSpace
    have he : (g (ψ j)).ball (q (ψ j)) (4 * a (ψ j)) = ∅ := by
      rw [← (g (ψ j)).toMetricSpace_ball]
      exact Metric.ball_eq_empty.mpr (by linarith only [hj])
    have abo := hJ (ψ j) (by dsimp only [ψ]; omega)
    change 0 < ∫ x in (g (ψ j)).ball (q (ψ j)) (4 * a (ψ j)),
      (D (ψ j)).aF x ∂(g (ψ j)).e6 at abo
    rw [he, setIntegral_empty] at abo
    exact lt_irrefl _ abo
  have fCK : aVe
      (fun j => (g (ψ j)).toBasedMetricSpace (p (ψ j))) V := by
    intro r hr
    obtain ⟨δ, hδ, mo, ⟨⟨C, hC⟩, hdist⟩⟩ := cX3 r hr
    exact ⟨fun j => δ (ψ j), hδ.comp hψ.tendsto_atTop,
      fun j => mo (ψ j), ⟨C, fun j => hC (ψ j)⟩,
      hdist.comp hψ.tendsto_atTop⟩
  obtain ⟨ξ, S, hξ, cQ, kZ, ow, hnew, kq, eHe, dL4, hgrowth, hrank⟩ :=
    hN (fun j => g (ψ j)) (fun j => D (ψ j)) (fun j => hcomplete (ψ j))
      (fun j => hsec (ψ j)) (fun j => p (ψ j)) (fun j => q (ψ j)) fCK
      hσ hc hcθ aec aeB hρ hρb bBN aLC B hmax cj4
      (fun j => aV6 (ψ j)) (fun j => cqL (ψ j)) (fun j => aKC (ψ j)) hpos
  let φ : ℕ → ℕ := ψ ∘ ξ
  have hφ : StrictMono φ := hψ.comp hξ
  refine ⟨φ, fun j => hpos (ξ j), S, hφ, cQ, kZ, ow, hnew,
    kq, eHe, dL4, hgrowth, hrank, ?_⟩
  exact ssv
    (fun j => g (φ j)) (fun j => D (φ j)) (fun j => q (φ j))
    (fun j => 4 * a (φ j)) hn
    (fun j => mul_pos (by norm_num) (hpos (ξ j)))
    (Eventually.of_forall cQ) (hdiv.comp hφ.tendsto_atTop)
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter Topology
namespace Poincare.apI
theorem ssk
    {X : ℕ → Type} [∀ j, Qp (X j)]
    {Y : Type} [Qp Y] (E : ∀ j, Set (X j))
    {K : Set Y}
    (f : ∀ j, Y → X j)
    (hpair : ∀ y z, Tendsto (fun j => dist (f j y) (f j z)) atTop (𝓝 (dist y z)))
    (hK : Qk K)
    (aE3 : ∀ {ι : Type} [Finite ι] (y : ι → Y) (r : ι → ℝ),
      K ⊆ ⋃ i, Metric.ball (y i) (r i) →
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
        E j ⊆ ⋃ i, Metric.ball (f j (y i)) (r i + η))
    (F S : Finset Y) (B : Y → ℝ)
    (hB : ∀ y ∈ F, 0 < B y ∧ B y ≤ 1)
    (hcover : K \ (S : Set Y) ⊆
      ⋃ y ∈ F, Metric.ball y (B y / 4) \ {y})
    (q : ∀ j, S → X j)
    (hq : ∀ i, Tendsto (fun j => dist (f j i.val) (q j i)) atTop (𝓝 0))
    (σ : S → ℝ) (hσ : ∀ i, 0 < σ i) :
    ∃ A : Finset (Y × ℝ),
      (∀ a ∈ A, a.1 ∈ F ∧ 0 < a.2 ∧ a.2 ≤ 1 ∧ 3 * a.2 < 2 * B a.1) ∧
      (K ⊆
        (⋃ a ∈ A, {x | (113 / 96 : ℝ) * a.2 ≤ dist a.1 x ∧
          dist a.1 x ≤ (19 / 16 : ℝ) * a.2}) ∪ ⋃ i : S, Metric.ball i.val (σ i)) ∧
      ∀ᶠ j in atTop, E j ⊆
        (⋃ a ∈ A, {x | (113 / 96 : ℝ) * a.2 ≤ dist (f j a.1) x ∧
          dist (f j a.1) x ≤ (19 / 16 : ℝ) * a.2}) ∪
          ⋃ i : S, Metric.ball (q j i) (σ i) := by
  classical
  obtain ⟨E, e, he, hEc⟩ := nM8
    hK F S B (fun y hy => (hB y hy).1) hcover σ hσ
  let J := E
  have hej (z : J) : 0 < e z.val := (he z.val z.property).1
  have kGJ (z : J) : ∃ t : S ⊕ (Y × ℝ),
      match t with
      | .inl i => dist i.val z.val.val + 4 * e z.val < σ i
      | .inr a => a.1 ∈ F ∧ 0 < a.2 ∧ a.2 ≤ B a.1 / 3 ∧
          (113 / 96 : ℝ) * a.2 + 4 * e z.val < dist a.1 z.val.val ∧
          dist a.1 z.val.val + 4 * e z.val < (19 / 16 : ℝ) * a.2 := by
    rcases (he z.val z.property).2 with ⟨i, hi⟩ | ⟨y, hy, r, hr, hrB, hlo, hhi⟩
    · exact ⟨.inl i, hi⟩
    · exact ⟨.inr (y, r), hy, hr, hrB, hlo, hhi⟩
  choose tag cx6 using kGJ
  let A : Finset (Y × ℝ) := (Finset.univ.image tag).toRight
  have bso (z : J) (a : Y × ℝ) (hz : tag z = .inr a) : a ∈ A := by
    apply Finset.mem_toRight.mpr
    exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩
  have kGK : ∀ a ∈ A,
      a.1 ∈ F ∧ 0 < a.2 ∧ a.2 ≤ 1 ∧ 3 * a.2 < 2 * B a.1 := by
    intro a ha
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (Finset.mem_toRight.mp ha)
    have bn0 := cx6 z
    rw [hz] at bn0
    have hBa := hB a.1 bn0.1
    exact ⟨bn0.1, bn0.2.1, by linarith [bn0.2.2.1],
      by linarith [bn0.2.2.1]⟩
  have htarget : K ⊆
      (⋃ a ∈ A, {x | (113 / 96 : ℝ) * a.2 ≤ dist a.1 x ∧
        dist a.1 x ≤ (19 / 16 : ℝ) * a.2}) ∪ ⋃ i : S, Metric.ball i.val (σ i) := by
    intro x hx
    obtain ⟨z, hzE, hxz⟩ := mem_iUnion₂.mp (hEc hx)
    let zJ : J := ⟨z, hzE⟩
    have hez := hej zJ
    have hdist : dist z.val x < e z := Metric.mem_ball'.mp hxz
    have bn0 := cx6 zJ
    cases hz : tag zJ with
    | inl i =>
      rw [hz] at bn0
      apply Or.inr
      refine mem_iUnion.mpr ⟨i, Metric.mem_ball'.mpr ?_⟩
      have ht := dist_triangle i.val z.val x
      change dist i.val z.val + 4 * e z < σ i at bn0
      linarith
    | inr a =>
      rw [hz] at bn0
      apply Or.inl
      refine mem_iUnion₂.mpr ⟨a, bso zJ a hz, ?_, ?_⟩
      · have ht := dist_triangle a.1 x z.val
        rw [dist_comm x z.val] at ht
        have hlo := bn0.2.2.2.1
        change (113 / 96 : ℝ) * a.2 + 4 * e z < dist a.1 z.val at hlo
        linarith
      · have ht := dist_triangle a.1 z.val x
        have hhi := bn0.2.2.2.2
        change dist a.1 z.val + 4 * e z < (19 / 16 : ℝ) * a.2 at hhi
        linarith
  let T : Finset ℝ := insert 1 (E.image e)
  have hT : T.Nonempty := ⟨1, by simp [T]⟩
  let η := T.min' hT
  have hη : 0 < η := by
    have hm : η ∈ T := Finset.min'_mem T hT
    rcases Finset.mem_insert.mp hm with h1 | hi
    · simpa only [h1] using (show (0 : ℝ) < 1 by norm_num)
    · obtain ⟨z, hzE, hz⟩ := Finset.mem_image.mp hi
      simpa only [hz] using (he z hzE).1
  have hηe (z : J) : η ≤ e z.val := Finset.min'_le T _ (by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨z.val, z.property, rfl⟩)
  have eHc : K ⊆
      ⋃ z : J, Metric.ball z.val.val (e z.val) := by
    intro x hx
    obtain ⟨z, hzE, hz⟩ := mem_iUnion₂.mp (hEc hx)
    exact mem_iUnion.mpr ⟨⟨z, hzE⟩, hz⟩
  have g6u := aE3 (fun z : J => z.val.val) (fun z : J => e z.val)
    eHc η hη
  let cs : ∀ j, J → X j := fun j z =>
    match tag z with | .inl i => q j i | .inr a => f j a.1
  let ct : J → Y := fun z =>
    match tag z with | .inl i => i.val | .inr a => a.1
  have hcd (z : J) :
      Tendsto (fun j => dist (cs j z) (f j z.val.val)) atTop
        (𝓝 (dist (ct z) z.val.val)) := by
    cases hz : tag z with
    | inl i =>
      simp only [cs, ct, hz]
      apply (hpair i.val z.val.val).congr_dist
      exact squeeze_zero (fun _ => dist_nonneg)
        (fun j => dist_dist_dist_le_left (f j i.val) (q j i) (f j z.val.val)) (hq i)
    | inr a =>
      simp only [cs, ct, hz]
      exact hpair a.1 z.val.val
  have lZ : ∀ᶠ j in atTop, ∀ z : J,
      |dist (cs j z) (f j z.val.val) - dist (ct z) z.val.val| < e z.val := by
    apply eventually_all.mpr
    intro z
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hcd z) (e z.val) (hej z))
  refine ⟨A, kGK, htarget, ?_⟩
  filter_upwards [g6u, lZ] with j hj hcj
  intro x hx
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hj hx)
  have hzx : dist (f j z.val.val) x < e z.val + η := Metric.mem_ball'.mp hz
  have hez := hej z
  have hηz := hηe z
  obtain ⟨fCH, fCI⟩ := abs_lt.mp (hcj z)
  have hUp := dist_triangle (cs j z) (f j z.val.val) x
  have hLo := dist_triangle (cs j z) x (f j z.val.val)
  rw [dist_comm x (f j z.val.val)] at hLo
  have bn0 := cx6 z
  cases ht : tag z with
  | inl i =>
    rw [ht] at bn0
    apply Or.inr
    refine mem_iUnion.mpr ⟨i, Metric.mem_ball'.mpr ?_⟩
    simp only [cs, ct, ht] at fCH fCI hUp hLo
    linarith
  | inr a =>
    rw [ht] at bn0
    apply Or.inl
    refine mem_iUnion₂.mpr ⟨a, bso z a ht, ?_, ?_⟩
    · simp only [cs, ct, ht] at fCH fCI hUp hLo
      linarith [bn0.2.2.2.1]
    · simp only [cs, ct, ht] at fCH fCI hUp hLo
      linarith [bn0.2.2.2.2]
end Poincare.apI
end
section
noncomputable section
open Set Filter PoincareMT
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
private theorem swH
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M] [IsManifold (𝓡 (n+1)) ∞ M]
    {g : RiemannianMetric (n+1) M} (D : aO g)
    {u h : M → ℝ}
    (hu : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ u)
    (hh : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ h)
    (U : TopologicalSpace.Opens M) (hc : mC g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 (n+1)) x), -1 ≤ D.oH x v w)
    {r τ : ℝ} (hr : 0<r) (a9N : r≤1/2) (e8J : (1/2:ℝ)≤τ) (hτ1 : τ≤1)
    (p : M) (t : ℝ)
    (lU : ∀ x, u x=t → x∈g.ball p (2*r))
    (adr : ∀ x, u x=t →
      {y | g.edist x y ≤ ENNReal.ofReal ((τ*r/1024)/16)} ⊆ U)
    (oR : ∀ x∈U, (1/2:ℝ)≤g.cV x (D.gradient u x) ∧
      g.cV x (D.gradient u x)≤1 ∧
      (1/2:ℝ)≤g.cV x (D.gradient h x) ∧
      g.cV x (D.gradient h x)≤1 ∧
      g.inner x (D.gradient u x) (D.gradient h x)≤ -(1/8:ℝ) ∧
      ∀ v:TangentSpace (𝓡 (n+1)) x,
        D.k8 u x v v≤(3/(τ*r/1024))*g.inner x v v ∧
        D.k8 h x v v≤(3/(τ*r/1024))*g.inner x v v) :
    let c : ℝ := ((2*r)^2)⁻¹
    let hc' : 0<c := by dsimp [c]; positivity
    let G := ac3 g c hc'
    let u' := fun x => Real.sqrt c * u x
    let hu' : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ u' := contMDiff_const.mul hu
    ∃ hreg : ∀ x∈U, mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) u' x ≠ 0,
      letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1)))=n+1) :=
        ⟨finrank_euclideanSpace_fin⟩
      letI := ahu hu' U hreg n (Real.sqrt c*t)
      letI := alx hu' U hreg n (Real.sqrt c*t)
      let L := akZ u' U (Real.sqrt c*t)
      let gL := G.arI hu' U hreg (Real.sqrt c*t)
      let N := ⌈RiemannianMetric.akE (n+1) 1 3 /
        RiemannianMetric.akE (n+1) 1 (1/10485760)⌉₊
      mC gL ∧ Finite (ConnectedComponents L) ∧
        Nat.card (ConnectedComponents L)≤N ∧
        ∀ x y:L, y∈connectedComponent x →
          gL.edist x y≤ENNReal.ofReal ((N:ℝ)*18*Real.exp (3/10)) := by
  let c : ℝ := ((2*r)^2)⁻¹
  have hc' : 0<c := by dsimp [c]; positivity
  let G := ac3 g c hc'
  let DS := asA g D c hc'
  let u' := fun x => Real.sqrt c*u x
  let h' := fun x => Real.sqrt c*h x
  have hu' : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ u' := contMDiff_const.mul hu
  have hh' : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ h' := contMDiff_const.mul hh
  have hτ : 0<τ := by linarith
  have yT : Real.sqrt c=(2*r)⁻¹ := by
    dsimp [c]
    rw [Real.sqrt_inv,Real.sqrt_sq (by positivity)]
  have gk3 : 0<Real.sqrt c := Real.sqrt_pos.mpr hc'
  have cyg (x:M) : u' x=Real.sqrt c*t ↔ u x=t := by
    change Real.sqrt c * u x = Real.sqrt c * t ↔ u x = t
    constructor
    · exact mul_left_cancel₀ gk3.ne'
    · exact congrArg (fun z => Real.sqrt c * z)
  have hGr (x y:M) : G.edist x y = ENNReal.ofReal ((2*r)⁻¹)*g.edist x y := by
    rw [beT,yT]
  have cX2 : ∀ x (v w:TangentSpace (𝓡 (n+1)) x),
      -1≤DS.oH x v w := by
    intro x v w
    rw [cN6]
    dsimp [c]
    rw [inv_inv]
    have he := mul_le_mul_of_nonneg_left (hsec x v w) (sq_nonneg (2*r))
    nlinarith
  have hH : 0≤6144/τ := by positivity
  have hρ : 0<τ/2621440 := by positivity
  have hρ1 : τ/2621440≤1 := by linarith
  have jg : (3/(τ*r/1024))/Real.sqrt c=6144/τ := by
    rw [yT]
    field_simp [hr.ne', hτ.ne']
    ring
  have hgU (x:M) (hx:x∈U) :
      (1/2:ℝ)≤G.cV x (DS.gradient u' x) ∧
      G.cV x (DS.gradient u' x)≤1 := by
    rw [show DS.gradient u' x = G.gradient u' x from rfl,
      jeW]
    exact ⟨(oR x hx).1,(oR x hx).2.1⟩
  have hgH (x:M) (hx:x∈U) :
      (1/2:ℝ)≤G.cV x (DS.gradient h' x) ∧
      G.cV x (DS.gradient h' x)≤1 := by
    rw [show DS.gradient h' x = G.gradient h' x from rfl,
      jeW]
    exact ⟨(oR x hx).2.2.1,(oR x hx).2.2.2.1⟩
  have hp (x:M) (hx:x∈U) :
      G.inner x (DS.gradient u' x) (DS.gradient h' x)≤ -(1/8:ℝ) := by
    change G.inner x (G.gradient u' x) (G.gradient h' x)≤_
    rw [fCR]
    exact (oR x hx).2.2.2.2.1
  have hhu (x:M) (hx:x∈U) (v:TangentSpace (𝓡 (n+1)) x) :
      DS.k8 u' x v v≤(6144/τ)*G.inner x v v := by
    simpa only [jg] using gk4 g D c hc' u x v
      (3/(τ*r/1024)) ((oR x hx).2.2.2.2.2 v).1
  have hhh (x:M) (hx:x∈U) (v:TangentSpace (𝓡 (n+1)) x) :
      DS.k8 h' x v v≤(6144/τ)*G.inner x v v := by
    simpa only [jg] using gk4 g D c hc' h x v
      (3/(τ*r/1024)) ((oR x hx).2.2.2.2.2 v).2
  have g6P (x:M) (hx:u' x=Real.sqrt c*t) : x∈G.ball p 1 := by
    rw [d2v,yT]
    simpa only [div_inv_eq_mul,one_mul] using lU x ((cyg x).mp hx)
  have g6w (x:M) (hx:u' x=Real.sqrt c*t) :
      {y | G.edist x y≤ENNReal.ofReal (80*(τ/2621440))}⊆U := by
    intro y hy
    apply adr x ((cyg x).mp hx)
    have ha : 0<2*r := by positivity
    have he := mul_le_mul' (le_refl (ENNReal.ofReal (2*r))) hy
    rw [hGr,←mul_assoc,←ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
      ENNReal.ofReal_one,one_mul,←ENNReal.ofReal_mul ha.le] at he
    change g.edist x y ≤ ENNReal.ofReal _
    convert he using 1 <;> congr 1 <;> ring
  obtain ⟨hreg,kHr,hfinite,hcard,hdiam⟩ :=
    DS.swI hu' hh' U
      hH hρ hρ1 hgU hgH hp (fun x hx v _ => hhu x hx v) (fun x hx v _ => hhh x hx v)
      (cj3 g c hc' hc) cX2 p (Real.sqrt c*t)
      g6P g6w
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1)))=n+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hu' U hreg n (Real.sqrt c*t)
  let := alx hu' U hreg n (Real.sqrt c*t)
  have hden : RiemannianMetric.akE (n+1) 1 (1/10485760) ≤
      RiemannianMetric.akE (n+1) 1 ((τ/2621440)/2) :=
    RiemannianMetric.nM3 (n+1) (by norm_num)
      (by norm_num) (by linarith)
  have hcount : ⌈RiemannianMetric.akE (n+1) 1 3 /
      RiemannianMetric.akE (n+1) 1 ((τ/2621440)/2)⌉₊ ≤
      ⌈RiemannianMetric.akE (n+1) 1 3 /
        RiemannianMetric.akE (n+1) 1 (1/10485760)⌉₊ := by
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_left
      (RiemannianMetric.jeJ (n+1) (by norm_num) (by norm_num))
      (RiemannianMetric.bl1 (by omega : 1≤n+1) (by norm_num) (by norm_num)) hden
  refine ⟨hreg,kHr,hfinite,hcard.trans hcount,?_⟩
  intro x y hxy
  apply (hdiam x y hxy).trans
  apply ENNReal.ofReal_le_ofReal
  have hnum : 128*(6144/τ)*(τ/2621440)=(3/10:ℝ) := by field_simp [hτ.ne']; ring
  rw [hnum]
  have fCV : (⌈RiemannianMetric.akE (n+1) 1 3 /
      RiemannianMetric.akE (n+1) 1 ((τ/2621440)/2)⌉₊:ℝ) ≤
      ⌈RiemannianMetric.akE (n+1) 1 3 /
        RiemannianMetric.akE (n+1) 1 (1/10485760)⌉₊ := by exact_mod_cast hcount
  have cQ : 18*(τ/2621440)≤18 := by linarith
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right fCV
      (show 0≤18*(τ/2621440)*Real.exp (3/10) by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right cQ (Real.exp_pos (3/10)).le) (Nat.cast_nonneg _)
    _ = _ := by ring
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
private theorem swJ
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M] [IsManifold (𝓡 (n+1)) ∞ M]
    (g : RiemannianMetric (n+1) M) (hc : mC g)
    {F v : M → ℝ} (hF : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ F)
    (hv : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ v)
    (U : TopologicalSpace.Opens M)
    (e8X : ∀ x∈U, mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) v x≠0)
    {t d r c : ℝ} (hr : 0<r) (hc' : 0<c) (yT : Real.sqrt c=(2*r)⁻¹)
    (bsm : ∀ x, F x=t → mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) F x≠0)
    (he : ∀ x, F x=t ↔ x∈U ∧ v x=d)
    (N : ℕ)
    (hfinite : Finite (ConnectedComponents (akZ v U d)))
    (hcard : Nat.card (ConnectedComponents (akZ v U d))≤N)
    (hdiam : letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1)))=n+1) :=
        ⟨finrank_euclideanSpace_fin⟩
      letI := ahu hv U e8X n d
      letI := alx hv U e8X n d
      ∀ x y:akZ v U d, y∈connectedComponent x →
        ((ac3 g c hc').arI hv U e8X d).edist x y≤
          ENNReal.ofReal ((N:ℝ)*18*Real.exp (3/10))) :
    let V := g.ahS hF
    let hreg := g.atu hF
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1)))=n+1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hF V hreg n t
    letI := alx hF V hreg n t
    let L := akZ F V t
    let gL := g.arI hF V hreg t
    mC gL ∧ Finite (ConnectedComponents L) ∧
      Nat.card (ConnectedComponents L)≤N ∧
      ∀ x y:L, y∈connectedComponent x →
        gL.edist x y≤ENNReal.ofReal ((N:ℝ)*36*Real.exp (3/10)*r) := by
  let V := g.ahS hF
  let hreg := g.atu hF
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1)))=n+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hF V hreg n t
  let := alx hF V hreg n t
  let := ahu hv U e8X n d
  let := alx hv U e8X n d
  let L := akZ F V t
  let gL := g.arI hF V hreg t
  have je8 : F ⁻¹' {t} ⊆ (V:Set M) := by
    intro x hx
    exact (g.cx4 hF x).mpr (bsm x hx)
  have he' : ∀ x, (x∈V ∧ F x=t) ↔ (x∈U ∧ v x=d) := by
    intro x
    exact ⟨fun hx => (he x).mp hx.2, fun hx => ⟨je8 ((he x).mpr hx),(he x).mpr hx⟩⟩
  let e := g5U hF hv n hreg e8X he'
  have hsurj := e.symm.contMDiff.continuous.connectedComponentsMap_surjective e.symm.surjective
  let := hfinite
  have hfin : Finite (ConnectedComponents L) :=
    Finite.of_surjective _ hsurj
  have hcount : Nat.card (ConnectedComponents L)≤N :=
    (Nat.card_le_card_of_surjective _ hsurj).trans hcard
  have hemb : Topology.IsClosedEmbedding (aai F V t) := by
    refine ⟨bHy F V t,?_⟩
    rw [emw,inter_eq_right.mpr je8]
    exact isClosed_singleton.preimage hF.continuous
  refine ⟨je9 gL g
    (aTb hF V hreg n t) hemb
    (g.d2y hF V hreg t) hc,hfin,hcount,?_⟩
  intro x y hxy
  have hexy := hdiam (e x) (e y) (e.contMDiff.continuous.mapsTo_connectedComponent x hxy)
  have a49 := swK hF hv hreg e8X he'
    (ac3 g c hc') x y
  change ((ac3 g c hc').arI hv U e8X d).edist
    (e x) (e y) = _ at a49
  rw [a49,swL,yT] at hexy
  have ha : 0<2*r := by positivity
  have hb := mul_le_mul' (le_refl (ENNReal.ofReal (2*r))) hexy
  rw [←mul_assoc,←ENNReal.ofReal_mul ha.le,mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one,one_mul,←ENNReal.ofReal_mul ha.le] at hb
  convert hb using 1 <;> congr 1 <;> ring
end PoincareMT.RiemannianMetric
theorem PoincareMT.RiemannianMetric.ssI
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M] [IsManifold (𝓡 (n+1)) ∞ M]
    (g : RiemannianMetric (n+1) M) (D : aO g)
    (hc : mC g)
    (hsec : ∀ x (v w:TangentSpace (𝓡 (n+1)) x), -1≤D.oH x v w)
    {F u h : M → ℝ}
    (hF : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ F)
    (hu : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ u)
    (hh : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ h)
    (U : TopologicalSpace.Opens M) {r τ : ℝ}
    (hr : 0<r) (a9N : r≤1/2) (e8J : (1/2:ℝ)≤τ) (hτ1 : τ≤1)
    (hFu : ∀ x, F x=u x/(2*τ)) (p:M) (t:ℝ)
    (bsm : ∀ x, F x=t → mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) F x≠0)
    (lU : ∀ x, F x=t → x∈g.ball p (2*r))
    (adr : ∀ x, F x=t →
      {y | g.edist x y≤ENNReal.ofReal ((τ*r/1024)/16)}⊆U)
    (oR : ∀ x∈U,
      (1/2:ℝ)≤g.cV x (D.gradient u x) ∧
      g.cV x (D.gradient u x)≤1 ∧
      (1/2:ℝ)≤g.cV x (D.gradient h x) ∧
      g.cV x (D.gradient h x)≤1 ∧
      g.inner x (D.gradient u x) (D.gradient h x)≤ -(1/8:ℝ) ∧
      ∀ v:TangentSpace (𝓡 (n+1)) x,
        D.k8 u x v v≤(3/(τ*r/1024))*g.inner x v v ∧
        D.k8 h x v v≤(3/(τ*r/1024))*g.inner x v v) :
    let V := g.ahS hF
    let hreg := g.atu hF
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1)))=n+1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hF V hreg n t
    letI := alx hF V hreg n t
    let L := akZ F V t
    let gL := g.arI hF V hreg t
    let N := ⌈akE (n+1) 1 3 / akE (n+1) 1 (1/10485760)⌉₊
    mC gL ∧ Finite (ConnectedComponents L) ∧
      Nat.card (ConnectedComponents L)≤N ∧
      ∀ x y:L, y∈connectedComponent x →
        gL.edist x y≤ENNReal.ofReal ((N:ℝ)*36*Real.exp (3/10)*r) := by
  have hτ : 0<τ := by linarith
  have jfa (x:M) : F x=t ↔ u x=2*τ*t := by
    rw [hFu x,div_eq_iff (by positivity : 2*τ≠0)]
    constructor <;> intro hx <;> nlinarith only [hx]
  obtain ⟨hreg,jeu,hfinite,hcard,hdiam⟩ :=
    D.swH hu hh U hc hsec hr a9N e8J hτ1 p (2*τ*t)
      (fun x hx => lU x ((jfa x).mpr hx))
      (fun x hx => adr x ((jfa x).mpr hx)) oR
  let c : ℝ := ((2*r)^2)⁻¹
  have hc' : 0<c := by dsimp [c]; positivity
  let v := fun x => Real.sqrt c*u x
  have hv : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ v := contMDiff_const.mul hu
  have yT : Real.sqrt c=(2*r)⁻¹ := by
    dsimp [c]
    rw [Real.sqrt_inv,Real.sqrt_sq (by positivity)]
  have he (x:M) : F x=t ↔ x∈U ∧ v x=Real.sqrt c*(2*τ*t) := by
    constructor
    · intro hx
      refine ⟨adr x hx ?_,?_⟩
      · simp only [Set.mem_ofPred_eq,RiemannianMetric.edist,Manifold.riemannianEDist_self]
        exact bot_le
      · dsimp [v]
        rw [(jfa x).mp hx]
    · intro hx
      apply (jfa x).mpr
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr hc').ne' hx.2
  exact g.swJ hc hF hv U hreg hr hc' yT bsm he
    _ hfinite hcard hdiam
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
private theorem nOi {r δ : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) (bOb : δ ≤ 1 / 4) :
    (4 / (3 * (r / 2 - δ * r / 1024)) + r + δ / 8) * r ≤ 5 := by
  have hT : δ * r / 1024 ≤ r / 64 := by
    nlinarith [mul_le_mul_of_nonneg_right bOb hr.le]
  have hden : 0 < 3 * (r / 2 - δ * r / 1024) := by linarith
  have fO : 4 / (3 * (r / 2 - δ * r / 1024)) * r ≤ 3 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    linarith
  have hsq : r ^ 2 ≤ 1 := by nlinarith
  have hη : δ / 8 * r ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right bOb hr.le]
  nlinarith only [fO, hsq, hη]
private theorem swM {r δ : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) (bOb : δ ≤ 1 / 4) :
    let T := δ * r / 1024
    let ε := δ ^ 2 * r / 1048576
    let H := 4 / (3 * (r / 2 - T)) + r + δ / 8
    ε < r / 8 ∧ 2 * ε / T + H * T / 2 < 1 - δ / 8 ∧
      (1 - δ) * (1 + δ / 8) ≤ 1 - δ / 8 - 2 * ε / T - H * T / 2 := by
  let T := δ * r / 1024
  let ε := δ ^ 2 * r / 1048576
  let H := 4 / (3 * (r / 2 - T)) + r + δ / 8
  have hH : H * r ≤ 5 := nOi hr hr1 hδ bOb
  have yJ : 2 * ε / T = δ / 512 := by
    dsimp only [ε, T]
    field_simp
    ring
  have hHT : H * T / 2 ≤ 5 * δ / 2048 := by
    have h := mul_le_mul_of_nonneg_right hH hδ.le
    dsimp only [T]
    nlinarith only [h]
  have bdl : 2 * ε / T + H * T / 2 ≤ 9 * δ / 2048 := by
    rw [yJ]
    linarith
  have hε : ε < r / 8 := by
    have hsq : δ ^ 2 ≤ 1 / 16 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hsq hr.le
    dsimp only [ε]
    nlinarith only [h, hr]
  exact ⟨hε, by change 2 * ε / T + H * T / 2 < _; linarith,
    by change (1 - δ) * (1 + δ / 8) ≤ 1 - δ / 8 - 2 * ε / T - H * T / 2
       nlinarith [sq_nonneg δ]⟩
theorem swN
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (hsec : ∀ x : M, ∀ v w : TangentSpace (𝓡 n) x,
      -1 ≤ D.oH x v w)
    (p : M) {ι : Type*} [Finite ι] (f h : ι → M → ℝ)
    {U : Set M} (hU : IsOpen U)
    (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i))
    {b4p C q : ℝ} (e8W : 0 ≤ b4p) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hpair : ∀ i x, x ∈ U →
      g.cV x (D.gradient (f i) x) ≤ 1 ∧
      g.cV x (D.gradient (h i) x) ≤ 1 ∧
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * b4p)
    (agQ : ∀ i x, x ∈ U → ∀ v : TangentSpace (𝓡 n) x,
      D.k8 (f i) x v v ≤ C * g.inner x v v ∧
      D.k8 (h i) x v v ≤ C * g.inner x v v)
    {r δ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hδ : 0 < δ) (bOb : δ ≤ 1 / 4)
    (hball : ∀ x, g.edist p x ≤ ENNReal.ofReal (4 * r) → x ∈ U)
    (aLC : ∀ y : M, r / 2 < (g.edist p y).toReal →
      (g.edist p y).toReal < 3 * r → ∀ s : ℝ, 0 < s →
        ∃ z : M, (g.edist y z).toReal < s ∧
          (1 - δ / 8) * (g.edist y z).toReal <
            (g.edist p z).toReal - (g.edist p y).toReal) :
    let τ := 1 / (1 + δ / 8)
    let ε := δ ^ 2 * r / 1048576
    let I := Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8))
    ∃ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧
      IsProperMap (I.restrictPreimage u) ∧
      (∀ x : M, u x ∈ I → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x ≠ 0) ∧
      (∀ x : M, u x ∈ I →
        r < (g.edist p x).toReal ∧ (g.edist p x).toReal < 2 * r) ∧
      ∀ x : M, r < (g.edist p x).toReal → (g.edist p x).toReal < 2 * r →
        |u x - τ * (g.edist p x).toReal| ≤ τ * ε ∧
        1 - δ ≤ g.cV x (D.gradient u x) ∧
        g.cV x (D.gradient u x) ≤ 1 ∧
        (∀ v : TangentSpace (𝓡 n) x,
          D.k8 u x v v ≤ (5 / r) * g.inner x v v) ∧
        ((∀ i, |f i x - f i p| ≤ q) → ∀ i,
          |g.inner x (D.gradient u x) (D.gradient (f i) x)| ≤
            τ * (4 * Real.sqrt b4p + 3 * q / r + 2 * C * r + δ / 8) ∧
          |g.inner x (D.gradient u x) (D.gradient (h i) x)| ≤
            τ * (4 * Real.sqrt b4p + 3 * q / r + 2 * C * r + δ / 8)) := by
  let : ConnectedSpace M := { toNonempty := ⟨p⟩ }
  let T := δ * r / 1024
  let ε := δ ^ 2 * r / 1048576
  let η := δ / 8
  let H := 4 / (3 * (r / 2 - T)) + r + η
  let L := 1 - δ / 8 - 2 * ε / T - H * T / 2
  let τ := 1 / (1 + δ / 8)
  have hT : 0 < T := by dsimp only [T]; positivity
  have dL7 : T ≤ r / 64 := by
    dsimp only [T]
    nlinarith [mul_le_mul_of_nonneg_right bOb hr.le]
  have hTr : T < r / 2 := by linarith
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  have hH : H * r ≤ 5 := nOi hr hr1 hδ bOb
  have a8C : 0 < H := by dsimp only [H]; positivity
  have bEw : H ≤ 5 / r := (le_div_iff₀ hr).mpr hH
  have hden : 0 < 1 + δ / 8 := by positivity
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have kG6 : τ ≤ 1 := by
    dsimp only [τ]
    exact (div_le_one hden).mpr (by linarith)
  have bdl := swM hr hr1 hδ bOb
  change ε < r / 8 ∧ 2 * ε / T + H * T / 2 < 1 - δ / 8 ∧
    (1 - δ) * (1 + δ / 8) ≤ L at bdl
  have jG : 1 - δ ≤ τ * L := by
    dsimp only [τ]
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ hden).mpr bdl.2.2
  obtain ⟨rho, jD, nOj⟩ :=
    g.svj D hc
      (K := 1) zero_le_one hsec p f h hU hf hh e8W hC hpair agQ
      (r := r / 2 - T) (R := 3 * r + T) (R' := 4 * r)
      (by linarith) (by linarith) hball hq hε hη
  have aB6 : 4 / (3 * (r / 2 - T)) + 1 * (4 * r) / 4 + η = H := by
    dsimp only [H]; ring
  have hub (x : M) (hx : r / 2 - T < (g.edist p x).toReal)
      (hx' : (g.edist p x).toReal < 3 * r + T) :
      |rho x - (g.edist p x).toReal| ≤ ε ∧
      g.cV x (D.gradient rho x) ≤ 1 + η ∧
      ∀ v : TangentSpace (𝓡 n) x, D.k8 rho x v v ≤ H * g.inner x v v := by
    have hb := nOj x hx.le hx'.le
    exact ⟨hb.1, hb.2.1, aB6 ▸ hb.2.2.1⟩
  have heq : (δ / 8 * T + 2 * ε) / T = δ / 8 + 2 * ε / T := by
    field_simp
  have cQ : (δ / 8 * T + 2 * ε) / T + H * T / 2 < 1 := by
    rw [heq]
    linarith [bdl.2.1]
  have ow (x : M) (hx : r < (g.edist p x).toReal)
      (hx' : (g.edist p x).toReal < 2 * r) :
      ∃ q : M, T ≤ (g.edist x q).toReal ∧
        (g.edist p x).toReal + (g.edist x q).toReal - (g.edist p q).toReal ≤
          δ / 8 * T := by
    obtain ⟨q, hq, he⟩ := g.nOk hc p
      (r := r) (R := 2 * r) (c := 1 - δ / 8) hT (by linarith)
      (fun y hy hy' => aLC y (by linarith) (by linarith)) x hx.le hx'.le
    refine ⟨q, hq.ge, ?_⟩
    convert he using 1
    ring
  obtain ⟨v, hv, kZ, _, sW, hbounds⟩ :=
    g.swO D hc p jD
      (r₀ := r / 2) (r₁ := r) (R₀ := 2 * r) (R₁ := 3 * r)
      (T := T) (ε := ε) (η := η) (δ := δ / 8 * T) (H := H)
      (a := 9 * r / 8) (b := 15 * r / 8)
      hT (by linarith) (by linarith) (by linarith) (by positivity)
      (by linarith) (by linarith [bdl.1]) (by linarith [bdl.1])
      cQ hub ow
  have e8Y : 1 - (δ / 8 * T + 2 * ε) / T - H * T / 2 = L := by
    rw [heq]
    dsimp only [L]
    ring
  let u := fun x => τ * v x
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u := contMDiff_const.mul hv
  have oR (x : M) : D.gradient u x = τ • D.gradient v x := by
    apply (g.akx x).injective
    ext w
    rw [D.aha, bsq]
    simp only [map_smul, smul_apply, smul_eq_mul, D.aha]
  have hnorm (x : M) :
      g.cV x (D.gradient u x) = τ * g.cV x (D.gradient v x) := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    rw [oR]
    change ‖τ • D.gradient v x‖ = τ * ‖D.gradient v x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
  let I := Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8))
  have gld (x : M) (hx : u x ∈ I) :
      r < (g.edist p x).toReal ∧ (g.edist p x).toReal < 2 * r := by
    apply sW x
    simpa only [u, I, mem_Ioo, mul_lt_mul_iff_right₀ hτ] using hx
  have nOl (x : M) (hx : r < (g.edist p x).toReal)
      (hx' : (g.edist p x).toReal < 2 * r) :
      |u x - τ * (g.edist p x).toReal| ≤ τ * ε ∧
      1 - δ ≤ g.cV x (D.gradient u x) ∧
      g.cV x (D.gradient u x) ≤ 1 ∧
      (∀ w : TangentSpace (𝓡 n) x,
        D.k8 u x w w ≤ (5 / r) * g.inner x w w) ∧
      ((∀ i, |f i x - f i p| ≤ q) → ∀ i,
        |g.inner x (D.gradient u x) (D.gradient (f i) x)| ≤
          τ * (4 * Real.sqrt b4p + 3 * q / r + 2 * C * r + δ / 8) ∧
        |g.inner x (D.gradient u x) (D.gradient (h i) x)| ≤
          τ * (4 * Real.sqrt b4p + 3 * q / r + 2 * C * r + δ / 8)) := by
    obtain ⟨hlocal, hvalue, nW, apz, dxe⟩ := hbounds x hx hx'
    rw [e8Y] at nW
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change |τ * v x - τ * (g.edist p x).toReal| ≤ τ * ε
      rw [← mul_sub, abs_mul, abs_of_pos hτ]
      exact mul_le_mul_of_nonneg_left hvalue hτ.le
    · rw [hnorm]
      exact jG.trans (mul_le_mul_of_nonneg_left nW hτ.le)
    · rw [hnorm]
      calc
        _ ≤ τ * (1 + η) := mul_le_mul_of_nonneg_left apz hτ.le
        _ = 1 := by dsimp only [τ, η]; field_simp
    · intro w
      change D.k8 (fun y => τ * v y) x w w ≤ _
      rw [D.ceg]
      have hw : 0 ≤ g.inner x w w := by
        by_cases hw : w = 0
        · simp [hw]
        · exact (g.pos x w hw).le
      calc
        _ ≤ τ * (H * g.inner x w w) :=
          mul_le_mul_of_nonneg_left (dxe w) hτ.le
        _ = (τ * H) * g.inner x w w := by ring
        _ ≤ (5 / r) * g.inner x w w := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right kG6 a8C.le).trans (by simpa using bEw)) hw
    · intro oW i
      have kHs : D.gradient v x = D.gradient rho x := by
        simp only [aO.gradient, Poincare.aMc hlocal]
      have nOm := (nOj x (by linarith) (by linarith)).2.2.2 oW i
      have aeWD : q / (r / 2 - T) ≤ 3 * q / r := by
        calc
          _ ≤ q / (r / 3) := div_le_div_of_nonneg_left hq (by positivity) (by linarith)
          _ = 3 * q / r := by ring
      have hB : 4 * Real.sqrt b4p + q / (r / 2 - T) + C * (4 * r) / 2 + η ≤
          4 * Real.sqrt b4p + 3 * q / r + 2 * C * r + δ / 8 := by
        dsimp only [η]
        linarith
      have nOn := And.intro (nOm.1.trans hB) (nOm.2.trans hB)
      rw [oR, kHs]
      simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_of_pos hτ]
      exact ⟨mul_le_mul_of_nonneg_left nOn.1 hτ.le,
        mul_le_mul_of_nonneg_left nOn.2 hτ.le⟩
  have jfb : IsProperMap (I.restrictPreimage u) := by
    let target : Ioo (9 * r / 8) (15 * r / 8) ≃ₜ I :=
      (Homeomorph.mulLeft₀ τ hτ.ne').subtype (fun x => by
        change x ∈ Ioo (9 * r / 8) (15 * r / 8) ↔
          τ * x ∈ Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8))
        simp only [mem_Ioo, mul_lt_mul_iff_right₀ hτ])
    let source : (u ⁻¹' I) ≃ₜ (v ⁻¹' Ioo (9 * r / 8) (15 * r / 8)) :=
      (Homeomorph.refl M).subtype (fun x => by
        change τ * v x ∈ Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8)) ↔
          v x ∈ Ioo (9 * r / 8) (15 * r / 8)
        simp only [mem_Ioo, mul_lt_mul_iff_right₀ hτ])
    exact (target.isProperMap.comp kZ).comp source.isProperMap
  refine ⟨u, hu, jfb, ?_, gld, nOl⟩
  intro x hx
  apply (g.b8S u x).mp
  exact (by linarith : 0 < 1 - δ).trans_le
    (nOl x (gld x hx).1 (gld x hx).2).2.1
end PoincareMT.RiemannianMetric
end
end
section
open Set Function TopologicalSpace MeasureTheory PoincareMT
open Poincare.Geometry.Manifold.aEk Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology Bundle
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false
universe u
theorem PoincareMT.RiemannianMetric.syl
    (m k : ℕ) (hm : 1 ≤ m) {δ ℓ H η C₀ : ℝ}
    (hδ : 0 ≤ δ) (cQ : δ ≤ 1 / (256 * ((k : ℝ) + 2)^2))
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hH : 0 ≤ H) (hη : 0 < η) (hC₀ : 0 ≤ C₀) :
    let ρ := min 1 (η / 80)
    let A := 9 * Real.exp (256 * H * ρ)
    let q := ρ / (4 * A ^ (k + 1))
    let N := ⌈PoincareMT.RiemannianMetric.akE ((m + 2) + k) 1 3 /
      PoincareMT.RiemannianMetric.akE ((m + 2) + k) 1 (q / 2)⌉₊
    let Λ := max 1 ((N : ℝ) * ρ)
    let β := min (40 * ρ) (q / 4)
    ∃ B : ℝ, 0 < B ∧
      ∀ (M : Type u) [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
        [MeasurableSpace M] [BorelSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin ((m + 2) + k))) M]
        [IsManifold (𝓡 ((m + 2) + k)) ∞ M],
        PoincareMT.dxd ((m + 2) + k) (m + 1) (k + 1)
          (by omega) M δ (Λ * H) (β / Λ) C₀ →
        ∀ (g : PoincareMT.RiemannianMetric ((m + 2) + k) M)
          (D : PoincareMT.aO g),
          PoincareMT.mC g →
          (∀ x (v w : TangentSpace (𝓡 ((m + 2) + k)) x),
            -1 ≤ D.oH x v w) →
          ∀ (f h : Fin k → M → ℝ) (F G : M → ℝ)
            (hf : ∀ i, ContMDiff (𝓡 ((m + 2) + k)) 𝓘(ℝ, ℝ) ∞ (f i))
            (_hh : ∀ i, ContMDiff (𝓡 ((m + 2) + k)) 𝓘(ℝ, ℝ) ∞ (h i))
            (hF : ContMDiff (𝓡 ((m + 2) + k)) 𝓘(ℝ, ℝ) ∞ F)
            (_hG : ContMDiff (𝓡 ((m + 2) + k)) 𝓘(ℝ, ℝ) ∞ G)
            (U : Opens M) (p : M) (r b : ℝ),
            0 < r → r ≤ 1 / 2 → Λ * r ≤ 1 →
            let f' := Fin.cons F f
            let h' := Fin.cons G h
            (∀ x ∈ U, ∀ i,
              g.cV x (D.gradient (f' i) x) ≤ 1 ∧
              g.cV x (D.gradient (h' i) x) ≤ 1) →
            (∀ x ∈ U, ∀ i,
              g.inner x (D.gradient (f' i) x) (D.gradient (h' i) x) ≤ -1 + 2 * δ) →
            (∀ x ∈ U, ∀ i j, i ≠ j →
              |g.inner x (D.gradient (f' i) x) (D.gradient (f' j) x)| ≤ δ ∧
              |g.inner x (D.gradient (f' i) x) (D.gradient (h' j) x)| ≤ δ ∧
              |g.inner x (D.gradient (h' i) x) (D.gradient (f' j) x)| ≤ δ ∧
              |g.inner x (D.gradient (h' i) x) (D.gradient (h' j) x)| ≤ δ) →
            (∀ x ∈ U, ∀ i j, i ≠ j →
              g.inner x (D.gradient (f' i) x) (D.gradient (f' j) x) ≤ 0) →
            (∀ x ∈ U, ∀ i v,
              D.k8 (f' i) x v v ≤ (H / r) * g.inner x v v ∧
              D.k8 (h' i) x v v ≤ (H / r) * g.inner x v v) →
            let P := fun x i => f i x
            let hP : ContMDiff (𝓡 ((m + 2) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
              contMDiff_pi_space.mpr hf
            ∃ hreg : ∀ x ∈ U, Surjective
                (mfderiv (𝓡 ((m + 2) + k)) 𝓘(ℝ, Fin k → ℝ) P x),
              ∀ c : Fin k → ℝ,
                letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m + 2) + k))) =
                  (m + 2) + k) := ⟨finrank_euclideanSpace_fin⟩
                letI := ajb (m := m + 2) hP U hreg c
                letI := akU (m := m + 2) hP U hreg c
                let gP := g.aoz hP U hreg c
                let DP := gP.abj
                let Fp := F ∘ abe P U c
                let φ := fun x : afj P U c => Fp x - b + ℓ * r / 16
                let hφ : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ φ :=
                  ((hF.comp (aF1 (m := m + 2) hP U hreg c)).sub
                    contMDiff_const).add contMDiff_const
                let J := Ioo (b - ℓ * r / 16) (b + ℓ * r / 16)
                IsProperMap (J.restrictPreimage Fp) →
                (∀ x ∈ U, P x = c → F x ∈ J →
                  g.edist p x < ENNReal.ofReal (2 * r)) →
                (∀ x ∈ U, P x = c → F x ∈ J → ∀ y : M,
                  g.edist x y ≤ ENNReal.ofReal (η * r) → y ∈ U) →
                ∀ K : afj P U c → ℝ,
                  ContinuousOn K (gP.ahS hφ) →
                  (∀ x ∈ φ ⁻¹' Icc (3 * (ℓ * r) / 64) (15 * (ℓ * r) / 128),
                    0 ≤ K x) →
                  (∀ x ∈ φ ⁻¹' Icc (3 * (ℓ * r) / 64) (15 * (ℓ * r) / 128),
                    ∀ v w : TangentSpace (𝓡 (m + 2)) x,
                      -K x ≤ DP.oH x v w) →
                  (∫ x in φ ⁻¹' Icc (3 * (ℓ * r) / 64) (5 * (ℓ * r) / 64),
                    max 0 (DP.aF x) ∂gP.e6) ≤
                    B * (r ^ m + ∫ x in φ ⁻¹' Icc (3 * (ℓ * r) / 64)
                      (15 * (ℓ * r) / 128), K x ∂gP.e6) := by
  classical
  let ρ := min 1 (η / 80)
  let A := 9 * Real.exp (256 * H * ρ)
  let q := ρ / (4 * A ^ (k + 1))
  let N := ⌈RiemannianMetric.akE ((m + 2) + k) 1 3 /
    RiemannianMetric.akE ((m + 2) + k) 1 (q / 2)⌉₊
  let Λ := max 1 ((N : ℝ) * ρ)
  let β := min (40 * ρ) (q / 4)
  let V := RiemannianMetric.eHo (m+1) (k+1) H η
  have hV : 0 ≤ V := (RiemannianMetric.swy
    (m+1) (k+1) H hη).le
  have hΛ : 0 ≤ Λ := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨α, B, hα, hB, hcoef, hmain⟩ :=
    aO.syj.{u}
      m hm hℓ hℓ1 hV (mul_nonneg (by norm_num : (0:ℝ)≤2) hH) hC₀ hΛ N
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ _ _ _ _ hIH g D hc hsec f h F G hf hh hF hG U p r b hr a9N jg
    f' h' hunit hpair mD aJw agQ
  let P := fun x i => f i x
  have hP : ContMDiff (𝓡 ((m+2)+k)) 𝓘(ℝ,Fin k → ℝ) ∞ P :=
    contMDiff_pi_space.mpr hf
  have syo : δ ≤ 1/(8*((k:ℝ)+2)) := by
    refine cQ.trans ?_
    apply one_div_le_one_div_of_le
    · positivity
    · nlinarith only [show 0 ≤ (k:ℝ) by positivity]
  obtain ⟨hreg, aeW⟩ := g.sxU
    (m := m+1) D hc hsec f h F G hf hh hF hG U hδ syo hH hr
    (by linarith only [a9N]) hη (mul_pos hℓ hr) hunit hpair
    (fun x hx i j hij => (mD x hx i j hij).1) aJw
    (fun x hx i v => (agQ x hx i v).1) p b
  let fs : Fin (k+1) → M → ℝ := fun i x =>
    Fin.cons (α := fun _ : Fin (k+1) => ℝ) (F x) (P x) i
  let hs : Fin (k+1) → M → ℝ := fun i x =>
    Fin.cons (α := fun _ : Fin (k+1) => ℝ) (G x) (fun j => h j x) i
  have g67 : fs = f' := by
    funext i x
    exact Fin.cases rfl (fun _ => rfl) i
  have g68 : hs = h' := by
    funext i x
    exact Fin.cases rfl (fun _ => rfl) i
  have hfs : ∀ i, ContMDiff (𝓡 ((m+2)+k)) 𝓘(ℝ,ℝ) ∞ (fs i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hF
    · exact hf j
  have hhs : ∀ i, ContMDiff (𝓡 ((m+2)+k)) 𝓘(ℝ,ℝ) ∞ (hs i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hG
    · exact hh j
  obtain ⟨kL, aqt⟩ :=
    RiemannianMetric.swX
      (m := m+1) (k := k+1) (by omega) (by omega) hδ
      (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc, show (1:ℝ)+1=2 by norm_num] using cQ)
      hH hη hC₀ hIH g D hc hsec fs hs hfs hhs U p hr a9N jg
      (by simpa only [g67,g68] using hunit)
      (by simpa only [g67,g68] using hpair)
      (by simpa only [g67,g68] using mD)
      (by simpa only [g67,g68] using aJw)
      (by simpa only [g67,g68] using agQ)
  let joint := fun x => Fin.cons (α := fun _ : Fin (k+1) => ℝ) (F x) (P x)
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m+2)+k)))=(m+2)+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  letI (c : Fin k → ℝ) := ajb (m := m+2) hP U hreg c
  letI (c : Fin k → ℝ) := akU (m := m+2) hP U hreg c
  have jes (c : Fin k → ℝ) (x : afj P U c) :
      mfderiv (𝓡 (m+2)) 𝓘(ℝ,ℝ) (F ∘ abe P U c) x ≠ 0 :=
    nMl hP hF U hreg c x
      (kL (abe P U c x) x.1.2)
  obtain ⟨aox, a3K, bix⟩ :=
    g.srJ
      (m := m+1) hP hF U hreg jes
  refine ⟨hreg, ?_⟩
  intro c
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m+2)+k)))=(m+2)+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  letI := ajb (m := m+2) hP U hreg c
  letI := akU (m := m+2) hP U hreg c
  let gP := g.aoz hP U hreg c
  let DP := gP.abj
  let Fp := F ∘ abe P U c
  let φ := fun x : afj P U c => Fp x-b+ℓ*r/16
  let hφ : ContMDiff (𝓡 (m+2)) 𝓘(ℝ,ℝ) ∞ φ :=
    ((hF.comp (aF1 (m := m+2) hP U hreg c)).sub
      contMDiff_const).add contMDiff_const
  let J := Ioo (b-ℓ*r/16) (b+ℓ*r/16)
  change IsProperMap (J.restrictPreimage Fp) → _
  intro kZ lU adr K hKc hK cee
  obtain ⟨_, hderiv, syp⟩ := aeW c
  have emD (x : afj P U c) :
      mfderiv (𝓡 (m+2)) 𝓘(ℝ,ℝ) φ x ≠ 0 := by
    intro hz
    have hg : gP.gradient φ x = 0 := (RiemannianMetric.dw2 gP φ x).mpr hz
    have hs := (hderiv x).1.1
    change 1/2 ≤ gP.cV x (gP.gradient φ x) at hs
    simp only [hg, RiemannianMetric.cV, map_zero, Real.sqrt_zero] at hs
    norm_num at hs
  have dMf (t : ℝ) (ht : t ∈ Icc (3*(ℓ*r)/64) (15*(ℓ*r)/128)) :
      0<t ∧ t<ℓ*r/8 := by
    constructor <;> nlinarith only [ht.1,ht.2,mul_pos hℓ hr]
  have hFJ (t : ℝ) (ht : 0<t ∧ t<ℓ*r/8) :
      t+b-ℓ*r/16 ∈ J := by
    change b-ℓ*r/16<t+b-ℓ*r/16 ∧ t+b-ℓ*r/16<b+ℓ*r/16
    constructor <;> linarith only [ht.1,ht.2]
  have htop : 3*(5*(ℓ*r)/64)/2 = 15*(ℓ*r)/128 := by ring
  have syq : IsProperMap ((Ioo (0:ℝ) (ℓ*r/8)).restrictPreimage φ) :=
    kZ.nOJ
  have syr (t : ℝ) (ht : t ∈ Icc (3*(ℓ*r)/64) (15*(ℓ*r)/128)) :
      gP.aTd hφ t ≤ V*r^(m+1) :=
    syp t (dMf t ht).1 (dMf t ht).2
      (fun x hx hxP hxF => lU x hx hxP (hxF.symm ▸ hFJ t (dMf t ht)))
      (fun x hx hxP hxF => adr x hx hxP (hxF.symm ▸ hFJ t (dMf t ht)))
  let W := gP.ahS hφ
  let hφW := gP.atu hφ
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+2)))=m+2) :=
    ⟨finrank_euclideanSpace_fin⟩
  letI (t : ℝ) := ahu hφ W hφW (m+1) t
  letI (t : ℝ) := alx hφ W hφW (m+1) t
  have apj (t : ℝ) (ht : t ∈ Icc (3*(ℓ*r)/64) (15*(ℓ*r)/128)) :
      Nat.card (ConnectedComponents (akZ φ W t)) ≤ N ∧
      ∀ z : akZ φ W t,
        let gL := RiemannianMetric.arI hφ W hφW t gP
        (∫ x, max 0 ((gL.aFF z).abj.aF x)
          ∂(gL.aFF z).e6) ≤
        C₀*((Λ*r)^(m-1)+∫ x, DP.bVD φ K (α/t)
          (aai φ W t x) ∂(gL.aFF z).e6) := by
    have hshift : (fun x : afj P U c =>
        F (abe P U c x)-(b-ℓ*r/16))=φ := by
      funext x
      dsimp [φ,Fp]
      ring
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((m+2)+k)))=
        (m+1)+(k+1)) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    letI := ajb (m := m+1) a3K U aox
      (Fin.cons (t+(b-ℓ*r/16)) c)
    letI := akU (m := m+1) a3K U aox
      (Fin.cons (t+(b-ℓ*r/16)) c)
    let gJ : RiemannianMetric (m+1) (afj joint U (Fin.cons (t+(b-ℓ*r/16)) c)) :=
      RiemannianMetric.Induced.aOU g
        (abe joint U (Fin.cons (t+(b-ℓ*r/16)) c))
        (aF1 (m := m+1) a3K U aox _)
        (bRL (m := m+1) a3K U aox _)
    let ψ := fun x : afj P U c => F (abe P U c x)-(b-ℓ*r/16)
    have hψ : ContMDiff (𝓡 (m+2)) 𝓘(ℝ,ℝ) ∞ ψ :=
      (hF.comp (aF1 (m := m+2) hP U hreg c)).sub contMDiff_const
    let Wψ := gP.ahS hψ
    let hψW := gP.atu hψ
    letI := ahu hψ Wψ hψW (m+1) t
    letI := alx hψ Wψ hψW (m+1) t
    obtain ⟨e₁, he₁, hm₁, glk⟩ := bix c (b-ℓ*r/16) t
    have aap (x : afj P U c) :
        (x∈W ∧ φ x=t) ↔ (x∈Wψ ∧ ψ x=t) := by
      have hx : x∈W := (gP.cx4 hφ x).mpr (emD x)
      have hxψ : x∈Wψ := (gP.cx4 hψ x).mpr (by
        change mfderiv (𝓡 (m+2)) 𝓘(ℝ,ℝ) ψ x ≠ 0
        rw [show ψ=φ from hshift]
        exact emD x)
      simp only [hx,hxψ,true_and,show ψ x=φ x from congrFun hshift x]
    let e₀ := g5U hφ hψ (m+1) hφW hψW aap
    let e := e₀.trans e₁
    let gL := RiemannianMetric.arI hφ W hφW t gP
    let gS := RiemannianMetric.arI hψ Wψ hψW t gP
    have hm₀ (x : akZ φ W t) (v w : TangentSpace (𝓡 (m+1)) x) :
        gL.inner x v w=gS.inner (e₀ x)
          (mfderiv (𝓡 (m+1)) (𝓡 (m+1)) e₀ x v)
          (mfderiv (𝓡 (m+1)) (𝓡 (m+1)) e₀ x w) :=
      gP.kGx hφ hψ hφW hψW aap x v w
    have hmE (x : akZ φ W t) (v w : TangentSpace (𝓡 (m+1)) x) :
        gL.inner x v w=gJ.inner (e x)
          (mfderiv (𝓡 (m+1)) (𝓡 (m+1)) e x v)
          (mfderiv (𝓡 (m+1)) (𝓡 (m+1)) e x w) := by
      have hd := mfderiv_comp x (e₁.contMDiff.mdifferentiable (by simp) (e₀ x))
        (e₀.contMDiff.mdifferentiable (by simp) x)
      change mfderiv (𝓡 (m+1)) (𝓡 (m+1)) e x = _ at hd
      calc
        _ = gS.inner (e₀ x)
            (mfderiv (𝓡 (m+1)) (𝓡 (m+1)) e₀ x v)
            (mfderiv (𝓡 (m+1)) (𝓡 (m+1)) e₀ x w) := hm₀ x v w
        _ = gJ.inner (e x)
            (mfderiv (𝓡 (m+1)) (𝓡 (m+1)) e₁ (e₀ x)
              (mfderiv (𝓡 (m+1)) (𝓡 (m+1)) e₀ x v))
            (mfderiv (𝓡 (m+1)) (𝓡 (m+1)) e₁ (e₀ x)
              (mfderiv (𝓡 (m+1)) (𝓡 (m+1)) e₀ x w)) :=
          hm₁ (e₀ x) _ _
        _ = _ := congrArg₂ (fun v w => gJ.inner (e x) v w)
          (congrArg (fun L => L v) hd).symm (congrArg (fun L => L w) hd).symm
    have hi (x : M) (hx : x∈U) (hval : joint x=Fin.cons (t+(b-ℓ*r/16)) c) :
        x∈g.ball p (2*r) := by
      apply lU x hx
      · funext i
        exact congrFun hval i.succ
      · have hv : F x=t+b-ℓ*r/16 := by
          have hv := congrFun hval 0
          change F x=t+(b-ℓ*r/16) at hv
          linarith only [hv]
        exact hv.symm ▸ hFJ t (dMf t ht)
    have kGX (x : M) (hx : x∈U) (hval : joint x=Fin.cons (t+(b-ℓ*r/16)) c) :
        ∀ y : M, g.edist x y≤ENNReal.ofReal (η*r) → y∈U := by
      apply adr x hx
      · funext i
        exact congrFun hval i.succ
      · have hv : F x=t+b-ℓ*r/16 := by
          have hv := congrFun hval 0
          change F x=t+(b-ℓ*r/16) at hv
          linarith
        exact hv.symm ▸ hFJ t (dMf t ht)
    have ad5 := aqt (Fin.cons (t+(b-ℓ*r/16)) c) hi kGX
    letI := ad5.2.2.1
    have hsurj := e.symm.contMDiff.continuous.connectedComponentsMap_surjective e.symm.surjective
    have hcard := Nat.card_le_card_of_surjective _ hsurj
    refine ⟨hcard.trans ad5.2.2.2.1, ?_⟩
    intro z
    let gL := RiemannianMetric.arI hφ W hφW t gP
    have g66 (x : afj P U c) (hfx : φ x=t)
        (v : TangentSpace (𝓡 (m+2)) x) :
        DP.k8 φ x v v / Real.sqrt (DP.aiZ φ x) ≤
          (α/t)*gP.inner x v v := by
      have hs : 1/2 ≤ Real.sqrt (DP.aiZ φ x) := (hderiv x).1.1
      have agR : 0<Real.sqrt (DP.aiZ φ x) := lt_of_lt_of_le (by norm_num) hs
      letI : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+2)) :
          afj P U c → Type _) := ⟨gP.toRiemannianMetric⟩
      have hinner : 0≤gP.inner x v v := by
        change 0 ≤ inner ℝ v v
        exact real_inner_self_nonneg
      have aq1 : (2*H/r)*gP.inner x v v ≤
          ((2*(2*H)/r)*gP.inner x v v)*Real.sqrt (DP.aiZ φ x) := by
        have hh := mul_le_mul_of_nonneg_left hs
          (by positivity : 0≤(2*(2*H)/r)*gP.inner x v v)
        calc
          _ = (2*(2*H)/r*gP.inner x v v)*(1/2) := by ring
          _ ≤ _ := hh
      calc
        _ ≤ ((2*H/r)*gP.inner x v v)/Real.sqrt (DP.aiZ φ x) :=
          div_le_div_of_nonneg_right ((hderiv x).2 v) agR.le
        _ ≤ (2*(2*H)/r)*gP.inner x v v := (div_le_iff₀ agR).mpr aq1
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcoef r hr t ht) hinner
    have yJ := DP.suq hφ t hKc
      (fun x hx => hK x (by change φ x ∈ Icc (3*(ℓ*r)/64) (15*(ℓ*r)/128); simpa only [hx] using ht))
      (fun x hx => cee x (by change φ x ∈ Icc (3*(ℓ*r)/64) (15*(ℓ*r)/128); simpa only [hx] using ht))
      (div_nonneg hα.le (dMf t ht).1.le)
      (fun x hx v _ => g66 x hx v)
    exact RiemannianMetric.syt gL gJ e hmE
      (DP.bVD φ K (α/t) ∘ aai φ W t)
      yJ.1 (fun x => (yJ.2 x).1) (fun x => (yJ.2 x).2)
      (by simpa only [show m+1-2=m-1 by omega] using ad5.2.2.2.2.2) z
  have hbound := hmain (afj P U c) gP DP φ hφ r hr syq
    (fun x _ => emD x) K hKc
    (by simpa only [htop] using hK)
    (by simpa only [htop] using cee)
    (by simpa only [htop] using syr)
    (fun x _ v => (hderiv x).2 v) (fun x _ => (hderiv x).1)
    (by simpa only [htop] using (fun t ht => (apj t ht).1))
    (by simpa only [htop] using (fun t ht => (apj t ht).2))
  simpa only [htop] using hbound
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
private theorem su6 (n : ℕ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    akE (n + 1) 1 (2 * r) / (7 * r / 12 - 55 * r / 96) *
      Real.exp (((n : ℝ) * (5 / r) / ((1 : ℝ) / 4) ^ 2) *
        (3 * (3 * r / 5) / 2 - 55 * r / 96)) ≤
      d2H n * r ^ n := by
  have hexp : ((n : ℝ) * (5 / r) / ((1 : ℝ) / 4) ^ 2) *
      (3 * (3 * r / 5) / 2 - 55 * r / 96) ≤ 55 * n := by
    calc
      _ = (157 / 6 : ℝ) * n := by field_simp; ring
      _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have eHj : ((n : ℝ) * (5 / r) / ((1 : ℝ) / 4) ^ 2) *
      (11 * r / 6 - 55 * r / 48) = 55 * n := by field_simp; ring
  have aqD : akE (n + 1) 1 (2 * r) / (7 * r / 12 - 55 * r / 96) =
      2 * akE (n + 1) 1 (2 * r) / (7 * r / 6 - 55 * r / 48) := by
    field_simp
    ring
  calc
    _ ≤ akE (n + 1) 1 (2 * r) / (7 * r / 12 - 55 * r / 96) *
        Real.exp (55 * n) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
      exact div_nonneg (jeJ _ zero_le_one (by positivity)) (by linarith)
    _ ≤ _ := by
      rw [aqD, ← eHj]
      exact su7 n hr hr1
end PoincareMT.RiemannianMetric
namespace PoincareMT.aO
theorem nNw
    {m : ℕ} {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) M]
    [IsManifold (𝓡 (m + 2)) ∞ M]
    {g : RiemannianMetric (m + 2) M} (D : aO g) (hc : mC g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 (m + 2)) x),
      -1 ≤ D.oH x v w)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    (p : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (kZ : IsProperMap ((Ioo (9 * r / 16) (15 * r / 16)).restrictPreimage f))
    (oM : ∀ x : M, f x ∈ Ioo (9 * r / 16) (15 * r / 16) →
      (1 / 4 : ℝ) ≤ g.cV x (D.gradient f x) ∧
        g.cV x (D.gradient f x) ≤ 1)
    (agQ : ∀ x : M, f x ∈ Ioo (9 * r / 16) (15 * r / 16) →
      ∀ v : TangentSpace (𝓡 (m + 2)) x,
        D.k8 f x v v ≤ (5 / r) * g.inner x v v)
    (hball : f ⁻¹' Icc (55 * r / 96) (9 * r / 10) ⊆ g.ball p (2 * r)) :
    let α := RiemannianMetric.d2A m
    (∀ t ∈ Icc (7 * r / 12) (9 * r / 10),
      g.aTd hf t ≤ α * t ^ (m + 1)) ∧
    (∀ t ∈ Icc (7 * r / 12) (9 * r / 10), ∀ x, f x = t →
      ∀ v : TangentSpace (𝓡 (m + 2)) x,
        g.inner x (D.gradient f x) v = 0 →
        D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤ (α / t) * g.inner x v v) ∧
    ∀ x ∈ f ⁻¹' Icc (7 * r / 12) (9 * r / 10),
      1 / α ≤ g.cV x (g.gradient f x) ∧
        g.cV x (g.gradient f x) ≤ 1 := by
  let a₀ := 55 * r / 96
  let a := 7 * r / 12
  let b := 3 * r / 5
  let I := Ioo (9 * r / 16) (15 * r / 16)
  let C := RiemannianMetric.akE (m + 2) 1 (2 * r) / (a - a₀) *
    Real.exp ((((m + 1 : ℕ) : ℝ) * (5 / r) / ((1 : ℝ) / 4) ^ 2) * (3 * b / 2 - a₀))
  let α₀ := max 1 (max (1 / ((1 : ℝ) / 4))
    (max (((5 / r) / ((1 : ℝ) / 4)) * (3 * b / 2)) (C / a ^ (m + 1))))
  let α := RiemannianMetric.d2A m
  have ha : 0 < a := by dsimp [a]; positivity
  have gk1 : a₀ < a := by dsimp [a₀, a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hα : 0 < α := RiemannianMetric.jeM m
  have aeWx : (40 : ℝ) ≤ α := le_max_left _ _
  have hdim : 2 ^ (m + 1) * RiemannianMetric.d2H (m + 1) ≤ α :=
    le_max_right _ _
  have hC : C ≤ RiemannianMetric.d2H (m + 1) * r ^ (m + 1) :=
    RiemannianMetric.su6 (m + 1) hr hr1
  have hCα : C / a ^ (m + 1) ≤ α := by
    apply (div_le_iff₀ (pow_pos ha _)).mpr
    calc
      C ≤ RiemannianMetric.d2H (m + 1) * r ^ (m + 1) := hC
      _ ≤ RiemannianMetric.d2H (m + 1) * (2 * a) ^ (m + 1) := by
        apply mul_le_mul_of_nonneg_left _ (RiemannianMetric.su8 _).le
        apply pow_le_pow_left₀ hr.le
        dsimp [a]
        linarith
      _ = (2 ^ (m + 1) * RiemannianMetric.d2H (m + 1)) * a ^ (m + 1) := by
        rw [mul_pow]
        ring
      _ ≤ α * a ^ (m + 1) := mul_le_mul_of_nonneg_right hdim (pow_nonneg ha.le _)
  have hH : ((5 / r) / ((1 : ℝ) / 4)) * (3 * b / 2) = 18 := by
    dsimp [b]
    field_simp
    ring
  have kHb : α₀ ≤ α := by
    dsimp [α₀]
    rw [hH]
    exact max_le (by linarith) (max_le (by norm_num; linarith)
      (max_le (by linarith) hCα))
  have lU : Icc a₀ (3 * b / 2) ⊆ I := by
    intro t ht
    change 9 * r / 16 < t ∧ t < 15 * r / 16
    dsimp [a₀, b] at ht
    constructor <;> linarith [ht.1, ht.2]
  have heq : 3 * b / 2 = 9 * r / 10 := by dsimp [b]; ring
  have azl := D.suZ
    hc hsec hf isOpen_Ioo kZ (l := (1 : ℝ) / 4) (H := 5 / r)
    (by norm_num) (by positivity) ha gk1 hab lU
    (by positivity : 0 < 2 * r) p
    (fun x hx => by simpa only [D.c7j] using oM x hx)
    agQ (by simpa only [heq] using hball)
  change 0 < α₀ ∧ _ at azl
  obtain ⟨hα₀, aeW, dL6, djF⟩ := azl
  dsimp only
  rw [← heq]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact (aeW t ht).trans
      (mul_le_mul_of_nonneg_right kHb (pow_nonneg (ha.le.trans ht.1) _))
  · intro t ht x hx v hv
    apply (dL6 t ht x hx v hv).trans
    apply mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right kHb (ha.le.trans ht.1))
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + 2)) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change 0 ≤ inner ℝ v v
    exact real_inner_self_nonneg
  · intro x hx
    exact ⟨(one_div_le_one_div_of_le hα₀ kHb).trans (djF x hx).1,
      (djF x hx).2⟩
end PoincareMT.aO
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.RiemannianMetric
def g6F (m : ℕ) (C : ℝ) : ℝ :=
  let α := d2A m
  let Q := α * C + ((m + 2 : ℕ) : ℝ) ^ 2
  let P := α * C * (((m + 1 : ℕ) : ℝ) * (1 + α) * α ^ 3 + α ^ 2) +
    ((m + 1 : ℕ) : ℝ) * (α ^ 2 + α ^ 3)
  let V := axf (m + 2) *
    2 ^ (m + 2) * Real.exp (2 * ((m + 1 : ℕ) : ℝ))
  2 * Q * V + 3 * α * C + 2 * P + 4 * α
theorem st9 (m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 < g6F m C := by
  unfold g6F
  positivity [jeM m, bzK (m + 2)]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace PoincareMT.agK
open aO.Dirichlet
open Poincare.Analysis.Sobolev
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem uiy :
    ∃ u : aeI D aaP,
      (∀ v : aeI D aaP,
        aIA D aaP u v = cQv D aaP
          bcb bqx
          bs5 v) ∧
      ∀ x : closure aaP,
        ∃ (e : OpenPartialHomeomorph Plane Plane) (V : Set Plane) (F : Plane → ℝ),
          (x : Plane) ∈ e.target ∧ e.symm x ∈ V ∧ IsOpen V ∧
          Qk (closure V) ∧ closure V ⊆ e.source ∧
          Ql (𝓡 2) (𝓡 2) ∞ e e.source ∧
          Ql (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
          (∀ z ∈ e.source, e z ∈ aaP ↔ 0 < z 0) ∧ Qs F ∧
          (fun z => toL2 D aaP u (e z))
            =ᵐ[volume.restrict (V ∩ {z : Plane | 0 < z 0})] F ∧
          ∀ z : Plane, z 0 ≤ 0 → F z = 0 := by
  obtain ⟨u, hu, fq⟩ := uiz D
  refine ⟨u, hu, ?_⟩
  intro x
  obtain ⟨e, χ, W, hx, hxW, hW, hWc, hWs, he, hei, hχ, hc, hs, hone, hflat, hu3⟩ :=
    fq x
  obtain ⟨V, hV, hxV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) hW (singleton_subset_iff.mpr hxW)
  obtain ⟨ψ, hψ, hψc, _, bbH, hψs⟩ :=
    aOi.apg.bzR hVc hW hVW
  have hVW' : V ⊆ W := subset_closure.trans hVW
  let U := azX e (fun y => χ y * toL2 D aaP u y)
  let Half : Set Plane := {z | 0 < z 0}
  have hH : IsOpen Half := aPG.ayw
  have hu0 : Weak.aLR 2 U Half :=
    Boundary.fGM e he hei χ hχ hc hs hflat u
  have hw0 := aPG.fGP hH hu0 hψ hψc
  have hw3 := b9A.cfe 3
    hH hW hu3 hψ hψc hψs
  obtain ⟨F, hF, hUF, hzero⟩ :=
    dyO.jna hψc.mul_right hw0 hw3
  refine ⟨e, V, F, hx, hxV (mem_singleton _), hV, hVc,
    hVW.trans (subset_closure.trans hWs), he, hei, hflat, hF, ?_, hzero⟩
  filter_upwards [ae_restrict_of_ae hUF, ae_restrict_mem (hV.inter hH).measurableSet]
    with z hz hzV
  change Half.indicator (ψ * U) z = F z at hz
  simpa only [indicator_of_mem (show z ∈ Half from hzV.2), Pi.mul_apply,
    bbH z (subset_closure hzV.1),
    one_mul, U, b9z e _ (hWs (subset_closure (hVW' hzV.1))),
    hone z (hVW' hzV.1)] using hz
end PoincareMT.agK
end
end
section
noncomputable section
open scoped Manifold ContDiff
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem oxw (H : Plane → ℝ) (x v w : Plane) :
    fderiv ℝ H x v * fderiv ℝ H x w +
      bqy D H x v * bqy D H x w =
      g.inner x (D.gradient H x) (D.gradient H x) * g.inner x v w := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let a := g.inner x (e 0) (e 0)
  let b := g.inner x (e 0) (e 1)
  let c := g.inner x (e 1) (e 1)
  let Z : Plane := D.gradient H x
  let rho := g.zR id x
  have jD : rho ^ 2 = a * c - b ^ 2 := by
    have eIz := (g.aFq (f := id) (x := x)
      contMDiffAt_id (by simpa using Function.injective_id)).2
    have bEJ : rho = Real.sqrt (a * c - b ^ 2) := by
      simp only [rho, RiemannianMetric.zR, mfderiv_id,
        Matrix.det_fin_two, Matrix.of_apply]
      change Real.sqrt (a * c - b * g.inner x (e 1) (e 0)) = _
      rw [g.symm x (e 1) (e 0)]
      simp only [b, pow_two]
    change 0 < rho at eIz
    rw [bEJ] at eIz ⊢
    exact Real.sq_sqrt (Real.sqrt_pos.mp eIz).le
  have awQ (z : Plane) : fderiv ℝ H x z = g.inner x Z z := by
    change fderiv ℝ H x z = g.inner x (D.gradient H x) z
    rw [D.aha]
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    rfl
  have oxx (z : Plane) :
      bqy D H x z = rho * (-Z 1 * z 0 + Z 0 * z 1) := by
    simp only [bqy, q6.crh, cQw,
      add_apply, smul_apply, smul_eq_mul,
      EuclideanSpace.coe_proj, rho, Z]
    ring
  rw [awQ, awQ, oxx, oxx]
  rw [q6.fEi g x Z v, q6.fEi g x Z w,
    q6.fEi g x (D.gradient H x) (D.gradient H x),
    q6.fEi g x v w]
  change (a * Z 0 * v 0 + b * (Z 0 * v 1 + Z 1 * v 0) + c * Z 1 * v 1) *
      (a * Z 0 * w 0 + b * (Z 0 * w 1 + Z 1 * w 0) + c * Z 1 * w 1) +
      (rho * (-Z 1 * v 0 + Z 0 * v 1)) *
      (rho * (-Z 1 * w 0 + Z 0 * w 1)) =
      (a * Z 0 * Z 0 + b * (Z 0 * Z 1 + Z 1 * Z 0) + c * Z 1 * Z 1) *
      (a * v 0 * w 0 + b * (v 0 * w 1 + v 1 * w 0) + c * v 1 * w 1)
  linear_combination (Z 1 * v 0 - Z 0 * v 1) *
    (Z 1 * w 0 - Z 0 * w 1) * jD
theorem k71 (H : Plane → ℝ) (x v w : Plane) :
    inner ℝ (fet D H x v) (fet D H x w) =
      g.inner x (D.gradient H x) (D.gradient H x) * g.inner x v w := by
  convert! oxw D H x v w using 1
  simp [fet, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, mul_comm]
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
def ajY : Set Cover := {z | z.1 ∈ Ioo (1 : ℝ) 2}
theorem bO2 : IsOpen ajY :=
  isOpen_Ioo.preimage continuous_fst
theorem h7w : Convex ℝ ajY :=
  (convex_Ioo (1 : ℝ) 2).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
def afM (z : Cover) : Plane := bvw z.1 z.2
theorem bfx : ContDiff ℝ ∞ afM := by
  unfold afM bvw
  fun_prop
theorem bWw {z : Cover} (hz : z ∈ ajY) :
    afM z ∈ aaP := by
  change 1 < ‖bvw z.1 z.2‖ ∧ ‖bvw z.1 z.2‖ < 2
  rw [csN, abs_of_pos (lt_trans zero_lt_one hz.1)]
  exact hz
theorem d6s (z : Cover) :
    afM (z + (0, 1)) = afM z := by
  have hangle : 2 * Real.pi * (z.2 + 1) = 2 * Real.pi * z.2 + 2 * Real.pi := by ring
  simp [afM, bvw, hangle]
variable {g : RiemannianMetric 2 Plane} (D : aO g)
def aVH (H : Plane → ℝ) (z : Cover) : Cover →L[ℝ] ℝ :=
  (bqy D H (afM z)).comp (fderiv ℝ afM z)
theorem h7h {H : Plane → ℝ}
    (hHs : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0) :
    Qm ℝ ∞ (aVH D H) ajY ∧
      ∀ z ∈ ajY, ∀ v w : Cover,
        fderiv ℝ (aVH D H) z v w =
          fderiv ℝ (aVH D H) z w v := by
  have hlocal (z : Cover) (hz : z ∈ ajY) :
      ∃ V : Cover → ℝ, ContDiff ℝ ∞ V ∧
        fderiv ℝ V =ᶠ[𝓝 z] aVH D H := by
    obtain ⟨r, V, hr, -, hV, hdV⟩ := juZ D hHs ab7
      (bWw hz)
    refine ⟨V ∘ afM, hV.comp bfx, ?_⟩
    filter_upwards [bfx.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (afM z) hr)] with y hy
    exact ((hdV _ hy).comp y
      (bfx.differentiable (by simp) y).hasFDerivAt).fderiv
  constructor
  · intro z hz
    obtain ⟨V, hV, heq⟩ := hlocal z hz
    exact (((hV.fderiv_right (m := ∞) (by simp)).contDiffAt).congr_of_eventuallyEq
      heq.symm).contDiffWithinAt
  · intro z hz v w
    obtain ⟨V, hV, heq⟩ := hlocal z hz
    rw [← heq.fderiv_eq]
    exact (hV.contDiffAt.isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top)).eq v w
theorem oxf (H : Plane → ℝ) (z : Cover) :
    aVH D H (z + (0, 1)) = aVH D H z := by
  have heq : (fun y : Cover => afM (y + (0, 1))) = afM :=
    funext d6s
  have hd := ((bfx.differentiable (by simp) (z + (0, 1))).hasFDerivAt.comp
    z ((hasFDerivAt_id z).add_const (0, 1))).fderiv
  simp only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id, heq] at hd
  simp only [aVH, d6s, ← hd]
theorem uiv {H : Plane → ℝ}
    (hHs : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0) :
    ∃ (V : Cover → ℝ) (P : ℝ),
      Qm ℝ ∞ V ajY ∧
      (∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z) ∧
      ∀ z ∈ ajY, V (z + (0, 1)) = V z + P := by
  obtain ⟨hβs, umk⟩ := h7h D hHs ab7
  obtain ⟨V, hdV⟩ := h7w.exists_forall_hasFDerivAt_of_fderiv_symmetric
    bO2 (hβs.differentiableOn (by simp)) umk
  have hVs : Qm ℝ ∞ V ajY := by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen bO2]
    refine ⟨fun z hz => (hdV z hz).differentiableAt.differentiableWithinAt, ?_⟩
    exact hβs.congr (fun z hz => (hdV z hz).fderiv)
  have hd (z : Cover) (hz : z ∈ ajY) :
      HasFDerivAt (fun y => V (y + (0, 1)) - V y) (0 : Cover →L[ℝ] ℝ) z := by
    have hshift : z + (0, 1) ∈ ajY := by simpa [ajY] using hz
    have h := ((hdV _ hshift).comp z ((hasFDerivAt_id z).add_const (0, 1))).sub (hdV z hz)
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id, oxf,
      sub_self, Pi.sub_apply] using! h
  obtain ⟨P, hP⟩ := bO2.exists_is_const_of_fderiv_eq_zero
    h7w.isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).fderiv)
  refine ⟨V, P, hVs, hdV, fun z hz => ?_⟩
  have h := hP z hz
  linarith
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Form" => Plane →L[ℝ] Plane →L[ℝ] ℝ
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem oxn
    (g : RiemannianMetric n M) {f : Plane → M} {U : Set Plane}
    (hU : IsOpen U) (hf : Ql (𝓡 2) (𝓡 n) 1 f U) :
    Qo (xZ g f) U := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  have hA := ukr g f hU hf
  exact (hA.clm_apply continuousOn_const).clm_apply continuousOn_const
theorem ulR
    (g : RiemannianMetric n M) {f : Plane → M} {U : Set Plane}
    (hU : IsOpen U) (hf : Ql (𝓡 2) (𝓡 n) 1 f U) :
    Qo (agl g f) U := by
  have hG := oxn g hU hf
  have hentry (i j : Fin 2) : Qo (fun p => xZ g f p i j) U :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hG)
  unfold agl
  simp only [Matrix.trace_fin_two]
  exact continuousOn_const.mul ((hentry 0 0).add (hentry 1 1))
theorem ulS
    (g : RiemannianMetric n M) (f : Plane → M)
    {K U : Set Plane} (hK : Qk K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : Ql (𝓡 2) (𝓡 n) 1 f U)
    (q : ℕ → RiemannianMetric 2 Plane)
    (hbound : ∀ k p, p ∈ K → ∀ v : Plane,
      q6.aGB (n := 2) g f p v v ≤ (q k).inner p v v ∧
      (q k).inner p v v ≤ q6.aGB (n := 2) g f p v v +
        (2 * ((k : ℝ) + 1)⁻¹) * ‖v‖ ^ 2) :
    Tendsto (fun k => ∫ p in K, abV (q k) id p) atTop
      (𝓝 (∫ p in K, abV g f p)) := by
  have hd : Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have hd₀ : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using hd₀.const_mul 2
  have hcoef (p : Plane) (hp : p ∈ K) (i j : Fin 2) :
      Tendsto (fun k => xZ (q k) id p i j) atTop
        (𝓝 (xZ g f p i j)) := by
    have h := q6.nU7 (E := Plane)
      (show Form from q6.aGB (n := 2) g f p) (innerSL ℝ)
      (fun k => (show Form from (q k).inner p))
      (fun v w => g.symm _ _ _) (fun k => (q k).symm _) hd
      (fun k v => by
        change q6.aGB (n := 2) g f p v v ≤ (q k).inner p v v ∧
          (q k).inner p v v ≤ q6.aGB (n := 2) g f p v v +
            (2 * ((k : ℝ) + 1)⁻¹) * inner ℝ v v
        rw [real_inner_self_eq_norm_sq]
        exact hbound k p hp v)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j)
    simpa only [xZ, mfderiv_id, ContinuousLinearMap.id_apply, id_eq,
      q6.bEG] using! h
  have hpoint (p : Plane) (hp : p ∈ K) :
      Tendsto (fun k => abV (q k) id p) atTop
        (𝓝 (abV g f p)) := by
    have hdet := ((hcoef p hp 0 0).mul (hcoef p hp 1 1)).sub
      ((hcoef p hp 0 1).mul (hcoef p hp 1 0))
    simpa only [abV, Matrix.det_fin_two] using
      ((show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from
        tendsto_const_nhds).max hdet).sqrt
  have hdom (k : ℕ) (p : Plane) (hp : p ∈ K) :
      abV (q k) id p ≤ agl g f p + 2 := by
    have hdiag (i : Fin 2) : xZ (q k) id p i i ≤
        xZ g f p i i + 2 * ((k : ℝ) + 1)⁻¹ := by
      have h := (hbound k p hp (EuclideanSpace.basisFun (Fin 2) ℝ i)).2
      simpa only [xZ, mfderiv_id, ContinuousLinearMap.id_apply, id_eq,
        q6.bEG, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one,
        one_pow, mul_one] using! h
    have zQ : agl (q k) id p ≤
        agl g f p + 2 * ((k : ℝ) + 1)⁻¹ := by
      simp only [agl, Matrix.trace_fin_two]
      linarith [hdiag 0, hdiag 1]
    have hk : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by have h := Nat.cast_nonneg (α := ℝ) k; linarith)
    exact (fDD (q k) id p).trans (zQ.trans (by linarith))
  apply tendsto_integral_of_dominated_convergence (fun p => agl g f p + 2)
  · intro k
    exact (fDR (q k) contMDiff_id).aestronglyMeasurable
  · have arJ : Qo (fun p => agl g f p + 2) K :=
      ((ulR g hU hf).add continuousOn_const).mono hKU
    exact arJ.integrableOn_compact hK
  · intro k
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    rw [Real.norm_of_nonneg (ckn (q k) id p)]
    exact hdom k p hp
  · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    exact hpoint p hp
theorem ulT
    (g : RiemannianMetric n M) (f : Plane → M)
    {K U : Set Plane} (hK : Qk K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : Ql (𝓡 2) (𝓡 n) 1 f U) (eta : ℝ) (jh : 0 < eta) :
    ∃ q : RiemannianMetric 2 Plane,
      (∀ p ∈ K, ∀ v : Plane,
        g.inner (f p) (mfderiv (𝓡 2) (𝓡 n) f p v) (mfderiv (𝓡 2) (𝓡 n) f p v) ≤
          q.inner p v v) ∧
      (∫ p in K, abV q id p) < (∫ p in K, abV g f p) + eta := by
  choose q hq using fun k : ℕ => uks g f hK hU hKU hf
    ((k : ℝ) + 1)⁻¹ (by positivity)
  have hbound (k : ℕ) (p : Plane) (hp : p ∈ K) (v : Plane) :
      q6.aGB (n := 2) g f p v v ≤ (q k).inner p v v ∧
      (q k).inner p v v ≤ q6.aGB (n := 2) g f p v v +
        (2 * ((k : ℝ) + 1)⁻¹) * ‖v‖ ^ 2 := by
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans (hq k p hp v).1, (hq k p hp v).2⟩
  have ae3 := (ulS g f hK hU hKU hf q hbound).eventually
    (gt_mem_nhds (show (∫ p in K, abV g f p) <
      (∫ p in K, abV g f p) + eta by linarith))
  obtain ⟨k, hk⟩ := ae3.exists
  exact ⟨q k, fun p hp v => (hbound k p hp v).1, hk⟩
end PoincareMT.agK
end
end
section
set_option maxHeartbeats 800000
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space dVF
variable {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (aBC : a < 0 ∧ 0 < b) (aET : c < 0 ∧ 0 < d)
    (azO : G.f9.aio (G.m4.w9 0))
    (aHw : L.f9.aio (L.m4.w9 0))
    (hsource : ∀ k r, (F (G.subsequence k)).awj 0 r =
      (H (L.subsequence k)).awj 0 r)
    (d7 : ∀ k, (F (G.subsequence k)).w9 0 = (H (L.subsequence k)).w9 0)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (f : G.f9.carrier → L.f9.carrier) (hf : Qs f)
    (hconv : letI := (L.m4.w9 0).toMetricSpace
      ∀ Q : Set G.f9.carrier, Qk Q →
        Qr (fun k x ↦ ((L.embedding (σ k)).inverse
          (0, ((G.embedding (σ k)).toFun (0, x)).2)).2) f atTop Q)
    (qG : G.f9.carrier) (qL : L.f9.carrier)
include hconv in
theorem mdo
    {y : Qa ℝ (Fin n)} (hy : y ∈ G.dF5 L f qG qL) :
    Tendsto (fun k ↦ G.bwu L qG qL (σ k) y) atTop
      (𝓝 (extChartAt (𝓡 n) qL (f ((extChartAt (𝓡 n) qG).symm y)))) := by
  let := (L.m4.w9 0).toMetricSpace
  have hpoint := (hconv {(extChartAt (𝓡 n) qG).symm y} isCompact_singleton).tendsto_at
    (mem_singleton _)
  have hc := (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := qL)).continuousOn.continuousAt
    (by simpa only [extChartAt_source] using
      (isOpen_extChartAt_source (I := 𝓡 n) qL).mem_nhds hy.2)
  exact hc.tendsto.comp hpoint
include aBC aET azO aHw hsource hσ hf hconv in
theorem p5p
    {K : Set (Qa ℝ (Fin n))} (hK : Qk K)
    (hKΩ : K ⊆ G.dF5 L f qG qL) :
    ∀ᶠ k in atTop, Qm ℝ ∞ (G.bwu L qG qL (σ k)) (interior K) := by
  let := (G.m4.w9 0).toMetricSpace
  let := (L.m4.w9 0).toMetricSpace
  have hKc : K ⊆ (extChartAt (𝓡 n) qG).target := fun _ hx ↦ (hKΩ hx).1
  have bn3 := hK.image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (n := ∞) qG).continuousOn.mono hKc)
  obtain ⟨r₀, hr₀⟩ := bn3.isBounded.subset_ball G.m4.base
  let r := max r₀ 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKr : MapsTo (extChartAt (𝓡 n) qG).symm K (G.m4.awj 0 r) := by
    intro y hy
    change (extChartAt (𝓡 n) qG).symm y ∈
      (G.m4.w9 0).ball G.m4.base r
    rw [← (G.m4.w9 0).toMetricSpace_ball]
    exact Metric.ball_subset_ball (le_max_left _ _) (hr₀ (mem_image_of_mem _ hy))
  obtain ⟨T, _, _, htarget⟩ := G.mdk L f hf hconv
    qG qL hK hKΩ
  filter_upwards [hσ.tendsto_atTop.eventually (eyI C F H G L
    aBC aET azO aHw hsource hr), htarget] with k hk hkt y hy
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) qG).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) qG).mem_nhds (hKc (interior_subset hy)))
  have hl := (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := qL)).contMDiffAt
    (by simpa only [extChartAt_source] using
      (isOpen_extChartAt_source (I := 𝓡 n) qL).mem_nhds (hkt.2 y (interior_subset hy)))
  exact (contMDiffAt_iff_contDiffAt.mp
    (hl.comp y ((hk.2.1 _ (hKr (interior_subset hy))).comp y hc))).contDiffWithinAt
include aBC aET azO aHw hsource hσ hf hconv in
theorem p5q :
    ∀ y ∈ G.dF5 L f qG qL,
      ∃ V : Set (Qa ℝ (Fin n)), IsOpen V ∧ y ∈ V ∧
        V ⊆ G.dF5 L f qG qL ∧
        ∀ᶠ k in atTop, Qm ℝ ∞ (G.bwu L qG qL (σ k)) V := by
  intro y hy
  obtain ⟨K, hK, hyK, hKΩ⟩ := exists_compact_between isCompact_singleton
    (G.j0b L f hf qG qL) (singleton_subset_iff.mpr hy)
  exact ⟨interior K, isOpen_interior, hyK (mem_singleton _), interior_subset.trans hKΩ,
    p5p C F H G L aBC aET azO aHw
      hsource hσ f hf hconv qG qL hK hKΩ⟩
include aBC aET azO aHw hsource d7 hσ hf hconv in
theorem yD8 :
    Qm ℝ ∞
      (fun y ↦ extChartAt (𝓡 n) qL (f ((extChartAt (𝓡 n) qG).symm y)))
      (G.dF5 L f qG qL) := by
  apply gp3
    (fun y hy ↦ mdo C F H G L f hconv qG qL hy)
    (p5q C F H G L aBC aET azO
      aHw hsource hσ f hf hconv qG qL)
  exact p5f C F H G L aBC aET
    azO aHw hsource d7 hσ f hf hconv qG qL
include aBC aET azO aHw hsource d7 hσ hf hconv in
theorem yD9 (m : ℕ) :
    TendstoLocallyUniformlyOn
      (fun k ↦ iteratedFDeriv ℝ m (G.bwu L qG qL (σ k)))
      (iteratedFDeriv ℝ m
        (fun y ↦ extChartAt (𝓡 n) qL (f ((extChartAt (𝓡 n) qG).symm y))))
      atTop (G.dF5 L f qG qL) := by
  apply gK8
    (fun y hy ↦ mdo C F H G L f hconv qG qL hy)
    (p5q C F H G L aBC aET azO
      aHw hsource hσ f hf hconv qG qL)
  exact p5f C F H G L aBC aET
    azO aHw hsource d7 hσ f hf hconv qG qL
include aBC aET azO aHw hsource d7 hσ hf hconv in
theorem mdp : Qq (𝓡 n) (𝓡 n) ∞ f := by
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨hf.continuousAt, ?_⟩
  have hx : extChartAt (𝓡 n) x x ∈ G.dF5 L f x (f x) := by
    refine ⟨mem_extChartAt_target x, ?_⟩
    change f ((extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x x)) ∈
      (extChartAt (𝓡 n) (f x)).source
    rw [(extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)]
    exact mem_extChartAt_source (f x)
  exact ((yD8 C F H G L aBC aET azO aHw
    hsource d7 hσ f hf hconv x (f x)).contDiffAt
      ((G.j0b L f hf x (f x)).mem_nhds hx)).contDiffWithinAt
end PoincareMT.adL
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qe M] [Qj M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {K : oz n M} {S : afq K}
  (G : ahf S)
theorem yDe
    {t r ρ : ℝ} (ht : t < 0) (p : G.limit.carrier.carrier) (hρ : 0 < ρ) (hρr : ρ < r)
    (kq : ∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (G.limit.flow.metric t).ball p r,
      |(G.limit.flow.connection s).iQ x| ≤ r⁻¹ ^ 2) :
    ∀ᶠ k in atTop, ∀ s ∈ Ioc (t - ρ ^ 2) t,
      ∀ x ∈ ((S.rescaling (G.subsequence k)).flow.metric t).ball
          ((G.embedding k).toFun (t, p)).2 ρ,
        |((S.rescaling (G.subsequence k)).flow.connection s).iQ x| ≤ ρ⁻¹ ^ 2 := by
  let g := G.limit.flow.metric t
  let : EMetricSpace G.limit.carrier.carrier := G.limit.carrier.bck g
  obtain ⟨a, hρa, har⟩ := exists_between hρr
  have ha : 0 < a := hρ.trans hρa
  have hr : 0 < r := hρ.trans hρr
  let C := a / ρ
  have hC : 1 < C := (one_lt_div hρ).mpr hρa
  have hCr : C * ρ = a := div_mul_cancel₀ a hρ.ne'
  let A := closure (g.ball p a)
  have hA : Qk A := g.aLd (G.limit.complete t ht) p a
  have hAr : A ⊆ g.ball p r := by
    intro x hx
    have hd : edist p x ≤ ENNReal.ofReal a :=
      closure_minimal (fun _ hy ↦ le_of_lt hy)
        (isClosed_le (continuous_const.edist continuous_id) continuous_const) hx
    exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr har)
  have htρ : t - ρ ^ 2 < 0 := by nlinarith [sq_nonneg ρ]
  have htime : Icc (t - ρ ^ 2) t ⊆ Ioc (t - r ^ 2) t := by
    intro s hs
    exact ⟨by nlinarith [hs.1], hs.2⟩
  have hrad : r⁻¹ ^ 2 < ρ⁻¹ ^ 2 := by
    have hi := (inv_lt_inv₀ hr hρ).mpr hρr
    nlinarith [inv_pos.mpr hρ, inv_pos.mpr hr]
  have hbounds := G.iCw (isCompact_Icc.prod hA)
    (fun z hz ↦ lt_of_le_of_lt hz.1.2 ht)
    (fun z hz ↦ (le_abs_self _).trans (kq z.1 (htime hz.1) z.2 (hAr hz.2)) |>.trans_lt hrad)
  obtain ⟨j, hj⟩ := G.aoZ hA
  filter_upwards [hbounds, G.evg ht p hρ hC,
    bq5 htρ, bq5 ht,
    eventually_ge_atTop j] with k hk hcover hkl hkt hjk s hs x hx
  obtain ⟨y, hy, rfl⟩ := hcover hx
  rw [hCr] at hy
  have hyA : y ∈ A := subset_closure hy
  have hs' : s ∈ Icc (t - ρ ^ 2) t := ⟨hs.1.le, hs.2⟩
  have hsl : s ∈ a9r k :=
    ⟨(mem_of_mem_nhds hkl).1.trans hs'.1, hs'.2.trans (mem_of_mem_nhds hkt).2⟩
  change |((S.rescaling (G.subsequence k)).flow.connection s).iQ
    ((G.embedding k).toFun (t, y)).2| ≤ ρ⁻¹ ^ 2
  rw [← G.wA_time_independent k s t y hsl (mem_of_mem_nhds hkt)
    (G.auQ hjk (hj hyA))]
  rw [abs_of_nonneg (show 0 ≤ ((S.rescaling (G.subsequence k)).flow.connection s).iQ
    ((G.embedding k).toFun (s, y)).2 from Real.sqrt_nonneg _)]
  exact (hk (s, y) ⟨hs', hyA⟩).le
theorem yDf
    {t r : ℝ} (ht : t < 0) (p : G.limit.carrier.carrier) (hr : 0 < r)
    (kq : ∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (G.limit.flow.metric t).ball p r,
      |(G.limit.flow.connection s).iQ x| ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (K.kappa * r ^ n) ≤ m7 (G.limit.flow.metric t)
      ((G.limit.flow.metric t).ball p r) := by
  have cQ (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ < r) :
      ENNReal.ofReal (K.kappa * ρ ^ n) ≤ m7 (G.limit.flow.metric t)
        ((G.limit.flow.metric t).ball p r) := by
    have hv := ge_of_tendsto (G.p4D ht p hρ)
      ((G.yDe ht p hρ hρr kq).mono fun k hk ↦
        (S.rescaling (G.subsequence k)).asd t ht ((G.embedding k).toFun (t, p)).2 ρ hρ hk)
    apply hv.trans (measure_mono ?_)
    exact fun x hx ↦ hx.trans_le (ENNReal.ofReal_le_ofReal hρr.le)
  apply le_of_tendsto (f := fun ρ : ℝ ↦ ENNReal.ofReal (K.kappa * ρ ^ n))
    (x := 𝓝[<] r) ((ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow n))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds] with ρ hρr hρ
  exact cQ ρ hρ hρr
theorem dFW : mb0 G.limit K.kappa := by
  intro r₀ _ t ht p r hr _ kq
  exact G.yDf ht p hr kq
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qe M] [Qj M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {K : oz n M} {S : afq K}
def eyC (G : ahf S)
    (k : ℕ) (q : G.limit.carrier.carrier) (z : ℝ × Qa ℝ (Fin n)) : ℝ :=
  let e := G.aBJ k q
  let g := (S.rescaling (G.subsequence k)).flow.metric (-z.1)
  let u := fun y => G.aA5 k
    ((chartAt (Qa ℝ (Fin n)) q).symm y) z.1
  g.zR e z.2 *
    fderiv ℝ u z.2 ((g.c7 e z.2).inverse (fderiv ℝ u z.2))
def f0F (G : ahf S)
    (q : G.limit.carrier.carrier) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (z : ℝ × Qa ℝ (Fin n)) : ℝ :=
  let e := (chartAt (Qa ℝ (Fin n)) q).symm
  let g := G.limit.flow.metric (-z.1)
  let u := fun y => l (e y, z.1)
  g.zR e z.2 *
    fderiv ℝ u z.2 ((g.c7 e z.2).inverse (fderiv ℝ u z.2))
theorem mcO
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : EuclideanSpace ℝ (Fin n)} {r α β : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαβ : α ≤ β)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target) :
    let μ := (volume.restrict (Icc α β)).prod (volume.restrict (Metric.ball a (r / 2)))
    MemLp (G.f0F q l) ∞ μ ∧
      ∀ᶠ k in atTop, MemLp (G.eyC k q) ∞ μ := by
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let u := fun k (z : EuclideanSpace ℝ (Fin n) × ℝ) =>
    G.aA5 k (e z.1) z.2
  let v := fun z : EuclideanSpace ℝ (Fin n) × ℝ => l (e z.1, z.2)
  let μ := (volume.restrict (Icc α β)).prod (volume.restrict (Metric.ball a (r / 2)))
  have cQ : Metric.closedBall a r ⊆ e.source :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans lC
  have hUO : Metric.ball a (r / 2) ⊆ Metric.ball a r := Metric.ball_subset_ball (by linarith)
  have hUC : Metric.ball a (r / 2) ⊆ Metric.closedBall a r := hUO.trans Metric.ball_subset_closedBall
  obtain ⟨L, C₀, hC₀, zO⟩ := G.eWF
    P q hr hα hαβ lC
  have hu : ∀ᶠ k in atTop, LipschitzOnWith L (u k) (Metric.ball a r ×ˢ Icc α β) :=
    zO.mono fun k hk => hk.1.mono (Set.prod_mono Metric.ball_subset_closedBall Subset.rfl)
  have hv : LipschitzOnWith L v (Metric.ball a r ×ˢ Icc α β) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    apply le_of_tendsto ((hlim.tendsto_at (show (e z.1, z.2) ∈ univ ×ˢ Ioi (0 : ℝ)
      from ⟨mem_univ _, hα.trans_le hz.2.1⟩)).dist
      (hlim.tendsto_at (show (e w.1, w.2) ∈ univ ×ˢ Ioi (0 : ℝ)
        from ⟨mem_univ _, hα.trans_le hw.2.1⟩)))
    filter_upwards [hσ.tendsto_atTop.eventually hu] with k hk
    exact hk.dist_le_mul z hz w hw
  obtain ⟨C, hC, hcoeff⟩ := G.p37
    q (isCompact_closedBall a r) cQ hα hαβ
  have hconv := G.mcP
    q (isCompact_closedBall a r) cQ hα hαβ
  have hmem : ∀ᵐ z ∂μ, z ∈ Icc α β ×ˢ Metric.ball a (r / 2) := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_ball)
  have hA : ∀ᶠ k in atTop, ∀ i j, MemLp
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) => aO.Dirichlet.as3
        ((S.rescaling (G.subsequence k)).flow.metric (-z.1)) (G.aBJ k q) z.2 i j) ∞ μ := by
    filter_upwards [hcoeff,
      G.eWG q (isCompact_closedBall a r) cQ] with k hkb hk i j
    obtain ⟨he, hei⟩ := G.drm k q
    have hdom : Metric.ball a (r / 2) ×ˢ Icc α β ⊆
        bY.aAD.domain (Iio 0) (G.aBJ k q) := by
      intro z hz
      exact ⟨hk (hUC hz.1), by simpa only [interior_Iio, mem_preimage, mem_Iio] using neg_neg_of_pos (hα.trans_le hz.2.1)⟩
    have hc := (bY.aAD.evr
      (S.rescaling (G.subsequence k)).flow (G.aBJ k q)
      he hei i j).continuousOn.mono hdom
    apply memLp_top_of_bound (C := C)
    · dsimp only [μ]
      rw [Measure.prod_restrict]
      exact (hc.comp continuous_swap.continuousOn (fun z hz => ⟨hz.2, hz.1⟩)).aestronglyMeasurable
        (measurableSet_Icc.prod measurableSet_ball)
    · filter_upwards [hmem] with z hz
      exact hkb z.swap ⟨hUC hz.2, hz.1⟩ i j
  have hB (i j : Fin n) : MemLp
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) => aO.Dirichlet.as3
        (G.limit.flow.metric (-z.1)) e z.2 i j) ∞ μ := by
    have hdom : Metric.ball a (r / 2) ×ˢ Icc α β ⊆
        bY.aAD.domain (Iio 0) e := by
      intro z hz
      exact ⟨cQ (hUC hz.1), by simpa only [interior_Iio, mem_preimage, mem_Iio] using neg_neg_of_pos (hα.trans_le hz.2.1)⟩
    have hc := (bY.aAD.evr G.limit.flow e
      contMDiffOn_chart_symm contMDiffOn_chart i j).continuousOn.mono hdom
    apply memLp_top_of_bound (C := C)
    · dsimp only [μ]
      rw [Measure.prod_restrict]
      exact (hc.comp continuous_swap.continuousOn (fun z hz => ⟨hz.2, hz.1⟩)).aestronglyMeasurable
        (measurableSet_Icc.prod measurableSet_ball)
    · filter_upwards [hmem] with z hz
      have hz' : z.swap ∈ Metric.closedBall a r ×ˢ Icc α β := ⟨hUC hz.2, hz.1⟩
      have hc := hconv.tendsto_at (x := z.swap) hz'
      have hp := ((continuous_apply j).tendsto _).comp
        (((continuous_apply i).tendsto _).comp hc)
      apply le_of_tendsto hp.norm
      filter_upwards [hcoeff] with k hk
      exact hk z.swap ⟨hUC hz.2, hz.1⟩ i j
  constructor
  · change MemLp (fun z => G.f0F q l z) ∞ μ
    simpa only [f0F, v, e,
      aO.Dirichlet.cYh] using
      Poincare.Analysis.Elliptic.p38
        Metric.isOpen_ball measurableSet_ball hUO measurableSet_Icc hv hB
  · filter_upwards [hu, hA] with k hku hkA
    change MemLp (fun z => G.eyC k q z) ∞ μ
    simpa only [eyC, u, e,
      aO.Dirichlet.cYh] using
      Poincare.Analysis.Elliptic.p38
        Metric.isOpen_ball measurableSet_ball hUO measurableSet_Icc hku hkA
theorem yAU
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : EuclideanSpace ℝ (Fin n)} {r α β : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαβ : α ≤ β)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target) :
    let μ := (volume.restrict (Icc α β)).prod (volume.restrict (Metric.ball a (r / 2)))
    Tendsto (fun k => ∫ z, |G.eyC (σ k) q z -
      G.f0F q l z| ∂μ) atTop (𝓝 0) := by
  have hm := G.mcO P hσ l hlim q hr hα hαβ lC
  let : IsFiniteMeasure (volume.restrict (Metric.ball a (r / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  apply (G.yAV
    P hσ l hlim q hr hα hαβ lC).congr'
  filter_upwards [hσ.tendsto_atTop.eventually hm.2] with k hk
  exact (integral_prod _ ((hk.integrable le_top).sub (hm.1.integrable le_top)).norm).symm
theorem yAP
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : Qa ℝ (Fin n)} {r α β : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαβ : α ≤ β)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (Qa ℝ (Fin n)) q).target) :
    ∃ η : ℕ → ℕ, StrictMono η ∧
      ∀ᵐ z ∂(volume.restrict (Icc α β)).prod (volume.restrict (Metric.ball a (r / 2))),
        Tendsto (fun k => G.eyC (σ (η k)) q z) atTop
          (𝓝 (G.f0F q l z)) := by
  have hm := G.mcO P hσ l hlim q hr hα hαβ lC
  let : IsFiniteMeasure (volume.restrict (Metric.ball a (r / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact Poincare.Analysis.p39
    ((hσ.tendsto_atTop.eventually hm.2).mono fun _ hk => hk.integrable le_top)
    (hm.1.integrable le_top)
    (G.yAU P hσ l hlim q hr hα hαβ lC)
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.agf
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qe M] [Qj M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M] {K : oz n M}
theorem yCV
    (P : agf K) (p x y : M) {τ : ℝ} (hτ : 0 < τ) :
    ((K.flow.metric (-τ)).edist x y).toReal ^ 2 ≤
      16 * (2 * (n : ℝ) + 604) ^ 2 *
        (aat K.flow 0 p x τ + aat K.flow 0 p y τ + 1) * τ := by
  let Q := Classical.choice (P.bmG (τ + 1) (by linarith))
  let G := Classical.choice (Q.euq p)
  have hdense := G.yCW Q hτ (by linarith : τ < τ + 1)
  let g := K.flow.metric (-τ)
  let := g.toMetricSpace
  let B : Set (M × M) := {z | dist z.1 z.2 ^ 2 ≤
    16 * (2 * (n : ℝ) + 604) ^ 2 *
      (aat K.flow 0 p z.1 τ + aat K.flow 0 p z.2 τ + 1) * τ}
  have hc := P.cvt p τ hτ
  have hclosed : IsClosed B := isClosed_le (continuous_dist.pow 2)
    ((continuous_const.mul (((hc.comp continuous_fst).add
      (hc.comp continuous_snd)).add continuous_const)).mul continuous_const)
  have hsub : {q | (q, τ) ∈ G.cBb} ×ˢ {q | (q, τ) ∈ G.cBb} ⊆ B := by
    intro z hz
    obtain ⟨Z, hZ, heZ⟩ := G.p4V hz.1
    obtain ⟨W, hW, heW⟩ := G.p4V hz.2
    have h := P.yCX G hZ hW
    rw [heZ, heW] at h
    exact h
  exact closure_minimal hsub hclosed ((hdense.prod hdense) (x, y))
theorem yCL
    (P : agf K) (p x y : M) {τ : ℝ} (hτ : 0 < τ) :
    ((K.flow.metric (-τ)).edist x y).toReal ^ 2 /
        (16 * (2 * (n : ℝ) + 604) ^ 2 * τ) - aat K.flow 0 p x τ - 1 ≤
      aat K.flow 0 p y τ := by
  have h := P.yCV p x y hτ
  have hden : 0 < 16 * (2 * (n : ℝ) + 604) ^ 2 * τ := by positivity
  have hd := (div_le_iff₀ hden).mpr (by nlinarith :
    ((K.flow.metric (-τ)).edist x y).toReal ^ 2 ≤
      (aat K.flow 0 p x τ + aat K.flow 0 p y τ + 1) *
        (16 * (2 * (n : ℝ) + 604) ^ 2 * τ))
  linarith
end PoincareMT.agf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qe M] [Qj M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {K : oz n M} {S : afq K}
theorem yBC
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : EuclideanSpace ℝ (Fin n)} {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target) :
    let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
    ∀ᵐ x ∂volume.restrict (Metric.ball a (r / 2)),
      ((G.limit.flow.metric (-τ)).cV (e x)
        ((G.limit.flow.connection (-τ)).gradient (fun y => l (y, τ)) (e x))) ^ 2 ≤
        3 * l (e x, τ) / τ := by
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let f := fun y => l (y, τ)
  have hUC : Metric.ball a (r / 2) ⊆ Metric.closedBall a r :=
    (Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall
  have hUs : Metric.ball a (r / 2) ⊆ e.source :=
    hUC.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans lC)
  obtain ⟨L, hL⟩ := G.iCp
    P hσ l hlim q hr hτ (le_refl τ) lC
  have hv : LipschitzOnWith L (f ∘ e) (Metric.ball a (r / 2)) := by
    simpa only [Function.comp_def, mul_one] using hL.comp
      (LipschitzWith.prodMk_right τ).lipschitzOnWith
      (fun x hx => ⟨hUC hx, le_refl τ, le_refl τ⟩)
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨(contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp),
      (contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp)⟩
  filter_upwards [G.yBz
      P hσ l hlim q hr hτ lC,
    ae_restrict_of_ae (Poincare.Analysis.crZ.fHg
      volume Metric.isOpen_ball hv), ae_restrict_mem measurableSet_ball] with x hx hd hxs
  have hf' : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ e) (e.symm (e x)) := by
    rw [e.left_inv (hUs hxs)]
    exact (hd hxs).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (e x) := by
    apply (hf'.comp (e x) (hD.symm.mdifferentiableAt
      (e.map_source (hUs hxs)))).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds (e.map_source (hUs hxs))] with y hy
    simp only [Function.comp_apply, e.right_inv hy]
  rw [(G.limit.flow.connection (-τ)).jZ0 e
    contMDiffOn_chart_symm contMDiffOn_chart (hUs hxs) hf]
  exact hx
theorem yBw
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ))) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ x ∂(G.limit.flow.metric (-τ)).e6,
      ((G.limit.flow.metric (-τ)).cV x
        ((G.limit.flow.connection (-τ)).gradient (fun y => l (y, τ)) x)) ^ 2 ≤
        3 * l (x, τ) / τ := by
  classical
  let g := G.limit.flow.metric (-τ)
  let B := fun x => (g.cV x
    ((G.limit.flow.connection (-τ)).gradient (fun y => l (y, τ)) x)) ^ 2 ≤
      3 * l (x, τ) / τ
  have hrad (q : G.limit.carrier.carrier) : ∃ r : ℝ, 0 < r ∧
      Metric.closedBall ((chartAt (Qa ℝ (Fin n)) q) q) (2 * r) ⊆
        (chartAt (Qa ℝ (Fin n)) q).target := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (chartAt (Qa ℝ (Fin n)) q).open_target
      ((chartAt (Qa ℝ (Fin n)) q) q)
      ((chartAt (Qa ℝ (Fin n)) q).map_source (mem_chart_source _ q))
    refine ⟨δ / 4, by positivity, ?_⟩
    intro x hx
    apply hball
    change dist x ((chartAt (EuclideanSpace ℝ (Fin n)) q) q) < δ
    have hd : dist x ((chartAt (Qa ℝ (Fin n)) q) q) ≤ 2 * (δ / 4) := hx
    linarith
  choose r hr lC using hrad
  let U := fun q : G.limit.carrier.carrier =>
    (chartAt (Qa ℝ (Fin n)) q).source ∩
      (chartAt (Qa ℝ (Fin n)) q) ⁻¹'
        Metric.ball ((chartAt (Qa ℝ (Fin n)) q) q) (r q / 2)
  have hU (q : G.limit.carrier.carrier) : IsOpen (U q) :=
    (chartAt (Qa ℝ (Fin n)) q).continuousOn.isOpen_inter_preimage
      (chartAt (Qa ℝ (Fin n)) q).open_source Metric.isOpen_ball
  have hcover : (univ : Set G.limit.carrier.carrier) ⊆ ⋃ q, U q := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_chart_source _ x,
      Metric.mem_ball_self (div_pos (hr x) (by norm_num : (0 : ℝ) < 2))⟩
  have hae (q : G.limit.carrier.carrier) : ∀ᵐ y ∂g.e6, y ∈ U q → B y := by
    let e := (chartAt (Qa ℝ (Fin n)) q).symm
    have hlocal := (ae_restrict_iff' measurableSet_ball).mp
      (G.yBC
        P hσ l hlim q (hr q) hτ (lC q))
    have jU : ∀ᵐ x ∂volume.restrict e.source, e x ∈ U q → B (e x) := by
      filter_upwards [ae_restrict_of_ae hlocal, ae_restrict_mem e.open_source.measurableSet]
        with x hx hxs hxU
      apply hx
      have hh := hxU.2
      change e.symm (e x) ∈ Metric.ball ((chartAt (EuclideanSpace ℝ (Fin n)) q) q)
        (r q / 2) at hh
      rwa [e.left_inv hxs] at hh
    have h := (ae_restrict_iff' e.open_target.measurableSet).mp
      (g.kVm e contMDiffOn_chart_symm contMDiffOn_chart
        (P := fun y => y ∈ U q → B y) jU)
    filter_upwards [h] with y hy hyU
    exact hy hyU.1 hyU
  obtain ⟨s, hs, hsc⟩ := isLindelof_univ.elim_countable_subcover U hU hcover
  let : Countable s := hs.to_subtype
  have hall : ∀ᵐ x ∂g.e6, ∀ i : s, x ∈ U i → B x :=
    ae_all_iff.mpr (fun i => hae i)
  filter_upwards [hall] with x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hsc (mem_univ x))
  exact hx ⟨i, hi⟩ hxi
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qe M] [Qj M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {K : oz n M} {S : afq K}
theorem p4F
    (G : ahf S) {t C : ℝ} (ht : t < 0) (hC : 1 < C)
    {V : Set G.limit.carrier.carrier} (hV : IsOpen V) (hcompact : Qk (closure V))
    (F : ℕ → M → ℝ≥0∞) (hF : ∀ k, Qs (F k)) :
    ∀ᶠ k in atTop,
      (∫⁻ y in G.bUo k '' V, F k y
          ∂((S.rescaling (G.subsequence k)).flow.metric t).e6) ≤
        ENNReal.ofReal C ^ n * ∫⁻ x in V, F k (G.bUo k x)
          ∂(G.limit.flow.metric t).e6 ∧
      (∫⁻ x in V, F k (G.bUo k x) ∂(G.limit.flow.metric t).e6) ≤
        ENNReal.ofReal C ^ n * ∫⁻ y in G.bUo k '' V, F k y
          ∂((S.rescaling (G.subsequence k)).flow.metric t).e6 := by
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  filter_upwards [G.dF3 hcompact ht hC,
    bq5 ht, eventually_ge_atTop j] with k hk hkt hjk
  let g := G.limit.flow.metric t
  let h := (S.rescaling (G.subsequence k)).flow.metric t
  let e := (G.embedding k).baT (G.ae9 k) hkt
  have hVe : V ⊆ e.source := subset_closure.trans (hj.trans (G.auQ hjk))
  have he : Ql (𝓡 n) (𝓡 n) 1 e e.source := fun x hx =>
    ((G.embedding k).dF2
      (G.ae9 k) hkt hx).of_le (by simp) |>.contMDiffWithinAt
  have hei : Ql (𝓡 n) (𝓡 n) 1 e.symm e.target := by
    rintro _ ⟨x, hx, rfl⟩
    have hh := (G.embedding k).cBx (G.ae9 k) hkt hx
    exact (hh.of_le (by simp)).contMDiffWithinAt
  have hup : ∀ x ∈ V, ∀ v : Qf (𝓡 n) x,
      h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ C * g.cV x v :=
    fun x hx v => (hk x (subset_closure hx) v).1
  have hlo : ∀ x ∈ V, ∀ v : Qf (𝓡 n) x,
      g.cV x v ≤ C * h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) :=
    fun x hx v => (hk x (subset_closure hx) v).2
  have heq : EqOn (G.bUo k) e V :=
    fun x hx => G.fpn k (mem_of_mem_nhds hkt) (hVe hx)
  have himage : G.bUo k '' V = e '' V := heq.image_eq
  have hint : (∫⁻ x in V, F k (G.bUo k x) ∂g.e6) =
      ∫⁻ x in V, F k (e x) ∂g.e6 :=
    setLIntegral_congr_fun hV.measurableSet (fun x hx => congrArg (F k) (heq hx))
  change (∫⁻ y in G.bUo k '' V, F k y ∂h.e6) ≤
      ENNReal.ofReal C ^ n * (∫⁻ x in V, F k (G.bUo k x) ∂g.e6) ∧
    (∫⁻ x in V, F k (G.bUo k x) ∂g.e6) ≤
      ENNReal.ofReal C ^ n * (∫⁻ y in G.bUo k '' V, F k y ∂h.e6)
  rw [himage, hint]
  exact ⟨g.ocr h e hV hVe he (zero_lt_one.trans hC) hup
      (hF k).continuousOn,
    g.tx0 h e hV hVe he hei (zero_lt_one.trans hC) hlo
      (hF k).continuousOn⟩
theorem p4z
    (G : ahf S) {t r C : ℝ}
    (ht : t < 0) (hr : 0 < r) (hC : 1 < C) :
    ∀ᶠ k in atTop,
      ((S.rescaling (G.subsequence k)).flow.metric t).ball (S.base (G.subsequence k)) r ⊆
        G.bUo k '' (G.limit.flow.metric t).ball G.limit.base (C * r) := by
  have hcompact := (G.limit.flow.metric t).aLd
    (G.limit.complete t ht) G.limit.base (C * r)
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  filter_upwards [G.evg ht G.limit.base hr hC,
    bq5 ht, eventually_ge_atTop j] with k hk hkt hjk
  have hbase := G.fpn k (mem_of_mem_nhds hkt) (G.a1H k)
  rw [G.p4H] at hbase
  rw [← hbase] at hk
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hk hy
  refine ⟨x, hx, ?_⟩
  rw [G.fpn k (mem_of_mem_nhds hkt)
    (G.auQ hjk (hj (subset_closure hx)))]
  exact hxy
end PoincareMT.ahf
end
end
section
open Set Function TopologicalSpace
namespace Poincare.Geometry.Manifold.ahV
variable {M : Type*} [Qb M]
theorem yIq
    (f : M → ℝ) (U : Opens M) (c : ℝ) (z : akZ f U c) :
    aai f U c '' connectedComponent z =
      connectedComponentIn {x | x ∈ U ∧ f x = c} (aai f U c z) := by
  let i := aai f U c
  let A : Set M := {x | x ∈ U ∧ f x = c}
  have hi := bHy f U c
  have hrange : range i = A := by
    exact emw f U c
  have hz : i z ∈ A := hrange ▸ mem_range_self z
  apply Subset.antisymm
  · have hp : IsPreconnected (i '' connectedComponent z) :=
      isPreconnected_connectedComponent.image i hi.continuous.continuousOn
    exact hp.subset_connectedComponentIn (mem_image_of_mem i mem_connectedComponent)
        (by rintro _ ⟨x, _, rfl⟩; exact ⟨x.1.2, x.2⟩)
  · have yIr : connectedComponentIn A (i z) ⊆ range i := by
      rw [hrange]
      exact connectedComponentIn_subset A (i z)
    have himage : i '' (i ⁻¹' connectedComponentIn A (i z)) =
        connectedComponentIn A (i z) := image_preimage_eq_of_subset yIr
    have hpre : IsPreconnected (i ⁻¹' connectedComponentIn A (i z)) := by
      apply hi.isInducing.isPreconnected_image.mp
      rw [himage]
      exact isPreconnected_connectedComponentIn
    have hsubset := hpre.subset_connectedComponent (mem_connectedComponentIn hz)
    rw [← himage]
    exact image_mono hsubset
theorem yIs
    {Y : Type*} (f : M → ℝ) (U : Opens M) (c : ℝ)
    (F : Y → akZ f U c) (q : Y)
    (xO : range F = connectedComponent (F q)) :
    range (aai f U c ∘ F) =
      connectedComponentIn {x | x ∈ U ∧ f x = c} (aai f U c (F q)) := by
  rw [range_comp, xO, yIq]
end Poincare.Geometry.Manifold.ahV
end
section
noncomputable section
open Set Metric
open Poincare.Riemannian.ayY
open Poincare.Geometry.Riemannian.e9P.Gradient.Flow
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T2Space M] [T3Space M]
  [Qg M] [NoncompactSpace M] [Qe M] [Qj M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
omit [T2Space M] [Qe M] [Qj M] in
theorem p6t
    (g : RiemannianMetric 3 M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    let f := a7u p
    ∃ l : ℝ, 0 < l ∧ ∀ x₀ : M, 2 ≤ f x₀ → ∀ e : ℝ, 0 < e → e ≤ 1 / 8 →
      let C := aDP p (f x₀ + 2)
      let U := {x | 1 / 2 < f x ∧ f x < f x₀ + 1 + 1 / 2}
      ∃ (u : M → ℝ) (H : ℝ) (V : Set M) (Q : M → M),
        0 < H ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
        (∀ x ∈ C, 0 < f x → |u x - f x| ≤ e) ∧
        (∀ x ∈ C, g.cV x (D.gradient u x) ≤ 2) ∧
        (∀ x ∈ C, ∀ v : TangentSpace (𝓡 3) x,
          -H * g.inner x v v ≤ D.k8 u x v v) ∧
        (∀ x ∈ C, 1 ≤ f x → H * (g.edist x p).toReal ≤ 2 * l ∧
          2 * l * (g.edist x p).toReal ≤ u x - u p) ∧
        1 < u x₀ ∧ u x₀ < f x₀ + 1 ∧
        (∀ x ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0) ∧
        IsCompact {x | x ∈ U ∧ u x ∈ Icc 1 (u x₀)} ∧
        IsOpen V ∧ {x | x ∈ U ∧ u x = u x₀} ⊆ V ∧ V ⊆ U ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ Q V ∧
        MapsTo Q {x | x ∈ U ∧ u x = u x₀} {x | x ∈ U ∧ u x = 1} ∧
        SurjOn Q {x | x ∈ U ∧ u x = u x₀} {x | x ∈ U ∧ u x = 1} ∧
        InjOn Q {x | x ∈ U ∧ u x = u x₀} ∧
        ∀ x ∈ U, u x = u x₀ → ∀ v : TangentSpace (𝓡 3) x,
          mvfderiv (𝓡 3) u x v = 0 →
          g.cV (Q x) (mfderiv (𝓡 3) (𝓡 3) Q x v) ≤
            2 * g.cV x v := by
  let := g.toMetricSpace
  let f := a7u p
  obtain ⟨l, hl, hsmooth⟩ :=
    g.yH0 D hc hsec p
  refine ⟨l, hl, ?_⟩
  intro x₀ hx₀ e he md9
  let b := f x₀ + 1
  let C := aDP p (b + 1)
  let U := {x | 1 / 2 < f x ∧ f x < b + 1 / 2}
  have hb : 1 ≤ b := by dsimp [b]; linarith
  obtain ⟨lb, hlb, hU, akM⟩ := hsmooth b hb
  let η := lb ^ 2 * Real.log 2 / b
  have hη : 0 < η := by
    apply div_pos (mul_pos (sq_pos_of_pos hlb) (Real.log_pos (by norm_num)))
    linarith
  obtain ⟨u, H, hH, hHη, hu, _, _, yJ, j4, agQ, oR, sW, ads⟩ :=
    akM e η he hη
  have hxC : x₀ ∈ C :=
    (ceu (by dsimp [b]; linarith : 0 ≤ b + 1)).mp (by
      change f x₀ ≤ b + 1
      dsimp [b]
      linarith)
  have p6v := abs_le.mp (yJ x₀ hxC (by linarith))
  have hcpos : 1 < u x₀ := by linarith [p6v.1]
  have hcb : u x₀ < b := by dsimp [b]; linarith [p6v.2]
  have hUC : U ⊆ C := by
    intro x hx
    apply (ceu (by linarith : 0 ≤ b + 1)).mp
    change f x ≤ b + 1
    linarith [hx.2]
  have l7 (x : M) (hx : x ∈ U) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0 := by
    intro hz
    have hg := (jgW D u x).mpr hz
    have jG := oR x hx
    simp only [hg, cV, map_zero, Real.sqrt_zero] at jG
    exact (not_le_of_gt hlb) jG
  have hcompact : IsCompact {x | x ∈ U ∧ u x ∈ Icc 1 (u x₀)} := by
    have heq : {x | x ∈ U ∧ u x ∈ Icc 1 (u x₀)} =
        {x | x ∈ U ∧ u x ∈ Icc 1 b} ∩ u ⁻¹' Iic (u x₀) := by
      ext x
      simp only [mem_ofPred_eq, mem_Icc, mem_inter_iff, mem_preimage, mem_Iic]
      exact ⟨fun hx => ⟨⟨hx.1, hx.2.1, hx.2.2.trans hcb.le⟩, hx.2.2⟩,
        fun hx => ⟨hx.1.1, hx.1.2.1, hx.2⟩⟩
    rw [heq]
    exact sW.inter_right (isClosed_Iic.preimage hu.continuous)
  obtain ⟨V, Q, hV, iCP, hVU, hQ, hmaps, edR, hinj, hbound⟩ :=
    D.yHM hu hU hlb hH.le hcpos.le
      oR (fun x hx v => agQ x (hUC hx) v) hcompact
  have hexp : Real.exp ((H / lb ^ 2) * (u x₀ - 1)) ≤ 2 := by
    apply (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (by norm_num : (0 : ℝ) < 2))
    have xg : H / lb ^ 2 ≤ Real.log 2 / b := by
      apply (div_le_iff₀ (sq_pos_of_pos hlb)).mpr
      calc
        H ≤ η := hHη
        _ = (Real.log 2 / b) * lb ^ 2 := by dsimp [η]; ring
    calc
      (H / lb ^ 2) * (u x₀ - 1) ≤ (Real.log 2 / b) * (u x₀ - 1) :=
        mul_le_mul_of_nonneg_right xg (by linarith)
      _ ≤ (Real.log 2 / b) * b :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Real.log 2 := div_mul_cancel₀ _ (by linarith)
  refine ⟨u, H, V, Q, hH, hu, ?_, ?_, ?_, ?_, hcpos, hcb, l7, hcompact,
    hV, iCP, hVU, hQ, hmaps, edR, hinj, ?_⟩
  · simpa only [b, add_assoc, one_add_one_eq_two] using yJ
  · simpa only [b, add_assoc, one_add_one_eq_two] using j4
  · simpa only [b, add_assoc, one_add_one_eq_two] using agQ
  · simpa only [b, add_assoc, one_add_one_eq_two] using ads
  · intro x hx oW v hv
    exact (hbound x hx oW v hv).trans
      (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem p6K
    {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M]
    {f : e8 → M} {s : ℝ}
    (hf : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-s) s))
    {a : M → ℝ}
    (ha : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ a (f '' (univ ×ˢ Ioo (-s) s)))
    (hvalue : ∀ z ∈ univ ×ˢ Ioo (-s) s, a (f z) = z.2)
    {z : e8} (hz : z ∈ univ ×ˢ Ioo (-s) s)
    (v : aiK z) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a (f z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z v) = v.2 := by
  have hsopen : IsOpen (univ ×ˢ Ioo (-s) s : Set e8) :=
    isOpen_univ.prod isOpen_Ioo
  have mek : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ a (f z) := by
    apply ha.contMDiffAt
    rw [← hf.isLocalHomeomorphOn.map_nhds_eq hz]
    exact Filter.image_mem_map (hsopen.mem_nhds hz)
  have heq : a ∘ f =ᶠ[𝓝 z] Prod.snd :=
    Filter.eventuallyEq_of_mem (hsopen.mem_nhds hz) hvalue
  rw [← mfderiv_comp_apply z (mek.mdifferentiableAt (by simp))
    ((hf ⟨z, hz⟩).mdifferentiableAt (by simp)), heq.mfderiv_eq, mfderiv_snd]
  rfl
theorem yIJ
    {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M]
    (f : e8 → M) {s : ℝ}
    (hf : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-s) s))
    (aiS : ∀ z ∈ univ ×ˢ Ioo (-s) s, ∀ w ∈ univ ×ˢ Ioo (-s) s,
      f z = f w ↔ w = z ∨ w = (-z.1, z.2)) :
    ∃ a : M → ℝ,
      Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ a (f '' (univ ×ˢ Ioo (-s) s)) ∧
      (∀ z ∈ univ ×ˢ Ioo (-s) s, a (f z) = z.2) ∧
      (∀ z ∈ univ ×ˢ Ioo (-s) s, ∀ v : aiK z,
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a (f z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z v) = v.2) ∧
      ∀ x ∈ f '' (univ ×ˢ Ioo (-s) s), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a x ≠ 0 := by
  classical
  obtain ⟨hopen, e, he⟩ := lDy f
    hf.isLocalHomeomorphOn aiS
  let U := f '' (univ ×ˢ Ioo (-s) s)
  let a : M → ℝ := fun x => if hx : x ∈ U then (e.symm ⟨x, hx⟩).2.val else 0
  have hvalue (z : e8) (hz : z ∈ univ ×ˢ Ioo (-s) s) :
      a (f z) = z.2 := by
    have hx : f z ∈ U := ⟨z, hz, rfl⟩
    have heq : e (Quotient.mk cSk z.1, ⟨z.2, hz.2⟩) =
        (⟨f z, hx⟩ : U) := Subtype.ext (he z.1 ⟨z.2, hz.2⟩)
    dsimp only [a]
    rw [dif_pos hx, ← heq, e.symm_apply_apply]
  have hsopen : IsOpen (univ ×ˢ Ioo (-s) s : Set e8) :=
    isOpen_univ.prod isOpen_Ioo
  have ha (x : M) (hx : x ∈ U) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ a x := by
    obtain ⟨z, hz, rfl⟩ := hx
    let hloc := hf ⟨z, hz⟩
    have hinv : hloc.localInverse (f z) = z :=
      hloc.localInverse_left_inv hloc.localInverse_mem_target
    have hmem : ∀ᶠ y in 𝓝 (f z), hloc.localInverse y ∈ univ ×ˢ Ioo (-s) s := by
      apply hloc.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
      rw [hinv]
      exact hsopen.mem_nhds hz
    have heq : a =ᶠ[𝓝 (f z)] (fun y => (hloc.localInverse y).2) := by
      filter_upwards [hmem,
        hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source] with y hy e8y
      exact (congrArg a (hloc.localInverse_right_inv e8y)).symm.trans
        (hvalue (hloc.localInverse y) hy)
    exact (contMDiffAt_snd.comp (f z) hloc.localInverse_contMDiffAt).congr_of_eventuallyEq heq
  have hderiv (z : e8) (hz : z ∈ univ ×ˢ Ioo (-s) s)
      (v : aiK z) :
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a (f z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z v) = v.2 := by
    have heq : a ∘ f =ᶠ[𝓝 z] Prod.snd :=
      Filter.eventuallyEq_of_mem (hsopen.mem_nhds hz) hvalue
    rw [← mfderiv_comp_apply z
      ((ha (f z) ⟨z, hz, rfl⟩).mdifferentiableAt (by simp))
      ((hf ⟨z, hz⟩).mdifferentiableAt (by simp)), heq.mfderiv_eq]
    rw [mfderiv_snd]
    rfl
  refine ⟨a, (fun x hx => (ha x hx).contMDiffWithinAt), hvalue, hderiv, ?_⟩
  rintro x ⟨z, hz, rfl⟩ hzero
  have h := hderiv z hz (0, 1)
  rw [hzero, zero_apply] at h
  exact (zero_ne_one : (0 : ℝ) ≠ 1) h
end PoincareMT
end
end
section
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
namespace PoincareMT
private theorem yIU
    {P M : Type*} [Qb P] [Qg P] [CompactSpace P]
    [Qb M] [T2Space M]
    {A V : Set M} (hV : IsOpen V) (F : P → M) (hF : Qs F)
    (hrange : range F = A ∩ V) (p : P) :
    range F = connectedComponentIn A (F p) := by
  have hmem (q : P) : F q ∈ A := by
    have hm : F q ∈ range F := mem_range_self q
    rw [hrange] at hm
    exact hm.1
  let G : P → A := fun q => ⟨F q, hmem q⟩
  have hG : Qs G := hF.subtype_mk _
  have hrG : range G = Subtype.val ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ((Set.ext_iff.mp hrange) _).mp (mem_range_self q) |>.2
    · intro hx
      obtain ⟨q, hq⟩ := ((Set.ext_iff.mp hrange) _).mpr ⟨x.property, hx⟩
      exact ⟨q, Subtype.ext hq⟩
  have hopen : IsOpen (range G) := by
    rw [hrG]
    exact hV.preimage continuous_subtype_val
  have xO : range G = connectedComponent (G p) := by
    apply Subset.antisymm
    · exact (isConnected_range hG).isPreconnected.subset_connectedComponent (mem_range_self p)
    · exact (show IsClopen (range G) from
        ⟨(isCompact_range hG).isClosed, hopen⟩).connectedComponent_subset (mem_range_self p)
  rw [connectedComponentIn_eq_image (hmem p)]
  change range F = Subtype.val '' connectedComponent (G p)
  rw [← xO, ← range_comp]
  rfl
variable {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M]
theorem yIP
    (Φ : e8 → M) {s : ℝ}
    (hΦ : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ
      (univ ×ˢ Ioo (-s) s))
    (aiS : ∀ z ∈ univ ×ˢ Ioo (-s) s, ∀ w ∈ univ ×ˢ Ioo (-s) s,
      Φ z = Φ w ↔ w = z ∨ w = (-z.1, z.2))
    {f : M → ℝ} (hf : Qq (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (U : Set M) {W m c : ℝ} (hW : 0 < W) (hWs : W < s) (hm : 0 < m)
    (hU : Φ '' (univ ×ˢ Ioo (-W) W) ⊆ U)
    (hd : ∀ (q : aZ) (t : ℝ), t ∈ Icc (-W) W →
      m ≤ |deriv (fun a : ℝ => f (Φ (q, a))) t|)
    (hcenter : ∀ q : aZ, |f (Φ (q, 0)) - c| < m * W) :
    ∃ h : aZ → ℝ, Qq (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ q, h q ∈ Ioo (-W) W) ∧ (∀ q, h (-q) = h q) ∧
      (∀ q, f (Φ (q, h q)) = c) ∧
      Qq (𝓡 2) (𝓡 3) ∞ (fun q => Φ (q, h q)) ∧
      ∀ q, range (fun p => Φ (p, h p)) =
        connectedComponentIn {x | x ∈ U ∧ f x = c} (Φ (q, h q)) := by
  obtain ⟨h, hh, hdom, oW, r7, hrange, hunique⟩ :=
    yIV Φ hΦ.contMDiffOn hf hW hWs hm hd hcenter
  have hsub : (univ : Set aZ) ×ˢ Ioo (-W) W ⊆ univ ×ˢ Ioo (-s) s := by
    intro z hz
    exact ⟨mem_univ _, (neg_lt_neg hWs).trans hz.2.1, hz.2.2.trans hWs⟩
  have heven := yIW Φ hdom oW hunique
    (fun q t ht => ((aiS (q, t) (hsub ⟨mem_univ _, ht⟩)
      (-q, t) (hsub ⟨mem_univ _, ht⟩)).mpr (Or.inr rfl)).symm)
  have hopen : IsOpen (Φ '' (univ ×ˢ Ioo (-W) W)) :=
    (lDy Φ
      (hΦ.isLocalHomeomorphOn.mono hsub)
      (fun z hz w hw => aiS z (hsub hz) w (hsub hw))).1
  refine ⟨h, hh, hdom, heven, oW, r7, ?_⟩
  intro q
  apply yIU hopen _ r7.continuous _ q
  rw [← hrange]
  ext x
  constructor
  · rintro ⟨hx, hc⟩
    exact ⟨⟨hU hx, hc⟩, hx⟩
  · rintro ⟨⟨_, hc⟩, hx⟩
    exact ⟨hx, hc⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qj M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {K : oz 3 M} {S : afq K}
  (G : ahf S)
theorem yzE
    (hvol : ENNReal.ofReal fpi ≤
      (G.limit.flow.metric (-1)).e6
        ((G.limit.flow.metric (-1)).ball G.limit.base (1 / 4))) :
    ∀ᶠ k in atTop, ENNReal.ofReal eyz ≤
      ((S.rescaling (G.subsequence k)).flow.metric (-1)).e6
        (((S.rescaling (G.subsequence k)).flow.metric (-1)).ball
          (S.base (G.subsequence k)) (1 / 2)) := by
  filter_upwards [G.gKX (t := -1) (r := 1 / 2)
    (C := 2) (by norm_num) G.limit.base (by norm_num) (by norm_num)] with k hk
  have hbase : ((G.embedding k).toFun (-1, G.limit.base)).2 = S.base (G.subsequence k) :=
    congrArg Prod.snd (G.ay7 k)
  have h := hk.2
  rw [hbase] at h
  norm_num at h
  have hv := ENNReal.div_le_of_le_mul' (hvol.trans h)
  simpa [eyz, ENNReal.ofReal_div_of_pos] using hv
end PoincareMT.ahf
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT.M30
def p7B : Prop :=
  ∀ (n : ℕ) {K δ v V : ℝ}, 1 ≤ n → 0 ≤ K → 0 < δ → 0 < v → 0 ≤ V →
    ∃ R ρ : ℝ, ∃ N : ℕ, 0 < ρ ∧ 2 * ρ < R ∧ R < δ ∧
      ∀ (M : Type u) [Qb M] [Qe M] [Qj M]
        [T3Space M] [SecondCountableTopology M] [PreconnectedSpace M]
        [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
        (g : RiemannianMetric n M) (D : aO g) (p : M)
        (r S : ℝ), 0 < r → r + 2 * δ ≤ S →
        Qk (closure (g.ball p S)) →
        (∀ x ∈ g.ball p S, D.iQ x ≤ K) →
        (∀ q ∈ g.ball p r, ENNReal.ofReal v ≤ g.e6 (g.ball q δ)) →
        g.e6 (g.ball p S) ≤ ENNReal.ofReal V →
        Nonempty (axo (fun _ => g) p (-1) 1 r R ρ (1 / 4) (9 / 4) N)
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace bdZ
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
theorem wbg
    (T : bdZ G) {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ k (x y : (S.term k).carrier.carrier),
      (((S.term k).flow.flow.metric 0).edist x y).toReal ≤ D)
    (x y : G.limit.carrier.carrier) :
    (G.limit.flow.flow.metric 0).edist x y ≤ ENNReal.ofReal (2 * D) := by
  obtain ⟨e, hbase, _, hconv⟩ := T.dTg
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  obtain ⟨i, hi⟩ := mem_iUnion.mp (G.aR6.symm ▸ mem_univ x)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (G.aR6.symm ▸ mem_univ y)
  obtain ⟨k, hk, d7⟩ := ((eventually_ge_atTop (max i j)).and
    (hconv.pbX (fun k => (hbase k).2)
      (show 0 < D + 1 by linarith) (by norm_num : (1 : ℝ) < 2))).exists
  let E := (e k).baT (mem_Iic.mpr le_rfl) (G.ae9 k)
  have hx : x ∈ E.source := hmono ((le_max_left _ _).trans hk) hi
  have hy : y ∈ E.source := hmono ((le_max_right _ _).trans hk) hj
  have hball (z : (S.term (G.subsequence k)).carrier.carrier) :
      z ∈ ((S.term (G.subsequence k)).flow.flow.metric 0).ball
        (S.term (G.subsequence k)).base (D + 1) := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt
      (((S.term (G.subsequence k)).flow.flow.metric 0).edist_ne_top _ _)).mpr
    exact (hbound _ _ _).trans_lt (by linarith)
  have hh := (d7 (E x) (hball _) (E y) (hball _)).1
  change (G.limit.flow.flow.metric 0).edist (E.symm (E x)) (E.symm (E y)) ≤ _ at hh
  rw [E.left_inv hx, E.left_inv hy] at hh
  apply hh.trans
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  gcongr
  rw [← ENNReal.ofReal_toReal
    (((S.term (G.subsequence k)).flow.flow.metric 0).edist_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (hbound _ _ _)
theorem wbh
    (T : bdZ G) {D : ℝ} (hD : 0 ≤ D)
    (hcompact : ∀ k, Qk (univ : Set (S.term k).carrier.carrier))
    (hdiam : ∀ k, au4 ((S.term k).flow.flow.metric 0) univ ≤ D) :
    Qk (univ : Set G.limit.carrier.carrier) := by
  let g := G.limit.flow.flow.metric 0
  have hbound (k) (x y : (S.term k).carrier.carrier) :
      (((S.term k).flow.flow.metric 0).edist x y).toReal ≤ D :=
    (gC6 _ (hcompact k) x y).trans (hdiam k)
  have heq : {x | g.edist G.limit.base x ≤ ENNReal.ofReal (2 * D)} = univ :=
    eq_univ_of_forall (fun x => T.wbg hD hbound _ x)
  rw [← heq]
  exact g.aEl (G.limit.flow.complete 0 le_rfl) _ _
end bdZ
end PoincareMT
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M E : Type*} [Qb M] [Qb E]
  [Qc (Qa ℝ (Fin n)) M]
  [Qc (Qa ℝ (Fin n)) E]
  [Qd (𝓡 n) ∞ M] [Qd (𝓡 n) ∞ E]
  [T3Space M] [T3Space E] [CompactSpace M] [PreconnectedSpace E]
theorem wcd
    (g : RiemannianMetric n M) (D : aO g)
    (h : RiemannianMetric n E) (Dh : aO h) (hn : 2 ≤ n)
    (hc : mC g)
    (hsec : ∀ x u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v)
    (q : E → M) (hq : Qq (𝓡 n) (𝓡 n) ∞ q) (hcover : IsCoveringMap q)
    (d7 : ∀ x u v, h.inner x u v = g.inner (q x)
      (mfderiv (𝓡 n) (𝓡 n) q x u) (mfderiv (𝓡 n) (𝓡 n) q x v)) :
    CompactSpace E := by
  obtain ⟨k, hk, m5⟩ := D.wb8 hn hsec
  apply h.jnv Dh
    (h.nRf g hq hcover d7 hc) hk
  intro x v
  rw [Dh.bgB D isOpen_univ hq.contMDiffOn
    (fun y _ u v => d7 y u v) (mem_univ x), d7]
  exact m5 _ _
end PoincareMT.RiemannianMetric
namespace Poincare.Topology.a5M
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [T3Space M] [CompactSpace M] [Qg M]
theorem pdB
    (g : PoincareMT.RiemannianMetric 3 M) (D : PoincareMT.aO g)
    (hc : PoincareMT.mC g)
    (hsec : ∀ x u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v) (x₀ : M) :
    CompactSpace (a5M x₀) := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let : byC M :=
    jKG 3 M
  let := chartedSpace x₀
  let := isManifold x₀
  let := t3Space x₀
  let q := proj (x₀ := x₀)
  let hq := isLocalDiffeomorph x₀
  let h := g.atF q hq
  exact g.wcd D h h.abj
    (by norm_num) hc hsec q hq.contMDiff (isCoveringMap x₀) (fun _ _ _ => rfl)
theorem wce
    (g : PoincareMT.RiemannianMetric 3 M) (D : PoincareMT.aO g)
    (hc : PoincareMT.mC g)
    (hsec : ∀ x u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v) (x₀ : M) :
    Finite (FundamentalGroup M x₀) := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let : byC M :=
    jKG 3 M
  let : CompactSpace (a5M x₀) := pdB g D hc hsec x₀
  let : CompactSpace (proj (x₀ := x₀) ⁻¹' {x₀}) :=
    isCompact_iff_compactSpace.mp
      (isClosed_singleton.preimage (continuous_proj x₀)).isCompact
  let : Finite (proj (x₀ := x₀) ⁻¹' {x₀}) := finite_of_compact_of_discrete
  apply Finite.of_injective
    (fun p : FundamentalGroup M x₀ =>
      (⟨⟨x₀, p⟩, rfl⟩ : proj (x₀ := x₀) ⁻¹' {x₀}))
  intro a b h
  have hab := congrArg Subtype.val h
  injection hab
end Poincare.Topology.a5M
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem waK (P : aXn.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∀ {M : Type u} [Qb M]
          [Qc (Qa ℝ (Fin 3)) M]
          [Qd (𝓡 3) ∞ M] [Qe M] [Qj M]
          [T2Space M] [T3Space M] [SecondCountableTopology M] [Qg M]
          (K : oz 3 M) (_model : bfV K)
          (C : ℝ), cbz K epsilon C := by
  obtain ⟨l8, hpos, cQ, ahv⟩ := P.fSk
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon hepsilon hle M _ _ _ _ _ _ _ _ _ K model C
  have awx : ∀ x : M, ∃ N : amh K 0 epsilon, N.center = x :=
    fun x => model.gCD le_rfl hepsilon (by linarith) x
  let H := aFB.o90 K hepsilon hpos cQ hle awx
  obtain ⟨conclusion⟩ := ahv (K.flow.metric 0) H hle rfl
  let : NoncompactSpace M := model.identification.toHomeomorph.isClosedEmbedding.noncompactSpace
  rcases conclusion.o91 (K.complete 0 le_rfl)
    (noncompact_univ M) with
    ⟨iG, he, oL⟩ | ⟨iG, _, _, _, hconstant⟩
  · apply cbz.cSl model
    exact
      { agF := le_rfl
        epsilon_pos := hepsilon
        iG := iG
        fjL := fun x => by
          obtain ⟨N, hN⟩ := awx x
          exact ⟨N, hN, by simp only [oL, Set.mem_univ]⟩
        iG_epsilon := he
        aCZ_univ := oL }
  · exact (not_le_of_gt iG.cap.gCC hconstant).elim
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qe M] [Qj M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
  {K : oz 3 M} {S : afq K}
  (G : ahf S)
theorem wda
    (hcompact : Qk (univ : Set M))
    (amp : ¬ Qk (univ : Set G.limit.carrier.carrier))
    {t : ℝ} (ht : t < 0) :
    Tendsto (fun k ↦ au4
      ((S.rescaling (G.subsequence k)).flow.metric t) univ) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  let r := max B 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hBr : B < r := by dsimp [r]; linarith [le_max_left B 0]
  let g := G.limit.flow.metric t
  have hball : Qk (closure (g.ball G.limit.base (2 * r))) :=
    g.aLd (G.limit.complete t ht) G.limit.base (2 * r)
  obtain ⟨q, hq⟩ : ∃ q, q ∉ closure (g.ball G.limit.base (2 * r)) := by
    by_contra hall
    push Not at hall
    apply amp
    rwa [Set.eq_univ_iff_forall.mpr hall] at hball
  obtain ⟨j, hj⟩ := G.aoZ (hball.insert q)
  filter_upwards [G.evg ht G.limit.base hr
      (show (1 : ℝ) < 2 by norm_num),
    bq5 ht, eventually_ge_atTop j] with k hcover htime hjk
  by_contra hdiam
  have wdt : au4 ((S.rescaling (G.subsequence k)).flow.metric t) univ < r :=
    (lt_of_not_ge hdiam).trans hBr
  have hsource := jKO
    ((S.rescaling (G.subsequence k)).flow.metric t) hcompact wdt
    ((G.embedding k).toFun (t, G.limit.base)).2 ((G.embedding k).toFun (t, q)).2
  obtain ⟨x, hx, heq⟩ := hcover hsource
  have hdomain : insert q (closure (g.ball G.limit.base (2 * r))) ⊆ G.exhaustion k :=
    hj.trans (G.auQ hjk)
  have hxk : x ∈ G.exhaustion k := hdomain (mem_insert_of_mem q (subset_closure hx))
  have hqk : q ∈ G.exhaustion k := hdomain (mem_insert q _)
  have hpair : (G.embedding k).toFun (t, x) = (G.embedding k).toFun (t, q) :=
    Prod.ext (((G.embedding k).bv0 t x).trans
      ((G.embedding k).bv0 t q).symm) heq
  have hxq : x = q := congrArg Prod.snd ((G.embedding k).dDu
    ⟨mem_of_mem_nhds htime, hxk⟩ ⟨mem_of_mem_nhds htime, hqk⟩ hpair)
  exact hq (hxq ▸ subset_closure hx)
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace bdZ
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
theorem wgp
    (T : bdZ G)
    (hcompact : Qk (univ : Set G.limit.carrier.carrier)) :
    ∀ᶠ k in atTop,
      au4 ((S.term (G.subsequence k)).flow.flow.metric 0) univ ≤
        2 * au4 (G.limit.flow.flow.metric 0) univ := by
  obtain ⟨e, _, _, hconv⟩ := T.dTg
  filter_upwards [G.jLc hcompact,
    hconv.peu hcompact] with k hk d7
  let f := fun x ↦ ((e k).toFun (0, x)).2
  let g := G.limit.flow.flow.metric 0
  let h := (S.term (G.subsequence k)).flow.flow.metric 0
  have hf : Qq (𝓡 3) (𝓡 3) 1 f := fun x ↦
    ((e k).eSy (G.ae9 k)
      (mem_Iic.mpr le_rfl) (hk ▸ mem_univ x)).of_le (by simp)
  have hsurj : Function.Surjective f :=
    (e k).wgq hk hcompact (mem_Iic.mpr le_rfl)
  have hdist (x y : G.limit.carrier.carrier) :
      (h.edist (f x) (f y)).toReal ≤ 2 * (g.edist x y).toReal := by
    have hb : ∀ x v, h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ (2 : ℝ) ^ 2 * g.inner x v v := by
      intro x v
      have hinner := d7 x (mem_univ x) v
      have hnonneg : 0 ≤ g.inner x v v := by
        by_cases hv : v = 0
        · simp [hv]
        · exact (g.pos x v hv).le
      change h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ 2 * g.inner x v v at hinner
      nlinarith
    have he := g.bSm h hf (by norm_num : (0 : ℝ) < 2) hb x y
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (g.edist_ne_top x y)) he
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using hr
  apply csSup_le (range_nonempty _)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  obtain ⟨a, ha⟩ := hsurj x
  obtain ⟨b, hb⟩ := hsurj y
  change (h.edist x y).toReal ≤ _
  rw [← ha, ← hb]
  exact (hdist a b).trans (mul_le_mul_of_nonneg_left
    (gC6 g hcompact a b) (by norm_num))
theorem inD
    (T : bdZ G)
    (hdiam : Tendsto (fun k ↦ au4 ((S.term k).flow.flow.metric 0) univ)
      atTop atTop) :
    ¬ Qk (univ : Set G.limit.carrier.carrier) := by
  intro hcompact
  have abo := (hdiam.comp G.ahP.tendsto_atTop).eventually_gt_atTop
    (2 * au4 (G.limit.flow.flow.metric 0) univ)
  obtain ⟨k, j4, jG⟩ :=
    ((T.wgp hcompact).and abo).exists
  exact (not_lt_of_ge j4) jG
end bdZ
namespace fjH
theorem inD
    {N : fSj}
    (L : fjH N)
    (hdiam : Tendsto (fun k ↦ au4 ((N.sequence.term k).flow.flow.metric 0) univ)
      atTop atTop) :
    ¬ Qk (univ : Set L.convergence.limit.carrier.carrier) :=
  L.cmU.inD hdiam
end fjH
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
section Normalization
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qj M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qg M]
  {K : oz 3 M} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem aFS.toReal_edist_zero
    (N : aFS K p 0) (x y : M) :
    ((N.target.flow.metric 0).edist x y).toReal =
      Real.sqrt N.scale * ((K.flow.metric 0).edist x y).toReal := by
  have d7 : ame (K.flow.metric 0) (N.target.flow.metric 0)
      (Diffeomorph.refl (𝓡 3) M ∞) N.scale := by
    intro z v w
    simpa [Diffeomorph.coe_refl, mfderiv_id] using N.ahN 0 z v w
  have hdist := Homothety.b0d (K.flow.metric 0) (N.target.flow.metric 0)
    (Diffeomorph.refl (𝓡 3) M ∞) N.scale N.iO d7 x y
  change (N.target.flow.metric 0).edist x y = _ at hdist
  rw [hdist, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
end Normalization
theorem wgn
    (P : aJL.{u})
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qj M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qg M]
        (K : oz 3 M) (p : M),
        ¬ aWx K →
        Qk (Set.univ : Set M) →
        Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) Set.univ ≤ D →
        ∀ x : M, (K.flow.connection 0).aF x ≤
          C * (K.flow.connection 0).aF p := by
  obtain ⟨kappa, aaS, aUG⟩ := P.boU
  obtain ⟨C, hC, hbound⟩ := wgl P aaS
    (show 0 < D + 1 by linarith)
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p aLq hcompact hdiam x
  let L : oz 3 M := {
    K with
    kappa := kappa
    aqS := aaS
    asd := aUG K aLq
  }
  obtain ⟨N⟩ := P.normalization M L p 0 le_rfl
  have jg : N.scale = (K.flow.connection 0).aF p := N.baS
  have htarget : aBl N.target.flow kappa := by
    have hk : N.target.kappa = kappa := N.dTi
    rw [← hk]
    exact N.target.asd
  have hx : x ∈ (N.target.flow.metric 0).ball p (D + 1) := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt ((N.target.flow.metric 0).edist_ne_top p x)).mpr
    rw [N.toReal_edist_zero, jg]
    change Real.sqrt ((K.flow.connection 0).aF p) *
      ((K.flow.metric 0).edist p x).toReal < D + 1
    exact ((mul_le_mul_of_nonneg_left
      (gC6 (K.flow.metric 0) hcompact p x)
      (Real.sqrt_nonneg _)).trans hdiam).trans_lt (by linarith)
  have hscalar := hbound N.target p htarget N.bk0 x hx
  rw [N.scalar_eq 0 le_rfl x, zero_div, zero_add] at hscalar
  have akj := (div_le_iff₀ N.iO).mp hscalar
  simpa only [L, jg] using akj
theorem peW
    (P : aJL.{u})
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qe M] [Qj M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qg M]
        (K : oz 3 M) (p : M),
        ¬ aWx K →
        Qk (Set.univ : Set M) →
        Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) Set.univ ≤ D →
        ∀ x : M, au4 (K.flow.metric 0) Set.univ <
          C * (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := wgn P hD
  refine ⟨D * Real.sqrt C + 1, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p aLq hcompact hdiam x
  obtain ⟨N⟩ := P.normalization M K x 0 le_rfl
  have hxpos : 0 < (K.flow.connection 0).aF x :=
    N.baS ▸ N.iO
  have mK := Real.sqrt_le_sqrt (hbound K p aLq hcompact hdiam x)
  rw [Real.sqrt_mul hC.le] at mK
  have lEg : 0 ≤ au4 (K.flow.metric 0) Set.univ :=
    ENNReal.toReal_nonneg.trans
      (gC6 (K.flow.metric 0) hcompact p p)
  have abK : Real.sqrt ((K.flow.connection 0).aF x) *
      au4 (K.flow.metric 0) Set.univ ≤ Real.sqrt C * D := by
    calc
      _ ≤ (Real.sqrt C * Real.sqrt ((K.flow.connection 0).aF p)) *
          au4 (K.flow.metric 0) Set.univ :=
        mul_le_mul_of_nonneg_right mK lEg
      _ = Real.sqrt C * (Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) Set.univ) := by ring
      _ ≤ Real.sqrt C * D := mul_le_mul_of_nonneg_left hdiam (Real.sqrt_nonneg C)
  have aoK : (K.flow.connection 0).aF x ^ (-1 / 2 : ℝ) =
      (Real.sqrt ((K.flow.connection 0).aF x))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hxpos.le,
      ← Real.sqrt_eq_rpow]
  rw [aoK, ← div_eq_mul_inv]
  apply (lt_div_iff₀ (Real.sqrt_pos.mpr hxpos)).mpr
  nlinarith
end PoincareMT
end
section
open Set Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qj M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qg M]
  {K : oz 3 M}
private theorem v6T {r : ℝ}
    (z w : e8) (hz : z.2 ∈ Ioo (-r) r) (hw : w.2 ∈ Ioo (-r) r) :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    letI := RiemannianMetric.aKB (n := 2) (M := aZ)
    adk aHr (univ ×ˢ Ioo (-r) r) z w ≤
      ENNReal.ofReal (Real.sqrt 2 * (Real.pi + 1) + |z.2 - w.2|) := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : aZ → Type _) :=
    ⟨(ady 2).toRiemannianMetric⟩
  have hd : (ady 2).edist z.1 w.1 < ENNReal.ofReal (Real.pi + 1) := by
    rw [cGd (by norm_num : 1 ≤ 2)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    exact (Real.arccos_le_pi _).trans_lt (by linarith)
  obtain ⟨σ, h0, h1, hσ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hd
  let η : ℝ → e8 := fun s => (σ s, z.2 + s * (w.2 - z.2))
  let e := aLm
  have hη := d9.imM (z := z) (w := w) hσ
  have abf : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 (e ∘ η) (Icc (0 : ℝ) 1) :=
    (e.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp_contMDiffOn hη
  apply aHr.gCI abf
    (by change (σ 0, z.2 + 0 * (w.2 - z.2)) = z; simp [h0])
    (by change (σ 1, z.2 + 1 * (w.2 - z.2)) = w; simp [h1])
  · apply image_subset_iff.mpr
    intro s hs
    refine ⟨mem_univ _, ?_⟩
    change z.2 + s * (w.2 - z.2) ∈ Ioo (-r) r
    apply (convex_Ioo (𝕜 := ℝ) (-r) r).segment_subset hz hw
    rw [segment_eq_image' (𝕜 := ℝ) z.2 w.2]
    exact ⟨s, hs, rfl⟩
  · have h := d9.jJ5 (z := z) (w := w) hσ hlen.le
    rwa [ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
private theorem v6U
    (C : ais K) {t : ℝ} (ht : t ≤ 0)
    (p : aZ × ℝ)
    (hR : 0 < (K.flow.connection t).aF (C.cover p))
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (ha : ∀ (x : aZ) (v w : TangentSpace (𝓡 2) x),
      (K.flow.connection t).aF (C.cover p) *
        (C.sphere.metric t).inner (a x)
          (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
            2 * (ady 2).inner x v w) :
    letI := RiemannianMetric.aAN (n := 2) (M := aZ)
    letI := RiemannianMetric.aKB (n := 2) (M := aZ)
    let F := C.cg0 a ((K.flow.connection t).aF (C.cover p)) p.2 hR ∘
      aLm.symm
    ∀ z v, (K.flow.metric t).cV (F z) (mfderiv (𝓡 3) (𝓡 3) F z v) =
      (Real.sqrt ((K.flow.connection t).aF (C.cover p)))⁻¹ *
        aHr.cV z v := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let R := (K.flow.connection t).aF (C.cover p)
  let Φ := C.cg0 a R p.2 hR
  let e := aLm
  let F := Φ ∘ e.symm
  have hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F :=
    (C.gCF a R p.2 hR).contMDiff.comp e.symm.contMDiff
  have hcomp : F ∘ e = Φ := by ext z; simp [F]
  change ∀ (z : e8) (v : TangentSpace (𝓡 3) z),
    (K.flow.metric t).cV (F z) (mfderiv (𝓡 3) (𝓡 3) F z v) =
      (Real.sqrt R)⁻¹ * aHr.cV z v
  intro z v
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨w, rfl⟩ := (e.mfderivToContinuousLinearEquiv (by simp) x).surjective v
  have hd : mfderiv (𝓡 3) (𝓡 3) F (e x)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e x w) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ x w := by
    rw [← mfderiv_comp_apply x (hF.mdifferentiable (by simp) _)
      (e.mdifferentiable (by simp) _), hcomp]
  have hm := congrFun (congrFun (congrFun
    (C.o95 ht p hR a ha (u := 0) le_rfl) x) w) w
  simp only [zero_div, add_zero] at hm
  have hm' : (K.flow.metric t).inner (Φ x)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ x w)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ x w) =
      R⁻¹ * ada 0 x w w := by
    change R * _ = _ at hm
    rw [← hm, inv_mul_cancel_left₀ hR.ne']
    rfl
  change Real.sqrt ((K.flow.metric t).inner (F (e x))
    (mfderiv (𝓡 3) (𝓡 3) F (e x) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e x w))
    (mfderiv (𝓡 3) (𝓡 3) F (e x) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e x w))) =
      (Real.sqrt R)⁻¹ * Real.sqrt (aHr.inner (e x)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e x w)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e x w))
  rw [hd, show F (e x) = Φ x from congrFun hcomp x, hm', Real.sqrt_mul (inv_nonneg.mpr hR.le),
    Real.sqrt_inv]
  change (Real.sqrt R)⁻¹ * Real.sqrt _ = (Real.sqrt R)⁻¹ * Real.sqrt _
  rw [d73]
private theorem v6V
    (C : ais K) {t : ℝ} (ht : t ≤ 0)
    (p : aZ × ℝ)
    (hR : 0 < (K.flow.connection t).aF (C.cover p))
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (ha : ∀ (x : aZ) (v w : TangentSpace (𝓡 2) x),
      (K.flow.connection t).aF (C.cover p) *
        (C.sphere.metric t).inner (a x)
          (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
            2 * (ady 2).inner x v w)
    {r : ℝ} (z w : e8) (hz : z.2 ∈ Ioo (-r) r) (hw : w.2 ∈ Ioo (-r) r) :
    let R := (K.flow.connection t).aF (C.cover p)
    let Φ := C.cg0 a R p.2 hR
    adk (K.flow.metric t) (Φ '' (univ ×ˢ Ioo (-r) r)) (Φ z) (Φ w) ≤
      ENNReal.ofReal ((Real.sqrt 2 * (Real.pi + 1) + |z.2 - w.2|) / Real.sqrt R) := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  let R := (K.flow.connection t).aF (C.cover p)
  let Φ := C.cg0 a R p.2 hR
  let F := Φ ∘ aLm.symm
  have hF : ContMDiff (𝓡 3) (𝓡 3) 1 F :=
    ((C.gCF a R p.2 hR).contMDiff.comp
      aLm.symm.contMDiff).of_le (by simp)
  have hbound := C.v6U ht p hR a ha
  have h := aHr.imN
    (K.flow.metric t) (isOpen_univ.prod isOpen_Ioo) hF.contMDiffOn
    (V := Φ '' (univ ×ˢ Ioo (-r) r))
    (fun x hx => show Φ x ∈ Φ '' (univ ×ˢ Ioo (-r) r) from mem_image_of_mem Φ hx)
    (inv_pos.mpr (Real.sqrt_pos.mpr hR)) (fun x _ v => (hbound x v).le) z w
  apply (h.trans (mul_le_mul_of_nonneg_left (v6T z w hz hw)
    zero_le)).trans_eq
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg R))]
  congr 1
  rw [div_eq_mul_inv, mul_comm]
theorem paj
    (C : ais K) {t : ℝ} (ht : t ≤ 0)
    (q : aZ) {r : ℝ} {x y : M}
    (hx : x ∈ interior (C.au5 r)) (hy : y ∈ interior (C.au5 r)) :
    adk (K.flow.metric t) (interior (C.au5 r)) x y ≤
      ENNReal.ofReal (2 * r + Real.sqrt 2 * (Real.pi + 1) /
        Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0)))) := by
  obtain ⟨hR, a, ha⟩ := C.eR8 ht (q, 0)
  let R := (K.flow.connection t).aF (C.cover (q, 0))
  have yT : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  let u := r * Real.sqrt R
  let Φ := C.cg0 a R 0 hR
  have him : Φ '' (univ ×ˢ Ioo (-u) u) = interior (C.au5 r) := by
    rw [C.imD]
    change C.cg0 a R 0 hR '' _ = _
    rw [C.lCB]
    simp [u, neg_div, yT.ne']
  obtain ⟨z, hz, rfl⟩ := him ▸ hx
  obtain ⟨w, hw, rfl⟩ := him ▸ hy
  have h := C.v6V ht (q, 0) hR a ha z w hz.2 hw.2
  change adk (K.flow.metric t) (Φ '' _) (Φ z) (Φ w) ≤ _ at h
  rw [him] at h
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  have w8 : |z.2 - w.2| ≤ 2 * u := by
    rw [abs_le]
    constructor <;> linarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]
  calc
    (Real.sqrt 2 * (Real.pi + 1) + |z.2 - w.2|) / Real.sqrt R ≤
        (Real.sqrt 2 * (Real.pi + 1) + 2 * u) / Real.sqrt R :=
      div_le_div_of_nonneg_right (add_le_add le_rfl w8) yT.le
    _ = 2 * r + Real.sqrt 2 * (Real.pi + 1) / Real.sqrt R := by
      dsimp [u]
      field_simp
      ring
theorem pak
    (C : ais K) {t : ℝ} (ht : t ≤ 0)
    (q : aZ) (r : ℝ) :
    aog (K.flow.metric t) (interior (C.au5 r)) ≤
      ENNReal.ofReal (2 * r + Real.sqrt 2 * (Real.pi + 1) /
        Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0)))) := by
  apply sSup_le
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact C.paj ht q x.property y.property
theorem lCE
    (C : ais K) {t : ℝ} (ht : t ≤ 0)
    (q : aZ) {r B : ℝ} (hr : 0 < r)
    (hB : 2 * r + Real.sqrt 2 * (Real.pi + 1) /
      Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0))) < B) :
    interior (C.au5 r) ⊆ (K.flow.metric t).ball (C.cover (q, 0)) B := by
  intro x hx
  have hq : C.cover (q, 0) ∈ interior (C.au5 r) := by
    rw [C.c1X]
    simpa only [abs_zero] using hr
  have h := ((K.flow.metric t).bqQ _ _ _).trans
    (C.paj ht q hq hx)
  have am1 : 0 < B := by
    have hnonneg : 0 ≤ Real.sqrt 2 * (Real.pi + 1) /
        Real.sqrt ((K.flow.connection t).aF (C.cover (q, 0))) := by positivity
    linarith
  exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff am1).mpr hB)
theorem v6W
    (C : ais K) {t r R : ℝ} (ht : t ≤ 0) (hR : 0 ≤ R)
    {x : M} (hx : x ∈ C.au5 r) :
    closure ((K.flow.metric t).ball x R) ⊆ C.au5 (r + R) := by
  apply closure_minimal _ (C.do9 (r + R)).isClosed
  intro y hy
  exact C.v6Q ht hR hx hy.le
theorem pal
    (C : ais K) {t r R s : ℝ} (ht : t ≤ 0) (hR : 0 ≤ R)
    {x : M} (hx : x ∈ C.au5 r) (hrs : r + R < s) :
    closure ((K.flow.metric t).ball x R) ⊆ interior (C.au5 s) := by
  intro y hy
  have hmem := C.v6W ht hR hx hy
  obtain ⟨p, rfl⟩ := C.a5J y
  rw [C.dco] at hmem
  exact (C.c1X s p).mpr (hmem.trans_lt hrs)
end PoincareMT.ais
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qj M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qg M]
  {K : oz 3 M}
theorem o96 (C : ais K)
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (aHu : epsilon < 1 / 2)
    (p : M) (x : M)
    (hx : x ∉ C.au5
      (epsilon⁻¹ / Real.sqrt ((K.flow.connection t).aF p))) :
    ∃ N : amh K t epsilon, N.center = x := by
  have hr : 0 ≤ epsilon⁻¹ / Real.sqrt ((K.flow.connection t).aF p) :=
    div_nonneg (inv_nonneg.mpr hε.le) (Real.sqrt_nonneg _)
  have arW : x ∈ (C.au5
      (epsilon⁻¹ / Real.sqrt ((K.flow.connection t).aF p)))ᶜ := hx
  rw [C.lCs hr] at arW
  obtain ⟨q, rfl⟩ := arW
  apply C.lCy ht hε aHu (q.1, q.2.1)
  rw [C.aMm ht (C.cover (q.1, q.2.1)) p]
  exact q.2.2.le
end PoincareMT.ais
end
section
set_option quotPrecheck false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qe M] [Qj M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qg M]
  {K : oz 3 M}
  (C : ais K)
  {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (kF : epsilon < 1 / 2)
  (p : aZ × ℝ)
  (hR : 0 < (K.flow.connection t).aF (C.cover p))
  (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
  (ha : ∀ (x : aZ) (v w : Qf (𝓡 2) x),
    (K.flow.connection t).aF (C.cover p) *
      (C.sphere.metric t).inner (a x)
        (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
          2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w)
  (hp : epsilon⁻¹ / Real.sqrt ((K.flow.connection t).aF (C.cover p)) ≤ p.2)
local notation "N" => (C.dS7 ht hε kF p hR a ha hp).adU
@[simp] theorem lCL :
    (C.dS7 ht hε kF p hR a ha hp).center = C.cover p := rfl
@[simp] theorem ae4G : (N).center = C.cover p := rfl
@[simp] theorem v61 :
    (N).scale = (K.flow.connection t).aF (C.cover p) ^ (-1 / 2 : ℝ) := rfl
@[simp] theorem v62 :
    (N).cO = C.cg0 a
      ((K.flow.connection t).aF (C.cover p)) p.2 hR := rfl
theorem v63 :
    (N).carrier = C.cover '' (univ ×ˢ Ioo
      (p.2 - epsilon⁻¹ / Real.sqrt ((K.flow.connection t).aF (C.cover p)))
      (p.2 + epsilon⁻¹ / Real.sqrt ((K.flow.connection t).aF (C.cover p)))) := by
  change (C.eu4 a (s := p.2) (epsilon := epsilon) hR hp).target = _
  exact C.v6B (s := p.2) (epsilon := epsilon) a hR hp
theorem v64 :
    (N).lK = C.cover '' (univ ×ˢ ({p.2} : Set ℝ)) := by
  rw [d9.amF, v62]
  exact C.v6A a hR p.2
theorem v65 {l u : ℝ} (hl : -epsilon⁻¹ ≤ l) (hu : u ≤ epsilon⁻¹) :
    (N).region l u = C.cover '' (univ ×ˢ Ioo
      (p.2 + l / Real.sqrt ((K.flow.connection t).aF (C.cover p)))
      (p.2 + u / Real.sqrt ((K.flow.connection t).aF (C.cover p)))) := by
  rw [← C.lCB a hR p.2 l u]
  let e := C.eu4 a (s := p.2) (epsilon := epsilon) hR hp
  ext x
  change (x ∈ e.target ∧ l < (e.symm x).2 ∧ (e.symm x).2 < u) ↔
    x ∈ C.cg0 a ((K.flow.connection t).aF (C.cover p)) p.2 hR ''
      (univ ×ˢ Ioo l u)
  constructor
  · intro hx
    exact ⟨e.symm x, ⟨mem_univ _, hx.2⟩, e.right_inv hx.1⟩
  · rintro ⟨z, hz, rfl⟩
    have hzs : z ∈ e.source := ⟨mem_univ _, hl.trans_lt hz.2.1, hz.2.2.trans_le hu⟩
    have hi : e.symm (C.cg0 a
      ((K.flow.connection t).aF (C.cover p)) p.2 hR z) = z := e.left_inv hzs
    exact ⟨e.map_source hzs, by simpa only [hi, mem_Ioo] using hz.2⟩
end PoincareMT.ais
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.cBs
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
theorem pdD
    (S : dS5.{u}) {kappa : ℝ} (aaS : 0 < kappa)
    (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qj M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qg M],
        ∀ (K : oz 3 M) (p : M),
          aBl K.flow kappa →
          (K.flow.connection 0).aF p = 1 →
          (K.flow.connection 0).aah k p ≤ D := by
  obtain ⟨L, hL, hlocal⟩ := lDB S aaS 1 (by norm_num)
  obtain ⟨D, hD, hderiv⟩ := wcn S L hL k
  refine ⟨D, hD, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p hnc hR
  apply hderiv K p
  intro x hx
  have hb := hlocal (eu9 K p kappa aaS hnc hR) (equivShrink M x)
    ((lDC K p kappa aaS hnc hR 0 1 x).mpr hx)
  change (K.flow.shrink.connection 0).aF (equivShrink M x) ≤ L at hb
  simpa only [K.flow.dw6, Equiv.symm_apply_apply] using hb
theorem wcr
    (S : dS5.{u}) {kappa : ℝ} (aaS : 0 < kappa) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qj M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qg M],
        ∀ (K : oz 3 M) (p : M),
          aBl K.flow kappa →
          (K.flow.connection 0).aF p = 1 →
          aje (K.flow.metric 0) (K.flow.connection 0) p ≤ B ∧
          |(K.flow.connection 0).laplacian (K.flow.connection 0).aF p +
            2 * (K.flow.connection 0).z6 p| ≤ B := by
  obtain ⟨D₁, hD₁, hb₁⟩ := pdD S aaS 1
  obtain ⟨D₂, hD₂, hb₂⟩ := pdD S aaS 2
  refine ⟨9 * D₁ + 27 * D₂ + 2, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p hnc hR
  have aJ9 := S.acO 3 M (K.flow.metric 0) (K.flow.connection 0)
  have h₁ := hb₁ K p hnc hR
  have h₂ := hb₂ K p hnc hR
  constructor
  · have hg := wcl
      (K.flow.metric 0) (K.flow.connection 0) aJ9 p
    linarith
  · have ab7 := (K.flow.connection 0).fS2 aJ9 p
    have m5 : ∀ v : Qf (𝓡 3) p, 0 ≤ (K.flow.connection 0).e4 p v v :=
      fun v => ((K.flow.connection 0).aH9
        aJ9 p (K.au2 0 le_rfl p) v).1
    have jKZ := (K.flow.connection 0).dDg
      aJ9 p m5
    rw [hR, one_pow] at jKZ
    have wcs : 0 ≤ (K.flow.connection 0).z6 p :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ht := abs_add_le ((K.flow.connection 0).laplacian
      (K.flow.connection 0).aF p) (2 * (K.flow.connection 0).z6 p)
    rw [abs_of_nonneg (mul_nonneg (by norm_num) wcs)] at ht
    norm_num only [Nat.cast_ofNat, pow_succ, pow_zero, mul_one] at ab7
    linarith
theorem lEv
    (S : dS5.{u}) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qe M] [Qj M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qg M],
        ∀ (K : oz 3 M) (p : M),
          (K.flow.connection 0).aF p = 1 →
          aje (K.flow.metric 0) (K.flow.connection 0) p ≤ B ∧
          |(K.flow.connection 0).laplacian (K.flow.connection 0).aF p +
            2 * (K.flow.connection 0).z6 p| ≤ B := by
  classical
  obtain ⟨kappa, aaS, hnc⟩ := S.boU
  obtain ⟨B, hB, hbound⟩ := wcr S aaS
  refine ⟨B + 2, by linarith, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p hR
  by_cases aeV : aWx K
  · constructor
    · rw [wct (K.flow.connection 0) (aeV 0 le_rfl) p]
      linarith
    · have h := wcu (K.flow.connection 0)
        (S.acO 3 M _ _) (aeV 0 le_rfl) p
      rw [hR, one_pow, mul_one] at h
      linarith
  · obtain ⟨hg, ht⟩ := hbound K p (hnc K aeV) hR
    constructor <;> linarith
end PoincareMT.cBs
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
  (G : adL S)
theorem zoK
    {t r ρ : ℝ} (ht : t ∈ Ioo T' T)
    (hcomplete : G.f9.aio (G.m4.w9 t))
    (p : G.f9.carrier) (hρ : 0 < ρ) (hρr : ρ < r)
    (kq : ∀ x ∈ (G.m4.w9 t).ball p r,
      |(G.m4.flow.connection t).iQ x| ≤ r⁻¹ ^ 2) :
    ∀ᶠ k in atTop, ∀ x ∈ ((S.flow (G.subsequence k)).w9 t).ball
      ((G.embedding k).toFun (t, p)).2 ρ,
      |((S.flow (G.subsequence k)).flow.connection t).iQ x| ≤ ρ⁻¹ ^ 2 := by
  let g := G.m4.w9 t
  let : EMetricSpace G.f9.carrier := G.f9.bck g
  obtain ⟨a, hρa, har⟩ := exists_between hρr
  have hr : 0 < r := hρ.trans hρr
  let C := a / ρ
  have hC : 1 < C := (one_lt_div hρ).mpr hρa
  have hCr : C * ρ = a := div_mul_cancel₀ a hρ.ne'
  let A := closure (g.ball p a)
  have hA : Qk A := g.aLd hcomplete p a
  have hAr : A ⊆ g.ball p r := by
    intro x hx
    have hd : edist p x ≤ ENNReal.ofReal a :=
      closure_minimal (fun _ hy => le_of_lt hy)
        (isClosed_le (continuous_const.edist continuous_id) continuous_const) hx
    exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr har)
  have hrad : r⁻¹ ^ 2 < ρ⁻¹ ^ 2 := by
    have hi := (inv_lt_inv₀ hr hρ).mpr hρr
    nlinarith [inv_pos.mpr hρ, inv_pos.mpr hr]
  have hbounds := G.iCw
    ((isCompact_singleton (x := t)).prod hA)
    (fun z hz => by rw [mem_singleton_iff.mp hz.1]; exact ht)
    (B := ρ⁻¹ ^ 2) (by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      rcases mem_singleton_iff.mp hs with rfl
      exact (le_abs_self _).trans (kq x (hAr hx)) |>.trans_lt hrad)
  filter_upwards [hbounds, G.mdB
    ht hcomplete p hρ hC] with k hk hcover x hx
  obtain ⟨y, hy, rfl⟩ := hcover hx
  rw [hCr] at hy
  rw [abs_of_nonneg (show 0 ≤ ((S.flow (G.subsequence k)).flow.connection t).iQ
    ((G.embedding k).toFun (t, y)).2 from Real.sqrt_nonneg _)]
  exact (hk (t, y) ⟨mem_singleton t, subset_closure hy⟩).le
theorem zlY
    {t r : ℝ} (ht : t ∈ Ioo T' T)
    (hcomplete : G.f9.aio (G.m4.w9 t))
    (p : G.f9.carrier) (hr : 0 < r) (κ : ℝ)
    (hsource : ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ᶠ k in atTop,
      (∀ x ∈ ((S.flow (G.subsequence k)).w9 t).ball
        ((G.embedding k).toFun (t, p)).2 ρ,
        |((S.flow (G.subsequence k)).flow.connection t).iQ x| ≤ ρ⁻¹ ^ 2) →
      ENNReal.ofReal (κ * ρ ^ n) ≤ ((S.flow (G.subsequence k)).w9 t).e6
        (((S.flow (G.subsequence k)).w9 t).ball ((G.embedding k).toFun (t, p)).2 ρ))
    (kq : ∀ x ∈ (G.m4.w9 t).ball p r,
      |(G.m4.flow.connection t).iQ x| ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (κ * r ^ n) ≤
      (G.m4.w9 t).e6 ((G.m4.w9 t).ball p r) := by
  have cQ (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ < r) :
      ENNReal.ofReal (κ * ρ ^ n) ≤
        (G.m4.w9 t).e6 ((G.m4.w9 t).ball p r) := by
    have ae3 := (hsource ρ hρ hρr).mp
      ((G.zoK ht hcomplete p hρ hρr kq).mono
        fun _ hk ark => ark hk)
    have hv := ge_of_tendsto (G.p5F ht hcomplete p hρ) ae3
    exact hv.trans (measure_mono (fun _ hx =>
      hx.trans_le (ENNReal.ofReal_le_ofReal hρr.le)))
  apply le_of_tendsto (f := fun ρ : ℝ => ENNReal.ofReal (κ * ρ ^ n))
    (x := 𝓝[<] r)
    ((ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow n))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds] with ρ hρr hρ
  exact cQ ρ hρ hρr
end PoincareMT.adL
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.axa
theorem fTA
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    (hn : 1 ≤ n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∃ R ρ a b : ℕ → ℝ, ∃ N : ℕ → ℕ,
        (∀ j, 0 < ρ j ∧ 2 * ρ j < R j ∧ 0 < a j ∧ 0 < b j) ∧
        ∀ k j, j ≤ k →
          let C := H.sequence.carrier (σ k)
          let F := H.sequence.flow (σ k)
          letI : TopologicalSpace C.carrier := C.topologicalSpace
          letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
          letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
          ∃ cover : axo F.w9 F.base T' T (j + 1)
            (R j) (ρ j) (a j) (b j) (N j),
            cover.centre 0 = F.base := by
  classical
  choose R ρ a b hρ hρR ha hb N hcover using fun j : ℕ =>
    H.zmf hn (A := ((j : ℝ) + 1)) (by positivity)
  let P : ℕ → ℕ → Prop := fun j k =>
    let C := H.sequence.carrier k
    let F := H.sequence.flow k
    letI : TopologicalSpace C.carrier := C.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
    Nonempty (axo F.w9 F.base T' T ((j : ℝ) + 1)
      (R j) (ρ j) (a j) (b j) (N j))
  have hP : ∀ j, ∀ᶠ k in atTop, P j k := by
    intro j
    filter_upwards [hcover j] with k hk
    exact hk
  obtain ⟨σ, hσ, hPσ⟩ := Poincare.dBC hP
  refine ⟨σ, hσ, R, ρ, a, b, N, ?_, ?_⟩
  · intro j
    exact ⟨hρ j, hρR j, ha j, hb j⟩
  · intro k j hkj
    let C := H.sequence.carrier (σ k)
    let F := H.sequence.flow (σ k)
    let : TopologicalSpace C.carrier := C.topologicalSpace
    let : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
    let : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
    obtain ⟨cover⟩ := hPσ k j hkj
    exact ⟨cover, cover.dRd⟩
end PoincareMT.axa
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.axo
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : ℝ → RiemannianMetric n M} {p : M}
  {T' T A R ρ a b : ℝ} {N : ℕ}
def a6I (C : axo g p T' T A R ρ a b N) (i : Fin (N + 1))
    (x : Metric.ball (0 : Qa ℝ (Fin n)) 1) : M :=
  C.chart i ((ρ / 2) • (x : Qa ℝ (Fin n)))
theorem b1f (hρ : 0 < ρ)
    (x : Metric.ball (0 : Qa ℝ (Fin n)) 1) :
    (ρ / 2) • (x : Qa ℝ (Fin n)) ∈ Metric.ball 0 (ρ / 2) := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
  simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp x.property) (half_pos hρ)
theorem fNS (C : axo g p T' T A R ρ a b N)
    (hρ : 0 < ρ) (i : Fin (N + 1))
    (x y : Metric.ball (0 : Qa ℝ (Fin n)) 1) :
    (Real.sqrt a * (ρ / 2)) * dist x y ≤
        ((g 0).edist (C.a6I i x) (C.a6I i y)).toReal ∧
      ((g 0).edist (C.a6I i x) (C.a6I i y)).toReal ≤
        (Real.sqrt b * (ρ / 2)) * dist x y := by
  have h := C.distances i _ (b1f hρ x) _ (b1f hρ y)
  simpa only [a6I, dist_smul₀, Real.norm_eq_abs, abs_of_pos (half_pos hρ),
    mul_assoc, Subtype.dist_eq] using h
theorem gxD
    (C : axo g p T' T A R ρ a b N)
    (hρ : 0 < ρ) (hρR : ρ / 2 ≤ R) (i : Fin (N + 1)) :
    letI : Nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      ⟨⟨0, by simp⟩⟩
    letI := (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)).isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (C.a6I i) := by
  let : Nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
  let := (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let L := (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n))
    (ρ / 2) (ne_of_gt (half_pos hρ))).toContinuousLinearEquiv.toDiffeomorph
  intro x
  have hsub := Poincare.bHw (𝓡 n)
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) isOpen_ball ∞ x
  have hL := hsub.comp (𝓡 n) _ (L.isLocalDiffeomorph (x : EuclideanSpace ℝ (Fin n)))
  have hx : (ρ / 2) • (x : EuclideanSpace ℝ (Fin n)) ∈ (C.chart i).source := by
    rw [C.source]
    exact (Metric.ball_subset_ball hρR) (b1f hρ x)
  exact hL.comp (𝓡 n) M ((C.chart i).isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ hx)
theorem jA9
    (C : axo g p T' T A R ρ a b N)
    (hρ : 0 < ρ) (hρR : ρ / 2 ≤ R) (i : Fin (N + 1)) :
    Topology.IsOpenEmbedding (C.a6I i) := by
  let : Nonempty (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
  let := (isOpen_ball (x := (0 : Qa ℝ (Fin n))) (ε := 1)).isOpenEmbedding_subtypeVal.singletonChartedSpace
  have hd := C.gxD hρ hρR i
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    hd.contMDiff.continuous _ hd.isOpenMap
  intro x y hxy
  have hx : (ρ / 2) • (x : Qa ℝ (Fin n)) ∈ (C.chart i).source := by
    rw [C.source]
    exact (Metric.ball_subset_ball hρR) (b1f hρ x)
  have hy : (ρ / 2) • (y : Qa ℝ (Fin n)) ∈ (C.chart i).source := by
    rw [C.source]
    exact (Metric.ball_subset_ball hρR) (b1f hρ y)
  apply Subtype.ext
  exact (smul_right_injective _ (ne_of_gt (half_pos hρ)))
    ((C.chart i).injOn hx hy hxy)
theorem idL (C : axo g p T' T A R ρ a b N)
    (hρ : 0 < ρ) :
    (g 0).ball p A ⊆ ⋃ i, C.a6I i ''
      {x : Metric.ball (0 : Qa ℝ (Fin n)) 1 |
        ‖(x : Qa ℝ (Fin n))‖ ≤ 1 / 2} := by
  intro q hq
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp (C.cover hq)
  have hy' : ‖y‖ ≤ ρ / 4 := mem_closedBall_zero_iff.mp hy
  let x := (ρ / 2)⁻¹ • y
  have hx : ‖x‖ ≤ 1 / 2 := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (half_pos hρ))]
    apply (inv_mul_le_iff₀ (half_pos hρ)).mpr
    nlinarith
  refine mem_iUnion.mpr ⟨i, ⟨⟨x, mem_ball_zero_iff.mpr (hx.trans_lt (by norm_num))⟩,
    hx, ?_⟩⟩
  dsimp [a6I, x]
  rw [smul_smul]
  have hscalar : (ρ / 2) * (ρ / 2)⁻¹ = (1 : ℝ) :=
    mul_inv_cancel₀ (ne_of_gt (half_pos hρ))
  rw [hscalar, one_smul]
end PoincareMT.axo
end
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT
namespace axo
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : ℝ → RiemannianMetric n M} {p : M} {T' T A R ρ a b : ℝ} {N : ℕ}
theorem mdL
    (C : axo g p T' T A R ρ a b N)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (i : Fin (N + 1))
    {x : Qa ℝ (Fin n)} (hx : x ∈ Metric.ball 0 R) :
    C.chart i x ∈ (g 0).ball p (A + R) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨(g 0).toRiemannianMetric⟩
  have hxp : C.chart i x ∈ (g 0).ball (C.centre i) R := by
    rw [← C.target i]
    exact (C.chart i).map_source ((C.source i).symm ▸ hx)
  change (g 0).edist p (C.chart i x) < ENNReal.ofReal (A + R)
  rw [ENNReal.ofReal_add hA hR]
  exact Manifold.riemannianEDist_triangle.trans_lt
    (ENNReal.add_lt_add (C.cRo i) hxp)
theorem p5S
    (C : axo g p T' T A R ρ a b N) (hb : 0 ≤ b)
    (i : Fin (N + 1)) {t : ℝ} (ht : t ∈ Ioo T' T)
    {x : Qa ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 (2 * ρ)) :
    ‖(g t).c7 (C.chart i) x‖ ≤ b := by
  apply atf.cyO _ hb
  · intro u v
    exact (g t).symm _ _ _
  · intro v
    have hnonneg : 0 ≤ (g t).c7 (C.chart i) x v v := by
      let w := mfderiv (𝓡 n) (𝓡 n) (C.chart i) x v
      change 0 ≤ (g t).inner (C.chart i x) w w
      by_cases hw : w = 0
      · simp [hw]
      · exact ((g t).pos _ _ hw).le
    rw [abs_of_nonneg hnonneg]
    exact (C.coefficients i t ht x hx v).2
end axo
namespace axa
end axa
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Topology
namespace Poincare.air.alU
theorem wuj
    {X : Type*} [Qp X] {p : X}
    (η : ℕ → awm p)
    (evJ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ L : ℝ, L₀ ≤ L → ∀ x : X, dist p x = L →
        ∃ j ≤ N, dist x (ai6 (η j) L) / L < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ N : ℕ, ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ L : ℝ, L₀ ≤ L → ∀ x : X, |dist p x / L - 1| ≤ δ →
        ∃ j ≤ N, dist x (ai6 (η j) L) / L < ε := by
  obtain ⟨N, A, hA, d6k⟩ := evJ (ε / 4) (by positivity)
  let δ := min (1 / 2 : ℝ) (ε / 4)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have aqE : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  refine ⟨δ, hδ, aqE, N, 2 * A, by positivity, ?_⟩
  intro L hL x hx
  have alq : 0 < L := lt_of_lt_of_le (by positivity : 0 < 2 * A) hL
  have iJ := abs_le.mp hx
  have jG : L / 2 ≤ dist p x := by
    have h : (1 / 2 : ℝ) ≤ dist p x / L := by linarith
    have := (le_div_iff₀ alq).mp h
    linarith
  have j4 : dist p x ≤ 3 * L / 2 := by
    have h : dist p x / L ≤ (3 / 2 : ℝ) := by linarith
    have := (div_le_iff₀ alq).mp h
    linarith
  have hxpos : 0 < dist p x := lt_of_lt_of_le (by positivity) jG
  obtain ⟨j, hj, lZ⟩ := d6k (dist p x) (by linarith) x rfl
  have cmT := (div_lt_iff₀ hxpos).mp lZ
  have ads : |dist p x - L| ≤ δ * L := by
    have heq : (dist p x / L - 1) * L = dist p x - L := by
      field_simp
    calc
      |dist p x - L| = |(dist p x / L - 1) * L| := congrArg abs heq.symm
      _ = |dist p x / L - 1| * L := by rw [abs_mul, abs_of_pos alq]
      _ ≤ δ * L := mul_le_mul_of_nonneg_right hx alq.le
  have htri := dist_triangle x (ai6 (η j) (dist p x)) (ai6 (η j) L)
  rw [cm4 (η j) hxpos.le alq.le] at htri
  refine ⟨j, hj, (div_lt_iff₀ alq).mpr ?_⟩
  have cQ := mul_le_mul_of_nonneg_right hδε alq.le
  have hbound := mul_le_mul_of_nonneg_left j4 (show 0 ≤ ε / 4 by positivity)
  nlinarith
theorem wuk
    {X : Type*} [Qp X] {p : X}
    (η : ℕ → awm p)
    (evJ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ L : ℝ, L₀ ≤ L → ∀ x : X, dist p x = L →
        ∃ j ≤ N, dist x (ai6 (η j) L) / L < ε)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ N : ℕ, ∀ᶠ k in atTop,
      ∀ x : X, |dist p x / L k - 1| ≤ δ →
        ∃ j ≤ N, dist x (ai6 (η j) (L k)) / L k < ε := by
  obtain ⟨δ, hδ, aqE, N, A, _, hcover⟩ :=
    wuj η evJ hε
  exact ⟨δ, hδ, aqE, N, (hL.eventually_ge_atTop A).mono fun k hk => hcover _ hk⟩
end Poincare.air.alU
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Metric
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace Poincare.air.alU
private theorem lIE
    {Y : Type*} [Qp Y] {K : Set Y} (hK : Qk K)
    {x y : Y} (hx : x ∈ K) (r : ℝ)
    (akM : ∀ ε : ℝ, 0 < ε → ∃ z ∈ K,
      dist x z < r + ε ∧ dist z y < dist x y - r + ε) :
    ∃ z : Y, dist x z = r ∧ dist z y = dist x y - r := by
  let f : Y → ℝ := fun z => max (dist x z - r) (dist z y - (dist x y - r))
  have hf : Qs f :=
    ((continuous_const.dist continuous_id).sub continuous_const).max
      ((continuous_id.dist continuous_const).sub continuous_const)
  obtain ⟨z, _, hz⟩ := hK.exists_isMinOn ⟨x, hx⟩ hf.continuousOn
  have hz0 : f z ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨w, hw, hw₁, hw₂⟩ := akM ε hε
    have hfw : f w < ε := max_lt (by linarith) (by linarith)
    simpa only [zero_add] using (hz hw).trans hfw.le
  have h₁ := (le_max_left (dist x z - r) (dist z y - (dist x y - r))).trans hz0
  have h₂ := (le_max_right (dist x z - r) (dist z y - (dist x y - r))).trans hz0
  have htri := dist_triangle x z y
  exact ⟨z, by linarith, by linarith⟩
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
open Poincare.air.alU
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qg M] [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M]
private theorem wt5
    (g : RiemannianMetric n M) (hc : mC g) :
    letI := g.toMetricSpace
    ∀ (x y : M) (r : ℝ), 0 ≤ r → r ≤ dist x y →
      ∃ z : M, dist x z = r ∧ dist z y = dist x y - r := by
  let := g.toMetricSpace
  intro x y r hr hry
  rcases hr.eq_or_lt with hr | hr
  · exact ⟨x, by simp [← hr], by simp [← hr]⟩
  have hd : 0 < dist x y := hr.trans_le hry
  obtain ⟨ε, _, γ, _, hγ0, hγ1, hγ⟩ := g.bzJ hc x y
  have hdist (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (γ s) (γ t) = |s - t| * dist x y := by
    change (g.edist (γ s) (γ t)).toReal = |s - t| * (g.edist x y).toReal
    rw [hγ s hs t ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  let t := r / dist x y
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr.le hd.le, (div_le_one hd).mpr hry⟩
  refine ⟨γ t, ?_, ?_⟩
  · have hh := hdist 0 (by simp) t ht
    simpa only [hγ0, zero_sub, abs_neg, abs_of_nonneg ht.1, t, div_mul_cancel₀ _ hd.ne'] using hh
  · have hh := hdist t ht 1 (by simp)
    rw [hγ1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, sub_mul, one_mul,
      show t * dist x y = r from div_mul_cancel₀ r hd.ne'] at hh
    exact hh
theorem wt6 [NoncompactSpace M]
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    let mK := g.a4u D hc hsec p
    ∀ (x y : AsymptoticCone p mK) (r : ℝ), 0 ≤ r → r ≤ dist x y →
      ∃ z : AsymptoticCone p mK, dist x z = r ∧ dist z y = dist x y - r := by
  let := g.toMetricSpace
  let := g.a0j hc
  let mK := g.a4u D hc hsec p
  dsimp only
  intro x y r hr hry
  rcases hr.eq_or_lt with hr | hr
  · exact ⟨x, by simp [← hr], by simp [← hr]⟩
  rcases hry.eq_or_lt with hry | hry
  · exact ⟨y, hry.symm, by simp [hry]⟩
  let R := (alk mK x : ℝ) +
    alk mK y + dist x y + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hxK : x ∈ a4v mK 0 R := by
    constructor
    · exact (alk mK x).coe_nonneg
    · dsimp only [R]
      linarith [(alk mK y).coe_nonneg, dist_nonneg (x := x) (y := y)]
  have hyK : y ∈ a4v mK 0 R := by
    constructor
    · exact (alk mK y).coe_nonneg
    · dsimp only [R]
      linarith [(alk mK x).coe_nonneg, dist_nonneg (x := x) (y := y)]
  apply lIE
    (lID mK 0 R) hxK r
  intro ε hε
  let δ := min (ε / 4) ((dist x y - r) / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδr : δ ≤ (dist x y - r) / 4 := min_le_right _ _
  obtain ⟨L, hL, akM⟩ := g.wtc
    D hc hsec p hR hδ
  obtain ⟨yI, wL, hrad, zL⟩ := akM L le_rfl
  obtain ⟨a, ha⟩ := wL ⟨x, hxK⟩
  obtain ⟨b, hb⟩ := wL ⟨y, hyK⟩
  have hab := abs_lt.mp (zL a b ⟨x, hxK⟩ ⟨y, hyK⟩ ha hb)
  change -δ < dist (a : M) (b : M) / L - dist x y ∧
    dist (a : M) (b : M) / L - dist x y < δ at hab
  have cld : r < dist (a : M) (b : M) / L := by linarith
  obtain ⟨c, hac, hcb⟩ := g.wt5 hc (a : M) (b : M) (r * L)
    (mul_nonneg hr.le hL.le) ((lt_div_iff₀ hL).mp cld).le
  have haR := hrad a ⟨x, hxK⟩ ha
  change (alk mK x : ℝ) = dist p (a : M) / L at haR
  have hcR : dist p c / L ≤ R := by
    have hh := div_le_div_of_nonneg_right (dist_triangle p (a : M) c) hL.le
    rw [add_div, hac, mul_div_cancel_right₀ _ hL.ne', ← haR] at hh
    have hypos := (alk mK y).coe_nonneg
    dsimp only [R]
    linarith
  let c' : bDd p L 0 R := ⟨c, div_nonneg dist_nonneg hL.le, hcR⟩
  obtain ⟨z, hz⟩ := yI c'
  have haz := (abs_lt.mp (zL a c' ⟨x, hxK⟩ z ha hz)).1
  have hzb := (abs_lt.mp (zL c' b z ⟨y, hyK⟩ hz hb)).1
  change -δ < dist (a : M) c / L - dist x (z : AsymptoticCone p mK) at haz
  change -δ < dist c (b : M) / L - dist (z : AsymptoticCone p mK) y at hzb
  rw [hac, mul_div_cancel_right₀ _ hL.ne'] at haz
  rw [hcb, sub_div, mul_div_cancel_right₀ _ hL.ne'] at hzb
  exact ⟨z, z.property, by linarith, by linarith⟩
theorem pjQ [NoncompactSpace M]
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    let mK := g.a4u D hc hsec p
    ∀ x y : AsymptoticCone p mK,
      ∃ γ : ℝ → AsymptoticCone p mK, γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y := by
  let := g.toMetricSpace
  let := g.a0j hc
  exact Poincare.b9C.pkw
    (g.wt6 D hc hsec p)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter MeasureTheory Poincare.air.alU
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [SecondCountableTopology M] [Qg M] [NoncompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qe M] [Qj M]
theorem wty
    (g : RiemannianMetric n M) (D : aO g) (hn : 2 ≤ n)
    (hc : mC g) (yZ : ∀ x, D.aaO x)
    (p : M) :
    letI := g.toMetricSpace
    let hsec : D.ahW := fun x v w =>
      D.aLF x (yZ x) v w
    let mK := g.a4u D hc hsec p
    ENNReal.ofReal (axf n) ≤ Measure.euclideanHausdorffMeasure n
      {z : AsymptoticCone p mK | alk mK z < 1} →
    ∀ (x : M) (u v w z : TangentSpace (𝓡 n) x), D.jW x u v w z = 0 := by
  let := g.toMetricSpace
  let hsec : D.ahW := fun x v w =>
    D.aLF x (yZ x) v w
  dsimp only
  intro z9
  have m5 := fun x v => D.kVi x (yZ x) v
  have hlim := g.dlz D (by omega) hc m5 p
  have hnonneg : 0 ≤ g.aEt p := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    positivity
  have j4 : g.aEt p ≤ axf n := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact g.gqz D (by omega) hc m5 p hr
  have jG : axf n ≤ g.aEt p := by
    apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
    exact z9.trans (g.wtz
      D (by omega) hc hsec p)
  have heq := le_antisymm j4 jG
  exact g.txJ D hn hc yZ p
    (heq ▸ hlim)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter Poincare.air.alU
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
theorem pkL
    {n : ℕ} {M : Type*} [Qb M] [Qc (Qa ℝ (Fin n)) M]
    [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (Φ : Qh (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (q : M) {r S : ℝ} (hr : 0 < r) (hrS : r < S)
    (hsource : Φ.source = Metric.ball 0 S) (htarget : Φ.target = g.ball q S)
    (ads : ∀ x ∈ Metric.ball 0 S, g.edist q (Φ x) = ENNReal.ofReal ‖x‖) :
    g.ball q r ⊆ Φ '' Metric.closedBall 0 r := by
  intro y hy
  have hyS : y ∈ Φ.target := by
    rw [htarget]
    exact lt_trans hy ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hrS)).2 hrS)
  have hxS : Φ.symm y ∈ Metric.ball 0 S := hsource ▸ Φ.map_target hyS
  have heq : Φ (Φ.symm y) = y := Φ.right_inv hyS
  have hnorm : ‖Φ.symm y‖ < r := by
    apply (ENNReal.ofReal_lt_ofReal_iff hr).mp
    rw [← ads _ hxS, heq]
    exact hy
  exact ⟨Φ.symm y, by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm.le, heq⟩
end PoincareMT.RiemannianMetric
namespace Poincare.air.alU
theorem wuT
    {X A : Type*} [Qp X] [Qp A] {p : X}
    (mK : ap7 p)
    (e : A → a4v mK (1 / 2) 2) (o : A)
    {r : ℝ}
    (aao : (alk mK (e o) : ℝ) = 1)
    (hcover : Metric.ball (e o) r ⊆ range e) :
    Metric.ball (e o : AsymptoticCone p mK) (min r (1 / 4)) ⊆
      range (fun x => (e x : AsymptoticCone p mK)) := by
  intro z hz
  have hdist : dist z (e o : AsymptoticCone p mK) < 1 / 4 :=
    hz.trans_le (min_le_right _ _)
  have hrad := (fkJ mK).dist_le_mul z (e o)
  simp only [NNReal.coe_one, one_mul, NNReal.dist_eq, aao] at hrad
  have lII : z ∈ a4v mK (1 / 2) 2 := by
    change 1 / 2 ≤ (alk mK z : ℝ) ∧
      (alk mK z : ℝ) ≤ 2
    have h := abs_le.mp hrad
    constructor <;> linarith
  have aYy : (⟨z, lII⟩ : a4v mK (1 / 2) 2) ∈
      Metric.ball (e o) r := by
    change dist z (e o : AsymptoticCone p mK) < r
    exact hz.trans_le (min_le_left _ _)
  obtain ⟨x, hx⟩ := hcover aYy
  exact ⟨x, congrArg Subtype.val hx⟩
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
theorem pkM
    {n : ℕ} {M ι : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g₀ : RiemannianMetric n M) (gk : ι → RiemannianMetric n M)
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (p : M) (q : ι → M)
    (Φ : ι → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞)
    {r S : ℝ} (hr : 0 < r) (hrS : r < S)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (htarget : ∀ k, (Φ k).target = (gk k).ball (q k) S)
    (hcenter : ∀ k, Φ k 0 = q k)
    (ads : ∀ k x, x ∈ Metric.ball 0 S →
      (gk k).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    (L : ι → ℝ) (hL : ∀ k, 0 < L k)
    (jg : ∀ k x y, ((gk k).edist x y).toReal = (g₀.edist x y).toReal / L k) :
    let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
    letI cSH : MetricSpace A := MetricSpace.induced Subtype.val Subtype.val_injective g.toMetricSpace
    letI : PseudoEMetricSpace A := @PseudoMetricSpace.toPseudoEMetricSpace A cSH.toPseudoMetricSpace
    letI := g₀.toMetricSpace
    ∀ (mK : ap7 p)
      (ψ : ι → A → a4v mK (1 / 2) 2)
      (e : A → a4v mK (1 / 2) 2)
      {l : Filter ι} [l.NeBot] (ε τ : ι → ℝ),
      (∀ k, 0 < τ k) → Tendsto ε l (𝓝 0) →
      (∀ k (x : A), Φ k x ∈ bDd p (L k) (1 / 2) 2) →
      (∀ k (x : A), a1S mK (L k) (τ k) (Φ k x) (ψ k x)) →
      (∀ k (x y : bDd p (L k) (1 / 2) 2)
        (z w : a4v mK (1 / 2) 2),
        a1S mK (L k) (τ k) x z →
        a1S mK (L k) (τ k) y w →
        |(g₀.edist (x : M) (y : M)).toReal / L k - dist z w| ≤ ε k) →
      Isometry e → TendstoUniformly ψ e l →
      Tendsto (fun k => ((gk k).edist p (q k)).toReal) l (𝓝 1) →
      Metric.ball (e ⟨0, Metric.mem_closedBall_self hr.le⟩ : AsymptoticCone p mK)
        (min r (1 / 4)) ⊆ range (fun x => (e x : AsymptoticCone p mK)) := by
  classical
  let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
  have hcompact : IsCompact A := isCompact_closedBall _ _
  let cSH : MetricSpace A := MetricSpace.induced Subtype.val Subtype.val_injective g.toMetricSpace
  let : PseudoEMetricSpace A := @PseudoMetricSpace.toPseudoEMetricSpace A cSH.toPseudoMetricSpace
  let : CompactSpace A := isCompact_iff_compactSpace.mp hcompact
  let := g₀.toMetricSpace
  dsimp only
  intro mK ψ e l hl ε τ hτ hε himage b1Y hdist he hlim eSZ
  let o : A := ⟨0, Metric.mem_closedBall_self hr.le⟩
  let X (k : ι) : Type _ := bDd p (L k) (1 / 2) 2
  let c0Z (k : ι) : MetricSpace (X k) :=
    MetricSpace.induced Subtype.val Subtype.val_injective (gk k).toMetricSpace
  let φ : ∀ k, A → X k := fun k x => ⟨Φ k x, himage k x⟩
  let R : ∀ k, X k → a4v mK (1 / 2) 2 → Prop :=
    fun k x z => a1S mK (L k) (τ k) x z
  have wuU : ∀ k (y : X k),
      ((gk k).edist (Φ k 0) (y : M)).toReal < r → ∃ x : A, φ k x = y := by
    intro k y hy
    have azk : (y : M) ∈ (gk k).ball (q k) r := by
      let := (gk k).toMetricSpace
      rw [← (gk k).toMetricSpace_ball]
      change ((gk k).edist (y : M) (q k)).toReal < r
      rw [hcenter] at hy
      simpa only [← (gk k).toMetricSpace_dist, dist_comm] using hy
    obtain ⟨x, hx, hxy⟩ := (gk k).pkL
      (Φ k) (q k) hr hrS (hsource k) (htarget k) (ads k) azk
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have cf0 : Metric.ball (e o) r ⊆ range e := by
    have bZ3 : Continuous e := he.continuous
    apply wtC X φ R ψ e o
      bZ3 hlim ε hε
    · exact Eventually.of_forall b1Y
    · apply Eventually.of_forall
      intro k x y z w hx hy
      change |((gk k).edist (x : M) (y : M)).toReal - dist z w| ≤ ε k
      rw [jg]
      exact hdist k x y z w hx hy
    · exact Eventually.of_forall (fun k =>
        lIv mK (hL k) (hτ k))
    · exact Eventually.of_forall wuU
  have wuV : Tendsto (fun k => dist p (Φ k 0) / L k) l
      (𝓝 (alk mK (e o) : ℝ)) :=
    pki mK
      (Eventually.of_forall hL) (Eventually.of_forall (fun k => b1Y k o))
      (continuous_subtype_val.tendsto _ |>.comp (hlim.tendsto_at o))
  have aao : (alk mK (e o) : ℝ) = 1 := by
    apply tendsto_nhds_unique wuV
    simpa only [g₀.toMetricSpace_dist, hcenter, ← jg] using eSZ
  exact wuT mK e o aao cf0
theorem wux
    {n : ℕ} {M ι : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g₀ : RiemannianMetric n M) (gk : ι → RiemannianMetric n M)
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (p : M) (q : ι → M)
    (Φ : ι → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞)
    {r S : ℝ} (hr : 0 < r) (hrS : r < S)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (htarget : ∀ k, (Φ k).target = (gk k).ball (q k) S)
    (hcenter : ∀ k, Φ k 0 = q k)
    (ads : ∀ k x, x ∈ Metric.ball 0 S →
      (gk k).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    (L : ι → ℝ) (hL : ∀ k, 0 < L k)
    (jg : ∀ k x y, ((gk k).edist x y).toReal = (g₀.edist x y).toReal / L k) :
    let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
    letI cSH : MetricSpace A := MetricSpace.induced Subtype.val Subtype.val_injective g.toMetricSpace
    letI : PseudoEMetricSpace A := @PseudoMetricSpace.toPseudoEMetricSpace A cSH.toPseudoMetricSpace
    letI := g₀.toMetricSpace
    ∀ (mK : ap7 p)
      (ψ : ι → A → a4v mK (1 / 2) 2)
      (e : A → a4v mK (1 / 2) 2)
      {l : Filter ι} [l.NeBot] (ε τ : ι → ℝ),
      (∀ k, 0 < τ k) → Tendsto ε l (𝓝 0) →
      (∀ k (x : A), Φ k x ∈ bDd p (L k) (1 / 2) 2) →
      (∀ k (x : A), a1S mK (L k) (τ k) (Φ k x) (ψ k x)) →
      (∀ k (x y : bDd p (L k) (1 / 2) 2)
        (z w : a4v mK (1 / 2) 2),
        a1S mK (L k) (τ k) x z →
        a1S mK (L k) (τ k) y w →
        |(g₀.edist (x : M) (y : M)).toReal / L k - dist z w| ≤ ε k) →
      Isometry e → TendstoUniformly ψ e l →
      Tendsto (fun k => ((gk k).edist p (q k)).toReal) l (𝓝 1) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ min r (1 / 4) ∧
        ∃ (hδA : g.ball 0 δ ⊆ A)
          (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (AsymptoticCone p mK)),
          F.source = g.ball 0 δ ∧
          F.target = Metric.ball
            (e ⟨0, Metric.mem_closedBall_self hr.le⟩ : AsymptoticCone p mK) δ ∧
          F 0 = (e ⟨0, Metric.mem_closedBall_self hr.le⟩ : AsymptoticCone p mK) ∧
          (∀ x (hx : x ∈ g.ball 0 δ), F x = (e ⟨x, hδA hx⟩ : AsymptoticCone p mK)) ∧
          (∀ x ∈ F.source, ∀ y ∈ F.source, dist (F x) (F y) = (g.edist x y).toReal) ∧
          (∀ x ∈ F.target, ∀ y ∈ F.target,
            (g.edist (F.symm x) (F.symm y)).toReal = dist x y) := by
  let A := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r
  have hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior A :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)
  let cSH : MetricSpace A := MetricSpace.induced Subtype.val Subtype.val_injective g.toMetricSpace
  let : PseudoEMetricSpace A := @PseudoMetricSpace.toPseudoEMetricSpace A cSH.toPseudoMetricSpace
  let := g₀.toMetricSpace
  dsimp only
  intro mK ψ e l hl ε τ hτ hε himage b1Y hdist he hlim eSZ
  have aR7 := g₀.pkM gk g p q Φ
    hr hrS hsource htarget hcenter ads L hL jg
    mK ψ e ε τ hτ hε himage b1Y hdist he hlim eSZ
  let := g.toMetricSpace
  let e' : A → AsymptoticCone p mK := fun x => e x
  have he' : Isometry e' := isometry_subtype_coe.comp he
  obtain ⟨δ, hδ, hδr, hδA, F, bLS, daR, djD, hFe, wuW, auc⟩ :=
    wt9 hzero e' he'
      (lt_min hr (by norm_num)) aR7
  have wuX : g.ball 0 δ ⊆ A := by simpa only [g.toMetricSpace_ball] using hδA
  refine ⟨δ, hδ, hδr, wuX, F, ?_, daR, djD, ?_, ?_, ?_⟩
  · simpa only [g.toMetricSpace_ball] using bLS
  · intro x hx
    exact hFe x (by simpa only [g.toMetricSpace_ball] using hx)
  · simpa only [bLS, g.toMetricSpace_dist] using wuW
  · simpa only [daR, g.toMetricSpace_dist] using auc
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Poincare.air.alU
private theorem wwZ
    {A : ℕ → Type*} {B : Type*} [Qp B]
    {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop)
    (τ : ℕ → ℕ) (hτ : Tendsto τ atTop atTop)
    (F : ℕ → ∀ j, A j → B) (f : ∀ j, A j → B)
    (hlim : ∀ j, Qt (fun k => F k j) (f j) U) :
    ∃ σ : ℕ → ℕ, StrictMono (τ ∘ σ) ∧
      ∀ j, Qt (fun k => F (σ k) j) (f j) atTop := by
  have hfinite (m : ℕ) : ∀ᶠ k in U, ∀ j ∈ Finset.range (m + 1),
      ∀ x, dist (f j x) (F k j x) < 1 / ((m : ℝ) + 1) := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact Metric.tendstoUniformly_iff.mp (hlim j) _ (by positivity)
  obtain ⟨ν, hν, ww0⟩ := extraction_forall_of_frequently
    (fun m => (hfinite m).frequently.filter_mono hU)
  have ww1 (j : ℕ) : Qt (fun k => F (ν k) j) (f j) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop j,
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with k hj hk x
    exact (ww0 k j (Finset.mem_range.mpr (by omega)) x).trans hk
  obtain ⟨μ, hμ, ww2⟩ := strictMono_subseq_of_tendsto_atTop (hτ.comp hν.tendsto_atTop)
  refine ⟨ν ∘ μ, ww2, fun j => ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  exact hμ.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp (ww1 j) ε hε)
theorem wwV
    {X : Type*} [Qp X] {p : X} (hc : ap7 p)
    {A : ℕ → Type*} {U : Filter ℕ} [U.NeBot] (hU : U ≤ atTop)
    (τ : ℕ → ℕ) (hτ : Tendsto τ atTop atTop)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L (τ k))
    (Φ : ℕ → ∀ j, A j → X)
    (ψ : ℕ → ∀ j, A j → AsymptoticCone p hc)
    (e : ∀ j, A j → AsymptoticCone p hc)
    (ε : ℕ → ℝ)
    (hrel : ∀ k j x, a1S hc (L (τ k)) (ε k) (Φ (τ k) j x) (ψ k j x))
    (hlim : ∀ j, Qt (fun k => ψ k j) (e j) U) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ j, Qt
        (fun k x => dist p (Φ (σ k) j x) / L (σ k))
        (fun x => (alk hc (e j x) : ℝ)) atTop := by
  have hrad (j : ℕ) : Qt
      (fun k x => dist p (Φ (τ k) j x) / L (τ k))
      (fun x => (alk hc (e j x) : ℝ)) U := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    filter_upwards [Metric.tendstoUniformly_iff.mp (hlim j) η hη] with k hk x
    rw [← jMp hc (hL k) (hrel k j x)]
    have hbound := (fkJ hc).dist_le_mul (e j x) (ψ k j x)
    simp only [NNReal.coe_one, one_mul, NNReal.dist_eq, Real.dist_eq] at hbound ⊢
    exact hbound.trans_lt (hk x)
  obtain ⟨σ, hσ, evE⟩ := wwZ hU τ hτ
    (fun k j x => dist p (Φ (τ k) j x) / L (τ k))
    (fun j x => (alk hc (e j x) : ℝ)) hrad
  exact ⟨τ ∘ σ, hσ, evE⟩
end Poincare.air.alU
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.o3d
open aw8 byw aUD
  bI6 grQ
  lAi jIb
  jH7 o8n
  o7Z amv
universe u
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [CompactSpace M] [SecondCountableTopology M] [Qe M] [Qj M]
  {g0 : RiemannianMetric n M} (d : Data g0)
  (L : aXl d.charts)
  (r p : ℕ) (hpr : 2 * p ≤ r) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
structure Response where
  parameters : fi9 d r
  euZ : parameters.radius ≤ cIZ d L r p hpr hp
  T : ℝ
  af7 : 0 < T
  o8D : T ≤ 1
  forcing : aiB d.awV T
  fixed : parameters.bvU.a8U af7.le forcing = forcing
  v2q : ‖forcing‖ ≤ parameters.bvU.boR / 3
  wA : ∀ ab : d.agP,
    Qq (𝓡 n) 𝓘(ℝ, C(Icc (0 : ℝ) T, ℝ)) ∞
      (b1K d L r p (by omega) hp
        (bMg af7.le d.ale forcing) ab)
theorem v2r : Nonempty (Response d L r p hpr hp) := by
  obtain ⟨A⟩ := vYZ (n := n) (M := M)
  obtain ⟨K, hK⟩ := v2s d L A r p hpr hp
    (v2t d L r p hpr hp)
  obtain ⟨T, hT, hT1, F, hfix, cQ, lAs⟩ :=
    vWc d K L (P := Fin n → ℝ) p hpr hp hK
  refine ⟨⟨K, hK, T, hT, hT1, F, hfix, cQ, ?_⟩⟩
  intro ab
  refine vWq d L r p (by omega) hp
    (bMg hT.le d.ale F) ?_ ab
  intro U hU h0 dQ bi2 aaV hInv
  obtain ⟨orbit, hsmooth, _, C, hC, V, hV, h0V, _, hdom, heq⟩ :=
    lAs U hU h0 dQ bi2 aaV hInv
  exact ⟨V, hV.mem_nhds h0V, C, hC, hdom, orbit, hsmooth, heq⟩
namespace Response
variable {d L r p hpr hp} (R : Response d L r p hpr hp)
def path : C(Icc (0 : ℝ) R.T, State d.awV) :=
  bMg R.af7.le d.ale R.forcing
theorem o8E : 2 * ‖R.forcing‖ ≤ R.parameters.radius := by
  have hR := R.parameters.o59
  have hpos := R.parameters.bvU.ilm
  have cQ := R.v2q
  linarith
theorem o8F (t : Icc (0 : ℝ) R.T) :
    ‖d.aqv (2 * r + 1)
      (cSa d L r p (by omega) hp R.path R.wA t)
      (dSF d L r p (by omega) hp R.path R.wA t)‖ ≤
        cIZ d L r p hpr hp := by
  exact (o8t d L r p (by omega) hp
    R.af7.le R.forcing R.wA R.o8D t).trans
      (R.o8E.trans R.euZ)
def metric (t : ℝ) : RiemannianMetric n M :=
  eRU d L r p hpr hp R.path R.wA R.o8F
    (projIcc 0 R.T R.af7.le t)
theorem do4 (t : Icc (0 : ℝ) R.T) (x : M)
    (v w : Qf (𝓡 n) x) :
    (R.metric t).inner x v w = g0.inner x v w +
      cSa d L r p (by omega) hp R.path R.wA t x v w := by
  unfold metric
  rw [projIcc_of_mem R.af7.le t.property]
  rfl
theorem lzJ : R.metric 0 = g0 := by
  unfold metric
  apply v0H
  rw [projIcc_of_mem R.af7.le (show (0 : ℝ) ∈ Icc 0 R.T from
    ⟨le_rfl, R.af7.le⟩)]
  exact kZf d.ale R.forcing
theorem o8G {t : ℝ} (ht : t ∈ Icc (0 : ℝ) R.T)
    (x : M) (v w : Qf (𝓡 n) x) :
    HasDerivWithinAt (fun s => (R.metric s).inner x v w)
      (cuq.db6 g0 (R.metric t) x v w)
      (Icc (0 : ℝ) R.T) t := by
  have hd := v18 d L r p (by omega) hp R.af7.le
    R.forcing R.wA R.parameters R.o8D R.fixed
    R.o8E R.metric R.do4 ht
    (cuq.connection (R.metric t))
    (cuq.connection g0) x v w
  have aaL : cuq.eRV g0 (R.metric t) =
      anS.btI (cuq.connection (R.metric t))
        (cuq.connection g0) := by
    funext y
    rfl
  simpa only [anS.fRu,
    cuq.db6, cuq.lBE,
    aaL] using hd
theorem lBF {t : ℝ} (ht : t ∈ Ico (0 : ℝ) R.T)
    (x : M) (v w : Qf (𝓡 n) x) :
    HasDerivWithinAt (fun s => (R.metric s).inner x v w)
      (cuq.db6 g0 (R.metric t) x v w)
      (Ico (0 : ℝ) R.T) t :=
  (R.o8G (Ico_subset_Icc_self ht) x v w).mono Ico_subset_Icc_self
theorem v2u : RiemannianMetric.ahF R.metric (Icc 0 R.T) := by
  apply v1n d L R.af7 r p hpr hp R.path
    R.wA R.o8F R.metric
  · intro t x v w
    unfold metric
    rw [projIcc_of_mem R.af7.le t.property]
  · intro t ht x v w
    exact R.o8G ht x v w
theorem dDa : RiemannianMetric.ahF R.metric (Ico 0 R.T) :=
  R.v2u.mono (prod_mono Ico_subset_Icc_self subset_rfl)
def v2v : o8H g0 where
  T := R.T
  hT := R.af7
  metric := R.metric
  initial := R.lzJ
  smooth := R.dDa
  equation := fun _ ht x v w => R.lBF ht x v w
end Response
omit [Qe M] [Qj M] in
theorem v2w (g0 : RiemannianMetric n M) :
    Nonempty (o8H g0) := by
  letI : Qe M := borel M
  letI : Qj M := ⟨rfl⟩
  obtain ⟨d⟩ := byw.v2x g0
  obtain ⟨L⟩ := o8I d.charts
  have hp : (n : ℝ) < 2 * (2 * ((n + 1 : ℕ) : ℝ)) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨R⟩ := v2r d L (2 * (n + 1)) (n + 1) le_rfl hp
  exact ⟨R.v2v⟩
omit [Qe M] [Qj M] in
theorem ij9 (g0 : RiemannianMetric n M) :
    ∃ T : ℝ, 0 < T ∧ ∃ g : ℝ → RiemannianMetric n M,
      g 0 = g0 ∧ RiemannianMetric.ahF g (Ico 0 T) ∧
      ∀ t ∈ Ico 0 T, ∀ (D : aO (g t))
        (x : M) (v w : Qf (𝓡 n) x),
        HasDerivWithinAt (fun s => (g s).inner x v w)
          (-2 * D.e4 x v w) (Ico 0 T) t := by
  obtain ⟨R⟩ := v2w g0
  exact o5Y.ij9 R.hT R.metric R.smooth R.initial R.equation
end PoincareMT.o3d
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
namespace PoincareMT.oz
open aaE aaE.aun
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
  [Qe M] [Qj M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
theorem y93 (K : oz 2 M)
    (p : M) {tau : ℝ} (kB : 0 < tau) :
    ∃ q : M, aat K.flow 0 p q tau = K.aZ9 p tau := by
  classical
  let : Qp M := byY (K.flow.metric 0)
  obtain ⟨γ, m, t, x, Q, w, hγ, hγ0, ht, ht0, htend, hQ, anz, hbound⟩ :=
    K.qgF p kB
  have hle := K.mlX kB t ht ht0 htend
    γ hγ.continuousOn x
    (fun i s hs => (hQ i).2.2 (interior_subset ((hQ i).2.1 (mem_image_of_mem γ hs))))
    w anz
  have hmin : aat K.flow 0 p (γ (Real.sqrt tau)) tau ≤
      K.aZ9 p tau := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * Real.sqrt tau by positivity)).mp
    simpa only [hγ0] using hle.trans hbound
  exact ⟨γ (Real.sqrt tau), le_antisymm hmin (K.ees p _ tau)⟩
end PoincareMT.oz
end
section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.oz
open aaE.aun
variable {M : Type*} [Qp M]
  [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
  [Qe M] [Qj M] [SecondCountableTopology M] [Qg M]
theorem gMb (K : oz 2 M)
    {τ : ℝ} (hτ : 0 < τ)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hta : t 0 = 0) (htb : t (Fin.last m) = Real.sqrt τ)
    (γ : ℝ → M) (hγ : Qo γ (Icc (t 0) (t (Fin.last m))))
    (x : Fin m → M)
    (hsrc : ∀ i, MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin 2)) (x i)).source)
    (w : ∀ i : Fin m, aKq (Qa ℝ (Fin 2)) (t i.castSucc) (t i.succ))
    (anz : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      extChartAt (𝓡 2) (x i) (γ s) = extChartAt (𝓡 2) (x i) (γ (t i.castSucc)) +
        ∫ r in t i.castSucc..s, w i r)
    (hmin : (∑ i, a9q K.flow 0 (x i) (t i.castSucc) (t i.succ) γ (w i)) ≤
      2 * Real.sqrt τ * K.aZ9 (γ 0) τ)
    (j : Fin m) (ξ : ℝ → M)
    (hξ : Qo ξ (Icc (t j.castSucc) (t j.succ)))
    (hξa : ξ (t j.castSucc) = γ (t j.castSucc))
    (hξb : ξ (t j.succ) = γ (t j.succ))
    (bQm : MapsTo ξ (Icc (t j.castSucc) (t j.succ))
      (chartAt (Qa ℝ (Fin 2)) (x j)).source)
    (v : aKq (Qa ℝ (Fin 2)) (t j.castSucc) (t j.succ))
    (hv : ∀ s ∈ Icc (t j.castSucc) (t j.succ),
      extChartAt (𝓡 2) (x j) (ξ s) = extChartAt (𝓡 2) (x j) (ξ (t j.castSucc)) +
        ∫ r in t j.castSucc..s, v r) :
    a9q K.flow 0 (x j) (t j.castSucc) (t j.succ) γ (w j) ≤
      a9q K.flow 0 (x j) (t j.castSucc) (t j.succ) ξ v := by
  classical
  let β : Fin m → ℝ → M := Function.update (fun _ => γ) j ξ
  let v' : ∀ i : Fin m, aKq (Qa ℝ (Fin 2)) (t i.castSucc) (t i.succ) :=
    Function.update w j v
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc (t 0) (t (Fin.last m)) :=
    Icc_subset_Icc (ht (Fin.zero_le _)) (ht (Fin.le_last _))
  have hβ (i : Fin m) : Qo (β i) (Icc (t i.castSucc) (t i.succ)) := by
    by_cases hij : i = j
    · subst i
      simpa only [β, Function.update_self] using hξ
    · simpa only [β, Function.update_of_ne hij] using hγ.mono (hsub i)
  have hβa (i : Fin m) : β i (t i.castSucc) = γ (t i.castSucc) := by
    by_cases hij : i = j
    · subst i
      simpa only [β, Function.update_self] using hξa
    · simp only [β, Function.update_of_ne hij]
  have hβb (i : Fin m) : β i (t i.succ) = γ (t i.succ) := by
    by_cases hij : i = j
    · subst i
      simpa only [β, Function.update_self] using hξb
    · simp only [β, Function.update_of_ne hij]
  have iED (i : Fin m) : MapsTo (β i) (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin 2)) (x i)).source := by
    by_cases hij : i = j
    · subst i
      simpa only [β, Function.update_self] using bQm
    · simpa only [β, Function.update_of_ne hij] using hsrc i
  have miV (i : Fin m) (s : ℝ) (hs : s ∈ Icc (t i.castSucc) (t i.succ)) :
      extChartAt (𝓡 2) (x i) (β i s) = extChartAt (𝓡 2) (x i) (β i (t i.castSucc)) +
        ∫ r in t i.castSucc..s, v' i r := by
    by_cases hij : i = j
    · subst i
      simpa only [β, v', Function.update_self] using hv s hs
    · simpa only [β, v', Function.update_of_ne hij] using anz i s hs
  let A : Fin m → ℝ := fun i => a9q K.flow 0 (x i) (t i.castSucc) (t i.succ) γ (w i)
  let B : Fin m → ℝ := fun i => a9q K.flow 0 (x i) (t i.castSucc) (t i.succ) (β i) (v' i)
  have hineq : ∑ i, A i ≤ ∑ i, B i := by
    apply hmin.trans
    apply (mul_le_mul_of_nonneg_left
      (K.ees (γ 0) (γ (Real.sqrt τ)) τ)
      (show 0 ≤ 2 * Real.sqrt τ by positivity)).trans
    exact K.qg9 hτ t ht hta htb γ β
      hβ hβa hβb x iED v' miV
  have heq : ∑ i ∈ Finset.univ.erase j, B i = ∑ i ∈ Finset.univ.erase j, A i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [B, A, β, v', Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [← Finset.add_sum_erase Finset.univ A (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ B (Finset.mem_univ j), heq] at hineq
  simpa only [A, B, β, v', Function.update_self] using (add_le_add_iff_right _).mp hineq
end PoincareMT.oz
end
section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.aaE.aun
section Derivative
variable {E H : Type*} [Qi E] [Qn ℝ E]
  [Qi H] [Qn ℝ H]
noncomputable def aAB (f : ℝ × E → H) (z : ℝ × E) : E →L[ℝ] H :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ E)
theorem cT5 {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (f : ℝ × E → H) (hf : Qm ℝ ∞ f Ω) :
    Qo (aAB f) Ω :=
  (hf.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_comp continuousOn_const
theorem bPA {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (f : ℝ × E → H) (hf : Qm ℝ ∞ f Ω) {s : ℝ} {u : E}
    (hu : (s, u) ∈ Ω) :
    HasFDerivAt (fun v : E ↦ f (s, v)) (aAB f (s, u)) u := by
  have hpair : HasFDerivAt (fun v : E ↦ (s, v)) (ContinuousLinearMap.inr ℝ ℝ E) u := by
    convert (hasFDerivAt_const s u).prodMk (hasFDerivAt_id u) using 1 <;> ext v <;> simp
  exact (((hf (s, u) hu).contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt.comp
    u hpair
end Derivative
theorem eyZ {J : Set ℝ} {T iE τ₁ τ₂ s : ℝ}
    (ko : Icc (T - iE) T ⊆ J) (hτ₁ : 0 ≤ τ₁)
    (aj4 : τ₁ < τ₂) (hτ₂ : τ₂ ≤ iE)
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) : T - s ^ 2 ∈ interior J := by
  apply interior_mono ko
  rw [interior_Icc]
  have hpos : 0 < s := (Real.sqrt_nonneg τ₁).trans_lt hs.1
  have c11 : s ^ 2 < τ₂ := by
    simpa only [Real.sq_sqrt (hτ₁.trans aj4.le)] using
      (sq_lt_sq₀ hpos.le (Real.sqrt_nonneg τ₂)).mpr hs.2
  constructor <;> nlinarith [sq_pos_of_pos hpos]
universe uM
variable {n : ℕ} {M : Type uM} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
noncomputable local instance : Qi (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qn ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance :
    Qi (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance :
    Qn ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem mjm {J : Set ℝ} (F : bY n M J)
    (T : ℝ)
    (aoS : Qq (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2)) (x : M) {a b : ℝ}
    (K : Set (Qa ℝ (Fin n))) (hK : Qk K)
    (hKt : K ⊆ (extChartAt (𝓡 n) x).target)
    (htime : ∀ s ∈ Icc a b, s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ v ∈ K,
      ‖ac9 F T x (s, v)‖ ≤ C ∧
      ‖aAB (ac9 F T x) (s, v)‖ ≤ C ∧
      ‖aAB (ay9 F T x) (s, v)‖ ≤ C := by
  have hsub : Icc a b ×ˢ K ⊆ aVU F T x :=
    fun z hz ↦ ⟨htime z.1 hz.1, hKt hz.2⟩
  have hG := bhO F T x
  have hV := cKA F T aoS x
  have hDG := cT5 (aTO F T x) _ hG
  have hDV := cT5 (aTO F T x) _ hV
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (f := ac9 F T x)
    (hG.continuousOn.mono hsub)
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn (hDG.mono hsub)
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn (hDV.mono hsub)
  refine ⟨|C₀| + |C₁| + |C₂|, by positivity, ?_⟩
  intro s hs v hv
  have h₀ := hC₀ (s, v) ⟨hs, hv⟩
  have h₁ := hC₁ (s, v) ⟨hs, hv⟩
  have h₂ := hC₂ (s, v) ⟨hs, hv⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    linarith [le_abs_self C₀, le_abs_self C₁, le_abs_self C₂,
      abs_nonneg C₀, abs_nonneg C₁, abs_nonneg C₂]
section Action
variable {X : Type uM} [Qp X]
  [Qc (Qa ℝ (Fin n)) X] [Qd (𝓡 n) ∞ X]
set_option maxHeartbeats 800000 in
theorem iER {J : Set ℝ} (F : bY n X J)
    (T : ℝ)
    (aoS : Qq (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × X => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2)) {a b : ℝ} (hab : a ≤ b)
    (x : X) (ξ : ℝ → X) (hξ : Qo ξ (Icc a b))
    (hsrc : MapsTo ξ (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (u : ℝ → Qa ℝ (Fin n))
    (aak : ∀ s ∈ Icc a b, ξ s = (extChartAt (𝓡 n) x).symm (u s))
    (v : aKq (Qa ℝ (Fin n)) a b)
    (d : ℝ → Qa ℝ (Fin n))
    (hd : (v : ℝ → Qa ℝ (Fin n)) =ᵐ[volume.restrict (Icc a b)] d) :
    a9q F T x a b ξ v =
      ∫ s in a..b, ac9 F T x (s, u s) (d s) (d s) / 2 +
        ay9 F T x (s, u s) := by
  let B := fun s ↦ a4H F T x (s, ξ s)
  have hB : Qo B (Icc a b) :=
    (cT4 F T x
      (K := (chartAt (Qa ℝ (Fin n)) x).source) htime Subset.rfl).comp
      (continuousOn_id.prodMk hξ) (fun s hs ↦ ⟨hs, hsrc hs⟩)
  have aOh : IntervalIntegrable (fun s ↦ B s (v s) (v s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (eWk B (bJE hB) v)
  have hV : Qo (fun s ↦
      2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (ξ s)) (Icc a b) :=
    aoS.continuous.comp_continuousOn (continuousOn_id.prodMk hξ)
  rw [a9q, ← intervalIntegral.integral_add aOh (hV.intervalIntegrable_of_Icc hab)]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with s hsd hs
  rw [hsd]
  simp only [B, a4H, ContinuousLinearMap.smul_apply, smul_eq_mul,
    aak s hs, ac9, ay9]
  ring
end Action
end PoincareMT.aaE.aun
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.aaE.aun
noncomputable def fqf (R : ℝ → ℝ) (τ m u : ℝ) : ℝ :=
  (2 * Real.sqrt τ * m + ∫ r in τ..u, Real.sqrt r * R r) / (2 * Real.sqrt u)
theorem zbs (R : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (m : ℝ) :
    fqf R τ m τ = m := by
  simp only [fqf, intervalIntegral.integral_same, add_zero]
  exact mul_div_cancel_left₀ m (by positivity)
theorem zbt (R : ℝ → ℝ)
    (hR : Qo R (Ioi 0)) {τ : ℝ} (hτ : 0 < τ) (m : ℝ) :
    HasDerivAt (fqf R τ m) (R τ / 2 - m / (2 * τ)) τ := by
  have hcont : Qo (fun r => Real.sqrt r * R r) (Ioi 0) :=
    Real.continuous_sqrt.continuousOn.mul hR
  have hint : HasDerivAt (fun u => ∫ r in τ..u, Real.sqrt r * R r)
      (Real.sqrt τ * R τ) τ :=
    intervalIntegral.integral_hasDerivAt_right (by simp)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi τ hτ)
      (hcont.continuousAt (Ioi_mem_nhds hτ))
  have hd := ((hasDerivAt_const τ (2 * Real.sqrt τ * m)).add hint).div
    ((Real.hasDerivAt_sqrt hτ.ne').const_mul 2)
    (show 2 * Real.sqrt τ ≠ 0 by positivity)
  apply hd.congr_deriv
  simp only [Pi.add_apply, intervalIntegral.integral_same, add_zero, zero_add]
  have hs : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
  have hsq := Real.sq_sqrt hτ.le
  generalize yT : Real.sqrt τ = s at *
  rw [← hsq]
  field_simp
end PoincareMT.aaE.aun
namespace PoincareMT.oz
open aaE aaE.aun
section Metric
private theorem zbu {E : Type*} [Qi E]
    {a b c d : ℝ} (ha : a = c) (hb : b = d)
    (h : (aKq E a b : Type _) = (aKq E c d : Type _))
    (v : aKq E c d) (s : ℝ) : (h.mpr v) s = v s := by
  subst c
  subst d
  rfl
variable {M : Type*} [Qp M]
  [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
  [Qe M] [Qj M] [SecondCountableTopology M] [Qg M]
theorem zbv (K : oz 2 M) (q : M)
    {τ u : ℝ} (hτ : 0 ≤ τ) (hu : τ ≤ u) :
    (∫ s in Real.sqrt τ..Real.sqrt u,
      2 * s ^ 2 * (K.flow.connection (0 - s ^ 2)).aF q) =
      ∫ r in τ..u, Real.sqrt r * (K.flow.connection (0 - r)).aF q := by
  have hle := Real.sqrt_le_sqrt hu
  have apo := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := Real.sqrt τ) (b := Real.sqrt u)
    (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s)
    (g := fun r => Real.sqrt r * (K.flow.connection (0 - r)).aF q)
    (continuous_id.pow 2).continuousOn
    (fun s _ => by simpa using hasDerivAt_pow 2 s)
    (fun s hs => by
      rw [min_eq_left hle, max_eq_right hle] at hs
      exact mul_nonneg (by norm_num) ((Real.sqrt_nonneg τ).trans hs.1.le))
  rw [Real.sq_sqrt hτ, Real.sq_sqrt (hτ.trans hu)] at apo
  rw [← apo]
  apply intervalIntegral.integral_congr_Ioo_of_le hle
  intro s hs
  simp only [Function.comp_apply, Real.sqrt_sq ((Real.sqrt_nonneg τ).trans hs.1.le)]
  ring
theorem qg4 (K : oz 2 M)
    {τ u : ℝ} (hτ : 0 < τ) (hu : τ ≤ u)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (ht0 : t 0 = 0) (htend : t (Fin.last m) = Real.sqrt τ)
    (γ : ℝ → M) (hγ : Qs γ) (x : Fin m → M)
    (hsrc : ∀ i, MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin 2)) (x i)).source)
    (w : ∀ i : Fin m, aKq (Qa ℝ (Fin 2)) (t i.castSucc) (t i.succ))
    (anz : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      extChartAt (𝓡 2) (x i) (γ s) = extChartAt (𝓡 2) (x i) (γ (t i.castSucc)) +
        ∫ r in t i.castSucc..s, w i r) :
    2 * Real.sqrt u * aat K.flow 0 (γ 0) (γ (Real.sqrt τ)) u ≤
      (∑ i, ((∫ s in t i.castSucc..t i.succ,
        a4H K.flow 0 (x i) (s, γ s) (w i s) (w i s)) +
        ∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (K.flow.connection (0 - s ^ 2)).aF (γ s))) +
      ∫ r in τ..u, Real.sqrt r * (K.flow.connection (0 - r)).aF (γ (Real.sqrt τ)) := by
  classical
  let c := Real.sqrt τ
  let q := γ c
  let δ : ℝ → M := fun s => γ (min s c)
  let t' : Fin (m + 2) → ℝ := Fin.snoc t (Real.sqrt u)
  let x' : Fin (m + 1) → M := Fin.snoc x q
  have hδ : Qs δ := hγ.comp (continuous_id.min continuous_const)
  have gJf (s : ℝ) (hs : s ≤ c) : δ s = γ s := by simp only [δ, min_eq_left hs]
  have gJg (s : ℝ) (hs : c ≤ s) : δ s = q := by simp only [δ, q, min_eq_right hs]
  have ht' : Monotone t' := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [t', Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, htend] using
        Real.sqrt_le_sqrt hu
    · simpa only [t', Fin.succ_castSucc, Fin.snoc_castSucc] using
        ht (Fin.castSucc_le_succ j)
  have hleft (i : Fin m) : t i.castSucc ≤ c := by
    change t i.castSucc ≤ Real.sqrt τ
    rw [← htend]
    exact ht (Fin.le_last _)
  have hright (i : Fin m) : t i.succ ≤ c := by
    change t i.succ ≤ Real.sqrt τ
    rw [← htend]
    exact ht (Fin.le_last _)
  let w' (i : Fin (m + 1)) :
      aKq (Qa ℝ (Fin 2)) (t' i.castSucc) (t' i.succ) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact 0
    · have h1 : t' j.castSucc.castSucc = t j.castSucc := Fin.snoc_castSucc ..
      have h2 : t' j.castSucc.succ = t j.succ := by
        rw [Fin.succ_castSucc]
        exact Fin.snoc_castSucc ..
      exact (show (aKq (EuclideanSpace ℝ (Fin 2))
        (t' j.castSucc.castSucc) (t' j.castSucc.succ) : Type _) =
        (aKq (Qa ℝ (Fin 2)) (t j.castSucc) (t j.succ) : Type _)
        from by rw [h1, h2]).mpr (w j)
  have hhead (i : Fin m) (s : ℝ) : w' i.castSucc s = w i s := by
    simp only [w', Fin.lastCases_castSucc]
    exact zbu (Fin.snoc_castSucc ..)
      (by rw [Fin.succ_castSucc]; exact Fin.snoc_castSucc ..) _ (w i) s
  have hlast : (w' (Fin.last m) : ℝ → Qa ℝ (Fin 2))
      =ᵐ[volume.restrict (Icc c (Real.sqrt u))] 0 := by
    have hz := Lp.coeFn_zero (Qa ℝ (Fin 2)) 2
      (volume.restrict (Icc (t' (Fin.last m).castSucc) (t' (Fin.last m).succ)))
    have ara : w' (Fin.last m) = 0 := by simp only [w', Fin.lastCases_last]
    rw [← ara] at hz
    simpa only [t', Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, htend, c] using hz
  have aG9 (i : Fin (m + 1)) : MapsTo δ (Icc (t' i.castSucc) (t' i.succ))
      (chartAt (Qa ℝ (Fin 2)) (x' i)).source := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro s hs
      simp only [t', Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, htend] at hs
      simpa only [x', Fin.snoc_last, gJg s hs.1] using mem_chart_source _ q
    · intro s hs
      simp only [t', Fin.succ_castSucc, Fin.snoc_castSucc] at hs
      have hj := hsrc j hs
      simpa only [x', Fin.snoc_castSucc, gJf s (hs.2.trans (hright j))] using hj
  have zbw (i : Fin (m + 1)) (s : ℝ) (hs : s ∈ Icc (t' i.castSucc) (t' i.succ)) :
      extChartAt (𝓡 2) (x' i) (δ s) = extChartAt (𝓡 2) (x' i) (δ (t' i.castSucc)) +
        ∫ r in t' i.castSucc..s, w' i r := by
    revert s hs
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro s hs
      simp only [t', Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, htend] at hs ⊢
      have hz : (∫ r in c..s, w' (Fin.last m) r) = 0 := by
        calc
          _ = ∫ r in c..s, (0 : Qa ℝ (Fin 2)) := by
            apply intervalIntegral.integral_congr_ae_restrict
            rw [uIoc_of_le hs.1]
            exact ae_mono (Measure.restrict_mono
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) le_rfl) hlast
          _ = 0 := by simp
      change _ = _ + ∫ r in c..s, w' (Fin.last m) r
      rw [hz, add_zero, gJg s hs.1, gJg c le_rfl]
    · intro s hs
      simp only [t', Fin.succ_castSucc, Fin.snoc_castSucc] at hs ⊢
      simpa only [x', Fin.snoc_castSucc, hhead, gJf s (hs.2.trans (hright j)),
        gJf (t j.castSucc) (hleft j)] using anz j s hs
  have h := K.mlX (hτ.trans_le hu) t' ht'
    (by simpa only [t', Fin.snoc_apply_zero] using ht0)
    (by simp only [t', Fin.snoc_last]) δ hδ.continuousOn x' aG9 w' zbw
  have hδ0 : δ 0 = γ 0 := gJf 0 (Real.sqrt_nonneg τ)
  have zbx : δ (Real.sqrt u) = γ (Real.sqrt τ) := gJg _ (Real.sqrt_le_sqrt hu)
  rw [hδ0, zbx, Fin.sum_univ_castSucc] at h
  have aOh : (∫ s in c..Real.sqrt u,
      a4H K.flow 0 q (s, δ s)
        (w' (Fin.last m) s) (w' (Fin.last m) s)) = 0 := by
    calc
      _ = ∫ s in c..Real.sqrt u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le (Real.sqrt_le_sqrt hu)]
        filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hlast]
          with s hs
        simp only [hs, Pi.zero_apply, map_zero]
      _ = 0 := by simp
  have htail : (∫ s in c..Real.sqrt u,
      2 * s ^ 2 * (K.flow.connection (0 - s ^ 2)).aF (δ s)) =
      ∫ r in τ..u, Real.sqrt r * (K.flow.connection (0 - r)).aF q := by
    rw [← K.zbv q hτ.le hu]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (Real.sqrt_le_sqrt hu)]
    intro s hs
    dsimp only
    rw [gJg s hs.1]
  simp only [t', x', Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last,
    Fin.snoc_last, htend, hhead] at h
  have aiE (i : Fin m) :
      (∫ s in t i.castSucc..t i.succ,
        a4H K.flow 0 (x i) (s, δ s) (w i s) (w i s)) +
        (∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (K.flow.connection (0 - s ^ 2)).aF (δ s)) =
      (∫ s in t i.castSucc..t i.succ,
        a4H K.flow 0 (x i) (s, γ s) (w i s) (w i s)) +
        (∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (K.flow.connection (0 - s ^ 2)).aF (γ s)) := by
    congr 1 <;> apply intervalIntegral.integral_congr <;>
      rw [uIcc_of_le (ht (Fin.castSucc_le_succ i))] <;>
      intro s hs <;> dsimp only <;> rw [gJf s (hs.2.trans (hright i))]
  dsimp only [c] at aOh htail
  simpa only [aiE, aOh, htail, zero_add, q, c] using h
end Metric
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
  [Qe M] [Qj M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qg M]
theorem y9Z (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ) :
    ∃ q : M, aat K.flow 0 p q τ = K.aZ9 p τ ∧
      ∀ u : ℝ, τ ≤ u → K.aZ9 p u ≤
        fqf (fun r => (K.flow.connection (0 - r)).aF q)
          τ (K.aZ9 p τ) u := by
  let : Qp M := byY (K.flow.metric 0)
  obtain ⟨γ, m, t, x, Q, w, hγ, hγ0, ht, ht0, htend, hQ, anz, hbound⟩ :=
    K.qgF p hτ
  have hsrc (i : Fin m) : MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin 2)) (x i)).source :=
    fun s hs => (hQ i).2.2 (interior_subset ((hQ i).2.1 (mem_image_of_mem γ hs)))
  have hmin := K.mlX hτ t ht ht0 htend
    γ hγ.continuousOn x hsrc w anz
  have hq : aat K.flow 0 p (γ (Real.sqrt τ)) τ =
      K.aZ9 p τ := by
    apply le_antisymm _ (K.ees p _ τ)
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * Real.sqrt τ by positivity)).mp
    simpa only [hγ0] using hmin.trans hbound
  refine ⟨γ (Real.sqrt τ), hq, ?_⟩
  intro u hu
  have hu' : 0 < u := hτ.trans_le hu
  have hupos : 0 < 2 * Real.sqrt u := by positivity
  apply (le_div_iff₀ hupos).mpr
  have hext := K.qg4 hτ hu t ht ht0 htend
    γ hγ x hsrc w anz
  have hinf := mul_le_mul_of_nonneg_left
    (K.ees p (γ (Real.sqrt τ)) u) hupos.le
  have hle := hinf.trans (by simpa only [hγ0] using hext)
  simpa only [fqf, mul_comm] using
    hle.trans (_root_.add_le_add hbound le_rfl)
end PoincareMT.oz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
theorem x8B : jzz.{u} := by
  refine { aNP := ?_, pUn := x8r }
  intro _G38 G54 _G55 M _ _ _ _ _ _ _ _ _ N D _ F hF W hconn bUb _ _ _
  exact pUC G54 (hF ▸ W) hconn bUb
    (fun H _ => D.certificate.cRf (Set.Icc 0 H) isCompact_Icc)
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale a : ℝ} {U : Set C.carrier}
theorem jTK
    (e : rJ F C origin scale (Icc a 0) U)
    (hU : IsOpen U) (ha : a < 0) (h : ℝ) (hh : 0 < h) :
    let t := origin + a / scale
    let V := e.forward a ⟨le_rfl, ha.le⟩ '' U
    ∃ hmem : MapsTo (fun s : ℝ => a + scale * s * h ^ 2)
        (Icc 0 ((origin - t) / h ^ 2)) (Icc a 0),
      ∃ f : rJ F (F.slice t) t (h⁻¹ ^ 2)
          (Icc 0 ((origin - t) / h ^ 2)) V,
        (∀ hs x, x ∈ V → HEq (f.forward 0 hs x) x) ∧
        ∀ s hs x, x ∈ U →
          (⟨t + s / (h⁻¹ ^ 2), f.forward s hs (e.forward a ⟨le_rfl, ha.le⟩ x)⟩ :
            Σ t, (F.slice t).carrier) =
          ⟨origin + (a + scale * s * h ^ 2) / scale,
            e.forward (a + scale * s * h ^ 2) (hmem hs) x⟩ := by
  let t := origin + a / scale
  let V := e.forward a ⟨le_rfl, ha.le⟩ '' U
  let J := Icc 0 ((origin - t) / h ^ 2)
  let phi : ℝ → ℝ := fun s => a + scale * s * h ^ 2
  have hsq : 0 < h ^ 2 := sq_pos_of_pos hh
  have hmem : MapsTo phi J (Icc a 0) := by
    intro s hs
    have hmax : s * h ^ 2 ≤ origin - t := (le_div_iff₀ hsq).mp hs.2
    have j4 := mul_le_mul_of_nonneg_left hmax e.iO.le
    have lZ4 : scale * (origin - t) = -a := by
      dsimp only [t]
      field_simp [e.iO.ne']
      ring
    rw [lZ4] at j4
    constructor
    · dsimp only [phi]
      nlinarith only [mul_nonneg e.iO.le (mul_nonneg hs.1 hsq.le)]
    · dsimp only [phi]
      nlinarith only [j4]
  have hmono : StrictMonoOn phi J := by
    intro s _ r _ hsr
    dsimp only [phi]
    nlinarith only [mul_lt_mul_of_pos_right hsr (mul_pos e.iO hsq)]
  have lB (s : ℝ) (_hs : s ∈ J) :
      t + s / (h⁻¹ ^ 2) = origin + phi s / scale := by
    dsimp only [t, phi]
    rw [dTP]
    field_simp [e.iO.ne']
    ring
  let chart := rH.aWD e hU a ⟨le_rfl, ha.le⟩
  have lZ5 : 0 < h⁻¹ ^ 2 := pow_pos (inv_pos.mpr hh) 2
  let shifted := Proofs.je.bm9 e lZ5 ordConnected_Icc
    phi hmem hmono lB
  have hsource : V ⊆ chart.symm.source := Subset.rfl
  have hmaps : MapsTo chart.symm V U := fun _ hx => chart.symm.map_source (hsource hx)
  let f := Proofs.je.eU0 shifted chart.symm V hsource hmaps
  refine ⟨hmem, f, ?_, ?_⟩
  · intro hs x hx
    have he := Proofs.je.bo7 e lZ5
      ordConnected_Icc phi hmem hmono lB 0 hs (chart.symm x)
    change HEq (f.forward 0 hs x) (e.forward (phi 0) (hmem hs) (chart.symm x)) at he
    have jw : phi 0 = a := by simp only [phi, mul_zero, zero_mul, add_zero]
    have hpoint (s : ℝ) (hs : s ∈ Icc a 0) (hsa : s = a) :
        HEq (e.forward s hs (chart.symm x)) x := by
      subst s
      exact heq_of_eq (chart.right_inv hx)
    exact he.trans (hpoint _ _ jw)
  · intro s hs x hx
    have he := Proofs.je.bo7 e lZ5
      ordConnected_Icc phi hmem hmono lB s hs (chart.symm (e.forward a ⟨le_rfl, ha.le⟩ x))
    change HEq (f.forward s hs (e.forward a ⟨le_rfl, ha.le⟩ x))
      (e.forward (phi s) (hmem hs) (chart.symm (chart x))) at he
    exact Sigma.ext (lB s hs)
      (he.trans (heq_of_eq (congrArg (e.forward (phi s) (hmem hs)) (chart.left_inv hx))))
theorem xA6
    (e : rJ F C origin scale (Icc a 0) U)
    (hU : IsOpen U) (ha : a < 0) (h : ℝ) (hh : 0 < h)
    (x : C.carrier) (hx : x ∈ U) {K : ℝ}
    (hscalar : ∀ s (hs : s ∈ Icc a 0),
      (F.connection (origin + s / scale)).aF (e.forward s hs x) ≤ K) :
    let t := origin + a / scale
    let V := e.forward a ⟨le_rfl, ha.le⟩ '' U
    ∃ f : rJ F (F.slice t) t (h⁻¹ ^ 2)
        (Icc 0 ((origin - t) / h ^ 2)) V,
      (∀ hs y, y ∈ V → HEq (f.forward 0 hs y) y) ∧
      ∀ s hs, (F.connection (t + s / (h⁻¹ ^ 2))).aF
        (f.forward s hs (e.forward a ⟨le_rfl, ha.le⟩ x)) ≤ K := by
  obtain ⟨hmem, f, based, point⟩ := jTK e hU ha h hh
  refine ⟨f, based, ?_⟩
  intro s hs
  have yA := congrArg
    (fun z : Σ t, (F.slice t).carrier => (F.connection z.1).aF z.2)
    (point s hs x hx)
  exact yA.trans_le (hscalar (a + scale * s * h ^ 2) (hmem hs))
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
open M36 rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem lZK
    (B : abl) (q : aZ) (s : ℝ) (p : E)
    (L : V →L[ℝ] V →L[ℝ] ℝ)
    (hL : ∀ v w, L v w = B (aw9 q s p) v w) (v w : E) :
    amj B q s p v w =
      B (aw9 q s p)
        (mfderiv (𝓡 3) IC (aw9 q s) p v)
        (mfderiv (𝓡 3) IC (aw9 q s) p w) := by
  let D : E →L[ℝ] V := mfderiv (𝓡 3) IC (aw9 q s) p
  have hcoeff : amj B q s p = L.bilinearComp D D := by
    apply cg4
    intro i j
    rw [amj, bMn]
    have jU : aqK p + (0, s) =
        (aDs p, ahr p + s) := by
      apply Prod.ext
      · exact add_zero _
      · rfl
    rw [jU]
    change vh B (chartAt (EuclideanSpace ℝ (Fin 2)) q)
      (aDs p, ahr p + s) i j =
        L (D (EuclideanSpace.basisFun (Fin 3) ℝ i)) (D (EuclideanSpace.basisFun (Fin 3) ℝ j))
    rw [hL]
    have hd (k : Fin 3) : D (EuclideanSpace.basisFun (Fin 3) ℝ k) =
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm
          (aDs p)
          (aDs (EuclideanSpace.basisFun (Fin 3) ℝ k)),
          ahr (EuclideanSpace.basisFun (Fin 3) ℝ k)) :=
      cJh q s p _
    rw [hd i, hd j]
    have hP (k : Fin 3) : aDs (EuclideanSpace.basisFun (Fin 3) ℝ k) =
        (oK k).1 := congrArg Prod.fst (b1T k)
    simp only [vh, bXy, hP]
    rfl
  rw [hcoeff]
  exact hL (D v) (D w)
theorem xCs
    {epsilon u : ℝ} (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 2)
    (hu : u ∈ Icc (-1 : ℝ) 0) {B : abl}
    (lZ : acF epsilon u B)
    (q : aZ) (s : ℝ) (p : E)
    (hp : ahr p + s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (aPC : ‖aDs p‖ ≤ 1)
    (L : V →L[ℝ] V →L[ℝ] ℝ)
    (hL : ∀ v w, L v w = B (aw9 q s p) v w) (v : E) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ amj B q s p v v ∧
      amj B q s p v v ≤ 6 * ‖v‖ ^ 2 := by
  have baO := xGW hepsilon cQ
    (hu.2.trans_lt (by norm_num)) lZ (aw9 q s p) hp L hL
    (mfderiv (𝓡 3) IC (aw9 q s) p v)
  rw [xAC,
    ← lZK B q s p L hL v v] at baO
  have oq := xAA hu aPC v
  constructor <;> linarith only [baO.1, baO.2, oq.1, oq.2]
end PoincareMT.je
end
section
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xGc (P : kD.{u})
    {tau R K rho a b : ℝ} (kB : 0 < tau) (hK : 0 < K)
    (jD : 0 < rho) (atx : 2 * rho < R) (ha : 0 < a) (hb : 0 ≤ b)
    (Z : ℕ → ℝ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {M : Type u} [Qb M] [Qc E M]
      [Qd (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M],
      ∀ (F : bY 3 M (Icc (-tau) 0))
        (dQ : Qh (𝓡 3) (𝓡 3) E M ∞),
      dQ.source = Metric.ball 0 R →
      (∀ s ∈ Icc (-tau) 0, ∀ y ∈ dQ '' Metric.ball 0 R,
        (F.connection s).iQ y ≤ K) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * rho), ∀ v,
        a * ‖v‖ ^ 2 ≤ (F.metric 0).c7 dQ x v v ∧
          (F.metric 0).c7 dQ x v v ≤ b * ‖v‖ ^ 2) →
      ∀ x ∈ Metric.closedBall (0 : E) rho,
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j ((F.metric 0).c7 dQ) x‖ ≤ Z j) →
      ∀ s ∈ Icc (-(tau / 2)) 0, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j ((F.metric s).c7 dQ) x‖ ≤ B := by
  classical
  let lower := a * Real.exp (-54 * K * tau)
  let upper := b * Real.exp (54 * K * tau)
  have jG : 0 < lower := mul_pos ha (Real.exp_pos _)
  have j4 : 0 ≤ upper := mul_nonneg hb (Real.exp_pos _).le
  have hsub : Icc (-(tau / 2)) 0 ⊆ Icc (-tau) 0 := by
    intro s hs
    exact ⟨by linarith only [hs.1, kB], hs.2⟩
  have htwo : Metric.closedBall (0 : E) rho ⊆ Metric.closedBall 0 (2 * rho) :=
    Metric.closedBall_subset_closedBall (by linarith only [jD])
  have o9 : Metric.closedBall (0 : E) rho ⊆ Metric.ball 0 (3 * rho / 2) :=
    Metric.closedBall_subset_ball (by linarith only [jD])
  choose lZU lZV acn using
    fun j => pJG P (b := b) kB hK jD atx ha j
  induction m with
  | zero =>
    refine ⟨upper, j4, ?_⟩
    intro M _ _ _ _ _ F dQ hsource z8 yP x hx _hjets s hs j hj
    have hj0 : j = 0 := by omega
    subst j
    rw [norm_iteratedFDeriv_zero]
    apply atf.cyO _ j4
    · exact fun v w => (F.metric s).symm _ _ _
    · intro v
      have hnn : 0 ≤ (F.metric s).c7 dQ x v v := by
        let w := mfderiv (𝓡 3) (𝓡 3) dQ x v
        change 0 ≤ (F.metric s).inner (dQ x) w w
        by_cases hw : w = 0
        · simp only [hw, map_zero, le_refl]
        · exact ((F.metric s).pos _ _ hw).le
      rw [abs_of_nonneg hnn]
      exact (fXT kB hK.le atx F dQ z8
        yP (hsub hs) (htwo hx) v).2
  | succ q ih =>
    obtain ⟨B, hB, nW⟩ := ih
    let A := max B 1
    have hA : 1 ≤ A := le_max_right _ _
    obtain ⟨L, hL, aoC⟩ := aaI.c0V
      3 q lZU lZV jG j4 A hA
    let D := max (Z (q + 1)) 1
    have hD : 1 ≤ D := le_max_right _ _
    let fmW := D * Real.exp (L * tau)
    refine ⟨max B fmW, hB.trans (le_max_left _ _), ?_⟩
    intro M _ _ _ _ _ F dQ hsource z8 yP x hx qO s hs j hj
    have hsmooth : Ql (𝓡 3) (𝓡 3) ∞ dQ (Metric.ball 0 R) := by
      simpa only [hsource] using dQ.contMDiffOn
    have dDx : ∀ y ∈ Metric.ball 0 R,
        (mfderiv (𝓡 3) (𝓡 3) dQ y).IsInvertible := by
      intro y hy
      exact ⟨(dQ.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (hsource.symm ▸ hy)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
    have pK8 := nW F dQ hsource z8 yP x hx
      (fun d hd => qO d (hd.trans (Nat.le_succ q)))
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · apply le_trans _ (le_max_right B fmW)
      let f := fun t => iteratedFDeriv ℝ (q + 1) ((F.metric t).c7 dQ) x
      have hxR : x ∈ Metric.ball 0 R := Metric.closedBall_subset_ball atx (htwo hx)
      have hf : Qm ℝ 1 f (Icc (-tau) 0) :=
        (rH.fUW (by linarith only [kB] : -tau < 0)
          F Metric.isOpen_ball hsmooth (q + 1) hxR).of_le (by simp)
      have oC : ‖f 0‖ ≤ D := (qO (q + 1) le_rfl).trans (le_max_left _ _)
      apply lWR kB hL hD f hf oC ?_ s hs
      intro t ht
      let G := rH.flz (by linarith only [kB] : -tau < 0) F
      have beh : t ∈ Icc (-(tau / 2)) 0 := Ioo_subset_Icc_self ht
      have htG : t ∈ Ioo (-tau) 0 := ⟨by linarith only [ht.1, kB], ht.2⟩
      exact aoC G isOpen_Ioo Metric.isOpen_ball hsmooth dDx htG hxR
        (fun v => (fXT kB hK.le atx F dQ z8
          yP (hsub beh) (htwo hx) v).1)
        (fun v => (fXT kB hK.le atx F dQ z8
          yP (hsub beh) (htwo hx) v).2)
        (fun d _ => acn d F dQ hsource z8 yP t beh x (o9 hx))
        (fun d hd hdq => (pK8 t beh d hdq).trans
          ((le_max_left B 1).trans
            (by simpa only [pow_one] using pow_le_pow_right₀ hA hd)))
    · exact (pK8 s hs j (by omega)).trans (le_max_left _ _)
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
variable {F : kW.{u}} {C B : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem eUY
    (e : rJ F C origin scale I U)
    {eUZ dqB : ℝ} {J : Set ℝ}
    (jg : 0 < dqB) (hJ : J.OrdConnected) (phi : ℝ → ℝ)
    (hmem : MapsTo phi J I) (hmono : StrictMonoOn phi J)
    (lB : ∀ s ∈ J, eUZ + s / dqB = origin + phi s / scale)
    (s : ℝ) (hs : s ∈ J) (x : C.carrier) (v w : Qf (𝓡 3) x) :
    (bm9 e jg hJ phi hmem hmono lB).abL s hs x v w =
      (dqB / scale) * e.abL (phi s) (hmem hs) x v w := by
  have bDo :
      (⟨eUZ + s / dqB,
        (bm9 e jg hJ phi hmem hmono lB).forward s hs⟩ :
          (t : ℝ) × (C.carrier → (F.slice t).carrier)) =
        ⟨origin + phi s / scale, e.forward (phi s) (hmem hs)⟩ := by
    apply Sigma.ext (lB s hs)
    apply Function.hfunext rfl
    intro y y' hyy
    cases hyy
    exact bo7 e jg hJ phi hmem hmono lB s hs y
  have hm := congrArg (fun p : (t : ℝ) × (C.carrier → (F.slice t).carrier) =>
    (F.metric p.1).inner (p.2 x)
      (mfderiv (𝓡 3) (𝓡 3) p.2 x v) (mfderiv (𝓡 3) (𝓡 3) p.2 x w)) bDo
  unfold rJ.abL
  rw [hm]
  field_simp [e.iO.ne']
theorem lXP
    (e : rJ F C origin scale I U)
    {eUZ dqB : ℝ} {J : Set ℝ}
    (jg : 0 < dqB) (hJ : J.OrdConnected) (phi : ℝ → ℝ)
    (hmem : MapsTo phi J I) (hmono : StrictMonoOn phi J)
    (lB : ∀ s ∈ J, eUZ + s / dqB = origin + phi s / scale)
    (coordinate : e8 → C.carrier)
    (s : ℝ) (hs : s ∈ J) (z : e8) (v w : aiK z) :
    azP (bm9 e jg hJ phi hmem hmono lB)
        coordinate s z v w =
      (dqB / scale) * azP e coordinate (phi s) z v w := by
  simp only [azP, dif_pos hs, dif_pos (hmem hs)]
  exact eUY e jg hJ phi hmem hmono lB s hs _ _ _
theorem pHX
    (e : rJ F C origin scale I U)
    (D : Qh (𝓡 3) (𝓡 3) B.carrier C.carrier ∞)
    (V : Set B.carrier) (hV : V ⊆ D.source) (hmaps : MapsTo D V U)
    (hU : IsOpen U) (s : ℝ) (hs : s ∈ I) {x : B.carrier} (hx : x ∈ V)
    (v w : Qf (𝓡 3) x) :
    (eU0 e D V hV hmaps).abL s hs x v w =
      e.abL s hs (D x) (mfderiv (𝓡 3) (𝓡 3) D x v)
        (mfderiv (𝓡 3) (𝓡 3) D x w) := by
  have hD := (D.contMDiffOn.contMDiffAt
    (D.open_source.mem_nhds (hV hx))).mdifferentiableAt (by simp)
  have hE := ((e.aa6 s hs).contMDiffAt
    (hU.mem_nhds (hmaps hx))).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp x hE hD
  change scale * (F.metric _).inner (e.forward s hs (D x))
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ D) x v)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ D) x w) = _
  rw [hchain]
  rfl
theorem pHY
    (e : rJ F C origin scale I U)
    (D : Qh (𝓡 3) (𝓡 3) C.carrier B.carrier ∞)
    (V : Set B.carrier) (hV : V ⊆ D.target) (hmaps : MapsTo D.symm V U)
    (hU : IsOpen U) (s : ℝ) (hs : s ∈ I) {x : C.carrier}
    (hx : x ∈ D.source) (hxV : D x ∈ V) (v w : Qf (𝓡 3) x) :
    (eU0 e D.symm V hV hmaps).abL s hs (D x)
        (mfderiv (𝓡 3) (𝓡 3) D x v) (mfderiv (𝓡 3) (𝓡 3) D x w) =
      e.abL s hs x v w := by
  have he : D.toOpenPartialHomeomorph.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨D.mdifferentiableOn (by simp), D.symm.mdifferentiableOn (by simp)⟩
  have hd : (mfderiv (𝓡 3) (𝓡 3) D.symm (D x)).comp
      (mfderiv (𝓡 3) (𝓡 3) D x) =
        ContinuousLinearMap.id ℝ (Qf (𝓡 3) x) := he.symm_comp_deriv hx
  have hv : mfderiv (𝓡 3) (𝓡 3) D.symm (D x)
      (mfderiv (𝓡 3) (𝓡 3) D x v) = v := congrArg (fun A => A v) hd
  have hw : mfderiv (𝓡 3) (𝓡 3) D.symm (D x)
      (mfderiv (𝓡 3) (𝓡 3) D x w) = w := congrArg (fun A => A w) hd
  have hm := pHX e D.symm V hV hmaps hU s hs hxV
    (mfderiv (𝓡 3) (𝓡 3) D x v) (mfderiv (𝓡 3) (𝓡 3) D x w)
  rw [hv, hw] at hm
  have hleft : D.symm.toPartialEquiv (D.toPartialEquiv x) = x := D.left_inv hx
  exact hm.trans (congrArg (fun y : C.carrier => e.abL s hs y v w) hleft)
end PoincareMT.Proofs.je
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
variable {C : l5.{u}}
noncomputable def cJW (U : TopologicalSpace.Opens C.carrier) :
    l5.{u} where
  carrier := U
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
noncomputable def jTR (U : TopologicalSpace.Opens C.carrier) (q : U) :
    Qh (𝓡 3) (𝓡 3) (cJW U).carrier C.carrier ∞ := by
  let inclusion := U.openPartialHomeomorphSubtypeCoe ⟨q⟩
  have hi : Ql (𝓡 3) (𝓡 3) ∞ inclusion.symm inclusion.target := by
    intro p hp
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U inclusion.symm inclusion.target p).mp
    apply contMDiffWithinAt_id.congr_of_mem _ hp
    intro x hx
    exact inclusion.right_inv hx
  exact {
    toPartialEquiv := inclusion.toPartialEquiv
    open_source := inclusion.open_source
    open_target := inclusion.open_target
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := hi }
variable {F : kW.{u}} {origin scale : ℝ} {I : Set ℝ}
noncomputable def jTQ (U : TopologicalSpace.Opens C.carrier) (q : U)
    (e : rJ F C origin scale I U) :
    rJ F (cJW U) origin scale I univ :=
  eU0 e (jTR U q) univ (Subset.refl _)
    (fun x _hx => x.property)
theorem lXZ (U : TopologicalSpace.Opens C.carrier) (q : U)
    (e : rJ F C origin scale I U)
    (s : ℝ) (hs : s ∈ I) (x : U) (v w : Qf (𝓡 3) x) :
    (jTQ U q e).abL s hs x v w =
      scale * (F.metric (origin + s / scale)).inner (e.forward s hs x.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x v)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x w) := rfl
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
variable (L : akC.{u} (acV ⊤))
private local instance : Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance : Qc (Qa ℝ (Fin 3)) L.carrier.carrier :=
  L.carrier.chartedSpace
private local instance : Qd (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
private local instance : Qe L.carrier.carrier := L.carrier.measurableSpace
private local instance : Qj L.carrier.carrier := L.carrier.borelSpace
private local instance : T2Space L.carrier.carrier := L.carrier.t2Space
private local instance : T3Space L.carrier.carrier := L.carrier.t3Space
private local instance : SecondCountableTopology L.carrier.carrier := L.carrier.abd
private local instance : Qg L.carrier.carrier := L.connectedSpace
theorem xQn
    {kappa epsilon : ℝ} (A : cS4 L kappa)
    (N : amh A.certificate.solution 0 epsilon)
    (hcenter : N.center = L.base) :
    ∃ N' : d9 (L.flow.metric 0),
      N'.epsilon = epsilon ∧ N'.center = L.base ∧
      N'.connection = L.flow.connection 0 ∧ N'.scale = 1 ∧
      ∃ K : Set L.rS.carrier, Qk K ∧ N'.carrier ⊆ K ∧
        aiP N'.epsilon (Ioc (-1 : ℝ) 0)
          (fun s => oP (L.flow.metric s) N'.cO) := by
  let S := A.certificate.solution
  have hpair : (⟨S.flow.metric 0, S.flow.connection 0⟩ :
      Σ g : RiemannianMetric 3 L.carrier.carrier, aO g) =
      ⟨L.flow.metric 0, L.flow.connection 0⟩ :=
    Sigma.ext (A.certificate.ahN 0 le_rfl) (A.a9U 0 le_rfl)
  have hscalar := congrArg (fun gd :
      Σ g : RiemannianMetric 3 L.carrier.carrier, aO g =>
      gd.2.aF L.base) hpair
  change (S.flow.connection 0).aF L.base =
    (L.flow.connection 0).aF L.base at hscalar
  rw [L.bC9] at hscalar
  have lNc : (S.flow.connection 0).aF N.center = 1 := by
    rw [hcenter]
    exact hscalar
  let N0 := N.adU.iro (A.certificate.ahN 0 le_rfl)
  obtain ⟨hepsilon, baI, apV⟩ :=
    N.adU.psc (A.certificate.ahN 0 le_rfl)
  have acg : aiP N0.epsilon (Ioc (-1 : ℝ) 0)
      (fun s => oP (L.flow.metric s) N0.cO) := by
    rw [hepsilon, N.aZU]
    apply N.aj0.congr_cylinder
    intro s hs z _ v w
    rw [lNc, div_one, zero_add, one_mul, A.certificate.ahN s hs.2, apV]
  obtain ⟨N', hNe, hNc, hND, hNs, K, hK, hNK, xQo⟩ :=
    xQp L N0
      (baI.trans (N.bhz.trans hcenter)) acg
  exact ⟨N', hNe.trans (hepsilon.trans N.aZU),
    hNc, hND, hNs, K, hK, hNK, xQo⟩
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
private noncomputable local instance aff1 : Qi (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance aff2 : Qn ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance aff3 :
    Qi (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance aff4 :
    Qn ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem xNZ (P : kD.{u})
    {τ R K ρ a0 b0 Z : ℝ} (hτ : 0 < τ) (hK : 0 < K)
    (hρ : 0 < ρ) (hρR : 2 * ρ < R) (ha0 : 0 < a0) (hb0 : 0 ≤ b0)
    (hZ : 1 ≤ Z) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {M : Type u} [Qb M] [Qc E M]
      [Qd (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M],
      ∀ (F : bY 3 M (Icc (-τ) 0))
        (Φ : Qh (𝓡 3) (𝓡 3) E M ∞),
      Φ.source = Metric.ball 0 R →
      (∀ t ∈ Icc (-τ) 0, ∀ y ∈ Φ '' Metric.ball 0 R,
        (F.connection t).iQ y ≤ K) →
      (∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ v : E,
        a0 * ‖v‖ ^ 2 ≤ (F.metric 0).c7 Φ x v v ∧
          (F.metric 0).c7 Φ x v v ≤ b0 * ‖v‖ ^ 2) →
      (∀ x ∈ Metric.closedBall 0 ρ, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j ((F.metric 0).c7 Φ) x‖ ≤ Z) →
      ∀ t ∈ Icc (-(τ / 2)) 0, ∀ x ∈ Metric.closedBall 0 ρ, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j ((F.metric t).c7 Φ) x‖ ≤ B := by
  classical
  let a := a0 * Real.exp (-54 * K * τ)
  let b := b0 * Real.exp (54 * K * τ)
  have ha : 0 < a := mul_pos ha0 (Real.exp_pos _)
  have hb : 0 ≤ b := mul_nonneg hb0 (Real.exp_pos _).le
  have hsub : Icc (-(τ / 2)) 0 ⊆ Icc (-τ) 0 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have htwo : Metric.closedBall (0 : E) ρ ⊆ Metric.closedBall 0 (2 * ρ) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have o9 : Metric.closedBall (0 : E) ρ ⊆ Metric.ball 0 (3 * ρ / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  choose D hD kq using fun j =>
    xN0 (b0 := b0) P hτ hK hρ hρR ha0 j
  induction m with
  | zero =>
    refine ⟨b, hb, ?_⟩
    intro M _ _ _ _ _ F Φ _hsource z8 yP _hjet t ht x hx j hj
    have hj0 : j = 0 := by omega
    subst j
    rw [norm_iteratedFDeriv_zero]
    apply atf.cyO _ hb
    · exact fun v w => (F.metric t).symm _ _ _
    · intro v
      have hnn : 0 ≤ (F.metric t).c7 Φ x v v := by
        let w := mfderiv (𝓡 3) (𝓡 3) Φ x v
        change 0 ≤ (F.metric t).inner (Φ x) w w
        by_cases hw : w = 0
        · simp [hw]
        · exact ((F.metric t).pos _ _ hw).le
      rw [abs_of_nonneg hnn]
      exact (gIB hτ hK.le hρR F Φ z8 yP
        (hsub ht) (htwo hx) v).2
  | succ q ih =>
    obtain ⟨B, hB, nW⟩ := ih
    let A := max B 1
    have hA : 1 ≤ A := le_max_right _ _
    obtain ⟨L, hL, aoC⟩ := aaI.c0V
      3 q D hD ha hb A hA
    let fmW := Z * Real.exp (L * τ)
    refine ⟨max B fmW, hB.trans (le_max_left _ _), ?_⟩
    intro M _ _ _ _ _ F Φ hsource z8 yP nQ t ht x hx j hj
    have hsmooth : Ql (𝓡 3) (𝓡 3) ∞ Φ (Metric.ball 0 R) := by
      simpa only [hsource] using Φ.contMDiffOn
    have hinv (y : E) (hy : y ∈ Metric.ball 0 R) :
        (mfderiv (𝓡 3) (𝓡 3) Φ y).IsInvertible :=
      ⟨(Φ.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (hsource.symm ▸ hy)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
    have bRW := nW F Φ hsource z8 yP
      (fun y hy n hn => nQ y hy n (hn.trans (Nat.le_succ q)))
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · apply le_trans _ (le_max_right B fmW)
      let f := fun s => iteratedFDeriv ℝ (q + 1) ((F.metric s).c7 Φ) x
      have hxR : x ∈ Metric.ball 0 R := Metric.closedBall_subset_ball hρR (htwo hx)
      have hf : Qm ℝ 1 f (Icc (-τ) 0) :=
        (rH.fUW (by linarith : -τ < 0) F
          Metric.isOpen_ball hsmooth (q + 1) hxR).of_le (by simp)
      apply lWR hτ hL hZ f hf
        (nQ x hx (q + 1) le_rfl) ?_ t ht
      intro s hs
      let G := rH.flz (by linarith : -τ < 0) F
      have beh : s ∈ Icc (-(τ / 2)) 0 := Ioo_subset_Icc_self hs
      have hsG : s ∈ Ioo (-τ) 0 := ⟨by linarith [hs.1], hs.2⟩
      exact aoC G isOpen_Ioo Metric.isOpen_ball hsmooth hinv hsG hxR
        (fun v => (gIB hτ hK.le hρR F Φ z8 yP
          (hsub beh) (htwo hx) v).1)
        (fun v => (gIB hτ hK.le hρR F Φ z8 yP
          (hsub beh) (htwo hx) v).2)
        (fun n _ => kq n F Φ hsource z8 yP s beh x (o9 hx))
        (fun n hn hnq => (bRW s beh x hx n hnq).trans
          ((le_max_left B 1).trans (by simpa only [pow_one] using pow_le_pow_right₀ hA hn)))
    · exact (bRW t ht x hx j (by omega)).trans (le_max_left _ _)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Topology ENNReal
namespace PoincareMT.Proofs.je
theorem xll {a T r q C : ℝ}
    (haT : a < T) (hr : 0 < r) (hq : 0 < q) (hqr : q < r) (hC : 1 < C) :
    ∃ s ∈ Ioo (-r ^ 2) 0, a ≤ T + s ∧ -r ^ 2 ≤ s - q ^ 2 ∧
      Real.exp (6 * r⁻¹ ^ 2 * (-s)) ≤ C ^ 2 := by
  let lower := max (a - T) (q ^ 2 - r ^ 2)
  have o8 : q ^ 2 < r ^ 2 := sq_lt_sq₀ hq.le hr.le |>.mpr hqr
  have jG : lower < 0 := max_lt (sub_neg.mpr haT) (sub_neg.mpr o8)
  have cSy : (1 : ℝ) < C ^ 2 := by nlinarith only [hC, sq_nonneg (C - 1)]
  have hE : Continuous (fun s : ℝ => Real.exp (6 * r⁻¹ ^ 2 * (-s))) := by fun_prop
  have cQ : ∀ᶠ s in 𝓝 (0 : ℝ), Real.exp (6 * r⁻¹ ^ 2 * (-s)) < C ^ 2 :=
    hE.continuousAt.eventually (Iio_mem_nhds (by simpa only [neg_zero, mul_zero,
      Real.exp_zero] using cSy))
  have xlm : ∀ᶠ s in 𝓝 (0 : ℝ), lower < s := Ioi_mem_nhds jG
  have ae3 : ∀ᶠ s in 𝓝[<] (0 : ℝ),
      lower < s ∧ s < 0 ∧ Real.exp (6 * r⁻¹ ^ 2 * (-s)) < C ^ 2 := by
    filter_upwards [xlm.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin, cQ.filter_mono nhdsWithin_le_nhds] with s hlo hs hbound
    exact ⟨hlo, hs, hbound⟩
  obtain ⟨s, hlo, hs, hbound⟩ := ae3.exists
  have hstart : a - T < s := (le_max_left _ _).trans_lt hlo
  have htime : q ^ 2 - r ^ 2 < s := (le_max_right _ _).trans_lt hlo
  exact ⟨s, ⟨by linarith only [htime, sq_nonneg q], hs⟩,
    by linarith only [hstart], by linarith only [htime], hbound.le⟩
theorem pEc {kappa r : ℝ} {V : ℝ≥0∞}
    (z9 : ∀ theta ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (kappa * theta ^ 9 * r ^ 3) ≤ V) :
    ENNReal.ofReal (kappa * r ^ 3) ≤ V := by
  have afe : Qs (fun theta : ℝ =>
      ENNReal.ofReal (kappa * theta ^ 9 * r ^ 3)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim : Tendsto (fun theta : ℝ => ENNReal.ofReal (kappa * theta ^ 9 * r ^ 3))
      (𝓝[<] 1) (𝓝 (ENNReal.ofReal (kappa * r ^ 3))) := by
    simpa only [one_pow, mul_one] using
      (afe.continuousAt (x := (1 : ℝ))).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  have mo : ∀ᶠ theta in 𝓝 (1 : ℝ), 0 < theta := Ioi_mem_nhds zero_lt_one
  filter_upwards [mo.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with theta lX a4a
  exact z9 theta ⟨lX, a4a⟩
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem jSL
    (e : rJ F C origin scale I U) (hU : IsOpen U)
    (a : ℝ) (ha : a ∈ I) {r K : ℝ}
    (hrange : ∀ s ∈ Icc (-r ^ 2) 0, a + scale * s ∈ I)
    (V : Set (F.slice (origin + a / scale)).carrier)
    (hV : V ⊆ e.forward a ha '' U)
    (hK : ∀ s (hs : s ∈ I), ∀ x ∈ U,
      (F.connection (origin + s / scale)).iQ (e.forward s hs x) ≤ K) :
    ∃ d : rJ F (F.slice (origin + a / scale))
        (origin + a / scale) 1 (Icc (-r ^ 2) 0) V,
      (∀ h x, x ∈ V → HEq (d.forward 0 h x) x) ∧
      (∀ s hs x, x ∈ V →
        (F.connection ((origin + a / scale) + s / 1)).iQ
          (d.forward s hs x) ≤ K) := by
  let chart := rH.aWD e hU a ha
  let phi : ℝ → ℝ := fun s => a + scale * s
  have hmono : StrictMonoOn phi (Icc (-r ^ 2) 0) := by
    intro s _ t _ hst
    simpa only [phi, add_comm] using
      add_lt_add_left (mul_lt_mul_of_pos_left hst e.iO) a
  have lB (s : ℝ) (_hs : s ∈ Icc (-r ^ 2) 0) :
      (origin + a / scale) + s / 1 = origin + phi s / scale := by
    dsimp only [phi]
    rw [div_one, add_div, mul_div_cancel_left₀ _ e.iO.ne']
    ring
  let shifted := bm9 e (by norm_num : (0 : ℝ) < 1)
    ordConnected_Icc phi hrange hmono lB
  have hsource : V ⊆ chart.symm.source := hV
  have hmaps : MapsTo chart.symm V U := fun _ hx => chart.symm.map_source (hsource hx)
  let d := eU0 shifted chart.symm V hsource hmaps
  refine ⟨d, ?_, ?_⟩
  · intro h x hx
    have he := bo7 e (by norm_num : (0 : ℝ) < 1)
      ordConnected_Icc phi hrange hmono lB 0 h (chart.symm x)
    change HEq (d.forward 0 h x) (e.forward (phi 0) (hrange 0 h) (chart.symm x)) at he
    have jw : phi 0 = a := by simp only [phi, mul_zero, add_zero]
    have yP : HEq (e.forward (phi 0) (hrange 0 h) (chart.symm x)) x := by
      have hpoint (s : ℝ) (hs : s ∈ I) (hsa : s = a) :
          HEq (e.forward s hs (chart.symm x)) x := by
        subst s
        exact heq_of_eq (chart.right_inv (hV hx))
      exact hpoint _ _ jw
    exact he.trans yP
  · intro s hs x hx
    exact jUa e (by norm_num : (0 : ℝ) < 1)
      ordConnected_Icc phi hrange hmono lB hK s hs (chart.symm x) (hmaps hx)
end PoincareMT.Proofs.je
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem jS8
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} (U : TopologicalSpace.Opens C.carrier)
    (e : rJ F C origin scale I U) (s : ℝ) (hs : s ∈ I) (q : U) :
    ∃ chart : Qh (𝓡 3) (𝓡 3) U (F.slice (origin + s / scale)).carrier ∞,
      chart.source = univ ∧ ∀ y : U, chart y = e.forward s hs y.val := by
  let inclusion := U.openPartialHomeomorphSubtypeCoe ⟨q⟩
  have hi : Ql (𝓡 3) (𝓡 3) ∞ inclusion.symm inclusion.target := by
    intro p hp
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U inclusion.symm inclusion.target p).mp
    apply contMDiffWithinAt_id.congr_of_mem _ hp
    intro x hx
    exact inclusion.right_inv hx
  let xLM : Qh (𝓡 3) (𝓡 3) U C.carrier ∞ := {
    toPartialEquiv := inclusion.toPartialEquiv
    open_source := inclusion.open_source
    open_target := inclusion.open_target
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := hi }
  let chart := xLM.trans (rH.aWD e U.isOpen s hs)
  refine ⟨chart, ?_, fun _ => rfl⟩
  ext y
  change (y ∈ (univ : Set U) ∧ y.val ∈ U) ↔ y ∈ (univ : Set U)
  simp only [mem_univ, y.property, and_self]
theorem jU2
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} (U : TopologicalSpace.Opens C.carrier)
    [CompactSpace U]
    (e : rJ F C origin scale I U) (s : ℝ) (hs : s ∈ I)
    (g : RiemannianMetric 3 U)
    (d7 : ∀ y : U, ∀ v w : Qf (𝓡 3) y,
      g.inner y v w = (F.metric (origin + s / scale)).inner (e.forward s hs y.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w))
    (q : U) {R V : ℝ} (hR : 0 < R)
    (z9 : ENNReal.ofReal V ≤ m7 (F.metric (origin + s / scale))
      ((F.metric (origin + s / scale)).ball (e.forward s hs q.val) (R / 2))) :
    ENNReal.ofReal (V / 8) ≤ m7 g (g.ball q R) := by
  obtain ⟨chart, hsource, lC⟩ := jS8 U e s hs q
  have hmap : (chart : U → (F.slice (origin + s / scale)).carrier) =
      fun y : U => e.forward s hs y.val := funext lC
  have aKe (y : U) (v : Qf (𝓡 3) y) : 0 ≤ g.inner y v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos y v hv).le
  have hpull (y : U) (v w : Qf (𝓡 3) y) :
      g.inner y v w = (F.metric (origin + s / scale)).inner (chart y)
        (mfderiv (𝓡 3) (𝓡 3) chart y v) (mfderiv (𝓡 3) (𝓡 3) chart y w) := by
    have heq := congrArg (fun f : U → (F.slice (origin + s / scale)).carrier =>
      (F.metric (origin + s / scale)).inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w)) hmap
    exact (d7 y v w).trans heq.symm
  have jG : ∀ y ∈ chart.source, ∀ v : Qf (𝓡 3) y,
      g.inner y v v ≤ 4 * (F.metric (origin + s / scale)).inner (chart y)
        (mfderiv (𝓡 3) (𝓡 3) chart y v) (mfderiv (𝓡 3) (𝓡 3) chart y v) := by
    intro y _hy v
    rw [← hpull]
    nlinarith [aKe y v]
  have j4 : ∀ y ∈ chart.source, ∀ v : Qf (𝓡 3) y,
      (F.metric (origin + s / scale)).inner (chart y)
        (mfderiv (𝓡 3) (𝓡 3) chart y v) (mfderiv (𝓡 3) (𝓡 3) chart y v) ≤
          4 * g.inner y v v := by
    intro y _hy v
    rw [← hpull]
    nlinarith [aKe y v]
  have acM := pM1 g (F.metric (origin + s / scale))
    chart jG j4 q hR isClosed_closure.isCompact
      (by rw [hsource]; exact subset_univ _)
  rw [lC] at acM
  have hbound := z9.trans acM
  calc
    ENNReal.ofReal (V / 8) = ENNReal.ofReal (1 / 8 : ℝ) * ENNReal.ofReal V := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (1 / 8 : ℝ) * (8 * m7 g (g.ball q R)) :=
      mul_le_mul_right hbound _
    _ = m7 g (g.ball q R) := by
      rw [← mul_assoc]
      have hcancel : ENNReal.ofReal (1 / 8 : ℝ) * 8 = 1 := by
        rw [← show ENNReal.ofReal (8 : ℝ) = (8 : ℝ≥0∞) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
        norm_num
      rw [hcancel, one_mul]
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem jS7
    {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, Qc E (M k)]
    [∀ k, Qd (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)]
    {X : Type v} [Qb X] [Qc E X]
    [Qd (𝓡 3) ∞ X] [T2Space X]
    {g : ∀ k, RiemannianMetric 3 (M k)} (D : ∀ k, aO (g k))
    {h : RiemannianMetric 3 X} (D0 : aO h)
    (f : ∀ k, Qh (𝓡 3) (𝓡 3) E (M k) ∞)
    (f0 : Qh (𝓡 3) (𝓡 3) E X ∞)
    {K : Set E} (hK : Qk K) (hK0 : K ⊆ f0.source)
    (hsource : ∀ᶠ k in atTop, K ⊆ (f k).source)
    (nQ : ∀ j ≤ 2, Qr
      (fun k => iteratedFDeriv ℝ j ((g k).c7 (f k)))
      (iteratedFDeriv ℝ j (h.c7 f0)) atTop K)
    {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ k in atTop, ∀ x ∈ K,
      |(D k).aF (f k x) - D0.aF (f0 x)| < eta := by
  have hB0 : Qm ℝ ∞ (h.c7 f0) f0.source := by
    intro x hx
    exact (h.aii
      (f0.contMDiffOn_toFun.contMDiffAt (f0.open_source.mem_nhds hx))).contDiffWithinAt
  have hinv : ∀ x ∈ f0.source, (h.c7 f0 x).IsInvertible := by
    intro x hx
    have hlocal := f0.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hx
    exact h.aVi
      (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective
  filter_upwards [hsource,
    lV6 f0.open_source hK hK0 hB0 hinv
      nQ jh] with k hk hs x hx
  have yA := hs x hx
  rw [gHj (D k) (f k) (hk hx),
    gHj D0 f0 (hK0 hx)] at yA
  exact yA
end PoincareMT.je
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private theorem xpH
    {B B0 : Bilin} {b : ℝ} (yJ : ‖B - B0‖ ≤ b / 2)
    (nW : ∀ w : E, b * ‖w‖ ^ 2 ≤ B0 w w) (w : E) :
    B0 w w ≤ 2 * B w w := by
  have zL : |B w w - B0 w w| ≤ (b / 2) * ‖w‖ ^ 2 := by
    calc
      _ = ‖(B - B0) w w‖ := by simp only [sub_apply, Real.norm_eq_abs]
      _ ≤ ‖(B - B0) w‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B - B0‖ * ‖w‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ((b / 2) * ‖w‖) * ‖w‖ := by gcongr
      _ = _ := by ring
  nlinarith [nW w, neg_le_of_abs_le zL]
private theorem xpI
    {M : Type u} [Qb M] [Qc E M] [Qd (𝓡 3) ∞ M]
    {X : Type v} [Qb X] [Qc E X] [Qd (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 X)
    (phi : Qh (𝓡 3) (𝓡 3) X M ∞)
    (c : Qh (𝓡 3) (𝓡 3) X E ∞)
    {x : X} (hx : x ∈ c.source) (eMW : x ∈ phi.source)
    (hcoeff : ∀ w : E, h.c7 c.symm (c x) w w ≤
      2 * g.c7 (phi ∘ c.symm) (c x) w w)
    (v : Qf (𝓡 3) x) :
    h.inner x v v ≤ 2 * g.inner (phi x)
      (mfderiv (𝓡 3) (𝓡 3) phi x v) (mfderiv (𝓡 3) (𝓡 3) phi x v) := by
  have hlocal := c.symm.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (c.map_source hx)
  have hsurj : Function.Surjective (mfderiv (𝓡 3) (𝓡 3) c.symm (c x)) :=
    (hlocal.mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain ⟨w, hw⟩ := hsurj v
  have jw := (phi.contMDiffOn_toFun.contMDiffAt
    (phi.open_source.mem_nhds eMW)).mdifferentiableAt (by simp)
  have hleft : c.symm (c x) = x := c.left_inv hx
  have c9o : MDifferentiableAt (𝓡 3) (𝓡 3) phi (c.symm (c x)) := by
    rwa [hleft]
  have hd := mfderiv_comp (c x) c9o (hlocal.mdifferentiableAt (by simp))
  have hpair := hcoeff w
  change h.inner (c.symm (c x))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w)
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w) ≤
    2 * g.inner (phi (c.symm (c x)))
      (mfderiv (𝓡 3) (𝓡 3) (phi ∘ c.symm) (c x) w)
      (mfderiv (𝓡 3) (𝓡 3) (phi ∘ c.symm) (c x) w) at hpair
  rw [hd] at hpair
  change h.inner (c.symm (c x))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w)
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w) ≤
    2 * g.inner (phi (c.symm (c x)))
      (mfderiv (𝓡 3) (𝓡 3) phi (c.symm (c x))
        (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w))
      (mfderiv (𝓡 3) (𝓡 3) phi (c.symm (c x))
        (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) w)) at hpair
  rw [hw, hleft] at hpair
  exact hpair
theorem pFx
    {ι : Type*}
    {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, Qc E (M k)]
    [∀ k, Qd (𝓡 3) ∞ (M k)]
    {X : Type v} [Qb X] [Qc E X]
    [Qd (𝓡 3) ∞ X] [T3Space X]
    (g : ∀ k, RiemannianMetric 3 (M k)) (h : RiemannianMetric 3 X)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (hcover : (⋃ k, U k) = univ)
    (phi : ∀ k, Qh (𝓡 3) (𝓡 3) X (M k) ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ι → Qh (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i K, Qk K → K ⊆ (c i).target → Qr
      (fun k => iteratedFDeriv ℝ 0 ((g k).c7 (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ 0 (h.c7 (c i).symm)) atTop K)
    (V : Set X) (hV : Qk V) :
    ∀ᶠ k in atTop, V ⊆ U k ∧ ∀ x ∈ V, ∀ v : Qf (𝓡 3) x,
      h.cV x v ≤ 2 * (g k).cV (phi k x)
        (mfderiv (𝓡 3) (𝓡 3) (phi k) x v) := by
  classical
  by_cases hne : V.Nonempty
  · obtain ⟨s, _hsne, index, K, hK, aWm, fj3⟩ :=
      iu8 c hV hne
        (fun x _ => aJM x)
    let B0 (j : s) := h.c7 (c (index j)).symm
    let B (j : s) (k : ℕ) := (g k).c7 (phi k ∘ (c (index j)).symm)
    have hpos (j : s) (y : E) (hy : y ∈ K j) (w : E) (hw : w ≠ 0) :
        0 < B0 j y w w := by
      have hlocal := (c (index j)).symm.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (aWm j hy)
      have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (c (index j)).symm y) :=
        (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective
      apply h.pos
      intro hz
      apply hw
      apply hinj
      rw [map_zero]
      convert! hz using 1
    choose b hb nW using fun j : s => bVW (hK j)
      ((pFD h (c (index j))).1.continuousOn.mono
        (aWm j)) (hpos j)
    have hfinite : ∀ᶠ k in atTop, ∀ j : s, ∀ y ∈ K j, ∀ w : E,
        B0 j y w w ≤ 2 * B j k y w w := by
      apply Filter.eventually_all.mpr
      intro j
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp
        (nQ (index j) (K j) (hK j) (aWm j)) (b j / 2) (half_pos (hb j))]
        with k hk y hy w
      have hdiff := (hk y hy).le
      rw [dist_comm, dist_eq_norm] at hdiff
      have yJ : ‖B j k y - B0 j y‖ ≤ b j / 2 := by
        have heq : iteratedFDeriv ℝ 0 (B j k) y - iteratedFDeriv ℝ 0 (B0 j) y =
            iteratedFDeriv ℝ 0 (fun z => B j k z - B0 j z) y := by
          ext v
          rfl
        change ‖iteratedFDeriv ℝ 0 (B j k) y - iteratedFDeriv ℝ 0 (B0 j) y‖ ≤ _ at hdiff
        rw [heq, norm_iteratedFDeriv_zero] at hdiff
        exact hdiff
      exact xpH yJ (nW j y hy) w
    obtain ⟨j0, hj0⟩ := hV.elim_directed_cover U hU
      (by rw [hcover]; exact subset_univ _) hmono.directed_le
    filter_upwards [hfinite, eventually_ge_atTop j0] with k hk xpJ
    have hVU : V ⊆ U k := hj0.trans (hmono xpJ)
    refine ⟨hVU, ?_⟩
    intro x hx v
    obtain ⟨j, hxj, hxK⟩ := fj3 x hx
    have eMW : x ∈ (phi k).source := by rw [hsource k]; exact hVU hx
    have afR := xpI (g k) h (phi k) (c (index j))
      hxj eMW (hk j (c (index j) x) hxK) v
    have hn : 0 ≤ (g k).inner (phi k x)
        (mfderiv (𝓡 3) (𝓡 3) (phi k) x v) (mfderiv (𝓡 3) (𝓡 3) (phi k) x v) := by
      by_cases hv : mfderiv (𝓡 3) (𝓡 3) (phi k) x v = 0
      · simp [hv]
      · exact ((g k).pos _ _ hv).le
    change Real.sqrt (h.inner x v v) ≤ 2 * Real.sqrt _
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hn]
    norm_num
    linarith
  · have lWp : V = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst V
    exact Filter.Eventually.of_forall (fun _ => by simp)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
open nD aaI aaI.Bootstrap
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem pFC
    {ι : Type*} [Finite ι]
    {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, Qc E (M k)]
    [∀ k, Qd (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)]
    {X : Type v} [Qb X] [Qc E X]
    [Qd (𝓡 3) ∞ X] [T2Space X]
    (g : ∀ k, RiemannianMetric 3 (M k)) (h : RiemannianMetric 3 X)
    (D : aO h)
    (psi : ∀ k, Qh (𝓡 3) (𝓡 3) (M k) X ∞)
    (c : ι → Qh (𝓡 3) (𝓡 3) X E ∞)
    (K : ι → Set E) (hK : ∀ i, Qk (K i))
    (aWm : ∀ i, K i ⊆ (c i).target)
    (hsource : ∀ i, ∀ᶠ k in atTop, K i ⊆ ((psi k).trans (c i)).target)
    (nQ : ∀ i j, j ≤ 2 → Qr
      (fun k => iteratedFDeriv ℝ j ((g k).c7
        ((psi k).trans (c i)).symm))
      (iteratedFDeriv ℝ j (h.c7 (c i).symm)) atTop (K i))
    {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ k in atTop, ∀ Dk : aO (g k), ∀ z ∈ (psi k).source,
      (∃ i, psi k z ∈ (c i).source ∧ c i (psi k z) ∈ K i) →
      |D.aF (psi k z) - Dk.aF z| < eta := by
  have hscalar (i : ι) : ∀ᶠ k in atTop, ∀ x ∈ K i,
      |bJf (aax ((g k).c7
          ((psi k).trans (c i)).symm) x) -
        bJf (aax (h.c7 (c i).symm) x)| < eta := by
    have hsmooth : Qm ℝ ∞ (h.c7 (c i).symm) (c i).target := by
      intro x hx
      exact (h.aii
        ((c i).contMDiffOn_invFun.contMDiffAt
          ((c i).open_target.mem_nhds hx))).contDiffWithinAt
    have hinv : ∀ x ∈ (c i).target,
        (h.c7 (c i).symm x).IsInvertible := by
      intro x hx
      have hlocal := (c i).symm.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hx
      exact h.aVi
        (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective
    exact lV6
      (c i).open_target (hK i) (aWm i) hsmooth hinv (nQ i) jh
  filter_upwards [Filter.eventually_all.mpr hsource, Filter.eventually_all.mpr hscalar]
    with k lV7 b2h Dk z hz hcover
  obtain ⟨i, hi, hxi⟩ := hcover
  have hci : z ∈ ((psi k).trans (c i)).source := ⟨hz, hi⟩
  have zL := b2h i _ hxi
  have hi0 : (c i).symm (c i (psi k z)) = psi k z := (c i).left_inv hi
  have hik : ((psi k).trans (c i)).symm (c i (psi k z)) = z :=
    ((psi k).trans (c i)).left_inv hci
  rw [gHj Dk _ (lV7 i hxi),
    gHj D _ (aWm i hxi), hik, hi0] at zL
  rwa [abs_sub_comm] at zL
end PoincareMT.je
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
variable {α : Type v} (l : Filter α) (M : α → Type u)
  [∀ k, Qb (M k)] [∀ k, Qc E (M k)]
  [∀ k, Qd (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
theorem xsN (P : kD.{u})
    {τ R H ρ : ℝ} (hτ : 0 < τ) (hH : 0 < H) (hρ : 0 < ρ) (hρR : 2 * ρ < R)
    (cQ : ∀ s : ℝ, |s| ≤ 2 * ρ →
      (H * s ^ 2) * Real.exp (max 1 (H * s ^ 2)) ≤ 3)
    (F : ∀ k, bY 3 (M k) (Icc (-τ) 0))
    (C : ∀ k, bm7 ((F k).metric 0) R)
    (z8 : ∀ᶠ k in l, ∀ t ∈ Icc (-τ) 0, ∀ y ∈ (C k).chart '' Metric.ball 0 R,
      ((F k).connection t).iQ y ≤ H) :
    ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in l,
      ∀ t ∈ Ioo (-(τ / 2)) 0, ∀ x ∈ Metric.closedBall 0 ρ,
        ‖iteratedFDeriv ℝ m (fun p : ℝ × E =>
          ((F k).metric p.1).c7 (C k).chart p.2) (t, x)‖ ≤ B := by
  let f := fun k (p : ℝ × E) => ((F k).metric p.1).c7 (C k).chart p.2
  let J := fun _ : α => Ioo (-τ) 0
  let U := fun _ : α => Metric.ball (0 : E) R
  let S := fun _ : α => Ioo (-(τ / 2)) 0 ×ˢ Metric.closedBall (0 : E) ρ
  have hsubset : ∀ k, S k ⊆ J k ×ˢ U k := by
    intro k p hp
    exact ⟨⟨by linarith [hp.1.1], hp.1.2⟩,
      Metric.closedBall_subset_ball (by linarith : ρ < R) hp.2⟩
  have hsmooth : ∀ k, Qm ℝ ∞ (f k) (J k ×ˢ U k) := by
    intro k
    exact (rH.bdY (F k) Metric.isOpen_ball
      (C k).smooth).mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))
  have hinv : ∀ k p, p ∈ J k ×ˢ U k → (f k p).IsInvertible := by
    intro k p hp
    exact ((F k).metric p.1).aVi ((C k).invertible hp.2).injective
  have aoC : ∀ k t, t ∈ J k → ∀ x ∈ U k,
      HasDerivAt (fun s => f k (s, x))
        (aaI.a5C 3
          (aaI.aax (fun y => f k (t, y)) x)) t := by
    intro k t ht x hx
    exact rH.eTM
      (rH.flz (by linarith : -τ < 0) (F k)) isOpen_Ioo
      Metric.isOpen_ball (C k).smooth (fun y hy => (C k).invertible hy) ht hx
  have aBS : ∀ᶠ k in l, ∀ p ∈ S k, ∀ v,
      eci H τ * ‖v‖ ^ 2 ≤ f k p v v := by
    filter_upwards [z8] with k hk p hp v
    exact ((C k).gHB hτ hH.le (F k) hρR cQ hk
      ⟨by linarith [hp.1.1], hp.1.2.le⟩
      (Metric.closedBall_subset_closedBall (by linarith) hp.2) v).1
  have ag1 : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in l,
      ∀ p ∈ S k, ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun x => f k (p.1, x)) p.2‖ ≤ B := by
    intro m
    obtain ⟨B, hB, hbound⟩ := pGu P hτ hH hρ hρR cQ m
    refine ⟨B, hB, z8.mono ?_⟩
    intro k hk p hp j hj
    exact hbound (F k) (C k) hk p.1 (Ioo_subset_Icc_self hp.1) p.2 hp.2 j hj
  have h := rH.lMM l 3 f J U S hsmooth
    (fun _ => isOpen_Ioo) (fun _ => Metric.isOpen_ball) hsubset hinv aoC
    (gHv H τ) aBS ag1
  intro m
  obtain ⟨B, hB, hbound⟩ := h m
  exact ⟨B, hB, hbound.mono fun k hk t ht x hx => hk (t, x) ⟨ht, hx⟩⟩
theorem xsq (P : kD.{u})
    {τ R H ρ : ℝ} (hτ : 0 < τ) (hH : 0 < H) (hρ : 0 < ρ) (hρR : 2 * ρ < R)
    (cQ : ∀ s : ℝ, |s| ≤ 2 * ρ →
      (H * s ^ 2) * Real.exp (max 1 (H * s ^ 2)) ≤ 3)
    (F : ∀ k, bY 3 (M k) (Icc (-τ) 0))
    (C : ∀ k, bm7 ((F k).metric 0) R)
    (z8 : ∀ᶠ k in l, ∀ t ∈ Icc (-τ) 0, ∀ y ∈ (C k).chart '' Metric.ball 0 R,
      ((F k).connection t).iQ y ≤ H)
    (b2p : α → ℝ × E → V)
    (adD : ∀ᶠ k in l, EqOn (b2p k)
      (fun p : ℝ × E => ((F k).metric p.1).c7 (C k).chart p.2)
      (Ioo (-τ) 0 ×ˢ Metric.ball 0 R))
    {K : Set E} (hK : K ⊆ Metric.closedBall 0 ρ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in l, ∀ t ∈ Ioo (-(τ / 2)) 0, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (b2p k) (t, x)‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := xsN l M P hτ hH hρ hρR cQ F C z8 m
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound, adD] with k hk heq t ht x hx
  have hmem : (t, x) ∈ Ioo (-τ) 0 ×ˢ Metric.ball (0 : E) R :=
    ⟨⟨by linarith [ht.1], ht.2⟩, Metric.closedBall_subset_ball (by linarith) (hK hx)⟩
  have acP : b2p k =ᶠ[𝓝 (t, x)]
      (fun p : ℝ × E => ((F k).metric p.1).c7 (C k).chart p.2) := by
    filter_upwards [(isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hmem] with p hp
    exact heq hp
  rw [(acP.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
  exact hk t ht x (hK hx)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
open aaI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" => cZ
noncomputable local instance afl1 :
    Qi (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afl2 :
    Qn ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
variable {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
  [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
noncomputable def aVT
    (initial : asT F t hT i A) :
    Qh (𝓡 3) (𝓡 3) E (F.slice t).carrier ∞ where
  toFun := initial.chart
  invFun := initial.inverse
  source := F.n5.metric.ball 0 A
  target := initial.chart '' F.n5.metric.ball 0 A
  map_source' := fun _ hx => mem_image_of_mem initial.chart hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [initial.tA hx]
    exact hx
  left_inv' := initial.tA
  right_inv' := fun _ hx => initial.z7 (image_subset_range _ _ hx)
  open_source := by
    rw [M36.bf2 F.n5 initial.A_pos]
    exact Metric.isOpen_ball
  open_target := Poincare.ev4 (by
    rw [M36.bf2 F.n5 initial.A_pos]
    exact Metric.isOpen_ball) initial.a4n
      (initial.yF.mono (image_subset_range _ _)) initial.tA
  contMDiffOn_toFun := initial.a4n
  contMDiffOn_invFun := initial.yF.mono (image_subset_range _ _)
theorem yiW
    {M : Type*} [Qb M] [Qc E M]
    [Qd (𝓡 3) ∞ M] [T2Space M]
    (g : RiemannianMetric 3 M) (D : aO g)
    {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Ql (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    {Q : ℝ} (hQ : 0 < Q) {x : E} (hx : x ∈ U) :
    rH.aFc (aax (fun y => Q • g.c7 f y) x) =
      D.aF (f x) / Q := by
  let gQ := aEY g Q hQ
  let DQ := byK g D Q hQ
  have hcoeff : (fun y => Q • g.c7 f y) = gQ.c7 f := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rfl
  rw [hcoeff, rH.fUN gQ DQ hU hf hinv hx]
  exact M13.bgV g gQ (Diffeomorph.refl (𝓡 3) M ∞)
    Q hQ (rH.c2z hQ) D DQ (f x)
theorem pKt
    {S : anL F.n5} {eta : ℝ}
    {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (ju : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J)
    {x : E} (hx : x ∈ F.n5.metric.ball 0 A) :
    rH.aFc (aax
      (a6Z e initial.chart s hs) x) =
      (F.parameters.h t) ^ 2 *
        (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
          (e.forward s hs (initial.chart x)) := by
  let f := aVT initial
  have hV : IsOpen (F.n5.metric.ball 0 A) := f.open_source
  have himage : initial.chart '' F.n5.metric.ball 0 A = U :=
    comparison.choose_spec.2.2.2.1
  have hU : IsOpen U := himage ▸ f.open_target
  have hmap : MapsTo initial.chart (F.n5.metric.ball 0 A) U := by
    intro y hy
    exact himage ▸ mem_image_of_mem initial.chart hy
  have hcomp : Ql (𝓡 3) (𝓡 3) ∞ (e.forward s hs ∘ initial.chart)
      (F.n5.metric.ball 0 A) :=
    (e.aa6 s hs).comp initial.a4n hmap
  have hinv (y : E) (hy : y ∈ F.n5.metric.ball 0 A) :
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ initial.chart) y).IsInvertible :=
    rH.lMs e hU f (by
      change initial.chart '' F.n5.metric.ball 0 A ⊆ U
      rw [himage])
      s hs hy
  have heq : a6Z e initial.chart s hs =ᶠ[𝓝 x]
      (fun y => ((F.parameters.h t)⁻¹ ^ 2) •
        (F.metric (t + s / ((F.parameters.h t)⁻¹ ^ 2))).c7
          (e.forward s hs ∘ initial.chart) y) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    exact (ect e initial.chart s hs y v w).trans
      (rH.gFd e hU hV initial.a4n
        hmap s hs hy v w).symm
  have htwo := congrArg rH.aFc
    (show aax (a6Z e initial.chart s hs) x =
      aax (fun y => ((F.parameters.h t)⁻¹ ^ 2) •
        (F.metric (t + s / ((F.parameters.h t)⁻¹ ^ 2))).c7
          (e.forward s hs ∘ initial.chart) y) x from by
      simp only [aax, heq.eq_of_nhds, heq.fderiv_eq,
        (heq.fderiv (𝕜 := ℝ)).fderiv_eq])
  rw [htwo, yiW _
    (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))) hV hcomp hinv
    (sq_pos_of_pos (inv_pos.mpr ju)) hx]
  simp only [div_inv_eq_mul, inv_pow, Function.comp_apply]
  ring
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {g0 : k5} {K : agd} {P : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem ylp
    (event : amG g0 K P slice metric T)
    (D : aO (metric T))
    {q : (slice event.kQ).carrier} (hq : q ∈ interior event.acu) :
    D.aF (event.abT.map q) =
      event.aZZ.aF (event.aaA.map q) := by
  obtain ⟨hU, hf, hm⟩ := pZs event
  let f := event.abT.map ∘ event.aaA.inverse
  have hi (y : event.terminal.carrier)
      (hy : y ∈ event.aaA.inverse ⁻¹' interior event.acu) :
      (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible := by
    have hb := event.ani.aXJ (metric T) y
      (fun u v => (hm y hy u v).symm)
    let : FiniteDimensional ℝ (Qf (𝓡 3) y) := by
      unfold TangentSpace
      infer_instance
    let : FiniteDimensional ℝ (Qf (𝓡 3) (f y)) := by
      unfold TangentSpace
      infer_instance
    let : T2Space (Qf (𝓡 3) y) := by
      unfold TangentSpace
      infer_instance
    let : T2Space (Qf (𝓡 3) (f y)) := by
      unfold TangentSpace
      infer_instance
    exact ⟨(LinearEquiv.ofBijective
      (mfderiv (𝓡 3) (𝓡 3) f y).toLinearMap hb).toContinuousLinearEquiv, rfl⟩
  have hleft := event.aaA.tA
    (event.bjp (interior_subset hq))
  have hy : event.aaA.map q ∈
      event.aaA.inverse ⁻¹' interior event.acu := by
    change event.aaA.inverse (event.aaA.map q) ∈
      interior event.acu
    rwa [hleft]
  have h := (rH.iqG
    event.aZZ D hU hf hi hm hy).1
  simpa only [Function.comp_apply, hleft] using h
theorem ylq
    (event : amG g0 K P slice metric T)
    (D : aO (metric T))
    {q : (slice event.kQ).carrier} (hq : q ∈ interior event.acu) :
    Tendsto (fun t => (event.aiO.connection t).aF q) (𝓝[<] T)
      (𝓝 (D.aF (event.abT.map q))) := by
  rw [ylp event D hq]
  exact rH.ppW event
    (event.bjp (interior_subset hq))
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M45
theorem p0V {epsilon beta : ℝ}
    (hepsilon : 0 < epsilon) (aam : 0 < beta) (fo3 : beta ≤ 1)
    (cQ : beta * epsilon < 1 / 2) (I : a1Y.{u} epsilon beta)
    (a1V : 1 ≤ I.cJZ) :
    ∀ t ∈ Ioc (-1 : ℝ) 0, akJ epsilon
      (I.chO I.aG7.coordinate t) := by
  have hpos : 0 < beta * epsilon := mul_pos aam hepsilon
  have hle : beta * epsilon ≤ epsilon := by nlinarith
  intro t ht q a b
  apply (I.p0W hpos cQ q a b).comp
    (contDiffOn_const.prodMk contDiffOn_id)
  intro p hp
  exact ⟨⟨by linarith [ht.1], ht.2⟩, hp.1, iBy hpos hle hp.2⟩
theorem yqt {epsilon beta : ℝ}
    (hepsilon : 0 < epsilon) (aam : 0 < beta) (fo3 : beta ≤ 1)
    (cQ : beta * epsilon < 1 / 2) (I : a1Y.{u} epsilon beta)
    (a1V : 1 ≤ I.cJZ) (aKA : ¬ Nonempty (gJC I)) :
    ∃ t ∈ Ioc (-1 : ℝ) 0, ∃ z : e8,
      z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ ∧
        epsilon ^ 2 / 2 < ah1 t
          (I.chO I.aG7.coordinate t) ⌊epsilon⁻¹⌋₊ z := by
  by_contra! h
  apply aKA
  apply p0X hepsilon aam fo3 cQ I a1V
  refine ⟨p0V hepsilon aam fo3 cQ I a1V,
    epsilon ^ 2 / 2, ?_, ?_⟩
  · nlinarith [sq_pos_of_pos hepsilon]
  · exact h
theorem yqu {epsilon beta t : ℝ}
    (hepsilon : 0 < epsilon) (aam : 0 < beta) (p0Y : beta ≤ 1 / 2)
    (I : a1Y.{u} epsilon beta) (ht : t ∈ Ioc (-1 : ℝ) 0)
    (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (hbad : epsilon ^ 2 / 2 < ah1 t
      (I.chO I.aG7.coordinate t) ⌊epsilon⁻¹⌋₊ z) :
    t < -I.aBI := by
  by_contra h
  have hjoin : -I.aBI ≤ t := le_of_not_gt h
  have hpos : 0 < beta * epsilon := mul_pos aam hepsilon
  have hle : beta * epsilon ≤ epsilon := by nlinarith
  have kF : beta * epsilon ≤ epsilon / 2 := by nlinarith
  have aek := (sq_le_sq₀ hpos.le (by positivity : 0 ≤ epsilon / 2)).mpr kF
  have hz' := iBy hpos hle hz
  have horder : ⌊epsilon⁻¹⌋₊ ≤ ⌊(beta * epsilon)⁻¹⌋₊ :=
    Nat.floor_mono (inv_anti₀ hpos hle)
  obtain ⟨_, bound, hbound, nQ⟩ := I.fXS
  have j4 := (p0Z
    (lt_of_le_of_lt ht.2 (by norm_num))
    (oP (I.aWE.metric t) I.aG7.coordinate)
    horder z).trans (nQ t ⟨hjoin, ht.2⟩ z hz')
  simp only [a1Y.chO, if_pos hjoin] at hbad
  nlinarith [sq_pos_of_pos hepsilon]
theorem yqv {epsilon beta : ℝ}
    (hepsilon : 0 < epsilon) (aam : 0 < beta) (p0Y : beta ≤ 1 / 2)
    (cQ : beta * epsilon < 1 / 2) (I : a1Y.{u} epsilon beta)
    (a1V : 1 ≤ I.cJZ) (aKA : ¬ Nonempty (gJC I)) :
    ∃ t ∈ Ioc (-1 : ℝ) 0, t < -I.aBI ∧ ∃ z : e8,
      z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ ∧
        epsilon ^ 2 / 2 < ah1 t
          (I.chO I.aG7.coordinate t) ⌊epsilon⁻¹⌋₊ z := by
  obtain ⟨t, ht, z, hz, hbad⟩ := yqt hepsilon aam
    (by linarith) cQ I a1V aKA
  exact ⟨t, ht, yqu hepsilon aam p0Y I ht z hz hbad,
    z, hz, hbad⟩
end PoincareMT.M45
end
section
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Topology BigOperators
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem yqW (j k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {epsilon t : ℝ}, 0 < epsilon → t ∈ Set.Icc (-1 : ℝ) 0 →
      ∀ {B : abl}, acF epsilon t B →
      j + k ≤ ⌊epsilon⁻¹⌋₊ →
      ∀ z : e8, z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ a : Fin (2 + k) → Fin 3,
        ‖iteratedFDeriv ℝ j
          (a4B (b2e t B) z.1 z.2 k a) 0‖ ≤
          C * epsilon := by
  classical
  induction j using Nat.strong_induction_on generalizing k with
  | h j ih =>
      cases j with
      | zero =>
          refine ⟨(2 : ℝ) ^ (2 + k), by positivity, ?_⟩
          intro epsilon t hepsilon ht B hB horder z hz a
          rw [norm_iteratedFDeriv_zero]
          exact pHB hepsilon.le ht hB
            (by simpa using horder) z hz a
      | succ j =>
          obtain ⟨A, hA, aUl⟩ := ih j (Nat.lt_succ_self j) (k + 1)
          choose D hD bfd using fun l : Fin (j + 1) => ih l l.isLt k
          let D0 : ℝ := 1 + ∑ l : Fin (j + 1), D l
          have hD0 : 0 < D0 := by
            dsimp [D0]
            have hsum : 0 ≤ ∑ l : Fin (j + 1), D l :=
              Finset.sum_nonneg (fun l _ => (hD l).le)
            linarith
          have fWE (l : Fin (j + 1)) : D l ≤ D0 := by
            have h := Finset.single_le_sum (fun m _ => (hD m).le) (Finset.mem_univ l)
            dsimp [D0]
            linarith
          let S : ℝ := ∑ l ∈ Finset.range (j + 1),
            (j.choose l : ℝ) * fmD l * D0
          have hS : 0 ≤ S := by
            apply Finset.sum_nonneg
            intro l _
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (jR4 l).le) hD0.le
          refine ⟨3 * (A + 3 * (2 + (k : ℝ)) * S), by positivity, ?_⟩
          intro epsilon t hepsilon ht B hB horder z hz a
          let B0 := b2e t B
          have xO (k : ℕ) (a : Fin (2 + k) → Fin 3) :
              ContDiffAt ℝ ∞ (a4B B0 z.1 z.2 k a) 0 :=
            jYV hB.1 z hz k a
          have nW (l : ℕ) (hl : l ≤ j) (a : Fin (2 + k) → Fin 3) :
              ‖iteratedFDeriv ℝ l (a4B B0 z.1 z.2 k a) 0‖ ≤
                D0 * epsilon := by
            let l' : Fin (j + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
            exact (bfd l' hepsilon ht hB (by dsimp [l']; omega) z hz a).trans
              (mul_le_mul_of_nonneg_right (fWE l') hepsilon.le)
          have ad7 (i b c : Fin 3) (a : Fin (2 + k) → Fin 3) :
              ‖iteratedFDeriv ℝ j (fun p => bP6 b i c p *
                a4B B0 z.1 z.2 k a p) 0‖ ≤ S * epsilon := by
            have h := Poincare.Analysis.Calculus.dDl
              (fmE b i c).contDiffAt (xO k a) j
            simp only [smul_eq_mul] at h
            apply h.trans
            calc
              _ ≤ ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) *
                  fmD l * (D0 * epsilon) := by
                apply Finset.sum_le_sum
                intro l _
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left (pBK l b i c)
                    (Nat.cast_nonneg _)
                · exact nW (j - l) (Nat.sub_le _ _) a
                · exact norm_nonneg _
                · exact mul_nonneg (Nat.cast_nonneg _)
                    (jR4 l).le
              _ = S * epsilon := by simp only [S, Finset.sum_mul, mul_assoc]
          have dSJ (i : Fin 3) :
              ‖iteratedFDeriv ℝ j (fun p =>
                fderiv ℝ (a4B B0 z.1 z.2 k a) p
                  (EuclideanSpace.basisFun (Fin 3) ℝ i)) 0‖ ≤
                (A + 3 * (2 + (k : ℝ)) * S) * epsilon := by
            let H (l : Fin (2 + k)) (b : Fin 3) (p : E₃) :=
              bP6 b i (a l) p *
                a4B B0 z.1 z.2 k (Function.update a l b) p
            have hH (l : Fin (2 + k)) (b : Fin 3) : ContDiffAt ℝ ∞ (H l b) 0 :=
              (fmE b i (a l)).contDiffAt.mul (xO k _)
            have esl : ContDiffAt ℝ ∞ (fun p => ∑ l, ∑ b, H l b p) 0 :=
              ContDiffAt.sum (fun l _ => ContDiffAt.sum (fun b _ => hH l b))
            have hsum : ‖iteratedFDeriv ℝ j (fun p => ∑ l, ∑ b, H l b p) 0‖ ≤
                3 * (2 + (k : ℝ)) * S * epsilon := by
              calc
                _ ≤ ∑ l : Fin (2 + k),
                    ‖iteratedFDeriv ℝ j (fun p => ∑ b, H l b p) 0‖ :=
                  cJz _
                    (fun l => ContDiffAt.sum (fun b _ => hH l b)) j
                _ ≤ ∑ l : Fin (2 + k), ∑ b : Fin 3,
                    ‖iteratedFDeriv ℝ j (H l b) 0‖ :=
                  Finset.sum_le_sum (fun l _ => cJz _ (hH l) j)
                _ ≤ ∑ _l : Fin (2 + k), ∑ _b : Fin 3, S * epsilon :=
                  Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun b _ =>
                    ad7 i b (a l) (Function.update a l b)))
                _ = _ := by simp; ring
            have heq : (fun p => fderiv ℝ (a4B B0 z.1 z.2 k a) p
                (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
                fun p => a4B B0 z.1 z.2 (k + 1) (Fin.cons i a) p +
                  ∑ l, ∑ b, H l b p :=
              funext (pBL B0 z.1 z.2 k a i)
            rw [heq, fun_iteratedFDeriv_add_apply
              ((xO (k + 1) _).of_le (by exact_mod_cast le_top))
              (esl.of_le (by exact_mod_cast le_top))]
            calc
              _ ≤ ‖iteratedFDeriv ℝ j
                  (a4B B0 z.1 z.2 (k + 1) (Fin.cons i a)) 0‖ +
                  ‖iteratedFDeriv ℝ j (fun p => ∑ l, ∑ b, H l b p) 0‖ := norm_add_le _ _
              _ ≤ A * epsilon + 3 * (2 + (k : ℝ)) * S * epsilon :=
                add_le_add (aUl hepsilon ht hB (by omega) z hz _) hsum
              _ = _ := by ring
          calc
            _ ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ j (fun p =>
                fderiv ℝ (a4B B0 z.1 z.2 k a) p
                  (EuclideanSpace.basisFun (Fin 3) ℝ i)) 0‖ :=
              iqM (xO k a) j
            _ ≤ ∑ _i : Fin 3, (A + 3 * (2 + (k : ℝ)) * S) * epsilon :=
              Finset.sum_le_sum (fun i _ => dSJ i)
            _ = _ := by simp; ring
theorem gHI (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {epsilon t : ℝ}, 0 < epsilon → t ∈ Set.Icc (-1 : ℝ) 0 →
      ∀ {B : abl}, acF epsilon t B →
      m ≤ ⌊epsilon⁻¹⌋₊ →
      ∀ z : e8, z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
        ‖iteratedFDeriv ℝ m (fun p => amj B z.1 z.2 p -
          apG t p) 0‖ ≤ C * epsilon := by
  obtain ⟨C, hC, hbound⟩ := yqW m 0
  refine ⟨9 * C, by positivity, ?_⟩
  intro epsilon t hepsilon ht B hB horder z hz
  let B0 := b2e t B
  let V (i j : Fin 3) : E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)).smulRight
      (innerSL ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j))
  have hV (i j : Fin 3) : ‖V i j‖ = 1 := by simp [V]
  let H (i j : Fin 3) (p : E₃) := a4B B0 z.1 z.2 0 ![i, j] p • V i j
  have hH (i j : Fin 3) : ContDiffAt ℝ ∞ (H i j) 0 :=
    (jYV hB.1 z hz 0 ![i, j]).smul contDiffAt_const
  have hterm (i j : Fin 3) : ‖iteratedFDeriv ℝ m (H i j) 0‖ ≤ C * epsilon := by
    have h := lT0
      (jYV (t := t) hB.1 z hz 0 ![i, j]) (V i j) m
    rw [hV, mul_one] at h
    exact h.trans (hbound hepsilon ht hB (by simpa using horder) z hz _)
  have heq : (fun p => amj B z.1 z.2 p - apG t p) =
      fun p => ∑ i, ∑ j, H i j p := by
    rw [← jOG, dDw]
    rfl
  rw [heq]
  calc
    _ ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ m (fun p => ∑ j, H i j p) 0‖ :=
      cJz _ (fun i => ContDiffAt.sum (fun j _ => hH i j)) m
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖iteratedFDeriv ℝ m (H i j) 0‖ :=
      Finset.sum_le_sum (fun i _ => cJz _ (hH i) m)
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, C * epsilon :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
    _ = _ := by simp; ring
end PoincareMT.M45
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 16
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M45
open aaI rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afm7 :
    Qi (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afm8 :
    Qn ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afm9 :
    Qi (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afna :
    Qn ℝ (afh 3) := Prod.normedSpace
noncomputable local instance scalarReadoutFirstNorm :
    Qi (E →L[ℝ] afh 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afnb :
    Qn ℝ (E →L[ℝ] afh 3) := ContinuousLinearMap.toNormedSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem maC {A B : E → aaT 3} {x : E}
    (h : A =ᶠ[𝓝 x] B) : aax A =ᶠ[𝓝 x] aax B := by
  filter_upwards [h, h.fderiv (𝕜 := ℝ), (h.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)]
    with y h0 h1 h2
  simp only [aax, h0, h1, h2]
theorem p06 {A B : E → aaT 3} {x : E}
    (h : A =ᶠ[𝓝 x] B) : a6Y A x = a6Y B x := by
  have hJ := maC h
  simp only [a6Y, hJ.self_of_nhds, hJ.fderiv_eq,
    (hJ.fderiv (𝕜 := ℝ)).fderiv_eq]
theorem yqZ
    {M : Type*} [Qb M] [Qc E M]
    [Qd (𝓡 3) ∞ M] [T2Space M]
    (g : RiemannianMetric 3 M) (D : aO g)
    {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Ql (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    {x : E} (hx : x ∈ U) :
    eTC (a6Y (g.c7 f) x) =
      D.laplacian D.aF (f x) := by
  obtain ⟨gE, DE, V, hV, hxV, hVU, d7⟩ :=
    RiemannianMetric.aIZ hU hx (g.c7 f)
      (fun y hy => (g.aii
        (hf.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt)
      (fun y _ a b => g.symm (f y) _ _)
      (fun y hy a ha => by
        apply g.pos (f y)
        intro hz
        apply ha
        apply (hinv y hy).injective
        rw [map_zero]
        exact hz)
  have heq : gE.jd =ᶠ[𝓝 x] g.c7 f :=
    eventually_of_mem (hV.mem_nhds hxV) d7
  rw [← p06 heq, ppl DE]
  have hm (y : E) (hy : y ∈ V) (a b : Qf (𝓡 3) y) :
      gE.inner y a b = g.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y a) (mfderiv (𝓡 3) (𝓡 3) f y b) :=
    congrArg (fun B => B a b) (d7 y hy)
  have hs : DE.aF =ᶠ[𝓝 x] D.aF ∘ f := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact DE.av9 D hV (hf.mono hVU) hm hy
  rw [DE.aUf hs]
  exact DE.b89 D (hf.contMDiffAt (hU.mem_nhds hx))
    (eventually_of_mem (hV.mem_nhds hxV) (fun y hy => hinv y (hVU hy)))
    (eventually_of_mem (hV.mem_nhds hxV) hm) (jYO D (f x))
end PoincareMT.M45
end
section
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem yp3 {eta : ℝ}
    {B : abl} (hB : akJ eta B)
    (z : e8) (hz : z.2 ∈ Ioo (-eta⁻¹) eta⁻¹) :
    ContDiffAt ℝ ∞ (amj B z.1 z.2) 0 := by
  apply fTd
  intro i j
  have hzero : (0 : E₂) ∈ (chartAt E₂ z.1).target := by
    rw [← aVm z.1]
    exact (chartAt E₂ z.1).map_source (mem_chart_source E₂ z.1)
  exact (hB z.1 i j).contDiffAt
    (((chartAt E₂ z.1).open_target.prod isOpen_Ioo).mem_nhds ⟨hzero, hz⟩)
theorem yp4 {ι : Type*} {l : Filter ι}
    {t eta : ι → ℝ} {z : ι → e8} {B : ι → abl}
    (hB : ∀ i, akJ (eta i) (B i))
    (hz : ∀ i, (z i).2 ∈ Ioo (-(eta i)⁻¹) (eta i)⁻¹)
    (h : aSW (fun i p => amj (B i) (z i).1 (z i).2 p -
      apG (t i) p) (fun _ => 0) l)
    (k : ℕ) (a : Fin (2 + k) → Fin 3) :
    aSW (fun i => a4B (b2e (t i) (B i))
      (z i).1 (z i).2 k a) (fun _ => 0) l := by
  classical
  have hs (i : ι) (j : ℕ) (b : Fin (2 + j) → Fin 3) :=
    jYV (t := t i) (hB i) (z i) (hz i) j b
  induction k with
  | zero =>
      let e := EuclideanSpace.basisFun (Fin 3) ℝ
      let L := (ContinuousLinearMap.apply ℝ ℝ (e (a 1))).comp
        (ContinuousLinearMap.apply ℝ (E₃ →L[ℝ] ℝ) (e (a 0)))
      have hEs (i : ι) :=
        (yp3 (hB i) (z i) (hz i)).sub
          (b2f (t i)).contDiffAt
      apply (h.clm hEs L).congr
      intro i
      filter_upwards [] with p
      change (amj (B i) (z i).1 (z i).2 p -
        apG (t i) p) (e (a 0)) (e (a 1)) = _
      have he := Eq.trans
        (jOG (t i) (B i) (z i).1 (z i).2).symm
        (dDw _ _ _)
      rw [show amj (B i) (z i).1 (z i).2 p -
          apG (t i) p =
          aVP (b2e (t i) (B i)) (z i).1 (z i).2 p
        from congrFun he p]
      exact bMn _ _ _ _ _
  | succ k ih =>
      let b : Fin (2 + k) → Fin 3 := fun j => a j.succ
      let c := fun i => a4B (b2e (t i) (B i))
        (z i).1 (z i).2 k
      have hd := (ih b).fderiv.clm
        (fun i => (hs i k b).fderiv_right (m := ∞) (by simp))
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ (a 0)))
      have hp (j : Fin (2 + k)) (v : Fin 3) :
          aSW (fun i p => bP6 v (a 0) (a j.succ) p *
            c i (Function.update b j v) p) (fun _ => 0) l := by
        have nT (m : ℕ) : blq m
            (fun _ : ι => bP6 v (a 0) (a j.succ))
            (fun _ => 0) l := by
          intro q _
          refine ⟨‖iteratedFDeriv ℝ q
            (bP6 v (a 0) (a j.succ)) (0 : E₃)‖, ?_⟩
          change ∀ᶠ _i : ι in l, ‖iteratedFDeriv ℝ q
            (bP6 v (a 0) (a j.succ)) (0 : E₃)‖ ≤ _
          exact Filter.Eventually.of_forall (fun _ => le_rfl)
        have hv := (ih (Function.update b j v)).bilinear nT
          (fun i => hs i k (Function.update b j v))
          (fun _ => (fmE v (a 0) (a j.succ)).contDiffAt)
          (ContinuousLinearMap.mul ℝ ℝ)
        simpa only [ContinuousLinearMap.mul_apply', mul_comm, c] using hv
      have hps (i : ι) (j : Fin (2 + k)) (v : Fin 3) : ContDiffAt ℝ ∞
          (fun p => bP6 v (a 0) (a j.succ) p *
            c i (Function.update b j v) p) 0 :=
        (fmE v (a 0) (a j.succ)).contDiffAt.mul
          (hs i k (Function.update b j v))
      have hsum := aSW.sum Finset.univ
        (fun j _ => aSW.sum Finset.univ (fun v _ => hp j v)
          (fun v _ i => hps i j v))
        (fun j _ i => ContDiffAt.sum (fun v _ => hps i j v))
      have hout := hd.sub hsum
        (fun i => ((hs i k b).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
        (fun i => ContDiffAt.sum (fun j _ => ContDiffAt.sum (fun v _ => hps i j v)))
      apply hout.congr
      intro i
      filter_upwards [] with p
      exact (jR6 _ _ _ k a p).symm
theorem yp5 {t : ℝ} (ht : t ≤ 0) (i : Fin 3) :
    cnn t i ≤ 1 := by
  have hp : 0 < 2 * (1 - t) := by linarith
  have hb : (2 * (1 - t))⁻¹ ≤ 1 := (inv_le_one₀ hp).mpr (by linarith)
  fin_cases i
  · exact hb
  · exact hb
  · norm_num [cnn]
theorem yp6 {ι : Type*} {l : Filter ι}
    {t eta : ι → ℝ} {z : ι → e8} {B : ι → abl}
    (ht : ∀ i, t i ∈ Icc (-1 : ℝ) 0)
    (hB : ∀ i, akJ (eta i) (B i))
    (hz : ∀ i, (z i).2 ∈ Ioo (-(eta i)⁻¹) (eta i)⁻¹)
    (h : aSW (fun i p => amj (B i) (z i).1 (z i).2 p -
      apG (t i) p) (fun _ => 0) l) (N : ℕ) :
    Tendsto (fun i => ah1 (t i) (B i) N (z i)) l (𝓝 0) := by
  classical
  let c := fun i k => a4B (b2e (t i) (B i))
    (z i).1 (z i).2 k
  have hc (k : ℕ) (a : Fin (2 + k) → Fin 3) : Tendsto (fun i => c i k a 0) l (𝓝 0) :=
    (yp4 hB hz h k a).values
  have he (i : ι) (k : ℕ) (a : Fin (2 + k) → Fin 3) :
      abt (t i) (chartAt E₂ (z i).1) (B i) k
        (chartAt E₂ (z i).1 (z i).1, (z i).2) a = c i k a 0 := by
    simp only [c, a4B,
      gE7 ((ht i).2.trans_lt (by norm_num)),
      map_zero, zero_add, aVm]
  have hn (k : ℕ) : Tendsto (fun i => akP (t i)
      (chartAt E₂ (z i).1) (chartAt E₂ (z i).1 (z i).1, (z i).2)
      (abt (t i) (chartAt E₂ (z i).1) (B i) k
        (chartAt E₂ (z i).1 (z i).1, (z i).2))) l (𝓝 0) := by
    have hs : Tendsto (fun i => ∑ a : Fin (2 + k) → Fin 3, (c i k a 0) ^ 2) l (𝓝 0) := by
      simpa only [zero_pow (by omega : 2 ≠ 0), Finset.sum_const_zero] using
        tendsto_finsetSum       (s := Finset.univ) (fun a _ => (hc k a).pow 2)
    apply squeeze_zero (fun i => mau
      ((ht i).2.trans_lt (by norm_num)) (z i).1 (z i).2 _) ?_ hs
    intro i
    rw [dEi ((ht i).2.trans_lt (by norm_num))]
    apply Finset.sum_le_sum
    intro a _
    rw [he]
    apply mul_le_of_le_one_left (sq_nonneg _)
    apply Finset.prod_le_one
    · intro j _
      linarith [mav (ht i) (a j)]
    · intro j _
      exact yp5 (ht i).2 (a j)
  simpa only [ah1, Finset.sum_const_zero] using
    tendsto_finsetSum (s := Finset.range (N + 1)) (fun k _ => hn k)
end PoincareMT.M45
end
end
section
set_option maxSynthPendingDepth 16
open scoped ContDiff Topology BigOperators
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "H" => aTI
local notation "Z" => ahr
noncomputable local instance afmt :
    Qi (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afmu :
    Qn ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable def bUj (x : E) : ℝ :=
  ‖(aqK x).1‖ ^ 2 + 4
theorem iBp (x : E) : 0 < bUj x := by
  unfold bUj
  positivity
theorem yo3 (x : E) :
    HasFDerivAt bUj (2 • H x) x := by
  have h := (((hasStrictFDerivAt_norm_sq (aDs x)).hasFDerivAt.comp x
    aDs.hasFDerivAt).add_const 4)
  convert! h using 1
theorem mai (t : ℝ) (x : E) :
    apG t x =
      (32 * (1 - t) / bUj x ^ 2) • H +
        ahr.smulRight ahr := by
  unfold apG asv bv8
  dsimp only [bUj]
  module
theorem p0m (t : ℝ) (x u v : E) :
    apG t x u v =
      (32 * (1 - t) / bUj x ^ 2) * H u v + Z u * Z v := by
  rw [mai]
  rfl
theorem mak (t : ℝ) (x v a b : E) :
    fderiv ℝ (apG t) x v a b =
      (-128 * (1 - t) / bUj x ^ 3) * H x v * H a b := by
  rw [gE8]
  simp only [smul_apply, smul_eq_mul, lTY, bUj]
  ring
theorem yo4 (t : ℝ) (x : E) :
    HasFDerivAt (fun p => -128 * (1 - t) / bUj p ^ 3)
      ((768 * (1 - t) / bUj x ^ 4) • H x) x := by
  have hne := (iBp x).ne'
  have h := (((hasFDerivAt_inv (pow_ne_zero 3 hne)).comp x
    ((yo3 x).pow 3)).const_smul (-128 * (1 - t)))
  change HasFDerivAt (fun p => (-128 * (1 - t)) * (bUj p ^ 3)⁻¹) _ x at h
  simp only [div_eq_mul_inv]
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  field_simp [hne]
  ring
set_option maxHeartbeats 800000 in
theorem yo5 (t : ℝ) (x u v a b : E) :
    fderiv ℝ (fderiv ℝ (apG t)) x u v a b =
      (768 * (1 - t) / bUj x ^ 4) * H x u * H x v * H a b +
        (-128 * (1 - t) / bUj x ^ 3) * H u v * H a b := by
  rw [← lTT (b2f t).contDiffAt]
  simp only [jR2
    ((b2f t).differentiable (by simp) _),
    mak]
  have h := (((yo4 t x).mul
    (aTI.flip v).hasFDerivAt).mul_const (H a b)).fderiv
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L u) h
  simpa only [Pi.mul_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, add_apply, smul_eq_mul, mul_add, mul_assoc, mul_comm,
    mul_left_comm, add_comm] using hv
theorem jYR (u v : E) : H u v = H v u := by
  rw [cuM, cuM, real_inner_comm]
@[simp] theorem p0n (v : E) : H (e 2) v = 0 := by
  rw [cuM, b1T]
  simp [oK]
@[simp] theorem yo6 (v : E) : H v (e 2) = 0 := by
  rw [jYR, p0n]
noncomputable def dVs (v : E) : E := v - Z v • e 2
@[simp] theorem yo7 (u v : E) :
    H (dVs u) v = H u v := by
  simp only [dVs, map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, p0n, mul_zero, sub_zero]
@[simp] theorem yo8 (u v : E) :
    H u (dVs v) = H u v := by
  simp only [dVs, map_sub, map_smul, smul_eq_mul,
    yo6, mul_zero, sub_zero]
@[simp] theorem p0o (v : E) : Z (dVs v) = 0 := by
  simp only [dVs, map_sub, map_smul, smul_eq_mul]
  rw [bXy]
  simp [oK]
theorem fo1 {t : ℝ} (ht : t < 1) (x : E) :
    (apG t x).IsInvertible := by
  let a := 32 * (1 - t) / bUj x ^ 2
  have ha : 0 < a := div_pos (mul_pos (by norm_num) (sub_pos.mpr ht))
    (pow_pos (iBp x) 2)
  apply aF4.bu6 (lt_min ha zero_lt_one)
  intro v
  have hsplit := congrArg (fun A : aaT 3 => A v v)
    dcO
  change H v v + Z v * Z v = inner ℝ v v at hsplit
  rw [real_inner_self_eq_norm_sq] at hsplit
  have hH : 0 ≤ H v v := by
    rw [cuM]
    exact real_inner_self_nonneg
  have hV : 0 ≤ Z v * Z v := mul_self_nonneg _
  have h1 := mul_le_mul_of_nonneg_right (min_le_left a 1) hH
  have h2 := mul_le_mul_of_nonneg_right (min_le_right a 1) hV
  rw [mai]
  change min a 1 * ‖v‖ ^ 2 ≤ a * H v v + Z v * Z v
  rw [← hsplit, mul_add]
  exact add_le_add h1 (by simpa only [one_mul] using h2)
theorem p0p {t : ℝ} (ht : t < 1) (x u v : E) :
    aKk (aax (apG t) x) u v =
      (-2 / bUj x) •
        (H x u • dVs v + H x v • dVs u -
          H u v • dVs x) := by
  let w := (-2 / bUj x) •
    (H x u • dVs v + H x v • dVs u -
      H u v • dVs x)
  have heq : apG t x w =
      asL (fderiv ℝ (apG t) x) u v := by
    apply ContinuousLinearMap.ext
    intro z
    rw [mai]
    simp only [asL, ContinuousLinearMap.flip_apply, smul_apply,
      add_apply, sub_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
      mak]
    dsimp only [w]
    simp only [map_smul, map_add, map_sub, smul_apply, add_apply, sub_apply,
      smul_eq_mul, yo8, p0o,
      mul_zero, add_zero, sub_zero, jYR]
    ring
  change (apG t x).inverse
    (asL (fderiv ℝ (apG t) x) u v) = w
  rw [← heq, (fo1 ht x).inverse_apply_self]
theorem p0q {t : ℝ} (ht : t < 1)
    (x u v w : E) :
    H (aKk (aax (apG t) x) u v) w =
      (-2 / bUj x) *
        (H x u * H v w + H x v * H u w - H u v * H x w) := by
  rw [p0p ht]
  simp only [map_smul, map_add, map_sub, smul_apply, add_apply, sub_apply,
    smul_eq_mul, yo7]
theorem yo9 {t : ℝ} (ht : t < 1)
    (x u v w : E) :
    H w (aKk (aax (apG t) x) u v) =
      (-2 / bUj x) *
        (H x u * H v w + H x v * H u w - H u v * H x w) := by
  rw [jYR, p0q ht]
theorem ypa {t : ℝ} (ht : t < 1) (x u v : E) :
    Z (aKk (aax (apG t) x) u v) = 0 := by
  rw [p0p ht]
  simp only [map_smul, map_add, map_sub, smul_eq_mul, p0o,
    mul_zero, add_zero, sub_zero]
noncomputable def gKp (t : ℝ) (x : E) : Fin 3 → ℝ :=
  ![(32 * (1 - t) / bUj x ^ 2)⁻¹,
    (32 * (1 - t) / bUj x ^ 2)⁻¹, 1]
theorem p0r {t : ℝ} (ht : t < 1) (x : E) (i : Fin 3) :
    (apG t x).inverse (EuclideanSpace.proj i) =
      gKp t x i • e i := by
  have htime : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
  have hden : bUj x ≠ 0 := (iBp x).ne'
  have heq : apG t x
      (gKp t x i • e i) = EuclideanSpace.proj i := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
    intro j
    change apG t x (gKp t x i • e i) (e j) = _
    rw [p0m]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [dcP, bXy, bXy]
    fin_cases i <;> fin_cases j <;>
      simp [gKp, byM, oK,
        EuclideanSpace.inner_single_left, PiLp.proj_apply, htime, hden]
  rw [← heq, (fo1 ht x).inverse_apply_self]
end PoincareMT.M45
end
section
open Set
open scoped ContDiff Topology
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afml :
    Qi (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afmm :
    Qn ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
theorem yoS {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 0) (v : E) :
    ‖v‖ ^ 2 ≤ apG t 0 v v ∧
      apG t 0 v v ≤ 4 * ‖v‖ ^ 2 := by
  have hsplit := congrArg (fun A : aaT 3 => A v v)
    dcO
  change aTI v v + ahr v * ahr v =
    inner ℝ v v at hsplit
  rw [real_inner_self_eq_norm_sq] at hsplit
  have hH : 0 ≤ aTI v v := by
    rw [cuM]
    exact real_inner_self_nonneg
  have hV : 0 ≤ ahr v * ahr v := mul_self_nonneg _
  rw [eTK]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  constructor <;> nlinarith [ht.1, ht.2]
theorem yoT (A C : aaT 3)
    {delta : ℝ} (iJ : ‖A - C‖ ≤ delta) (v : E) :
    |A v v - C v v| ≤ delta * ‖v‖ ^ 2 := by
  change |(A - C) v v| ≤ _
  calc
    _ ≤ ‖A - C‖ * ‖v‖ * ‖v‖ := (A - C).le_opNorm₂ v v
    _ ≤ delta * ‖v‖ * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right iJ (norm_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring
theorem p0h {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 0) (A : aaT 3)
    (iJ : ‖A - apG t 0‖ ≤ (1 / 2 : ℝ)) (v : E) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ A v v ∧ A v v ≤ (9 / 2 : ℝ) * ‖v‖ ^ 2 := by
  obtain ⟨hlo, hhi⟩ := yoS ht v
  obtain ⟨heLo, heHi⟩ := abs_le.mp (yoT A _ iJ v)
  constructor <;> linarith
end PoincareMT.M45
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M45
local notation "I" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem mas :
    Qq I I ∞ bf3 :=
  contMDiff_fst.prodMk contMDiff_snd.neg
@[simp] theorem p0A (z : e8) :
    bf3 (bf3 z) = z := by
  simp [bf3]
theorem yp0 (z : e8)
    (v : aiK z) :
    mfderiv I I bf3 z v = (v.1, -v.2) := by
  exact congrArg (fun L : n6 →L[ℝ] n6 => L v)
    ((hasMFDerivAt_fst z).prodMk (hasMFDerivAt_snd z).neg).mfderiv
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
omit [Qd (𝓡 3) ∞ M] in
theorem p0B (f : e8 → M)
    (z : e8) (v : aiK z) :
    mfderiv I (𝓡 3) (f ∘ bf3) z v =
      mfderiv I (𝓡 3) f (bf3 z) (v.1, -v.2) := by
  have hR := mas.mdifferentiable (by simp)
  by_cases hf : MDifferentiableAt I (𝓡 3) f (bf3 z)
  · rw [mfderiv_comp_apply z hf (hR z), yp0]
  · have hcomp : ¬MDifferentiableAt I (𝓡 3) (f ∘ bf3) z := by
      intro h
      have h' := h.comp_of_eq (bf3 z) (hR (bf3 z))
        (p0A z)
      apply hf
      simpa only [Function.comp_def, p0A] using h'
    rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt hcomp]
    rfl
theorem yp1 (g : RiemannianMetric 3 M)
    (f : e8 → M) :
    oP g (f ∘ bf3) =
      fo0 (oP g f) := by
  funext z v w
  exact congrArg₂ (fun v w => g.inner (f (bf3 z)) v w)
    (p0B f z v)
    (p0B f z w)
theorem yp2 (g : RiemannianMetric 3 M)
    (f : e8 → M) (c : ℝ) (z : e8) :
    IsBilinearMap ℝ (fun v w => c * oP g f z v w) := by
  constructor
  · intro v w q
    simp only [oP, map_add, add_apply, mul_add]
  · intro a v w
    simp only [oP, map_smul, smul_apply, smul_eq_mul]
    ring
  · intro v w q
    simp only [oP, map_add, mul_add]
  · intro a v w
    simp only [oP, map_smul, smul_eq_mul]
    ring
theorem ypQ (g : RiemannianMetric 3 M)
    {epsilon scale : ℝ} {f : e8 → M}
    (h : es0 g epsilon scale f) :
    es0 g epsilon scale (f ∘ bf3) := by
  refine ⟨?_⟩
  have heq : (fun z v w => scale⁻¹ ^ 2 *
      oP g (f ∘ bf3) z v w) =
      fo0 (fun z v w => scale⁻¹ ^ 2 *
        oP g f z v w) := by
    rw [yp1]
    rfl
  rw [heq]
  exact ypy (by norm_num) _
    (yp2 g f _) h.close
end PoincareMT.M45
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M]
  [Qc E₃ M] [Qd (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem xeN
    (g₀ : k5) {K : agd}
    (aDT : gGM g₀ K) (I : aPV K g)
    {r : ℝ} (hr : 0 < r) (hrA : r ≤ g₀.s9.radius)
    (j8 : aoH g₀ < I.b9.epsilon⁻¹)
    (hsize : I.b9.epsilon ≤ 1 / (aoH g₀ * (6 + 2 * K.C₀))) :
    let H := a0X g₀ I.b9 j8 K.C₀ K.q (1 - 6 * I.b9.epsilon) r
      I.b9.aiy
      (b6T I.b9 (I.bcC.trans_lt K.eUB)) hr
    (∀ D : aO H,
      (∀ y : azR.{u} g₀ (apN g₀ I.b9.epsilon),
        1 ≤ blf g₀ I.b9 y → ∀ a b : TangentSpace (𝓡 3) y,
        aO.afl H y a b → 0 < D.oH y a b) ∧
      (∀ t : ℝ, dpS I.b9.connection t I.b9.carrier → aUJ D t) ∧
      ((∀ x ∈ I.b9.carrier, ∀ a b : TangentSpace (𝓡 3) x,
        aO.afl g x a b →
          0 < I.b9.connection.oH x a b) →
        ∀ y : azR.{u} g₀ (apN g₀ I.b9.epsilon),
        ∀ a b : TangentSpace (𝓡 3) y,
        aO.afl H y a b → 0 < D.oH y a b)) →
    (∀ eta : ℝ, 0 < eta → I.b9.epsilon ≤ K.cBN eta →
      Nonempty (azy g₀ (lTH g₀ (apN g₀ I.b9.epsilon))
        H (chF g₀ (cCd g₀ I.b9)) I.b9.scale eta)) →
    Nonempty (aCQ g₀ I) := by
  dsimp only
  intro acn mK
  have cQ : I.b9.epsilon < 1 / 200 := I.bcC.trans_lt K.eUB
  let H := a0X g₀ I.b9 j8 K.C₀ K.q (1 - 6 * I.b9.epsilon) r
    I.b9.aiy (b6T I.b9 cQ) hr
  obtain ⟨D⟩ := c7v H
  obtain ⟨hinner, aLl, mo⟩ := acn D
  have ahJ := xeO g₀ I.b9 j8 cQ K.lTI.le K.q hr hsize
  have xeP := gGN g₀
    (by linarith [g₀.s9.radius_pos] : 0 < g₀.s9.radius + 5)
    (jRV g₀ I.b9).le
  refine ⟨{
    xeQ := aDT
    output := lTH g₀ (apN g₀ I.b9.epsilon)
    metric := H
    connection := D
    tip := chF g₀ (cCd g₀ I.b9)
    gGO := ⟨xeR g₀ (cCd g₀ I.b9)⟩
    collapse := aC9 g₀ I.b9
    jRW := pBm g₀ I.b9
    bm5 := aHX g₀ I.b9
    cCe := jRX g₀ I.b9
    b6U := fWA g₀ I.b9
    eUC := fun y _ => fmB g₀ I.b9 j8 y
    bTJ := fun x hx a b => lTJ g₀ I.b9 j8 K.C₀ K.q
      (1 - 6 * I.b9.epsilon) r I.b9.aiy
      (b6T I.b9 cQ) hr K.q_pos hrA hx a b
    pBn := fun x hx y hy => xeS
      g₀ I.b9 j8 K.C₀ K.q (1 - 6 * I.b9.epsilon) r I.b9.aiy
      (b6T I.b9 cQ) hr K.q_pos hrA hx hy
    pBo := fun x _ y _ => xeT
      g₀ I.b9 j8 cQ K.lTI.le K.q hr x y
    at6 := bcF g₀ (apN g₀ I.b9.epsilon)
    ddi := asw g₀ (apN g₀ I.b9.epsilon)
    ius := lTK g₀ (cCd g₀ I.b9)
    c2I := pBp g₀ I.b9
    dqo := fun x hx => dUt g₀ _ (xeP hx)
    lTL := fun y _ => gGP g₀ _ y
    cHO := (cbZ g₀ _).contMDiffOn
    lTM := xeU g₀ I.b9 j8
    dqp := pBq g₀ I.b9 j8
    bTK := xeV g₀ I.b9 j8
    pBr := xeW g₀ I.b9
    pBs := xeX g₀ I.b9 j8
    lTN := ahJ.1
    lTO := ahJ.2
    bPk := fun y hy => hinner y
      (xeY g₀ I.b9 hy)
    amQ := aLl I.time I.amQ
    jOw := mK
    bPk_preserved := mo
    eb3 := xeZ g₀ I.b9 j8
    jRY := pBu g₀ I.b9
  }⟩
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Topology Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.M32
variable {C : Type u} [Qb C]
  [Qc (Qa ℝ (Fin 2)) C] [Qd (𝓡 2) ∞ C]
  [T2Space C] [T3Space C] [Qg C] [CompactSpace C]
  {M : Type v} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem xWt
    (jo : kD.{u}) (A : bY 2 C (Iic 0))
    (aeV : ∀ t ≤ 0,
      aC7 (A.metric t) (A.connection t))
    (g : ℝ → RiemannianMetric 3 M) (D0 : aO (g 0))
    (e : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
    (ad7 : ∀ t ≤ 0, ∀ (z : C × ℝ)
      (v w : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      (g t).inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
          (A.metric t).inner z.1 v.1 w.1 + v.2 * w.2)
    (p : M) (aiA : D0.aF p = 1)
    (hno : ¬ ∃ f : aSh × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding f) :
    ∃ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
      (q : aZ), Φ (q, 0) = p ∧
        ∀ t ≤ 0, oP (g t) Φ = ada t := by
  have hscalar : (A.connection 0).aF (e.symm p).1 = 1 := by
    have h := (A.metric 0).d34 (g 0)
      (A.connection 0) D0 e (ad7 0 le_rfl) (e.symm p)
    rw [e.apply_symm_apply] at h
    exact h.symm.trans aiA
  have hhom := xWs A
    (xWr jo A aeV (e.symm p).1 hscalar)
  obtain ⟨a, ha⟩ := xWu
    (A.metric 0) (A.connection 0) (aeV 0 le_rfl) (e.symm p).1 hscalar
    e.toHomeomorph hno
  have aaW (x : aZ) (v w : Qf (𝓡 2) x) :
      (1 : ℝ) * (A.metric 0).inner (a x)
        (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
          2 * (ady 2).inner x v w := by
    simpa only [one_mul] using ha x v w
  obtain ⟨Φ, q, oA, _, hcenter, _⟩ :=
    pgh (g 0) (A.metric 0) e
      (ad7 0 le_rfl) (by norm_num : (0 : ℝ) < 1) a aaW p
  refine ⟨Φ, q, hcenter, ?_⟩
  intro t ht
  let r0 := (e.symm p).2
  let b : e8 → C × ℝ := Prod.map a (fun r => r0 + r)
  have jxp : Qq 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => r0 + r) :=
    (contDiff_const.add contDiff_id).contMDiff
  have hb : Qq ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ b :=
    a.contMDiff.prodMap jxp
  have hΦ : (Φ : e8 → M) = e ∘ b := by
    funext z
    change Φ z = e (a z.1, r0 + z.2)
    simpa only [Real.sqrt_one, div_one, r0] using oA z
  have w8 (r v : ℝ) :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => r0 + z) r v = v := by
    have hfd : fderiv ℝ (fun z : ℝ => r0 + z) r = ContinuousLinearMap.id ℝ ℝ :=
      ((hasFDerivAt_id r).const_add r0).fderiv
    simp only [mfderiv_eq_fderiv, hfd]
    rfl
  funext z v w
  have hdb (v : aiK z) :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) b z v =
        (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1, v.2) := by
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Prod.map a (fun r => r0 + r)) z v = _
    rw [mfderiv_prodMap (a.mdifferentiable (by simp) _)
      (jxp.mdifferentiable (by simp) _)]
    change (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r0 + r) z.2 v.2) = _
    rw [w8]
  have hdΦ (v : aiK z) :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (b z)
          (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1, v.2) := by
    rw [hΦ, mfderiv_comp z (e.mdifferentiable (by simp) _)
      (hb.mdifferentiable (by simp) _)]
    exact congrArg (fun u => mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (b z) u) (hdb v)
  change (g t).inner (Φ z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z w) = _
  rw [hdΦ, hdΦ, hΦ]
  change (g t).inner (e (b z)) _ _ = _
  rw [ad7 t ht]
  change (A.metric t).inner (a z.1)
    (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1)
    (mfderiv (𝓡 2) (𝓡 2) a z.1 w.1) + v.2 * w.2 = _
  rw [hhom t ht, ha]
  calc
    (1 - t) * (2 * (ady 2).inner z.1 v.1 w.1) + v.2 * w.2 =
        2 * (1 - t) * (ady 2).inner z.1 v.1 w.1 + v.2 * w.2 := by ring
    _ = ada t z v w := rfl
end PoincareMT.M32
end
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
theorem lQd {g0 : k5}
    (F : ao0 g0) :
    Qm ℝ ∞ (fun p : ℝ × cZ =>
      (F.flow.metric p.1).jd p.2) (Ico 0 F.lifetime ×ˢ univ) := by
  simpa only [RiemannianMetric.irS] using
    F.flow.smooth.eTW
      isOpen_univ (contMDiffOn_id (I := 𝓡 3))
namespace byP
open aaI
variable {g0 : k5} {F : ao0 g0} {S : ℝ}
  (L : byP F S)
noncomputable def cB2 (p : ℝ × cZ) : aaT 3 :=
  if 0 < p.1 then (F.flow.metric (S - p.1)).jd p.2
  else L.coefficients p.2
theorem isZ {t : ℝ} (ht : 0 < t) (x : cZ) :
    L.cB2 (t, x) = (F.flow.metric (S - t)).jd x := by
  simp only [cB2, ht, if_true]
theorem w0H (x : cZ) :
    L.cB2 (0, x) = L.coefficients x := by
  simp only [cB2, lt_self_iff_false, if_false]
noncomputable def gGa (m : ℕ) (p : ℝ × cZ) :
    cZ [×m]→L[ℝ] aaT 3 :=
  iteratedFDeriv ℝ m (fun x => L.cB2 (p.1, x)) p.2
theorem pwO (m : ℕ) {t : ℝ} (ht : 0 < t) (x : cZ) :
    L.gGa m (t, x) =
      iteratedFDeriv ℝ m (F.flow.metric (S - t)).jd x := by
  simp only [gGa, L.isZ ht]
theorem pw2 (m : ℕ) (x : cZ) :
    L.gGa m (0, x) = iteratedFDeriv ℝ m L.coefficients x := by
  simp only [gGa, L.w0H]
theorem lQe (hSF : S ≤ F.lifetime) :
    Qm ℝ ∞ L.cB2 (Ioo 0 S ×ˢ univ) := by
  have abf : ContDiff ℝ ∞ (fun p : ℝ × cZ => (S - p.1, p.2)) := by
    fun_prop
  have hmaps : MapsTo (fun p : ℝ × cZ => (S - p.1, p.2))
      (Ioo 0 S ×ˢ univ) (Ico 0 F.lifetime ×ˢ univ) := by
    intro p hp
    exact ⟨⟨sub_nonneg.mpr hp.1.2.le, (sub_lt_self S hp.1.1).trans_le hSF⟩, mem_univ _⟩
  apply ((lQd F).comp abf.contDiffOn hmaps).congr
  intro p hp
  exact L.isZ hp.1.1 p.2
theorem w0I (hSF : S ≤ F.lifetime) (m : ℕ) :
    Qm ℝ ∞ (L.gGa m) (Ioo 0 S ×ˢ univ) :=
  (L.lQe hSF).c2C isOpen_univ m
theorem pwR (P : kD.{0})
    (E0 : aHV g0) {B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B) (m : ℕ) :
    Qo (L.gGa m) (Ico 0 S ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, _hx⟩
  by_cases aBR : t = 0
  · subst t
    obtain ⟨D, _hD, hmod⟩ := L.pw3 P E0 hS hSF hB kL
      (isCompact_closedBall x 1) m
    have hcont := (L.pw4 P E0 hS hSF hB kL).continuous_iteratedFDeriv
      (m := m) (by exact_mod_cast le_top)
    apply lPN
      (K := Metric.closedBall x 1) (C := D) (Metric.closedBall_mem_nhds x zero_lt_one)
      hcont.continuousAt (L.pw2 m x)
    intro r hr y hy
    by_cases bBO : r = 0
    · simp only [bBO, L.pw2, sub_self, norm_zero, mul_zero, le_refl]
    · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm bBO)
      rw [L.pwO m hrpos,
        ← L.w0J P E0 hS hSF hB kL m y]
      have h := hmod (S - r) ⟨sub_nonneg.mpr hr.2.le, sub_lt_self S hrpos⟩ y hy
      simpa only [sub_sub_cancel] using h
  · have htpos : t ∈ Ioo 0 S := ⟨lt_of_le_of_ne ht.1 (Ne.symm aBR), ht.2⟩
    exact ((L.w0I hSF m).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htpos, mem_univ x⟩)).continuousAt.continuousWithinAt
end byP
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bAX
open aaI
variable {g0 : k5} {A : brj g0}
  (G : bAX A)
theorem lQR {K : Set (ℝ × cZ)}
    (hK : Qk K) (hKU : K ⊆ Ioo 0 A.time ×ˢ univ) :
    Qr
      (fun k p => A.coefficients (G.subsequence k) p.1 p.2) G.coefficients atTop K := by
  have hev := ContinuousMultilinearMap.uniformContinuous_eval_const
    (𝕜 := ℝ) (F := aaT 3) (0 : Fin 0 → ℝ × cZ)
  simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
    hev.comp_tendstoUniformlyOn (G.eUf 0 K hK hKU)
theorem itj {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x : cZ) :
    Tendsto (fun k => A.coefficients (G.subsequence k) t x) atTop
      (𝓝 (G.coefficients (t, x))) := by
  have h := G.lQR (K := {(t, x)}) isCompact_singleton
    (singleton_subset_iff.mpr ⟨ht, mem_univ x⟩)
  exact h.tendsto_at (x := (t, x)) (mem_singleton (t, x))
theorem lQS (m : ℕ) {K : Set (ℝ × cZ)}
    (hK : Qk K) (hKU : K ⊆ Ioo 0 A.time ×ˢ univ) :
    Qr
      (fun k p => iteratedFDeriv ℝ m (A.coefficients (G.subsequence k) p.1) p.2)
      (fun p => iteratedFDeriv ℝ m (fun x => G.coefficients (p.1, x)) p.2) atTop K := by
  apply lOX m
    (f := fun k p => A.coefficients (G.subsequence k) p.1 p.2) (g := G.coefficients)
  · have hsource := G.strictMono.tendsto_atTop.eventually
      (eUe g0 (hK.image continuous_snd))
    filter_upwards [hsource] with k hk p hp
    exact (A.ebO (G.subsequence k)).contDiffAt
      ((isOpen_Ioo.prod (dUg g0 (G.subsequence k))).mem_nhds
        ⟨(hKU hp).1, hk (mem_image_of_mem Prod.snd hp)⟩)
  · intro p hp
    exact G.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hKU hp))
  · exact G.eUf m K hK hKU
theorem fVX (m : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 A.time)
    (x : cZ) :
    Tendsto (fun k => iteratedFDeriv ℝ m (A.coefficients (G.subsequence k) t) x)
      atTop (𝓝 (iteratedFDeriv ℝ m (fun y => G.coefficients (t, y)) x)) := by
  have h := G.lQS m (K := {(t, x)}) isCompact_singleton
    (singleton_subset_iff.mpr ⟨ht, mem_univ x⟩)
  exact h.tendsto_at (x := (t, x)) (mem_singleton (t, x))
theorem lQN (P : kD.{0})
    {K : Set cZ} (hK : Qk K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 A.time, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => G.coefficients (t, y)) x -
        iteratedFDeriv ℝ m g0.metric.jd x‖ ≤ C * t := by
  obtain ⟨C, hC, hbound⟩ := A.lQh P hK m
  refine ⟨C, hC, ?_⟩
  intro t ht x hx
  apply le_of_tendsto ((G.fVX m ht x).sub tendsto_const_nhds).norm
  filter_upwards [G.strictMono.tendsto_atTop.eventually
    (eUe g0 hK)] with k hk
  exact hbound (G.subsequence k) t (Ioo_subset_Icc_self ht) x hx (hk hx)
end PoincareMT.nD.bAX
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bGf
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qb (aCD k)] [∀ k, Qc cZ (aCD k)]
  [∀ k, Qd (𝓡 3) ∞ (aCD k)]
  {A : brk aEB aCD}
  (G : bGf A)
theorem dc7 {t : ℝ} (ht : t ∈ Ioo 0 A.time)
    (x u v : cZ) :
    Tendsto (fun k => A.coefficients (G.subsequence k) t x u v) atTop
      (𝓝 (G.coefficients (t, x) u v)) := by
  have hc : Qs (fun B : aaI.aaT 3 => B u v) := by
    fun_prop
  exact hc.continuousAt.tendsto.comp (G.itj ht x)
theorem itk {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x u v : cZ) :
    G.coefficients (t, x) u v = G.coefficients (t, x) v u := by
  apply tendsto_nhds_unique (G.dc7 ht x u v)
  apply (G.dc7 ht x v u).congr'
  exact Eventually.of_forall (fun k => ((A.flow (G.subsequence k)).metric t).symm _ _ _)
theorem dqc (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x v : cZ) :
    Real.exp (-6 * A.apC 0 * t) * aEB.jd x v v ≤
        G.coefficients (t, x) v v ∧
      G.coefficients (t, x) v v ≤
        Real.exp (6 * A.apC 0 * t) * aEB.jd x v v := by
  have hs := G.strictMono.tendsto_atTop.eventually
    (A.ewA _ (isCompact_singleton (x := x)))
  have hb : ∀ᶠ k : ℕ in atTop,
      Real.exp (-6 * A.apC 0 * t) * aEB.jd x v v ≤
          A.coefficients (G.subsequence k) t x v v ∧
        A.coefficients (G.subsequence k) t x v v ≤
          Real.exp (6 * A.apC 0 * t) * aEB.jd x v v := by
    filter_upwards [hs] with k hk
    exact A.dqc P (G.subsequence k) (Ioo_subset_Icc_self ht)
      (hk (mem_singleton x)) v
  exact ⟨ge_of_tendsto (G.dc7 ht x v v) (hb.mono fun _ h => h.1),
    le_of_tendsto (G.dc7 ht x v v) (hb.mono fun _ h => h.2)⟩
theorem itl (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x v : cZ) (hv : v ≠ 0) :
    0 < G.coefficients (t, x) v v :=
  (mul_pos (Real.exp_pos _) (aEB.pos x v hv)).trans_le
    (G.dqc P ht x v).1
end PoincareMT.nD.bGf
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt aaI aaI.Bootstrap
theorem wRT {n : ℕ} (R : FS n) {C : ℝ}
    (hC : ∀ l j k m, |raw R l j k m| ≤ C) : ‖R‖ ≤ (n : ℝ) ^ 4 * C := by
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  have hv (j k m : Fin n) : ‖R (e j) (e k) (e m)‖ ≤ n * C := by
    simpa only [Fintype.card_fin] using
      PiLp.ptY (R (e j) (e k) (e m))
        (fun l => hC l j k m)
  have h1 (j k : Fin n) : ‖R (e j) (e k)‖ ≤ n * (n * C) := by
    simpa only [Fintype.card_fin] using
      (R (e j) (e k)).eTX (hv j k)
  have h2 (j : Fin n) : ‖R (e j)‖ ≤ n * (n * (n * C)) := by
    simpa only [Fintype.card_fin] using
      (R (e j)).eTX (h1 j)
  have h3 : ‖R‖ ≤ n * (n * (n * (n * C))) := by
    simpa only [Fintype.card_fin] using R.eTX h2
  convert h3 using 1
  ring
theorem wRU (n : ℕ) {a : ℝ} (ha : 0 < a) (H : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ J : Jet (V n) (aaT n) 3,
      ‖J‖ ≤ H →
      (∀ v, a * ‖v‖ ^ 2 ≤
        (continuousMultilinearCurryFin0 ℝ (V n) (aaT n) (J 0)) v v) →
      ‖ebv n J‖ ≤ C := by
  obtain ⟨K, hK, hKU, agg⟩ := da7 n 1 ha H
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((gFE n).continuousOn.mono hKU)
  exact ⟨max C 1, le_max_right _ _, fun J hJ hell =>
    (hC J (agg J hJ hell)).trans (le_max_left _ _)⟩
theorem ptD
    (n : ℕ) {a : ℝ} (ha : 0 < a) (H : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : Set (V n)) (hU : IsOpen U) (hNE : Nonempty U),
      letI := hNE
      letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x : V n), x ∈ U →
        (∀ j ≤ 3, ‖iteratedFDeriv ℝ j
          (g.c7 (extChartAt (𝓡 n) p).symm) x‖ ≤ H) →
        (∀ v, a * ‖v‖ ^ 2 ≤ g.c7 (extChartAt (𝓡 n) p).symm x v v) →
        ∀ R : FS n, raw R = bMz U hU g D p x →
          ‖(g.c7 (extChartAt (𝓡 n) p).symm x).inverse‖ ≤ C ∧ ‖R‖ ≤ C := by
  obtain ⟨CI, hCI, hI⟩ := wRU n ha H
  obtain ⟨CB, hCB, hB⟩ := lNU n ha H
  refine ⟨max CI ((n : ℝ) ^ 4 * CB), hCI.trans (le_max_left _ _), ?_⟩
  intro U hU hNE
  let := hNE
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx qO hell R hR
  let B := g.c7 (extChartAt (𝓡 n) p).symm
  let J := ah6 3 (fun z : ℝ × V n => B z.2) (0, x)
  have hH : 0 ≤ H := (norm_nonneg (iteratedFDeriv ℝ 0 B x)).trans (qO 0 (by omega))
  have hJ : ‖J‖ ≤ H := by
    apply (pi_norm_le_iff_of_nonneg hH).mpr
    intro j
    exact qO j (by omega)
  constructor
  · have hi := hI J hJ hell
    dsimp only [J, B] at hi
    rw [flP U hU g p x] at hi
    exact hi.trans (le_max_left _ _)
  · have hb := hB U hU hNE g D p x hx qO hell
    have hr : ‖bMz U hU g D p x‖ ≤ CB := by
      exact (norm_fst_le _).trans ((norm_snd_le _).trans hb)
    apply (wRT R (C := CB) ?_).trans (le_max_right _ _)
    intro l j k m
    rw [congrFun (congrFun (congrFun (congrFun hR l) j) k) m]
    have h0 := (pi_norm_le_iff_of_nonneg (zero_le_one.trans hCB)).mp hr l
    have h1 := (pi_norm_le_iff_of_nonneg (zero_le_one.trans hCB)).mp h0 j
    have h2 := (pi_norm_le_iff_of_nonneg (zero_le_one.trans hCB)).mp h1 k
    simpa only [Real.norm_eq_abs] using
      (pi_norm_le_iff_of_nonneg (zero_le_one.trans hCB)).mp h2 m
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
open aDt Proofs.M03
variable {n : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
theorem jPk :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J : Set ℝ} (F : bY n U J) (R : ℝ → U → FS n),
      (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) →
      ∀ (p : U) (t : ℝ) (x : V n),
        raw (R t ((extChartAt (𝓡 n) p).symm x)) =
          bMz U hU (F.metric t) (F.connection t) p x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J F R hR p t x
  funext l j k m
  change EuclideanSpace.proj l (R t ((extChartAt (𝓡 n) p).symm x)
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (EuclideanSpace.single m 1)) = _
  rw [hR]
  rfl
set_option maxHeartbeats 800000 in
theorem gFA
    {dS : ℕ} (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J : Set ℝ} (F : bY n U J) (R : ℝ → U → FS n),
      (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) →
      ∀ p : U, ContDiffOn ℝ ∞
        (fun z : ℝ × V n => R z.1 ((extChartAt (𝓡 n) p).symm z.2)) (J ×ˢ U) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J F R hR p
  obtain ⟨R0, hR0, hsm⟩ := cRZ F.smooth F.connection
  have heq : R0 = R := by
    funext t x
    ext u v w
    exact (hR0 t x u v w).trans (hR t x u v w).symm
  rw [heq] at hsm
  let BS := fun x : U => TangentSpace (𝓡 n) x →L[ℝ]
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x
  have hbase : (chartAt (V n) p).source ⊆ (trivializationAt (FS n) BS p).baseSet := by
    simp only [BS, hom_trivializationAt_baseSet,
      fVu (𝓡 n) (cBV hU), inter_self]
    exact subset_univ _
  have jU := bvS (E := BS) qS R hsm p hbase
  have nT : ContDiffOn ℝ ∞
      (fun z : ℝ × V n => qS (R z.1 ((extChartAt (𝓡 n) p).symm z.2))) (J ×ˢ U) := by
    simpa only [BS, lNR (𝓡 n)
      (cBV hU), gFF hU, extChartAt_coe_symm,
      modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq] using jU
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    qS.symm.contDiff.comp_contDiffOn nT
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
theorem aDt.lN8 {n : ℕ}
    (gamma : Gamma n) (R : Raw n) (i j k : Fin n) :
    (∑ l : Fin n, b2i gamma i R l l j k) =
      -(∑ p : Fin n, gamma i j p * ∑ l : Fin n, R l l p k) -
        ∑ p : Fin n, gamma i k p * ∑ l : Fin n, R l l j p := by
  have hc : (∑ l : Fin n, ∑ p : Fin n, gamma i p l * R p l j k) =
      ∑ l : Fin n, ∑ p : Fin n, gamma i l p * R l p j k := Finset.sum_comm
  simp only [b2i, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_sub_distrib, hc, sub_self, zero_sub, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun l p => gamma i j p * R l l p k),
    Finset.sum_comm (f := fun l p => gamma i k p * R l l j p)]
variable {n : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
theorem ptI :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x u v : V n),
      D.e4 ((extChartAt (𝓡 n) p).symm x) u v =
        ∑ l : Fin n, EuclideanSpace.proj l
          (D.curvature ((extChartAt (𝓡 n) p).symm x)
            (EuclideanSpace.single l 1) u v) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x u v
  rw [Proofs.M03.cR3 D
    ((extChartAt (𝓡 n) p).symm x) u v (PiLp.basisFun 2 ℝ (Fin n))]
  apply Finset.sum_congr rfl
  intro l _
  change (D.curvature _ ((PiLp.basisFun 2 ℝ (Fin n)) l) u v).ofLp l = _
  rw [PiLp.basisFun_apply]
  rfl
theorem ptJ :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x u v : V n),
      D.e4 ((extChartAt (𝓡 n) p).symm x) u v =
        ∑ j : Fin n, ∑ k : Fin n,
          u j * v k * ∑ l : Fin n, bMz U hU g D p x l l j k := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x u v
  let y := (extChartAt (𝓡 n) p).symm x
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  let b := PiLp.basisFun 2 ℝ (Fin n)
  have hv (w : V n) : w = ∑ i : Fin n, w i • e i := by
    simpa [b, e, PiLp.basisFun_repr, PiLp.basisFun_apply] using (b.sum_repr w).symm
  obtain ⟨R, hR⟩ := Proofs.M03.cmH D y
  rw [ptI U hU g D p x u v]
  have xO (l : Fin n) :
      EuclideanSpace.proj l (D.curvature y (e l) u v) =
        ∑ j : Fin n, ∑ k : Fin n, u j * v k *
          bMz U hU g D p x l l j k := by
    rw [← hR]
    conv_lhs => rw [hv u, hv v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [hR]
    change v k * (u j * bMz U hU g D p x l l j k) = _
    ring
  change (∑ l : Fin n, EuclideanSpace.proj l (D.curvature y (e l) u v)) = _
  simp_rw [xO, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm
theorem wRA :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x : V n), x ∈ U →
      ∀ i j k : Fin n,
        (∑ l : Fin n, dUa U hU g D p x i l l j k) =
          fderiv ℝ (fun z => D.e4 ((extChartAt (𝓡 n) p).symm z)
            (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) x
              (EuclideanSpace.single i 1) -
          D.e4 ((extChartAt (𝓡 n) p).symm x)
            (D.connection (fun _ : U => EuclideanSpace.single j 1)
              ((extChartAt (𝓡 n) p).symm x) (EuclideanSpace.single i 1))
            (EuclideanSpace.single k 1) -
          D.e4 ((extChartAt (𝓡 n) p).symm x)
            (EuclideanSpace.single j 1)
            (D.connection (fun _ : U => EuclideanSpace.single k 1)
              ((extChartAt (𝓡 n) p).symm x) (EuclideanSpace.single i 1)) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx i j k
  let r := (extChartAt (𝓡 n) p).symm
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  let R := bMz U hU g D p
  let gamma := (bXM U hU g D p x).1.2
  have htrace : (fun z => D.e4 (r z) (e j) (e k)) =
      fun z => ∑ l : Fin n, R z l l j k := by
    funext z
    exact ptI U hU g D p z (e j) (e k)
  have hd := jPl U hU g D p x hx
  have hdr (l : Fin n) : DifferentiableAt ℝ (fun z => R z l l j k) x :=
    differentiableAt_pi.mp (differentiableAt_pi.mp
      (differentiableAt_pi.mp (differentiableAt_pi.mp hd l) l) j) k
  have hderiv : fderiv ℝ (fun z => D.e4 (r z) (e j) (e k)) x (e i) =
      ∑ l : Fin n, fderiv ℝ (fun z => R z l l j k) x (e i) := by
    rw [htrace, fderiv_fun_sum (fun l _ => hdr l)]
    simp only [sum_apply]
  have hleft : D.e4 (r x)
      (D.connection (fun _ : U => e j) (r x) (e i)) (e k) =
        ∑ q : Fin n, gamma i j q * ∑ l : Fin n, R x l l q k := by
    rw [ptJ U hU g D p x]
    simp only [e, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hright : D.e4 (r x) (e j)
      (D.connection (fun _ : U => e k) (r x) (e i)) =
        ∑ q : Fin n, gamma i k q * ∑ l : Fin n, R x l l j q := by
    rw [ptJ U hU g D p x]
    rw [Finset.sum_comm]
    simp only [e, PiLp.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  change (∑ l : Fin n, (fderiv ℝ (fun z => R z l l j k) x (e i) +
    b2i gamma i (R x) l l j k)) = _
  rw [Finset.sum_add_distrib, lN8]
  change _ = fderiv ℝ (fun z => D.e4 (r z) (e j) (e k)) x (e i) -
    D.e4 (r x) (D.connection (fun _ : U => e j) (r x) (e i)) (e k) -
    D.e4 (r x) (e j) (D.connection (fun _ : U => e k) (r x) (e i))
  rw [hderiv, hleft, hright]
  ring
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
open nD aaI aaI.Bootstrap
theorem wNZ
    {n : ℕ} {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ a, aO (aa1 a)) (D : aO g)
    (x : Qa ℝ (Fin n))
    (h : ∀ r : ℕ, r ≤ 3 →
      Tendsto (fun a => iteratedFDeriv ℝ r (aa1 a).jd x) l
        (𝓝 (iteratedFDeriv ℝ r g.jd x))) :
    Tendsto (fun a => (aa1 a).cV x
      ((aiq a).gradient (aiq a).aF x)) l
      (𝓝 (g.cV x (D.gradient D.aF x))) := by
  have nQ : Tendsto
      (fun a => ah6 3
        (fun z : ℝ × Qa ℝ (Fin n) => (aa1 a).jd z.2) (0, x)) l
      (𝓝 (ah6 3
        (fun z : ℝ × Qa ℝ (Fin n) => g.jd z.2) (0, x))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact h j (by omega)
  have hcont := (ptG n).continuousAt
    ((dEk n 1).mem_nhds
      (fU3 g 1 x))
  have ht := hcont.tendsto.comp nQ
  rw [lN6 D] at ht
  exact ht.congr (fun a => lN6 (aiq a) x)
theorem wNU
    {n : ℕ} {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ a, aO (aa1 a)) (D : aO g)
    (x : Qa ℝ (Fin n))
    (h : ∀ r : ℕ, r ≤ 4 →
      Tendsto (fun a => iteratedFDeriv ℝ r (aa1 a).jd x) l
        (𝓝 (iteratedFDeriv ℝ r g.jd x))) :
    Tendsto (fun a => (aiq a).laplacian (aiq a).aF x +
      2 * (aiq a).z6 x) l
      (𝓝 (D.laplacian D.aF x + 2 * D.z6 x)) := by
  have nQ : Tendsto
      (fun a => ah6 4
        (fun z : ℝ × Qa ℝ (Fin n) => (aa1 a).jd z.2) (0, x)) l
      (𝓝 (ah6 4
        (fun z : ℝ × Qa ℝ (Fin n) => g.jd z.2) (0, x))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact h j (by omega)
  have hcont := (ptF n).continuousAt
    ((dEk n 2).mem_nhds
      (fU3 g 2 x))
  have ht := hcont.tendsto.comp nQ
  rw [lN5 D] at ht
  exact ht.congr (fun a => lN5 (aiq a) x)
end PoincareMT.aO
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt aaI aaI.Bootstrap
variable {n : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
noncomputable def irH :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (_D : aO g)
      (g' : RiemannianMetric n U) (_D' : aO g') (_p : U) (_x : V n),
      FH n → FA n → FS n → bdU n := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D g' D' p x H A S
  exact ewl
    (g.c7 (extChartAt (𝓡 n) p).symm x).inverse
    (g'.c7 (extChartAt (𝓡 n) p).symm x).inverse
    (bXM U hU g D p x).1.2
    (bMz U hU g' D' p x)
    (dUa U hU g' D' p x) H A S
noncomputable def irI {dS : ℕ}
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (_D : aO g)
      (g' : RiemannianMetric n U) (_D' : aO g') (_p : U) (_x : V n),
      (Fin dS × Fin n → ℝ) → FH n → FA n → FS n → Fin dS → ℝ := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D g' D' p x d H A S
  exact eTV qS
    (g.c7 (extChartAt (𝓡 n) p).symm x).inverse
    (g'.c7 (extChartAt (𝓡 n) p).symm x).inverse
    (bXM U hU g D p x).1.2
    (bMz U hU g' D' p x)
    (dUa U hU g' D' p x)
    (irJ U hU g' D' p x) d H A S
theorem wQq :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g)
      (g' : RiemannianMetric n U) (D' : aO g') (p : U) (x : V n), x ∈ U →
      ∀ (H : FH n) (A : FA n) (S : FS n),
        lNE
          (ah6 3 (fun z : ℝ × V n =>
            g.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x))
          (ah6 3 (fun z : ℝ × V n =>
            g'.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x)) H A S =
          irH U hU g D g' D' p x H A S := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D g' D' p x hx H A S
  dsimp only [lNE, irH]
  rw [flP U hU,
    flP U hU,
    lNF U hU g D p x hx,
    lNG U hU g' D' p x hx,
    jPi U hU g' D' p x hx]
theorem wQr {dS : ℕ}
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g)
      (g' : RiemannianMetric n U) (D' : aO g') (p : U) (x : V n), x ∈ U →
      ∀ (d : Fin dS × Fin n → ℝ) (H : FH n) (A : FA n) (S : FS n),
        lNH qS
          (ah6 3 (fun z : ℝ × V n =>
            g.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x))
          (ah6 3 (fun z : ℝ × V n =>
            g'.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x)) d H A S =
          irI U hU qS g D g' D' p x d H A S := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D g' D' p x hx d H A S
  dsimp only [lNH, irI]
  rw [flP U hU,
    flP U hU,
    lNF U hU g D p x hx,
    lNG U hU g' D' p x hx,
    jPi U hU g' D' p x hx,
    wQs U hU g' D' p x hx]
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.fVq
open aaI aaI.Bootstrap
variable {S τ : ℝ}
  (G : bY 3 cZ (Icc 0 S))
  (H : bY 3 cZ (Ico 0 τ))
noncomputable def cPa (t : ℝ) :
    Σ g : RiemannianMetric 3 cZ, aO g :=
  if t < S then ⟨G.metric t, G.connection t⟩
  else ⟨H.metric (t - S), H.connection (t - S)⟩
noncomputable def metric (t : ℝ) : RiemannianMetric 3 cZ :=
  (cPa G H t).1
noncomputable def connection (t : ℝ) : aO (metric G H t) :=
  (cPa G H t).2
theorem ptm {t : ℝ} (ht : t < S) :
    cPa G H t = ⟨G.metric t, G.connection t⟩ := by
  simp only [cPa, ht, if_true]
theorem jPt {t : ℝ} (ht : t < S) : metric G H t = G.metric t := by
  simp only [metric, ptm G H ht]
theorem ptn {t : ℝ} (ht : S ≤ t) : metric G H t = H.metric (t - S) := by
  simp only [metric, cPa, not_lt.mpr ht, if_false]
theorem dnv (t : ℝ) :
    (metric G H t).jd = fun x => coefficients G H (t, x) := by
  by_cases ht : t < S
  · simp only [jPt G H ht, jPu G H ht]
  · simp only [ptn G H (not_lt.mp ht), lNZ G H (not_lt.mp ht)]
variable (hS : 0 < S) (hτ : 0 < τ) (oC : H.metric 0 = G.metric S)
include hS hτ oC
theorem dnu :
    Qm ℝ ∞ (coefficients G H) (Ico 0 (S + τ) ×ˢ univ) := by
  intro p hp
  by_cases ht : p.1 < S
  · have iJ : {q : ℝ × cZ | q.1 < S} ∈
        𝓝[Ico 0 (S + τ) ×ˢ univ] p :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage continuous_fst).mem_nhds ht)
    have hdom : Icc 0 S ×ˢ (univ : Set cZ) ∈
        𝓝[Ico 0 (S + τ) ×ˢ univ] p := by
      filter_upwards [self_mem_nhdsWithin, iJ] with q hq hqS
      exact ⟨⟨hq.1.1, hqS.le⟩, hq.2⟩
    have hreg := (G.jPv p
      ⟨⟨hp.1.1, ht.le⟩, hp.2⟩).mono_of_mem_nhdsWithin hdom
    apply hreg.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [iJ] with q hq
    exact jPu G H hq q.2
  · have hpos : 0 < p.1 := hS.trans_le (not_lt.mp ht)
    exact (wQ4 G H hS hτ oC).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hpos, hp.1.2⟩, hp.2⟩)
      |>.contDiffWithinAt
theorem dDa :
    RiemannianMetric.ahF (metric G H) (Ico 0 (S + τ)) := by
  apply RiemannianMetric.evC (fun _ _ => rfl)
    (metric G H) (coefficients G H)
  · have hmap : Qq (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × cZ) ∞
        (fun p : ℝ × cZ => (p.1, p.2)) :=
      contMDiff_fst.prodMk_space contMDiff_snd
    exact (dnu G H hS hτ oC).contMDiffOn.comp hmap.contMDiffOn
      (fun _ hp => hp)
  · intro t _ht x u v
    exact congrArg (fun A => A x u v) (dnv G H t)
set_option synthInstance.maxHeartbeats 400000 in
theorem lBF {t : ℝ} (ht : t ∈ Ico 0 (S + τ))
    (x u v : cZ) :
    HasDerivWithinAt (fun s => (metric G H s).inner x u v)
      (-2 * (connection G H t).e4 x u v) (Ico 0 (S + τ)) t := by
  by_cases htS : t < S
  · have iJ : Iio S ∈ 𝓝[Ico 0 (S + τ)] t :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htS)
    have hdom : Icc 0 S ∈ 𝓝[Ico 0 (S + τ)] t := by
      filter_upwards [self_mem_nhdsWithin, iJ] with s hs hsS
      exact ⟨hs.1, hsS.le⟩
    rw [dUb (jPt G H htS) (connection G H t) (G.connection t)]
    have hd := (G.equation t ⟨ht.1, htS.le⟩ x u v).mono_of_mem_nhdsWithin hdom
    apply hd.congr_of_eventuallyEq_of_mem _ ht
    filter_upwards [iJ] with s hs
    rw [jPt G H hs]
  · have htpos : t ∈ Ioo 0 (S + τ) := ⟨hS.trans_le (not_lt.mp htS), ht.2⟩
    have h := ((wQ5 G H hS hτ oC htpos x).clm_apply
      (hasDerivAt_const t u)).clm_apply (hasDerivAt_const t v)
    have hop : a0J 3 (ah6 2 (coefficients G H) (t, x)) u v =
        -2 * (connection G H t).e4 x u v := by
      rw [a0J, Function.comp_apply, aRi,
        ← dnv G H t]
      exact jPw (connection G H t) x u v
    have d6f : (fun s => (metric G H s).inner x u v) =
        (fun s => coefficients G H (s, x) u v) :=
      funext (fun s => congrArg (fun A => A x u v) (dnv G H s))
    rw [d6f]
    simpa only [map_zero, add_zero, zero_add, hop] using h.hasDerivWithinAt
noncomputable def flow : bY 3 cZ (Ico 0 (S + τ)) where
  metric := metric G H
  connection := connection G H
  interval := ordConnected_Ico
  nontrivial := ⟨0, ⟨le_rfl, add_pos hS hτ⟩, S,
    ⟨hS.le, lt_add_of_pos_right S hτ⟩, hS.ne⟩
  smooth := dDa G H hS hτ oC
  equation t ht x u v := lBF G H hS hτ oC (t := t) ht x u v
theorem wQ6 {B C : ℝ}
    (hG : ∀ t ∈ Icc 0 S, ∀ x : cZ, |(G.connection t).iQ x| ≤ B)
    (hH : ∀ t ∈ Ico 0 τ, ∀ x : cZ, |(H.connection t).iQ x| ≤ C)
    {t : ℝ} (ht : t ∈ Ico 0 (S + τ)) (x : cZ) :
    |((flow G H hS hτ oC).connection t).iQ x| ≤ max B C := by
  change |(connection G H t).iQ x| ≤ max B C
  by_cases htS : t < S
  · rw [irR
      (jPt G H htS) (connection G H t) (G.connection t)]
    exact (hG t ⟨ht.1, htS.le⟩ x).trans (le_max_left _ _)
  · rw [irR
      (ptn G H (not_lt.mp htS)) (connection G H t) (H.connection (t - S))]
    exact (hH (t - S) ⟨sub_nonneg.mpr (not_lt.mp htS), by linarith [ht.2]⟩ x).trans
      (le_max_right _ _)
end PoincareMT.nD.fVq
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
variable {g0 : k5} (F : anL g0)
  (P : byI)
  (R : asF F.base.flow.metric (aST F.base))
local notation "G" => aza
  (I := aST F.base) (F := F.base.flow) R
include P
theorem psM (p : ℕ → (G).point)
    (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop)
    (H : cSS F) {r0 : ℝ}
    (aao : r0 ≤ H.radius) (hrtime : r0 ^ 2 ≤ F.base.lifetime / 4) (T A : ℝ) :
    ∀ᶠ k : ℕ in atTop, Nonempty (bAW
      (bo4 (G) p mo aG4) k A T H.kappa r0) := by
  let S := bo4 (G) p mo aG4
  have abK := prR F.base P R p aG4
  have avE := prQ F.base P R p aG4
  have htail : ∀ᶠ k : ℕ in atTop, F.base.lifetime / 2 < (p k).1 :=
    (tendsto_order.mp avE).1 _ (by linarith [F.base.ayl])
  filter_upwards [htail, abK.eventually_ge_atTop (2 * T)] with k hk wPQ
  have hQ : 0 < S.scale k := mo k
  have lB (s : ℝ) (hs : s ∈ Ioc (-T) 0) :
      F.base.lifetime / 4 ≤ (p k).1 + s / S.scale k ∧
        (p k).1 + s / S.scale k < F.base.lifetime := by
    have hdiv : T / S.scale k ≤ (p k).1 / 2 := by
      apply (div_le_iff₀ hQ).mpr
      change 2 * T ≤ S.scale k * (p k).1 at wPQ
      nlinarith
    have afcz : -(T / S.scale k) < s / S.scale k := by
      simpa only [neg_div] using div_lt_div_of_pos_right hs.1 hQ
    refine ⟨by linarith, ?_⟩
    exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le)).trans_lt
      (bPX R (p k)).2
  have hdomain (s : ℝ) (hs : s ∈ Ioc (-T) 0) :
      (p k).1 + s / S.scale k ∈ (aST F.base).domain :=
    ⟨(by linarith [F.base.ayl] : 0 ≤ F.base.lifetime / 4).trans (lB s hs).1,
      (lB s hs).2⟩
  refine ⟨{
    embedding := jO6 R (p k) (S.scale k) hQ
      (Ioc (-T) 0) (S.aj2 k A) hdomain
    aL2 := fun hzero x _ => lM2 R
      (p k) (S.scale k) hQ (Ioc (-T) 0) (S.aj2 k A) hdomain hzero x
    asd := ?_
  }⟩
  intro s hs x _
  apply wPR F P R H aao
  exact hrtime.trans (lB s hs).1
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem wNV {eta : ℝ} (jh : 0 < eta) :
    ∃ aeY : ℝ, 0 < aeY ∧ ∀ (delta : ℝ), 0 < delta → delta < aeY →
      ∀ (B : abl), acF delta 0 B →
      ∀ (q : aZ) (s : ℝ), s ∈ Ioo (-delta⁻¹) delta⁻¹ →
      ∀ (g : RiemannianMetric 3 E₃) (D : aO g),
      (∀ a b : Fin 3, (fun x => g.jd x
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b))
        =ᶠ[𝓝 (0 : E₃)] (fun x => vh B (chartAt E₂ q)
          (a4y x + (0, s)) a b)) →
        |D.aF 0 - 1| < eta := by
  obtain ⟨zeta, axi, hscalar⟩ := wNM jh
  obtain ⟨C, hC, nQ⟩ := prV 2
  let aeY := min (1 / 4 : ℝ) (zeta / (8 * (C + 1)))
  have aPB : 0 < aeY := lt_min (by norm_num) (div_pos axi (by positivity))
  refine ⟨aeY, aPB, ?_⟩
  intro delta hdelta cQ B hB q s hs g D acP
  have aiw : delta < 1 / 4 := cQ.trans_le (min_le_left _ _)
  have hz : delta < zeta / (8 * (C + 1)) := cQ.trans_le (min_le_right _ _)
  have horder : 2 ≤ Nat.floor delta⁻¹ := by
    apply (Nat.le_floor_iff (inv_pos.mpr hdelta).le).mpr
    rw [inv_eq_one_div, le_div_iff₀ hdelta]
    norm_num only [Nat.cast_ofNat]
    linarith
  have yT : Real.sqrt (delta ^ 2 / (1 / 2 : ℝ) ^ (2 + 2)) = 4 * delta := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    norm_num only [show (1 / 2 : ℝ) ^ (2 + 2) = 1 / 16 by norm_num]
    ring
  have zL : C * Real.sqrt (delta ^ 2 / (1 / 2 : ℝ) ^ (2 + 2)) ≤ zeta := by
    rw [yT]
    have hmul := (lt_div_iff₀ (by positivity : 0 < 8 * (C + 1))).mp hz
    nlinarith
  apply hscalar g D
  intro j hj a b
  have he := (acP a b).sub (Filter.EventuallyEq.refl _ _ :
    (fun x : E₃ => btP 2 x
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b))
      =ᶠ[𝓝 (0 : E₃)] _)
  have hd : iteratedFDeriv ℝ j (fun x => g.jd x
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) -
        btP 2 x
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) 0 =
      iteratedFDeriv ℝ j (fun x => vh B (chartAt E₂ q)
        (a4y x + (0, s)) a b -
          btP 2 x
            (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) 0 :=
    (he.iteratedFDeriv ℝ j).self_of_nhds
  rw [hd]
  exact (nQ delta B hB horder q s hs j hj a b).trans zL
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wWf (n : ℕ) :
    pvz.{u} n := by
  intro M _ _ _ g D
  exact D.dPh
theorem pvA (n : ℕ) :
    lPk.{u} n :=
  wWg n (wWf n)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem wKj {g h : RiemannianMetric 3 E}
    (D : aO g) (D' : aO h) (x : E) {epsilon K : ℝ}
    (hepsilon : 0 ≤ epsilon) (cQ : epsilon ≤ 1 / 4) (hK : 0 ≤ K)
    (kq : D.iQ x ≤ K)
    (yJ : ∀ j ≤ 2,
      g.acp (D.aaC (aUL g h) j) x ≤ epsilon) :
    |D'.aF x| ≤ 72 * (K + 3) := by
  classical
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : E → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let b := h.orthonormalBasis x
  have hdim : Module.finrank ℝ (Qf (𝓡 3) x) = 3 := by
    unfold TangentSpace
    simp
  have hpos (v : E) : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have hsq (v : E) : g.cV x v ^ 2 = g.inner x v v := Real.sq_sqrt (hpos v)
  have hunit (i) : h.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
  have dSX (i) : g.inner x (b i) (b i) ≤ 2 := by
    have hz := ebf D 0 x (yJ 0 (by omega)) ![b i, b i]
    simp! only [Nat.add_zero, aO.aaC,
      aUL, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← sq, hsq, hunit] at hz
    have hm := mul_le_mul_of_nonneg_right cQ (hpos (b i))
    have hl := (abs_le.mp hz).1
    linarith
  let d := (K + 3) * epsilon + 10 * epsilon ^ 2
  have hcoef : K + d ≤ 2 * (K + 3) := by
    have hm := mul_le_mul_of_nonneg_left cQ (show 0 ≤ K + 3 by linarith)
    have hs : epsilon ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      sq_le_sq₀ hepsilon (by norm_num) |>.mpr cQ
    dsimp [d]
    nlinarith
  have eph : 0 ≤ 2 * (K + 3) := by positivity
  have hterm (i j : Fin (Module.finrank ℝ (Qf (𝓡 3) x))) :
      |D'.jW x (b i) (b j) (b i) (b j)| ≤ 8 * (K + 3) := by
    let A := g.inner x (b i) (b i) * g.inner x (b j) (b j)
    have hA0 : 0 ≤ A := mul_nonneg (hpos _) (hpos _)
    have hA : A ≤ 4 := by
      have h := mul_le_mul (dSX i) (dSX j) (hpos (b j))
        (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using h
    have hprod : g.cV x (b i) * g.cV x (b j) *
        g.cV x (b i) * g.cV x (b j) = A := by
      dsimp [A]
      rw [← hsq, ← hsq]
      ring
    have hd := jN1 D D' x hepsilon cQ kq yJ
      (b i) (b j) (b i) (b j)
    rw [hprod] at hd
    have hb := D.jf7 x (b i) (b j) (b i) (b j)
    have hb' : |D.jW x (b i) (b j) (b i) (b j)| ≤ K * A := by
      have he : D.iQ x * g.cV x (b i) *
          g.cV x (b j) * g.cV x (b i) * g.cV x (b j) =
            D.iQ x * A := by rw [← hprod]; ring
      rw [he] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right kq hA0)
    calc
      _ ≤ |D'.jW x (b i) (b j) (b i) (b j) -
          D.jW x (b i) (b j) (b i) (b j)| +
          |D.jW x (b i) (b j) (b i) (b j)| :=
        by simpa only [sub_add_cancel] using
          abs_add_le (D'.jW x (b i) (b j) (b i) (b j) -
            D.jW x (b i) (b j) (b i) (b j))
            (D.jW x (b i) (b j) (b i) (b j))
      _ ≤ d * A + K * A := add_le_add hd hb'
      _ = (K + d) * A := by ring
      _ ≤ 2 * (K + 3) * A := mul_le_mul_of_nonneg_right hcoef hA0
      _ ≤ 2 * (K + 3) * 4 := mul_le_mul_of_nonneg_left hA eph
      _ = _ := by ring
  change |∑ i, ∑ j, D'.jW x (b i) (b j) (b i) (b j)| ≤ _
  calc
    _ ≤ ∑ i, ∑ j, |D'.jW x (b i) (b j) (b i) (b j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qf (𝓡 3) x)),
        ∑ _j : Fin (Module.finrank ℝ (Qf (𝓡 3) x)), 8 * (K + 3) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by simp [hdim]; ring
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology Bundle BigOperators
universe u v
namespace PoincareMT.rH
theorem iqZ {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x : M) :
    |D.aF x| ≤ (n : ℝ) ^ 2 * D.iQ x := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hb (i) : g.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
  have hdim : Module.finrank ℝ (Qf (𝓡 n) x) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  calc
    _ ≤ ∑ i, |D.e4 x (b i) (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qf (𝓡 n) x)),
        (n : ℝ) * D.iQ x := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [hb, mul_one] using M04.cz7 D x (b i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
      ring
local notation "E" => cZ
noncomputable local instance afbH :
    Qi (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbI :
    Qn ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem lMk (g0 : k5)
    {K : Set E} (hK : Qk K) (m : ℕ) :
    ∃ delta alpha Z K0 : ℝ, 0 < delta ∧ 0 < alpha ∧ 1 ≤ Z ∧ 1 ≤ K0 ∧
      ∀ (S : l5.{u}) (g : RiemannianMetric 3 S.carrier)
        (tip : S.carrier) (scale eta : ℝ) (Q : azy g0 S g tip scale eta),
      eta ≤ delta → ∀ (N : l5.{v}) (gN : RiemannianMetric 3 N.carrier)
        (D : aO gN) (e : Qh (𝓡 3) (𝓡 3) E N.carrier ∞),
      e.source ⊆ K → EqOn (gN.c7 e) Q.a0U e.source →
      (∀ x ∈ e.source,
        (∀ w : E, alpha * ‖w‖ ^ 2 ≤ gN.c7 e x w w) ∧
        (∀ w : E, gN.c7 e x w w ≤ Z * ‖w‖ ^ 2) ∧
        ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j (gN.c7 e) x‖ ≤ Z) ∧
      (∀ y ∈ e.target, ∀ j ≤ m, D.aah j y ≤ K0) ∧
      (∀ y ∈ e.target, D.aF y ≤ 9 * K0) := by
  obtain ⟨delta, alpha, Z, hdelta, aal, hZ, hcoeff⟩ :=
    jNR.{u} g0 hK (m + 2)
  obtain ⟨K0, hK0, kq⟩ := wKE m aal Z
  refine ⟨delta, alpha, Z, K0, hdelta, aal, hZ, hK0, ?_⟩
  intro S g tip scale eta Q cQ N gN D e hsub ace
  obtain ⟨_hdomain, d7⟩ := hcoeff S g tip scale eta Q cQ
  have qO (x : E) (hx : x ∈ e.source) :
      (∀ w : E, alpha * ‖w‖ ^ 2 ≤ gN.c7 e x w w) ∧
      ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j (gN.c7 e) x‖ ≤ Z := by
    have heq : gN.c7 e =ᶠ[𝓝 x] Q.a0U :=
      eventually_of_mem (e.open_source.mem_nhds hx) ace
    refine ⟨?_, ?_⟩
    · rw [heq.eq_of_nhds]
      exact (d7 x (hsub hx)).1
    · intro j hj
      rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
      exact (d7 x (hsub hx)).2 j hj
  have aar (y : N.carrier) (hy : y ∈ e.target) (j : ℕ) (hj : j ≤ m) :
      D.aah j y ≤ K0 := by
    have hx := e.map_target hy
    have h := kq gN D e.open_source e.contMDiffOn (fun x hx =>
      ⟨(e.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hx).mfderivToContinuousLinearEquiv
        (by simp), rfl⟩) (e.invFun y) hx (qO _ hx).1 (qO _ hx).2 j hj
    exact (congrArg (fun z => D.aah j z) (e.right_inv hy)).symm.trans_le h
  refine ⟨?_, aar, ?_⟩
  · intro x hx
    refine ⟨(qO x hx).1, ?_, (qO x hx).2⟩
    intro w
    have hnorm : ‖gN.c7 e x‖ ≤ Z := by
      simpa only [norm_iteratedFDeriv_zero] using (qO x hx).2 0 (Nat.zero_le _)
    calc
      _ ≤ |gN.c7 e x w w| := le_abs_self _
      _ ≤ ‖gN.c7 e x‖ * ‖w‖ * ‖w‖ :=
        (gN.c7 e x).le_opNorm₂ w w
      _ ≤ Z * ‖w‖ ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hnorm (sq_nonneg ‖w‖)]
  · intro y hy
    have h0 := aar y hy 0 (Nat.zero_le m)
    rw [D.aXU] at h0
    have hscalar := iqZ D y
    norm_num only [Nat.cast_ofNat, Nat.reducePow] at hscalar
    exact (le_abs_self _).trans (hscalar.trans (mul_le_mul_of_nonneg_left h0 (by norm_num)))
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 16
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open M36 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable local instance afaL :
    Qi (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afaM :
    Qn ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afaN :
    Qi (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afaO :
    Qn ℝ (afh 3) := Prod.normedSpace
theorem jOz
    {M : Type*} [Qb M] [Qc E M] [Qd (𝓡 3) ∞ M]
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (F : bY 3 M J)
    {U : Set E} (hU : IsOpen U) {f : E → M} (hf : Ql (𝓡 3) (𝓡 3) ∞ f U)
    {x : E} (hx : x ∈ U) :
    Qo (fun t => aax ((F.metric t).c7 f) x) J := by
  let B : ℝ × E → aaT 3 := fun z => (F.metric z.1).c7 f z.2
  let B1 : ℝ × E → E →L[ℝ] aaT 3 :=
    fun z => fderiv ℝ (fun y => B (z.1, y)) z.2
  let B2 : ℝ × E → E →L[ℝ] E →L[ℝ] aaT 3 :=
    fun z => fderiv ℝ (fun y => B1 (z.1, y)) z.2
  have h0 : Qm ℝ ∞ B (J ×ˢ U) := bdY F hU hf
  have h1 : Qm ℝ ∞ B1 (J ×ˢ U) := fTF h0 hJ hU
  have h2 : Qm ℝ ∞ B2 (J ×ˢ U) := fTF h1 hJ hU
  have h : Qo (fun z => (B z, B1 z, B2 z)) (J ×ˢ U) :=
    h0.continuousOn.prodMk (h1.continuousOn.prodMk h2.continuousOn)
  change ContinuousOn (fun t => (B (t, x), B1 (t, x), B2 (t, x))) J
  exact h.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hx⟩)
theorem ppM {C theta : ℝ}
    (hC : 0 < C) (lX : theta < 1) :
    ∃ oB : ℝ, 0 < oB ∧ ∀ epsilon : ℝ,
      0 < epsilon → epsilon ≤ oB → ∀ t ∈ Icc (0 : ℝ) theta,
      ∀ B : abl, acF epsilon t B →
      ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
        aax (amj B z.1 z.2) 0 ∈
          bk6 C (e 0) (e 2) := by
  obtain ⟨delta, hdelta, aby⟩ := wJL hC lX
  refine ⟨min (1 / 2) (delta / 810), lt_min (by norm_num) (by positivity), ?_⟩
  intro epsilon hepsilon cQ t ht B hB z hz
  have kF := cQ.trans (min_le_left _ _)
  have dMR := cQ.trans (min_le_right _ _)
  have horder : 2 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, inv_eq_one_div, le_div_iff₀ hepsilon]
    linarith only [kF]
  apply aby t ht
  exact (jOh hepsilon ht.1 (ht.2.trans_lt lX)
    hB horder z hz).trans (by linarith only [dMR])
theorem wJM {g0 : k5}
    (S : agj g0) {C theta : ℝ}
    (hC : 0 < C) (aWv : 0 ≤ theta) (lX : theta < 1) :
    ∃ f : Qh (𝓡 3) (𝓡 3) E cZ ∞,
      0 ∈ f.source ∧
      Qk ((fun t => aax ((S.flow.metric t).c7 f) 0) ''
        Icc (0 : ℝ) theta) ∧
      ∀ t ∈ Icc (0 : ℝ) theta,
        aax ((S.flow.metric t).c7 f) 0 ∈
          bk6 C (e 0) (e 2) := by
  obtain ⟨epsilon, hepsilon, aby⟩ := ppM hC lX
  have htime : theta ∈ Ico (0 : ℝ) S.flow.base.lifetime := by
    rw [S.aNY]
    exact ⟨aWv, lX⟩
  obtain ⟨A⟩ := S.asymptotic theta htime epsilon hepsilon
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem A.fk6).mp A.compact.ne_univ
  obtain ⟨N, hN⟩ := A.patches x hx
  obtain ⟨z, _hz⟩ := N.brd
  let f := dpP N z 0
  have hsource : (0 : E) ∈ f.source := by
    rw [lLO]
    simp only [map_zero, add_zero, mem_Ioo]
    exact ⟨neg_neg_of_pos (inv_pos.mpr hepsilon), inv_pos.mpr hepsilon⟩
  have acg : aiP epsilon (Icc (0 : ℝ) theta)
      (fun t => oP (S.flow.metric t) N.coordinate) := by
    simpa only [ev1, zero_add, div_one, one_mul] using hN
  have afe := jOz
    (uniqueDiffOn_Ico 0 S.flow.base.lifetime) S.flow.base.flow
    f.open_source f.contMDiffOn hsource
  have hsub : Icc (0 : ℝ) theta ⊆ Ico (0 : ℝ) S.flow.base.lifetime := by
    intro t ht
    exact ⟨ht.1, ht.2.trans_lt htime.2⟩
  refine ⟨f, hsource, isCompact_Icc.image_of_continuousOn (afe.mono hsub), ?_⟩
  intro t ht
  have lZ : acF epsilon t
      (oP (S.flow.metric t) N.coordinate) := by
    obtain ⟨bound, hbound, qO⟩ := acg.2
    exact ⟨acg.1 t ht, bound, hbound, qO t ht⟩
  have nQ := aby epsilon hepsilon le_rfl t ht _ lZ (z, 0)
    ⟨neg_neg_of_pos (inv_pos.mpr hepsilon), inv_pos.mpr hepsilon⟩
  have heq : (S.flow.metric t).c7 f =ᶠ[𝓝 (0 : E)]
      amj (oP (S.flow.metric t) N.coordinate) z 0 :=
    eventually_of_mem (f.open_source.mem_nhds hsource) (fun p hp =>
      ppN N z 0 (S.flow.metric t) hp)
  have htwo : aax ((S.flow.metric t).c7 f) 0 =
      aax (amj
        (oP (S.flow.metric t) N.coordinate) z 0) 0 := by
    simp only [aax, heq.eq_of_nhds, heq.fderiv_eq,
      (heq.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact htwo ▸ nQ
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
theorem ebb
    {F : kW.{u}} {C : l5.{u}}
    {origin scale b : ℝ} {I J : Set ℝ} {U V : Set C.carrier}
    (e : rJ F C origin scale I U)
    (f : rJ F C origin scale J V)
    (hb : 0 ≤ b) (hI : Icc 0 b ⊆ I) (hJ : Icc 0 b ⊆ J)
    (x : C.carrier) (hx : x ∈ U) (hy : x ∈ V)
    (oC : e.forward 0 (hI ⟨le_rfl, hb⟩) x =
      f.forward 0 (hJ ⟨le_rfl, hb⟩) x) :
    e.forward b (hI ⟨hb, le_rfl⟩) x = f.forward b (hJ ⟨hb, le_rfl⟩) x := by
  classical
  let clock : ℝ ≃o ℝ :=
    (OrderIso.divRight₀ scale e.iO).trans (OrderIso.addLeft origin)
  have htime (s : ℝ) (hs : s ∈ Icc 0 b) : clock s ∈ F.vO :=
    e.afN (mem_image_of_mem _ (hI hs))
  have aar : Icc (clock 0) (clock b) ⊆ F.vO :=
    F.aJc.out (htime 0 ⟨le_rfl, hb⟩) (htime b ⟨hb, le_rfl⟩)
  let events := clock ⁻¹' F.lG ∩ Ioc 0 b
  have hfinite : events.Finite := by
    apply ((F.chl isCompact_Icc aar).preimage
      clock.injective.injOn).subset
    intro s hs
    exact ⟨hs.1, clock.monotone hs.2.1.le, clock.monotone hs.2.2⟩
  let Q (s : ℝ) := ∀ hs : s ∈ Icc 0 b,
    e.forward s (hI hs) x = f.forward s (hJ hs) x
  have hQ0 : Q 0 := fun _ => oC
  have l7 : ∀ s ∈ Icc 0 b, ∀ t ∈ Icc 0 b, s < t →
      Disjoint (hfinite.toFinset : Set ℝ) (Ioc s t) → Q s → Q t := by
    intro s hs t ht hst hfree hQs htQ
    have hK : Icc (clock s) (clock t) ⊆ F.vO :=
      F.aJc.out (htime s hs) (htime t ht)
    have hNo : Disjoint F.lG (Ioc (clock s) (clock t)) := by
      apply Set.disjoint_left.mpr
      intro T hT hTI
      have hsT : s < clock.symm T := by
        apply clock.strictMono.lt_iff_lt.mp
        simpa only [OrderIso.apply_symm_apply] using hTI.1
      have hTt : clock.symm T ≤ t := by
        apply clock.le_iff_le.mp
        simpa only [OrderIso.apply_symm_apply] using hTI.2
      have hmem : clock.symm T ∈ hfinite.toFinset := by
        apply hfinite.mem_toFinset.mpr
        exact ⟨by simpa only [mem_preimage, OrderIso.apply_symm_apply] using hT,
          hs.1.trans_lt hsT, hTt.trans ht.2⟩
      exact Set.disjoint_left.mp hfree hmem ⟨hsT, hTt⟩
    have h1 := e.aNd (clock s) (clock t) (clock.strictMono hst) hK hNo
      s (hI hs) t (hI htQ) ⟨le_rfl, (clock.strictMono hst).le⟩
      ⟨(clock.strictMono hst).le, le_rfl⟩ x hx
    have h2 := f.aNd (clock s) (clock t) (clock.strictMono hst) hK hNo
      s (hJ hs) t (hJ htQ) ⟨le_rfl, (clock.strictMono hst).le⟩
      ⟨(clock.strictMono hst).le, le_rfl⟩ x hy
    rw [hQs hs] at h1
    exact h1.symm.trans h2
  have ae3 : ∀ t ∈ hfinite.toFinset, (∀ s ∈ Ico 0 t, Q s) → Q t := by
    intro t ht aeH htQ
    have htE := hfinite.mem_toFinset.mp ht
    have hT : origin + t / scale ∈ F.lG := htE.1
    let : Nonempty (F.slice (origin + t / scale)).carrier := ⟨e.forward t (hI htQ) x⟩
    obtain ⟨r, hr, hr'⟩ := gEF e.iO htE.2.1
      (F.event (origin + t / scale) hT).ag9
    have hrI : r ∈ Icc 0 b := ⟨hr.1, hr.2.le.trans htQ.2⟩
    have h1 := e.aY5 t (hI htQ) hT r (hI hrI) hr' x hx
    have h2 := f.aY5 t (hJ htQ) hT r (hJ hrI) hr' x hy
    rw [aeH r hr hrI] at h1
    exact h1.symm.trans h2
  have hall := Poincare.wEW hfinite.toFinset
    (fun _ hs => (hfinite.mem_toFinset.mp hs).2) Q hQ0 l7 ae3
  exact hall b ⟨hb, le_rfl⟩ ⟨hb, le_rfl⟩
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
local notation "V" => aaT 3
noncomputable local instance afcj : Qi V :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afck : Qn ℝ V :=
  ContinuousLinearMap.toNormedSpace
theorem wMS
    (g0 : k5) {T : ℝ} (hT : 0 < T)
    (f : ℕ → ℝ × E → V)
    (hsmooth : ∀ R : ℝ, 0 < R → ∀ᶠ k in atTop,
      Qm ℝ ∞ (f k) (Ioo 0 T ×ˢ g0.metric.ball 0 R))
    (hbound : ∀ R : ℝ, 0 < R → ∀ K : Set (ℝ × E),
      Qk K → K ⊆ Ioo 0 T ×ˢ g0.metric.ball 0 R → ∀ m : ℕ,
        ∃ C : ℝ, ∀ᶠ k in atTop, ∀ p ∈ K, ‖iteratedFDeriv ℝ m (f k) p‖ ≤ C)
    (hsymm : ∀ p ∈ Ioo 0 T ×ˢ (univ : Set E),
      ∀ᶠ k in atTop, ∀ v w, f k p v w = f k p w v)
    (hell : ∀ p ∈ Ioo 0 T ×ˢ (univ : Set E), ∃ a : ℝ, 0 < a ∧
      ∀ᶠ k in atTop, ∀ v : E, a * ‖v‖ ^ 2 ≤ f k p v v)
    (aoC : ∀ p ∈ Ioo 0 T ×ˢ (univ : Set E), ∀ᶠ k in atTop,
      HasDerivAt (fun t => f k (t, p.2))
        (a5C 3 (aax (fun x => f k (p.1, x)) p.2)) p.1)
    (ahL : ∀ m : ℕ, ∀ x : E,
      Tendsto (fun k => iteratedFDeriv ℝ m (fun y => f k (0, y)) x) atTop
        (𝓝 (iteratedFDeriv ℝ m g0.metric.jd x)))
    (aYI : ∀ m : ℕ, ∀ K : Set E, Qk K → ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Ioo 0 T, ∀ x ∈ K, ∀ᶠ k in atTop,
        ‖iteratedFDeriv ℝ m (fun y => f k (t, y)) x -
          iteratedFDeriv ℝ m (fun y => f k (0, y)) x‖ ≤ L * t)
    (kq : ∀ T0 : ℝ, 0 ≤ T0 → T0 < T →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 < R → ∀ᶠ k in atTop,
        ∀ t ∈ Icc 0 T0, ∀ x ∈ g0.metric.ball 0 R,
          dT1 (aax (fun y => f k (t, y)) x) ≤ K) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ S : ao0 g0,
      S.lifetime = T ∧ aCh (fun k => f (sigma k))
        (fun p => (S.flow.metric p.1).jd p.2) atTop
        (Ioo 0 T ×ˢ univ) := by
  obtain ⟨sigma, oO, b, hb⟩ :=
    wMN g0 isOpen_Ioo f hsmooth hbound
  obtain ⟨S, hS, hconv⟩ := wMT g0 hT hb
    (fun p hp => oO.tendsto_atTop.eventually (hsymm p hp))
    (fun p hp => by
      obtain ⟨a, ha, he⟩ := hell p hp
      exact ⟨a, ha, oO.tendsto_atTop.eventually he⟩)
    (fun p hp => oO.tendsto_atTop.eventually (aoC p hp))
    (fun m x => (ahL m x).comp oO.tendsto_atTop)
    (fun m K hK => by
      obtain ⟨L, hL, hmod⟩ := aYI m K hK
      exact ⟨L, hL, fun t ht x hx => oO.tendsto_atTop.eventually (hmod t ht x hx)⟩)
    (fun T0 hT0 dpT => by
      obtain ⟨K, hK, wMU⟩ := kq T0 hT0 dpT
      exact ⟨K, hK, fun R hR => oO.tendsto_atTop.eventually (wMU R hR)⟩)
  exact ⟨sigma, oO, S, hS, hconv⟩
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open M36 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afaf :
    Qi (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afag :
    Qn ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afah :
    Qi (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afai :
    Qn ℝ (afh 3) := Prod.normedSpace
theorem wI2 :
    ∃ oB : ℝ, 0 < oB ∧ ∀ epsilon : ℝ,
      0 < epsilon → epsilon ≤ oB → ∀ B : abl,
      acF epsilon 0 B → ∀ z : e8,
      z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
        (1 / 2 : ℝ) < aFc
          (aax (amj B z.1 z.2) 0) := by
  have oq : (1 / 2 : ℝ) < aFc (bv9 0) := by
    rw [pqi zero_lt_one]
    norm_num
  have iJ := (ctD
    (iqT zero_lt_one)).continuousAt.eventually
      (lt_mem_nhds oq)
  obtain ⟨d, hd, lU⟩ := Metric.mem_nhds_iff.mp iJ
  refine ⟨min (1 / 2) (d / 1620), lt_min (by norm_num) (by positivity), ?_⟩
  intro epsilon hepsilon cQ B hB z hz
  have kF := cQ.trans (min_le_left _ _)
  have hdelta := cQ.trans (min_le_right _ _)
  have horder : 2 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, inv_eq_one_div, le_div_iff₀ hepsilon]
    linarith only [kF]
  apply lU
  rw [Metric.mem_ball, dist_eq_norm]
  exact (jOh hepsilon le_rfl zero_lt_one hB
    horder z hz).trans_lt (by linarith)
theorem wI3 :
    ∃ oB : ℝ, 0 < oB ∧
      ∀ {M : Type*} [Qb M] [Qc E M]
        [Qd (𝓡 3) ∞ M] [T2Space M]
        {g : RiemannianMetric 3 M} (N : d9 g), N.epsilon ≤ oB →
      ∀ x ∈ N.carrier,
        N.connection.aF N.center < 2 * N.connection.aF x := by
  obtain ⟨oB, aQs, hbound⟩ := wI2
  refine ⟨oB, aQs, ?_⟩
  intro M _ _ _ _ g N cQ x hx
  let z := N.dD x
  have hz := (N.aa3 x hx).2
  have hzero := bmU N hz
  let f := aku N z.1 z.2
  have hcoeff : (aZW N).c7 f =ᶠ[𝓝 (0 : E)]
      amj (fun q v w => byE N q v w) z.1 z.2 :=
    eventually_of_mem ((bjo N z.2).mem_nhds hzero)
      (fun _ hp => evk N z.1 z.2 hp)
  have htwo : aax ((aZW N).c7 f) 0 =
      aax (amj
        (fun q v w => byE N q v w) z.1 z.2) 0 := by
    simp only [aax, hcoeff.eq_of_nhds, hcoeff.fderiv_eq,
      (hcoeff.fderiv (𝕜 := ℝ)).fderiv_eq]
  have hscalar := hbound N.epsilon N.epsilon_pos cQ
    (fun q v w => byE N q v w) N.aj0.close z hz
  rw [← htwo, fUN (aZW N)
    (cnj N) (bjo N z.2)
    (fun p hp => (a9g N z.1 z.2 hp).contMDiffWithinAt)
    (fun p hp => chv N z.1 z.2 hp) hzero] at hscalar
  have hfx : f 0 = x := (cJg N z.1 z.2).trans
    (bk7 N hx)
  change (1 / 2 : ℝ) < (cnj N).aF (f 0) at hscalar
  rw [hfx] at hscalar
  have hhom : ame g (aZW N) (Diffeomorph.refl (𝓡 3) M ∞)
      (N.connection.aF N.center) := by
    intro y v w
    simp only [Diffeomorph.coe_refl, mfderiv_id]
    rfl
  have jg := M13.bgV g (aZW N)
    (Diffeomorph.refl (𝓡 3) M ∞) _ N.aiy hhom
    N.connection (cnj N) x
  change (cnj N).aF x =
    N.connection.aF x / N.connection.aF N.center at jg
  rw [jg] at hscalar
  have hmul := (lt_div_iff₀ N.aiy).mp hscalar
  linarith
end PoincareMT.rH
end
