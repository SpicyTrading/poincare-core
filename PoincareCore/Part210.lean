/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Data.Finset.Sum
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import PoincareCore.Part206
import PoincareCore.Part207
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => MeasurableSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => BorelSpace
local notation:max "Qh" => ConnectedSpace
local notation:max "Qi" => IsCompact
local notation:max "Qj" => PartialDiffeomorph
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => HasDerivWithinAt
local notation:max "Qn" => OpenPartialHomeomorph
local notation:max "Qo" => MetricSpace
local notation:max "Qp" => ContMDiffOn
local notation:max "Qq" => NoncompactSpace
local notation:max "Qr" => ContMDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
open CategoryTheory HomologicalComplex
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open Proofs.M02.Topology Proofs.M59
theorem aeMG
    (P02 : bLV.{u})
    (mK : ∀ (J : Type u) [PartialOrder J] [Fintype J]
      {E : Type u} [Qa E] (p : C(E, (aJm J).space)),
      IsCoveringMap p → QuasiIso (SSet.chainComplexMap
        (dH7 p (nerve J) (cVi J)) akY.{u})) :
    kEf.{u} := by
  intro M E _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp d hd c r a
  obtain ⟨J, hJ, fJ, ⟨e⟩, _⟩ := frJ (M := M)
  let := hJ
  let := fJ
  let e' : (aJm (ULift.{u} J)).space ≃ₜ M :=
    (aeNI J).trans e
  let p' : C(E, (aJm (ULift.{u} J)).space) :=
    ⟨fun z => e'.symm (p z), e'.symm.continuous.comp p.continuous⟩
  have hp' : IsCoveringMap p' := hp.homeomorph_comp e'.symm
  have hd' : p'.comp d = p' := by
    ext z : 1
    exact congrArg e'.symm (ContinuousMap.congr_fun hd z)
  exact aeNJ
    P02 p' hp' (ULift.{u} J) (cVi (ULift.{u} J))
    (mK _ p' hp') d hd' c r a
end PoincareMT
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation
noncomputable section
set_option maxRecDepth 3000
open Set Filter Topology MeasureTheory Function
open PoincareMT Poincare.GromovHausdorff Poincare.Alexandrov Poincare.apI
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle
private theorem suk
    {m k : ℕ} {δ H : ℝ} (A : a2u m k δ H) :
    Qi A.cN1 := by
  let : Nonempty A.carrier := ⟨A.a0i⟩
  let : Qo A.carrier := A.metric.toMetricSpace
  have hcompact := A.metric.e8D A.complete
    A.aoa.continuous A.domain A.value A.a0i (3/2)
    (fun y hy => A.buffer y (hy.trans (ENNReal.ofReal_le_ofReal (by norm_num))))
  have he : {z : afj A.joint A.domain A.value |
      (A.metric.edist A.a0i (abe A.joint A.domain A.value z)).toReal ≤ 3/2} =
      {z : afj A.joint A.domain A.value |
        A.metric.edist A.a0i (abe A.joint A.domain A.value z) ≤
          ENNReal.ofReal (3/2)} := by
    ext z
    change _ ≤ (3/2 : ℝ) ↔ _ ≤ ENNReal.ofReal (3/2)
    constructor
    · intro hz
      rw [← ENNReal.ofReal_toReal (A.metric.edist_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hz
    · exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
  rw [a2u.cN1,he]
  exact hcompact.image (b8O A.joint A.domain A.value).continuous
theorem PoincareMT.ssg
    {m k : ℕ} {δ H : ℝ} (A : ℕ → PoincareMT.a2u m k δ H)
    (T : aQW.{0})
    (K : TopologicalSpace.NonemptyCompacts T.aoy.carrier)
    (hlim : PoincareMT.d2C A T K)
    {aMd c aJv cap : ℝ}
    (cqO : 0 ≤ aMd) (aec : aMd < c)
    (aeB : c < aJv) (cx1 : aJv < 1) (hcap : 0 < cap) :
    let Y := T.aoy
    let incl := fun j => abe (A j).joint (A j).domain (A j).value
    ∃ s t ε : ℕ → ℝ,
      Tendsto s atTop atTop ∧ Tendsto t atTop atTop ∧
      (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ hs : ∀ j, (3/2 : ℝ) < s j, ∃ ht : ∀ j, (3/2 : ℝ) < t j,
      ∃ Q : ∀ j, bpS
        (asB (A j).cN4 (s j) ((by norm_num : (0:ℝ)<3/2).trans (hs j)))
        (asB Y (t j) ((by norm_num : (0:ℝ)<3/2).trans (ht j))),
        Tendsto (fun j => bnZ (Q j)) atTop (𝓝 0) ∧
        ∃ hK : (K : Set Y.carrier) ⊆ Metric.closedBall Y.base (3/2),
        (∀ j (x : (A j).cN1), ∃ y : K,
          dist ((Q j).left ⟨x.val, Metric.mem_ball'.mpr
            (((A j).e8E x.val x.property).trans_lt (hs j))⟩)
            ((Q j).right ⟨y.val, Metric.mem_ball.mpr
              ((Metric.mem_closedBall.mp (hK y.property)).trans_lt (ht j))⟩) < ε j) ∧
        (∀ j (y : K), ∃ x : (A j).cN1,
          dist ((Q j).left ⟨x.val, Metric.mem_ball'.mpr
            (((A j).e8E x.val x.property).trans_lt (hs j))⟩)
            ((Q j).right ⟨y.val, Metric.mem_ball.mpr
              ((Metric.mem_closedBall.mp (hK y.property)).trans_lt (ht j))⟩) < ε j) ∧
        ∃ (B : Y.carrier → ℝ) (P S : Finset Y.carrier) (b ρ : ℝ),
          (∀ x, 0 < B x ∧ 2*B x ≤ cap) ∧
          (∀ x y : Y.carrier, 0 < dist x y → dist x y < 2*B x →
            aNs aMd x y) ∧
          (∀ x : Y.carrier, ∀ a : ℝ, 0 ≤ a → 2*a ≤ cap →
            (∀ y : Y.carrier, 0 < dist x y → dist x y < 2*a →
              aNs aMd x y) → a ≤ B x) ∧
          (P : Set Y.carrier) ⊆ K ∧
          ∃ hSK : (S : Set Y.carrier) ⊆ K,
          (S : Set Y.carrier) =
            {x | x ∈ K ∧ ∀ y ∈ K, y ≠ x → B y/4 ≤ dist y x} ∧
          (K : Set Y.carrier) \ (S : Set Y.carrier) ⊆
            ⋃ y ∈ P, Metric.ball y (B y/4) \ {y} ∧
          0 < b ∧ b ≤ cap ∧ 0 < ρ ∧ ρ < b/8 ∧
          (∀ i : S, ∀ y : Y.carrier, 0 < dist i.val y → dist i.val y ≤ 2*b →
            aNs aJv i.val y) ∧
          ∃ (ref : ∀ j, K → afj (A j).joint (A j).domain (A j).value)
            (q : ∀ j, S → afj (A j).joint (A j).domain (A j).value),
          ∃ href : ∀ j y, ((A j).metric.edist (A j).a0i (incl j (ref j y))).toReal ≤ 3/2,
          (∀ j y,
            dist ((Q j).left ⟨incl j (ref j y), Metric.mem_ball'.mpr ((href j y).trans_lt (hs j))⟩)
              ((Q j).right ⟨y.val, Metric.mem_ball.mpr
                ((Metric.mem_closedBall.mp (hK y.property)).trans_lt (ht j))⟩) < ε j) ∧
          (∀ y z : K,
            Tendsto (fun j => ((A j).metric.edist (incl j (ref j y)) (incl j (ref j z))).toReal)
              atTop (𝓝 (dist y.val z.val))) ∧
          (∀ y : K,
            Tendsto (fun j => ((A j).metric.edist (A j).a0i (incl j (ref j y))).toReal)
              atTop (𝓝 (dist Y.base y.val)) ∧
            aVe
              (fun j => (A j).metric.toBasedMetricSpace (incl j (ref j y))) (Y.bsk y.val)) ∧
          (∀ j i, ((A j).metric.edist (A j).a0i (incl j (q j i))).toReal ≤ 3/2) ∧
          (∀ j (i : S), letI := (A j).metric.toMetricSpace
            let v := incl j (ref j ⟨i.val,hSK i.property⟩)
            dist v (incl j (q j i)) ≤ ρ ∧
            aoR c b (incl j (q j i)) ≤ aoR c b v ∧
            ∀ z ∈ (A j).cN1, dist v z ≤ ρ →
              aoR c b (incl j (q j i)) ≤ 2*aoR c b z) ∧
          ∀ i : S,
            Tendsto (fun j => letI := (A j).metric.toMetricSpace
              aoR c b (incl j (ref j ⟨i.val,hSK i.property⟩))) atTop (𝓝 0) ∧
            Tendsto (fun j => letI := (A j).metric.toMetricSpace
              aoR c b (incl j (q j i))) atTop (𝓝 0) ∧
            Tendsto (fun j => ((A j).metric.edist
              (incl j (ref j ⟨i.val,hSK i.property⟩)) (incl j (q j i))).toReal) atTop (𝓝 0) ∧
            aVe
              (fun j => (A j).metric.toBasedMetricSpace (incl j (q j i))) (Y.bsk i.val) := by
  classical
  let Y := T.aoy
  let incl := fun j => abe (A j).joint (A j).domain (A j).value
  let g := fun j => (A j).metric
  let D := fun j => (A j).connection
  let p := fun j => (A j).a0i
  let E := fun j => (A j).cN1
  let (j : ℕ) : MetricSpace (A j).carrier := (A j).metric.toMetricSpace
  obtain ⟨kZ,ow,hconv,s,t,ε,bZz,ced,hεpos,hε,hs,ht,Q,hQ,hK,hbase,
    yI,wL⟩ := hlim
  let : ProperSpace Y.carrier := kZ
  let (j : ℕ) : ProperSpace (A j).cN4.carrier :=
    (A j).metric.a0j (A j).complete
  have hc : 0 ≤ c := cqO.trans aec.le
  have cx8 : 0 ≤ aJv := hc.trans aeB.le
  have hc1 : c < 1 := aeB.trans cx1
  have g6B : aMd < 1 := aec.trans hc1
  have hY := RiemannianMetric.jeE
    g p D (fun j => (A j).complete) (fun j => (A j).a6h) hconv
  have djE : ∀ α : ℝ, 0 < α → ∃ N : ℕ,
      bdk Y.carrier α N := by
    intro α hα
    obtain ⟨N,hN⟩ := RiemannianMetric.e8F
      (m+k) hα
    exact ⟨N,hN g p D (fun j => (A j).complete) (fun j => (A j).a6h) hconv⟩
  obtain ⟨B,hB,dw0,hBmax⟩ := jeI
    hY ow djE cqO g6B hcap
  obtain ⟨P,S,hPK,hSK,hS,hcover⟩ := ssX
    K.isCompact (fun x => B x/4) (fun x _ => div_pos (hB x).1 (by norm_num))
  obtain ⟨a8B,eHf,kGT,_⟩ := jeI
    hY ow djE cx8 cx1 hcap
  let J : Finset ℝ := insert cap (S.image (fun i => a8B i/2))
  have hJ : J.Nonempty := ⟨cap,by simp [J]⟩
  let b := J.min' hJ
  have hb : 0 < b := by
    have hmem : b ∈ J := Finset.min'_mem J hJ
    rcases Finset.mem_insert.mp hmem with h | h
    · simpa only [h] using hcap
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      simpa only [hi] using half_pos (eHf i).1
  have bBN : b ≤ cap := Finset.min'_le J cap (by simp [J])
  have hbi (i : S) : b ≤ a8B i.val/2 :=
    Finset.min'_le J (a8B i.val/2) (by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩)
  let ρ := b/16
  have hρ : 0 < ρ := div_pos hb (by norm_num)
  have hρb : ρ < b/8 := by dsimp [ρ]; linarith
  have awx (i : S) (y : Y.carrier) (hy : 0 < dist i.val y)
      (hyb : dist i.val y ≤ 2*b) : aNs aJv i.val y := by
    apply kGT i.val y hy
    have hi := hbi i
    have hipos := (eHf i.val).1
    linarith
  have hrefs := RiemannianMetric.suc
    g (fun j => (A j).complete) (fun j => (A j).joint) (fun j => (A j).domain)
    (fun j => (A j).value) (fun j => (A j).point) ow
    (by norm_num : (0:ℝ) ≤ 3/2) hs ht bZz ced hε Q hQ K hK wL
  choose v hv hmark hrad jeO using hrefs
  let ref := fun j y => v y j
  have href (j : ℕ) (y : K) :
      ((A j).metric.edist (A j).a0i (incl j (ref j y))).toReal ≤ 3/2 := hv y j
  have nNE (j : ℕ) (y : K) : incl j (ref j y) ∈ E j := ⟨ref j y,href j y,rfl⟩
  have emK (j : ℕ) (x y : (A j).cN4.carrier) :
      ∃ γ : ℝ → (A j).cN4.carrier, γ 0 = x ∧ γ 1 = y ∧
        ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
          dist (γ a) (γ b) = |a-b| *dist x y := by
    obtain ⟨_,_,γ,_,h0,h1,hmin⟩ :=
      (A j).metric.bzJ (A j).complete x y
    refine ⟨γ,h0,h1,?_⟩
    intro a ha b hb
    change ((A j).metric.edist (γ a) (γ b)).toReal =
      |a-b| *((A j).metric.edist x y).toReal
    rw [hmin a ha b hb,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  let (y : Y.carrier) : ProperSpace (Y.bsk y).carrier :=
    show ProperSpace Y.carrier from inferInstance
  have nNF (i : S) :
      Tendsto (fun j => aoR c b (incl j (ref j ⟨i.val,hSK i.property⟩)))
        atTop (𝓝 0) := by
    apply RiemannianMetric.sul
      g D (fun j => (A j).complete) (fun j => (A j).a6h)
      (fun j => incl j (ref j ⟨i.val,hSK i.property⟩))
      (jeO ⟨i.val,hSK i.property⟩) (R := 2*b) (by linarith) aeB
    intro y hy hyb
    exact awx i y hy hyb.le
  have ao3 (i : S) := RiemannianMetric.sua
    g (fun j => (A j).complete) E (fun j => suk (A j))
    hc1 hb hρ (fun j => incl j (ref j ⟨i.val,hSK i.property⟩))
    (fun j => nNE j ⟨i.val,hSK i.property⟩) (nNF i)
  choose q₀ hq₀ ajO using ao3
  choose q c7b hqeq using fun (i : S) (j : ℕ) => (hq₀ i j).1
  have b8Q (i : S) :
      Tendsto (fun j => ((A j).metric.edist
        (incl j (ref j ⟨i.val,hSK i.property⟩)) (incl j (q i j))).toReal)
        atTop (𝓝 0) := by
    have hz := suh
      emK ow (by norm_num : (0:ℝ) ≤ 3/2) E
      (fun j x hx => (A j).e8E x hx) hs ht bZz ced Q hQ
      (K : Set Y.carrier) K.isCompact hK hε yI ⟨i.val,hSK i.property⟩
      (fun j => ⟨incl j (ref j ⟨i.val,hSK i.property⟩),nNE j _⟩)
      (fun j => ⟨q₀ i j,(hq₀ i j).1⟩)
      (fun j => hmark ⟨i.val,hSK i.property⟩ j)
      (κ := 1/4) (by norm_num) hρ hb (by norm_num; linarith) bBN
      (fun j => (hq₀ i j).2.1) hc aec B hBmax
      (fun y hy hne => by
        have hi : i.val ∈ (S : Set Y.carrier) := i.property
        rw [hS] at hi
        simpa only [one_div_mul_eq_div] using hi.2 y hy hne)
      (ajO i)
    change Tendsto (fun j => ((A j).metric.edist
      (incl j (ref j ⟨i.val,hSK i.property⟩)) (q₀ i j)).toReal) atTop (𝓝 0) at hz
    simpa only [← hqeq,incl] using hz
  let vl (j : ℕ) (y : K) :
      (asB (A j).cN4 (s j) ((by norm_num : (0:ℝ)<3/2).trans (hs j))).carrier :=
    ⟨incl                        j (ref j y),Metric.mem_ball'.mpr ((href j y).trans_lt (hs j))⟩
  let vr (j : ℕ) (y : K) :
      (asB Y (t j) ((by norm_num : (0:ℝ)<3/2).trans (ht j))).carrier :=
    ⟨y.val,Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hK y.property)).trans_lt (ht j))⟩
  have c7g (j : ℕ) (y : K) : dist ((Q j).left (vl j y)) ((Q j).right (vr j y)) < ε j :=
    hmark y j
  have sun (y z : K) :
      Tendsto (fun j => ((A j).metric.edist (incl j (ref j y)) (incl j (ref j z))).toReal)
        atTop (𝓝 (dist y.val z.val)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (g := fun j => ε j+ε j) (fun _ => dist_nonneg)
    · intro j
      have hd := dist_dist_dist_le ((Q j).left (vl j y)) ((Q j).left (vl j z))
        ((Q j).right (vr j y)) ((Q j).right (vr j z))
      rw [(Q j).bgE.dist_eq,(Q j).beU.dist_eq] at hd
      exact hd.trans (add_le_add (c7g j y).le (c7g j z).le)
    · simpa only [add_zero] using hε.add hε
  let ql (j : ℕ) (i : S) :
      (asB (A j).cN4 (s j) ((by norm_num : (0:ℝ)<3/2).trans (hs j))).carrier :=
    ⟨incl                        j (q i j),Metric.mem_ball'.mpr ((c7b i j).trans_lt (hs j))⟩
  have dxb (i : S) :
      aVe
        (fun j => (A j).metric.toBasedMetricSpace (incl j (q i j))) (Y.bsk i.val) := by
    have suo : Tendsto (fun j =>
        dist ((Q j).left (ql j i)) ((Q j).right (vr j ⟨i.val,hSK i.property⟩)))
        atTop (𝓝 0) := by
      apply squeeze_zero (g := fun j => ((A j).metric.edist
        (incl j (ref j ⟨i.val,hSK i.property⟩)) (incl j (q i j))).toReal+ε j)
        (fun _ => dist_nonneg)
      · intro j
        have hd := dist_triangle ((Q j).left (ql j i))
          ((Q j).left (vl j ⟨i.val,hSK i.property⟩))
          ((Q j).right (vr j ⟨i.val,hSK i.property⟩))
        rw [(Q j).bgE.dist_eq] at hd
        change dist ((Q j).left (ql j i)) ((Q j).right (vr j ⟨i.val,hSK i.property⟩)) ≤
          dist (incl j (q i j)) (incl j (ref j ⟨i.val,hSK i.property⟩))+
            dist ((Q j).left (vl j ⟨i.val,hSK i.property⟩))
              ((Q j).right (vr j ⟨i.val,hSK i.property⟩)) at hd
        rw [dist_comm (incl j (q i j))] at hd
        exact hd.trans (add_le_add le_rfl (c7g j ⟨i.val,hSK i.property⟩).le)
      · simpa only [add_zero] using (b8Q i).add hε
    exact jeH
      emK ow (fun j => (by norm_num : (0:ℝ)<3/2).trans (hs j))
      (fun j => (by norm_num : (0:ℝ)<3/2).trans (ht j))
      bZz ced Q hQ (fun j => ql j i) (fun j => vr j ⟨i.val,hSK i.property⟩)
      i.val (Filter.Eventually.of_forall fun _ => rfl) suo
  refine ⟨s,t,ε,bZz,ced,hεpos,hε,hs,ht,Q,hQ,hK,yI,wL,
    B,P,S,b,ρ,hB,dw0,hBmax,hPK,hSK,hS,hcover,hb,bBN,hρ,hρb,awx,
    ref,fun j i => q i j,href,fun j y => hmark y j,sun,
    fun y => ⟨hrad y,jeO y⟩,fun j i => c7b i j,?_,?_⟩
  · intro j i
    simpa only [← hqeq,incl] using (hq₀ i j).2
  · intro i
    refine ⟨nNF i,?_,b8Q i,dxb i⟩
    simpa only [← hqeq,incl] using ajO i
theorem PoincareMT.ssj
    {m k : ℕ} {δ H : ℝ} (A : ℕ → a2u m k δ H)
    {Y : axe.{0}} (K : Set Y.carrier)
    {s t ε : ℕ → ℝ} (hs : ∀ j, (3/2 : ℝ) < s j) (ht : ∀ j, (3/2 : ℝ) < t j)
    (hε : Tendsto ε atTop (𝓝 0))
    (Q : ∀ j, bpS
      (asB (A j).cN4 (s j) ((by norm_num : (0:ℝ)<3/2).trans (hs j)))
      (asB Y (t j) ((by norm_num : (0:ℝ)<3/2).trans (ht j))))
    (hK : K ⊆ Metric.closedBall Y.base (3/2))
    (yI : ∀ j (x : (A j).cN1), ∃ y : K,
      dist ((Q j).left ⟨x.val, Metric.mem_ball'.mpr
        (((A j).e8E x.val x.property).trans_lt (hs j))⟩)
        ((Q j).right ⟨y.val, Metric.mem_ball.mpr
          ((Metric.mem_closedBall.mp (hK y.property)).trans_lt (ht j))⟩) < ε j)
    (ref : ∀ j, K → afj (A j).joint (A j).domain (A j).value)
    (href : ∀ j y, ((A j).metric.edist (A j).a0i
      (abe (A j).joint (A j).domain (A j).value (ref j y))).toReal ≤ 3/2)
    (hmark : ∀ j y,
      dist ((Q j).left ⟨abe (A j).joint (A j).domain (A j).value (ref j y),
        Metric.mem_ball'.mpr ((href j y).trans_lt (hs j))⟩)
        ((Q j).right ⟨y.val, Metric.mem_ball.mpr
          ((Metric.mem_closedBall.mp (hK y.property)).trans_lt (ht j))⟩) < ε j)
    {ι : Type*} (y : ι → K) (r : ι → ℝ)
    (hcover : (univ : Set K) ⊆ ⋃ i, Metric.ball (y i) (r i))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, letI := (A j).metric.toMetricSpace
      (A j).cN1 ⊆ ⋃ i, Metric.ball
        (abe (A j).joint (A j).domain (A j).value (ref j (y i))) (r i+η) := by
  let (j : ℕ) : MetricSpace (A j).carrier := (A j).metric.toMetricSpace
  filter_upwards [hε.eventually_lt_const (half_pos hη)] with j hj
  intro x hx
  obtain ⟨z,hxz⟩ := yI j ⟨x,hx⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (mem_univ z))
  refine mem_iUnion.mpr ⟨i,Metric.mem_ball.mpr ?_⟩
  let x' : (asB (A j).cN4 (s j)
      ((by norm_num : (0:ℝ)<3/2).trans (hs j))).carrier :=
    ⟨x,Metric.mem_ball'.mpr (((A j).e8E x hx).trans_lt (hs j))⟩
  let q' : (asB (A j).cN4 (s j)
      ((by norm_num : (0:ℝ)<3/2).trans (hs j))).carrier :=
    ⟨abe    (A j).joint (A j).domain (A j).value (ref j (y i)),
      Metric.mem_ball'.mpr ((href j (y i)).trans_lt (hs j))⟩
  let z' : (asB Y (t j) ((by norm_num : (0:ℝ)<3/2).trans (ht j))).carrier :=
    ⟨z.val,Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hK z.property)).trans_lt (ht j))⟩
  let y' : (asB Y (t j) ((by norm_num : (0:ℝ)<3/2).trans (ht j))).carrier :=
    ⟨(y                       i).val,Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp (hK (y i).property)).trans_lt (ht j))⟩
  have hxz' : dist ((Q j).left x') ((Q j).right z') < ε j := hxz
  have hqy : dist ((Q j).left q') ((Q j).right y') < ε j := hmark j (y i)
  have hzy : dist ((Q j).right z') ((Q j).right y') < r i := by
    rw [(Q j).beU.dist_eq]
    exact Metric.mem_ball.mp hi
  have htri := dist_triangle4 ((Q j).left x') ((Q j).right z')
    ((Q j).right y') ((Q j).left q')
  rw [dist_comm ((Q j).right y') ((Q j).left q'),(Q j).bgE.dist_eq] at htri
  change dist x' q' < r i+η
  linarith
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation
noncomputable section
open Set Filter Topology MeasureTheory Function
open Poincare.GromovHausdorff
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle
open Poincare.Alexandrov
namespace PoincareMT
theorem ss7
    (m k : ℕ) (hn : 1 ≤ m+k) (θ : ℝ) (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ δ H : ℝ,
      (∀ C : ℝ, ∃ A : a2u m k δ H, C < A.cj9) →
      ∃ A : ℕ → a2u m k δ H,
      ∃ S : aQW.{0},
      ∃ K : TopologicalSpace.NonemptyCompacts S.aoy.carrier,
        d2C A S K ∧
        Tendsto (fun j => (A j).cj9) atTop atTop ∧
        bdk S.aoy.carrier θ N ∧
        (∀ α : ℝ, 0 < α → ∃ L : ℕ,
          bdk S.aoy.carrier α L) ∧
        dxa θ (K : Set S.aoy.carrier) ≤ N ∧
        ∀ (A' : ℕ → a2u m k δ H)
          (S' : aQW.{0})
          (K' : TopologicalSpace.NonemptyCompacts S'.aoy.carrier),
          d2C A' S' K' →
          Tendsto (fun j => (A' j).cj9) atTop atTop →
          dxa θ (K' : Set S'.aoy.carrier) ≤
            dxa θ (K : Set S.aoy.carrier) := by
  classical
  obtain ⟨N, hN⟩ :=
    RiemannianMetric.e8F.{0}
      (m+k) hθ
  refine ⟨N, ?_⟩
  intro δ H abo
  let ranks : Set ℕ := {r | ∃ A : ℕ → a2u m k δ H,
    ∃ S : aQW.{0},
    ∃ K : TopologicalSpace.NonemptyCompacts S.aoy.carrier,
      d2C A S K ∧
      Tendsto (fun j => (A j).cj9) atTop atTop ∧
      dxa θ (K : Set S.aoy.carrier) = r}
  have hnonempty : ranks.Nonempty := by
    obtain ⟨A, _, hdiv⟩ := ssB abo
    obtain ⟨φ, hφ, S, K, hlim⟩ := nM2 hn A
    exact ⟨_, (fun j => A (φ j)), S, K, hlim, hdiv.comp hφ.tendsto_atTop, rfl⟩
  have hbound : ∀ r ∈ ranks, r ≤ N := by
    rintro r ⟨A, S, K, hlim, _, hrank⟩
    have azd := hN (fun j => (A j).metric) (fun j => (A j).a0i)
      (fun j => (A j).connection) (fun j => (A j).complete)
      (fun j => (A j).a6h) hlim.2.2.1
    rw [← hrank]
    exact (jeG K.nonempty azd).2.2
  have hbounded : BddAbove ranks := ⟨N, hbound⟩
  obtain ⟨A, S, K, hlim, hdiv, hrank⟩ := Nat.sSup_mem hnonempty hbounded
  have azd := hN (fun j => (A j).metric) (fun j => (A j).a0i)
    (fun j => (A j).connection) (fun j => (A j).complete)
    (fun j => (A j).a6h) hlim.2.2.1
  refine ⟨A, S, K, hlim, hdiv, azd, ?_,
    (jeG K.nonempty azd).2.2, ?_⟩
  · intro α hα
    obtain ⟨L, hL⟩ :=
      RiemannianMetric.e8F.{0}
        (m+k) hα
    exact ⟨L, hL (fun j => (A j).metric) (fun j => (A j).a0i)
      (fun j => (A j).connection) (fun j => (A j).complete)
      (fun j => (A j).a6h) hlim.2.2.1⟩
  · intro A' S' K' hlim' fCw
    rw [hrank]
    exact le_csSup hbounded ⟨A', S', K', hlim', fCw, rfl⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation
noncomputable section
open Set Filter Topology MeasureTheory Function
open Poincare.GromovHausdorff
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle
namespace PoincareMT
private theorem ssN
    {n : ℕ} {M : Type*} [Qa M]
    [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {a : ℝ} (ha : 0 < a) (p x : M) (r : ℝ) :
    (ac3 g a ha).edist p x ≤ ENNReal.ofReal (Real.sqrt a*r) ↔
      g.edist p x ≤ ENNReal.ofReal r := by
  rw [beT, ENNReal.ofReal_mul (Real.sqrt_nonneg a)]
  rw [mul_comm (ENNReal.ofReal (Real.sqrt a)) (g.edist p x),
    mul_comm (ENNReal.ofReal (Real.sqrt a)) (ENNReal.ofReal r)]
  exact ENNReal.mul_le_mul_iff_left (by positivity) ENNReal.ofReal_ne_top
theorem ssO
    {m k : ℕ} {δ H : ℝ} (hm : 2 ≤ m) (hH : 0 ≤ H)
    (A : a2u m k δ H)
    (q : afj A.joint A.domain A.value) {a : ℝ} (ha : 1 ≤ a)
    (adr : ∀ y : A.carrier,
      A.metric.edist (abe A.joint A.domain A.value q) y ≤
        ENNReal.ofReal (2 / Real.sqrt a) → y ∈ A.domain) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) A.aoa A.domain A.regular A.value
    letI := akU (m := m) A.aoa A.domain A.regular A.value
    ∃ B : a2u m k δ H,
      letI := ajb (m := m) B.aoa B.domain B.regular B.value
      letI := akU (m := m) B.aoa B.domain B.regular B.value
      ∃ eM : A.carrier ≃ₘ⟮𝓡 (m+k), 𝓡 (m+k)⟯ B.carrier,
      ∃ eL : afj A.joint A.domain A.value ≃ₘ⟮𝓡 m, 𝓡 m⟯
        afj B.joint B.domain B.value,
        (∀ (x : A.carrier) (v w : TangentSpace (𝓡 (m+k)) x),
          B.metric.inner (eM x) (mfderiv (𝓡 (m+k)) (𝓡 (m+k)) eM x v)
            (mfderiv (𝓡 (m+k)) (𝓡 (m+k)) eM x w) = a*A.metric.inner x v w) ∧
        (∀ x y, B.metric.edist (eM x) (eM y) =
          ENNReal.ofReal (Real.sqrt a)*A.metric.edist x y) ∧
        B.a0i = eM (abe A.joint A.domain A.value q) ∧
        (∀ i x, B.f i (eM x) = Real.sqrt a*A.f i x) ∧
        (∀ i x, B.h i (eM x) = Real.sqrt a*A.h i x) ∧
        B.value = Real.sqrt a • A.value ∧
        (∀ x, eM x ∈ B.domain ↔ x ∈ A.domain) ∧
        (∀ x, abe B.joint B.domain B.value (eL x) =
          eM (abe A.joint A.domain A.value x)) ∧
        eL q = B.point ∧
        (∀ x, B.error (eL x) = a⁻¹*A.error x) ∧
        A.metric.emF A.aoa A.domain A.regular
          A.value A.error (abe A.joint A.domain A.value q)
          (1 / Real.sqrt a) (2 / Real.sqrt a) ≤ B.cj9 := by
  classical
  have hap : 0 < a := zero_lt_one.trans_le ha
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr hap
  have hs1 : 1 ≤ Real.sqrt a := (Real.le_sqrt (by norm_num) hap.le).2 (by simpa using ha)
  let G := ac3 A.metric a hap
  let DG := asA A.metric A.connection a hap
  let fs := fun i x => Real.sqrt a*A.f i x
  let nNb := fun i x => Real.sqrt a*A.h i x
  let Ps := fun x => Real.sqrt a • (fun x i => A.f i x) x
  let vs := Real.sqrt a • A.value
  obtain ⟨hcG,cX2,hfs,hhs,hunit,a7r,mD,aJw,agQ,hPs,bKK,z4⟩ :=
    A.metric.nNc A.connection A.complete
      A.a6h A.f A.h A.f_smooth A.h_smooth A.domain A.unit A.opposite
      A.cross A.tight A.k8_upper A.value hm ha A.regular
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) (contMDiff_pi_space.mpr A.f_smooth) A.domain A.regular A.value
  let := akU (m := m) (contMDiff_pi_space.mpr A.f_smooth) A.domain A.regular A.value
  let := ajb (m := m) hPs A.domain bKK vs
  let := akU (m := m) hPs A.domain bKK vs
  obtain ⟨e,hinc,d7,hdist,ahJ,nNd,cF3⟩ := z4
  obtain ⟨ssP,b4k,cee,hratio⟩ :=
    cF3 A.error A.gkJ A.gkP A.gkO
  let aFk := fun y => a⁻¹*A.error (e.symm y)
  have dw9 : H / Real.sqrt a ≤ H := div_le_self hH hs1
  have ssQ : ∀ x ∈ A.domain, ∀ i z,
      DG.k8 (fs i) x z z ≤ H*G.inner x z z ∧
      DG.k8 (nNb i) x z z ≤ H*G.inner x z z := by
    intro x hx i z
    have hn : 0 ≤ G.inner x z z := by
      by_cases hz : z = 0
      · simp [hz]
      · exact (G.pos x z hz).le
    exact ⟨(agQ x hx i z).1.trans (mul_le_mul_of_nonneg_right dw9 hn),
      (agQ x hx i z).2.trans (mul_le_mul_of_nonneg_right dw9 hn)⟩
  have g6w : ∀ y : A.carrier,
      G.edist (abe Ps A.domain vs (e q)) y ≤ ENNReal.ofReal 2 →
      y ∈ A.domain := by
    intro y hy
    rw [hinc] at hy
    apply adr y
    apply (ssN A.metric hap _ y (2 / Real.sqrt a)).mp
    simpa only [mul_div_cancel₀ _ hs.ne'] using hy
  let B : a2u m k δ H :=
    { carrier := A.carrier
      metric := G
      connection := DG
      complete := hcG
      a6h := cX2
      f := fs
      h := nNb
      f_smooth := hfs
      h_smooth := hhs
      domain := A.domain
      unit := hunit
      opposite := a7r
      cross := mD
      tight := aJw
      k8_upper := ssQ
      regular := bKK
      value := vs
      point := e q
      buffer := g6w
      error := aFk
      gkJ := ssP
      gkP := b4k
      gkO := cee }
  refine ⟨B, Diffeomorph.refl (𝓡 (m+k)) A.carrier ∞, e, ?_, ?_, ?_,
    (fun _ _ => rfl), (fun _ _ => rfl), rfl, (fun _ => Iff.rfl), hinc, rfl, ?_, ?_⟩
  · intro x v w
    change G.inner x (mfderiv (𝓡 (m+k)) (𝓡 (m+k)) id x v)
      (mfderiv (𝓡 (m+k)) (𝓡 (m+k)) id x w) = a*A.metric.inner x v w
    simp only [mfderiv_id]
    exact a0l A.metric a hap x v w
  · intro x y
    exact beT A.metric a hap x y
  · exact hinc q
  · intro x
    change a⁻¹*A.error (e.symm (e x)) = a⁻¹*A.error x
    rw [e.symm_apply_apply]
  · change A.metric.emF (contMDiff_pi_space.mpr A.f_smooth) A.domain A.regular
      A.value A.error (abe (fun x i => A.f i x) A.domain A.value q)
      (1 / Real.sqrt a) (2 / Real.sqrt a) ≤
      G.emF hPs A.domain bKK vs aFk
        (abe Ps A.domain vs (e q)) 1 2
    rw [hinc]
    simpa only [mul_div_cancel₀ _ hs.ne'] using
      hratio (abe (fun x i => A.f i x) A.domain A.value q)
        (1 / Real.sqrt a) (2 / Real.sqrt a)
end PoincareMT
end
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff Poincare.Alexandrov Poincare.apI
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
private theorem nNk
    {X : ℕ → axe.{0}} {Y : axe.{0}}
    (S : beS X Y) (u : ∀ j, (X j).carrier)
    (hu : Tendsto (fun j => dist (X j).base (u j)) atTop (𝓝 0)) :
    S.bj2 u Y.base := by
  change Tendsto (fun j => dist (S.left j (u j)) (S.right j Y.base)) atTop (𝓝 0)
  have heq : (fun j => dist (S.left j (u j)) (S.right j Y.base)) =
      fun j => dist (X j).base (u j) := by
    funext j
    rw [← S.dL5 j, (S.bgE j).dist_eq, dist_comm]
  rw [heq]
  exact hu
private theorem ss9
    {n : ℕ} {M : ℕ → Type} [∀ j, TopologicalSpace (M j)]
    [∀ j, T3Space (M j)] [∀ j, PreconnectedSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M j)]
    [∀ j, IsManifold (𝓡 n) ∞ (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric n (M j))
    (D : ∀ j, PoincareMT.aO (g j))
    (hcomplete : ∀ j, PoincareMT.mC (g j))
    (hsec : ∀ j (x : M j) (v w : TangentSpace (𝓡 n) x),
      -1 ≤ (D j).oH x v w)
    (p q z : ∀ j, M j)
    {V Y : axe.{0}} [ProperSpace V.carrier] [ProperSpace Y.carrier]
    (cX3 : aVe (fun j => (g j).toBasedMetricSpace (p j)) V)
    {θ c aJv b ρ : ℝ}
    (hθ : 0 < θ) (bN7 : θ < Real.pi / 2)
    (hc : 0 ≤ c) (hcθ : c < Real.cos (2 * θ))
    (aeB : c < aJv) (hb : 0 < b) (hρ : 0 < ρ)
    (aLC : ∀ y : V.carrier, 0 < dist V.base y → dist V.base y ≤ b →
      aNs aJv V.base y)
    (hpq : Tendsto (fun j => ((g j).edist (p j) (q j)).toReal) atTop (𝓝 0))
    (hqz : Tendsto (fun j => ((g j).edist (q j) (z j)).toReal) atTop (𝓝 0))
    (E : ∀ j, Set (M j)) (hzE : ∀ j, z j ∈ E j)
    (aKC : ∀ j, letI := (g j).toMetricSpace
      ∀ w ∈ E j, dist (p j) w ≤ ρ →
        aoR c b (q j) ≤ 2 * aoR c b w)
    (κ : ℝ) (hκ : 0 < κ)
    (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (hazero : Tendsto a atTop (𝓝 0))
    (adD : ∀ j, a j = κ * (letI := (g j).toMetricSpace; aoR c b (q j)))
    {Z : ℕ → axe.{0}}
    (F : ∀ j, M j ≃ (Z j).carrier)
    (hFz : ∀ j, F j (z j) = (Z j).base)
    (jg : ∀ j (x y : M j),
      ((g j).edist x y).toReal = a j * dist (F j x) (F j y))
    (fCJ : aVe Z Y)
    {k : ℕ} (hold : bEv θ V.base k) :
    bEv θ Y.base (k+1) := by
  classical
  let (j : ℕ) : MetricSpace (M j) := (g j).toMetricSpace
  let (j : ℕ) : ProperSpace (M j) := (g j).a0j (hcomplete j)
  let L₀ : ℝ := ρ + 2*b + 1
  have hL₀ : 0 < L₀ := by dsimp [L₀]; positivity
  obtain ⟨δ₀, hδ₀, cqN, fCL⟩ := cX3 L₀ hL₀
  let A₀ := fun j => asB ((g j).toBasedMetricSpace (p j)) (L₀ + δ₀ j) (cqN j)
  let V₀ := asB V L₀ hL₀
  let S₀ := fCM A₀ V₀ fCL
  have g6y : dist V.base V₀.base.val + 2*b < L₀ := by
    change dist V.base V.base + 2*b < L₀
    simp only [dist_self, zero_add]
    dsimp [L₀]
    linarith only [hρ]
  change Tendsto (fun j => dist (p j) (q j)) atTop (𝓝 0) at hpq
  change Tendsto (fun j => dist (q j) (z j)) atTop (𝓝 0) at hqz
  have hpz : Tendsto (fun j => dist (p j) (z j)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun j => dist_triangle (p j) (q j) (z j))
      (by simpa only [add_zero] using hpq.add hqz)
  have kGP : ∀ᶠ j in atTop, z j ∈ Metric.closedBall (p j) ρ :=
    nMZ p q z hρ hpq hqz
  have a9M : ∀ᶠ j in atTop, dist (z j) (p j) < L₀ + δ₀ j := by
    filter_upwards [hpz.eventually_lt_const (half_pos hL₀),
      hδ₀.eventually_const_lt (show -L₀/2 < 0 by linarith)] with j hj hk
    rw [dist_comm]
    linarith only [hj, hk]
  obtain ⟨φ, hφ, kGQ⟩ := Filter.extraction_of_frequently_atTop a9M.frequently
  have bZB : Tendsto φ atTop atTop := hφ.tendsto_atTop
  let v : ∀ j, (A₀ (φ j)).carrier := fun j => ⟨z (φ j), kGQ j⟩
  have hv : (S₀.comp φ bZB).bj2 v V₀.base :=
    nNk (S₀.comp φ bZB) v (hpz.comp bZB)
  have sta : Tendsto (fun j => aoR c b (z (φ j))) atTop (𝓝 0) :=
    kGN
      (fun j => g (φ j)) (fun j => D (φ j)) (fun j => hcomplete (φ j))
      (fun j => hsec (φ j)) (fun j => p (φ j))
      hL₀ (fun j => δ₀ (φ j)) (hδ₀.comp bZB) (fun j => cqN (φ j))
      (S₀.comp φ bZB) v V₀.base hv hb aeB g6y aLC
  have iJ : ∀ᶠ j in atTop,
      aoR c b (q (φ j)) ≤ 2 * aoR c b (z (φ j)) := by
    filter_upwards [bZB.eventually kGP] with j hj
    exact aKC (φ j) (z (φ j)) (hzE (φ j))
      (by simpa only [Metric.mem_closedBall, dist_comm] using hj)
  obtain ⟨w, _, hw, ara⟩ := nM0 c b
    (fun j => q (φ j)) (fun j => z (φ j))
    (Eventually.of_forall (fun j => (mul_pos_iff_of_pos_left hκ).mp
      (by rw [← adD]; exact ha (φ j)))) iJ sta
  obtain ⟨δ, hδ, hpos, hnew⟩ := fCJ 1 (by norm_num)
  let S := fCM
    (fun j => asB (Z j) (1 + δ j) (hpos j)) (asB Y 1 (by norm_num)) hnew
  let u := fun j => (asB (Z j) (1 + δ j) (hpos j)).base
  let u₀ := (asB Y 1 (by norm_num)).base
  have hu : S.bj2 u u₀ :=
    nNk S u
      (by
        change Tendsto (fun j => dist (Z j).base (Z j).base) atTop (𝓝 0)
        simpa only [dist_self] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  let X := fun j => (g (φ j)).toBasedMetricSpace (z (φ j))
  have hX (j : ℕ) : bsn (X j).carrier :=
    (g (φ j)).kGR
      (D (φ j)) (hcomplete (φ j)) (hsec (φ j))
  have ow (j : ℕ) (x y : (X j).carrier) :
      ∃ γ : ℝ → (X j).carrier, γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s-t| * dist x y := by
    obtain ⟨_, _, γ, _, h0, h1, hmin⟩ :=
      (g (φ j)).bzJ (hcomplete (φ j)) x y
    refine ⟨γ, h0, h1, ?_⟩
    intro s hs t ht
    change ((g (φ j)).edist (γ s) (γ t)).toReal =
      |s-t| * ((g (φ j)).edist x y).toReal
    rw [hmin s hs t ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  apply nNl (X := X)
    (Z := fun j => Z (φ j)) hL₀ (S₀.comp φ bZB)
    (fun _ x => x.val) (fun _ => by intro x y; rfl)
    v V₀.base hv (fun _ => rfl)
    (show (0 : ℝ) < 1 by norm_num) (fun j => δ (φ j)) (hδ.comp bZB)
    (fun j => hpos (φ j)) (S.comp φ bZB) (fun j => u (φ j)) u₀
    (hu.comp φ bZB) hX ow (fun j => a (φ j)) (fun j => ha (φ j))
    (hazero.comp bZB) (fun j => F (φ j)) (fun j => hFz (φ j))
    (fun j x y => jg (φ j) x y)
    hθ bN7 hc hcθ (show 0 < 1 / (4*κ) by positivity) hold w ara
  · filter_upwards [hw] with j hj
    change 1/(4*κ) * a (φ j) ≤ dist (z (φ j)) (w j)
    rw [adD]
    have heq : 1/(4*κ) * (κ * aoR c b (q (φ j))) =
        aoR c b (q (φ j))/4 := by field_simp
    rw [heq]
    exact hj.1.le
  · filter_upwards [hw] with j hj
    exact hj.2.2
theorem stb
    {n : ℕ} {M : ℕ → Type} [∀ j, TopologicalSpace (M j)]
    [∀ j, T3Space (M j)] [∀ j, PreconnectedSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M j)]
    [∀ j, IsManifold (𝓡 n) ∞ (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric n (M j))
    (D : ∀ j, PoincareMT.aO (g j))
    (hcomplete : ∀ j, PoincareMT.mC (g j))
    (hsec : ∀ j (x : M j) (v w : TangentSpace (𝓡 n) x),
      -1 ≤ (D j).oH x v w)
    (p q : ∀ j, M j)
    {V Y : axe.{0}} [ProperSpace V.carrier] [ProperSpace Y.carrier]
    (cX3 : aVe (fun j => (g j).toBasedMetricSpace (p j)) V)
    {θ c aJv b ρ : ℝ}
    (hθ : 0 < θ) (bN7 : θ < Real.pi / 2)
    (hc : 0 ≤ c) (hcθ : c < Real.cos (2 * θ))
    (aeB : c < aJv) (hb : 0 < b) (hρ : 0 < ρ)
    (aLC : ∀ y : V.carrier, 0 < dist V.base y → dist V.base y ≤ b →
      aNs aJv V.base y)
    (hpq : Tendsto (fun j => ((g j).edist (p j) (q j)).toReal) atTop (𝓝 0))
    (E : ∀ j, Set (M j))
    (aKC : ∀ j, letI := (g j).toMetricSpace
      ∀ z ∈ E j, dist (p j) z ≤ ρ →
        aoR c b (q j) ≤ 2 * aoR c b z)
    (κ : ℝ) (hκ : 0 < κ)
    (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (hazero : Tendsto a atTop (𝓝 0))
    (adD : ∀ j, a j = κ * (letI := (g j).toMetricSpace; aoR c b (q j)))
    {Z : ℕ → axe.{0}} [∀ j, ProperSpace (Z j).carrier]
    (F : ∀ j, M j ≃ (Z j).carrier)
    (djD : ∀ j, F j (q j) = (Z j).base)
    (jg : ∀ j (x y : M j),
      ((g j).edist x y).toReal = a j * dist (F j x) (F j y))
    (stc : ∀ j, ∀ x y : (Z j).carrier,
      ∃ γ : ℝ → (Z j).carrier, γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    (cj7 : ∀ x y : Y.carrier, ∃ γ : ℝ → Y.carrier,
      γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    {R : ℝ} (hR : 0 ≤ R)
    {s t : ℕ → ℝ} (hs : ∀ j, 0 < s j) (ht : ∀ j, R < t j)
    (bZz : Tendsto s atTop atTop) (ced : Tendsto t atTop atTop)
    (Q : ∀ j, bpS (asB (Z j) (s j) (hs j))
      (asB Y (t j) (hR.trans_lt (ht j))))
    (hQ : Tendsto (fun j => bnZ (Q j)) atTop (𝓝 0))
    (K : Set Y.carrier) (hK : K.Nonempty)
    (hKR : K ⊆ Metric.closedBall Y.base R)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (wL : ∀ j (y : K), ∃ x : (asB (Z j) (s j) (hs j)).carrier,
      (F j).symm x.val ∈ E j ∧
      dist ((Q j).left x)
        ((Q j).right ⟨y.val, Metric.mem_ball'.mpr
          ((Metric.mem_closedBall'.mp (hKR y.property)).trans_lt (ht j))⟩) < ε j)
    (bZC : Set V.carrier) (hbase : V.base ∈ bZC)
    {NV NY : ℕ}
    (eHe : bdk V.carrier θ NV)
    (dL4 : bdk Y.carrier θ NY) :
    dxa θ bZC < dxa θ K := by
  classical
  apply ss8 hbase hK eHe dL4
  intro l hold y hy
  let yK : K := ⟨y, hy⟩
  choose x hxE hxy using fun j => wL j yK
  let yB (j : ℕ) : (asB Y (t j) (hR.trans_lt (ht j))).carrier :=
    ⟨y, Metric.mem_ball'.mpr
      ((Metric.mem_closedBall'.mp (hKR hy)).trans_lt (ht j))⟩
  have mD : Tendsto (fun j => dist ((Q j).left (x j)) ((Q j).right (yB j)))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun j => (hxy j).le) hε
  have hrad : Tendsto (fun j => dist (Z j).base (x j).val)
      atTop (𝓝 (dist Y.base y)) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hε.eventually_lt_const hη] with j hj
    have h := d2F (Q j) (x j) (yB j) (hxy j)
    change |dist (Z j).base (x j).val - dist Y.base y| < ε j at h
    simpa only [Real.dist_eq] using h.trans hj
  let z : ∀ j, M j := fun j => (F j).symm (x j).val
  have hFz (j : ℕ) : F j (z j) = (x j).val := (F j).apply_symm_apply _
  have hqz : Tendsto (fun j => ((g j).edist (q j) (z j)).toReal) atTop (𝓝 0) := by
    have hprod := hazero.mul hrad
    simp only [zero_mul] at hprod
    convert hprod using 1
    funext j
    rw [jg, djD, hFz]
  have fCN := jeH
    stc cj7 hs (fun j => hR.trans_lt (ht j)) bZz ced Q hQ x yB y
    (Eventually.of_forall (fun _ => rfl)) mD
  let : ProperSpace (Y.bsk y).carrier :=
    show ProperSpace Y.carrier from inferInstance
  exact ss9
    (Z := fun j => (Z j).bsk (x j).val) (Y := Y.bsk y)
    g D hcomplete hsec p q z cX3 hθ bN7 hc hcθ aeB hb hρ aLC hpq hqz
    E hxE aKC κ hκ a ha hazero adD (fun j => F j) hFz jg fCN hold
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.RiemannianMetric
private theorem nNu
    {m k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m+k))) M] [IsManifold (𝓡 (m+k)) ∞ M]
    (g : RiemannianMetric (m+k) M) (hc : mC g)
    {f : M → Fin k → ℝ}
    (hf : ContMDiff (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, Function.Surjective
      (mfderiv (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) f x))
    (c : Fin k → ℝ) (p : M) {r R : ℝ} (hrR : r ≤ R)
    (hball : ∀ y, g.edist p y ≤ ENNReal.ofReal R → y ∈ U) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let gL := g.aoz hf U hreg c
    ∀ H : afj f U c → ℝ, Continuous H →
      IntegrableOn H (abe f U c ⁻¹' g.ball p r) gL.e6 := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  letI := ajb (m := m) hf U hreg c
  letI := akU (m := m) hf U hreg c
  dsimp only
  intro H hH
  apply (hH.continuousOn.integrableOn_compact
    (g.e8D hc hf.continuous U c p R hball)).mono_set
  intro x hx
  exact (show g.edist p (abe f U c x) < ENNReal.ofReal r from hx).le.trans
    (ENNReal.ofReal_le_ofReal hrR)
theorem ssp
    {m k : ℕ} {M : ℕ → Type*}
    [∀ j, TopologicalSpace (M j)] [∀ j, T3Space (M j)]
    [∀ j, MeasurableSpace (M j)] [∀ j, BorelSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin (m+k))) (M j)]
    [∀ j, IsManifold (𝓡 (m+k)) ∞ (M j)] [∀ j, PreconnectedSpace (M j)]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : ∀ j, RiemannianMetric (m+k) (M j))
    (hc : ∀ j, mC (g j))
    (f : ∀ j, M j → Fin k → ℝ)
    (hf : ∀ j, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ (f j))
    (U : ∀ j, TopologicalSpace.Opens (M j))
    (hreg : ∀ j x, x ∈ U j → Function.Surjective
      (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) (f j) x))
    (c : ℕ → Fin k → ℝ) (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI : ∀ j, ChartedSpace (EuclideanSpace ℝ (Fin m))
        (afj (f j) (U j) (c j)) :=
      fun j => ajb (m := m) (hf j) (U j) (hreg j) (c j)
    letI : ∀ j, IsManifold (𝓡 m) ∞ (afj (f j) (U j) (c j)) :=
      fun j => akU (m := m) (hf j) (U j) (hreg j) (c j)
    let incl := fun j => abe (f j) (U j) (c j)
    let gL := fun j => (g j).aoz (hf j) (U j) (hreg j) (c j)
    ∀ (D : ∀ j, aO (gL j))
      (p : ∀ j, afj (f j) (U j) (c j))
      (o : ∀ j, κ → afj (f j) (U j) (c j))
      (s C₀ D₀ : κ → ℝ)
      (q : ∀ j, ι → afj (f j) (U j) (c j))
      (a : ℕ → ι → ℝ) (r₀ R C : ι → ℝ)
      (W : ∀ j, Set (afj (f j) (U j) (c j)))
      (K : ∀ j, afj (f j) (U j) (c j) → ℝ),
    (∀ j x (v w : TangentSpace (𝓡 m) x),
      -(K j x) ≤ (D j).oH x v w) →
    (∀ j, MeasurableSet (W j)) →
    (∀ j, IntegrableOn (K j) (W j) (gL j).e6) →
    (∀ j x, 0 ≤ K j x) →
    (∀ j i, 0 ≤ a j i) →
    (∀ i, 0 < r₀ i) → (∀ i, 0 ≤ R i) → (∀ i, R i < 19*r₀ i/16) →
    (∀ i, 0 ≤ C i) → (∀ i, 0 ≤ D₀ i) → (∀ i, 0 ≤ s i) →
    (∀ j y, (g j).edist (incl j (p j)) y ≤ ENNReal.ofReal 1 → y ∈ U j) →
    (∀ j i y, (g j).edist (incl j (o j i)) y ≤ ENNReal.ofReal (3*s i) → y ∈ U j) →
    (∀ j i y, (g j).edist (incl j (q j i)) y ≤ ENNReal.ofReal (3*r₀ i) → y ∈ U j) →
    (∀ j i y, (g j).edist (incl j (q j i)) y ≤ ENNReal.ofReal (8*a j i) → y ∈ U j) →
    (∀ j i, {x | ((g j).edist (incl j (o j i)) (incl j x)).toReal ∈ Icc (s i/2) (3*s i)} ⊆ W j) →
    (∀ j i, {x | ((g j).edist (incl j (q j i)) (incl j x)).toReal ≤ 3*r₀ i} ⊆ W j) →
    (∀ j i, incl j ⁻¹' (g j).ball (incl j (q j i)) (8*a j i) ⊆ W j) →
    (∀ᶠ j in atTop,
      (incl j ⁻¹' (g j).ball (incl j (p j)) 1 ⊆
        (⋃ i, {x | ((g j).edist (incl j (o j i)) (incl j x)).toReal ∈
          Icc (113*s i/96) (19*s i/16)}) ∪
            ⋃ i, incl j ⁻¹' (g j).ball (incl j (q j i)) (R i)) ∧
      (∀ i, (∫ x in {x | ((g j).edist (incl j (o j i)) (incl j x)).toReal ∈
          Icc (113*s i/96) (19*s i/16)}, max 0 ((D j).aF x) ∂(gL j).e6) ≤
        C₀ i + D₀ i * ∫ x in {x | ((g j).edist (incl j (o j i)) (incl j x)).toReal ∈
          Icc (s i/2) (3*s i)}, K j x ∂(gL j).e6) ∧
      (∀ i r, 0 < r → 2*a j i ≤ r → r ≤ r₀ i →
        (∫ x in {x | ((g j).edist (incl j (q j i)) (incl j x)).toReal ∈
          Icc (113*r/96) (19*r/16)}, max 0 ((D j).aF x) ∂(gL j).e6) ≤
        C i * (r^d + ∫ x in {x | ((g j).edist (incl j (q j i)) (incl j x)).toReal ∈
          Icc (r/2) (3*r)}, K j x ∂(gL j).e6))) →
    Tendsto (fun j =>
      (∫ x in incl j ⁻¹' (g j).ball (incl j (p j)) 1,
        max 0 ((D j).aF x) ∂(gL j).e6) /
      (1 + ∫ x in W j, K j x ∂(gL j).e6)) atTop atTop →
    ∃ i : ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ j, 0 < a (φ j) i) ∧
      Tendsto (fun j =>
        (∫ x in incl (φ j) ⁻¹' (g (φ j)).ball (incl (φ j) (q (φ j) i)) (4*a (φ j) i),
          max 0 ((D (φ j)).aF x) ∂(gL (φ j)).e6) /
        (1 + ∫ x in incl (φ j) ⁻¹' (g (φ j)).ball (incl (φ j) (q (φ j) i)) (8*a (φ j) i),
          K (φ j) x ∂(gL (φ j)).e6)) atTop atTop ∧
      Tendsto (fun j =>
        (∫ x in incl (φ j) ⁻¹' (g (φ j)).ball (incl (φ j) (q (φ j) i)) (4*a (φ j) i),
          (D (φ j)).aF x ∂(gL (φ j)).e6) /
        (1 + ∫ x in incl (φ j) ⁻¹' (g (φ j)).ball (incl (φ j) (q (φ j) i)) (8*a (φ j) i),
          K (φ j) x ∂(gL (φ j)).e6)) atTop atTop := by
  classical
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  letI : ∀ j, ChartedSpace (EuclideanSpace ℝ (Fin m))
      (afj (f j) (U j) (c j)) :=
    fun j => ajb (m := m) (hf j) (U j) (hreg j) (c j)
  letI : ∀ j, IsManifold (𝓡 m) ∞ (afj (f j) (U j) (c j)) :=
    fun j => akU (m := m) (hf j) (U j) (hreg j) (c j)
  let incl := fun j => abe (f j) (U j) (c j)
  let gL := fun j => (g j).aoz (hf j) (U j) (hreg j) (c j)
  dsimp only
  intro D p o s C₀ D₀ q a r₀ R C W K hsec hW hKi hKn ha hr₀ hRn hR hC hD₀ hs
    g6x gkL fCF kGG gkM gkN jeB ae3 abo
  letI : ∀ j, ConnectedSpace (M j) := fun j => { toNonempty := ⟨incl j (p j)⟩ }
  letI : ∀ j, MetricSpace (M j) := fun j => (g j).toMetricSpace
  obtain ⟨L, _, hL⟩ := Poincare.apI.stH
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ae3
  let A := (∑ i, C₀ i) + ∑ i, C i * r₀ i ^ d / (1 - (227 / 228 : ℝ) ^ d)
  let B := (∑ i, D₀ i) + (L : ℝ) * ∑ i, C i
  let μ := fun j => (gL (j+J)).e6
  let E₀ := fun j => incl (j+J) ⁻¹' (g (j+J)).ball (incl (j+J) (p (j+J))) 1
  let V := fun j i => incl (j+J) ⁻¹' (g (j+J)).ball (incl (j+J) (q (j+J) i)) (4*a (j+J) i)
  let E := fun j i => incl (j+J) ⁻¹' (g (j+J)).ball (incl (j+J) (q (j+J) i)) (8*a (j+J) i)
  let h := fun j x => max 0 ((D (j+J)).aF x)
  let b := fun j => 1 + ∫ x in W (j+J), K (j+J) x ∂μ j
  let w := fun j i => 1 + ∫ x in E j i, K (j+J) x ∂μ j
  have hmeas (j : ℕ) (x : afj (f j) (U j) (c j)) (r : ℝ) :
      MeasurableSet (incl j ⁻¹' (g j).ball (incl j x) r) := by
    rw [← (g j).toMetricSpace_ball]
    exact (Metric.isOpen_ball.preimage
      (b8O (f j) (U j) (c j)).continuous).measurableSet
  have stI (j : ℕ) : IntegrableOn (fun x => max 0 ((D j).aF x))
      (incl j ⁻¹' (g j).ball (incl j (p j)) 1) (gL j).e6 :=
    nNu (g j) (hc j) (hf j) (U j)
      (hreg j) (c j) (incl j (p j)) le_rfl (g6x j) _
      (continuous_const.max (D j).ayr)
  have nNv (j : ℕ) (i : ι) : IntegrableOn (D j).aF
      (incl j ⁻¹' (g j).ball (incl j (q j i)) (4*a j i)) (gL j).e6 :=
    nNu (g j) (hc j) (hf j) (U j)
      (hreg j) (c j) (incl j (q j i)) (by nlinarith only [ha j i])
      (kGG j i) _ (D j).ayr
  have hb (j : ℕ) : 0 < b j := by
    have hnK : 0 ≤ ∫ x in W (j+J), K (j+J) x ∂μ j := integral_nonneg (hKn _)
    dsimp [b]
    linarith
  have hw (j : ℕ) (i : ι) : 0 < w j i := by
    have hnK : 0 ≤ ∫ x in E j i, K (j+J) x ∂μ j := integral_nonneg (hKn _)
    dsimp [w]
    linarith
  have hwb (j : ℕ) (i : ι) : w j i ≤ b j := by
    apply add_le_add_right
    exact setIntegral_mono_set (hKi _) (Filter.Eventually.of_forall (hKn _))
      (Filter.Eventually.of_forall (jeB _ i))
  have abY (j : ℕ) :
      (∫ x in E₀ j \ ⋃ i, V j i, h j x ∂μ j) ≤ (|A| + |B|) * b j := by
    obtain ⟨hcov, hord, aqb⟩ := hJ (j+J) (by omega)
    have aPp := (g (j+J)).ss4
      (hc _) (hf _) (U _) (hreg _) (c _) (p _) (D _)
      (o _) s C₀ D₀ (q _) (a _) r₀ R C hm hs hRn
      (g6x _) (gkL _) (fCF _) (ha _) hr₀ hR hC hd
      (hW _) (hKi _) (hKn _) hL hD₀ (gkM _) (gkN _)
      hcov hord aqb
    change (∫ x in E₀ j \ ⋃ i, V j i, h j x ∂μ j) ≤
      A + B * ∫ x in W (j+J), K (j+J) x ∂μ j at aPp
    have hI : 0 ≤ ∫ x in W (j+J), K (j+J) x ∂μ j := integral_nonneg (hKn _)
    apply aPp.trans
    dsimp [b]
    have hBA := mul_le_mul_of_nonneg_right (le_abs_self B) hI
    have hpos := mul_nonneg (abs_nonneg A) hI
    nlinarith [le_abs_self A, abs_nonneg B]
  have e8M : ∀ T : ℝ, ∃ j, T < (∫ x in E₀ j, h j x ∂μ j) / b j := by
    intro T
    exact ((abo.comp (tendsto_add_atTop_nat J)).eventually (eventually_gt_atTop T)).exists
  obtain ⟨i, φ, hφ, hdiv⟩ :=
    Poincare.apI.sst
      μ E₀ V h (fun j => hmeas _ _ _) (fun j i => hmeas _ _ _)
      (fun _ _ => le_max_left _ _) (fun j => stI (j+J))
      (fun j i => by
        simpa only [h, V, μ, IntegrableOn, max_comm] using (nNv (j+J) i).pos_part)
      b hb w hw hwb (|A| + |B|) abY e8M
  obtain ⟨J', hJ'⟩ := eventually_atTop.mp (hdiv.eventually (eventually_gt_atTop 0))
  let ψ := fun j => φ (j+J')+J
  have hψ : StrictMono ψ := fun x y hxy =>
    Nat.add_lt_add_right (hφ (Nat.add_lt_add_right hxy J')) J
  have hpos (j : ℕ) : 0 < a (ψ j) i := by
    by_contra hnpos
    have haz : a (ψ j) i = 0 := le_antisymm (le_of_not_gt hnpos) (ha _ _)
    have hball : V (φ (j+J')) i = ∅ := by
      dsimp [V]
      change incl (ψ j) ⁻¹' (g (ψ j)).ball (incl (ψ j) (q (ψ j) i)) (4*a (ψ j) i) = ∅
      rw [haz,mul_zero,← (g (ψ j)).toMetricSpace_ball,Metric.ball_zero,preimage_empty]
    have ht := hJ' (j+J') (by omega)
    rw [hball,setIntegral_empty,zero_div] at ht
    exact (lt_irrefl 0) ht
  have jeC : Tendsto (fun j =>
      (∫ x in incl (ψ j) ⁻¹' (g (ψ j)).ball (incl (ψ j) (q (ψ j) i)) (4*a (ψ j) i),
        max 0 ((D (ψ j)).aF x) ∂(gL (ψ j)).e6) /
      (1 + ∫ x in incl (ψ j) ⁻¹' (g (ψ j)).ball (incl (ψ j) (q (ψ j) i)) (8*a (ψ j) i),
        K (ψ j) x ∂(gL (ψ j)).e6)) atTop atTop :=
    hdiv.comp (tendsto_add_atTop_nat J')
  refine ⟨i,ψ,hψ,hpos,jeC,?_⟩
  apply tendsto_atTop.2
  intro T
  filter_upwards [(tendsto_atTop.1 jeC) (T+(m:ℝ)^2)] with j hj
  have hsub : incl (ψ j) ⁻¹' (g (ψ j)).ball (incl (ψ j) (q (ψ j) i)) (4*a (ψ j) i) ⊆
      incl (ψ j) ⁻¹' (g (ψ j)).ball (incl (ψ j) (q (ψ j) i)) (8*a (ψ j) i) := by
    apply preimage_mono
    rw [← (g (ψ j)).toMetricSpace_ball,← (g (ψ j)).toMetricSpace_ball]
    exact Metric.ball_subset_ball (by nlinarith only [ha (ψ j) i])
  have bn1 := (D (ψ j)).ss5
    (hmeas _ _ _) hsub (hKn _) (fun x _ => hsec _ x) (nNv (ψ j) i)
    ((hKi _).mono_set (jeB _ i))
  linarith
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter Topology
namespace Poincare.apI
theorem nM8
    {Y : Type*} [Qo Y] {K : Set Y} (hK : Qi K)
    (F S : Finset Y) (B : Y → ℝ)
    (hB : ∀ y ∈ F, 0 < B y)
    (hcover : K \ (S : Set Y) ⊆ ⋃ y ∈ F, Metric.ball y (B y / 4) \ {y})
    (σ : S → ℝ) (hσ : ∀ i, 0 < σ i) :
    ∃ E : Finset K, ∃ e : K → ℝ,
      (∀ z ∈ E, 0 < e z ∧
        ((∃ i : S, dist i.val z.val + 4 * e z < σ i) ∨
          ∃ y ∈ F, ∃ r : ℝ, 0 < r ∧ r ≤ B y / 3 ∧
            (113 / 96 : ℝ) * r + 4 * e z < dist y z.val ∧
            dist y z.val + 4 * e z < (19 / 16 : ℝ) * r)) ∧
      K ⊆ ⋃ z ∈ E, Metric.ball z.val (e z) := by
  classical
  have hlocal (x : K) : ∃ e : ℝ, 0 < e ∧
      ((∃ i : S, dist i.val x.val + 4 * e < σ i) ∨
        ∃ y ∈ F, ∃ r : ℝ, 0 < r ∧ r ≤ B y / 3 ∧
          (113 / 96 : ℝ) * r + 4 * e < dist y x.val ∧
          dist y x.val + 4 * e < (19 / 16 : ℝ) * r) := by
    by_cases hxS : x.val ∈ S
    · let i : S := ⟨x.val, hxS⟩
      refine ⟨σ i / 8, div_pos (hσ i) (by norm_num), Or.inl ⟨i, ?_⟩⟩
      change dist x.val x.val + 4 * (σ i / 8) < σ i
      rw [dist_self]
      linarith [hσ i]
    · obtain ⟨y, hyF, hy⟩ := mem_iUnion₂.mp (hcover ⟨x.property, hxS⟩)
      have hdy : 0 < dist y x.val := dist_pos.mpr (by
        intro h
        exact hy.2 (by simpa only [mem_singleton_iff] using h.symm))
      have hdB : dist y x.val < B y / 4 := Metric.mem_ball'.mp hy.1
      have hBy := hB y hyF
      obtain ⟨T, hT, hTx⟩ := stn
        (isCompact_singleton : Qi ({x.val} : Set Y)) y
        (by norm_num : (0 : ℝ) < 113 / 96)
        (by norm_num : (113 / 96 : ℝ) < 19 / 16)
        (show 0 < B y / 3 by positivity)
        (show ({x.val} : Set Y) ⊆ {z | 0 < dist y z ∧ dist y z < (19 / 16) * (B y / 3)} by
          intro z hz
          rcases mem_singleton_iff.mp hz with rfl
          exact ⟨hdy, by linarith⟩)
      obtain ⟨r, hrT, hlo, hhi⟩ := mem_iUnion₂.mp (hTx (mem_singleton x.val))
      let e : ℝ := min (dist y x.val - (113 / 96) * r)
        ((19 / 16) * r - dist y x.val) / 8
      have he : 0 < e := by
        apply div_pos
        · exact lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
        · norm_num
      refine ⟨e, he, Or.inr ⟨y, hyF, r, (hT r hrT).1, (hT r hrT).2, ?_, ?_⟩⟩
      · have hmin := min_le_left (dist y x.val - (113 / 96) * r)
          ((19 / 16) * r - dist y x.val)
        dsimp [e]
        linarith
      · have hmin := min_le_right (dist y x.val - (113 / 96) * r)
          ((19 / 16) * r - dist y x.val)
        dsimp [e]
        linarith
  choose e he cx6 using hlocal
  have kGS : K ⊆ ⋃ z : K, Metric.ball z.val (e z) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (he ⟨x, hx⟩)⟩
  obtain ⟨E, hE⟩ := hK.elim_finite_subcover
    (fun z : K => Metric.ball z.val (e z)) (fun _ => Metric.isOpen_ball) kGS
  exact ⟨E, e, fun z _ => ⟨he z, cx6 z⟩, hE⟩
private theorem stq
    {X : ℕ → Poincare.GromovHausdorff.axe.{0}}
    {Y : Poincare.GromovHausdorff.axe.{0}}
    (f : ∀ j, Y.carrier → (X j).carrier)
    (hpair : ∀ y z, Tendsto (fun j => dist (f j y) (f j z)) atTop (𝓝 (dist y z)))
    {R : ℝ} (hK : Qi (Metric.closedBall Y.base R))
    (aE3 : ∀ {ι : Type} [Finite ι] (y : ι → Y.carrier) (r : ι → ℝ),
      Metric.closedBall Y.base R ⊆ ⋃ i, Metric.ball (y i) (r i) →
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
        Metric.ball (X j).base 1 ⊆ ⋃ i, Metric.ball (f j (y i)) (r i + η))
    (F S : Finset Y.carrier) (B : Y.carrier → ℝ)
    (hB : ∀ y ∈ F, 0 < B y ∧ B y ≤ 1)
    (hcover : Metric.closedBall Y.base R \ (S : Set Y.carrier) ⊆
      ⋃ y ∈ F, Metric.ball y (B y / 4) \ {y})
    (q : ∀ j, S → (X j).carrier)
    (hq : ∀ i, Tendsto (fun j => dist (f j i.val) (q j i)) atTop (𝓝 0))
    (σ : S → ℝ) (hσ : ∀ i, 0 < σ i) :
    ∃ A : Finset (Y.carrier × ℝ),
      (∀ a ∈ A, a.1 ∈ F ∧ 0 < a.2 ∧ a.2 ≤ 1 ∧ 3 * a.2 < 2 * B a.1) ∧
      (Metric.closedBall Y.base R ⊆
        (⋃ a ∈ A, {x | (113 / 96 : ℝ) * a.2 ≤ dist a.1 x ∧
          dist a.1 x ≤ (19 / 16 : ℝ) * a.2}) ∪ ⋃ i : S, Metric.ball i.val (σ i)) ∧
      ∀ᶠ j in atTop, Metric.ball (X j).base 1 ⊆
        (⋃ a ∈ A, {x | (113 / 96 : ℝ) * a.2 ≤ dist (f j a.1) x ∧
          dist (f j a.1) x ≤ (19 / 16 : ℝ) * a.2}) ∪
          ⋃ i : S, Metric.ball (q j i) (σ i) := by
  classical
  let K := Metric.closedBall Y.base R
  obtain ⟨E, e, he, hEc⟩ := nM8
    hK F S B (fun y hy => (hB y hy).1) hcover σ hσ
  let J := E
  have hej (z : J) : 0 < e z.val := (he z.val z.property).1
  have kGJ (z : J) : ∃ t : S ⊕ (Y.carrier × ℝ),
      match t with
      | .inl i => dist i.val z.val.val + 4 * e z.val < σ i
      | .inr a => a.1 ∈ F ∧ 0 < a.2 ∧ a.2 ≤ B a.1 / 3 ∧
          (113 / 96 : ℝ) * a.2 + 4 * e z.val < dist a.1 z.val.val ∧
          dist a.1 z.val.val + 4 * e z.val < (19 / 16 : ℝ) * a.2 := by
    rcases (he z.val z.property).2 with ⟨i, hi⟩ | ⟨y, hy, r, hr, hrB, hlo, hhi⟩
    · exact ⟨.inl i, hi⟩
    · exact ⟨.inr (y, r), hy, hr, hrB, hlo, hhi⟩
  choose tag cx6 using kGJ
  let A : Finset (Y.carrier × ℝ) := (Finset.univ.image tag).toRight
  have bso (z : J) (a : Y.carrier × ℝ) (hz : tag z = .inr a) : a ∈ A := by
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
  have htarget : Metric.closedBall Y.base R ⊆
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
  have eHc : Metric.closedBall Y.base R ⊆
      ⋃ z : J, Metric.ball z.val.val (e z.val) := by
    intro x hx
    obtain ⟨z, hzE, hz⟩ := mem_iUnion₂.mp (hEc hx)
    exact mem_iUnion.mpr ⟨⟨z, hzE⟩, hz⟩
  have g6u := aE3 (fun z : J => z.val.val) (fun z => e z.val)
    eHc η hη
  let cs : ∀ j, J → (X j).carrier := fun j z =>
    match tag z with | .inl i => q j i | .inr a => f j a.1
  let ct : J → Y.carrier := fun z =>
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
open Set Filter Topology
open Poincare.GromovHausdorff Poincare.Alexandrov Poincare.apI
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
theorem ssb
    {n : ℕ} {M : ℕ → Type} [∀ j, TopologicalSpace (M j)]
    [∀ j, T3Space (M j)] [∀ j, PreconnectedSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M j)]
    [∀ j, IsManifold (𝓡 n) ∞ (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric n (M j))
    (D : ∀ j, PoincareMT.aO (g j))
    (hcomplete : ∀ j, PoincareMT.mC (g j))
    (hsec : ∀ j (x : M j) (v w : TangentSpace (𝓡 n) x),
      -1 ≤ (D j).oH x v w)
    (p : ∀ j, M j)
    {Y : axe.{0}} [ProperSpace Y.carrier]
    (hconv : aVe (fun j => (g j).toBasedMetricSpace (p j)) Y)
    (cj7 : ∀ x y : Y.carrier, ∃ γ : ℝ → Y.carrier,
      γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    {c0 aMd c aJv cap : ℝ}
    (hc0 : c0 < aMd) (cqO : 0 ≤ aMd) (aec : aMd < c)
    (aeB : c < aJv) (cx1 : aJv < 1) (hcap : 0 < cap) (jeK : cap ≤ 2)
    {R : ℝ} (hR : 1 < R) :
    ∃ (B : Y.carrier → ℝ) (F S : Finset Y.carrier) (b ρ : ℝ)
      (φ : ℕ → ℕ) (f : ∀ j, Y.carrier → M (φ j))
      (q : ∀ j, S → M (φ j)),
      (∀ x, 0 < B x ∧ 2 * B x ≤ cap) ∧
      (∀ x y : Y.carrier, 0 < dist x y → dist x y < 2 * B x →
        aNs aMd x y) ∧
      (∀ x : Y.carrier, ∀ a : ℝ, 0 ≤ a → 2 * a ≤ cap →
        (∀ y : Y.carrier, 0 < dist x y → dist x y < 2 * a →
          aNs aMd x y) → a ≤ B x) ∧
      (S : Set Y.carrier) =
        {x | x ∈ Metric.closedBall Y.base R ∧ ∀ y : Y.carrier, y ≠ x → B y / 4 ≤ dist y x} ∧
      Metric.closedBall Y.base R \ (S : Set Y.carrier) ⊆ ⋃ y ∈ F, Metric.ball y (B y / 4) \ {y} ∧
      0 < b ∧ b ≤ cap ∧ 0 < ρ ∧ ρ < b / 8 ∧
      (∀ i : S, ∀ y : Y.carrier, 0 < dist i.val y → dist i.val y ≤ b →
        aNs aJv i.val y) ∧
      StrictMono φ ∧
      (∀ y z : Y.carrier,
        Tendsto (fun j => ((g (φ j)).edist (f j y) (f j z)).toReal)
          atTop (𝓝 (dist y z))) ∧
      (∀ y : Y.carrier,
        Tendsto (fun j => ((g (φ j)).edist (p (φ j)) (f j y)).toReal)
          atTop (𝓝 (dist Y.base y))) ∧
      (∀ y : Y.carrier,
        aVe
          (fun j => (g (φ j)).toBasedMetricSpace (f j y)) (Y.bsk y)) ∧
      (∀ j, ∀ i : S, letI := (g (φ j)).toMetricSpace
        dist (f j i.val) (q j i) ≤ ρ ∧
        aoR c b (q j i) ≤ aoR c b (f j i.val) ∧
        ∀ z : M (φ j), dist (f j i.val) z ≤ ρ →
          aoR c b (q j i) ≤ 2 * aoR c b z) ∧
      (∀ i : S,
        Tendsto (fun j => letI := (g (φ j)).toMetricSpace
          aoR c b (f j i.val)) atTop (𝓝 0) ∧
        Tendsto (fun j => letI := (g (φ j)).toMetricSpace
          aoR c b (q j i)) atTop (𝓝 0) ∧
        Tendsto (fun j => ((g (φ j)).edist (f j i.val) (q j i)).toReal)
          atTop (𝓝 0)) ∧
      ∀ σ : S → ℝ, (∀ i, 0 < σ i) →
        ∃ A : Finset (Y.carrier × ℝ),
          (∀ a ∈ A, a.1 ∈ F ∧ 0 < a.2 ∧ a.2 ≤ 1 ∧ 3 * a.2 < 2 * B a.1) ∧
          (Metric.closedBall Y.base R ⊆
            (⋃ a ∈ A, {x | (113 / 96 : ℝ) * a.2 ≤ dist a.1 x ∧
              dist a.1 x ≤ (19 / 16 : ℝ) * a.2}) ∪
                ⋃ i : S, Metric.ball i.val (σ i)) ∧
          ∀ᶠ j in atTop, letI := (g (φ j)).toMetricSpace
            (Metric.ball (p (φ j)) 1 ⊆
              (⋃ a ∈ A, {x | (113 / 96 : ℝ) * a.2 ≤ dist (f j a.1) x ∧
                dist (f j a.1) x ≤ (19 / 16 : ℝ) * a.2}) ∪
                  ⋃ i : S, Metric.ball (q j i) (σ i)) ∧
            ∀ a ∈ A, ∀ x : M (φ j),
              a.2 / 2 ≤ dist (f j a.1) x →
              dist (f j a.1) x ≤ 3 * a.2 →
              aNs c0 (f j a.1) x := by
  classical
  let (j : ℕ) : MetricSpace (M j) := (g j).toMetricSpace
  let (j : ℕ) : ProperSpace ((g j).toBasedMetricSpace (p j)).carrier :=
    (g j).a0j (hcomplete j)
  let (y : Y.carrier) : ProperSpace (Y.bsk y).carrier :=
    (inferInstance : ProperSpace Y.carrier)
  have hc : 0 ≤ c := cqO.trans aec.le
  have cx8 : 0 ≤ aJv := hc.trans aeB.le
  have hc1 : c < 1 := aeB.trans cx1
  have g6B : aMd < 1 := aec.trans hc1
  have hY := jeE g p D hcomplete hsec hconv
  have djE : ∀ α : ℝ, 0 < α → ∃ N : ℕ,
      bdk Y.carrier α N := by
    intro α hα
    obtain ⟨N, hN⟩ := e8F n hα
    exact ⟨N, hN g p D hcomplete hsec hconv⟩
  have hK : IsCompact (Metric.closedBall Y.base R) := isCompact_closedBall _ _
  obtain ⟨B, hB, dw0, hBmax⟩ :=
    jeI hY cj7 djE cqO g6B hcap
  obtain ⟨F, S, hS, hcover⟩ := nNg
    hK (fun y => B y / 4) (fun y => div_pos (hB y).1 (by norm_num))
  obtain ⟨a8B, eHf, kGT, _⟩ :=
    jeI hY cj7 djE cx8 cx1 hcap
  let T : Finset ℝ := insert cap (S.image a8B)
  have hT : T.Nonempty := ⟨cap, by simp [T]⟩
  let b : ℝ := T.min' hT
  have hb : 0 < b := by
    have hbmem : b ∈ T := Finset.min'_mem T hT
    rcases Finset.mem_insert.mp hbmem with heq | him
    · simpa only [heq] using hcap
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp him
      simpa only [hi] using (eHf i).1
  have bBN : b ≤ cap := Finset.min'_le T cap (by simp [T])
  have hbi (i : S) : b ≤ a8B i.val :=
    Finset.min'_le T (a8B i.val) (by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩)
  let ρ : ℝ := b / 16
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρb : ρ < b / 8 := by dsimp [ρ]; linarith
  have awx (i : S) (y : Y.carrier)
      (hy : 0 < dist i.val y) (hyb : dist i.val y ≤ b) :
      aNs aJv i.val y := by
    apply kGT i.val y hy
    have hi := hbi i
    have hipos := (eHf i.val).1
    linarith
  have ow (j : ℕ) (x y : M j) :
      ∃ γ : ℝ → M j, γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y := by
    obtain ⟨_, _, γ, _, h0, h1, hmin⟩ :=
      (g j).bzJ (hcomplete j) x y
    refine ⟨γ, h0, h1, ?_⟩
    intro s hs t ht
    change ((g j).edist (γ s) (γ t)).toReal = |s - t| * ((g j).edist x y).toReal
    rw [hmin s hs t ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  obtain ⟨φ, hφ, f, nNn, gkI, dL2, sts⟩ :=
    stu ow cj7 hconv
  have cj4 (i : S) (y : Y.carrier) (hy : y ≠ i.val) :
      (1 / 4 : ℝ) * B y ≤ dist y i.val := by
    have hi : i.val ∈ (S : Set Y.carrier) := i.property
    rw [hS] at hi
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using hi.2 y hy
  have href (i : S) :
      Tendsto (fun j => aoR c b (f j i.val)) atTop (𝓝 0) :=
    (jeF
      (fun j => g (φ j)) (fun j => D (φ j)) (fun j => hcomplete (φ j))
      (fun j => hsec (φ j)) (fun j => f j i.val) (fun j => f j i.val)
      (dL2 i.val) (by norm_num : (0 : ℝ) < 1 / 4) hc aec aeB hρ
      (by linarith : ρ < (1 / 4 : ℝ) * b / 2) bBN (awx i) B hBmax (cj4 i)
      (fun j => by change dist (f j i.val) (f j i.val) ≤ ρ; simpa using hρ.le)
      (fun _ => le_rfl)).1
  have ao3 (i : S) := ssA
    (fun j => g (φ j)) (fun j => hcomplete (φ j))
    hc1 hb hρ (fun j => f j i.val) (href i)
  choose q hq ajO using ao3
  have b8Q (i : S) :
      Tendsto (fun j => ((g (φ j)).edist (f j i.val) (q i j)).toReal)
        atTop (𝓝 0) :=
    (jeF
      (fun j => g (φ j)) (fun j => D (φ j)) (fun j => hcomplete (φ j))
      (fun j => hsec (φ j)) (fun j => f j i.val) (q i)
      (dL2 i.val) (by norm_num : (0 : ℝ) < 1 / 4) hc aec aeB hρ
      (by linarith : ρ < (1 / 4 : ℝ) * b / 2) bBN (awx i) B hBmax (cj4 i)
      (fun j => (hq i j).1) (fun j => (hq i j).2.1)).2
  refine ⟨B, F, S, b, ρ, φ, f, fun j i => q i j,
    hB, dw0, hBmax, hS, hcover, hb, bBN, hρ, hρb, awx,
    hφ, nNn, gkI, dL2, (fun j i => hq i j),
    (fun i => ⟨href i, ajO i, b8Q i⟩), ?_⟩
  intro σ hσ
  have adx : ∀ {ι : Type} [Finite ι] (y : ι → Y.carrier) (r : ι → ℝ),
      Metric.closedBall Y.base R ⊆ ⋃ i, Metric.ball (y i) (r i) →
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
        Metric.ball (p (φ j)) 1 ⊆ ⋃ i, Metric.ball (f j (y i)) (r i + η) := by
    intro ι _ y r hcov η hη
    exact sts y r hR hcov (fun j i => f j (y i))
      (fun i => by simpa only [dist_self] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
      η hη
  obtain ⟨A, hA, htarget, hsource⟩ :=
    Poincare.apI.stq
      (X := fun j => (g (φ j)).toBasedMetricSpace (p (φ j)))
      f nNn hK adx F S B
      (fun y _ => ⟨(hB y).1, by linarith [(hB y).2]⟩)
      hcover (fun j i => q i j) b8Q σ hσ
  have hasc (a : Y.carrier × ℝ) (ha : a ∈ A) :
      ∀ᶠ j in atTop, ∀ x : M (φ j),
        a.2 / 2 ≤ dist (f j a.1) x → dist (f j a.1) x ≤ 3 * a.2 →
          aNs c0 (f j a.1) x := by
    have hr : 0 < a.2 / 2 := half_pos (hA a ha).2.1
    exact kGE
      (fun j => g (φ j)) (fun j => D (φ j)) (fun j => hcomplete (φ j))
      (K := 1) (by norm_num) (fun j => hsec (φ j))
      (fun j => f j a.1) (dL2 a.1) hr hc0 (fun y cN2 cN3 =>
        dw0 a.1 y (hr.trans_le cN2) (cN3.trans_lt (hA a ha).2.2.2))
  refine ⟨A, hA, htarget, ?_⟩
  exact hsource.and ((eventually_all_finite A.finite_toSet).mpr hasc)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Topology
open Poincare.GromovHausdorff Poincare.Alexandrov Poincare.apI
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.RiemannianMetric
private theorem kGM
    {X : ℕ → axe.{u}} {Y : axe.{u}}
    (h : aVe X Y) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop) :
    aVe (fun j => X (φ j)) Y := by
  intro r hr
  obtain ⟨δ, hδ, hpos, ⟨⟨C, hC⟩, hdist⟩⟩ := h r hr
  exact ⟨fun j => δ (φ j), hδ.comp hφ, fun j => hpos (φ j),
    ⟨C, fun j => hC (φ j)⟩, hdist.comp hφ⟩
private theorem ssR
    {n : ℕ} {M : Type u} [Qa M]
    [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) {r : ℝ} (hr : 0 < r) (x y : M) :
    (g.edist x y).toReal =
      r * ((ac3 g (r ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr))).edist x y).toReal := by
  rw [beT, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_inv, Real.sqrt_sq hr.le]
  field_simp
theorem ssS
    {n : ℕ} {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)]
    [∀ j, T3Space (M j)] [∀ j, PreconnectedSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M j)]
    [∀ j, IsManifold (𝓡 n) ∞ (M j)]
    (g : ∀ j, PoincareMT.RiemannianMetric n (M j))
    (D : ∀ j, PoincareMT.aO (g j))
    (hcomplete : ∀ j, PoincareMT.mC (g j))
    (hsec : ∀ j (x : M j) (v w : TangentSpace (𝓡 n) x),
      -1 ≤ (D j).oH x v w)
    (p q : ∀ j, M j)
    {V Y : axe.{u}} [ProperSpace V.carrier] [ProperSpace Y.carrier]
    (cX3 : aVe (fun j => (g j).toBasedMetricSpace (p j)) V)
    {σ θ aMd c aJv b ρ cap : ℝ}
    (hσ : 0 < σ)
    (hθ : 0 < θ) (bN7 : θ < Real.pi / 2)
    (hc : 0 ≤ c) (hcθ : c < Real.cos (2 * θ))
    (aec : aMd < c) (aeB : c < aJv)
    (hρ : 0 < ρ) (hρb : ρ < σ * b / 2) (bBN : b ≤ cap)
    (aLC : ∀ y : V.carrier, 0 < dist V.base y → dist V.base y ≤ b →
      aNs aJv V.base y)
    (B : V.carrier → ℝ)
    (hmax : ∀ x : V.carrier, ∀ a : ℝ, 0 ≤ a → 2 * a ≤ cap →
      (∀ y : V.carrier, 0 < dist x y → dist x y < 2 * a →
        aNs aMd x y) → a ≤ B x)
    (cj4 : ∀ y : V.carrier, y ≠ V.base → σ * B y ≤ dist y V.base)
    (aV6 : ∀ j, ((g j).edist (p j) (q j)).toReal ≤ ρ)
    (cqL : ∀ j, letI := (g j).toMetricSpace
      aoR c b (q j) ≤ aoR c b (p j))
    (aKC : ∀ j, letI := (g j).toMetricSpace
      ∀ z : M j, dist (p j) z ≤ ρ →
        aoR c b (q j) ≤ 2 * aoR c b z)
    (hapos : ∀ j, 0 < (letI := (g j).toMetricSpace; aoR c b (q j))) :
    let a : ℕ → ℝ := fun j => letI := (g j).toMetricSpace; aoR c b (q j)
    let G := fun j => ac3 (g j) ((4 * a j) ^ 2)⁻¹
      (inv_pos.mpr (sq_pos_of_pos (mul_pos (by norm_num) (hapos j))))
    aVe (fun j => (G j).toBasedMetricSpace (q j)) Y →
      Tendsto (fun j => 4 * a j) atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, 4 * a j ≤ 1) ∧
      (∀ k : ℕ, bEv θ V.base k →
        ∀ y : Y.carrier, bEv θ y (k + 1)) ∧
      (∀ NV NY : ℕ, bdk V.carrier θ NV →
        bdk Y.carrier θ NY →
          cF0 V.carrier θ < cF0 Y.carrier θ) := by
  dsimp only
  intro fCJ
  let a : ℕ → ℝ := fun j => letI := (g j).toMetricSpace; aoR c b (q j)
  have ht (j : ℕ) : 0 < 4 * a j := mul_pos (by norm_num) (hapos j)
  let G := fun j => ac3 (g j) ((4 * a j) ^ 2)⁻¹
    (inv_pos.mpr (sq_pos_of_pos (ht j)))
  let Z : ℕ → axe.{u} := fun j => (G j).toBasedMetricSpace (q j)
  exact ssT
    g D hcomplete hsec p q cX3 hσ hθ bN7 hc hcθ aec aeB hρ hρb bBN
    aLC B hmax cj4 aV6 cqL aKC 4 (by norm_num)
    (fun j => 4 * a j) ht (fun _ => rfl)
    (Z := Z) (fun j => Equiv.refl (M j)) (fun _ => rfl)
    (fun j x y => ssR (g j) (ht j) x y) fCJ
theorem ssU
    (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (hθ : 0 < θ) (bN7 : θ < Real.pi / 2) :
    ∃ N : ℕ,
      ∀ {M : ℕ → Type} [∀ j, TopologicalSpace (M j)]
        [∀ j, T3Space (M j)] [∀ j, PreconnectedSpace (M j)]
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
      ∀ hapos : ∀ j, 0 < (letI := (g j).toMetricSpace; aoR c b (q j)),
      let a : ℕ → ℝ := fun j => letI := (g j).toMetricSpace; aoR c b (q j)
      let G := fun j => ac3 (g j) ((4 * a j) ^ 2)⁻¹
        (inv_pos.mpr (sq_pos_of_pos (mul_pos (by norm_num) (hapos j))))
      ∃ φ : ℕ → ℕ, ∃ S : aQW.{0},
        StrictMono φ ∧ (∀ j, 4 * a (φ j) ≤ 1) ∧
        ProperSpace S.aoy.carrier ∧
        (∀ x y : S.aoy.carrier, ∃ γ : ℝ → S.aoy.carrier,
          γ 0 = x ∧ γ 1 = y ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            dist (γ s) (γ t) = |s - t| * dist x y) ∧
        aVe
          (fun j => (G (φ j)).toBasedMetricSpace (q (φ j))) S.aoy ∧
        bsn S.aoy.carrier ∧
        bdk V.carrier θ N ∧
        bdk S.aoy.carrier θ N ∧
        (∀ k : ℕ, bEv θ V.base k →
          ∀ y : S.aoy.carrier, bEv θ y (k + 1)) ∧
        cF0 V.carrier θ <
          cF0 S.aoy.carrier θ := by
  classical
  obtain ⟨N, hN⟩ :=
    e8F.{0} n hθ
  refine ⟨N, ?_⟩
  intro M _ _ _ _ _ g D hcomplete hsec p q V _ cX3
    σ aMd c aJv b ρ cap hσ hc hcθ aec aeB hρ hρb bBN aLC
    B hmax cj4 aV6 cqL aKC hapos
  dsimp only
  let a : ℕ → ℝ := fun j => letI := (g j).toMetricSpace; aoR c b (q j)
  let r : ℕ → ℝ := fun j => 4 * a j
  have hr (j : ℕ) : 0 < r j := mul_pos (by norm_num) (hapos j)
  let G := fun j => ac3 (g j) (r j ^ 2)⁻¹
    (inv_pos.mpr (sq_pos_of_pos (hr j)))
  let DS := fun j => asA (g j) (D j) (r j ^ 2)⁻¹
    (inv_pos.mpr (sq_pos_of_pos (hr j)))
  obtain ⟨hazero, _⟩ := jeF
    g D hcomplete hsec p q cX3 hσ hc aec aeB hρ hρb bBN
    aLC B hmax cj4 aV6 cqL
  have bBO : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using hazero.const_mul 4
  have cQ : ∀ᶠ j in atTop, r j ≤ 1 :=
    (bBO.eventually_lt_const zero_lt_one).mono (fun _ h => h.le)
  obtain ⟨ψ, hψ, nNe⟩ := Filter.extraction_of_frequently_atTop cQ.frequently
  have xg (j : ℕ) : 1 ≤ (r (ψ j) ^ 2)⁻¹ :=
    (one_le_inv₀ (sq_pos_of_pos (hr (ψ j)))).mpr
      (by nlinarith only [hr (ψ j), nNe j])
  obtain ⟨ξ, S, hξ, kZ, ow, fCJ⟩ :=
    sqL
      (fun j => g (ψ j)) (fun j => q (ψ j)) hn
      (fun j => hcomplete (ψ j)) (fun j => D (ψ j)) (fun j => hsec (ψ j))
      (fun j => (r (ψ j) ^ 2)⁻¹) xg
  let φ : ℕ → ℕ := ψ ∘ ξ
  have hφ : StrictMono φ := hψ.comp hξ
  let : ProperSpace S.aoy.carrier := kZ
  have ana (j : ℕ) : r (φ j) ≤ 1 := nNe (ξ j)
  have hnew : aVe
      (fun j => (G (φ j)).toBasedMetricSpace (q (φ j))) S.aoy := fCJ
  have nNf (j : ℕ) : mC (G (φ j)) :=
    cj3 (g (φ j)) _ _ (hcomplete (φ j))
  have cX2 (j : ℕ) (x : M (φ j)) (v w : TangentSpace (𝓡 n) x) :
      -1 ≤ (DS (φ j)).oH x v w := by
    have hpos : 0 < (r (φ j) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (hr (φ j)))
    have hfrac : (1 : ℝ) / (r (φ j) ^ 2)⁻¹ ≤ 1 :=
      (div_le_one hpos).mpr (xg (ξ j))
    exact (neg_le_neg hfrac).trans
      (kGj (g (φ j)) (D (φ j))
        _ hpos 1 (hsec (φ j)) x v w)
  have kq : bsn S.aoy.carrier :=
    jeE
      (fun j => G (φ j)) (fun j => q (φ j)) (fun j => DS (φ j))
      nNf cX2 hnew
  have eHe : bdk V.carrier θ N :=
    hN g p D hcomplete hsec cX3
  have dL4 : bdk S.aoy.carrier θ N :=
    hN (fun j => G (φ j)) (fun j => q (φ j)) (fun j => DS (φ j))
      nNf cX2 hnew
  have fCK := kGM cX3 φ hφ.tendsto_atTop
  have hgrowth := ssS
    (fun j => g (φ j)) (fun j => D (φ j)) (fun j => hcomplete (φ j))
    (fun j => hsec (φ j)) (fun j => p (φ j)) (fun j => q (φ j))
    fCK hσ hθ bN7 hc hcθ aec aeB hρ hρb bBN aLC B hmax cj4
    (fun j => aV6 (φ j)) (fun j => cqL (φ j)) (fun j => aKC (φ j))
    (fun j => hapos (φ j)) hnew
  exact ⟨φ, S, hφ, ana, kZ, ow, hnew, kq, eHe, dL4,
    hgrowth.2.2.1, hgrowth.2.2.2 N N eHe dL4⟩
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT
theorem ssv
    {n : ℕ} {M : ℕ → Type*}
    [∀ j, TopologicalSpace (M j)] [∀ j, T3Space (M j)]
    [∀ j, MeasurableSpace (M j)] [∀ j, BorelSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M j)]
    [∀ j, IsManifold (𝓡 n) ∞ (M j)]
    (g : ∀ j, RiemannianMetric n (M j)) (D : ∀ j, aO (g j))
    (p : ∀ j, M j) (r : ℕ → ℝ) (hn : 2 ≤ n) (hr : ∀ j, 0 < r j)
    (hr1 : ∀ᶠ j in atTop, r j ≤ 1)
    (hdiv : Tendsto (fun j => ∫ x in (g j).ball (p j) (r j),
      (D j).aF x ∂(g j).e6) atTop atTop) :
    let G := fun j => ac3 (g j) (r j ^ 2)⁻¹
      (inv_pos.mpr (sq_pos_of_pos (hr j)))
    let DS := fun j => asA (g j) (D j) (r j ^ 2)⁻¹
      (inv_pos.mpr (sq_pos_of_pos (hr j)))
    Tendsto (fun j => ∫ x in (G j).ball (p j) 1,
      (DS j).aF x ∂(G j).e6) atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [hdiv.eventually (eventually_ge_atTop 0), hr1] with j hj hj1
  have xg : 1 ≤ (r j ^ 2)⁻¹ :=
    (one_le_inv₀ (sq_pos_of_pos (hr j))).mpr (by nlinarith only [hr j, hj1])
  have jg := sqK
    (g j) (D j) hn (r j ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr j))) (p j) (r j)
  have hs : Real.sqrt (r j ^ 2)⁻¹ * r j = 1 := by
    rw [Real.sqrt_inv, Real.sqrt_sq (hr j).le]
    exact inv_mul_cancel₀ (hr j).ne'
  rw [hs] at jg
  rw [jg]
  exact le_mul_of_one_le_left hj (one_le_pow₀ (Real.one_le_sqrt.mpr xg))
end PoincareMT
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
universe u
namespace PoincareMT.RiemannianMetric
private theorem g62 {r τ ε t z : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (hε : ε ≤ r / 65536)
    (ht : t ∈ Icc (7 * r / 12) (9 * r / 10))
    (hz : z ∈ Icc (2 * τ * t - (τ * r / 1024) / 4)
      (2 * τ * t + (τ * r / 1024) / 4)) :
    z ∈ Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8)) ∧
      ∀ d : ℝ, |z - τ * d| ≤ τ * ε → 9 * r / 8 < d ∧ d < 15 * r / 8 := by
  have hτr : 0 < τ * r := mul_pos hτ hr
  have hlo := mul_le_mul_of_nonneg_left ht.1 hτ.le
  have hhi := mul_le_mul_of_nonneg_left ht.2 hτ.le
  have he := mul_le_mul_of_nonneg_left hε hτ.le
  refine ⟨⟨by nlinarith only [hz.1, hlo, hτr], by nlinarith only [hz.2, hhi, hτr]⟩, ?_⟩
  intro d hd
  obtain ⟨cOb, emN⟩ := abs_le.mp hd
  constructor
  · apply (mul_lt_mul_iff_right₀ hτ).mp
    nlinarith only [hz.1, hlo, emN, he, hτr]
  · apply (mul_lt_mul_iff_right₀ hτ).mp
    nlinarith only [hz.2, hhi, cOb, he, hτr]
private theorem kHz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {δ : ℝ} (hδ : 0 < δ) (aqC : δ ≤ 1 / 256)
    (hul : 1 - δ ^ 2 ≤ ‖u‖) (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1 + δ ^ 2) (hsum : ‖u + v‖ ≤ 64 * δ) :
    (1 / 2 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ 1 ∧
    (1 / 2 : ℝ) ≤ ‖(1 / (1 + δ ^ 2)) • v‖ ∧
    ‖(1 / (1 + δ ^ 2)) • v‖ ≤ 1 ∧
    inner ℝ u ((1 / (1 + δ ^ 2)) • v) ≤ -1 + 128 * δ := by
  let κ := 1 / (1 + δ ^ 2)
  have hden : 0 < 1 + δ ^ 2 := by positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hn : ‖κ • v‖ = κ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
  have hv1 : ‖κ • v‖ ≤ 1 := by
    rw [hn]
    calc
      _ ≤ κ * (1 + δ ^ 2) := mul_le_mul_of_nonneg_left hv hκ.le
      _ = 1 := by dsimp [κ]; field_simp
  have kHA : inner ℝ u (u + v) ≤ 64 * δ := by
    calc
      _ ≤ ‖u‖ * ‖u + v‖ := real_inner_le_norm _ _
      _ ≤ 1 * (64 * δ) := mul_le_mul hu hsum (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hu0 : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have g63 : (1 - δ ^ 2) ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ hu0 hul 2
  have huv : inner ℝ u v ≤ -1 + 64 * δ + 2 * δ ^ 2 := by
    rw [inner_add_right, real_inner_self_eq_norm_sq] at kHA
    nlinarith [sq_nonneg (δ ^ 2)]
  have hnum : -1 + 64 * δ + 2 * δ ^ 2 ≤
      (-1 + 128 * δ) * (1 + δ ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg δ) hδ.le]
  have hpair : inner ℝ u (κ • v) ≤ -1 + 128 * δ := by
    rw [inner_smul_right]
    change κ * inner ℝ u v ≤ _
    calc
      _ ≤ κ * (-1 + 64 * δ + 2 * δ ^ 2) := mul_le_mul_of_nonneg_left huv hκ.le
      _ ≤ κ * ((-1 + 128 * δ) * (1 + δ ^ 2)) :=
        mul_le_mul_of_nonneg_left hnum hκ.le
      _ = -1 + 128 * δ := by dsimp [κ]; field_simp
  have nW : (1 / 2 : ℝ) ≤ ‖κ • v‖ := by
    have hneg : -inner ℝ u (κ • v) ≤ ‖κ • v‖ := by
      calc
        _ ≤ |inner ℝ u (κ • v)| := neg_le_abs _
        _ ≤ ‖u‖ * ‖κ • v‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖κ • v‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
        _ = _ := one_mul _
    linarith
  exact ⟨by nlinarith, hu, nW, hv1, hpair⟩
private theorem jff
    {n : ℕ} {M : Type u} [Qa M]
    [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (c : ℝ) (f : M → ℝ) (x : M) :
    D.gradient (fun y => c * f y) x = c • D.gradient f x := by
  apply (g.akx x).injective
  ext v
  rw [D.aha, bsq]
  simp only [map_smul, smul_apply, smul_eq_mul, D.aha]
theorem st7
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (hsec : ∀ x : M, ∀ v w : TangentSpace (𝓡 n) x,
      -1 ≤ D.oH x v w)
    (p : M) {r δ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hδ : 0 < δ) (aqC : δ ≤ 1 / 256)
    (aLC : ∀ y : M, r / 2 < (g.edist p y).toReal →
      (g.edist p y).toReal < 3 * r → ∀ a : ℝ, 0 < a →
        ∃ z : M, (g.edist y z).toReal < a ∧
          (1 - δ ^ 2 / 8) * (g.edist y z).toReal <
            (g.edist p z).toReal - (g.edist p y).toReal) :
    letI := g.toMetricSpace
    let τ := 1 / (1 + δ ^ 2 / 8)
    let ε := δ ^ 4 * r / 1048576
    let s := τ * r / 1024
    let I := Ioo (9 * r / 16) (15 * r / 16)
    ∃ F u : M → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ F ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, F x = u x / (2 * τ)) ∧
      IsProperMap (I.restrictPreimage F) ∧
      (∀ x : M, F x ∈ I → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) F x ≠ 0) ∧
      (∀ x : M, F x ∈ I →
        r < (g.edist p x).toReal ∧ (g.edist p x).toReal < 2 * r) ∧
      (∀ x : M, r < (g.edist p x).toReal → (g.edist p x).toReal < 2 * r →
        |F x - (g.edist p x).toReal / 2| ≤ ε / 2 ∧
        (1 / 4 : ℝ) ≤ g.cV x (D.gradient F x) ∧
        g.cV x (D.gradient F x) ≤ 1 ∧
        (∀ v : TangentSpace (𝓡 n) x,
          D.k8 F x v v ≤ (5 / r) * g.inner x v v) ∧
        1 - δ ^ 2 ≤ g.cV x (D.gradient u x) ∧
        g.cV x (D.gradient u x) ≤ 1 ∧
        ∀ v : TangentSpace (𝓡 n) x,
          D.k8 u x v v ≤ (5 / r) * g.inner x v v) ∧
      F ⁻¹' Icc (55 * r / 96) (9 * r / 10) ⊆ g.ball p (2 * r) ∧
      {x : M | (g.edist p x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)} ⊆
        F ⁻¹' Icc (7 * r / 12) (3 * r / 5) ∧
      ∀ t ∈ Icc (7 * r / 12) (9 * r / 10),
        IsCompact (F ⁻¹' {t}) ∧
        ∃ h : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h ∧
          let U := u ⁻¹' Ioo (2 * τ * t - s / 4) (2 * τ * t + s / 4)
          (∀ x : M, F x = t → Metric.closedBall x (s / 16) ⊆ U) ∧
          ∀ x ∈ U,
            (1 / 2 : ℝ) ≤ g.cV x (D.gradient u x) ∧
            g.cV x (D.gradient u x) ≤ 1 ∧
            (1 / 2 : ℝ) ≤ g.cV x (D.gradient h x) ∧
            g.cV x (D.gradient h x) ≤ 1 ∧
            g.inner x (D.gradient u x) (D.gradient h x) ≤ -1 + 128 * δ ∧
            ∀ v : TangentSpace (𝓡 n) x,
              D.k8 u x v v ≤ (3 / s) * g.inner x v v ∧
              D.k8 h x v v ≤ (3 / s) * g.inner x v v := by
  classical
  let := g.toMetricSpace
  let : ConnectedSpace M := { toNonempty := ⟨p⟩ }
  let τ := 1 / (1 + δ ^ 2 / 8)
  let ε := δ ^ 4 * r / 1048576
  let s := τ * r / 1024
  let I := Ioo (9 * r / 16) (15 * r / 16)
  let κ := 1 / (2 * τ)
  have hd2 : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hd4 : δ ^ 4 ≤ 1 := by
    have h := pow_le_pow_left₀ hδ.le (show δ ≤ 1 by linarith) 4
    norm_num at h
    exact h
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := by
    dsimp [τ]
    apply (div_le_one (by positivity)).mpr
    nlinarith [sq_nonneg δ]
  have e8J : (1 / 2 : ℝ) ≤ τ := by
    dsimp [τ]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ ≤ 1 := by
    dsimp [κ]
    apply (div_le_one (by positivity)).mpr
    linarith
  have sxo : (1 / 2 : ℝ) ≤ κ := by
    dsimp [κ]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hκτ : κ * τ = 1 / 2 := by dsimp [κ]; field_simp
  have hε : ε ≤ r / 65536 := by
    have h := mul_le_mul_of_nonneg_right hd4 hr.le
    dsimp [ε]
    linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hτ1 hr.le
    dsimp [s]
    nlinarith
  have h4s : 4 * s ≤ r / 256 := by
    have h := mul_le_mul_of_nonneg_right hτ1 hr.le
    dsimp [s]
    nlinarith
  have hHs : (5 / r) * s ≤ 1 := by
    have he : (5 / r) * s = 5 * τ / 1024 := by dsimp [s]; field_simp
    rw [he]
    linarith
  obtain ⟨u, hu, jfb, aeWJ, gld, sxp⟩ :=
    g.suL D hc hsec p
      hr hr1 (sq_pos_of_pos hδ) hd2 aLC
  have cyd : (δ ^ 2) ^ 2 * r / 1048576 = ε := by dsimp [ε]; ring
  have jfh (x : M) (hx : r < (g.edist p x).toReal)
      (hx' : (g.edist p x).toReal < 2 * r) :
      |u x - τ * (g.edist p x).toReal| ≤ τ * ε ∧
      1 - δ ^ 2 ≤ g.cV x (D.gradient u x) ∧
      g.cV x (D.gradient u x) ≤ 1 ∧
      ∀ v : TangentSpace (𝓡 n) x,
        D.k8 u x v v ≤ (5 / r) * g.inner x v v := by
    simpa only [cyd] using sxp x hx hx'
  let F := fun x => κ * u x
  have hF : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ F := contMDiff_const.mul hu
  have hnorm (x : M) :
      g.cV x (D.gradient F x) = κ * g.cV x (D.gradient u x) := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    rw [show D.gradient F x = κ • D.gradient u x from jff D κ u x]
    change ‖κ • D.gradient u x‖ = κ * ‖D.gradient u x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
  have hleft : κ * (τ * (9 * r / 8)) = 9 * r / 16 := by
    rw [← mul_assoc, hκτ]
    ring
  have hright : κ * (τ * (15 * r / 8)) = 15 * r / 16 := by
    rw [← mul_assoc, hκτ]
    ring
  have ahM (x : ℝ) :
      x ∈ Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8)) ↔ κ * x ∈ I := by
    dsimp only [I]
    rw [← hleft, ← hright]
    simp only [mem_Ioo, mul_lt_mul_iff_right₀ hκ]
  have jeS : IsProperMap (I.restrictPreimage F) := by
    let target : Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8)) ≃ₜ I :=
      (Homeomorph.mulLeft₀ κ hκ.ne').subtype ahM
    let source : (F ⁻¹' I) ≃ₜ (u ⁻¹' Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8))) :=
      (Homeomorph.refl M).subtype (fun x => (ahM (u x)).symm)
    exact (target.isProperMap.comp jfb).comp source.isProperMap
  have b4n (x : M) (hx : F x ∈ I) :
      r < (g.edist p x).toReal ∧ (g.edist p x).toReal < 2 * r :=
    gld x ((ahM (u x)).mpr hx)
  have d2O (x : M) (hx : r < (g.edist p x).toReal)
      (hx' : (g.edist p x).toReal < 2 * r) :
      |F x - (g.edist p x).toReal / 2| ≤ ε / 2 ∧
      (1 / 4 : ℝ) ≤ g.cV x (D.gradient F x) ∧
      g.cV x (D.gradient F x) ≤ 1 ∧
      ∀ v : TangentSpace (𝓡 n) x,
        D.k8 F x v v ≤ (5 / r) * g.inner x v v := by
    obtain ⟨zL, hl, apz, aze⟩ := jfh x hx hx'
    refine ⟨?_, ?_, ?_, ?_⟩
    · have he : F x - (g.edist p x).toReal / 2 =
          κ * (u x - τ * (g.edist p x).toReal) := by
        dsimp [F]
        rw [mul_sub, ← mul_assoc, hκτ]
        ring
      rw [he, abs_mul, abs_of_pos hκ]
      have h := mul_le_mul_of_nonneg_left zL hκ.le
      simpa only [← mul_assoc, hκτ, one_div_mul_eq_div] using h
    · rw [hnorm]
      have h := mul_le_mul_of_nonneg_left hl hκ.le
      have nW := mul_le_mul_of_nonneg_right sxo (show 0 ≤ 1 - δ ^ 2 by linarith)
      nlinarith
    · rw [hnorm]
      exact (mul_le_mul_of_nonneg_left apz hκ.le).trans (by simpa using hκ1)
    · intro v
      change D.k8 (fun y => κ * u y) x v v ≤ _
      rw [D.ceg]
      have hv : 0 ≤ g.inner x v v := by
        by_cases hv : v = 0
        · simp [hv]
        · exact (g.pos x v hv).le
      calc
        _ ≤ κ * ((5 / r) * g.inner x v v) := mul_le_mul_of_nonneg_left (aze v) hκ.le
        _ ≤ 1 * ((5 / r) * g.inner x v v) :=
          mul_le_mul_of_nonneg_right hκ1 (mul_nonneg (by positivity) hv)
        _ = _ := one_mul _
  have bsm (x : M) (hx : F x ∈ I) :
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) F x ≠ 0 :=
    (g.b8S F x).mp
      ((by norm_num : (0 : ℝ) < 1 / 4).trans_le
        (d2O x (b4n x hx).1 (b4n x hx).2).2.1)
  have lU : Icc (55 * r / 96) (9 * r / 10) ⊆ I := by
    intro t ht
    change 9 * r / 16 < t ∧ t < 15 * r / 16
    constructor <;> linarith [ht.1, ht.2]
  have hball : F ⁻¹' Icc (55 * r / 96) (9 * r / 10) ⊆ g.ball p (2 * r) := by
    intro x hx
    rw [← g.toMetricSpace_ball, Metric.mem_ball, dist_comm]
    exact (b4n x (lU hx)).2
  have ads : {x : M | (g.edist p x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)} ⊆
      F ⁻¹' Icc (7 * r / 12) (3 * r / 5) := by
    intro x hx
    have a1i : r < (g.edist p x).toReal := by linarith [hx.1]
    have bn4 : (g.edist p x).toReal < 2 * r := by linarith [hx.2]
    have h := abs_le.mp (d2O x a1i bn4).1
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨F, u, hF, hu, ?_, jeS, bsm, b4n, ?_, hball, ads, ?_⟩
  · intro x
    dsimp [F, κ]
    ring
  · intro x hx hx'
    exact ⟨(d2O x hx hx').1, (d2O x hx hx').2.1,
      (d2O x hx hx').2.2.1, (d2O x hx hx').2.2.2,
      (jfh x hx hx').2⟩
  · intro t ht
    have fCX : t ∈ Icc (55 * r / 96) (9 * r / 10) := by
      exact ⟨by linarith [ht.1], ht.2⟩
    have aMf : IsCompact (F ⁻¹' Icc (55 * r / 96) (9 * r / 10)) :=
      Poincare.bRN.dxc jeS lU
    have oW : IsCompact (F ⁻¹' {t}) := aMf.of_isClosed_subset
      (isClosed_singleton.preimage hF.continuous) (by
        intro x hx
        have hxt : F x = t := hx
        simpa only [mem_preimage, hxt] using fCX)
    let T := u ⁻¹' Icc (2 * τ * t - s / 4) (2 * τ * t + s / 4)
    have glg : Icc (2 * τ * t - s / 4) (2 * τ * t + s / 4) ⊆
        Ioo (τ * (9 * r / 8)) (τ * (15 * r / 8)) := by
      intro z hz
      exact (g62 hr hτ hε ht hz).1
    have hT : IsCompact T :=
      Poincare.bRN.dxc jfb glg
    have kHB (x : M) (hx : x ∈ T) :
        9 * r / 8 < dist p x ∧ dist p x < 15 * r / 8 := by
      have hxc := gld x (glg hx)
      exact (g62 hr hτ hε ht hx).2
        ((g.edist p x).toReal) (jfh x hxc.1 hxc.2).1
    have adr (x : M) (hx : x ∈ T) (y : M) (hy : y ∈ Metric.closedBall x (4 * s)) :
        1 - δ ^ 2 ≤ g.cV y (D.gradient u y) ∧
        g.cV y (D.gradient u y) ≤ 1 ∧
        ∀ v : TangentSpace (𝓡 n) y,
          D.k8 u y v v ≤ (5 / r) * g.inner y v v := by
      have hxy : dist x y ≤ 4 * s := by
        simpa only [Metric.mem_closedBall, dist_comm] using hy
      have hxc := kHB x hx
      have hlo : r < (g.edist p y).toReal := by
        change r < dist p y
        have htri := dist_triangle p y x
        rw [dist_comm y x] at htri
        linarith
      have hhi : (g.edist p y).toReal < 2 * r := by
        change dist p y < 2 * r
        have htri := dist_triangle p x y
        linarith
      exact (jfh y hlo hhi).2
    have o8 (x : M) (hx : x ∈ T) :
        s ≤ (2 * τ * t + 3 * s / 2) - u x ∧
          (2 * τ * t + 3 * s / 2) - u x ≤ 2 * s := by
      change u x ∈ Icc (2 * τ * t - s / 4) (2 * τ * t + s / 4) at hx
      constructor <;> linarith [hx.1, hx.2]
    obtain ⟨v, hv, hpair⟩ := g.nOv D hc hsec hu hT
      hs hs1 hδ (by linarith : δ ≤ 1 / 16) (by positivity : 0 ≤ 5 / r) hHs o8 adr
    let ν := 1 / (1 + δ ^ 2)
    let h := fun x => ν * v x
    have hν : 0 < ν := by dsimp [ν]; positivity
    have hν1 : ν ≤ 1 := by
      dsimp [ν]
      apply (div_le_one (by positivity)).mpr
      nlinarith [sq_nonneg δ]
    have hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h := contMDiff_const.mul hv
    have hH3 : 5 / r ≤ 3 / s := (le_div_iff₀ hs).mpr (by linarith)
    refine ⟨oW, h, hh, ?_, ?_⟩
    · intro x hx y hy
      have hux : u x = 2 * τ * t := by
        have hx' : u x / (2 * τ) = t := by
          simpa only [F, κ, div_eq_mul_inv, mul_comm, one_mul] using hx
        have he := (div_eq_iff (by positivity : 2 * τ ≠ 0)).mp hx'
        simpa only [mul_comm, mul_left_comm, mul_assoc] using he
      have hxT : x ∈ T := by
        change u x ∈ Icc (2 * τ * t - s / 4) (2 * τ * t + s / 4)
        rw [hux]
        constructor <;> linarith
      have hxy : (g.edist x y).toReal ≤ s / 16 := by
        change dist x y ≤ s / 16
        simpa only [Metric.mem_closedBall, dist_comm] using hy
      have hvalue := g.e8V hc hu x y
        (L := 1) (by
          intro z hz
          exact (adr x hxT z (by
            apply Metric.mem_closedBall.mpr
            have hz' : dist z x ≤ (g.edist x y).toReal := hz
            linarith)).2.1)
      simp only [NNReal.coe_one, one_mul] at hvalue
      have habs := hvalue.trans hxy
      rw [hux] at habs
      obtain ⟨hlo, hhi⟩ := abs_le.mp habs
      change 2 * τ * t - s / 4 < u y ∧ u y < 2 * τ * t + s / 4
      constructor <;> linarith
    · intro x hx
      have hxT : x ∈ T := ⟨hx.1.le, hx.2.le⟩
      have ckf := adr x hxT x (Metric.mem_closedBall.mpr (by simp; positivity))
      have hp := hpair x hxT
      let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      have oR : D.gradient h x = ν • D.gradient v x := jff D ν v x
      have hb := kHz
        (D.gradient u x) (D.gradient v x) hδ aqC ckf.1 ckf.2.1 hp.2.1 hp.2.2.2
      change (1 / 2 : ℝ) ≤ ‖D.gradient u x‖ ∧ ‖D.gradient u x‖ ≤ 1 ∧
        (1 / 2 : ℝ) ≤ ‖D.gradient h x‖ ∧ ‖D.gradient h x‖ ≤ 1 ∧
        inner ℝ (D.gradient u x) (D.gradient h x) ≤ -1 + 128 * δ ∧ _
      rw [oR]
      refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, ?_⟩
      intro w
      have hw : 0 ≤ g.inner x w w := by
        change 0 ≤ inner ℝ w w
        exact real_inner_self_nonneg
      refine ⟨(ckf.2.2 w).trans (mul_le_mul_of_nonneg_right hH3 hw), ?_⟩
      change D.k8 (fun y => ν * v y) x w w ≤ _
      rw [D.ceg]
      calc
        _ ≤ ν * ((3 / s) * g.inner x w w) :=
          mul_le_mul_of_nonneg_left (hp.2.2.1 w) hν.le
        _ ≤ 1 * ((3 / s) * g.inner x w w) :=
          mul_le_mul_of_nonneg_right hν1 (mul_nonneg (by positivity) hw)
        _ = _ := one_mul _
end PoincareMT.RiemannianMetric
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem svj
    {n : ℕ} {M : Type*} [Qa M] [T3Space M] [Qh M]
    [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ x (v w : Qd (𝓡 n) x), -K ≤ D.oH x v w)
    (p : M) {ι : Type*} [Finite ι] (f h : ι → M → ℝ)
    {U : Set M} (hU : IsOpen U)
    (hf : ∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i))
    {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hpair : ∀ i x, x ∈ U →
      g.cV x (D.gradient (f i) x) ≤ 1 ∧
      g.cV x (D.gradient (h i) x) ≤ 1 ∧
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * δ)
    (agQ : ∀ i x, x ∈ U → ∀ v : Qd (𝓡 n) x,
      D.k8 (f i) x v v ≤ C * g.inner x v v ∧
      D.k8 (h i) x v v ≤ C * g.inner x v v)
    {r R R' : ℝ} (hr : 0 < r) (hRR : R < R')
    (hball : ∀ x, g.edist p x ≤ ENNReal.ofReal R' → x ∈ U)
    {q : ℝ} (hq : 0 ≤ q)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ rho : M → ℝ, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho ∧
      ∀ x : M, r ≤ (g.edist p x).toReal → (g.edist p x).toReal ≤ R →
        |rho x - (g.edist p x).toReal| ≤ ε ∧
        g.cV x (D.gradient rho x) ≤ 1 + η ∧
        (∀ v : Qd (𝓡 n) x,
          D.k8 rho x v v ≤ (4 / (3 * r) + K * R' / 4 + η) * g.inner x v v) ∧
        ((∀ i, |f i x - f i p| ≤ q) → ∀ i,
          |g.inner x (D.gradient rho x) (D.gradient (f i) x)| ≤
            4 * Real.sqrt δ + q / r + C * R' / 2 + η ∧
          |g.inner x (D.gradient rho x) (D.gradient (h i) x)| ≤
            4 * Real.sqrt δ + q / r + C * R' / 2 + η) := by
  let T := {y : M | r ≤ (g.edist p y).toReal ∧ (g.edist p y).toReal ≤ R}
  let S := {y : M | (r ≤ (g.edist p y).toReal ∧ (g.edist p y).toReal ≤ R) ∧
    ∀ i, |f i y - f i p| ≤ q}
  have hT : Qi T := g.kHd hc p r R
  have hclosed : IsClosed {y : M | ∀ i, |f i y - f i p| ≤ q} := by
    simpa only [ofPred_forall, Pi.sub_apply] using isClosed_iInter (fun i =>
      isClosed_le (((hf i).continuous.sub continuous_const).abs) continuous_const)
  have hS : Qi S := hT.inter_right hclosed
  obtain ⟨rho, jD, zL, oR, aze, mD⟩ :=
    g.svk
      D hc hK hsec p f h hU (fun i => (hf i).contMDiffOn)
      (fun i => (hh i).contMDiffOn) hδ hC hpair agQ hT hS.isClosed
      (fun _ hy => hy.1) hr (fun _ hy => ⟨hy.1, hy.2.trans_lt hRR⟩)
      hball (q := q / r) (by
        intro i y hy
        calc
          |f i y - f i p| / (g.edist p y).toReal ≤ q / (g.edist p y).toReal :=
            div_le_div_of_nonneg_right (hy.2 i) (hr.le.trans hy.1.1)
          _ ≤ q / r := div_le_div_of_nonneg_left hq hr hy.1.1) hε hη
  refine ⟨rho, jD, ?_⟩
  intro x hx hx'
  exact ⟨zL x ⟨hx, hx'⟩, oR x ⟨hx, hx'⟩, aze x ⟨hx, hx'⟩,
    fun o8 i => mD i x ⟨⟨hx, hx'⟩, o8⟩⟩
end PoincareMT.RiemannianMetric
end
section
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology Bundle
set_option linter.unusedVariables false in
theorem PoincareMT.RiemannianMetric.swP
    {m k : ℕ} (hm : 2 ≤ m) {M : Type*}
    [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m+k))) M]
    [IsManifold (𝓡 (m+k)) ∞ M]
    {δ H η C₀ : ℝ} (hδ : 0 ≤ δ) (cQ : δ ≤ 1/(256*((k:ℝ)+1)^2))
    (hH : 0 ≤ H) (hη : 0 < η) (hC₀ : 0 ≤ C₀) :
    let ρ := min 1 (η/80)
    let A := 9*Real.exp (256*H*ρ)
    let q := ρ/(4*A^k)
    let N := ⌈PoincareMT.RiemannianMetric.akE (m+k) 1 3 /
      PoincareMT.RiemannianMetric.akE (m+k) 1 (q/2)⌉₊
    let Λ := max 1 ((N:ℝ)*ρ)
    let β := min (40*ρ) (q/4)
    ∀(hIH : ∀ (G : PoincareMT.RiemannianMetric (m+k) M)
      (DG : PoincareMT.aO G),
      PoincareMT.mC G →
      (∀ x (v w : TangentSpace (𝓡 (m+k)) x), -1 ≤ DG.oH x v w) →
      ∀ (f' h' : Fin k → M → ℝ)
        (hf' : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (f' i))
        (_hh' : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (h' i)) (V : Opens M),
      (∀ x ∈ V, ∀ i,
        G.cV x (DG.gradient (f' i) x) ≤ 1 ∧
        G.cV x (DG.gradient (h' i) x) ≤ 1) →
      (∀ x ∈ V, ∀ i,
        G.inner x (DG.gradient (f' i) x) (DG.gradient (h' i) x) ≤ -1+2*δ) →
      (∀ x ∈ V, ∀ i j, i ≠ j →
        |G.inner x (DG.gradient (f' i) x) (DG.gradient (f' j) x)| ≤ δ ∧
        |G.inner x (DG.gradient (f' i) x) (DG.gradient (h' j) x)| ≤ δ ∧
        |G.inner x (DG.gradient (h' i) x) (DG.gradient (f' j) x)| ≤ δ ∧
        |G.inner x (DG.gradient (h' i) x) (DG.gradient (h' j) x)| ≤ δ) →
      (∀ x ∈ V, ∀ i j, i ≠ j →
        G.inner x (DG.gradient (f' i) x) (DG.gradient (f' j) x) ≤ 0) →
      (∀ x ∈ V, ∀ i z,
        DG.k8 (f' i) x z z ≤ (Λ*H)*G.inner x z z ∧
        DG.k8 (h' i) x z z ≤ (Λ*H)*G.inner x z z) →
      let F' := fun x i => f' i x
      let hF' : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F' := contMDiff_pi_space.mpr hf'
      ∀ (a2v : ∀ x ∈ V, Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) F' x))
        (c' : Fin k → ℝ),
      letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
        ⟨finrank_euclideanSpace_fin⟩
      letI := ajb (m := m) hF' V a2v c'
      letI := akU (m := m) hF' V a2v c'
      let L' := afj F' V c'
      let incl' := abe F' V c'
      let gL' := G.aoz hF' V a2v c'
      CompactSpace L' → ConnectedSpace L' → PoincareMT.mC gL' →
      (∀ x y : L', gL'.edist x y ≤ 1) →
      (∀ x : L', ∀ y : M, G.edist (incl' x) y ≤ ENNReal.ofReal (β/Λ) → y ∈ V) →
      ∀ K' : L' → ℝ, Continuous K' → (∀ x, 0 ≤ K' x) →
      (∀ x (v w : TangentSpace (𝓡 m) x),
        -K' x ≤ gL'.abj.oH x v w) →
      (∫ x, max 0 (gL'.abj.aF x) ∂gL'.e6) ≤
        C₀*(1+∫ x, K' x ∂gL'.e6))
    (g : PoincareMT.RiemannianMetric (m+k) M)
    (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 (m+k)) x), -1 ≤ D.oH x v w)
    (f h : Fin k → M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 (m+k)) 𝓘(ℝ,ℝ) ∞ (h i))
    (U : Opens M) (p : M) {r : ℝ} (hr : 0 < r) (a9N : r ≤ 1/2) (jg : Λ*r ≤ 1)
    (hunit : ∀ x ∈ U, ∀ i,
      g.cV x (D.gradient (f i) x) ≤ 1 ∧
      g.cV x (D.gradient (h i) x) ≤ 1)
    (hpair : ∀ x ∈ U, ∀ i,
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1+2*δ)
    (mD : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (f i) x) (D.gradient (h j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (h j) x)| ≤ δ)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (D.gradient (f i) x) (D.gradient (f j) x) ≤ 0)
    (agQ : ∀ x ∈ U, ∀ i z,
      D.k8 (f i) x z z ≤ (H/r)*g.inner x z z ∧
      D.k8 (h i) x z z ≤ (H/r)*g.inner x z z),
    let F := fun x i => f i x
    let hF : ContMDiff (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) ∞ F := contMDiff_pi_space.mpr hf
    ∃ hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 (m+k)) 𝓘(ℝ,Fin k → ℝ) F x),
      ∀ c : Fin k → ℝ,
      (∀ x ∈ U, F x = c → x ∈ g.ball p (2*r)) →
      (∀ x ∈ U, F x = c → ∀ y : M,
        g.edist x y ≤ ENNReal.ofReal (η*r) → y ∈ U) →
      letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
        ⟨finrank_euclideanSpace_fin⟩
      letI := ajb (m := m) hF U hreg c
      letI := akU (m := m) hF U hreg c
      let L := afj F U c
      let gL := g.aoz hF U hreg c
      IsCompact (univ : Set L) ∧ PoincareMT.mC gL ∧
      Finite (ConnectedComponents L) ∧ Nat.card (ConnectedComponents L) ≤ N ∧
      (∀ x y : L, y ∈ connectedComponent x →
        gL.edist x y ≤ ENNReal.ofReal ((N:ℝ)*ρ*r)) ∧
      ∀ z : L,
        let C := Poincare.atD (EuclideanSpace ℝ (Fin m)) z
        let gC := gL.aFF z
        ∀ K : C → ℝ, Continuous K → (∀ x, 0 ≤ K x) →
        (∀ x (v w : TangentSpace (𝓡 m) x),
          -K x ≤ gC.abj.oH x v w) →
        (∫ x, max 0 (gC.abj.aF x) ∂gC.e6) ≤
          C₀*((Λ*r)^(m-2)+∫ x, K x ∂gC.e6) := by
  classical
  intro ρ A q N Λ β hIH g D hc hsec f h hf hh U p r hr a9N jg hunit hpair mD aJw agQ F hF
  have jfc : ∀ x ∈ U, ∀ i,
      g.cV x (g.gradient (f i) x) ≤ 1 ∧
      g.cV x (g.gradient (h i) x) ≤ 1 := by
    simpa only [PoincareMT.aO.c7j] using hunit
  have djI : ∀ x ∈ U, ∀ i,
      g.inner x (g.gradient (f i) x) (g.gradient (h i) x) ≤ -1+2*δ := by
    simpa only [PoincareMT.aO.c7j] using hpair
  have jfd : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (g.gradient (f i) x) (g.gradient (f j) x)| ≤ δ ∧
      |g.inner x (g.gradient (h i) x) (g.gradient (f j) x)| ≤ δ := by
    intro x hx i j hij
    simpa only [PoincareMT.aO.c7j] using
      And.intro (mD x hx i j hij).1 (mD x hx i j hij).2.2.1
  have nOo : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (g.gradient (f i) x) (g.gradient (f j) x) ≤ 0 := by
    simpa only [PoincareMT.aO.c7j] using aJw
  obtain ⟨hreg, ow⟩ := g.svc D hc
    (by omega) hsec f h hf hh U hδ cQ hH jfc djI jfd nOo
    hr a9N hη agQ p
  refine ⟨hreg, ?_⟩
  intro c lU adr
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hF U hreg c
  let := akU (m := m) hF U hreg c
  let L := afj F U c
  let incl := abe F U c
  let gL := g.aoz hF U hreg c
  obtain ⟨hcompact, hcomplete, hfinite, hcard, hdiam⟩ := ow c lU adr
  refine ⟨hcompact, hcomplete, hfinite, hcard, hdiam, ?_⟩
  let : CompactSpace L := isCompact_univ_iff.mp hcompact
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρη : 80*ρ ≤ η := by
    have hh := min_le_right (1:ℝ) (η/80)
    dsimp only [ρ] at *
    linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hΛ : 0 < Λ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hβ : 0 < β := by dsimp [β]; positivity
  let s := 2*ρ*r
  have hs : 0 < s := by dsimp [s]; positivity
  have aH8 : 9*Real.exp (128*(H/r)*s) = A := by
    congr 2
    dsimp [s]
    field_simp
    ring
  have hqeq : s/(4*(9*Real.exp (128*(H/r)*s))^k) = 2*q*r := by
    rw [aH8]
    dsimp [s, q]
    ring
  have swQ : min (20*s) ((s/(4*(9*Real.exp (128*(H/r)*s))^k))/8) = β*r := by
    rw [hqeq]
    dsimp only [β]
    rw [min_mul_of_nonneg _ _ hr.le]
    congr 1 <;> ring
  have d2M : ∀ x : L, ∀ y : M,
      g.edist (incl x) y ≤ ENNReal.ofReal (40*s) → y ∈ U := by
    intro x y hy
    apply adr (incl x) x.1.2 x.2 y
    apply hy.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [s]
    nlinarith [mul_le_mul_of_nonneg_right hρη hr.le]
  obtain ⟨bVF, aqt⟩ := g.swR
    D hc f h hf hh U hδ cQ (div_nonneg hH hr.le)
    jfc djI jfd nOo agQ hs
  intro z
  obtain ⟨V, hVU, hVC, kHt, a2w, e, hincl, hconn, eHp, d7,
    hdist, aE4, hscalar, hint⟩ := aqt c d2M z
  let := ajb (m := m) hF V a2w c
  let := akU (m := m) hF V a2w c
  let C := Poincare.atD (EuclideanSpace ℝ (Fin m)) z
  let gC := gL.aFF z
  let LV := afj F V c
  let eHq := abe F V c
  let gV := g.aoz hF V a2w c
  dsimp only
  intro K hK b4k cee
  let : ConnectedSpace LV := hconn
  let : CompactSpace LV := eHp isClosed_connectedComponent.isCompact
  have swS (x y : C) : gC.edist x y = gL.edist x.val y.val :=
    PoincareMT.RiemannianMetric.dw7
      isClosed_connectedComponent gL gC (fun _ _ _ => rfl) x y
  have swT : ∀ x y : LV, gV.edist x y ≤ ENNReal.ofReal (Λ*r) := by
    intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    change gV.edist (e x) (e y) ≤ _
    rw [hdist, swS]
    have hy : y.val ∈ connectedComponent x.val := by
      rw [← connectedComponent_eq x.property]
      exact y.property
    apply (hdiam x.val y.val hy).trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (le_max_right 1 ((N:ℝ)*ρ)) hr.le
  have kHi : ∀ x : LV, ∀ y : M,
      g.edist (eHq x) y ≤ ENNReal.ofReal (β*r) → y ∈ V := by
    intro x y hy
    obtain ⟨x, rfl⟩ := e.surjective x
    have hinc : eHq (e x) = incl x.val := hincl x
    change g.edist (eHq (e x)) y ≤ _ at hy
    rw [hinc, ← swQ] at hy
    exact kHt x.val x.property y hy
  let KV : LV → ℝ := K ∘ e.symm
  have hKV : Continuous KV := hK.comp e.symm.continuous
  have swU : ∀ x, 0 ≤ KV x := fun x => b4k _
  have swV : ∀ x (v w : TangentSpace (𝓡 m) x),
      -KV x ≤ gV.abj.oH x v w := by
    have ht := gC.abj.g6E
      gV.abj e (by norm_num : 0 < (1:ℝ))
      (by simpa only [one_mul] using d7) cee
    intro x v w
    simpa only [KV, Function.comp_apply, inv_one, one_mul] using ht x v w
  have hb := g.swW hm
    hδ cQ hH hβ hΛ hC₀ hIH D hc hsec f h hf hh V hr jg
    (fun x hx => hunit x (hVU hx)) (fun x hx => hpair x (hVU hx))
    (fun x hx => mD x (hVU hx)) (fun x hx => aJw x (hVU hx))
    (fun x hx => agQ x (hVU hx)) a2w c
    (inferInstance : CompactSpace LV) (inferInstance : ConnectedSpace LV)
    swT kHi KV hKV swU swV
  have hSc : (∫ y, max 0 (gV.abj.aF y) ∂gV.e6) =
      ∫ x, max 0 (gC.abj.aF x) ∂gC.e6 := by
    rw [← hint (fun y => max 0 (gV.abj.aF y))]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [← hscalar x]
  have hKi : (∫ y, KV y ∂gV.e6) = ∫ x, K x ∂gC.e6 := by
    rw [← hint KV]
    apply integral_congr_ae
    filter_upwards [] with x
    exact congrArg K (e.symm_apply_apply x)
  rw [hSc, hKi] at hb
  exact hb
set_option linter.unusedVariables false in
theorem PoincareMT.RiemannianMetric.swX
    {n m k : ℕ} (hdim : n = m+k) (hm : 2 ≤ m) {M : Type*}
    [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    {δ H η C₀ : ℝ} (hδ : 0 ≤ δ) (cQ : δ ≤ 1/(256*((k:ℝ)+1)^2))
    (hH : 0 ≤ H) (hη : 0 < η) (hC₀ : 0 ≤ C₀) :
    let ρ := min 1 (η/80)
    let A := 9*Real.exp (256*H*ρ)
    let q := ρ/(4*A^k)
    let N := ⌈PoincareMT.RiemannianMetric.akE n 1 3 /
      PoincareMT.RiemannianMetric.akE n 1 (q/2)⌉₊
    let Λ := max 1 ((N:ℝ)*ρ)
    let β := min (40*ρ) (q/4)
    ∀(hIH : ∀ (G : PoincareMT.RiemannianMetric n M)
      (DG : PoincareMT.aO G),
      PoincareMT.mC G →
      (∀ x (v w : TangentSpace (𝓡 n) x), -1 ≤ DG.oH x v w) →
      ∀ (f' h' : Fin k → M → ℝ)
        (hf' : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (f' i))
        (_hh' : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (h' i)) (V : Opens M),
      (∀ x ∈ V, ∀ i,
        G.cV x (DG.gradient (f' i) x) ≤ 1 ∧
        G.cV x (DG.gradient (h' i) x) ≤ 1) →
      (∀ x ∈ V, ∀ i,
        G.inner x (DG.gradient (f' i) x) (DG.gradient (h' i) x) ≤ -1+2*δ) →
      (∀ x ∈ V, ∀ i j, i ≠ j →
        |G.inner x (DG.gradient (f' i) x) (DG.gradient (f' j) x)| ≤ δ ∧
        |G.inner x (DG.gradient (f' i) x) (DG.gradient (h' j) x)| ≤ δ ∧
        |G.inner x (DG.gradient (h' i) x) (DG.gradient (f' j) x)| ≤ δ ∧
        |G.inner x (DG.gradient (h' i) x) (DG.gradient (h' j) x)| ≤ δ) →
      (∀ x ∈ V, ∀ i j, i ≠ j →
        G.inner x (DG.gradient (f' i) x) (DG.gradient (f' j) x) ≤ 0) →
      (∀ x ∈ V, ∀ i z,
        DG.k8 (f' i) x z z ≤ (Λ*H)*G.inner x z z ∧
        DG.k8 (h' i) x z z ≤ (Λ*H)*G.inner x z z) →
      let F' := fun x i => f' i x
      let hF' : ContMDiff (𝓡 n) 𝓘(ℝ,Fin k → ℝ) ∞ F' := contMDiff_pi_space.mpr hf'
      ∀ (a2v : ∀ x ∈ V, Surjective (mfderiv (𝓡 n) 𝓘(ℝ,Fin k → ℝ) F' x))
        (c' : Fin k → ℝ),
      letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = m+k) :=
        ⟨by simpa only [hdim] using
        (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n)⟩
      letI := ajb (m := m) hF' V a2v c'
      letI := akU (m := m) hF' V a2v c'
      let L' := afj F' V c'
      let incl' := abe F' V c'
      let gL' : PoincareMT.RiemannianMetric m L' := PoincareMT.RiemannianMetric.Induced.aOU G
        (abe F' V c') (aF1 (m := m) hF' V a2v c')
        (bRL (m := m) hF' V a2v c')
      CompactSpace L' → ConnectedSpace L' → PoincareMT.mC gL' →
      (∀ x y : L', gL'.edist x y ≤ 1) →
      (∀ x : L', ∀ y : M, G.edist (incl' x) y ≤ ENNReal.ofReal (β/Λ) → y ∈ V) →
      ∀ K' : L' → ℝ, Continuous K' → (∀ x, 0 ≤ K' x) →
      (∀ x (v w : TangentSpace (𝓡 m) x),
        -K' x ≤ gL'.abj.oH x v w) →
      (∫ x, max 0 (gL'.abj.aF x) ∂gL'.e6) ≤
        C₀*(1+∫ x, K' x ∂gL'.e6))
    (g : PoincareMT.RiemannianMetric n M)
    (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 n) x), -1 ≤ D.oH x v w)
    (f h : Fin k → M → ℝ)
    (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (f i))
    (hh : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ,ℝ) ∞ (h i))
    (U : Opens M) (p : M) {r : ℝ} (hr : 0 < r) (a9N : r ≤ 1/2) (jg : Λ*r ≤ 1)
    (hunit : ∀ x ∈ U, ∀ i,
      g.cV x (D.gradient (f i) x) ≤ 1 ∧
      g.cV x (D.gradient (h i) x) ≤ 1)
    (hpair : ∀ x ∈ U, ∀ i,
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1+2*δ)
    (mD : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (f i) x) (D.gradient (h j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (h j) x)| ≤ δ)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (D.gradient (f i) x) (D.gradient (f j) x) ≤ 0)
    (agQ : ∀ x ∈ U, ∀ i z,
      D.k8 (f i) x z z ≤ (H/r)*g.inner x z z ∧
      D.k8 (h i) x z z ≤ (H/r)*g.inner x z z),
    let F := fun x i => f i x
    let hF : ContMDiff (𝓡 n) 𝓘(ℝ,Fin k → ℝ) ∞ F := contMDiff_pi_space.mpr hf
    ∃ hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 n) 𝓘(ℝ,Fin k → ℝ) F x),
      ∀ c : Fin k → ℝ,
      (∀ x ∈ U, F x = c → x ∈ g.ball p (2*r)) →
      (∀ x ∈ U, F x = c → ∀ y : M,
        g.edist x y ≤ ENNReal.ofReal (η*r) → y ∈ U) →
      letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = m+k) :=
        ⟨by simpa only [hdim] using
        (finrank_euclideanSpace_fin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n)⟩
      letI := ajb (m := m) hF U hreg c
      letI := akU (m := m) hF U hreg c
      let L := afj F U c
      let gL : PoincareMT.RiemannianMetric m L := PoincareMT.RiemannianMetric.Induced.aOU g
        (abe F U c) (aF1 (m := m) hF U hreg c)
        (bRL (m := m) hF U hreg c)
      IsCompact (univ : Set L) ∧ PoincareMT.mC gL ∧
      Finite (ConnectedComponents L) ∧ Nat.card (ConnectedComponents L) ≤ N ∧
      (∀ x y : L, y ∈ connectedComponent x →
        gL.edist x y ≤ ENNReal.ofReal ((N:ℝ)*ρ*r)) ∧
      ∀ z : L,
        let C := Poincare.atD (EuclideanSpace ℝ (Fin m)) z
        let gC := gL.aFF z
        ∀ K : C → ℝ, Continuous K → (∀ x, 0 ≤ K x) →
        (∀ x (v w : TangentSpace (𝓡 m) x),
          -K x ≤ gC.abj.oH x v w) →
        (∫ x, max 0 (gC.abj.aF x) ∂gC.e6) ≤
          C₀*((Λ*r)^(m-2)+∫ x, K x ∂gC.e6) := by
  subst n
  exact PoincareMT.RiemannianMetric.swP
    hm hδ cQ hH hη hC₀
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology
theorem PoincareMT.sx0
    (m k : ℕ) (hm : 2 ≤ m) (δ H η B : ℝ)
    (hH : 0 ≤ H) (hη : 0 < η) (hB : 0 ≤ B)
    (hbound : ∀ A : a2u m k δ H, A.cj9 ≤ B)
    (M : Type) [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m+k))) M]
    [IsManifold (𝓡 (m+k)) ∞ M] [ConnectedSpace M] :
    let r := min 1 (η/2)
    let N : ℕ := ⌈RiemannianMetric.akE (m+k) 1 6 /
      RiemannianMetric.akE (m+k) 1 (r/4)⌉₊
    dxd (m+k) m k rfl M δ H η ((N:ℝ)*B) := by
  classical
  let r : ℝ := min 1 (η/2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos hη)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrη : r ≤ η/2 := min_le_right _ _
  let a := (r⁻¹)^2
  have ha : 1 ≤ a := by
    have hi : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr1
    dsimp only [a]
    nlinarith
  have hap : 0 < a := zero_lt_one.trans_le ha
  have yT : Real.sqrt a = r⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hr.le)
  have nOD : Real.sqrt a*r = 1 := by rw [yT, inv_mul_cancel₀ hr.ne']
  have sx1 : Real.sqrt a*(2*r) = 2 := by
    rw [mul_left_comm, nOD, mul_one]
  have sx2 : 2 ≤ Real.sqrt a*η := by
    rw [yT, inv_mul_eq_div]
    exact (le_div_iff₀ hr).mpr (by linarith)
  have dw9 : H/Real.sqrt a ≤ H := by
    rw [yT, div_inv_eq_mul]
    exact mul_le_of_le_one_right hH hr1
  dsimp only
  intro g D hc hsec f h hf hh U hunit hpair mD aJw agQ P hP hreg c
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hP U hreg c
  let := akU (m := m) hP U hreg c
  let L := afj P U c
  let incl := abe P U c
  let gL := g.aoz hP U hreg c
  dsimp only
  intro hcompact hconnected hcomplete hdiam adr K hK b4k cee
  let : CompactSpace L := hcompact
  let : ConnectedSpace L := hconnected
  have hlocal (p : L) :
      (∫ x in incl ⁻¹' g.ball (incl p) r,
        max 0 (gL.abj.aF x) ∂gL.e6) ≤
      B*(1+∫ x in incl ⁻¹' g.ball (incl p) (2*r), K x ∂gL.e6) := by
    obtain ⟨hcG, cX2, hfs, hhs, g6C, eHg, d2G, g6D, gkW,
        hPs, bKK, z4⟩ :=
      g.nNc D hc hsec f h hf hh U
        hunit hpair mD aJw agQ c hm ha hreg
    let G := PoincareMT.ac3 g a hap
    let DG := PoincareMT.asA g D a hap
    let fs := fun i x => Real.sqrt a*f i x
    let hs := fun i x => Real.sqrt a*h i x
    let Ps := fun x => Real.sqrt a • P x
    let vs := Real.sqrt a • c
    let := ajb (m := m) hPs U bKK vs
    let := akU (m := m) hPs U bKK vs
    let LS := afj Ps U vs
    let gS := G.aoz hPs U bKK vs
    obtain ⟨e, hinc, _, _, _, d2M, yJ⟩ := z4
    let Ks : LS → ℝ := fun y => a⁻¹*K (e.symm y)
    obtain ⟨hKs, sx3, sx4, hratio⟩ := yJ K hK b4k cee
    have sx5 : ∀ x ∈ U, ∀ i v,
        DG.k8 (fs i) x v v ≤ H*G.inner x v v ∧
        DG.k8 (hs i) x v v ≤ H*G.inner x v v := by
      intro x hx i v
      let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+k)) : M → Type _) :=
        ⟨G.toRiemannianMetric⟩
      have hv : 0 ≤ G.inner x v v := by
        change 0 ≤ inner ℝ v v
        exact real_inner_self_nonneg
      exact ⟨(gkW x hx i v).1.trans (mul_le_mul_of_nonneg_right dw9 hv),
        (gkW x hx i v).2.trans (mul_le_mul_of_nonneg_right dw9 hv)⟩
    let A : a2u m k δ H :=
      { carrier := M
        metric := G
        connection := DG
        complete := hcG
        a6h := cX2
        f := fs
        h := hs
        f_smooth := hfs
        h_smooth := hhs
        domain := U
        unit := g6C
        opposite := eHg
        cross := d2G
        tight := g6D
        k8_upper := sx5
        regular := bKK
        value := vs
        point := e p
        buffer := by
          intro y hy
          exact d2M η adr (e p) y
            (hy.trans (ENNReal.ofReal_le_ofReal sx2))
        error := Ks
        gkJ := hKs
        gkP := sx3
        gkO := sx4 }
    have g65 := hbound A
    change G.emF hPs U bKK vs Ks
      (abe Ps U vs (e p)) 1 2 ≤ B at g65
    rw [hinc] at g65
    have hl := hratio (incl p) r (2*r)
    rw [nOD, sx1] at hl
    have ht := hl.trans g65
    change
      (∫ x in incl ⁻¹' g.ball (incl p) r,
        max 0 (gL.abj.aF x) ∂gL.e6) /
      (1+∫ x in incl ⁻¹' g.ball (incl p) (2*r), K x ∂gL.e6) ≤ B at ht
    exact (div_le_iff₀ (by
      have hi : 0 ≤ ∫ x in incl ⁻¹' g.ball (incl p) (2*r), K x ∂gL.e6 :=
        integral_nonneg b4k
      linarith)).mp ht
  exact g.svK D hc (by omega) hsec
    hP U hreg c hcompact (inferInstance : Nonempty L) hdiam K hK b4k
    r B hr hr1 hB hlocal
theorem PoincareMT.sxr
    (m k : ℕ) (hm : 2 ≤ m) (δ H η : ℝ) (hH : 0 ≤ H) (hη : 0 < η)
    (hbound : ∃ B : ℝ, ∀ A : a2u m k δ H, A.cj9 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Type) [Qa M] [T3Space M]
      [Qe M] [Qg M]
      [Qc (Qb ℝ (Fin (m+k))) M]
      [Qf (𝓡 (m+k)) ∞ M] [Qh M],
      dxd (m+k) m k rfl M δ H η C := by
  classical
  obtain ⟨B, hbound⟩ := hbound
  let r : ℝ := min 1 (η/2)
  let N : ℕ := ⌈RiemannianMetric.akE (m+k) 1 6 /
    RiemannianMetric.akE (m+k) 1 (r/4)⌉₊
  let B₀ := max 0 B
  have hB₀ : 0 ≤ B₀ := le_max_left _ _
  let C₀ := (N:ℝ)*B₀
  have hC₀ : 0 ≤ C₀ := mul_nonneg (Nat.cast_nonneg _) hB₀
  refine ⟨C₀+1, by linarith, ?_⟩
  intro M _ _ _ _ _ _ _
  have hb := PoincareMT.sx0
    m k hm δ H η B₀ hH hη hB₀ (fun A => (hbound A).trans (le_max_right _ _)) M
  intro g D hc hsec f h hf hh U hunit hpair mD aJw agQ P hP hreg c
  let : Fact (Module.finrank ℝ (Qb ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hP U hreg c
  let := akU (m := m) hP U hreg c
  dsimp only
  intro hcompact hconnected hcomplete hdiam adr K hK b4k cee
  have ht := hb g D hc hsec f h hf hh U hunit hpair mD aJw agQ
    hreg c hcompact hconnected hcomplete hdiam adr K hK b4k cee
  let gL := g.aoz hP U hreg c
  have hi : 0 ≤ ∫ x, K x ∂gL.e6 := integral_nonneg b4k
  exact ht.trans (mul_le_mul_of_nonneg_right (by dsimp only [C₀, N, r]; linarith)
    (by change 0 ≤ 1+∫ x, K x ∂gL.e6; linarith))
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation
noncomputable section
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology
universe u
private theorem PoincareMT.RiemannianMetric.sxj
    {n : ℕ} {M : Type} [Qa M] [T3Space M]
    [Qe M] [Qg M] [PreconnectedSpace M]
    [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) (D : PoincareMT.aO g)
    (hc : PoincareMT.mC g)
    (hsec : ∀ x (v w : Qd (𝓡 n) x), -1 ≤ D.oH x v w)
    (δ : ℝ) (p : M) :
    ∃ A : a2u n 0 δ 0, A.cj9 =
      (∫ x in g.ball p 1, max 0 (D.aF x) ∂g.e6) /
      (1+g.e6.real (g.ball p 2)) := by
  classical
  let f : Fin 0 → M → ℝ := fun _ _ => 0
  let P : M → Fin 0 → ℝ := fun _ _ => 0
  let c : Fin 0 → ℝ := 0
  let U : Opens M := ⊤
  have hP : Qk (𝓡 n) 𝓘(ℝ,Fin 0 → ℝ) ∞ P := contMDiff_const
  have hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 n) 𝓘(ℝ,Fin 0 → ℝ) P x) := by
    intro x _ z
    refine ⟨0, ?_⟩
    change (_ : Fin 0 → ℝ) = _
    exact Subsingleton.elim _ _
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n+0) := ⟨by simp⟩
  let := ajb (m := n) hP U hreg c
  let := akU (m := n) hP U hreg c
  let L := afj P U c
  let incl := abe P U c
  let gL := g.aoz (m := n) (k := 0) hP U hreg c
  let e₀ : L ≃ M :=
    { toFun := incl
      invFun := fun x => ⟨⟨x, mem_univ x⟩, Subsingleton.elim _ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : L ≃ₘ⟮𝓡 n,𝓡 n⟯ M :=
    { e₀ with
      contMDiff_toFun := aF1 (m := n) hP U hreg c
      contMDiff_invFun := by
        intro x
        apply (dwY (m := n) hP c U hreg e₀.symm x).mpr
        exact contMDiffAt_id }
  have d7 : ∀ x (v w : Qd (𝓡 n) x),
      gL.inner x v w = g.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) :=
    fun _ _ _ => rfl
  have hscalar (x : L) : gL.abj.aF x = D.aF (incl x) :=
    gL.abj.av9 D isOpen_univ
      e.contMDiff.contMDiffOn (fun x _ => d7 x) (mem_univ x)
  have sxk : ∀ x (v w : Qd (𝓡 n) x),
      -(1:ℝ) ≤ gL.abj.oH x v w := by
    intro x v w
    rw [gL.nMO g e d7 gL.abj D]
    exact hsec _ _ _
  let A : a2u n 0 δ 0 :=
    { carrier := M
      metric := g
      connection := D
      complete := hc
      a6h := hsec
      f := f
      h := f
      f_smooth := fun i => Fin.elim0 i
      h_smooth := fun i => Fin.elim0 i
      domain := U
      unit := fun _ _ i => Fin.elim0 i
      opposite := fun _ _ i => Fin.elim0 i
      cross := fun _ _ i => Fin.elim0 i
      tight := fun _ _ i => Fin.elim0 i
      k8_upper := fun _ _ i => Fin.elim0 i
      regular := hreg
      value := c
      point := e.symm p
      buffer := fun y _ => mem_univ y
      error := fun _ => 1
      gkJ := continuous_const
      gkP := fun _ => zero_le_one
      gkO := sxk }
  refine ⟨A, ?_⟩
  have aeF (s : Set M) (v : M → ℝ) :
      (∫ x in incl ⁻¹' s, v (incl x) ∂gL.e6) =
        ∫ y in s, v y ∂g.e6 := by
    have ht := (gL.nMN g e d7).setIntegral_image_emb
      e.toHomeomorph.measurableEmbedding v (e ⁻¹' s)
    have himage : e '' (e ⁻¹' s) = s :=
      Set.image_preimage_eq s (show Surjective (e : L → M) from e.surjective)
    rw [himage] at ht
    exact ht.symm
  change
    (∫ x in incl ⁻¹' g.ball p 1, max 0 (gL.abj.aF x) ∂gL.e6) /
      (1+∫ x in incl ⁻¹' g.ball p 2, (1:ℝ) ∂gL.e6) = _
  simp_rw [hscalar]
  rw [aeF (g.ball p 1) (fun x => max 0 (D.aF x)),
    aeF (g.ball p 2) (fun _ => 1)]
  simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, mul_one]
theorem PoincareMT.sxl
    (n : ℕ) (hn : 2 ≤ n) (δ : ℝ)
    (hbound : ∃ B : ℝ, ∀ A : a2u n 0 δ 0, A.cj9 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qa M] [Qe M] [Qg M]
        [T3Space M] [Qc (Qb ℝ (Fin n)) M]
        [Qf (𝓡 n) ∞ M]
        (g : PoincareMT.RiemannianMetric n M) (D : PoincareMT.aO g),
        PoincareMT.mC g →
        (∀ (x : M) (v w : Qd (𝓡 n) x),
          -1 ≤ D.oH x v w) →
        ∀ p : M,
          (∫ x in g.ball p 1, D.aF x ∂g.e6) ≤ C := by
  classical
  obtain ⟨B, hbound⟩ := hbound
  let B₀ := max 0 B
  have hB₀ : 0 ≤ B₀ := le_max_left _ _
  let V := RiemannianMetric.akE n 1 2
  have hV : 0 < V :=
    RiemannianMetric.bl1 (by omega) (by norm_num) (by norm_num)
  let C := B₀*(1+V)+1
  have hC : 0 < C := by
    have hp : 0 ≤ B₀*(1+V) := mul_nonneg hB₀ (by linarith)
    dsimp only [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ g D hc hsec p
  apply g.kGy D hc hsec C ?_ p
  intro Q _ _ _ _ _ _ _ g D hc hsec p
  obtain ⟨A, hratio⟩ := g.sxj D hc hsec δ p
  have hb : A.cj9 ≤ B₀ := (hbound A).trans (le_max_right _ _)
  rw [hratio] at hb
  have hden : 0 < 1+g.e6.real (g.ball p 2) := by
    have hv : 0 ≤ g.e6.real (g.ball p 2) := ENNReal.toReal_nonneg
    linarith
  have hpos := (div_le_iff₀ hden).mp hb
  have hvol := g.gkG
    p (by omega) hc D hsec (by norm_num : (0:ℝ)<2)
  have hunit : (∫ x in g.ball p 1, max 0 (D.aF x) ∂g.e6) ≤
      B₀*(1+V) :=
    hpos.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hvol) hB₀)
  have hiR := g.cx5 hc D.ayr p 1
  have hiP := g.cx5 hc
    ((continuous_const (y := (0:ℝ))).max D.ayr) p 1
  exact ((integral_mono hiR hiP (fun _ => le_max_right _ _)).trans hunit).trans
    (le_add_of_nonneg_right zero_le_one)
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.RiemannianMetric
def d2A (m : ℕ) : ℝ :=
  max 40 (2 ^ (m + 1) * d2H (m + 1))
theorem jeM (m : ℕ) :
    0 < d2A m :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Topology MeasureTheory
open Poincare.GromovHausdorff
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
structure cX0 (n : ℕ) where
  carrier : Type
  [topology : Qa carrier]
  [measurable : Qe carrier]
  [borel : Qg carrier]
  [separation : T3Space carrier]
  [charts : Qc (Qb ℝ (Fin n)) carrier]
  [smooth : Qf (𝓡 n) ∞ carrier]
  [connected : PreconnectedSpace carrier]
  metric : RiemannianMetric n carrier
  connection : aO metric
  point : carrier
  complete : mC metric
  a6h : ∀ x (v w : Qd (𝓡 n) x),
    -1 ≤ connection.oH x v w
attribute [instance] cX0.topology cX0.measurable
  cX0.borel cX0.separation cX0.charts
  cX0.smooth cX0.connected
def cX0.eG7 {n : ℕ} (A : cX0 n) : ℝ :=
  ∫ x in A.metric.ball A.point 1, A.connection.aF x ∂A.metric.e6
section Counterexamples
variable {n : ℕ}
  (aKA : ¬ ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type u) [Qa M] [Qe M] [Qg M]
      [T3Space M] [Qc (Qb ℝ (Fin n)) M]
      [Qf (𝓡 n) ∞ M]
      (g : RiemannianMetric n M) (D : aO g),
      mC g →
      (∀ x (v w : Qd (𝓡 n) x), -1 ≤ D.oH x v w) →
      ∀ p : M, (∫ x in g.ball p 1, D.aF x ∂g.e6) ≤ C)
include aKA
theorem sr6 (C : ℝ) :
    ∃ A : cX0 n, C < A.eG7 := by
  classical
  by_contra hno
  have hbound (A : cX0 n) : A.eG7 ≤ C :=
    le_of_not_gt (fun h => hno ⟨A, h⟩)
  apply aKA
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro M _ _ _ _ _ _ g D hcomplete hsec p
  apply (g.kGy D hcomplete hsec C ?_ p).trans
    (le_max_left _ _)
  intro N _ _ _ _ _ _ _ gN DN jeu kGz q
  exact hbound
    { carrier := N
      metric := gN
      connection := DN
      point := q
      complete := jeu
      a6h := kGz }
theorem sr7 :
    ∃ A : ℕ → cX0 n,
      (∀ j : ℕ, (j : ℝ) < (A j).eG7) ∧
      Tendsto (fun j => (A j).eG7) atTop atTop := by
  choose A hA using fun j : ℕ =>
    sr6 aKA (j : ℝ)
  exact ⟨A, hA, tendsto_atTop_mono (fun j => (hA j).le) tendsto_natCast_atTop_atTop⟩
end Counterexamples
end PoincareMT
end
end
attribute [-instance] PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal
namespace PoincareMT.agK
open aO.Dirichlet
open Poincare.Analysis.Sobolev
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} {D : aO g} {Ω : Set Plane}
private theorem ul2
    (e : OpenPartialHomeomorph Plane Plane)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (χ : Plane → ℝ) (hχ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ e.target)
    (hflat : ∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0)
    {U : Set Plane} (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hUs : closure U ⊆ e.source) (hone : ∀ z ∈ U, χ (e z) = 1)
    (B : aOi.apg 2 univ)
    (hBA : EqOn B.a (as3 g e) U)
    (hBρ : EqOn B.c (g.zR e) U)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ U)
    (u : aeI D Ω) (f : Lp ℝ 2 g.e6) (f0 : Plane → ℝ)
    (hf0 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f0)
    (dAp : (f : Plane → ℝ) =ᵐ[g.e6] f0)
    (adR : ∀ v : aeI D Ω,
      ⟪u, v⟫_ℝ - ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ = ⟪f, toL2 D Ω v⟫_ℝ)
    (hu2 : Euclidean.ac4 2 2 (azX e (fun y => χ y * toL2 D Ω u y))
      (U ∩ {z : Plane | 0 < z 0})) :
    let w := fun z => ψ z * azX e (fun y => χ y * toL2 D Ω u y) z
    let Half := {z : Plane | 0 < z 0}
    Weak.aLR 2 w Half ∧ Euclidean.ac4 2 2 w Half ∧
      ∃ F : Plane → ℝ, Weak.awB 2 F Half ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Half →
          (∫ z in Half, ∑ i, ∑ j, B.a z i j * Euclidean.afg 2 j w Half z *
            fderiv ℝ φ z (EuclideanSpace.single i 1)) = ∫ z in Half, F z * φ z := by
  let F := azX e (fun y => χ y * toL2 D Ω u y)
  let G := azX e (fun y => χ y * f0 y)
  let Half : Set Plane := {z | 0 < z 0}
  have hH : IsOpen Half := aPG.ayw
  have hUH : IsOpen (U ∩ Half) := hU.inter hH
  have h7y : IsCompact (closure (U ∩ Half)) :=
    hUc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  obtain ⟨hu0, p, hp, hw, _, _, heq⟩ := Boundary.kTt
    e he hei χ hχ hc hs hflat hU hUc hUs hone u f adR
  have aOl (j : Fin 2) : Euclidean.afg 2 j F (U ∩ Half)
      =ᵐ[volume.restrict (U ∩ Half)] p j := by
    exact Weak.aaK.ae_eq hUH
      (Euclidean.aMo hu2.aDZ j)
      ((hw j).restrict hUH inter_subset_right)
      ((Euclidean.aXW hu2.aDZ j).locallyIntegrable (by norm_num))
      (((hp j).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).locallyIntegrable
        (by norm_num))
  have hGs : ContDiff ℝ ∞ G := eo5 e he (hχ.mul hf0)
    hc.mul_right (tsupport_mul_subset_left.trans hs)
  have hGc : HasCompactSupport G := dN8 e
    hc.mul_right (tsupport_mul_subset_left.trans hs)
  have hG : Euclidean.ac4 1 2 G (U ∩ Half) :=
    (Euclidean.enY isOpen_univ hGs hGc (subset_univ _)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) 1).mono_set (by norm_num) hUH (subset_univ _)
  let source : Plane → ℝ := fun z => B.c z * G z
  have hsource : Euclidean.ac4 1 2 source (U ∩ Half) :=
    b9A.hE8 1 hUH h7y hG B.d3A
  have jU := (ae_restrict_iff' hUc.measurableSet).mp
    (g.e9T e he hei hUc hUs dAp)
  have hB : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U ∩ Half →
      (∫ z in U ∩ Half, ∑ i, ∑ j, B.a z i j *
        Euclidean.afg 2 j F (U ∩ Half) z *
          fderiv ℝ φ z (EuclideanSpace.single i 1)) = ∫ z in U ∩ Half, source z * φ z := by
    intro φ hφ hφc hφs
    calc
      _ = ∫ z in U ∩ Half, ∑ i, ∑ j, as3 g e z i j * p j z *
          fderiv ℝ φ z (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hUH.measurableSet, eventually_all.mpr aOl]
          with z hz hpz
        simp only [hBA hz.1, hpz]
      _ = _ := heq φ hφ hφc hφs
      _ = ∫ z in U ∩ Half, source z * φ z := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hUH.measurableSet, ae_restrict_of_ae jU]
          with z hz hzf
        simp only [source, hBρ hz.1, G,
          b9z e _ (hUs (subset_closure hz.1)), hone z hz.1, one_mul,
          hzf (subset_closure hz.1)]
  have hloc := b9A.k8x 1 hH hU B.a B.bxB
    hu2 hsource hψ hψc hψs hB
  exact ⟨aPG.fGP hH hu0 hψ hψc,
    b9A.cfe 2 hH hU hu2 hψ hψc hψs,
    _, hloc.1.aDZ, hloc.2⟩
theorem oxa (D : aO g)
    (S : Poincare.Manifold.auB 2 Ω) (x : closure Ω) :
    ∃ (e : Qn Plane Plane) (χ : Plane → ℝ) (V : Set Plane),
      (x : Plane) ∈ e.target ∧ e.symm x ∈ V ∧ IsOpen V ∧
      Qi (closure V) ∧ closure V ⊆ e.source ∧
      Qp (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Qp (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ e.target ∧ (∀ z ∈ V, χ (e z) = 1) ∧
      (∀ z ∈ e.source, e z ∈ Ω ↔ 0 < z 0) ∧
      ∀ (u : aeI D Ω) (f : Lp ℝ 2 g.e6) (f0 : Plane → ℝ),
        Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ f0 → (f : Plane → ℝ) =ᵐ[g.e6] f0 →
        (∀ v : aeI D Ω,
          ⟪u, v⟫_ℝ - ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ = ⟪f, toL2 D Ω v⟫_ℝ) →
        Euclidean.ac4 3 2 (azX e (fun y => χ y * toL2 D Ω u y))
          (V ∩ {z : Plane | 0 < z 0}) := by
  obtain ⟨e, χ, W, hx, hxW, hW, hWc, hWs, he, hei, hχ, hc, hs, hone, hflat, hreg⟩ :=
    Boundary.kTu D S x
  obtain ⟨U, hU, hxU, hUW, hUc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) hW (singleton_subset_iff.mpr hxW)
  have eKn : U ⊆ W := subset_closure.trans hUW
  have hUs : closure U ⊆ e.source := hUW.trans (subset_closure.trans hWs)
  obtain ⟨B, hBA, hBρ⟩ := Boundary.kTw (g := g) e he hei hUc hUs
  obtain ⟨T, hT, hxT, hTU, hTc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := e.symm x)) hU hxU
  obtain ⟨ψ, hψ, hψc, _, bbH, hψs⟩ :=
    aOi.apg.bzR hTc hU hTU
  refine ⟨e, χ, T, hx, hxT (mem_singleton _), hT, hTc,
    hTU.trans (subset_closure.trans hUs), he, hei, hχ, hc, hs,
    fun z hz => hone z (eKn (hTU (subset_closure hz))), hflat, ?_⟩
  intro u f f0 hf0 dAp adR
  have hH : IsOpen {z : Plane | 0 < z 0} := aPG.ayw
  have hu2 := (hreg u f adR).mono_set (by norm_num) (hU.inter hH)
    (inter_subset_inter_left _ eKn)
  obtain ⟨hu0, ul3, F, hF, heq⟩ := ul2
    e he hei χ hχ hc hs hflat hU hUc hUs (fun z hz => hone z (eKn hz))
    B (hBA.mono subset_closure) (hBρ.mono subset_closure) hψ hψc hψs
    u f f0 hf0 dAp adR hu2
  have hu3 := aPG.ul4 B hT hTc hu0 ul3 hF heq
  apply (Euclidean.bu0 (by norm_num) (hT.inter hH) _).mp hu3
  filter_upwards [ae_restrict_mem (hT.inter hH).measurableSet] with z hz
  simp only [bbH z (subset_closure hz.1), one_mul]
theorem uiz (D : aO g) :
    ∃ u : aeI D aaP,
      (∀ v : aeI D aaP,
        aIA D aaP u v = cQv D aaP
          bcb bqx
          bs5 v) ∧
      ∀ x : closure aaP,
        ∃ (e : Qn Plane Plane) (χ : Plane → ℝ) (V : Set Plane),
          (x : Plane) ∈ e.target ∧ e.symm x ∈ V ∧ IsOpen V ∧
          Qi (closure V) ∧ closure V ⊆ e.source ∧
          Qp (𝓡 2) (𝓡 2) ∞ e e.source ∧
          Qp (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
          Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
          tsupport χ ⊆ e.target ∧ (∀ z ∈ V, χ (e z) = 1) ∧
          (∀ z ∈ e.source, e z ∈ aaP ↔ 0 < z 0) ∧
          Euclidean.ac4 3 2 (azX e
            (fun y => χ y * toL2 D aaP u y)) (V ∩ {z : Plane | 0 < z 0}) := by
  obtain ⟨u, hu, -⟩ := ul5 D
  let ell := cQv D aaP bcb
    bqx bs5
  have ayH (v : aeI D aaP) : aIA D aaP u v = ell v := by
    induction v using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq ((aIA D aaP) u).continuous ell.continuous
    | ih φ =>
      change aIA D aaP u φ = cQv D aaP
        bcb bqx
        bs5 φ
      rw [k8r]
      exact eq_neg_of_add_eq_zero_left (hu φ)
  refine ⟨u, ayH, ?_⟩
  intro x
  let S := Classical.choice owq
  obtain ⟨e, χ, V, hx, hxV, hV, hVc, hVs, he, hei, hχ, hc, hs, hone, hflat, hreg⟩ :=
    oxa D S x
  refine ⟨e, χ, V, hx, hxV, hV, hVc, hVs, he, hei, hχ, hc, hs, hone, hflat, ?_⟩
  apply hreg u (d6u D bcb
      bqx bs5)
    (D.laplacian bcb)
    (D.bBM bqx)
  · exact ((D.bir bqx).memLp_of_hasCompactSupport
      (D.cGg bs5)).coeFn_toLp
  · exact ayH
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
def fet (H : Plane → ℝ) (x : Plane) : Plane →L[ℝ] Plane :=
  (fderiv ℝ H x).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (bqy D H x).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)
theorem ujf (H : Plane → ℝ) (x : Plane) :
    g.inner x (D.gradient H x) (D.gradient H x) =
      fderiv ℝ H x (EuclideanSpace.basisFun (Fin 2) ℝ 0) * WithLp.ofLp (D.gradient H x) 0 +
        fderiv ℝ H x (EuclideanSpace.basisFun (Fin 2) ℝ 1) *
          WithLp.ofLp (D.gradient H x) 1 := by
  have heq : mvfderiv (𝓡 2) H x (D.gradient H x) =
      fderiv ℝ H x (D.gradient H x) := by
    simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    rfl
  rw [D.aha, heq]
  exact q6.d3K (fderiv ℝ H x) (D.gradient H x)
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology unitInterval
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ujD {H : Plane → ℝ}
    (hHs : Qp (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0) :
    ContDiffOn ℝ ∞ (bqy D H) aaP ∧
      ∀ x ∈ aaP, ∀ v w : Plane,
        fderiv ℝ (bqy D H) x v w =
          fderiv ℝ (bqy D H) x w v := by
  have hlocal (x : Plane) (hx : x ∈ aaP) :
      ∃ V : Plane → ℝ, ContDiff ℝ ∞ V ∧
        fderiv ℝ V =ᶠ[𝓝 x] bqy D H := by
    obtain ⟨r, V, hr, -, hV, hdV⟩ := juZ D hHs ab7 hx
    refine ⟨V, hV, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact (hdV y hy).fderiv
  constructor
  · intro x hx
    obtain ⟨V, hV, heq⟩ := hlocal x hx
    exact (((hV.fderiv_right (m := ∞) (by simp)).contDiffAt).congr_of_eventuallyEq
      heq.symm).contDiffWithinAt
  · intro x hx v w
    obtain ⟨V, hV, heq⟩ := hlocal x hx
    rw [← heq.fderiv_eq]
    exact (hV.contDiffAt.isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top)).eq v w
def bvw (r t : ℝ) : Plane :=
  (r * Real.cos (2 * Real.pi * t)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    (r * Real.sin (2 * Real.pi * t)) • EuclideanSpace.basisFun (Fin 2) ℝ 1
theorem csN (r t : ℝ) : ‖bvw r t‖ = |r| := by
  have hsq : ‖bvw r t‖ ^ 2 = r ^ 2 := by
    have heq : ‖bvw r t‖ ^ 2 =
        (r * Real.cos (2 * Real.pi * t)) ^ 2 + (r * Real.sin (2 * Real.pi * t)) ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, bvw]
    rw [heq, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by simpa only [sq_abs] using hsq)
def guf (r : ℝ) :
    Path (r • EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (r • EuclideanSpace.basisFun (Fin 2) ℝ 0) where
  toFun t := bvw r t
  continuous_toFun := by unfold bvw; fun_prop
  source' := by simp [bvw]
  target' := by simp [bvw]
private def owx (r s : ℝ) :
    (guf r : C(I, Plane)).Homotopy (guf s) where
  toFun z := bvw ((AffineMap.lineMap r s) (z.1 : ℝ)) z.2
  continuous_toFun := by unfold bvw; fun_prop
  map_zero_left := by intro t; simp [guf]
  map_one_left := by intro t; simp [guf]
def bmD (H : Plane → ℝ) (r : ℝ) : ℝ :=
  curveIntegral (bqy D H) (guf r)
theorem k78 {H : Plane → ℝ}
    (hHs : Qp (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    {r s : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2) (hs : s ∈ Ioo (1 : ℝ) 2) :
    bmD D H r = bmD D H s := by
  obtain ⟨hωs, hclosed⟩ := ujD D hHs ab7
  let φ := owx r s
  have hrange : range φ ⊆ aaP := by
    rintro y ⟨⟨a, b⟩, rfl⟩
    have hrad := (convex_Ioo (1 : ℝ) 2).lineMap_mem hr hs a.property
    change 1 < ‖bvw ((AffineMap.lineMap r s) (a : ℝ)) b‖ ∧
      ‖bvw ((AffineMap.lineMap r s) (a : ℝ)) b‖ < 2
    rw [csN, abs_of_pos (lt_trans zero_lt_one hrad.1)]
    exact hrad
  have hhom := φ.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt
    (t := range φ) («ω» := bqy D H)
    (dω := fderiv ℝ (bqy D H))
    (fun a _ b _ => mem_range_self (a, b))
    (fun x hx => ((hωs.contDiffAt (a5t.mem_nhds (hrange hx))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) ?_ ?_ ?_
  · have hext : ((φ.evalAt 1).extend : ℝ → Plane) = ((φ.evalAt 0).extend : ℝ → Plane) := by
      change IccExtend zero_le_one (φ.evalAt 1) = IccExtend zero_le_one (φ.evalAt 0)
      congr 1
      funext t
      change bvw ((AffineMap.lineMap r s) (t : ℝ)) 1 =
        bvw ((AffineMap.lineMap r s) (t : ℝ)) 0
      simp [bvw]
    have kH : curveIntegral (bqy D H) (φ.evalAt 1) =
        curveIntegral (bqy D H) (φ.evalAt 0) := by
      simp only [curveIntegral_def, curveIntegralFun_def, hext]
    change bmD D H r + _ = bmD D H s + _ at hhom
    rw [kH] at hhom
    exact add_right_cancel hhom
  · rw [(isCompact_range φ.continuous).isClosed.closure_eq]
    exact hωs.continuousOn.mono hrange
  · intro x hx v _ w _
    exact hclosed x (hrange hx) v w
  · have heq : EqOn (fun z : ℝ × ℝ => IccExtend zero_le_one (φ.extend z.1) z.2)
        (fun z => bvw ((AffineMap.lineMap r s) z.1) z.2) (Icc 0 1) := by
      rw [Icc_prod_eq]
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      lift a to I using ha
      lift b to I using hb
      simp [φ, owx]
      rfl
    exact .congr (by unfold bvw; fun_prop) heq
end PoincareMT.agK
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem owW :
    aaP =ᵐ[volume] {p : Plane | 0 ≤ a2T p} := by
  have aag (r : ℝ) : ∀ᵐ p : Plane ∂volume, p ∉ Metric.sphere (0 : Plane) r := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using Measure.addHaar_sphere volume (0 : Plane) r
  filter_upwards [aag 1, aag 2] with p hp1 hp2
  apply propext
  change (1 < ‖p‖ ∧ ‖p‖ < 2) ↔ 0 ≤ a2T p
  rw [dPU]
  have h1 : ‖p‖ ≠ 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hp1
  have h2 : ‖p‖ ≠ 2 := by simpa only [Metric.mem_sphere, dist_zero_right] using hp2
  exact ⟨fun hp => ⟨hp.1.le, hp.2.le⟩,
    fun hp => ⟨lt_of_le_of_ne hp.1 h1.symm, lt_of_le_of_ne hp.2 h2⟩⟩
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
theorem p5f
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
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
    (f : G.f9.carrier → L.f9.carrier) (hf : Continuous f)
    (hconv : letI := (L.m4.w9 0).toMetricSpace
      ∀ Q : Set G.f9.carrier, IsCompact Q →
        TendstoUniformlyOn (fun k x ↦ ((L.embedding (σ k)).inverse
          (0, ((G.embedding (σ k)).toFun (0, x)).2)).2) f atTop Q)
    (qG : G.f9.carrier) (qL : L.f9.carrier) :
    ax4 (G.dF5 L f qG qL)
      (fun k ↦ G.bwu L qG qL (σ k)) := by
  let := (G.m4.w9 0).toMetricSpace
  let := (L.m4.w9 0).toMetricSpace
  intro Q hQ hQΩ m
  obtain ⟨K, hK, hQK, hKΩ⟩ := exists_compact_between hQ
    (G.j0b L f hf qG qL) hQΩ
  have hKc : K ⊆ (extChartAt (𝓡 n) qG).target := fun _ hx ↦ (hKΩ hx).1
  have bn3 := hK.image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (n := ∞) qG).continuousOn.mono hKc)
  obtain ⟨r₀, yD3⟩ := bn3.isBounded.subset_ball G.m4.base
  let r := max r₀ 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKr : (extChartAt (𝓡 n) qG).symm '' K ⊆ Metric.ball G.m4.base r :=
    yD3.trans (Metric.ball_subset_ball (le_max_left _ _))
  have iCE : MapsTo (extChartAt (𝓡 n) qG).symm K (G.m4.awj 0 r) := by
    intro y hy
    change (extChartAt (𝓡 n) qG).symm y ∈
      (G.m4.w9 0).ball G.m4.base r
    rw [← (G.m4.w9 0).toMetricSpace_ball]
    exact hKr (mem_image_of_mem _ hy)
  obtain ⟨T, hT, hTc, htarget⟩ := G.mdk L f hf hconv
    qG qL hK hKΩ
  obtain ⟨U, hU, hKU, hUc⟩ := exists_compact_between hK
    (isOpen_extChartAt_target (I := 𝓡 n) qG) hKc
  obtain ⟨V, hV, hTV, hVc⟩ := exists_compact_between hT
    (isOpen_extChartAt_target (I := 𝓡 n) qL) hTc
  have hA : ∀ᶠ k in atTop,
      ContDiffOn ℝ ∞ (G.bX5 qG (σ k) 0) (interior U) := by
    filter_upwards [hσ.tendsto_atTop.eventually
      (G.p5g qG 0 aBC U hU hUc)]
      with k hk y hy
    exact (hk y (interior_subset hy)).contDiffWithinAt
  have hB : ∀ᶠ k in atTop,
      ContDiffOn ℝ ∞ (L.bX5 qL (σ k) 0) (interior V) := by
    filter_upwards [hσ.tendsto_atTop.eventually
      (L.p5g qL 0 aET V hV hVc)]
      with k hk y hy
    exact (hk y (interior_subset hy)).contDiffWithinAt
  have hAb : ax4 (interior U)
      (fun k ↦ G.bX5 qG (σ k) 0) := by
    intro R hR hRU l
    obtain ⟨D, hD⟩ := G.p5h
      qG 0 aBC R hR (hRU.trans (interior_subset.trans hUc)) l
    exact ⟨D, hσ.tendsto_atTop.eventually hD⟩
  have hBb : ax4 (interior V)
      (fun k ↦ L.bX5 qL (σ k) 0) := by
    intro R hR hRV l
    obtain ⟨D, hD⟩ := L.p5h
      qL 0 aET R hR (hRV.trans (interior_subset.trans hVc)) l
    exact ⟨D, hσ.tendsto_atTop.eventually hD⟩
  obtain ⟨α, hα, bK8⟩ := G.p5i
    qG 0 aBC K hK hKc
  obtain ⟨β, hβ, bp7⟩ := L.p5i
    qL 0 aET T hT hTc
  obtain ⟨j, hj⟩ := L.aoZ
    ((L.m4.w9 0).aLd aHw
      L.m4.base (4 * r))
  have bkK : ∀ᶠ k in atTop,
      ContDiffOn ℝ ∞ (G.bwu L qG qL (σ k)) (interior K) ∧
      ∀ y ∈ interior K, ∀ v w,
        L.bX5 qL (σ k) 0 (G.bwu L qG qL (σ k) y)
          (fderiv ℝ (G.bwu L qG qL (σ k)) y v)
          (fderiv ℝ (G.bwu L qG qL (σ k)) y w) =
        G.bX5 qG (σ k) 0 y v w := by
    filter_upwards [hσ.tendsto_atTop.eventually (eyI C F H G L
        aBC aET azO aHw hsource hr),
      hσ.tendsto_atTop.eventually (eventually_ge_atTop j), htarget]
      with k hk hjk hkt
    apply G.yD4 L qG qL (σ k) aET (d7 _)
      isOpen_interior (interior_subset.trans hKc)
    intro y hy
    have hyr := iCE (interior_subset hy)
    exact ⟨hk.2.1 _ hyr,
      L.auQ hjk (hj (subset_closure (hk.1 hyr))),
      hkt.2 y (interior_subset hy), hk.2.2 _ hyr⟩
  obtain ⟨D, hD⟩ := aF4.yD5
    isOpen_interior isOpen_interior hK hT hKU hTV hA hB hAb hBb
    (fun k x _ v w ↦ ((F (G.subsequence (σ k))).w9 0).symm _ _ _)
    (fun k x _ v w ↦ ((H (L.subsequence (σ k))).w9 0).symm _ _ _)
    ⟨α, hα, hσ.tendsto_atTop.eventually bK8⟩
    ⟨β, hβ, hσ.tendsto_atTop.eventually bp7⟩
    (bkK.mono fun _ hk ↦ hk.1)
    (htarget.mono fun _ hk _ hx ↦ hk.1 (interior_subset hx))
    (bkK.mono fun _ hk ↦ hk.2) m
  exact ⟨D, hD.mono fun _ hk x hx ↦ hk x (hQK hx)⟩
end PoincareMT.adL
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
variable {n : ℕ} {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz n M} {S : afq K}
  (G : ahf S)
theorem evg
    {t r C : ℝ} (ht : t < 0) (p : G.limit.carrier.carrier) (hr : 0 < r) (hC : 1 < C) :
    ∀ᶠ k in atTop,
      ((S.rescaling (G.subsequence k)).flow.metric t).ball ((G.embedding k).toFun (t, p)).2 r ⊆
        (fun x ↦ ((G.embedding k).toFun (t, x)).2) '' (G.limit.flow.metric t).ball p (C * r) := by
  let g := G.limit.flow.metric t
  let R := C * r + 1
  have hCp : 0 < C := zero_lt_one.trans hC
  have hR : 0 < R := by dsimp [R]; positivity
  have hcompact : Qi (closure (g.ball p R)) :=
    g.aLd (G.limit.complete t ht) p R
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  filter_upwards [G.dF3 hcompact ht hC,
    bq5 ht, eventually_ge_atTop j] with k hk hkt hjk
  let h := (S.rescaling (G.subsequence k)).flow.metric t
  let e := (G.embedding k).baT (G.ae9 k) hkt
  have hsource : closure (g.ball p R) ⊆ e.source := hj.trans (G.auQ hjk)
  have hei : ∀ y ∈ e.target, Qr (𝓡 n) (𝓡 n) ∞ e.symm y := by
    rintro _ ⟨x, hx, rfl⟩
    exact (G.embedding k).cBx (G.ae9 k) hkt hx
  have hbound := g.cGW h e
    ((G.embedding k).p4Y (G.ae9 k) hkt)
    hsource (fun x hx v ↦ (hk x hx v).2)
  exact g.dcr h e p hR hCp
    (by dsimp [R]; linarith) hcompact hsource
    (fun y hy ↦ (hei y hy).of_le (by simp)) hbound
theorem gKX
    {t r C : ℝ} (ht : t < 0) (p : G.limit.carrier.carrier) (hr : 0 < r) (hC : 1 < C) :
    ∀ᶠ k in atTop,
      ((S.rescaling (G.subsequence k)).flow.metric t).e6
          (((S.rescaling (G.subsequence k)).flow.metric t).ball ((G.embedding k).toFun (t, p)).2 r) ≤
        ENNReal.ofReal C ^ n * (G.limit.flow.metric t).e6 ((G.limit.flow.metric t).ball p (C * r)) ∧
      (G.limit.flow.metric t).e6 ((G.limit.flow.metric t).ball p (r / C)) ≤
        ENNReal.ofReal C ^ n * ((S.rescaling (G.subsequence k)).flow.metric t).e6
          (((S.rescaling (G.subsequence k)).flow.metric t).ball ((G.embedding k).toFun (t, p)).2 r) := by
  let g := G.limit.flow.metric t
  let : EMetricSpace G.limit.carrier.carrier := G.limit.carrier.bck g
  let R := C * r + 1
  let V := g.ball p R
  have hCp : 0 < C := zero_lt_one.trans hC
  have hcompact : Qi (closure V) :=
    g.aLd (G.limit.complete t ht) p R
  have hball (s : ℝ) : IsOpen (g.ball p s) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hV : IsOpen V := hball R
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  filter_upwards [G.dF3 hcompact ht hC,
    G.evg ht p hr hC,
    bq5 ht, eventually_ge_atTop j] with k hk hcover hkt hjk
  let h := (S.rescaling (G.subsequence k)).flow.metric t
  let e := (G.embedding k).baT (G.ae9 k) hkt
  have hVe : V ⊆ e.source := subset_closure.trans (hj.trans (G.auQ hjk))
  have he : ∀ x ∈ e.source, Qr (𝓡 n) (𝓡 n) ∞ e x :=
    fun x hx ↦ (G.embedding k).dF2 (G.ae9 k) hkt hx
  have hei : ∀ y ∈ e.target, Qr (𝓡 n) (𝓡 n) ∞ e.symm y := by
    rintro _ ⟨x, hx, rfl⟩
    exact (G.embedding k).cBx (G.ae9 k) hkt hx
  have hf : ∀ x ∈ V, ∀ v : Qd (𝓡 n) x,
      h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ C * g.cV x v :=
    fun x hx v ↦ (hk x (subset_closure hx) v).1
  have hb : ∀ x ∈ V, ∀ v : Qd (𝓡 n) x,
      g.cV x v ≤ C * h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) :=
    fun x hx v ↦ (hk x (subset_closure hx) v).2
  have abo : g.ball p (C * r) ⊆ V := fun x hx ↦
    hx.trans_le (ENNReal.ofReal_le_ofReal (by dsimp [R]; linarith))
  have cQ : g.ball p (r / C) ⊆ V := by
    intro x hx
    apply hx.trans_le (ENNReal.ofReal_le_ofReal ?_)
    have hdiv : r / C ≤ r := div_le_self hr.le hC.le
    have hmul : r ≤ C * r := by nlinarith
    dsimp [R]
    linarith
  constructor
  · apply (measure_mono hcover).trans
    exact g.ckW h e hV hVe
      (fun x hx ↦ (he x hx).of_le (by simp) |>.contMDiffWithinAt) hCp hf
      (hball (C * r)).measurableSet abo
  · have himage : IsOpen (e '' g.ball p (r / C)) :=
      e.isOpen_image_of_subset_source (hball (r / C)) (cQ.trans hVe)
    have hinv := g.cGW h e
      ((G.embedding k).p4Y (G.ae9 k) hkt) hVe hb
    have hvol := h.ckW g e.symm
      (e.isOpen_image_of_subset_source hV hVe)
      (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hVe hx))
      (fun y hy ↦ (hei y hy).of_le (by simp) |>.contMDiffWithinAt) hCp hinv
      himage.measurableSet (image_mono cQ)
    have wL : e.symm '' (e '' g.ball p (r / C)) = g.ball p (r / C) := by
      rw [image_image]
      exact Set.EqOn.image_eq_self (fun x hx ↦ e.left_inv (hVe (cQ hx)))
    rw [wL] at hvol
    apply hvol.trans (mul_le_mul' le_rfl (measure_mono ?_))
    have hi := g.evj h e p hCp
      (cQ.trans hVe) (fun x hx ↦ (he x hx).of_le (by simp))
      (fun x hx ↦ hf x (cQ hx))
    change e '' g.ball p (r / C) ⊆ h.ball (e p) r
    simpa only [mul_div_cancel₀ _ hCp.ne'] using hi
theorem p4D
    {t r : ℝ} (ht : t < 0) (p : G.limit.carrier.carrier) (hr : 0 < r) :
    Tendsto (fun k ↦ m7 ((S.rescaling (G.subsequence k)).flow.metric t)
      (((S.rescaling (G.subsequence k)).flow.metric t).ball ((G.embedding k).toFun (t, p)).2 r))
      atTop (𝓝 (m7 (G.limit.flow.metric t)
        ((G.limit.flow.metric t).ball p r))) := by
  simp_rw [auP]
  apply Poincare.jK7 (r := r)
    (V := fun ρ ↦ (G.limit.flow.metric t).e6 ((G.limit.flow.metric t).ball p ρ)) n
  · exact (G.limit.flow.metric t).jZ4
      (G.limit.complete t ht) p hr
  · intro C hC
    exact (G.gKX ht p hr hC).mono (fun _ h ↦ h.1)
  · intro C hC
    exact (G.gKX ht p hr hC).mono (fun _ h ↦ h.2)
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz n M} {S : afq K}
theorem yA9
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : EuclideanSpace ℝ (Fin n)} {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
    let u := fun k y => G.aA5 (σ k) (e y) τ
    let v := fun y => l (e y, τ)
    Tendsto (fun k => ∫ x in Metric.ball a (r / 2),
      |((S.rescaling (G.subsequence (σ k))).flow.metric (-τ)).zR
          (G.aBJ (σ k) q) x *
          fderiv ℝ φ x
            ((((S.rescaling (G.subsequence (σ k))).flow.metric (-τ)).c7
              (G.aBJ (σ k) q) x).inverse (fderiv ℝ (u k) x)) -
        (G.limit.flow.metric (-τ)).zR e x *
          fderiv ℝ φ x (((G.limit.flow.metric (-τ)).c7 e x).inverse
            (fderiv ℝ v x))|) atTop (𝓝 0) := by
  dsimp only
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let u := fun k y => G.aA5 (σ k) (e y) τ
  let v := fun y => l (e y, τ)
  let A := fun k x => aO.Dirichlet.as3
    ((S.rescaling (G.subsequence (σ k))).flow.metric (-τ))
    (G.aBJ (σ k) q) x
  let B := fun x => aO.Dirichlet.as3
    (G.limit.flow.metric (-τ)) e x
  have cQ : Metric.closedBall a r ⊆ e.source :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans lC
  have hUO : Metric.ball a (r / 2) ⊆ Metric.ball a r := Metric.ball_subset_ball (by linarith)
  have hUC : Metric.ball a (r / 2) ⊆ Metric.closedBall a r := hUO.trans Metric.ball_subset_closedBall
  obtain ⟨L, C₀, hC₀, z4⟩ :=
    G.iCl P q hr hτ lC
  have hu : ∀ᶠ k in atTop, LipschitzOnWith L (u k) (Metric.ball a r) :=
    (hσ.tendsto_atTop.eventually z4).mono fun k hk => hk.1
  have hv : LipschitzOnWith L v (Metric.ball a r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    apply le_of_tendsto ((hlim.tendsto_at (show (e x, τ) ∈ univ ×ˢ Ioi (0 : ℝ)
      from ⟨mem_univ _, hτ⟩)).dist
      (hlim.tendsto_at (show (e y, τ) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ _, hτ⟩)))
    filter_upwards [hu] with k hk
    exact hk.dist_le_mul x hx y hy
  obtain ⟨C, hC, hcoeff⟩ := G.jZX
    q (isCompact_closedBall a r) cQ hτ
  have hconv :=
    (G.iCm
      q (isCompact_closedBall a r) cQ hτ).seq_tendstoUniformlyOn σ hσ.tendsto_atTop
  have hpoint (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.closedBall a r)
      (i j : Fin n) : Tendsto (fun k => A k x i j) atTop (𝓝 (B x i j)) :=
    ((continuous_apply j).tendsto _).comp
      (((continuous_apply i).tendsto _).comp (hconv.tendsto_at hx))
  have hA : ∀ᶠ k in atTop, ∀ i j, AEStronglyMeasurable (fun x => A k x i j)
      (volume.restrict (Metric.ball a (r / 2))) := by
    filter_upwards [hσ.tendsto_atTop.eventually z4] with k hk i j
    obtain ⟨he, hei⟩ := G.drm (σ k) q
    exact ((aO.Dirichlet.b4z
      (G.aBJ (σ k) q) he hei i j).continuousOn.mono
        (hUC.trans hk.2.1)).aestronglyMeasurable measurableSet_ball
  have hB (i j : Fin n) : AEStronglyMeasurable (fun x => B x i j)
      (volume.restrict (Metric.ball a (r / 2))) :=
    ((aO.Dirichlet.b4z e
      contMDiffOn_chart_symm contMDiffOn_chart i j).continuousOn.mono
        (hUC.trans cQ)).aestronglyMeasurable measurableSet_ball
  have hAb : ∀ᶠ k in atTop, ∀ i j, ∀ᵐ x ∂volume.restrict (Metric.ball a (r / 2)),
      |A k x i j| ≤ C := by
    filter_upwards [hσ.tendsto_atTop.eventually hcoeff] with k hk i j
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (hk x (hUC hx)).2 i j
  have hBb (i j : Fin n) : ∀ᵐ x ∂volume.restrict (Metric.ball a (r / 2)),
      |B x i j| ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    apply le_of_tendsto (hpoint x (hUC hx) i j).abs
    filter_upwards [hσ.tendsto_atTop.eventually hcoeff] with k hk
    exact (hk x (hUC hx)).2 i j
  have a0q (i j : Fin n) : ∀ᵐ x ∂volume.restrict (Metric.ball a (r / 2)),
      Tendsto (fun k => A k x i j) atTop (𝓝 (B x i j)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hpoint x (hUC hx) i j
  obtain ⟨D, hD⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by simp)).continuousOn
  have hχ (i : Fin n) : AEStronglyMeasurable
      (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1))
      (volume.restrict (Metric.ball a (r / 2))) :=
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.aestronglyMeasurable
  have hχb (i : Fin n) : ∀ᵐ x ∂volume.restrict (Metric.ball a (r / 2)),
      |fderiv ℝ φ x (EuclideanSpace.single i 1)| ≤ D := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    calc
      _ ≤ ‖fderiv ℝ φ x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
        (fderiv ℝ φ x).le_opNorm _
      _ = ‖fderiv ℝ φ x‖ := by simp
      _ ≤ D := hD x (hUC hx)
  let : IsFiniteMeasure (volume.restrict (Metric.ball a (r / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h := Poincare.Analysis.Elliptic.yBk
    Metric.isOpen_ball Metric.isOpen_ball hUO hu hv hA hB hAb hBb a0q hχ hχb
    (fun i => G.p4b
      P hσ l hlim q hr hτ lC i)
  simpa only [A, B, aO.Dirichlet.cYh]
    using h
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz n M} {S : afq K}
theorem yAV
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : EuclideanSpace ℝ (Fin n)} {r α β : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαβ : α ≤ β)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target) :
    let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
    let u := fun k τ y => G.aA5 (σ k) (e y) τ
    let v := fun τ y => l (e y, τ)
    Tendsto (fun k => ∫ τ in Icc α β, ∫ x in Metric.ball a (r / 2),
      |((S.rescaling (G.subsequence (σ k))).flow.metric (-τ)).zR
          (G.aBJ (σ k) q) x *
          fderiv ℝ (u k τ) x
            ((((S.rescaling (G.subsequence (σ k))).flow.metric (-τ)).c7
              (G.aBJ (σ k) q) x).inverse (fderiv ℝ (u k τ) x)) -
        (G.limit.flow.metric (-τ)).zR e x *
          fderiv ℝ (v τ) x (((G.limit.flow.metric (-τ)).c7 e x).inverse
            (fderiv ℝ (v τ) x))|) atTop (𝓝 0) := by
  dsimp only
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let u := fun k (z : EuclideanSpace ℝ (Fin n) × ℝ) =>
    G.aA5 (σ k) (e z.1) z.2
  let v := fun z : EuclideanSpace ℝ (Fin n) × ℝ => l (e z.1, z.2)
  let A := fun k (z : EuclideanSpace ℝ (Fin n) × ℝ) =>
    aO.Dirichlet.as3
      ((S.rescaling (G.subsequence (σ k))).flow.metric (-z.2))
      (G.aBJ (σ k) q) z.1
  let B := fun z : EuclideanSpace ℝ (Fin n) × ℝ =>
    aO.Dirichlet.as3 (G.limit.flow.metric (-z.2)) e z.1
  have cQ : Metric.closedBall a r ⊆ e.source :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans lC
  have hUO : Metric.ball a (r / 2) ⊆ Metric.ball a r :=
    Metric.ball_subset_ball (by linarith)
  have hUC : Metric.ball a (r / 2) ⊆ Metric.closedBall a r :=
    hUO.trans Metric.ball_subset_closedBall
  obtain ⟨L, C₀, hC₀, zO⟩ := G.eWF
    P q hr hα hαβ lC
  have hu : ∀ᶠ k in atTop,
      LipschitzOnWith L (u k) (Metric.ball a r ×ˢ Icc α β) := by
    filter_upwards [hσ.tendsto_atTop.eventually zO] with k hk
    exact hk.1.mono (Set.prod_mono Metric.ball_subset_closedBall Subset.rfl)
  have hv : LipschitzOnWith L v (Metric.ball a r ×ˢ Icc α β) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    apply le_of_tendsto ((hlim.tendsto_at ⟨mem_univ _, hα.trans_le hz.2.1⟩).dist
      (hlim.tendsto_at ⟨mem_univ _, hα.trans_le hw.2.1⟩))
    filter_upwards [hu] with k hk
    exact hk.dist_le_mul z hz w hw
  obtain ⟨C, hC, hcoeff⟩ := G.p37
    q (isCompact_closedBall a r) cQ hα hαβ
  have hconv :=
    (G.mcP
      q (isCompact_closedBall a r) cQ hα hαβ).seq_tendstoUniformlyOn σ hσ.tendsto_atTop
  have hAb : ∀ᶠ k in atTop, ∀ z ∈ Metric.ball a (r / 2) ×ˢ Icc α β, ∀ i j,
      |A k z i j| ≤ C := by
    filter_upwards [hσ.tendsto_atTop.eventually hcoeff] with k hk z hz i j
    exact hk z ⟨hUC hz.1, hz.2⟩ i j
  have hBb : ∀ z ∈ Metric.ball a (r / 2) ×ˢ Icc α β, ∀ i j, |B z i j| ≤ C := by
    intro z hz i j
    have hp : Tendsto (fun k => A k z i j) atTop (𝓝 (B z i j)) :=
      ((continuous_apply j).tendsto _).comp
        (((continuous_apply i).tendsto _).comp (hconv.tendsto_at ⟨hUC hz.1, hz.2⟩))
    apply le_of_tendsto hp.abs
    exact hAb.mono fun k hk => hk z hz i j
  have hA : ∀ᶠ k in atTop, ∀ i j,
      AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin n) => A k z.swap i j)
        ((volume.restrict (Icc α β)).prod (volume.restrict (Metric.ball a (r / 2)))) := by
    filter_upwards [hσ.tendsto_atTop.eventually
      (G.eWG q (isCompact_closedBall a r) cQ)] with k hk i j
    obtain ⟨he, hei⟩ := G.drm (σ k) q
    have hdom : Metric.ball a (r / 2) ×ˢ Icc α β ⊆
        bY.aAD.domain (Iio 0) (G.aBJ (σ k) q) := by
      intro z hz
      exact ⟨hk (hUC hz.1), by simpa only [interior_Iio, mem_preimage, mem_Iio] using neg_neg_of_pos (hα.trans_le hz.2.1)⟩
    have hc := (bY.aAD.evr
      (S.rescaling (G.subsequence (σ k))).flow (G.aBJ (σ k) q)
      he hei i j).continuousOn.mono hdom
    rw [Measure.prod_restrict]
    exact (hc.comp continuous_swap.continuousOn (fun z hz => ⟨hz.2, hz.1⟩)).aestronglyMeasurable
      (measurableSet_Icc.prod measurableSet_ball)
  have hB (i j : Fin n) :
      AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin n) => B z.swap i j)
        ((volume.restrict (Icc α β)).prod (volume.restrict (Metric.ball a (r / 2)))) := by
    have hdom : Metric.ball a (r / 2) ×ˢ Icc α β ⊆
        bY.aAD.domain (Iio 0) e := by
      intro z hz
      exact ⟨cQ (hUC hz.1), by simpa only [interior_Iio, mem_preimage, mem_Iio] using neg_neg_of_pos (hα.trans_le hz.2.1)⟩
    have hc := (bY.aAD.evr G.limit.flow e
      contMDiffOn_chart_symm contMDiffOn_chart i j).continuousOn.mono hdom
    rw [Measure.prod_restrict]
    exact (hc.comp continuous_swap.continuousOn (fun z hz => ⟨hz.2, hz.1⟩)).aestronglyMeasurable
      (measurableSet_Icc.prod measurableSet_ball)
  let : IsFiniteMeasure (volume.restrict (Metric.ball a (r / 2))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h := Poincare.Analysis.Elliptic.yBg
    Metric.isOpen_ball measurableSet_ball hUO measurableSet_Icc hu hv hC hA hB hAb hBb
    (fun τ hτ => by
      simpa only [A, B, aO.Dirichlet.cYh]
        using G.mcV
          P hσ l hlim q hr (hα.trans_le hτ.1) lC)
  simpa only [A, B, aO.Dirichlet.cYh]
    using h
end PoincareMT.ahf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.agf
variable {n : ℕ} {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M] {K : oz n M}
theorem yC0
    (P : agf K)
    {R : ℝ} {p : M} (G : alj K.flow 0 R p)
    (Z W : Qd (𝓡 n) p) {τ : ℝ} (hτ : 0 < τ) (hR : τ < R) :
    Tendsto (fun s => ((K.flow.metric (-s)).edist (G.gamma Z s) (G.gamma W s)).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  let g := K.flow.metric (-τ)
  let := g.toMetricSpace
  have hcont (V : Qd (𝓡 n) p) : Ql (G.gamma V) (Icc 0 τ) := by
    have h := (G.path V τ hτ hR).continuous
    rwa [G.aFA] at h
  have yC1 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 τ] 0 :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT hτ) Ioc_subset_Icc_self)
  have hlim : Tendsto (fun s => (g.edist (G.gamma Z s) (G.gamma W s)).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    have hdist : Ql (fun s => dist (G.gamma Z s) (G.gamma W s)) (Icc 0 τ) :=
      continuous_dist.comp_continuousOn ((hcont Z).prodMk (hcont W))
    have h := (hdist 0 ⟨le_rfl, hτ.le⟩).tendsto.mono_left yC1
    change Tendsto (fun s => dist (G.gamma Z s) (G.gamma W s)) (𝓝[>] 0) (𝓝 0)
    simpa only [G.bfQ, dist_self] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
  filter_upwards [Ioc_mem_nhdsGT hτ] with s hs
  apply ENNReal.toReal_mono (g.edist_ne_top _ _)
  exact ((Classical.choice P.structural).structural M K).fph
    (-τ) (-s) (neg_le_neg hs.2) (by linarith [hs.1]) _ _
theorem yC2
    (P : agf K)
    {R : ℝ} {p : M} (G : alj K.flow 0 R p)
    {Z W : Qd (𝓡 n) p} {τ A : ℝ}
    (hZ : (Z, τ) ∈ G.toapa.ahS)
    (hW : (W, τ) ∈ G.toapa.ahS)
    (hA : 1 ≤ A)
    (gK4 : aat K.flow 0 p (G.gamma Z τ) τ ≤ A)
    (eyF : aat K.flow 0 p (G.gamma W τ) τ ≤ A) :
    ((K.flow.metric (-τ)).edist (G.gamma Z τ) (G.gamma W τ)).toReal ≤
      4 * (2 * (n : ℝ) + 604) * Real.sqrt (A * Real.sqrt τ) * Real.sqrt (Real.sqrt τ) := by
  have hτ := hZ.1.choose
  have hR := hZ.1.choose_spec.choose
  let D := 4 * (2 * (n : ℝ) + 604) * Real.sqrt (A * Real.sqrt τ) * Real.sqrt (Real.sqrt τ)
  have hlim := (P.yC0 G Z W hτ hR).add_const D
  rw [zero_add] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [Ioc_mem_nhdsGT hτ] with a ha
  have h := P.yC3 G hZ hW ha.1 ha.2 hA gK4 eyF
  dsimp only [D]
  have hnonneg : 0 ≤ (2 * (n : ℝ) + 604) *
      (4 * Real.sqrt (A * Real.sqrt τ) * Real.sqrt (Real.sqrt a)) := by positivity
  nlinarith
theorem yCX
    (P : agf K)
    {R : ℝ} {p : M} (G : alj K.flow 0 R p)
    {Z W : Qd (𝓡 n) p} {τ : ℝ}
    (hZ : (Z, τ) ∈ G.toapa.ahS)
    (hW : (W, τ) ∈ G.toapa.ahS) :
    ((K.flow.metric (-τ)).edist (G.gamma Z τ) (G.gamma W τ)).toReal ^ 2 ≤
      16 * (2 * (n : ℝ) + 604) ^ 2 *
        (aat K.flow 0 p (G.gamma Z τ) τ +
          aat K.flow 0 p (G.gamma W τ) τ + 1) * τ := by
  have hτ := hZ.1.choose
  let A := aat K.flow 0 p (G.gamma Z τ) τ +
    aat K.flow 0 p (G.gamma W τ) τ + 1
  have cSX := P.cTU p (G.gamma Z τ) τ hτ
  have bx1 := P.cTU p (G.gamma W τ) τ hτ
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have h := P.yC2 G hZ hW hA
    (by dsimp [A]; linarith) (by dsimp [A]; linarith)
  have hsq := (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mpr h
  apply hsq.trans_eq
  simp only [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg τ),
    Real.sq_sqrt (mul_nonneg (show 0 ≤ A by linarith) (Real.sqrt_nonneg τ))]
  have hs := Real.sq_sqrt hτ.le
  dsimp only [A]
  nlinarith [congrArg (fun t : ℝ => 16 * (2 * (n : ℝ) + 604) ^ 2 * A * t) hs]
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
variable {n : ℕ} {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz n M} {S : afq K}
theorem yBz
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop
        (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) {a : EuclideanSpace ℝ (Fin n)} {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ)
    (lC : Metric.closedBall a (2 * r) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) q).target) :
    let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
    let v := fun x => l (e x, τ)
    let g := G.limit.flow.metric (-τ)
    ∀ᵐ x ∂volume.restrict (Metric.ball a (r / 2)),
      fderiv ℝ v x ((g.c7 e x).inverse (fderiv ℝ v x)) ≤
        3 * v x / τ := by
  let e := (chartAt (EuclideanSpace ℝ (Fin n)) q).symm
  let u := fun k x => G.aA5 (σ k) (e x) τ
  let v := fun x => l (e x, τ)
  let g := G.limit.flow.metric (-τ)
  let gk := fun k => (S.rescaling (G.subsequence (σ k))).flow.metric (-τ)
  let ek := fun k => G.aBJ (σ k) q
  let E := fun k x => (gk k).zR (ek k) x *
    fderiv ℝ (u k) x (((gk k).c7 (ek k) x).inverse (fderiv ℝ (u k) x))
  let E₀ := fun x => g.zR e x *
    fderiv ℝ v x ((g.c7 e x).inverse (fderiv ℝ v x))
  let b := fun k x => (gk k).zR (ek k) x * (3 * u k x / τ)
  let c := fun x => g.zR e x * (3 * v x / τ)
  have cQ : Metric.closedBall a r ⊆ e.source :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans lC
  have hUO : Metric.ball a (r / 2) ⊆ Metric.ball a r :=
    Metric.ball_subset_ball (by linarith)
  have hUC : Metric.ball a (r / 2) ⊆ Metric.closedBall a r :=
    hUO.trans Metric.ball_subset_closedBall
  have hclosure : closure (Metric.ball a (r / 2)) ⊆ Metric.closedBall a r :=
    closure_minimal hUC Metric.isClosed_closedBall
  have hcompact : IsCompact (closure (Metric.ball a (r / 2))) :=
    (isCompact_closedBall a r).of_isClosed_subset isClosed_closure hclosure
  obtain ⟨L, C, hC, z4⟩ := G.iCl
    P q hr hτ lC
  have hu : ∀ᶠ k in atTop, LipschitzOnWith L (u k) (Metric.ball a r) :=
    (hσ.tendsto_atTop.eventually z4).mono fun k hk => hk.1
  have hv : LipschitzOnWith L v (Metric.ball a r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    apply le_of_tendsto ((hlim.tendsto_at (show (e x, τ) ∈ univ ×ˢ Ioi (0 : ℝ)
      from ⟨mem_univ _, hτ⟩)).dist
      (hlim.tendsto_at (show (e y, τ) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ _, hτ⟩)))
    filter_upwards [hu] with k hk
    exact hk.dist_le_mul x hx y hy
  have hEi : ∀ᶠ k in atTop, IntegrableOn (E k) (Metric.ball a (r / 2)) := by
    filter_upwards [hσ.tendsto_atTop.eventually z4] with k hk
    obtain ⟨he, hei⟩ := G.drm (σ k) q
    exact (gk k).jZY (ek k) he hei Metric.isOpen_ball
      hcompact (hclosure.trans hk.2.1) (hk.1.mono hUO)
  have yBA : IntegrableOn E₀ (Metric.ball a (r / 2)) :=
    g.jZY e contMDiffOn_chart_symm contMDiffOn_chart
      Metric.isOpen_ball hcompact (hclosure.trans cQ) (hv.mono hUO)
  have hEb : ∀ᶠ k in atTop, ∀ᵐ x ∂volume.restrict (Metric.ball a (r / 2)),
      E k x ≤ b k x := by
    filter_upwards [hσ.tendsto_atTop.eventually
      (G.yBy P q
        (isCompact_closedBall a r) cQ hτ)] with k hk
    filter_upwards [ae_restrict_of_ae hk, ae_restrict_mem measurableSet_ball] with x hx hxs
    exact hx (hUC hxs)
  have hbc : ∀ᵐ x ∂volume.restrict (Metric.ball a (r / 2)),
      Tendsto (fun k => b k x) atTop (𝓝 (c x)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hρ := ((G.jZW q
      (isCompact_closedBall a r) cQ hτ).tendsto_at (hUC hx)).comp hσ.tendsto_atTop
    exact hρ.mul (((hlim.tendsto_at (show (e x, τ) ∈ univ ×ˢ Ioi (0 : ℝ)
      from ⟨mem_univ _, hτ⟩)).const_mul 3).div_const τ)
  have h := Poincare.Analysis.yBB hEi yBA
    (G.mcV P hσ l hlim
      q hr hτ lC) hEb hbc
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨(contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp),
      (contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp)⟩
  filter_upwards [h, ae_restrict_mem measurableSet_ball] with x hx hxs
  have aLe := (g.aFq
    (contMDiffOn_chart_symm.contMDiffAt (e.open_source.mem_nhds (cQ (hUC hxs))))
    (hD.mfderiv_injective (cQ (hUC hxs)))).2
  exact (mul_le_mul_iff_right₀ aLe).mp hx
end PoincareMT.ahf
end
end
section
noncomputable section
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qe M] [Qg M] [T2Space M] [T3Space M]
  [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
local instance : Fact (Module.finrank ℝ (Qb ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
private instance : Qh aZ := by
  apply isConnected_iff_connectedSpace.mp
  exact isConnected_sphere
    (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
theorem yIo
    (N : d9 g) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (U : Opens M) (hreg : ∀ x ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    {W m c : ℝ} (hW : 0 < W) (c3w : W < N.epsilon⁻¹) (hm : 0 < m)
    (hU : N.region (-W) W ⊆ U)
    (hderiv : ∀ (q : aZ) (t : ℝ), t ∈ Icc (-W) W →
      m ≤ |deriv (fun s : ℝ => f (N.cO (q, s))) t|)
    (hcenter : ∀ q : aZ, |f (N.cO (q, 0)) - c| < m * W) :
    letI := ahu hf U hreg 2 c
    letI := alx hf U hreg 2 c
    ∃ (h : aZ → ℝ) (F : aZ → akZ f U c),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ q, h q ∈ Ioo (-W) W) ∧
      (∀ q, aai f U c (F q) = N.cO (q, h q)) ∧
      ContMDiff (𝓡 2) (𝓡 2) ∞ F ∧
      (range F = {z | aai f U c z ∈ N.region (-W) W}) ∧
      ∀ q, range F = connectedComponent (F q) := by
  letI := ahu hf U hreg 2 c
  letI := alx hf U hreg 2 c
  obtain ⟨h, hh, ju, oW, hsmooth, r7⟩ :=
    N.yIp hf hW c3w hm hderiv hcenter
  have hmem (q : aZ) : N.cO (q, h q) ∈ N.region (-W) W :=
    ((Set.ext_iff.mp r7) _).mpr (mem_range_self q) |>.1
  let F : aZ → akZ f U c :=
    fun q => ⟨⟨N.cO (q, h q), hU (hmem q)⟩, oW q⟩
  have bbI : ContMDiff (𝓡 2) (𝓡 2) ∞ F := by
    intro q
    exact (cxU hf 2 c U hreg F q).mpr (hsmooth q)
  have hrange : range F = {z | aai f U c z ∈ N.region (-W) W} := by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact hmem q
    · intro hz
      have hm : aai f U c z ∈ range (fun q => N.cO (q, h q)) := by
        rw [← r7]
        exact ⟨hz, z.2⟩
      obtain ⟨q, hq⟩ := hm
      refine ⟨q, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hq
  have hopen : IsOpen (range F) := by
    rw [hrange]
    exact (N.a5F (-W) W).preimage
      (aTb hf U hreg 2 c).continuous
  have hcompact : IsCompact (range F) := isCompact_range bbI.continuous
  have hconnected : IsConnected (range F) := isConnected_range bbI.continuous
  refine ⟨h, F, hh, ju, fun _ => rfl, bbI, hrange, ?_⟩
  intro q
  apply Subset.antisymm
  · exact hconnected.isPreconnected.subset_connectedComponent (mem_range_self q)
  · exact (show IsClopen (range F) from ⟨hcompact.isClosed, hopen⟩).connectedComponent_subset
      (mem_range_self q)
end PoincareMT.d9
end
end
section
noncomputable section
open Set Metric
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
open Poincare.Geometry.Riemannian.e9P.Gradient.Flow
variable {M : Type*} [Qa M] [T3Space M]
  [Qh M] [Qq M]
  [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
omit [Qq M] in
theorem yIg
    (g : RiemannianMetric 3 M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    (p : M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    letI := g.toMetricSpace
    let f := a7u p
    let U := {x | a / 2 < f x ∧ f x < b + 1 / 2}
    ∃ d : ℝ, 0 < d ∧ ∀ u : M → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      (∀ x ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0) →
      (∀ x ∈ aDP p (b + 1), 0 < f x →
        |u x - f x| ≤ min (a/8) (1/8)) →
      ∀ c ∈ Icc a b, ∀ x ∈ {x | x ∈ U ∧ u x = c},
        ∃ y ∈ connectedComponentIn {x | x ∈ U ∧ u x = c} x,
        ∃ z ∈ connectedComponentIn {x | x ∈ U ∧ u x = c} x,
          d ≤ dist y z := by
  let := g.toMetricSpace
  let f := a7u p
  let U := {x | a / 2 < f x ∧ f x < b + 1 / 2}
  let C := aDP p (b + 1)
  let K := C ∩ f ⁻¹' Icc (3*a/4) (b+1/4)
  have hf : Continuous f := (d3c p).continuous
  have hU : IsOpen U := (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  have hdist (x y : M) : dist x y = (g.edist x y).toReal := rfl
  have hC : IsCompact C :=
    g.fDn D hc hsec hdist p (by linarith)
  have hK : IsCompact K := hC.inter_right (isClosed_Icc.preimage hf)
  have hKU : K ⊆ U := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hUC : U ⊆ C := by
    intro x hx
    apply (ceu (by linarith : 0 ≤ b + 1)).mp
    linarith [hx.2]
  obtain ⟨d, hd, hbound⟩ :=
    bcx.yIh D hK hU hKU
  let ε₀ := min (a/8) (1/8)
  have hεa : ε₀ ≤ a/8 := min_le_left _ _
  have a1J : ε₀ ≤ 1/8 := min_le_right _ _
  refine ⟨d, hd, ?_⟩
  intro u hu hreg yJ c hc
  have hSK : {x | x ∈ U ∧ u x = c} ⊆ K := by
    intro x hx
    have hxC := hUC hx.1
    have he := abs_le.mp (yJ x hxC (by linarith [hx.1.1]))
    rw [hx.2] at he
    exact ⟨hxC, by linarith [hc.1, he.2], by linarith [hc.2, he.1]⟩
  have hS : IsCompact {x | x ∈ U ∧ u x = c} := by
    have heq : {x | x ∈ U ∧ u x = c} = K ∩ u ⁻¹' {c} := by
      ext x
      exact ⟨fun hx => ⟨hSK hx, hx.2⟩, fun hx => ⟨hKU hx.1, hx.2⟩⟩
    rw [heq]
    exact hK.inter_right (isClosed_singleton.preimage hu.continuous)
  exact hbound u hu hreg c hS hSK
omit [Qq M] in
theorem p6z
    (g : RiemannianMetric 3 M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    let f := a7u p
    ∃ d : ℝ, 0 < d ∧ ∀ b : ℝ, 1 ≤ b → ∀ u : M → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      (∀ x ∈ {x | 1/2 < f x ∧ f x < b+1/2},
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0) →
      (∀ x ∈ aDP p (b+1), 0 < f x → |u x-f x| ≤ 1/8) →
      ∀ x ∈ {x | (1/2 < f x ∧ f x < b+1/2) ∧ u x = 1},
        ∃ y ∈ connectedComponentIn {x | (1/2 < f x ∧ f x < b+1/2) ∧ u x = 1} x,
        ∃ z ∈ connectedComponentIn {x | (1/2 < f x ∧ f x < b+1/2) ∧ u x = 1} x,
          d ≤ dist y z := by
  let := g.toMetricSpace
  let f := a7u p
  let O := {x | (1:ℝ)/2 < f x ∧ f x < 1+1/2}
  obtain ⟨d, hd, hbound⟩ :=
    g.yIg D hc hsec p
      (a := 1) (b := 1) zero_lt_one le_rfl
  refine ⟨d, hd, ?_⟩
  intro b hb u hu hreg yJ
  have yIi (x : M) (hx : x ∈ O) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0 :=
    hreg x ⟨hx.1, by linarith [hx.2]⟩
  have yIj (x : M) (hx : x ∈ aDP p (1+1)) (hpos : 0 < f x) :
      |u x-f x| ≤ min (1/8) (1/8) := by
    rw [min_self]
    apply yJ x ?_ hpos
    apply (ceu (by linarith : 0 ≤ b+1)).mp
    have crL : f x ≤ 1+1 :=
      (ceu (by norm_num : 0 ≤ (1:ℝ)+1)).mpr hx
    linarith
  have aKF : {x | (1/2 < f x ∧ f x < b+1/2) ∧ u x = 1} =
      {x | x ∈ O ∧ u x = 1} := by
    ext x
    constructor
    · intro hx
      have hxC : x ∈ aDP p (b+1) := by
        apply (ceu (by linarith : 0 ≤ b+1)).mp
        linarith [hx.1.2]
      have hh := abs_le.mp (yJ x hxC (by linarith [hx.1.1]))
      rw [hx.2] at hh
      exact ⟨⟨hx.1.1, by linarith [hh.1]⟩, hx.2⟩
    · intro hx
      exact ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩
  rw [aKF]
  exact hbound u hu yIi yIj 1 ⟨le_rfl, le_rfl⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Metric
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
variable {n : ℕ} {M : Type*} [Qa M] [T3Space M]
  [Qh M] [Qq M]
  [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem yH0
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    let f := a7u p
    ∃ l : ℝ, 0 < l ∧ ∀ b : ℝ, 1 ≤ b →
      let U := {x | 1 / 2 < f x ∧ f x < b + 1 / 2}
      ∃ lb : ℝ, 0 < lb ∧ IsOpen U ∧
        ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ (u : M → ℝ) (H : ℝ),
          0 < H ∧ H ≤ η ∧ ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧ u p ≤ ε ∧
          (∀ x ∈ aDP p (b + 1), u x ≤ f x + ε) ∧
          (∀ x ∈ aDP p (b + 1), 0 < f x → |u x - f x| ≤ ε) ∧
          (∀ x ∈ aDP p (b + 1),
            g.cV x (D.gradient u x) ≤ 2) ∧
          (∀ x ∈ aDP p (b + 1), ∀ v : TangentSpace (𝓡 n) x,
            -H * g.inner x v v ≤ D.k8 u x v v) ∧
          (∀ x ∈ U, lb ≤ g.cV x (D.gradient u x)) ∧
          IsCompact {x | x ∈ U ∧ u x ∈ Icc 1 b} ∧
          ∀ x ∈ aDP p (b + 1), 1 ≤ f x →
            H * (g.edist x p).toReal ≤ 2 * l ∧
            2 * l * (g.edist x p).toReal ≤ u x - u p := by
  letI := g.toMetricSpace
  let f := a7u p
  obtain ⟨R, hR, aj7⟩ := g.yHY D hc hsec p
  let l := 1 / (8 * R)
  have hl : 0 < l := by dsimp [l]; positivity
  have hlR : 2 * l * R = 1 / 4 := by dsimp [l]; field_simp; ring
  refine ⟨l, hl, ?_⟩
  intro b hb
  have hbpos : 0 < b + 1 := by linarith
  obtain ⟨lb, hlb, hU, hsmooth⟩ :=
    g.yH1 D hc hsec p zero_lt_one hb
  refine ⟨lb, hlb, hU, ?_⟩
  intro ε η hε hη
  let e := min ε (1 / 8)
  have he : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have md9 : e ≤ 1 / 8 := min_le_right _ _
  let H := min η (min 1 (l / (R * (b + 1))))
  have hH : 0 < H := lt_min hη (lt_min zero_lt_one (by positivity))
  have hHη : H ≤ η := min_le_left _ _
  have ePz : H ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hHR : H * (R * (b + 1)) ≤ l :=
    (le_div_iff₀ (mul_pos hR hbpos)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨u, hu, hup, j4, yJ, iuq, agQ, oR, sW⟩ :=
    hsmooth e H he hH
  refine ⟨u, H, hH, hHη, hu, hup.trans heε, ?_, ?_, ?_, agQ, oR, sW, ?_⟩
  · intro x hx
    exact (j4 x hx).trans (add_le_add_right heε _)
  · intro x hx hpos
    exact (yJ x hx hpos).trans heε
  · intro x hx
    exact (iuq x hx).trans (by linarith)
  · intro x hx hfx
    have hd : (g.edist x p).toReal ≤ R * f x := by
      change dist x p ≤ R * f x
      rw [dist_comm]
      exact aj7 x hfx
    have hfxb : f x ≤ b + 1 := (ceu hbpos.le).mpr hx
    have hdist := hd.trans (mul_le_mul_of_nonneg_left hfxb hR.le)
    refine ⟨(mul_le_mul_of_nonneg_left hdist hH.le).trans (hHR.trans (by linarith)), ?_⟩
    have abK := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * l by positivity)
    rw [← mul_assoc, hlR] at abK
    have zL := (abs_le.mp (yJ x hx (zero_lt_one.trans_le hfx))).1
    change -e ≤ u x - f x at zL
    linarith
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem lDy
    {M : Type*} [Qa M] (f : e8 → M) {s : ℝ}
    (hf : IsLocalHomeomorphOn f (univ ×ˢ Ioo (-s) s))
    (aiS : ∀ z ∈ univ ×ˢ Ioo (-s) s, ∀ w ∈ univ ×ˢ Ioo (-s) s,
      f z = f w ↔ w = z ∨ w = (-z.1, z.2)) :
    IsOpen (f '' (univ ×ˢ Ioo (-s) s)) ∧
      ∃ e : (aSh × Ioo (-s) s) ≃ₜ
          (f '' (univ ×ˢ Ioo (-s) s)),
        ∀ (q : aZ) (t : Ioo (-s) s),
          (e (Quotient.mk cSk q, t)).val = f (q, t.val) := by
  let j : aZ × Ioo (-s) s → e8 :=
    fun z => (z.1, z.2.val)
  have hj : IsLocalHomeomorph j :=
    (Topology.IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal).isLocalHomeomorph
  have hfj : IsLocalHomeomorph (f ∘ j) := by
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact hf.comp hj.isLocalHomeomorphOn (fun z _ => ⟨mem_univ _, z.2.property⟩)
  have hrange : range (f ∘ j) = f '' (univ ×ˢ Ioo (-s) s) := by
    ext x
    constructor
    · rintro ⟨⟨q, t⟩, rfl⟩
      exact ⟨(q, t.val), ⟨mem_univ _, t.property⟩, rfl⟩
    · rintro ⟨⟨q, t⟩, ht, rfl⟩
      exact ⟨(q, ⟨t, ht.2⟩), rfl⟩
  refine ⟨hrange ▸ hfj.isOpenMap.isOpen_range, ?_⟩
  let F : C(aZ × Ioo (-s) s, f '' (univ ×ˢ Ioo (-s) s)) :=
    ⟨fun z => ⟨f (j z), ⟨j z, ⟨mem_univ _, z.2.property⟩, rfl⟩⟩,
      hfj.continuous.subtype_mk _⟩
  have hF : Topology.IsQuotientMap F := by
    have hFo : IsOpenMap F := hfj.isOpenMap.codRestrict
      (fun z => (show f (j z) ∈ f '' (univ ×ˢ Ioo (-s) s) from
        ⟨j z, ⟨mem_univ _, z.2.property⟩, rfl⟩))
    apply hFo.isQuotientMap F.continuous
    rintro ⟨x, ⟨q, t⟩, ht, rfl⟩
    exact ⟨(q, ⟨t, ht.2⟩), rfl⟩
  let Q : C(aZ × Ioo (-s) s, aSh × Ioo (-s) s) :=
    ⟨Prod.map (Quotient.mk cSk) id,
      continuous_quotient_mk'.prodMap continuous_id⟩
  have hQ : Topology.IsQuotientMap Q := by
    apply IsOpenQuotientMap.isQuotientMap
    exact (show IsOpenQuotientMap (Quotient.mk cSk) from
      ⟨Quotient.mk_surjective, continuous_quotient_mk',
        Poincare.Topology.Orientation.ProjectivePlane.p6M.isOpenMap⟩).prodMap
      ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩
  have heq : ∀ z w, Q z = Q w ↔ F z = F w := by
    intro z w
    change (Quotient.mk cSk z.1, z.2) =
      (Quotient.mk cSk w.1, w.2) ↔ _
    simp only [Prod.mk.injEq, Subtype.ext_iff]
    change _ ↔ f (j z) = f (j w)
    rw [aiS (j z) ⟨mem_univ _, z.2.property⟩ (j w) ⟨mem_univ _, w.2.property⟩]
    constructor
    · rintro ⟨hquot, ht⟩
      rcases Quotient.exact hquot with hq | hq
      · exact Or.inl (Prod.ext hq.symm ht.symm)
      · right
        apply Prod.ext
        · change w.1 = -z.1
          rw [hq, neg_neg]
        · exact ht.symm
    · rintro (h | h)
      · have hq := congrArg Prod.fst h
        have ht := congrArg Prod.snd h
        exact ⟨Quotient.sound (Or.inl hq.symm), ht.symm⟩
      · have hq := congrArg Prod.fst h
        have ht := congrArg Prod.snd h
        refine ⟨Quotient.sound (Or.inr ?_), ht.symm⟩
        change w.1 = -z.1 at hq
        rw [hq, neg_neg]
  refine ⟨hQ.fj7 hF heq, ?_⟩
  intro q t
  exact congrArg Subtype.val (hQ.fSQ hF heq (q, t))
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
omit [T2Space M] [SecondCountableTopology M] [Qh M] in
theorem mdt (g : RiemannianMetric n M)
    (hc : mC g) (p : M) (r : gFM) :
    cS7 g p r =
      ENNReal.ofReal ((g.e6 (g.ball p r.1)).toReal / r.1 ^ n) := by
  rw [cS7, auP,
    ENNReal.ofReal_div_of_pos (pow_pos r.2 n), ENNReal.ofReal_pow r.2.le,
    ENNReal.ofReal_toReal (g.b44 hc p r.1)]
omit [T2Space M] [Qh M] in
theorem p5y
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qd (𝓡 n) x, 0 ≤ D.e4 x v v)
    (p : M) : flB g p := by
  intro r s hrs
  rw [mdt g hc p s,
    mdt g hc p r]
  exact ENNReal.ofReal_le_ofReal
    (g.fHe D hn hc m5 p r.2 s.2 hrs)
omit [T2Space M] [SecondCountableTopology M] [Qh M] in
theorem p5z
    (g : RiemannianMetric n M) (p : M)
    (h : flB g p) : p5w g p := by
  exact tendsto_atTop_iInf h
omit [T2Space M] [Qh M] in
theorem p5A
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qd (𝓡 n) x, 0 ≤ D.e4 x v v)
    (p : M) :
    aEt g p = ENNReal.ofReal (g.aEt p) := by
  have hval : Tendsto (fun r : gFM => r.1) atTop atTop := by
    change map ((↑) : Ioi (0 : ℝ) → ℝ) atTop ≤ atTop
    rw [map_val_Ioi_atTop]
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((g.dlz D hn hc m5 p).comp hval)
  have hlim' : Tendsto (cS7 g p) atTop
      (𝓝 (ENNReal.ofReal (g.aEt p))) := by
    simpa only [Function.comp_def, ← mdt g hc p] using hlim
  exact tendsto_nhds_unique
    (p5z g p
      (p5y g D hn hc m5 p)) hlim'
omit [T2Space M] in
theorem yEA
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qd (𝓡 n) x, 0 ≤ D.e4 x v v) :
    p5x g := by
  intro p q
  rw [p5A g D hn hc m5 p,
    p5A g D hn hc m5 q,
    g.ocj D hn hc m5 p q]
theorem wWg (n : ℕ)
    (P : pvz.{u} n) :
    lPk.{u} n := by
  constructor
  intro M _ _ _ _ _ _ _ _ _ K t ht
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst n
    obtain ⟨x, hx⟩ := K.a6N t ht
    have : IsEmpty (Fin (Module.finrank ℝ (Qd (𝓡 0) x))) := by
      rw [show Module.finrank ℝ (TangentSpace (𝓡 0) x) = 0 from
        finrank_euclideanSpace_fin]
      infer_instance
    exact hx (by simp [aO.iQ])
  have m5 (x : M) (v : Qd (𝓡 n) x) :
      0 ≤ (K.flow.connection t).e4 x v v :=
    ((K.flow.connection t).aH9
      (P M (K.flow.metric t) (K.flow.connection t)) x
      (K.au2 t ht x) v).1
  have hanti := p5y
    (K.flow.metric t) (K.flow.connection t) hn (K.complete t ht) m5
  exact ⟨{
    agF := ht
    isz := hanti
    yEy := fun p => p5z _ p (hanti p)
    yEz := yEA
      (K.flow.metric t) (K.flow.connection t) hn (K.complete t ht) m5
  }⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] bY.aMS bY.aTa
  oz.cbE oz.dDq
variable {M : Type} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
namespace aXn
theorem pda (P : aXn.{u})
    (K : oz 3 M) (t : ℝ) (ht : t ≤ 0) (x : M) :
    0 < (K.flow.connection t).aF x := by
  obtain ⟨N⟩ := P.normalization (ULift.{u} M) K.ulift (ULift.up x) t ht
  have hpos := N.baS ▸ N.iO
  simpa only [oz.bWR] using hpos
theorem wbT (P : aXn.{u})
    (K : oz 3 M) (t b : ℝ) (htb : t ≤ b) (hb : b ≤ 0) (x : M) :
    (K.flow.connection t).iQ x ≤
      (K.flow.connection b).aF x := by
  simpa only [oz.b0V,
    oz.bWR] using
      P.bmQ (ULift.{u} M) K.ulift t b htb hb (ULift.up x)
end aXn
theorem wbU
    (P : aXn.{u})
    (K : oz 3 M) {kappa t r : ℝ}
    (ark : aBl K.flow kappa)
    (ht : t ≤ 0) (p : M) (hr : 0 < r)
    (hscalar : aem (K.flow.metric t) (K.flow.connection t)
      ((K.flow.metric t).ball p r) ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (kappa * r ^ 3) ≤
      m7 (K.flow.metric t) ((K.flow.metric t).ball p r) := by
  apply ark r hr t ht p r hr le_rfl
  intro s hs q hq
  rw [abs_of_nonneg (show 0 ≤ (K.flow.connection s).iQ q from
    Real.sqrt_nonneg _)]
  apply (P.wbT K s t hs.2 ht q).trans
  apply le_trans ?_ hscalar
  exact le_csSup (K.lCV ht p r) ⟨⟨q, hq⟩, rfl⟩
end PoincareMT
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem wb6
    (D : aO g) (x : M) (k : ℝ)
    (kq : ∀ u v, k * (g.inner x u u * g.inner x v v -
      (g.inner x u v) ^ 2) ≤ D.jW x u v u v)
    (v : Qd (𝓡 n) x) :
    ((n : ℝ) - 1) * k * g.inner x v v ≤ D.e4 x v v := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hb (i) : g.inner x (b i) (b i) = 1 := by
    change inner ℝ (b i) (b i) = 1
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
  have dMA : (∑ i, (g.inner x v (b i)) ^ 2) = g.inner x v v := by
    change (∑ i, (inner ℝ v (b i)) ^ 2) = inner ℝ v v
    rw [b.sum_sq_inner_left, real_inner_self_eq_norm_sq]
  have hdim : Module.finrank ℝ (Qd (𝓡 n) x) = n := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace]
    simp
  calc
    ((n : ℝ) - 1) * k * g.inner x v v =
        ∑ i, k * (g.inner x v v - (g.inner x v (b i)) ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, dMA]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim,
        nsmul_eq_mul]
      ring
    _ ≤ ∑ i, D.jW x v (b i) v (b i) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [hb, mul_one] using kq v (b i)
    _ = D.e4 x v v := rfl
theorem wb7
    [CompactSpace M] (D : aO g)
    (hsec : ∀ x u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v) :
    ∃ k > 0, ∀ x u v, k * (g.inner x u u * g.inner x v v -
      (g.inner x u v) ^ 2) ≤ D.jW x u v u v := by
  classical
  choose k hk iJ using fun x =>
    D.nQU x (hsec x)
  choose U hUsub hUopen hxU using fun x => mem_nhds_iff.mp (iJ x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen (by
    intro x _
    exact mem_iUnion.mpr ⟨x, hxU x⟩)
  have hfin (s : Finset M) : ∃ c > 0, ∀ x ∈ s, c ≤ k x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert x s hx ih =>
      obtain ⟨c, hc, hcs⟩ := ih
      refine ⟨min (k x) c, lt_min (hk x) hc, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hcs y hy)
  obtain ⟨c, hc, hcs⟩ := hfin s
  refine ⟨c, hc, ?_⟩
  intro x u v
  obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  have acN : 0 ≤ g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 := by
    let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have h := real_inner_mul_inner_self_le u v
    change (g.inner x u v) * (g.inner x u v) ≤
      g.inner x u u * g.inner x v v at h
    nlinarith
  exact (mul_le_mul_of_nonneg_right (hcs y hys) acN).trans (hUsub y hxy u v)
theorem wb8
    [CompactSpace M] (D : aO g) (hn : 2 ≤ n)
    (hsec : ∀ x u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v) :
    ∃ k > 0, ∀ x v, k * g.inner x v v ≤ D.e4 x v v := by
  obtain ⟨k, hk, kq⟩ :=
    D.wb7 hsec
  refine ⟨((n : ℝ) - 1) * k, mul_pos ?_ hk, ?_⟩
  · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · intro x v
    exact D.wb6 x k (kq x) v
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M} {t epsilon C C' : ℝ}
def do6.bkZ
    (N : do6 K t epsilon C) (hC : C ≤ C') :
    do6 K t epsilon C' := {
  N with
  an2 := N.an2.trans_le hC
  cap := N.cap.bkZ hC
}
theorem fjE.bkZ
    (N : fjE K C) (hpos : 0 < C) (hC : C ≤ C')
    (hscalar : ∀ x, 0 < (K.flow.connection 0).aF x) :
    fjE K C' := {
  N with
  bIJ := fun x => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hpos hC (by norm_num))
      (Real.rpow_nonneg (hscalar x).le _)) (N.bIJ x)
  bvH := fun x => (N.bvH x).trans_le
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (hscalar x).le _))
  lB7 := fun x => lt_of_le_of_lt
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (inv_anti₀ hpos hC)
      (Real.rpow_nonneg (hscalar x).le _))) (N.lB7 x)
  lB8 := fun x => (N.lB8 x).trans_le
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC
      (Real.rpow_nonneg (hscalar x).le _)))
  fSh := fun x y a b ha hb hab =>
    ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (inv_anti₀ hpos hC) (hscalar x).le)
      (N.fSh x y a b ha hb hab).1,
     (N.fSh x y a b ha hb hab).2.trans_le
       (mul_le_mul_of_nonneg_right hC (hscalar x).le)⟩
}
theorem fjF.bkZ₉₉
    (N : fjF K C) (hC : C ≤ C') :
    fjF K C' := by
  obtain ⟨B, hB, hBC, hbound⟩ := N
  exact ⟨B, hB, hBC.trans_le hC, hbound⟩
theorem cbz.bkZ
    (N : cbz K epsilon C) (hpos : 0 < C) (hC : C ≤ C')
    (hscalar : ∀ x, 0 < (K.flow.connection 0).aF x) :
    cbz K epsilon C' := by
  cases N with
  | round hr hq => exact .round hr hq
  | gCt hg => exact .gCt (hg.bkZ hpos hC hscalar)
  | eR0 ht hp htop hcov =>
    exact .eR0 (ht.bkZ hC) hp htop hcov
  | gCu ht hp hi hcov =>
    exact .gCu (ht.bkZ hC) hp hi hcov
  | gCv hm ht hcov => exact .gCv hm (ht.bkZ hC) hcov
  | cSl hm ht => exact .cSl hm ht
  | fjG hm => exact .fjG hm
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
structure dS3 : Prop where
  normalization :
    ∀ (M : Type u) [Qa M]
      [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
      [Qe M] [Qg M] [T2Space M] [T3Space M]
      [SecondCountableTopology M] [Qh M]
      (K : oz 3 M) (p : M) (b : ℝ), b ≤ 0 →
        Nonempty (aFS K p b)
  cSm :
    ∀ (M : Type u) [Qa M]
      [Qc (Qb ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
      [Qe M] [Qg M] [T2Space M] [T3Space M]
      [SecondCountableTopology M] [Qh M]
      (K : oz 2 M), Nonempty (bC7 K)
theorem aJL.dDf
    (P : aJL.{u}) : dS3.{u} :=
  ⟨P.normalization, P.cSm⟩
theorem aXn.dDf
    (P : aXn.{u}) : dS3.{u} :=
  ⟨P.normalization, P.cSm⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
structure cbG : Prop where
  acO :
    ∀ (M : Type u) [Qa M]
      [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
      (g : RiemannianMetric 3 M) (D : aO g), D.adt
  bmQ :
    ∀ (M : Type u) [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qf (𝓡 3) ∞ M] [Qe M] [Qg M]
      [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
      (K : oz 3 M),
      ∀ t b : ℝ, t ≤ b → b ≤ 0 → ∀ x : M,
        (K.flow.connection t).iQ x ≤
          (K.flow.connection b).aF x
  boU :
    ∃ d91 : ℝ, 0 < d91 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        [Qh M]
        (K : oz 3 M),
        ¬ aWx K → aBl K.flow d91
theorem aXn.fSR
    (P : aXn.{u}) : cbG.{u} :=
  ⟨P.acO 3, P.bmQ, P.boU⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
section Diameter
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [T3Space M] [Qh M]
theorem pdO (g : RiemannianMetric 3 M)
    (hcompact : Qi (Set.univ : Set M)) :
    BddAbove (Set.range (fun p : (↥(Set.univ : Set M) × ↥(Set.univ : Set M)) ↦
      (g.edist p.1 p.2).toReal)) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨q, _, hq⟩ := hcompact.exists_isMaxOn Set.univ_nonempty
    (g.aSv p).continuousOn
  refine ⟨2 * (g.edist p q).toReal, ?_⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have hx := hq (Set.mem_univ (x : M))
  have hy := hq (Set.mem_univ (y : M))
  have adp := g.toReal_edist_triangle (x : M) p (y : M)
  have hcomm : g.edist (x : M) p = g.edist p x := by
    let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact Manifold.riemannianEDist_comm
  rw [hcomm] at adp
  dsimp at hx hy ⊢
  linarith
theorem gC6 (g : RiemannianMetric 3 M)
    (hcompact : Qi (Set.univ : Set M)) (p q : M) :
    (g.edist p q).toReal ≤ au4 g Set.univ :=
  le_csSup (pdO g hcompact)
    ⟨(⟨p, Set.mem_univ p⟩, ⟨q, Set.mem_univ q⟩), rfl⟩
theorem jKO (g : RiemannianMetric 3 M)
    (hcompact : Qi (Set.univ : Set M)) {r : ℝ}
    (hdiam : au4 g Set.univ < r) (p q : M) : q ∈ g.ball p r :=
  (ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top p q)).mpr
    ((gC6 g hcompact p q).trans_lt hdiam)
end Diameter
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] bY.aMS bY.aTa
  oz.cbE oz.dDq
variable {M : Type} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
namespace aJL
theorem pdL (P : aJL.{u})
    (K : oz 3 M) (t : ℝ) (ht : t ≤ 0) (x : M) :
    0 < (K.flow.connection t).aF x := by
  obtain ⟨N⟩ := P.normalization (ULift.{u} M) K.ulift (ULift.up x) t ht
  have hpos := N.baS ▸ N.iO
  simpa only [oz.bWR] using hpos
theorem wcW (P : aJL.{u})
    (K : oz 3 M) (t b : ℝ) (htb : t ≤ b) (hb : b ≤ 0) (x : M) :
    (K.flow.connection t).iQ x ≤
      (K.flow.connection b).aF x := by
  simpa only [oz.b0V,
    oz.bWR] using
      P.bmQ (ULift.{u} M) K.ulift t b htb hb (ULift.up x)
end aJL
theorem wcX
    (P : aJL.{u})
    (K : oz 3 M) {kappa t r : ℝ}
    (ark : aBl K.flow kappa)
    (ht : t ≤ 0) (p : M) (hr : 0 < r)
    (hscalar : aem (K.flow.metric t) (K.flow.connection t)
      ((K.flow.metric t).ball p r) ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (kappa * r ^ 3) ≤
      m7 (K.flow.metric t) ((K.flow.metric t).ball p r) := by
  apply ark r hr t ht p r hr le_rfl
  intro s hs q hq
  rw [abs_of_nonneg (show 0 ≤ (K.flow.connection s).iQ q from
    Real.sqrt_nonneg _)]
  apply (P.wcW K s t hs.2 ht q).trans
  apply le_trans ?_ hscalar
  exact le_csSup (K.lCV ht p r) ⟨⟨q, hq⟩, rfl⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFS
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M} {p : M} {b epsilon : ℝ}
private theorem pdJ {R : ℝ} (hR : 0 < R) :
    (R ^ (-1 / 2 : ℝ))⁻¹ ^ 2 = R := by
  rw [neg_div, Real.rpow_neg hR.le, inv_inv, ← Real.rpow_natCast,
    ← Real.rpow_mul hR.le]
  norm_num
def wcV
    (A : aFS K p b)
    (N : amh A.target 0 epsilon) :
    d9 (K.flow.metric b) := by
  let R := (K.flow.connection b).aF N.center
  have hscalar : (A.target.flow.connection 0).aF N.center =
      R / A.scale := by rw [A.scalar_eq 0 le_rfl, zero_div, add_zero]
  have htarget : 0 < (A.target.flow.connection 0).aF N.center := by
    simpa only [N.bPO, N.bhz] using N.adU.aiy
  have hR : 0 < R := (div_pos_iff_of_pos_right A.iO).mp (hscalar ▸ htarget)
  refine {
    N.adU with
    scale := R ^ (-1 / 2 : ℝ)
    iO := Real.rpow_pos_of_pos hR _
    center := N.center
    connection := K.flow.connection b
    aiy := hR
    aye := rfl
    aay := by
      simpa only [N.bhz] using N.adU.aay
    aj0 := ⟨?_⟩ }
  have lZ := N.adU.aj0.close
  rw [N.adU.aye, N.bPO, N.bhz,
    pdJ htarget, hscalar] at lZ
  convert lZ using 1
  funext z v w
  rw [pdJ hR]
  change R * (K.flow.metric b).inner _ _ _ =
    (R / A.scale) * (A.target.flow.metric 0).inner _ _ _
  rw [A.ahN, zero_div, add_zero]
  field_simp [A.iO.ne']
def pdK
    (A : aFS K p b) (hb : b ≤ 0)
    (N : amh A.target 0 epsilon) : amh K b epsilon := by
  let R := (K.flow.connection b).aF N.center
  have hscalar : (A.target.flow.connection 0).aF N.center =
      R / A.scale := by rw [A.scalar_eq 0 le_rfl, zero_div, add_zero]
  have htarget : 0 < (A.target.flow.connection 0).aF N.center := by
    simpa only [N.bPO, N.bhz] using N.adU.aiy
  have hR : 0 < R := (div_pos_iff_of_pos_right A.iO).mp (hscalar ▸ htarget)
  refine {
    agF := hb
    center := N.center
    duration := R⁻¹
    cRJ := inv_pos.mpr hR
    d92 := inv_mul_cancel₀ hR.ne'
    adU := A.wcV N
    bhz := rfl
    aZU := N.aZU
    bPO := rfl
    aj0 := ?_ }
  have lZ := N.aj0
  rw [hscalar] at lZ
  convert lZ using 1
  funext s z v w
  change R * (K.flow.metric (b + s / R)).inner _ _ _ =
    (R / A.scale) * (A.target.flow.metric (0 + s / (R / A.scale))).inner _ _ _
  rw [A.ahN, zero_add]
  have ht : s / (R / A.scale) / A.scale = s / R := by field_simp [A.iO.ne']
  rw [ht]
  field_simp [A.iO.ne']
  rfl
@[simp] theorem ae5B
    (A : aFS K p b) (hb : b ≤ 0)
    (N : amh A.target 0 epsilon) :
    (A.pdK hb N).center = N.center := rfl
end PoincareMT.aFS
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M}
theorem cSq (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    0 < (K.flow.connection t).aF x ^ (-1 / 2 : ℝ) :=
  Real.rpow_pos_of_pos (C.cbB ht x) _
theorem lCD (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    ((K.flow.connection t).aF x ^ (-1 / 2 : ℝ))⁻¹ ^ (2 : ℕ) =
      (K.flow.connection t).aF x := by
  have hR := C.cbB ht x
  rw [neg_div, Real.rpow_neg hR.le, inv_inv, ← Real.rpow_natCast,
    ← Real.rpow_mul hR.le]
  norm_num
theorem jJY (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    aem (K.flow.metric t) (K.flow.connection t)
      ((K.flow.metric t).ball x
        ((K.flow.connection t).aF x ^ (-1 / 2 : ℝ))) =
      ((K.flow.connection t).aF x ^ (-1 / 2 : ℝ))⁻¹ ^ (2 : ℕ) := by
  rw [C.lCD ht x]
  apply C.fSu ht
  refine ⟨x, ?_⟩
  change (K.flow.metric t).edist x x < _
  simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
  exact ENNReal.ofReal_pos.mpr (C.cSq ht x)
theorem jJZ (_C : ais K)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    Qi (closure ((K.flow.metric t).ball x
      ((K.flow.connection t).aF x ^ (-1 / 2 : ℝ)))) :=
  (K.flow.metric t).aLd (K.complete t ht) x _
theorem imG
    (C : ais K)
    (P : aJL.{u})
    {kappa : ℝ} (hnc : aBl K.flow kappa)
    {t : ℝ} (ht : t ≤ 0) (x : M) :
    ENNReal.ofReal (kappa *
      ((K.flow.connection t).aF x ^ (-1 / 2 : ℝ)) ^ (3 : ℕ)) ≤
      m7 (K.flow.metric t) ((K.flow.metric t).ball x
        ((K.flow.connection t).aF x ^ (-1 / 2 : ℝ))) := by
  apply hnc _ (C.cSq ht x) t ht x _ (C.cSq ht x) le_rfl
  intro s hs y _
  rw [abs_of_nonneg (show 0 ≤ (K.flow.connection s).iQ y from
    Real.sqrt_nonneg _), C.lCD ht x]
  exact (P.bmQ M K s t hs.2 ht y).trans_eq
    (C.aMm ht y x)
theorem jJ0
    (P : aJL.{u})
    {t : ℝ} (ht : t ≤ 0) (x : M) {r : ℝ} (hr : 0 < r)
    {U : Set M} (hU : U ⊆ (K.flow.metric t).ball x r) :
    m7 (K.flow.metric t) U ≤
      ENNReal.ofReal (RiemannianMetric.axf 3 * r ^ (3 : ℕ)) := by
  have m5 (y : M) (v : Qd (𝓡 3) y) :
      0 ≤ (K.flow.connection t).e4 y v v :=
    ((K.flow.connection t).aH9
      (P.acO 3 M (K.flow.metric t) (K.flow.connection t)) y
      (K.au2 t ht y) v).1
  have j4 := (K.flow.metric t).gqz
    (K.flow.connection t) (by norm_num) (K.complete t ht) m5 x hr
  apply (MeasureTheory.measure_mono hU).trans
  rw [auP,
    ← ENNReal.ofReal_toReal ((K.flow.metric t).b44
      (K.complete t ht) x r)]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (pow_pos hr 3)).mp j4)
theorem imH
    (C : ais K)
    (P : aJL.{u})
    {t : ℝ} (ht : t ≤ 0) (x : M) {A : ℝ} (hA : 0 < A)
    {U : Set M} (hU : U ⊆ (K.flow.metric t).ball x
      (A * (K.flow.connection t).aF x ^ (-1 / 2 : ℝ))) :
    m7 (K.flow.metric t) U ≤
      ENNReal.ofReal (RiemannianMetric.axf 3 * A ^ (3 : ℕ)) *
        ENNReal.ofReal ((K.flow.connection t).aF x ^ (-3 / 2 : ℝ)) := by
  have hvol := jJ0 P ht x
    (mul_pos hA (C.cSq ht x)) hU
  have heq : (A * (K.flow.connection t).aF x ^ (-1 / 2 : ℝ)) ^ (3 : ℕ) =
      A ^ (3 : ℕ) * (K.flow.connection t).aF x ^ (-3 / 2 : ℝ) := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (C.cbB ht x).le]
    norm_num
  rw [heq, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg
    (RiemannianMetric.cF1 3) (pow_nonneg hA.le 3))] at hvol
  exact hvol
end PoincareMT.ais
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M}
theorem o95 (C : ais K)
    {t : ℝ} (ht : t ≤ 0) (p : aZ × ℝ)
    (hR : 0 < (K.flow.connection t).aF (C.cover p))
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (ha : ∀ (x : aZ) (v w : Qd (𝓡 2) x),
      (K.flow.connection t).aF (C.cover p) *
        (C.sphere.metric t).inner (a x)
          (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
            2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w)
    {u : ℝ} (hu : u ≤ 0) :
    (fun z v w => (K.flow.connection t).aF (C.cover p) *
      oP
        (K.flow.metric (t + u / (K.flow.connection t).aF (C.cover p)))
        (C.cg0 a ((K.flow.connection t).aF (C.cover p)) p.2 hR)
        z v w) = ada u := by
  let R := (K.flow.connection t).aF (C.cover p)
  let ℓ := eR7 R p.2 hR
  let b := a.prodCongr ℓ
  funext z v w
  have hdb (v : aiK z) :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) b z v =
        (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1, v.2 / Real.sqrt R) := by
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Prod.map a ℓ) z v = _
    rw [mfderiv_prodMap (a.mdifferentiable (by simp) _)
      (ℓ.mdifferentiable (by simp) _)]
    change (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℓ z.2 v.2) = _
    rw [jJU]
  have hdΦ (v : aiK z) :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (C.cg0 a R p.2 hR) z v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.cover (b z)
          (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1, v.2 / Real.sqrt R) := by
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (C.cover ∘ b) z v = _
    rw [mfderiv_comp z (C.aY4.mdifferentiable (by simp) _)
      (b.mdifferentiable (by simp) _)]
    exact congrArg (fun q =>
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.cover (b z) q) (hdb v)
  change R * (K.flow.metric (t + u / R)).inner (C.cg0 a R p.2 hR z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (C.cg0 a R p.2 hR) z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (C.cg0 a R p.2 hR) z w) = _
  rw [hdΦ, hdΦ]
  change R * (K.flow.metric (t + u / R)).inner (C.cover (b z)) _ _ = _
  rw [C.bTz _ (add_nonpos ht (div_nonpos_of_nonpos_of_nonneg hu hR.le))]
  change R * ((C.sphere.metric (t + u / R)).inner (a z.1)
    (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1) (mfderiv (𝓡 2) (𝓡 2) a z.1 w.1) +
      (v.2 / Real.sqrt R) * (w.2 / Real.sqrt R)) = _
  have he := C.v6v ht hu p.1 (a z.1)
    (mfderiv (𝓡 2) (𝓡 2) a z.1 v.1) (mfderiv (𝓡 2) (𝓡 2) a z.1 w.1)
  rw [← C.lCx ht p] at he
  rw [he, mul_add]
  have w8 : R * ((v.2 / Real.sqrt R) * (w.2 / Real.sqrt R)) = v.2 * w.2 := by
    rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hR.le]
    exact mul_div_cancel₀ _ hR.ne'
  rw [w8, ← mul_assoc, mul_comm R (1 - u), mul_assoc, ha]
  change (1 - u) * (2 * _) + v.2 * w.2 = 2 * (1 - u) * _ + v.2 * w.2
  rw [← mul_assoc, mul_comm (1 - u) 2]
  rfl
noncomputable def dS7
    (C : ais K)
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (aHu : epsilon < 1 / 2)
    (p : aZ × ℝ)
    (hR : 0 < (K.flow.connection t).aF (C.cover p))
    (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (ha : ∀ (x : aZ) (v w : Qd (𝓡 2) x),
      (K.flow.connection t).aF (C.cover p) *
        (C.sphere.metric t).inner (a x)
          (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
            2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w)
    (hp : epsilon⁻¹ / Real.sqrt ((K.flow.connection t).aF (C.cover p)) ≤ p.2) :
    amh K t epsilon := by
  let R := (K.flow.connection t).aF (C.cover p)
  let e := C.eu4 a hR hp
  have hsource : e.source = univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := rfl
  have hcenter : e (a.symm p.1, 0) = C.cover p := by
    change C.cover (a (a.symm p.1), p.2 + 0 / Real.sqrt R) = C.cover p
    rw [a.apply_symm_apply, zero_div, add_zero, Prod.mk.eta]
  have agO : e '' (univ ×ˢ ({0} : Set ℝ)) ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    apply e.map_source
    rw [hsource]
    have hpos := inv_pos.mpr hε
    exact ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2] using
      (show          (0 : ℝ) ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ from
        ⟨neg_neg_of_pos hpos, hpos⟩)⟩
  have oq (u : ℝ) (hu : u ≤ 0) :
      (fun z v w => R * oP (K.flow.metric (t + u / R)) e z v w) =
        ada u := C.o95 ht p hR a ha hu
  have jg : (R ^ (-1 / 2 : ℝ))⁻¹ ^ (2 : ℕ) = R := by
    rw [neg_div, Real.rpow_neg hR.le, inv_inv, ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le]
    norm_num [R]
  have yP : (fun z v w => R * oP (K.flow.metric t) e z v w) =
      ada 0 := by
    simpa only [zero_div, add_zero] using oq 0 le_rfl
  let terminal : d9 (K.flow.metric t) := {
    epsilon := epsilon
    epsilon_pos := hε
    aiJ := aHu
    scale := R ^ (-1 / 2 : ℝ)
    iO := Real.rpow_pos_of_pos hR _
    center := C.cover p
    connection := K.flow.connection t
    aiy := hR
    aye := rfl
    carrier := e.target
    rO := e.open_target
    coordinate := dS6 e hsource
    cO := e
    cO_eq := fun _ => rfl
    acz :=
      (C.gCF a R p.2 hR).contMDiff.contMDiffOn
    dD := e.symm
    aa3 := fun _ hx => eu3 e hsource hx
    dD_left := eR6 e hsource
    dD_right := fjQ e hsource
    afX := C.v6w a hR hp
    lK := e '' (univ ×ˢ ({0} : Set ℝ))
    amF := rfl
    aay :=
      ⟨(a.symm p.1, 0), ⟨mem_univ _, mem_singleton _⟩, hcenter⟩
    abQ := agO
    aj0 := ⟨by
      rw [jg, yP]
      exact o9Z hε 0⟩ }
  refine {
    agF := ht
    center := C.cover p
    duration := R⁻¹
    cRJ := inv_pos.mpr hR
    d92 := inv_mul_cancel₀ hR.ne'
    adU := terminal
    bhz := rfl
    aZU := rfl
    bPO := rfl
    aj0 := ?_ }
  change aiP epsilon (Ioc (-1 : ℝ) 0)
    (fun u z v w => R * oP (K.flow.metric (t + u / R)) e z v w)
  refine ⟨?_, 0, sq_pos_of_pos hε, ?_⟩
  · intro u hu
    dsimp only
    rw [oq u hu.2]
    exact (o9Y hε (Ioc (-1 : ℝ) 0)).1 u hu
  · intro u hu z _
    dsimp only
    rw [oq u hu.2, jJR]
theorem lCy
    (C : ais K)
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (aHu : epsilon < 1 / 2)
    (p : aZ × ℝ)
    (hp : epsilon⁻¹ / Real.sqrt ((K.flow.connection t).aF (C.cover p)) ≤ p.2) :
    ∃ N : amh K t epsilon, N.center = C.cover p := by
  obtain ⟨hR, a, ha⟩ := C.eR8 ht p
  exact ⟨C.dS7 ht hε aHu p hR a ha hp, rfl⟩
end PoincareMT.ais
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
def o90 (K : oz 3 M) {t epsilon l8 : ℝ}
    (hepsilon : 0 < epsilon) (ap3 : 0 < l8)
    (cQ : l8 ≤ 1 / 200) (hle : epsilon ≤ l8)
    (awx : ∀ x : M, ∃ N : amh K t epsilon, N.center = x) :
    avV (K.flow.metric t) := {
  epsilon := epsilon
  epsilon_pos := hepsilon
  bIU := l8
  cgC := ap3
  ca8 := cQ
  aBZ := hle
  aan := 1
  axN := by norm_num
  X := Set.univ
  bho := isConnected_univ
  vP := Set.range (fun N : amh K t epsilon => N.adU)
  caps := ∅
  cAT := by
    intro x _
    obtain ⟨N, hN⟩ := awx x
    exact Or.inl ⟨N.adU, ⟨N, rfl⟩, N.bhz.trans hN⟩
  aR8 := by
    rintro _ ⟨N, rfl⟩
    exact N.aZU
  aPS := by simp
  bFU := by simp }
theorem v6p (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qe M] [Qg M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
        (K : oz 3 M) {t epsilon : ℝ},
        t ≤ 0 → 0 < epsilon → epsilon ≤ l8 →
        ¬ Qi (Set.univ : Set M) →
        (∀ x : M, ∃ N : amh K t epsilon, N.center = x) →
        Nonempty (lB9 K t epsilon) := by
  obtain ⟨l8, hpos, cQ, ahv⟩ := P.fSk
  refine ⟨l8, hpos, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K t epsilon ht hepsilon hle amp awx
  let H := o90 K hepsilon hpos cQ hle awx
  obtain ⟨conclusion⟩ := ahv (K.flow.metric t) H hle rfl
  rcases conclusion.o91 (K.complete t ht) amp with
    ⟨iG, he, oL⟩ | ⟨iG, oL, hcap, he, hconstant⟩
  · exact ⟨{
      agF := ht
      epsilon_pos := hepsilon
      iG := iG
      fjL := fun x => by
        obtain ⟨N, hN⟩ := awx x
        exact ⟨N, hN, by simp only [oL, Set.mem_univ]⟩
      iG_epsilon := he
      aCZ_univ := oL }⟩
  · exact (not_le_of_gt iG.cap.gCC hconstant).elim
end PoincareMT.aFB
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFS
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz 3 M} {p x : M} {b epsilon C : ℝ}
def v6f (A : aFS K p b) (hb : b ≤ 0)
    (N : d93 A.target 0 x epsilon C) : d93 K b x epsilon C where
  agF := hb
  cap := A.bTB N.cap
  aaX := by simpa only [v6m] using N.aaX
  eOI := by simpa only [o9U] using N.eOI
  a9U := A.v6n N.cap
  contains := by simpa only [lCv] using N.contains
def v6h
    (A : aFS K p b) (hb : b ≤ 0)
    (N : gCy A.target 0 epsilon) :
    gCy K b epsilon := by
  letI := N.imx
  letI := N.imy
  letI := N.imA
  refine { N with
    agF := hb
    scale := N.scale * A.scale
    iO := mul_pos N.iO A.iO
    comparison := ?_ }
  have heq : fSo (K.flow.metric b) (N.scale * A.scale)
      N.identification = fSo (A.target.flow.metric 0)
        N.scale N.identification := by
    funext z a
    simp only [fSo, A.ahN, zero_div, add_zero]
    ring
  simpa only [heq] using N.comparison
end PoincareMT.aFS
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qg M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M} {C : ℝ}
def dcp (C : ℝ) : ℝ := C + C ^ (1 / 2 : ℝ) + 1
private theorem pcg (hC : 0 < C) :
    C < dcp C := by
  have hpow := Real.rpow_pos_of_pos hC (1 / 2 : ℝ)
  dsimp [dcp]
  linarith
theorem fjE.wax
    (N : fjE K C) (hC : 0 < C)
    (afe : Continuous (K.flow.connection 0).aF)
    (hscalar : ∀ x, 0 < (K.flow.connection 0).aF x) :
    Nonempty (d94 K 0 (dcp C)) := by
  let R := (K.flow.connection 0).aF
  let s := fun x => R x ^ (-1 / 2 : ℝ)
  have hs : Continuous s := afe.rpow_const (fun x => Or.inl (hscalar x).ne')
  obtain ⟨p, _, hp⟩ := N.compact.exists_isMaxOn Set.univ_nonempty afe.continuousOn
  obtain ⟨q, _, hq⟩ := N.compact.exists_isMaxOn Set.univ_nonempty hs.continuousOn
  obtain ⟨r, _, hr⟩ := N.compact.exists_isMinOn Set.univ_nonempty hs.continuousOn
  have pch : fjK (K.flow.metric 0) (K.flow.connection 0) = R p := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨p, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hp (Set.mem_univ x)⟩
  have waz : sSup (Set.range s) = s q := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨q, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hq (Set.mem_univ x)⟩
  have hsinf : sInf (Set.range s) = s r := by
    apply IsLeast.csInf_eq
    exact ⟨⟨r, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hr (Set.mem_univ x)⟩
  have hCC := pcg hC
  have hCp := hC.trans hCC
  have hinv : (dcp C)⁻¹ ≤ C ^ (-1 / 2 : ℝ) := by
    have kF : 0 < C ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hC _
    have hle : C ^ (1 / 2 : ℝ) ≤ dcp C := by
      dsimp [dcp]
      linarith
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hC.le]
    exact inv_anti₀ kF hle
  refine ⟨{
    agF := le_rfl
    an2 := hCp
    compact := N.compact
    topology := N.topology
    positive := N.positive
    c1T := pch ▸ hscalar p
    gCx := ?_
    bIJ := ?_
    bvH := ?_
  }⟩
  · refine ⟨C⁻¹, (inv_lt_inv₀ hCp hC).mpr hCC, fun x a b ha hb hab => ?_⟩
    rw [pch]
    exact (N.fSh p x a b ha hb hab).1.le
  · change (dcp C)⁻¹ * sSup (Set.range s) < _
    rw [waz]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hinv
      (Real.rpow_nonneg (hscalar q).le _)) (N.bIJ q)
  · change _ < dcp C * sInf (Set.range s)
    rw [hsinf]
    exact (N.bvH r).trans_le (mul_le_mul_of_nonneg_right hCC.le
      (Real.rpow_nonneg (hscalar r).le _))
theorem v6j
    (P : aXn.{u}) (K : oz 3 M)
    {epsilon C : ℝ} (hepsilon : 0 < epsilon) (hC : 0 < C)
    (N : cbz K epsilon C)
    (d95 : ¬ Nonempty (bvY K)) (x : M) :
    c1U K 0 x epsilon (dcp C) := by
  have hCC := (pcg hC).le
  have hcap (cap : dcn K 0 epsilon C)
      (aeS : cap.cap.connection = K.flow.connection 0) (hx : x ∈ cap.cap.core) :
      c1U K 0 x epsilon (dcp C) := by
    exact .cap {
      agF := le_rfl
      cap := cap.cap
      aaX := cap.aPS
      eOI := cap.aan.trans hCC
      a9U := aeS
      contains := hx
    }
  cases N with
  | round hr _ => exact pci K hr hepsilon _ 0 le_rfl x
  | gCt hg =>
    have hs : ∀ y, 0 < (K.flow.connection 0).aF y := by
      intro y
      obtain ⟨A⟩ := P.normalization M K y 0 le_rfl
      exact A.baS ▸ A.iO
    obtain ⟨Q⟩ := hg.wax hC
      (P.acO 3 M _ _).atH.continuous hs
    exact .component Q
  | eR0 iG _ _ aR7 =>
    rcases aR7 x with fO | kJ | ⟨b9, ach⟩
    · exact hcap iG.as9 iG.o9N fO
    · exact hcap iG.azi iG.o9O kJ
    · exact .b9 b9 ach
  | gCu iG _ _ aR7 =>
    rcases aR7 x with lP | ⟨b9, ach⟩
    · exact hcap iG.cap iG.lCl lP
    · exact .b9 b9 ach
  | gCv _ iG aR7 =>
    rcases aR7 x with lP | ⟨b9, ach⟩
    · exact hcap iG.cap iG.lCl lP
    · exact .b9 b9 ach
  | cSl _ iG =>
    obtain ⟨b9, ach, _⟩ := iG.fjL x
    exact .b9 b9 ach
  | fjG model => exact (d95 ⟨model⟩).elim
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.cBs
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance (C : d5.{0} 3) : Qh C.carrier :=
  connectedSpace_iff_univ.mpr C.connected
theorem lDB
    (S : dS5.{u}) {kappa : ℝ} (aaS : 0 < kappa)
    (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : awl kappa,
      ∀ x ∈ (B.flow.flow.metric 0).ball B.base r,
        (B.flow.flow.connection 0).aF x ≤ C := by
  classical
  by_contra h
  push Not at h
  have hbad : ∀ n : ℕ, ∃ B : awl kappa,
      ∃ x : B.carrier.carrier, x ∈ (B.flow.flow.metric 0).ball B.base r ∧
        (n : ℝ) + 1 < (B.flow.flow.connection 0).aF x := by
    intro n
    exact h ((n : ℝ) + 1) (by positivity)
  choose B x hx hR using hbad
  let seq : ami kappa := ⟨aaS, B⟩
  obtain ⟨T⟩ := S.cSn ⟨kappa, aaS, seq⟩
  obtain ⟨C, _, hC⟩ := T.lEN r hr
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hb := hC n (x n) (hx n)
  have hnR := hR n
  change ((B n).flow.flow.connection 0).aF (x n) ≤ C at hb
  linarith
end PoincareMT.cBs
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.cBs
theorem wcm (S : dS5.{u})
    {M : Type u} [Qa M]
    [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [Qe M] [Qg M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qh M]
    (K : oz 3 M) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0)
    (p : M) (r : ℝ) :
    (K.flow.metric s).ball p r ⊆ (K.flow.metric t).ball p r := by
  have d7 (x : M) (v : Qd (𝓡 3) x) :
      (K.flow.metric t).inner x v v ≤ (K.flow.metric s).inner x v v := by
    have hm : AntitoneOn (fun a => (K.flow.metric a).inner x v v) (Iic 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
        (fun a ha => (K.flow.equation a ha x v v).continuousWithinAt)
        (f' := fun a => -2 * (K.flow.connection a).e4 x v v)
      · intro a ha
        exact (K.flow.equation a (interior_subset ha) x v v).mono interior_subset
      · intro a ha
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          ((K.flow.connection a).aH9
            (S.acO 3 M _ _) x
            (K.au2 a
              (show a ∈ Iic (0 : ℝ) from interior_subset ha) x) v).1
    exact hm (hst.trans ht) ht hst
  have hdist := RiemannianMetric.bSm
    (K.flow.metric s) (K.flow.metric t) (F := id) contMDiff_id
    (C := 1) zero_lt_one (fun x v => by simpa using d7 x v)
  intro x hx
  exact lt_of_le_of_lt (by simpa using hdist p x) hx
theorem wcn
    (S : dS5.{u}) (L : ℝ) (hL : 0 < L) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        [Qe M] [Qg M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qh M],
        ∀ (K : oz 3 M) (p : M),
          (∀ x ∈ (K.flow.metric 0).ball p 1,
            (K.flow.connection 0).aF x ≤ L) →
          (K.flow.connection 0).aah k p ≤ D := by
  obtain ⟨D, hD, axL⟩ :=
    jyD 3 k L L 1 hL hL (by norm_num)
  refine ⟨D, hD, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p hscalar
  have hshift : (fun s : ℝ => s + (-1)) '' Icc 0 1 ⊆ Iic 0 := by
    rintro _ ⟨s, hs, rfl⟩
    change s + (-1) ≤ 0
    linarith [hs.2]
  have hnontrivial : (Icc (0 : ℝ) 1).Nontrivial :=
    ⟨0, by norm_num, 1, by norm_num, by norm_num⟩
  let F := K.flow.translate (-1) hshift ordConnected_Icc hnontrivial
  have hcompact : Qi (closure ((F.metric 0).ball p 1)) := by
    change IsCompact (closure ((K.flow.metric (0 + (-1))).ball p 1))
    exact (K.flow.metric (0 + (-1))).aLd
      (K.complete _ (by norm_num)) p 1
  have kq : ∀ s ∈ Icc 0 1, ∀ x ∈ (F.metric 0).ball p 1,
      (F.connection s).iQ x ≤ L := by
    intro s hs x hx
    have ajL : x ∈ (K.flow.metric (-1)).ball p 1 := by
      simpa only [F, bY.translate, zero_add] using hx
    have amE := wcm S K (by norm_num : (-1 : ℝ) ≤ 0) le_rfl p 1 ajL
    exact (S.bmQ M K (s + (-1)) 0
      (by linarith [hs.2]) le_rfl x).trans (hscalar x amE)
  have hp : p ∈ (F.metric 0).ball p (1 / 2) := by
    change (F.metric 0).edist p p < ENNReal.ofReal (1 / 2)
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
    positivity
  have hb := axL M 1 (by norm_num) (by rw [div_self hL.ne']) F p hcompact kq
    1 (by norm_num) p hp
  change (K.flow.connection (1 + (-1))).aah k p ≤
    D / (1 : ℝ) ^ ((k : ℝ) / 2) at hb
  rw [show (1 : ℝ) + (-1) = 0 by norm_num, Real.one_rpow, div_one] at hb
  exact hb
end PoincareMT.cBs
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T2Space M] [T3Space M]
omit [Qe M] [Qg M] [T2Space M] [T3Space M] in
private theorem wco
    (g : RiemannianMetric 3 M) (D : aO g) (x : M)
    (v : Qd (𝓡 3) x) (hv : g.inner x v v = 1) :
    |mvfderiv (𝓡 3) D.aF x v| ≤ aje g D x := by
  apply le_csSup (s := Set.range (fun w :
    {w : Qd (𝓡 3) x // g.inner x w w = 1} =>
      |mvfderiv (𝓡 3) D.aF x w.1|)) ?_ ⟨⟨v, hv⟩, rfl⟩
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  refine ⟨‖mvfderiv (𝓡 3) D.aF x‖, ?_⟩
  rintro _ ⟨w, rfl⟩
  have hw : ‖w.1‖ = 1 := by
    rw [norm_eq_sqrt_real_inner]
    change Real.sqrt (g.inner x w.1 w.1) = 1
    rw [w.2, Real.sqrt_one]
  simpa only [Real.norm_eq_abs, hw, mul_one] using
    (mvfderiv (𝓡 3) D.aF x).le_opNorm w.1
variable [SecondCountableTopology M] [Qh M]
  {K : oz 3 M} {p : M} {b : ℝ}
namespace aFS
theorem lEw (N : aFS K p b)
    {B : ℝ} (hB : 0 ≤ B)
    (oR : aje (N.target.flow.metric 0)
      (N.target.flow.connection 0) p ≤ B) :
    aje (K.flow.metric b) (K.flow.connection b) p ≤
      B * (K.flow.connection b).aF p ^ (3 / 2 : ℝ) := by
  have hq : 0 < Real.sqrt N.scale := Real.sqrt_pos.mpr N.iO
  have hfun : (K.flow.connection b).aF =
      fun x => N.scale * (N.target.flow.connection 0).aF x := by
    funext x
    have h := N.scalar_eq 0 le_rfl x
    calc
      _ = (K.flow.connection (b + 0 / N.scale)).aF x :=
        congrArg (fun t => (K.flow.connection t).aF x) (by simp)
      _ = _ := by simpa only [mul_comm] using ((eq_div_iff N.iO.ne').mp h).symm
  have hpow : N.scale ^ (3 / 2 : ℝ) = N.scale * Real.sqrt N.scale := by
    calc
      _ = N.scale ^ (1 + 1 / 2 : ℝ) := by norm_num
      _ = _ := by rw [Real.rpow_add N.iO, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [← N.baS, hpow]
  unfold aje
  by_cases hne : (Set.range (fun v :
      {v : Qd (𝓡 3) p // (K.flow.metric b).inner p v v = 1} =>
        |mvfderiv (𝓡 3) (K.flow.connection b).aF p v.1|)).Nonempty
  · apply csSup_le hne
    rintro _ ⟨v, rfl⟩
    let w : Qd (𝓡 3) p := (Real.sqrt N.scale)⁻¹ • v.1
    have hw : (N.target.flow.metric 0).inner p w w = 1 := by
      rw [N.ahN]
      simp only [zero_div, add_zero, w, map_smul, smul_apply, smul_eq_mul, v.2]
      have hs := Real.sq_sqrt N.iO.le
      field_simp
      nlinarith
    have hd : mvfderiv (𝓡 3) (K.flow.connection b).aF p v.1 =
        (N.scale * Real.sqrt N.scale) *
          mvfderiv (𝓡 3) (N.target.flow.connection 0).aF p w := by
      rw [hfun, bsq]
      simp only [w, map_smul, smul_eq_mul]
      field_simp
    change |mvfderiv (𝓡 3) (K.flow.connection b).aF p v.1| ≤ _
    rw [hd, abs_mul, abs_of_pos (mul_pos N.iO hq)]
    calc
      _ ≤ (N.scale * Real.sqrt N.scale) * B :=
        mul_le_mul_of_nonneg_left
          ((wco _ _ p w hw).trans oR)
          (mul_nonneg N.iO.le hq.le)
      _ = _ := mul_comm _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact mul_nonneg hB (mul_nonneg N.iO.le hq.le)
theorem wcp (N : aFS K p b)
    (hb : b ≤ 0) {d d' : ℝ}
    (hd : Qm (fun s => (K.flow.connection s).aF p)
      d (Set.Iic 0) b)
    (hd' : Qm (fun s => (N.target.flow.connection s).aF p)
      d' (Set.Iic 0) 0) :
    d = N.scale ^ 2 * d' := by
  have lB : Qm (fun s : ℝ => b + s / N.scale)
      (1 / N.scale) (Set.Iic 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).div_const N.scale).const_add b).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun s : ℝ => b + s / N.scale) (Set.Iic 0) (Set.Iic 0) := by
    intro s hs
    exact add_nonpos hb (div_nonpos_of_nonpos_of_nonneg hs N.iO.le)
  have feI := (hd.comp_of_eq 0 lB hmaps (by simp)).div_const N.scale
  have htarget : Qm
      (fun s => (N.target.flow.connection s).aF p)
      (d * (1 / N.scale) / N.scale) (Set.Iic 0) 0 :=
    feI.congr_of_mem (fun s hs => N.scalar_eq s hs p) (by simp)
  have heq := (uniqueDiffOn_Iic (0 : ℝ) 0 (by simp)).eq_deriv (Set.Iic 0) htarget hd'
  field_simp [N.iO.ne'] at heq
  nlinarith
theorem eR9 (N : aFS K p b)
    (S : dS5.{u}) (hb : b ≤ 0) {B : ℝ}
    (hderiv : |(N.target.flow.connection 0).laplacian
        (N.target.flow.connection 0).aF p +
        2 * (N.target.flow.connection 0).z6 p| ≤ B) :
    |(K.flow.connection b).laplacian (K.flow.connection b).aF p +
        2 * (K.flow.connection b).z6 p| ≤
      B * (K.flow.connection b).aF p ^ 2 := by
  rw [N.wcp hb
    (S.ay4 M (Set.Iic 0) K.flow b hb p)
    (S.ay4 M (Set.Iic 0) N.target.flow 0 (by simp) p),
    abs_mul, abs_of_nonneg (sq_nonneg N.scale), ← N.baS]
  exact (mul_le_mul_of_nonneg_left hderiv (sq_nonneg N.scale)).trans_eq (mul_comm _ _)
theorem wcq (N : aFS K p b)
    (S : dS5.{u}) (hb : b ≤ 0) {B : ℝ}
    (hderiv : |(N.target.flow.connection 0).laplacian
        (N.target.flow.connection 0).aF p +
        2 * (N.target.flow.connection 0).z6 p| ≤ B) :
    ∃ d : ℝ,
      Qm (fun s => (K.flow.connection s).aF p)
        d (Set.Iic 0) b ∧
      |d| ≤ B * (K.flow.connection b).aF p ^ 2 :=
  ⟨_, S.ay4 M (Set.Iic 0) K.flow b hb p,
    N.eR9 S hb hderiv⟩
end aFS
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
private theorem pdE
    {g : RiemannianMetric 3 M} (D : aO g) (aeV : cSt D) :
    ∃ r : ℝ, 0 < r ∧ (∀ x, D.aF x = 6 * r) ∧
      ∀ x, ∀ v w : Qd (𝓡 3) x, D.e4 x v w = 2 * r * g.inner x v w := by
  obtain ⟨r, hr, kq⟩ := aeV
  have hsec (x : M) (v w : Qd (𝓡 3) x)
      (acN : g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 ≠ 0) :
      D.oH x v w = r := by
    unfold aO.oH
    rw [kq]
    exact mul_div_cancel_right₀ r acN
  refine ⟨r, hr, fun x => ?_, fun x v w => ?_⟩
  · convert D.e9d x r (hsec x) using 1
    norm_num
  · convert D.eHF x r (hsec x) v w using 1
    norm_num
theorem wct
    {g : RiemannianMetric 3 M} (D : aO g)
    (aeV : cSt D) (x : M) : aje g D x = 0 := by
  obtain ⟨r, _, hscalar, _⟩ := pdE D aeV
  have heq : D.aF = fun _ => 6 * r := funext hscalar
  unfold aje
  rw [heq]
  simp only [mvfderiv_const]
  rcases isEmpty_or_nonempty {v : Qd (𝓡 3) x // g.inner x v v = 1} with h | h
  · rw [Set.range_eq_empty_iff.mpr h]
    exact Real.sSup_empty
  · simp
theorem wcu
    {g : RiemannianMetric 3 M} (D : aO g)
    (hD : D.adt) (aeV : cSt D) (x : M) :
    |D.laplacian D.aF x + 2 * D.z6 x| ≤
      2 * D.aF x ^ 2 := by
  obtain ⟨r, hr, hscalar, awc⟩ := pdE D aeV
  have heq : D.aF = fun _ => 6 * r := funext hscalar
  have ab7 : D.laplacian D.aF x = 0 := by
    rw [heq]
    simp [aO.laplacian, aO.k8,
      aO.axg, mvfderiv_const]
  have m5 : ∀ v : Qd (𝓡 3) x, 0 ≤ D.e4 x v v := by
    let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    intro v
    rw [awc]
    change 0 ≤ 2 * r * inner ℝ v v
    exact mul_nonneg (by positivity) real_inner_self_nonneg
  have hnorm := D.dDg hD x m5
  have bz3 : 0 ≤ D.z6 x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [ab7, zero_add, abs_of_nonneg (mul_nonneg (by norm_num) bz3)]
  linarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.d9
variable {M : Type*} [Qa M] [T3Space M]
  [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qg M] {g : RiemannianMetric 3 M}
theorem whV
    (N : d9 g) (D : aO g) (A : Set M)
    {f : M → ℝ} {L σ : ℝ} {ψ : ℝ → ℝ}
    (hL : 0 < L) (hLe : L ≤ N.epsilon⁻¹)
    (ayi : (σ = -1 ∧ ψ = bd1 L) ∨
      (σ = 1 ∧ ψ = fun s => 1 - bd1 L s))
    (lZ : ∀ᵐ x ∂(g.e6.restrict N.carrier),
      (N.dD x).2 ∈ Ioo (-L) L →
      ∃ a : Qd (𝓡 3) x,
        g.cV x (σ • D.gradient f x - a) ≤ 1 / 4 ∧
        mvfderiv (𝓡 3) (fun y => (N.dD y).2) x a = N.scale⁻¹)
    (hI : IntegrableOn (fun x => mvfderiv (𝓡 3) f x
      (D.gradient (N.aLr A ψ) x)) N.carrier g.e6) :
    (N.scale * Real.sqrt (1 - N.epsilon)) ^ 3 *
      (cbJ.toReal *
        (N.scale⁻¹ - (1 / 4 : ℝ) / (N.scale * Real.sqrt (1 - N.epsilon)))) ≤
      -(∫ x in N.carrier, mvfderiv (𝓡 3) f x
        (D.gradient (N.aLr A ψ) x) ∂g.e6) := by
  have yT : 0 < Real.sqrt (1 - N.epsilon) :=
    Real.sqrt_pos.mpr (by linarith [N.aiJ])
  have ae6E : Real.sqrt (1 - N.epsilon) ^ 2 = 1 - N.epsilon :=
    Real.sq_sqrt (by linarith [N.aiJ])
  have ae6F : 1 / 2 ≤ Real.sqrt (1 - N.epsilon) := by
    nlinarith [N.aiJ, sq_nonneg (Real.sqrt (1 - N.epsilon) - 1 / 2)]
  have hκ : 0 ≤ N.scale⁻¹ - (1 / 4 : ℝ) / (N.scale * Real.sqrt (1 - N.epsilon)) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (mul_pos N.iO yT)).mpr
    rw [← mul_assoc, inv_mul_cancel₀ N.iO.ne', one_mul]
    linarith
  have heq : (fun x => σ * mvfderiv (𝓡 3) f x
      (D.gradient (N.boK (bd1 L)) x))
      =ᵐ[g.e6.restrict N.carrier]
      fun x => -mvfderiv (𝓡 3) f x (D.gradient (N.aLr A ψ) x) := by
    filter_upwards [ae_restrict_mem N.rO.measurableSet] with x hx
    rcases ayi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [N.lF2 D A
        (c19 L) hx, neg_one_mul]
    · rw [N.lF3 D A
        (c19 L) hx, map_neg, neg_neg, one_mul]
  have hbase : IntegrableOn (fun x => σ * mvfderiv (𝓡 3) f x
      (D.gradient (N.boK (bd1 L)) x))
      N.carrier g.e6 := hI.neg.congr heq.symm
  have h := N.wiU
    D hL hLe hκ lZ hbase
  rwa [integral_congr_ae heq, integral_neg] at h
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.pf6
private theorem wjm
    {r ε A : ℝ} (hr : 0 < r) (hε : 0 < ε) (aHu : ε < 1 / 2)
    (hA : 0 ≤ A) :
    A * r ^ 2 / 8 ≤ (r * Real.sqrt (1 - ε)) ^ 3 *
      (A * (r⁻¹ - (1 / 4 : ℝ) / (r * Real.sqrt (1 - ε)))) := by
  let a := Real.sqrt (1 - ε)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have ct3 : 1 / 2 ≤ a := by nlinarith [sq_nonneg (a - 1 / 2)]
  have xg : 1 / 8 ≤ a ^ 2 * (a - 1 / 4) := by
    have := mul_le_mul (show (1 / 2 : ℝ) ≤ a ^ 2 by linarith)
      (show (1 / 4 : ℝ) ≤ a - 1 / 4 by linarith)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (sq_nonneg a)
    norm_num at this
    exact this
  change A * r ^ 2 / 8 ≤ (r * a) ^ 3 * (A * (r⁻¹ - (1 / 4 : ℝ) / (r * a)))
  have heq : (r * a) ^ 3 * (A * (r⁻¹ - (1 / 4 : ℝ) / (r * a))) =
      A * r ^ 2 * (a ^ 2 * (a - 1 / 4)) := by
    field_simp
  rw [heq]
  have := mul_le_mul_of_nonneg_left xg (mul_nonneg hA (sq_nonneg r))
  linarith
private theorem wjn
    {r ε A : ℝ} (hr : 0 < r) (hε : 0 < ε) (aHu : ε < 1 / 2)
    (hA : 0 ≤ A) :
    (r * Real.sqrt (1 + ε)) ^ 3 *
      (A * (r * Real.sqrt (1 - ε))⁻¹) ≤ 8 * A * r ^ 2 := by
  let a := Real.sqrt (1 - ε)
  let b := Real.sqrt (1 + ε)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have ct3 : 1 / 2 ≤ a := by nlinarith [sq_nonneg (a - 1 / 2)]
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
  have g7I : b ≤ 2 := by nlinarith [sq_nonneg (b - 2)]
  have hb3 : b ^ 3 ≤ 4 := by
    calc
      b ^ 3 = b ^ 2 * b := by ring
      _ ≤ 2 * 2 := mul_le_mul (by linarith) g7I hb (by norm_num)
      _ = 4 := by norm_num
  have xg : b ^ 3 / a ≤ 8 := (div_le_iff₀ ha).mpr (by linarith)
  change (r * b) ^ 3 * (A * (r * a)⁻¹) ≤ 8 * A * r ^ 2
  have heq : (r * b) ^ 3 * (A * (r * a)⁻¹) = A * r ^ 2 * (b ^ 3 / a) := by
    field_simp
  rw [heq]
  have := mul_le_mul_of_nonneg_left xg (mul_nonneg hA (sq_nonneg r))
  linarith
theorem wjo
    {r₁ r₂ ε₁ ε₂ A F₁ F₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hε₁ : 0 < ε₁) (lF0 : ε₁ < 1 / 2)
    (hε₂ : 0 < ε₂) (wjp : ε₂ < 1 / 2) (hA : 0 < A)
    (jG : (r₁ * Real.sqrt (1 - ε₁)) ^ 3 *
      (A * (r₁⁻¹ - (1 / 4 : ℝ) / (r₁ * Real.sqrt (1 - ε₁)))) ≤ -F₁)
    (acM : 0 ≤ F₁ - F₂)
    (j4 : |F₂| ≤ (r₂ * Real.sqrt (1 + ε₂)) ^ 3 *
      (A * (r₂ * Real.sqrt (1 - ε₂))⁻¹)) :
    r₁ / 8 ≤ r₂ := by
  have ajC : A * r₁ ^ 2 / 8 ≤ 8 * A * r₂ ^ 2 :=
    (wjm hr₁ hε₁ lF0 hA.le).trans
      (jG.trans ((show -F₁ ≤ -F₂ by linarith).trans
        ((neg_le_abs F₂).trans (j4.trans
          (wjn hr₂ hε₂ wjp hA.le)))))
  have hsq : r₁ ^ 2 ≤ 64 * r₂ ^ 2 := by
    apply le_of_mul_le_mul_left (a := A) _ hA
    nlinarith [ajC]
  have aj7 : r₁ ≤ 8 * r₂ :=
    (sq_le_sq₀ hr₁.le (by positivity)).mp (by nlinarith [hsq])
  linarith
end PoincareMT.pf6
namespace PoincareMT.d9
variable {M : Type*} [Qo M] [T3Space M] [Qh M]
  [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qg M] {g : RiemannianMetric 3 M}
theorem whW
    (N₁ N₂ : d9 g) (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : Poincare.Riemannian.ayY.a3Q ray)
    (A₁ A₂ : Set M) (ψ₁ : ℝ → ℝ) {ψ₂ : ℝ → ℝ}
    {L₂ : ℝ} (hL₂ : 0 < L₂) (lF1 : L₂ ≤ N₂.epsilon⁻¹)
    (hψ₂ : ψ₂ = bd1 L₂ ∨
      ψ₂ = fun s => 1 - bd1 L₂ s)
    (hI₂ : IntegrableOn (fun x => mvfderiv (𝓡 3)
      (Poincare.Riemannian.ayY.aiH ray) x
      (D.gradient (N₂.aLr A₂ ψ₂) x)) N₂.carrier g.e6)
    (jG : (N₁.scale * Real.sqrt (1 - N₁.epsilon)) ^ 3 *
      (cbJ.toReal *
        (N₁.scale⁻¹ - (1 / 4 : ℝ) / (N₁.scale * Real.sqrt (1 - N₁.epsilon)))) ≤
      -(∫ x in N₁.carrier, mvfderiv (𝓡 3)
        (Poincare.Riemannian.ayY.aiH ray) x
        (D.gradient (N₁.aLr A₁ ψ₁) x) ∂g.e6))
    (acM : 0 ≤
      (∫ x in N₁.carrier, mvfderiv (𝓡 3) (Poincare.Riemannian.ayY.aiH ray) x
        (D.gradient (N₁.aLr A₁ ψ₁) x) ∂g.e6) -
      (∫ x in N₂.carrier, mvfderiv (𝓡 3) (Poincare.Riemannian.ayY.aiH ray) x
        (D.gradient (N₂.aLr A₂ ψ₂) x) ∂g.e6)) :
    N₁.scale / 8 ≤ N₂.scale := by
  exact pf6.wjo N₁.iO N₂.iO
    N₁.epsilon_pos N₁.aiJ N₂.epsilon_pos N₂.aiJ
    pfW jG acM
    (N₂.wjq D hc hdist acX
      A₂ hL₂ lF1 hψ₂ hI₂)
end PoincareMT.d9
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
  (G : adL S)
theorem mdB
    {t r C : ℝ} (ht : t ∈ Ioo T' T)
    (hcomplete : G.f9.aio (G.m4.w9 t))
    (p : G.f9.carrier) (hr : 0 < r) (hC : 1 < C) :
    ∀ᶠ k in atTop,
      ((S.flow (G.subsequence k)).w9 t).ball ((G.embedding k).toFun (t, p)).2 r ⊆
        (fun x => ((G.embedding k).toFun (t, x)).2) '' (G.m4.w9 t).ball p (C * r) := by
  let g := G.m4.w9 t
  let R := C * r + 1
  have hCp : 0 < C := zero_lt_one.trans hC
  have hR : 0 < R := by dsimp [R]; positivity
  have hcompact : Qi (closure (g.ball p R)) :=
    g.aLd hcomplete p R
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  filter_upwards [G.dF3 hcompact ht hC,
    eventually_ge_atTop j] with k hk hjk
  let h := (S.flow (G.subsequence k)).w9 t
  let e := (G.embedding k).baT (G.ae9 k) ht
  have hsource : closure (g.ball p R) ⊆ e.source := hj.trans (G.auQ hjk)
  have he : ∀ x ∈ e.source, Qr (𝓡 n) (𝓡 n) ∞ e x :=
    fun x hx => (G.embedding k).aVQ (G.ae9 k) ht hx
  have hei : ∀ y ∈ e.target, Qr (𝓡 n) (𝓡 n) ∞ e.symm y := by
    rintro _ ⟨x, hx, rfl⟩
    exact (G.embedding k).cBx (G.ae9 k) ht hx
  have hed : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨fun x hx => (he x hx).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt,
      fun y hy => (hei y hy).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
  have hbound := g.cGW h e hed
    hsource (fun x hx v => (hk x hx v).2)
  exact g.dcr h e p hR hCp
    (by dsimp [R]; linarith) hcompact hsource
    (fun y hy => (hei y hy).of_le (by simp)) hbound
theorem qkN
    {t r C : ℝ} (ht : t ∈ Ioo T' T)
    (hcomplete : G.f9.aio (G.m4.w9 t))
    (p : G.f9.carrier) (hr : 0 < r) (hC : 1 < C) :
    ∀ᶠ k in atTop,
      ((S.flow (G.subsequence k)).w9 t).e6
          (((S.flow (G.subsequence k)).w9 t).ball ((G.embedding k).toFun (t, p)).2 r) ≤
        ENNReal.ofReal C ^ n * (G.m4.w9 t).e6
          ((G.m4.w9 t).ball p (C * r)) ∧
      (G.m4.w9 t).e6 ((G.m4.w9 t).ball p (r / C)) ≤
        ENNReal.ofReal C ^ n * ((S.flow (G.subsequence k)).w9 t).e6
          (((S.flow (G.subsequence k)).w9 t).ball ((G.embedding k).toFun (t, p)).2 r) := by
  let g := G.m4.w9 t
  let : EMetricSpace G.f9.carrier := G.f9.bck g
  let R := C * r + 1
  let V := g.ball p R
  have hCp : 0 < C := zero_lt_one.trans hC
  have hcompact : Qi (closure V) :=
    g.aLd hcomplete p R
  have hball (s : ℝ) : IsOpen (g.ball p s) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hV : IsOpen V := hball R
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  filter_upwards [G.dF3 hcompact ht hC,
    G.mdB ht hcomplete p hr hC,
    eventually_ge_atTop j] with k hk hcover hjk
  let h := (S.flow (G.subsequence k)).w9 t
  let e := (G.embedding k).baT (G.ae9 k) ht
  have hVe : V ⊆ e.source := subset_closure.trans (hj.trans (G.auQ hjk))
  have he : ∀ x ∈ e.source, Qr (𝓡 n) (𝓡 n) ∞ e x :=
    fun x hx => (G.embedding k).aVQ (G.ae9 k) ht hx
  have hei : ∀ y ∈ e.target, Qr (𝓡 n) (𝓡 n) ∞ e.symm y := by
    rintro _ ⟨x, hx, rfl⟩
    exact (G.embedding k).cBx (G.ae9 k) ht hx
  have hed : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨fun x hx => (he x hx).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt,
      fun y hy => (hei y hy).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
  have hf : ∀ x ∈ V, ∀ v : Qd (𝓡 n) x,
      h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ C * g.cV x v :=
    fun x hx v => (hk x (subset_closure hx) v).1
  have hb : ∀ x ∈ V, ∀ v : Qd (𝓡 n) x,
      g.cV x v ≤ C * h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) :=
    fun x hx v => (hk x (subset_closure hx) v).2
  have abo : g.ball p (C * r) ⊆ V := fun x hx =>
    hx.trans_le (ENNReal.ofReal_le_ofReal (by dsimp [R]; linarith))
  have cQ : g.ball p (r / C) ⊆ V := by
    intro x hx
    apply hx.trans_le (ENNReal.ofReal_le_ofReal ?_)
    have hdiv : r / C ≤ r := div_le_self hr.le hC.le
    have hmul : r ≤ C * r := by nlinarith
    dsimp [R]
    linarith
  constructor
  · apply (measure_mono hcover).trans
    exact g.ckW h e hV hVe
      (fun x hx => (he x hx).of_le (by simp) |>.contMDiffWithinAt) hCp hf
      (hball (C * r)).measurableSet abo
  · have himage : IsOpen (e '' g.ball p (r / C)) :=
      e.isOpen_image_of_subset_source (hball (r / C)) (cQ.trans hVe)
    have hinv := g.cGW h e hed hVe hb
    have hvol := h.ckW g e.symm
      (e.isOpen_image_of_subset_source hV hVe)
      (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hVe hx))
      (fun y hy => (hei y hy).of_le (by simp) |>.contMDiffWithinAt) hCp hinv
      himage.measurableSet (image_mono cQ)
    have wL : e.symm '' (e '' g.ball p (r / C)) = g.ball p (r / C) := by
      rw [image_image]
      exact Set.EqOn.image_eq_self (fun x hx => e.left_inv (hVe (cQ hx)))
    rw [wL] at hvol
    apply hvol.trans (mul_le_mul' le_rfl (measure_mono ?_))
    have hi := g.evj h e p hCp
      (cQ.trans hVe) (fun x hx => (he x hx).of_le (by simp))
      (fun x hx => hf x (cQ hx))
    change e '' g.ball p (r / C) ⊆ h.ball (e p) r
    simpa only [mul_div_cancel₀ _ hCp.ne'] using hi
theorem p5F
    {t r : ℝ} (ht : t ∈ Ioo T' T)
    (hcomplete : G.f9.aio (G.m4.w9 t))
    (p : G.f9.carrier) (hr : 0 < r) :
    Tendsto (fun k => ((S.flow (G.subsequence k)).w9 t).e6
      (((S.flow (G.subsequence k)).w9 t).ball ((G.embedding k).toFun (t, p)).2 r))
      atTop (𝓝 ((G.m4.w9 t).e6 ((G.m4.w9 t).ball p r))) := by
  apply Poincare.jK7 (r := r)
    (V := fun ρ => (G.m4.w9 t).e6 ((G.m4.w9 t).ball p ρ)) n
  · exact (G.m4.w9 t).jZ4
      hcomplete p hr
  · intro C hC
    exact (G.qkN ht hcomplete p hr hC).mono (fun _ h => h.1)
  · intro C hC
    exact (G.qkN ht hcomplete p hr hC).mono (fun _ h => h.2)
end PoincareMT.adL
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
structure axo {n : ℕ} {M : Type*} [Qa M]
    [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : ℝ → RiemannianMetric n M) (p : M) (T' T A R ρ a b : ℝ) (N : ℕ) where
  centre : Fin (N + 1) → M
  chart : Fin (N + 1) → Qj (𝓡 n) (𝓡 n)
    (Qb ℝ (Fin n)) M ∞
  dRd : centre 0 = p
  cRo : ∀ i, centre i ∈ (g 0).ball p A
  source : ∀ i, (chart i).source = Metric.ball 0 R
  target : ∀ i, (chart i).target = (g 0).ball (centre i) R
  map_zero : ∀ i, chart i 0 = centre i
  normalized : ∀ i, ∃ L : Qb ℝ (Fin n) ≃L[ℝ] Qb ℝ (Fin n),
    (∀ u v, (g 0).c7 (extChartAt (𝓡 n) (centre i)).symm
      (extChartAt (𝓡 n) (centre i) (centre i)) (L u) (L v) = inner ℝ u v) ∧
    HasFDerivAt (fun w => extChartAt (𝓡 n) (centre i) (chart i w))
      L.toContinuousLinearMap 0
  esT : ∀ i, ∀ w ∈ Metric.ball 0 R,
    (g 0).og (fun t => chart i (t • w))
      {t : ℝ | t • w ∈ Metric.ball 0 R}
  fNR : ∀ i, ∀ w ∈ Metric.ball 0 R,
    (g 0).edist (centre i) (chart i w) = ENNReal.ofReal ‖w‖
  coefficients : ∀ i, ∀ t ∈ Ioo T' T, ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ v,
    a * ‖v‖ ^ 2 ≤ (g t).c7 (chart i) x v v ∧
    (g t).c7 (chart i) x v v ≤ b * ‖v‖ ^ 2
  distances : ∀ i, ∀ x ∈ Metric.ball 0 (ρ / 2), ∀ y ∈ Metric.ball 0 (ρ / 2),
    Real.sqrt a * dist x y ≤ ((g 0).edist (chart i x) (chart i y)).toReal ∧
    ((g 0).edist (chart i x) (chart i y)).toReal ≤ Real.sqrt b * dist x y
  gxC : ∀ i, Qi ((chart i) '' Metric.closedBall 0 (ρ / 4))
  cover : (g 0).ball p A ⊆ ⋃ i, (chart i) '' Metric.closedBall 0 (ρ / 4)
namespace axo
def idI {n : ℕ} {M : Type*} [Qa M]
    [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : ℝ → RiemannianMetric n M} {p : M} {T' T A R ρ a b : ℝ} {N : ℕ}
    (C : axo g p T' T A R ρ a b N) (m : ℕ) (B : ℝ) : Prop :=
  ∀ i x, x ∈ Metric.closedBall 0 ρ →
    ‖iteratedFDeriv ℝ m ((g 0).c7 (C.chart i)) x‖ ≤ B
end axo
private theorem lWU {α : Type*} [Fintype α]
    (a : α) {N : ℕ} (hN : Fintype.card α ≤ N) :
    ∃ f : Fin (N + 1) → α, f 0 = a ∧ Function.Surjective f := by
  classical
  let : Nonempty α := ⟨a⟩
  let e : α ↪ Fin N :=
    { toFun := fun x => ⟨(Fintype.equivFin α x).val,
        (Fintype.equivFin α x).isLt.trans_le hN⟩
      inj' := fun x y h => (Fintype.equivFin α).injective
        (Fin.ext (congrArg (fun z : Fin N => z.val) h)) }
  refine ⟨Fin.cases a (Function.invFun e), rfl, ?_⟩
  intro x
  exact ⟨(e x).succ, Function.leftInverse_invFun e.injective x⟩
namespace axa
theorem zmf
    {n : ℕ} {T' T : ℝ} (H : axa n T' T)
    (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A) :
    ∃ R ρ a b : ℝ, 0 < ρ ∧ 2 * ρ < R ∧ 0 < a ∧ 0 < b ∧
      ∃ N : ℕ, ∀ᶠ k in atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
      Nonempty (axo F.w9 F.base T' T A R ρ a b N) := by
  classical
  obtain ⟨R, ρ, a, b, hρ, hρR, ha, hb, N, hcover⟩ :=
    H.zmj hn hA
  refine ⟨R, ρ, a, b, hρ, hρR, ha, hb, N, ?_⟩
  filter_upwards [hcover] with k hk
  let C := H.sequence.carrier k
  let F := H.sequence.flow k
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
  obtain ⟨S, hbase, hS, hN, Φ, hΦ, hdist, hcompact, hcover⟩ := hk
  obtain ⟨f, hf0, hf⟩ := lWU (⟨F.base, hbase⟩ : S)
    (by simpa only [Fintype.card_coe] using hN)
  choose hsource htarget hzero L hL hderiv ow ads hcoeff using hΦ
  have zmk : (F.w9 0).ball F.base A ⊆
      ⋃ i, (Φ (f i)) '' Metric.closedBall 0 (ρ / 4) := by
    intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨i, rfl⟩ := hf q
    exact mem_iUnion.mpr ⟨i, hq⟩
  dsimp only
  refine ⟨{
    centre := fun i => f i
    chart := fun i => Φ (f i)
    dRd := congrArg Subtype.val hf0
    cRo := fun i => hS (f i).property
    source := fun i => hsource (f i)
    target := fun i => htarget (f i)
    map_zero := fun i => hzero (f i)
    normalized := fun i => ⟨L (f i), hL (f i), hderiv (f i)⟩
    esT := fun i => ow (f i)
    fNR := fun i => ads (f i)
    coefficients := fun i => hcoeff (f i)
    distances := fun i => hdist (f i)
    gxC := fun i => hcompact (f i)
    cover := zmk }⟩
theorem zml
    {n : ℕ} {T' T : ℝ} (H : axa n T' T)
    (axL : bvE.{0})
    {A R ρ a b : ℝ} {N : ℕ} (hA : 0 < A) (hρ : 0 < ρ) (hρR : ρ < R) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
      ∀ C : axo F.w9 F.base T' T A R ρ a b N,
        C.idI m B := by
  obtain ⟨B, hB, hbound⟩ :=
    H.zl8
      axL hA hρ hρR m
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound] with k hk
  let C := H.sequence.carrier k
  let F := H.sequence.flow k
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
  dsimp only
  intro C i x hx
  obtain ⟨L, hL, hderiv⟩ := C.normalized i
  exact hk (C.centre i) (C.cRo i) L (C.chart i) (C.source i) (C.target i)
    (C.map_zero i) hL hderiv (C.esT i) x hx
end axa
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem u15 : ffZ.{u} := by
  intro g₀ D W T P mK hscalar K C H B A S initial ag7 aoN ari aPI bAs
  classical
  obtain ⟨cls⟩ := u17 H B A S initial mK
  let slice := b06 S initial cls.datum
  have aEL := lj8 S initial cls.datum
  have alR : ∀ (a b : Set.Icc (0 : ℝ) T) (hab : a.1 < b.1)
      (hJ : Disjoint D.flow.lG (Set.Ioc a.1 b.1)),
      bIH B (P.component a).basepoint (P.component b).basepoint
        (bAt (P.bhi a b hab hJ))
        (slice a).alpha (slice b).alpha := by
    intro a b hab hJ
    change bIH B _ _ _
      (b06 S initial cls.datum a).alpha
      (b06 S initial cls.datum b).alpha
    rw [cls.jAa a, cls.jAa b]
    exact cls.bhi a b hab hJ
  let X := u18 D W P K C H B A S ag7 ari aPI bAs
    hscalar slice aEL alR (esG cls)
  refine ⟨⟨X, {
    estimate := ?_
    oMo := ?_
    aPW_eq := ?_
    oMg := ?_
    b5T := ?_ }⟩⟩
  · apply u19 S X ag7 mK
    intro t ht hp hd hh eta jh s iJ aeP aw7 hJ
    obtain ⟨hpre, hpost⟩ := oMX cls t ht hp hd hh eta jh
      s iJ aeP aw7 hJ
    constructor
    · change bdN S.quotient
        ((esG cls t ht hp hd hh eta jh).transport
          s iJ aeP aw7 hJ).pre.metric (P.component s).basepoint
        ((esG cls t ht hp hd hh eta jh).transport
          s iJ aeP aw7 hJ).pre.alpha = _
      rw [hpre]
      rfl
    · change bdN S.quotient
        ((esG cls t ht hp hd hh eta jh).transport
          s iJ aeP aw7 hJ).post.metric (H.aEw t ht hp).child.basepoint
        ((esG cls t ht hp hd hh eta jh).transport
          s iJ aeP aw7 hJ).post.alpha = _
      rw [hpost]
      exact u2a H t ht hp (slice t)
  · constructor
    · intro a b ha hab hb hJ
      exact alR _ _ hab hJ
    · intro t ht hp hd hh eta jh s iJ aeP aw7 hJ
      obtain ⟨hpre, hpost⟩ := oMX cls t ht hp hd hh eta jh
        s iJ aeP aw7 hJ
      refine ⟨?_, ?_, ?_⟩
      · change HEq ((esG cls t ht hp hd hh eta jh).transport
          s iJ aeP aw7 hJ).pre.alpha (slice s).alpha
        rw [hpre]
      · change HEq ((esG cls t ht hp hd hh eta jh).transport
          s iJ aeP aw7 hJ).post.alpha (slice t).alpha
        rw [hpost]
        exact oMY H t ht hp (slice t)
      · exact ((esG cls t ht hp hd hh eta jh).transport
          s iJ aeP aw7 hJ).oMt
  · change (b06 S initial cls.datum (a7T P)).metric = _
    rw [lj9]
    rfl
  · change (b06 S initial cls.datum (a7T P)).alpha = _
    rw [lj9]
    rfl
  · exact u2b S initial cls.datum
end PoincareMT
end
section
noncomputable section
open Set Filter Poincare.air.alU
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
theorem wtM
    {n : ℕ} {M A : Type*} [TopologicalSpace M] [T3Space M]
    [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MetricSpace A] [CompactSpace A]
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (Φ : ℕ → A → M)
    (ads : ∀ᶠ k in atTop, ∀ x : A,
      a ≤ (g.edist p (Φ k x)).toReal / L k ∧ (g.edist p (Φ k x)).toReal / L k ≤ b)
    (hdist : TendstoUniformly
      (fun k => fun q : A × A => (g.edist (Φ k q.1) (Φ k q.2)).toReal / L k)
      (fun q => dist q.1 q.2) atTop) :
    letI := g.toMetricSpace
    let mK := g.a4u D hc hsec p
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
      (∀ k, 0 < L (σ k)) ∧
      (∀ k x, Φ (σ k) x ∈ bDd p (L (σ k)) a b) ∧
      ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
        ∃ ψ : ℕ → A → a4v mK a b,
          ∃ e : A → a4v mK a b,
            (∀ k x, a1S mK (L (σ k))
              ((1 / ((k : ℝ) + 1)) / 4) (Φ (σ k) x) (ψ k x)) ∧
            (∀ k (x y : bDd p (L (σ k)) a b)
              (z w : a4v mK a b),
              a1S mK (L (σ k)) ((1 / ((k : ℝ) + 1)) / 4) x z →
              a1S mK (L (σ k)) ((1 / ((k : ℝ) + 1)) / 4) y w →
              |(g.edist (x : M) (y : M)).toReal / L (σ k) - dist z w| <
                1 / ((k : ℝ) + 1)) ∧
            Isometry e ∧ TendstoUniformly ψ e (U : Filter ℕ) ∧
            ∀ z, (∀ ε > 0, ∀ᶠ k in atTop, ∃ x, dist (ψ k x) z < ε) → z ∈ range e := by
  classical
  let := g.toMetricSpace
  let := g.a0j hc
  let mK := g.a4u D hc hsec p
  let B := a4v mK a b
  let : CompactSpace B :=
    isCompact_iff_compactSpace.mp (lID mK a b)
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have bEN : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose R hR akM using fun k =>
    g.pkp D hc hsec p ha hab (hε k)
  have hchoose (k : ℕ) : ∃ j : ℕ, k ≤ j ∧ R k ≤ L j ∧
      ∀ x : A, a ≤ (g.edist p (Φ j x)).toReal / L j ∧
        (g.edist p (Φ j x)).toReal / L j ≤ b :=
    ((eventually_ge_atTop k).and ((hL.eventually_ge_atTop (R k)).and ads)).exists
  choose σ hσ hσR eSX using hchoose
  have evE : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  have hexists (k : ℕ) (x : A) : ∃ z : B,
      a1S mK (L (σ k)) (ε k / 4) (Φ (σ k) x) z :=
    (akM k (L (σ k)) (hσR k)).2.1 ⟨Φ (σ k) x, eSX k x⟩
  choose ψ hψ using hexists
  have eSY (k : ℕ) (x y : A) :
      |(g.edist (Φ (σ k) x) (Φ (σ k) y)).toReal / L (σ k) - dist (ψ k x) (ψ k y)| <
        ε k :=
    (akM k (L (σ k)) (hσR k)).2.2.2.2
      ⟨Φ (σ k) x, eSX k x⟩ ⟨Φ (σ k) y, eSX k y⟩
      (ψ k x) (ψ k y) (hψ k x) (hψ k y)
  have wtN : TendstoUniformly
      (fun k => fun q : A × A => dist (ψ k q.1) (ψ k q.2))
      (fun q => dist q.1 q.2) atTop := by
    rw [Metric.tendstoUniformly_iff] at hdist ⊢
    intro δ hδ
    have kF : 0 < δ / 2 := by positivity
    filter_upwards [evE.eventually (hdist (δ / 2) kF),
      bEN.eventually_lt_const kF] with k hk hεk q
    have yJ := eSY k q.1 q.2
    change dist (dist q.1 q.2) (dist (ψ k q.1) (ψ k q.2)) < δ
    calc
      _ ≤ dist (dist q.1 q.2)
          ((g.edist (Φ (σ k) q.1) (Φ (σ k) q.2)).toReal / L (σ k)) +
          dist ((g.edist (Φ (σ k) q.1) (Φ (σ k) q.2)).toReal / L (σ k))
            (dist (ψ k q.1) (ψ k q.2)) := dist_triangle _ _ _
      _ < δ := by
        have hq := hk q
        simp only [Real.dist_eq] at hq ⊢
        linarith
  obtain ⟨U, hU, e, he, hlim, hcover⟩ :=
    wtq ψ wtN
  exact ⟨σ, evE, (fun k => (hR k).trans_le (hσR k)), eSX,
    U, hU, ψ, e, hψ, (fun k => (akM k (L (σ k)) (hσR k)).2.2.2.2),
    he, hlim, hcover⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace Poincare.air.alU
variable {X : Type*} [Qo X] {p : X}
theorem wtb
    (mK : ap7 p) {L τ δ R : ℝ} (hL : 0 < L)
    (abE : ∀ r s : ℝ≥0, r ≤ R.toNNReal → s ≤ R.toNNReal →
      ∀ γ η : awm p,
        |dist (ai6 γ (r * L)) (ai6 η (s * L)) / L -
          dist (aZY mK (r, γ))
            (aZY mK (s, η))| < δ)
    {x y : X} {z w : AsymptoticCone p mK}
    (hxbound : dist p x / L ≤ R) (bgC : dist p y / L ≤ R)
    (hx : a1S mK L τ x z)
    (hy : a1S mK L τ y w) :
    |dist x y / L - dist z w| < 2 * τ + δ := by
  obtain ⟨γ, hγ, hx⟩ := hx
  obtain ⟨η, hη, hy⟩ := hy
  have htime (q : X) : ((dist p q / L).toNNReal : ℝ) * L = dist p q := by
    rw [Real.coe_toNNReal _ (div_nonneg dist_nonneg hL.le), div_mul_cancel₀ _ hL.ne']
  have yJ := abE (dist p x / L).toNNReal (dist p y / L).toNNReal
    (Real.toNNReal_mono hxbound) (Real.toNNReal_mono bgC) γ η
  rw [htime, htime, hγ, hη] at yJ
  have hsource : |dist x y / L - dist (ai6 γ (dist p x)) (ai6 η (dist p y)) / L| ≤
      dist x (ai6 γ (dist p x)) / L + dist y (ai6 η (dist p y)) / L := by
    rw [← sub_div, abs_div, abs_of_pos hL, ← add_div]
    exact div_le_div_of_nonneg_right
      (by simpa only [Real.dist_eq] using
        dist_dist_dist_le x y (ai6 γ (dist p x)) (ai6 η (dist p y))) hL.le
  have htri := abs_sub_le (dist x y / L)
    (dist (ai6 γ (dist p x)) (ai6 η (dist p y)) / L) (dist z w)
  linarith
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
open Poincare.air.alU
theorem wtc
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    letI := g.toMetricSpace
    let mK := g.a4u D hc hsec p
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (∀ x : bDd p L 0 R,
        ∃ z : a4v mK 0 R,
          a1S mK L (ε / 4) (x : M) z) ∧
      (∀ z : a4v mK 0 R,
        ∃ x : bDd p L 0 R,
          a1S mK L (ε / 4) (x : M) z) ∧
      (∀ (x : bDd p L 0 R)
        (z : a4v mK 0 R),
        a1S mK L (ε / 4) (x : M) z →
          (alk mK z : ℝ) = (g.edist p (x : M)).toReal / L) ∧
      ∀ (x y : bDd p L 0 R)
        (z w : a4v mK 0 R),
        a1S mK L (ε / 4) (x : M) z →
        a1S mK L (ε / 4) (y : M) w →
        |(g.edist (x : M) (y : M)).toReal / L - dist z w| < ε := by
  let := g.toMetricSpace
  let := g.a0j hc
  let mK := g.a4u D hc hsec p
  obtain ⟨A, hA, akM⟩ := g.pj2 D hc hsec p
    (a := ε / 16) (b := R) (by positivity) hR (show 0 < ε / 4 by positivity)
  obtain ⟨B, _, huniform⟩ := pj3 mK R.toNNReal
    (show 0 < ε / 2 by positivity)
  obtain ⟨γ₀⟩ := g.fTN hc p
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro L hL
  have alq : 0 < L := (hA.trans_le (le_max_left A B)).trans_le hL
  refine ⟨?_, lIv mK alq (by positivity), ?_, ?_⟩
  · intro x
    have iJ : ∃ γ : awm p,
        dist (x : M) (ai6 γ (dist p (x : M))) / L < ε / 4 := by
      by_cases hx : (ε / 16) * L ≤ dist p (x : M)
      · obtain ⟨ray, aUc, acX, zL⟩ :=
          akM L ((le_max_left A B).trans hL) x hx ((div_le_iff₀ alq).mp x.2.2)
        refine ⟨g.gDT ray aUc acX, ?_⟩
        rw [g.lIw ray aUc acX dist_nonneg]
        exact zL
      · refine ⟨γ₀, (div_lt_iff₀ alq).mpr ?_⟩
        have hd : dist p (ai6 γ₀ (dist p (x : M))) = dist p (x : M) := by
          simpa only [b6D, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using
            cm4 γ₀ le_rfl dist_nonneg
        have hh := dist_triangle (x : M) p (ai6 γ₀ (dist p (x : M)))
        rw [hd, dist_comm (x : M) p] at hh
        nlinarith [lt_of_not_ge hx]
    obtain ⟨γ, hγ⟩ := iJ
    let z := aZY mK ((dist p (x : M) / L).toNNReal, γ)
    have hz : z ∈ a4v mK 0 R := by
      change 0 ≤ ((dist p (x : M) / L).toNNReal : ℝ) ∧
        ((dist p (x : M) / L).toNNReal : ℝ) ≤ R
      rw [Real.coe_toNNReal _ (div_nonneg dist_nonneg alq.le)]
      exact x.2
    exact ⟨⟨z, hz⟩, γ, rfl, hγ⟩
  · intro x z hrel
    exact jMp mK alq hrel
  · intro x y z w hx hy
    have abE (r s : ℝ≥0) (hr : r ≤ R.toNNReal) (hs : s ≤ R.toNNReal)
        (γ η : awm p) :
        |dist (ai6 γ (r * L)) (ai6 η (s * L)) / L -
          dist (aZY mK (r, γ))
            (aZY mK (s, η))| < ε / 2 := by
      have hh := huniform L ((le_max_right A B).trans hL) r s hr hs γ η
      rw [abs_of_nonneg hh.1]
      exact hh.2
    have hh := wtb mK alq
      abE x.2.2 y.2.2 hx hy
    change |dist (x : M) (y : M) / L -
      dist (z : AsymptoticCone p mK) (w : AsymptoticCone p mK)| < ε
    linarith only [hh]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Poincare.air.alU
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
theorem wua
    {n : ℕ} {M ι : Type*} {A : ι → Type*}
    [TopologicalSpace M] [T3Space M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (Φ : ℕ → ∀ i, A i → M)
    (δ : ∀ i j, A i → A j → ℝ)
    (ads : ∀ᶠ k in atTop, ∀ i (x : A i),
      a ≤ (g.edist p (Φ k i x)).toReal / L k ∧ (g.edist p (Φ k i x)).toReal / L k ≤ b)
    (hdiag : ∀ i, TendstoUniformly
      (fun k (z : A i × A i) => (g.edist (Φ k i z.1) (Φ k i z.2)).toReal / L k)
      (fun z => dist z.1 z.2) atTop)
    (mD : ∀ i j x y, Tendsto
      (fun k => (g.edist (Φ k i x) (Φ k j y)).toReal / L k) atTop (𝓝 (δ i j x y))) :
    letI := g.toMetricSpace
    let mK := g.a4u D hc hsec p
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ (∀ k, 0 < L (σ k)) ∧
      (∀ k i (x : A i), Φ (σ k) i x ∈ bDd p (L (σ k)) a b) ∧
      ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
        ∃ ψ : ℕ → ∀ i, A i → a4v mK a b,
        ∃ e : ∀ i, A i → a4v mK a b,
          (∀ k i x, a1S mK (L (σ k))
            ((1 / ((k : ℝ) + 1)) / 4) (Φ (σ k) i x) (ψ k i x)) ∧
          (∀ k (x y : bDd p (L (σ k)) a b)
            (z w : a4v mK a b),
            a1S mK (L (σ k)) ((1 / ((k : ℝ) + 1)) / 4) x z →
            a1S mK (L (σ k)) ((1 / ((k : ℝ) + 1)) / 4) y w →
            |(g.edist (x : M) (y : M)).toReal / L (σ k) - dist z w| < 1 / ((k : ℝ) + 1)) ∧
          (∀ i, Isometry (e i)) ∧
          (∀ i, TendstoUniformly (fun k => ψ k i) (e i) (U : Filter ℕ)) ∧
          (∀ i j x y, dist (e i x) (e j y) = δ i j x y) ∧
          ∀ i z, (∀ ε > 0, ∀ᶠ k in atTop, ∃ x, dist (ψ k i x) z < ε) → z ∈ range (e i) := by
  classical
  let := g.toMetricSpace
  let := g.a0j hc
  let mK := g.a4u D hc hsec p
  let B := a4v mK a b
  let : CompactSpace B :=
    isCompact_iff_compactSpace.mp (lID mK a b)
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have bEN : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose R hR akM using fun k =>
    g.pkp D hc hsec p ha hab (hε k)
  have hchoose (k : ℕ) : ∃ j : ℕ, k ≤ j ∧ R k ≤ L j ∧
      ∀ i (x : A i), a ≤ (g.edist p (Φ j i x)).toReal / L j ∧
        (g.edist p (Φ j i x)).toReal / L j ≤ b :=
    ((eventually_ge_atTop k).and ((hL.eventually_ge_atTop (R k)).and ads)).exists
  choose σ hσ hσR eSX using hchoose
  have evE : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  have hexists (k : ℕ) (i : ι) (x : A i) : ∃ z : B,
      a1S mK (L (σ k)) (ε k / 4) (Φ (σ k) i x) z :=
    (akM k (L (σ k)) (hσR k)).2.1 ⟨Φ (σ k) i x, eSX k i x⟩
  choose ψ hψ using hexists
  have yJ (k : ℕ) (i j : ι) (x : A i) (y : A j) :
      |(g.edist (Φ (σ k) i x) (Φ (σ k) j y)).toReal / L (σ k) -
        dist (ψ k i x) (ψ k j y)| < ε k :=
    (akM k (L (σ k)) (hσR k)).2.2.2.2
      ⟨Φ (σ k) i x, eSX k i x⟩ ⟨Φ (σ k) j y, eSX k j y⟩
      (ψ k i x) (ψ k j y) (hψ k i x) (hψ k j y)
  have wub (i : ι) : TendstoUniformly
      (fun k (z : A i × A i) => dist (ψ k i z.1) (ψ k i z.2))
      (fun z => dist z.1 z.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    have kF : 0 < η / 2 := by positivity
    filter_upwards [evE.eventually (Metric.tendstoUniformly_iff.mp (hdiag i) (η / 2) kF),
      bEN.eventually_lt_const kF] with k hk hεk z
    have he := yJ k i i z.1 z.2
    have adp := dist_triangle (dist z.1 z.2)
      ((g.edist (Φ (σ k) i z.1) (Φ (σ k) i z.2)).toReal / L (σ k))
      (dist (ψ k i z.1) (ψ k i z.2))
    have hz := hk z
    simp only [Real.dist_eq] at adp hz ⊢
    linarith
  have wuc (i j : ι) (x : A i) (y : A j) :
      Tendsto (fun k => dist (ψ k i x) (ψ k j y)) atTop (𝓝 (δ i j x y)) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    have kF : 0 < η / 2 := by positivity
    filter_upwards [Metric.tendsto_nhds.mp ((mD i j x y).comp evE) (η / 2) kF,
      bEN.eventually_lt_const kF] with k hk hεk
    have he := yJ k i j x y
    have adp := dist_triangle (dist (ψ k i x) (ψ k j y))
      ((g.edist (Φ (σ k) i x) (Φ (σ k) j y)).toReal / L (σ k)) (δ i j x y)
    rw [dist_comm (dist (ψ k i x) (ψ k j y))
      ((g.edist (Φ (σ k) i x) (Φ (σ k) j y)).toReal / L (σ k))] at adp
    simp only [Real.dist_eq, Function.comp_def] at adp hk ⊢
    linarith
  obtain ⟨U, hU, e, evI, huniform, wud, hcover⟩ :=
    wue ψ δ wub wuc
  exact ⟨σ, evE, (fun k => (hR k).trans_le (hσR k)), eSX,
    U, hU, ψ, e, hψ, (fun k => (akM k (L (σ k)) (hσR k)).2.2.2.2),
    evI, huniform, wud, hcover⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace Poincare.air.alU
variable {X : Type*} [Qo X] [ProperSpace X] {p : X}
theorem wuf (hc : ap7 p)
    (hne : Nonempty (awm p)) :
    ∃ η : ℕ → awm p,
      DenseRange (fun j => byF hc (η j)) ∧
      DenseRange (fun j => evH hc (byF hc (η j))) := by
  classical
  let : Nonempty (a3f p hc) :=
    ⟨byF hc hne.some⟩
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq (a3f p hc)
  choose η hη using fun j => dTB hc (a j)
  have heq : (fun j => byF hc (η j)) = a := funext hη
  have hd : DenseRange (fun j => byF hc (η j)) := heq.symm ▸ ha
  refine ⟨η, hd, ?_⟩
  exact (ipe hc).denseRange.comp hd
    (jMv hc).continuous
theorem wuh (hc : ap7 p)
    (η : ℕ → awm p)
    (hd : DenseRange (fun j => byF hc (η j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ z : a3f p hc, ∃ j ≤ N,
      dist z (byF hc (η j)) < ε := by
  classical
  have hcover : (univ : Set (a3f p hc)) ⊆
      ⋃ j : ℕ, Metric.ball (byF hc (η j)) ε := by
    intro z _
    obtain ⟨j, hj⟩ := hd.exists_dist_lt z hε
    exact mem_iUnion.mpr ⟨j, hj⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun j => Metric.ball (byF hc (η j)) ε)
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨s.sup id, ?_⟩
  intro z
  obtain ⟨j, hjz⟩ := mem_iUnion.mp (hs (mem_univ z))
  obtain ⟨hj, hz⟩ := mem_iUnion.mp hjz
  exact ⟨j, Finset.le_sup (f := id) hj, hz⟩
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
open Poincare.air.alU
theorem wui
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    let hc := g.a4u D hcomplete hsec p
    ∃ η : ℕ → awm p,
      DenseRange (fun j => byF hc (η j)) ∧
      DenseRange (fun j => evH hc (byF hc (η j))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ L₀ : ℝ, 0 < L₀ ∧
        ∀ L : ℝ, L₀ ≤ L → ∀ x : M, (g.edist p x).toReal = L →
          ∃ j ≤ N, (g.edist x (ai6 (η j) L)).toReal / L < ε := by
  classical
  let := g.toMetricSpace
  let := g.a0j hcomplete
  let hc := g.a4u D hcomplete hsec p
  obtain ⟨η, hd, hdu⟩ := wuf hc
    (g.fTN hcomplete p)
  refine ⟨η, hd, hdu, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := wuh hc η hd (show 0 < ε / 2 by positivity)
  obtain ⟨L₀, hL₀, hrel⟩ :=
    g.wt1 D hcomplete hsec p
      (show 0 < ε / 2 by positivity)
  refine ⟨N, L₀, hL₀, ?_⟩
  intro L hL x hx
  have alq : 0 < L := hL₀.trans_le hL
  have hxS : x ∈ Metric.sphere p L := by
    rw [Metric.mem_sphere, dist_comm]
    exact hx
  obtain ⟨_, hsource, _, hdist⟩ := hrel L hL
  obtain ⟨z, hz⟩ := hsource ⟨x, hxS⟩
  obtain ⟨j, hj, iJ⟩ := hN z
  have hyS : ai6 (η j) L ∈ Metric.sphere p L := by
    rw [Metric.mem_sphere]
    simpa only [b6D, sub_zero, abs_of_pos alq] using
      cm4 (η j) alq.le (le_refl 0)
  have hy : dTE hc L ((ε / 2) / 4)
      ⟨ai6 (η j) L, hyS⟩ (byF hc (η j)) := by
    refine ⟨η j, rfl, ?_⟩
    simpa only [dist_self, zero_div] using (show 0 < (ε / 2) / 4 by positivity)
  have yJ := hdist ⟨x, hxS⟩ ⟨ai6 (η j) L, hyS⟩ z
    (byF hc (η j)) hz hy
  refine ⟨j, hj, ?_⟩
  have he := (abs_lt.mp yJ).2
  change (g.edist x (ai6 (η j) L)).toReal / L -
    dist z (byF hc (η j)) < ε / 2 at he
  linarith
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Poincare.air.alU
variable {X ι : Type*} [Qo X] {p : X}
theorem pki (mK : ap7 p)
    {l : Filter ι} {L τ : ι → ℝ} {x : ι → X}
    {z : ι → AsymptoticCone p mK} {z₀ : AsymptoticCone p mK}
    (hL : ∀ᶠ k in l, 0 < L k)
    (hrel : ∀ᶠ k in l, a1S mK (L k) (τ k) (x k) (z k))
    (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun k => dist p (x k) / L k) l
      (𝓝 (alk mK z₀ : ℝ)) := by
  have hcont : Continuous (fun w : AsymptoticCone p mK =>
      (alk mK w : ℝ)) :=
    NNReal.continuous_coe.comp (fkJ mK).continuous
  apply ((hcont.tendsto z₀).comp hz).congr'
  filter_upwards [hL, hrel] with k hk hr
  exact jMp mK hk hr
theorem wtA (mK : ap7 p)
    {l : Filter ι} [l.NeBot] {L τ : ι → ℝ} {x : ι → X}
    {z : ι → AsymptoticCone p mK} {z₀ : AsymptoticCone p mK} {v : ℝ}
    (hL : ∀ᶠ k in l, 0 < L k)
    (hrel : ∀ᶠ k in l, a1S mK (L k) (τ k) (x k) (z k))
    (hz : Tendsto z l (𝓝 z₀))
    (aoS : Tendsto (fun k => (dist p (x k) / L k) ^ 2 / 2) l (𝓝 v)) :
    (alk mK z₀ : ℝ) ^ 2 / 2 = v :=
  tendsto_nhds_unique
    ((pki mK hL hrel hz).pow 2 |>.div_const 2)
    aoS
theorem wtB (mK : ap7 p)
    (η : awm p) {L τ : ℝ} (hL : 0 < L)
    {z : AsymptoticCone p mK}
    (hrel : a1S mK L τ (ai6 η L) z) :
    dist z (aZY mK (1, η)) < τ := by
  have ads : dist p (ai6 η L) = L := by
    simpa only [b6D, zero_sub, abs_neg, abs_of_pos hL] using
      cm4 η (le_refl 0) hL.le
  obtain ⟨γ, hγ, iJ⟩ := hrel
  rw [ads, div_self hL.ne', Real.toNNReal_one] at hγ
  rw [ads] at iJ
  rw [← hγ]
  have hbound := jMs mK γ η 1 1 hL
  simp only [NNReal.coe_one, one_mul] at hbound
  exact hbound.trans_lt (by simpa only [dist_comm] using iJ)
theorem pkj (mK : ap7 p)
    (η : awm p) {l : Filter ι} {L τ : ι → ℝ}
    {z : ι → AsymptoticCone p mK}
    (hL : ∀ᶠ k in l, 0 < L k) (hτ : Tendsto τ l (𝓝 0))
    (hrel : ∀ᶠ k in l,
      a1S mK (L k) (τ k) (ai6 η (L k)) (z k)) :
    Tendsto z l (𝓝 (aZY mK (1, η))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hL, hrel, hτ.eventually_lt_const hε] with k hk hr cQ
  exact (wtB mK η hk hr).trans cQ
end Poincare.air.alU
end
end
section
open Set Filter MeasureTheory TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
theorem phR
    {n : ℕ} {M : Type*} [Qa M] [T3Space M]
    [Qe M] [Qg M]
    [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (hn : 0 < n) (p : M)
    {κ : ℝ} (hκ : 0 < κ)
    (z9 : ∀ r : ℝ, 0 < r → ENNReal.ofReal (κ * r ^ n) ≤
      g.e6 (g.ball p r)) : Qq M := by
  apply not_compactSpace_iff.mp
  intro hcompact
  let : CompactSpace M := hcompact
  have hfinite : g.e6 univ ≠ ⊤ :=
    (g.cy3 isCompact_univ).ne
  have htendsto : Tendsto (fun r : ℝ => κ * r ^ n) atTop atTop :=
    Tendsto.const_mul_atTop hκ (tendsto_pow_atTop hn.ne')
  obtain ⟨r, hr, abo⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htendsto.eventually_gt_atTop (g.e6 univ).toReal)).exists
  have cQ := ENNReal.toReal_mono hfinite
    ((z9 r hr).trans (measure_mono (subset_univ _)))
  rw [ENNReal.toReal_ofReal (mul_nonneg hκ.le (pow_nonneg hr.le n))] at cQ
  exact (not_le_of_gt abo) cQ
theorem wxL
    {n : ℕ} (hn : 0 < n) {M : Type*}
    [Qa M] [T3Space M] [Qh M] [SecondCountableTopology M]
    [Qe M] [Qg M]
    [Qc (Qb ℝ (Fin (n + 1))) M]
    [Qf (𝓡 (n + 1)) ∞ M]
    {g : RiemannianMetric (n + 1) M} {D : aO g}
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qd (𝓡 (n + 1)) x, 0 ≤ D.e4 x v v)
    {f : M → ℝ} (hf : Qk (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hu : aJ6 D f) (hz : aIC D f)
    (p : M) (z9 : 0 < g.aEt p) :
    Qq (aty f) := by
  let : Fact (Module.finrank ℝ (Qb ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  let := ahu hf (⊤ : Opens M) hreg n 0
  let := alx hf (⊤ : Opens M) hreg n 0
  let h := arI hf (⊤ : Opens M) hreg 0 g
  obtain ⟨hne, _, _, Φ, e, _, _, _, _, _, _, jG⟩ :=
    nXD hc hf hu hz
  let κ := g.aEt p / 2 ^ (n + 1)
  have hκ : 0 < κ := div_pos z9 (by positivity)
  have xg : ∀ y r, 0 < r →
      ENNReal.ofReal ((κ / 2) * r ^ n) ≤ h.e6 (h.ball y r) := by
    apply jG κ hκ
    intro y r hr
    exact g.jLV D (by omega) hc m5
      p (e (y, 0)) (g.edist_ne_top p (e (y, 0))) z9.le hr le_rfl
  exact h.phR hn (Classical.choice hne)
    (div_pos hκ (by norm_num)) (xg _)
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*}
  [Qa M] [T3Space M] [Qh M] [SecondCountableTopology M]
  [Qe M] [Qg M]
  [Qc (Qb ℝ (Fin (n + 1))) M]
  [Qf (𝓡 (n + 1)) ∞ M]
  {g : RiemannianMetric (n + 1) M} {D : aO g}
theorem plC
    (hn : 0 < n) (hc : mC g)
    (m5 : ∀ x : M, ∀ v : TangentSpace (𝓡 (n + 1)) x, 0 ≤ D.e4 x v v)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hu : aJ6 D f) (hz : aIC D f)
    {κ : ℝ} (hκ : 0 < κ)
    (z9 : ∀ x : M, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (κ * r ^ (n + 1)) ≤ g.e6 (g.ball x r)) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    let h := arI hf (⊤ : Opens M)
      (fun x _ => awM hu x) 0 g
    (∀ y : aty f, ∀ v : TangentSpace (𝓡 n) y,
      0 ≤ h.abj.e4 y v v) ∧
    (∀ y : aty f, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal ((κ / 2) * r ^ n) ≤ h.e6 (h.ball y r)) ∧
    ∀ y : aty f, κ / 2 ≤ h.aEt y := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  let := ahu hf (⊤ : Opens M) hreg n 0
  let := alx hf (⊤ : Opens M) hreg n 0
  let h := arI hf (⊤ : Opens M) hreg 0 g
  obtain ⟨_, hconn, hcomplete, Φ, e, _, _, _, _, _, _, jG⟩ :=
    nXD hc hf hu hz
  let : ConnectedSpace (aty f) := hconn
  have plI : ∀ y : aty f, ∀ v : TangentSpace (𝓡 n) y,
      0 ≤ h.abj.e4 y v v := by
    intro y v
    rw [(eI1 hf hu hz y).2.2.1]
    exact m5 _ _
  have jMM : ∀ y : aty f, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal ((κ / 2) * r ^ n) ≤ h.e6 (h.ball y r) :=
    jG κ hκ (fun y r hr => z9 (e (y, 0)) r hr)
  refine ⟨plI, jMM, ?_⟩
  intro y
  exact h.plG h.abj hn
    hcomplete plI y (div_nonneg hκ.le (by norm_num)) (jMM y)
theorem wxM
    (hn : 0 < n) (hc : mC g)
    (m5 : ∀ x : M, ∀ v : TangentSpace (𝓡 (n + 1)) x, 0 ≤ D.e4 x v v)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hu : aJ6 D f) (hz : aIC D f)
    (p : M) (z9 : 0 < g.aEt p) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    let h := arI hf (⊤ : Opens M)
      (fun x _ => awM hu x) 0 g
    let κ := g.aEt p / 2 ^ (n + 2)
    (∀ y : aty f, ∀ v : TangentSpace (𝓡 n) y,
      0 ≤ h.abj.e4 y v v) ∧
    (∀ y : aty f, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (κ * r ^ n) ≤ h.e6 (h.ball y r)) ∧
    (∀ y : aty f, κ ≤ h.aEt y) ∧
    ∀ y : aty f, 0 < h.aEt y := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  let := ahu hf (⊤ : Opens M) hreg n 0
  let := alx hf (⊤ : Opens M) hreg n 0
  let h := arI hf (⊤ : Opens M) hreg 0 g
  let κ := g.aEt p / 2 ^ (n + 1)
  have hκ : 0 < κ := div_pos z9 (by positivity)
  have eS6 (x : M) (r : ℝ) (hr : 0 < r) :
      ENNReal.ofReal (κ * r ^ (n + 1)) ≤ g.e6 (g.ball x r) :=
    g.jLV D (by omega) hc m5
      p x (g.edist_ne_top p x) z9.le hr le_rfl
  obtain ⟨cPw, hball, hratio⟩ :=
    plC hn hc m5 hf hu hz hκ eS6
  have heq : κ / 2 = g.aEt p / 2 ^ (n + 2) := by
    dsimp only [κ]
    simp only [div_div, show n + 2 = (n + 1) + 1 by omega, pow_succ]
  refine ⟨cPw, ?_, ?_, ?_⟩
  · simpa only [heq] using hball
  · simpa only [heq] using hratio
  · intro y
    exact (div_pos hκ (by norm_num)).trans_le (hratio y)
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] aMS aTa
theorem wnp
    {n : ℕ} {M : Type} [Qa M] [Qe M] [Qg M]
    [T3Space M] [SecondCountableTopology M]
    [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {J : Set ℝ} (hC : kD.{u}) (hn : 1 ≤ n)
    (F : bY n M J) (t : ℝ) (p : M)
    (hcomplete : mC (F.metric t))
    (yZ : ∀ x : M, (F.connection t).aaO x)
    {ν : ℝ} (hν : 0 < ν)
    (z9 : ∀ r : ℝ, 0 < r → ENNReal.ofReal (ν * r ^ n) ≤
      (F.metric t).e6 ((F.metric t).ball p r)) :
    0 < ((F.ulift : bY n (ULift.{u} M) J).metric t).aEt
      (ULift.up p) := by
  let : SecondCountableTopology (ULift.{u} M) :=
    (Homeomorph.ulift : ULift.{u} M ≃ₜ M).isEmbedding.secondCountableTopology
  let F' : bY n (ULift.{u} M) J := F.ulift
  have hc : mC (F'.metric t) := (F.daL t).mpr hcomplete
  have hop (x : ULift.{u} M) : (F'.connection t).aaO x :=
    (F.cAl t x).mpr (yZ x.down)
  have m5 (x : ULift.{u} M) (v : Qd (𝓡 n) x) :
      0 ≤ (F'.connection t).e4 x v v :=
    ((F'.connection t).aH9
      (hC.acO n _ _ _) x (hop x) v).1
  apply hν.trans_le
  apply ge_of_tendsto ((F'.metric t).dlz
    (F'.connection t) hn hc m5 (ULift.up p))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  apply (le_div_iff₀ (pow_pos hr n)).mpr
  have hv : ENNReal.ofReal (ν * r ^ n) ≤
      (F'.metric t).e6 ((F'.metric t).ball (ULift.up p) r) := by
    simpa only [F', gwh] using z9 r hr
  have h := ENNReal.toReal_mono
    ((F'.metric t).b44 hc _ _) hv
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hν.le (pow_nonneg hr.le n))] using h
end PoincareMT.bY
end
section
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.o8n
open aw8 byw cgR aUD anS
  bI6 eRw
  ik8 gBo
  jIb fRv
  grQ lAi
  amv cfq
section v1G
variable {n : ℕ} {M K iota : Type*} [Qa M]
  [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qa K] [CompactSpace K]
def lBz (V : akQ (n := n) (M := M))
    (f : M → C(K, ℝ)) (x : M) : C(K, ℝ) :=
  mfderiv (𝓡 n) 𝓘(ℝ, C(K, ℝ)) f x (V x)
theorem v1H (V : akQ (n := n) (M := M))
    {f : M → C(K, ℝ)} (hf : Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ f) :
    Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ (lBz V f) := by
  have ht := hf.contMDiff_tangentMap (m := ∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace C(K, ℝ) 𝓘(ℝ, C(K, ℝ))).comp
    (ht.comp V.contMDiff)
theorem v1I (V : akQ (n := n) (M := M))
    {f : M → C(K, ℝ)} (hf : Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ f)
    (t : K) (x : M) :
    lBz V f x t = ae1 V (fun y => f y t) x := by
  let ev : C(K, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  have hd := ev.hasMFDerivAt.comp x ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hm := hd.mfderiv
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f y t) x =
    ev.comp (mfderiv (𝓡 n) 𝓘(ℝ, C(K, ℝ)) f x) at hm
  change _ = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f y t) x (V x)
  rw [hm]
  rfl
def fjz (F : iota → akQ (n := n) (M := M)) :
    List iota → (M → C(K, ℝ)) → M → C(K, ℝ)
  | [], f => f
  | i :: w, f => lBz (F i) (fjz F w f)
theorem lBA (F : iota → akQ (n := n) (M := M))
    (w : List iota) {f : M → C(K, ℝ)}
    (hf : Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ f) :
    Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ (fjz F w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact v1H (F i) ih
theorem v1J (F : iota → akQ (n := n) (M := M))
    (w : List iota) {f : M → C(K, ℝ)}
    (hf : Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ f) (t : K) (x : M) :
    fjz F w f x t = aiC F w (fun y => f y t) x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [fjz, v1I (F i) (lBA F w hf)]
    change ae1 (F i) (fun y => fjz F w f y t) x = _
    rw [show (fun y => fjz F w f y t) = aiC F w (fun y => f y t)
      from funext ih]
    rfl
variable [CompactSpace M]
def o8o (F : iota → akQ (n := n) (M := M))
    (w : List iota) (f : M → C(K, ℝ))
    (hf : Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ f) (t : K) : C(M, ℝ) :=
  ⟨fun x => fjz F w f x t,
    (ContinuousMap.evalCLM ℝ t).continuous.comp (lBA F w hf).continuous⟩
theorem v1K (F : iota → akQ (n := n) (M := M))
    (w : List iota) (f : M → C(K, ℝ))
    (hf : Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ f) :
    Continuous (o8o F w f hf) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp
    (((lBA F w hf).continuous.comp continuous_snd).prodMk continuous_fst)
end v1G
section v1L
variable {n : ℕ} {M K : Type*} [Qa M] [T2Space M]
  [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [CompactSpace M] [Qe M] [Qg M]
  [Qa K] [CompactSpace K]
  {g0 : RiemannianMetric n M} (d : Data g0)
def jJk (Q : d.agP → M → C(K, ℝ))
    (hQ : ∀ ab, Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ (Q ab))
    (k : ℕ) (t : K) : bPL d k :=
  fun ab w => ContinuousMap.toLp 2 d.charts.measure ℝ
    (o8o d.fields (List.ofFn w.2) (Q ab) (hQ ab) t)
theorem v1M (Q : d.agP → M → C(K, ℝ))
    (hQ : ∀ ab, Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ (Q ab)) (k : ℕ) :
    Continuous (jJk d Q hQ k) := by
  apply continuous_pi
  intro ab
  apply continuous_pi
  intro w
  exact (ContinuousMap.toLp 2 d.charts.measure ℝ).continuous.comp
    (v1K d.fields (List.ofFn w.2) (Q ab) (hQ ab))
theorem v1N (Q : d.agP → M → C(K, ℝ))
    (hQ : ∀ ab, Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ (Q ab))
    (h : K → alv (n := n) (M := M))
    (doP : ∀ ab x t, Q ab x t = aps d.fields (h t) ab x)
    (k : ℕ) (t : K) : jJk d Q hQ k t = dSE d k (h t) := by
  funext ab w
  apply congrArg (ContinuousMap.toLp 2 d.charts.measure ℝ)
  apply ContinuousMap.ext
  intro x
  change fjz d.fields (List.ofFn w.2) (Q ab) x t = _
  rw [v1J d.fields (List.ofFn w.2) (hQ ab)]
  congr 1
  exact funext (fun y => doP ab y t)
def lBB (Q : d.agP → M → C(K, ℝ))
    (hQ : ∀ ab, Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ (Q ab)) (r : ℕ) :
    C(K, State d.awV) :=
  ⟨fun t => b6m d r (jJk d Q hQ (2 * r) t),
    (b6m d r).continuous.comp (v1M d Q hQ (2 * r))⟩
theorem o8p (Q : d.agP → M → C(K, ℝ))
    (hQ : ∀ ab, Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ (Q ab))
    (h : K → alv (n := n) (M := M))
    (hs : ∀ t (x : M) (v w : Qd (𝓡 n) x), h t x v w = h t x w v)
    (doP : ∀ ab x t, Q ab x t = aps d.fields (h t) ab x)
    (r : ℕ) (t : K) :
    lBB d Q hQ r t = d.aqv (2 * r) (h t) (hs t) := by
  change b6m d r (jJk d Q hQ (2 * r) t) = _
  rw [v1N d Q hQ h doP, lz3 d r (h t) (hs t)]
end v1L
section v1O
variable {n : ℕ} {M : Type*} [Qa M] [T2Space M]
  [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [CompactSpace M] [Qe M] [Qg M]
  {g0 : RiemannianMetric n M} (d : Data g0)
  (L : aXl d.charts)
  (r p : ℕ) (hpr : p ≤ r) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
theorem v1P (v w : d.Value)
    (h : ∀ ab, d.aTD ab v = d.aTD ab w) : v = w := by
  apply Subtype.ext
  apply Lp.ext
  have heq (ab : d.agP) :
      (fun x => (v : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure) x ab) =ᵐ[d.charts.measure]
      (fun x => (w : Lp (Coefficients (Fin d.ai1)) 2 d.charts.measure) x ab) := by
    have hv := d.jJl ab v
    rw [h ab] at hv
    exact hv.symm.trans (d.jJl ab w)
  filter_upwards [ae_all_iff.mpr heq] with x hx
  ext ab
  exact hx ab
theorem toLp_zeroProbe (z : State d.awV) (ab : d.agP) :
    ContinuousMap.toLp 2 d.charts.measure ℝ (gBC d L r p hpr hp ab z) =
      d.aTD ab (d.baR (2 * r) z : d.Value) := by
  let A := (ContinuousMap.toLp 2 d.charts.measure ℝ).comp (gBC d L r p hpr hp ab)
  let B := (d.aTD ab).comp
    (d.bC4.subtypeL.comp (d.baR (2 * r)))
  obtain ⟨h, hs, hlim⟩ := fRp d L r z
  have hid (j : ℕ) : A (d.aqv (2 * r) (h j) (hs j)) =
      B (d.aqv (2 * r) (h j) (hs j)) := by
    change ContinuousMap.toLp 2 d.charts.measure ℝ
        (gBC d L r p hpr hp ab (d.aqv (2 * r) (h j) (hs j))) =
      d.aTD ab (d.baR (2 * r)
        (d.aqv (2 * r) (h j) (hs j)) : d.Value)
    rw [d.lAx]
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ENNReal))
      (μ := d.charts.measure) (𝕜 := ℝ)
      (gBC d L r p hpr hp ab (d.aqv (2 * r) (h j) (hs j))),
      d.jJm ab (h j)] with x hA hB
    rw [hA]
    change _ = d.aTD ab (a9c d.fields d.charts.measure (h j)) x
    rw [hB]
    exact jIc d L r p hpr hp (h j) (hs j) ab x
  change A z = B z
  exact tendsto_nhds_unique
    (by simpa only [Function.comp_def, hid] using (A.continuous.tendsto z).comp hlim)
    ((B.continuous.tendsto z).comp hlim)
theorem v1Q (z w : State d.awV)
    (h : ∀ ab x, cI0 d L r p hpr hp ab x z =
      cI0 d L r p hpr hp ab x w) : z = w := by
  apply d.o7Q (2 * r)
  apply Subtype.ext
  apply v1P d
  intro ab
  rw [← toLp_zeroProbe d L r p hpr hp z ab, ← toLp_zeroProbe d L r p hpr hp w ab]
  congr 1
  exact ContinuousMap.ext (h ab)
theorem o8q
    (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qd (𝓡 n) x), h x v w = h x w v)
    (z : State d.awV)
    (doP : ∀ ab x, aps d.fields h ab x = cI0 d L r p hpr hp ab x z) :
    d.aqv (2 * r) h hs = z := by
  apply v1Q d L r p hpr hp
  intro ab x
  rw [jIc]
  exact doP ab x
theorem v1R
    {K : Type*} [Qa K] [CompactSpace K]
    (Q : d.agP → M → C(K, ℝ))
    (hQ : ∀ ab, Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ (Q ab))
    (h : K → alv (n := n) (M := M))
    (hs : ∀ t (x : M) (v w : Qd (𝓡 n) x), h t x v w = h t x w v)
    (doP : ∀ ab x t, Q ab x t = aps d.fields (h t) ab x)
    (u : K → State d.awV)
    (hu : ∀ ab x t, Q ab x t = cI0 d L r p hpr hp ab x (u t)) (t : K) :
    aIe d.ale 2 (lBB d Q hQ (r + 1) t) = u t := by
  rw [o8p d Q hQ h hs doP]
  rw [show 2 * (r + 1) = 2 * r + 2 by omega,
    ila]
  apply o8q d L r p hpr hp
  intro ab x
  exact (doP ab x t).symm.trans (hu ab x t)
end v1O
section lBq
variable {n : ℕ} {M K : Type*} [Qa M] [T2Space M]
  [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [CompactSpace M] [Qe M] [Qg M]
  [Qa K] [CompactSpace K]
  {g0 : RiemannianMetric n M} (d : Data g0)
  (L : aXl d.charts)
  (r p : ℕ) (hpr : p ≤ r) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
  (z : C(K, State d.awV))
  (ag1 : ∀ ab : d.agP,
    Qk (𝓡 n) 𝓘(ℝ, C(K, ℝ)) ∞ (b1K d L r p hpr hp z ab))
def ima : C(K, State d.awV) :=
  lBB d (b1K d L r p hpr hp z) ag1 (r + 1)
theorem o8r (t : K) :
    ima d L r p hpr hp z ag1 t =
      d.aqv (2 * r + 2)
        (cSa d L r p hpr hp z ag1 t)
        (dSF d L r p hpr hp z ag1 t) := by
  simpa only [ima, Nat.mul_add, Nat.mul_one] using
    o8p d (b1K d L r p hpr hp z) ag1
      (cSa d L r p hpr hp z ag1)
      (dSF d L r p hpr hp z ag1)
      (fun ab x t => (lAq d L r p hpr hp z ag1 t ab x).symm)
      (r + 1) t
theorem o8s (t : K) :
    aIe d.ale 2 (ima d L r p hpr hp z ag1 t) = z t :=
  v1R d L r p hpr hp
    (b1K d L r p hpr hp z) ag1
    (cSa d L r p hpr hp z ag1)
    (dSF d L r p hpr hp z ag1)
    (fun ab x t => (lAq d L r p hpr hp z ag1 t ab x).symm)
    z (fun _ _ _ => rfl) t
theorem v1S (t : K) :
    d.aqv (2 * r)
      (cSa d L r p hpr hp z ag1 t)
      (dSF d L r p hpr hp z ag1 t) = z t := by
  apply o8q d L r p hpr hp
  intro ab x
  exact lAq d L r p hpr hp z ag1 t ab x
theorem v1T (t : K) :
    d.aqv (2 * r + 1)
      (cSa d L r p hpr hp z ag1 t)
      (dSF d L r p hpr hp z ag1 t) =
    aIe d.ale 1 (ima d L r p hpr hp z ag1 t) := by
  rw [o8r]
  have oW : 2 * r + 2 = (2 * r + 1) + 1 := by omega
  rw [oW, ila]
end lBq
section v1U
variable {iota : Type*} [Countable iota] {T : ℝ} (lambda : iota → NNReal)
  (N : gBT lambda) (hT : 0 ≤ T) (F : aiB iota T)
  (H : C(Icc (0 : ℝ) T, State iota))
def v1V : C(Icc (0 : ℝ) T, State iota) :=
  ⟨fun t => N.toFun (H t) - (H t - aD0 lambda F t),
    (N.continuous.comp H.continuous).sub
      (H.continuous.sub (bMg hT lambda F).continuous)⟩
theorem v1W
    (hH : ∀ t : Icc (0 : ℝ) T, aIe lambda 2 (H t) = aD0 lambda F t)
    (t : Icc (0 : ℝ) T) :
    aIe lambda 1 (H t) = bSt hT lambda F t := by
  apply fRo lambda 1
  calc
    _ = aIe lambda 2 (H t) := by
      rw [← ContinuousLinearMap.comp_apply, ← ilb]
    _ = aD0 lambda F t := hH t
    _ = _ := (v1X hT lambda F t).symm
include hT in
theorem v1Y (hT1 : T ≤ 1)
    (hH : ∀ t : Icc (0 : ℝ) T, aIe lambda 2 (H t) = aD0 lambda F t)
    (t : Icc (0 : ℝ) T) : ‖aIe lambda 1 (H t)‖ ≤ 2 * ‖F‖ := by
  rw [v1W lambda hT F H hH t]
  calc
    _ ≤ ‖bSt hT lambda F‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ (Real.sqrt T + 1) * ‖F‖ := jp6 hT lambda F
    _ ≤ 2 * ‖F‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hs : Real.sqrt T ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hT1
      linarith
end v1U
section v1Z
variable {n : ℕ} {M : Type*} [Qa M] [T2Space M]
  [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [CompactSpace M] [SecondCountableTopology M] [Qe M] [Qg M]
  {g0 : RiemannianMetric n M} (d : Data g0) {r : ℕ} (A : fi9 d r)
theorem v12
    (g : RiemannianMetric n M) (D : aO g) (B : aO g0)
    (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qd (𝓡 n) x), h x v w = h x w v)
    (d7 : ∀ (x : M) (v w : Qd (𝓡 n) x),
      g.inner x v w = g0.inner x v w + h x v w)
    (cQ : ‖d.aqv (2 * r + 1) h hs‖ ≤ A.radius) :
    A.bvU.toFun (d.aqv (2 * r + 2) h hs) -
      (d.aqv (2 * r + 2) h hs - d.aqv (2 * r) h hs) =
    d.aqv (2 * r) (baQ D B)
      (dC1 D B) := by
  have z8 := lAk d A g D B h hs d7 cQ
  rw [d9J, A.jH9 g D B h hs d7 cQ] at z8
  rw [A.v13 g D B h hs d7 cQ, z8]
  have hgen : bqo d.ale
      (d.aqv (2 * r + 2) h hs) =
      d.aqv (2 * r + 2) h hs - d.aqv (2 * r) h hs := by
    change _ - aIe d.ale 2
      (d.aqv (2 * r + 2) h hs) = _
    rw [ila]
    rfl
  rw [hgen]
  abel
end v1Z
section v14
variable {n : ℕ} {M : Type*} [Qa M] [T2Space M]
  [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [CompactSpace M] [SecondCountableTopology M] [Qe M] [Qg M]
  {g0 : RiemannianMetric n M} (d : Data g0)
  (L : aXl d.charts)
  (r p : ℕ) (hpr : p ≤ r) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
  {T : ℝ} (hT : 0 ≤ T) (F : aiB d.awV T)
  (ag1 : ∀ ab : d.agP,
    Qk (𝓡 n) 𝓘(ℝ, C(Icc (0 : ℝ) T, ℝ)) ∞
      (b1K d L r p hpr hp (bMg hT d.ale F) ab))
local notation "u" => bMg hT d.ale F
local notation "h" => cSa d L r p hpr hp u ag1
local notation "hs" => dSF d L r p hpr hp u ag1
local notation "H" => ima d L r p hpr hp u ag1
theorem o8t (hT1 : T ≤ 1) (t : Icc (0 : ℝ) T) :
    ‖d.aqv (2 * r + 1) (h t) (hs t)‖ ≤ 2 * ‖F‖ := by
  rw [v1T]
  exact v1Y d.ale hT F H hT1
    (o8s d L r p hpr hp u ag1) t
variable (A : fi9 d r)
theorem v15 (hT1 : T ≤ 1)
    (cQ : 2 * ‖F‖ ≤ A.radius)
    (g : ℝ → RiemannianMetric n M)
    (d7 : ∀ (t : Icc (0 : ℝ) T) (x : M) (v w : Qd (𝓡 n) x),
      (g t).inner x v w = g0.inner x v w + h t x v w)
    (t : Icc (0 : ℝ) T) (D : aO (g t)) (B : aO g0) :
    v1V d.ale A.bvU hT F H t =
      d.aqv (2 * r) (baQ D B)
        (dC1 D B) := by
  change A.bvU.toFun (H t) - (H t - aD0 d.ale F t) = _
  rw [o8r]
  have aae := v1S d L r p hpr hp u ag1 t
  simp only [o8u] at aae
  rw [← aae]
  exact v12 d A (g t) D B (h t) (hs t)
    (d7 t)
    ((o8t d L r p hpr hp hT F ag1 hT1 t).trans cQ)
theorem v16 (hT1 : T ≤ 1)
    (hfix : A.bvU.a8U hT F = F) (cQ : 2 * ‖F‖ ≤ A.radius)
    (g : ℝ → RiemannianMetric n M)
    (d7 : ∀ (t : Icc (0 : ℝ) T) (x : M) (v w : Qd (𝓡 n) x),
      (g t).inner x v w = g0.inner x v w + h t x v w)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (D : aO (g t))
    (B : aO g0) (x : M) (v w : Qd (𝓡 n) x) :
    Qm (IccExtend hT (fun s => h s x v w))
      (baQ D B x v w) (Icc (0 : ℝ) T) t := by
  let ev := db8 d L r p hpr hp x v w
  have hH := o8s d L r p hpr hp u ag1
  have hd := A.bvU.v17 hT F hfix H hH ht
  have hscalar := ev.hasFDerivAt.comp_hasDerivWithinAt t hd
  have hsource := v15 d L r p hpr hp hT F ag1 A hT1
    cQ g d7 ⟨t, ht⟩ D B
  change A.bvU.toFun (H ⟨t, ht⟩) -
    (H ⟨t, ht⟩ - aD0 d.ale F t) = _ at hsource
  rw [hsource] at hscalar
  change HasDerivWithinAt (fun s => ev (aD0 d.ale F s))
    (db8 d L r p hpr hp x v w
      (d.aqv (2 * r) (baQ D B)
        (dC1 D B))) (Icc (0 : ℝ) T) t at hscalar
  rw [gBD] at hscalar
  apply hscalar.congr_of_mem _ ht
  intro s hsT
  rw [IccExtend_of_mem hT _ hsT, vWl]
  exact (fjb d L r p hpr hp (u ⟨s, hsT⟩) x v w).symm
theorem v18 (hT1 : T ≤ 1)
    (hfix : A.bvU.a8U hT F = F) (cQ : 2 * ‖F‖ ≤ A.radius)
    (g : ℝ → RiemannianMetric n M)
    (d7 : ∀ (t : Icc (0 : ℝ) T) (x : M) (v w : Qd (𝓡 n) x),
      (g t).inner x v w = g0.inner x v w + h t x v w)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (D : aO (g t))
    (B : aO g0) (x : M) (v w : Qd (𝓡 n) x) :
    Qm (fun s => (g s).inner x v w)
      (baQ D B x v w) (Icc (0 : ℝ) T) t := by
  have hd := (v16 d L r p hpr hp hT F ag1 A hT1
    hfix cQ g d7 ht D B x v w).const_add (g0.inner x v w)
  apply hd.congr_of_mem _ ht
  intro s hsT
  rw [IccExtend_of_mem hT _ hsT]
  exact d7 ⟨s, hsT⟩ x v w
end v14
end PoincareMT.o8n
end
end
section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.oz
open aaE aaE.aun
variable {M : Type*} [Qo M]
  [Qc (Qb ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
  [Qe M] [Qg M] [SecondCountableTopology M] [Qh M]
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency true in
theorem j3u (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ)
    (paths : ℕ → adA K.flow 0 0 τ)
    (hanti : Antitone (fun k => ag4 K.flow 0 0 τ (paths k).curve))
    (hmin : Tendsto (fun k => ag4 K.flow 0 0 τ (paths k).curve)
      atTop (𝓝 (2 * Real.sqrt τ * K.aZ9 p τ)))
    (γ : ℝ → M) (hγ : Continuous γ)
    (hlim : TendstoUniformlyOn (fun k s => (paths k).curve (s ^ 2)) γ atTop
      (Icc 0 (Real.sqrt τ)))
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hta : t 0 = 0) (htb : t (Fin.last m) = Real.sqrt τ)
    (x : Fin m → M) (Q : Fin m → Set M)
    (hQ : ∀ i, Qi (Q i) ∧
      γ '' Icc (t i.castSucc) (t i.succ) ⊆ interior (Q i) ∧
      Q i ⊆ (chartAt (Qb ℝ (Fin 2)) (x i)).source) :
    ∃ w : ∀ i : Fin m, aKq (Qb ℝ (Fin 2)) (t i.castSucc) (t i.succ),
      (∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
        extChartAt (𝓡 2) (x i) (γ s) = extChartAt (𝓡 2) (x i) (γ (t i.castSucc)) +
          ∫ r in t i.castSucc..s, w i r) ∧
      (∑ i, ((∫ s in t i.castSucc..t i.succ,
        a4H K.flow 0 (x i) (s, γ s) (w i s) (w i s)) +
        ∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (K.flow.connection (0 - s ^ 2)).aF (γ s))) ≤
        2 * Real.sqrt τ * K.aZ9 p τ := by
  classical
  have acW (i : Fin m) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hleft (i : Fin m) : 0 ≤ t i.castSucc := by
    rw [← hta]; exact ht (Fin.zero_le _)
  have hright (i : Fin m) : t i.succ ≤ Real.sqrt τ := by
    rw [← htb]; exact ht (Fin.le_last _)
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc 0 (Real.sqrt τ) :=
    Icc_subset_Icc (hleft i) (hright i)
  have fpT (i : Fin m) : ∀ᶠ k in atTop,
      MapsTo (fun s => (paths k).curve (s ^ 2)) (Icc (t i.castSucc) (t i.succ)) (Q i) := by
    obtain ⟨δ, hδ, aby⟩ := (isCompact_Icc.image hγ).exists_cthickening_subset_open
      isOpen_interior (hQ i).2.1
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with k hk s hs
    apply interior_subset (aby ?_)
    exact Metric.mem_cthickening_of_dist_le _ (γ s) _ _ (mem_image_of_mem γ hs)
      (by simpa only [dist_comm] using (hk s (hsub i hs)).le)
  obtain ⟨N, htail⟩ := eventually_atTop.mp (Filter.eventually_all.mpr fpT)
  let q : ℕ → adA K.flow 0 0 τ := fun k => paths (k + N)
  let α : ℕ → ℝ → M := fun k s => (q k).curve (s ^ 2)
  have hshift : StrictMono (fun k : ℕ => k + N) := fun _ _ hij => Nat.add_lt_add_right hij N
  have eyq : TendstoUniformlyOn α γ atTop (Icc 0 (Real.sqrt τ)) := by
    intro U hU
    exact hshift.tendsto_atTop.eventually (hlim U hU)
  have hα (i : Fin m) (k : ℕ) : Ql (α k) (Icc (t i.castSucc) (t i.succ)) := by
    apply (q k).continuous.comp (continuous_id.pow 2).continuousOn
    intro s hs
    exact ⟨sq_nonneg s, (Real.le_sqrt (hsub i hs).1 hτ.le).mp (hsub i hs).2⟩
  have hreg (i : Fin m) (k : ℕ) :
      Qp (𝓘(ℝ, ℝ)) (𝓡 2) 1 (α k) (Ioo (t i.castSucc) (t i.succ)) := by
    apply (q k).regular.comp ((contDiff_id.pow 2).contMDiff.contMDiffOn)
    intro s hs
    have hs' := Ioo_subset_Ioo (hleft i) (hright i) hs
    exact ⟨sq_pos_of_pos hs'.1, (Real.lt_sqrt hs'.1.le).mp hs'.2⟩
  have hαQ (i : Fin m) (k : ℕ) : MapsTo (α k) (Icc (t i.castSucc) (t i.succ)) (Q i) :=
    htail (k + N) (Nat.le_add_left N k) i
  have hγQ (i : Fin m) : MapsTo γ (Icc (t i.castSucc) (t i.succ)) (Q i) :=
    fun s hs => interior_subset ((hQ i).2.1 (mem_image_of_mem γ hs))
  let C := 2 * ag4 K.flow 0 0 τ (paths 0).curve
  have hE (k : ℕ) : IntervalIntegrable (apu (K.flow.metric 0) (α k))
      volume 0 (Real.sqrt τ) ∧
      (∫ s in 0..Real.sqrt τ, apu (K.flow.metric 0) (α k) s) ≤ C := by
    have href := K.mlU (q k)
    have aek := f1j (q k) (K.flow.metric 0) href.1
    refine ⟨aek.1, ?_⟩
    rw [aek.2]
    exact mul_le_mul_of_nonneg_left (href.2.trans (hanti (Nat.zero_le (k + N)))) (by norm_num)
  have iEB (i : Fin m) (k : ℕ) : IntervalIntegrable
      (apu (K.flow.metric 0) (α k)) volume (t i.castSucc) (t i.succ) := by
    apply (hE k).1.mono_set
    simpa only [uIcc_of_le (acW i), uIcc_of_le (Real.sqrt_nonneg τ)] using hsub i
  have b4C (i : Fin m) (k : ℕ) :
      (∫ s in t i.castSucc..t i.succ, apu (K.flow.metric 0) (α k) s) ≤ C := by
    apply le_trans _ (hE k).2
    exact intervalIntegral.integral_mono_interval (hleft i) (acW i) (hright i)
      (Eventually.of_forall (bX3 _ _)) (hE k).1
  obtain ⟨v, w, B, φ, hφ, hv, anz, aaj⟩ :=
    j19 (K.flow.metric 0) (fun i => t i.castSucc) (fun i => t i.succ)
      acW x Q (fun i => (hQ i).1) (fun i => (hQ i).2.2) α γ hα hreg hαQ hγQ
      (fun i s hs => eyq.tendsto_at (hsub i hs)) iEB (fun _ => C) b4C
  have miS (i : Fin m) : TendstoUniformlyOn (fun k => α (φ k)) γ atTop
      (Icc (t i.castSucc) (t i.succ)) := by
    intro U hU
    exact hφ.tendsto_atTop.eventually ((eyq.mono (hsub i)) U hU)
  have aoS (i : Fin m) : Ql
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (K.flow.connection (0 - z.1 ^ 2)).aF z.2)
      (Icc (t i.castSucc) (t i.succ) ×ˢ Q i) :=
    K.eed (hleft i) (acW i) (Q i)
  have zQ (k : ℕ) :
      (∑ i : Fin m, ((∫ s in t i.castSucc..t i.succ,
        a4H K.flow 0 (x i) (s, α (φ k) s) (v i (φ k) s) (v i (φ k) s)) +
        ∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (K.flow.connection (0 - s ^ 2)).aF (α (φ k) s))) ≤
        ag4 K.flow 0 0 τ (q (φ k)).curve := by
    have afT := fpj (q (φ k))
    have aiE (i : Fin m) := eWB K.flow 0 (acW i) (x i) (α (φ k))
      (hreg i (φ k)) (fun s hs => (hQ i).2.2 (hαQ i (φ k) hs))
      ((aoS i).comp (continuousOn_id.prodMk (hα i (φ k)))
        (fun s hs => ⟨hs, hαQ i (φ k) hs⟩))
      (afT.1.mono_set (by
        simpa only [uIcc_of_le (acW i), uIcc_of_le (Real.sqrt_nonneg τ)] using hsub i))
      (v i (φ k)) (hv i (φ k)).2
    simp_rw [aiE]
    have hsum := qg7 t ht (axb K.flow 0 (α (φ k)))
      (by simpa only [hta, htb] using afT.1)
    rw [hsum, hta, htb]
    exact afT.2.le
  refine ⟨w, anz, ?_⟩
  exact @j2a 2 M inferInstance inferInstance inferInstance
    (Iic 0) K.flow 0 (Fin m) inferInstance (fun i => t i.castSucc) (fun i => t i.succ)
    acW x Q (fun i => (hQ i).1)
    (fun i => (hQ i).2.2)
    (fun _ s _ => show 0 - s ^ 2 ∈ Iic 0 from sub_nonpos.mpr (sq_nonneg s))
    aoS (fun k => α (φ k)) γ (fun i k => hα i (φ k))
    (fun _ => hγ.continuousOn) (fun i k => hαQ i (φ k)) hγQ miS
    (fun i k => v i (φ k)) w B (fun i k => (hv i (φ k)).1) aaj
    (fun k => ag4 K.flow 0 0 τ (q (φ k)).curve) _
    ((hmin.comp hshift.tendsto_atTop).comp hφ.tendsto_atTop) zQ
end PoincareMT.oz
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.oz
open aaE.aun
variable {M : Type u} [Qo M]
  [Qc (Qb ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
  [Qe M] [Qg M] [SecondCountableTopology M] [Qh M]
theorem qg9 (K : oz 2 M)
    {τ : ℝ} (hτ : 0 < τ)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hta : t 0 = 0) (htb : t (Fin.last m) = Real.sqrt τ)
    (γ : ℝ → M) (β : Fin m → ℝ → M)
    (hβ : ∀ i, Ql (β i) (Icc (t i.castSucc) (t i.succ)))
    (hβa : ∀ i, β i (t i.castSucc) = γ (t i.castSucc))
    (hβb : ∀ i, β i (t i.succ) = γ (t i.succ))
    (x : Fin m → M)
    (hsrc : ∀ i, MapsTo (β i) (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qb ℝ (Fin 2)) (x i)).source)
    (w : ∀ i : Fin m, aKq (Qb ℝ (Fin 2)) (t i.castSucc) (t i.succ))
    (anz : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      extChartAt (𝓡 2) (x i) (β i s) = extChartAt (𝓡 2) (x i) (β i (t i.castSucc)) +
        ∫ r in t i.castSucc..s, w i r) :
    2 * Real.sqrt τ * aat K.flow 0 (γ 0) (γ (Real.sqrt τ)) τ ≤
      ∑ i, ((∫ s in t i.castSucc..t i.succ,
        a4H K.flow 0 (x i) (s, β i s) (w i s) (w i s)) +
        ∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (K.flow.connection (0 - s ^ 2)).aF (β i s)) := by
  have htime (s : ℝ) (_hs : s ∈ Icc (t 0) (t (Fin.last m))) :
      0 - s ^ 2 ∈ Iic (0 : ℝ) := by simp only [mem_Iic]; nlinarith [sq_nonneg s]
  have aoS : Ql (fun z : ℝ × M =>
      2 * z.1 ^ 2 * (K.flow.connection (0 - z.1 ^ 2)).aF z.2)
      (Icc (t 0) (t (Fin.last m)) ×ˢ univ) := by
    rw [hta, htb]
    exact K.eed le_rfl (Real.sqrt_nonneg τ) univ
  obtain ⟨α, hα, _, hlim⟩ := jZJ K.flow 0 t ht htime
    aoS γ β hβ hβa hβb x hsrc w anz
  have hcont (k : ℕ) : Ql (α k) (Icc (Real.sqrt 0) (Real.sqrt τ)) :=
    (hα k).1.continuous.continuousOn
  have hreg (k : ℕ) : Qp (𝓘(ℝ, ℝ)) (𝓡 2) 1 (α k)
      (Ioo (Real.sqrt 0) (Real.sqrt τ)) := ((hα k).1.of_le (by simp)).contMDiffOn
  have hint (k : ℕ) : IntervalIntegrable (axb K.flow 0 (α k)) volume
      (Real.sqrt 0) (Real.sqrt τ) := by
    simpa only [hta, htb, Real.sqrt_zero] using (hα k).2.2.2
  have wL (r : ℝ) (hr : r ∈ Icc 0 τ) : 0 - r ∈ Iic (0 : ℝ) := by
    simpa only [mem_Iic, sub_nonpos] using hr.1
  let paths : ℕ → adA K.flow 0 0 τ := fun k =>
    dFj K.flow 0 0 τ le_rfl hτ (by simp) wL
      (α k) (hcont k) (hreg k) (hint k)
  have hstart (k : ℕ) : (paths k).curve 0 = γ 0 := by
    change α k (Real.sqrt 0) = γ 0
    simpa only [Real.sqrt_zero, hta] using (hα k).2.1
  have j6 (k : ℕ) : (paths k).curve τ = γ (Real.sqrt τ) := by
    change α k (Real.sqrt τ) = γ (Real.sqrt τ)
    simpa only [htb] using (hα k).2.2.1
  have afT (k : ℕ) : ag4 K.flow 0 0 τ (paths k).curve =
      ∫ s in t 0..t (Fin.last m), axb K.flow 0 (α k) s := by
    rw [fnH]
    simp only [hta, htb, Real.sqrt_zero]
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro k
  have h := (le_div_iff₀ (show 0 < 2 * Real.sqrt τ by positivity)).mp
    (K.cve (paths k) (hstart k) (j6 k))
  simpa only [afT, mul_comm] using h
theorem mlX (K : oz 2 M)
    {τ : ℝ} (hτ : 0 < τ)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hta : t 0 = 0) (htb : t (Fin.last m) = Real.sqrt τ)
    (γ : ℝ → M) (hγ : Ql γ (Icc (t 0) (t (Fin.last m))))
    (x : Fin m → M)
    (hsrc : ∀ i, MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qb ℝ (Fin 2)) (x i)).source)
    (w : ∀ i : Fin m, aKq (Qb ℝ (Fin 2)) (t i.castSucc) (t i.succ))
    (anz : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      extChartAt (𝓡 2) (x i) (γ s) = extChartAt (𝓡 2) (x i) (γ (t i.castSucc)) +
        ∫ r in t i.castSucc..s, w i r) :
    2 * Real.sqrt τ * aat K.flow 0 (γ 0) (γ (Real.sqrt τ)) τ ≤
      ∑ i, ((∫ s in t i.castSucc..t i.succ,
        a4H K.flow 0 (x i) (s, γ s) (w i s) (w i s)) +
        ∫ s in t i.castSucc..t i.succ,
          2 * s ^ 2 * (K.flow.connection (0 - s ^ 2)).aF (γ s)) := by
  exact K.qg9 hτ t ht hta htb γ (fun _ => γ)
    (fun i => hγ.mono (Icc_subset_Icc (ht (Fin.zero_le _)) (ht (Fin.le_last _))))
    (fun _ => rfl) (fun _ => rfl) x hsrc w anz
end PoincareMT.oz
end
section
set_option backward.isDefEq.respectTransparency true
open MeasureTheory Set
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.aaE.aun
variable {n : ℕ} {M : Type*} [Qo M]
  [Qc (Qb ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
noncomputable def a9q {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (x : M) (a b : ℝ) (γ : ℝ → M) (w : aKq (Qb ℝ (Fin n)) a b) : ℝ :=
  (∫ s in a..b, a4H F T x (s, γ s) (w s) (w s)) +
    ∫ s in a..b, 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (γ s)
end PoincareMT.aaE.aun
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem x8r (G54 : dBp.{u})
    (G55 : eOt.{u})
    {M : Type u} [Qa M] [Qe M] [Qg M]
    [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [CompactSpace M]
    [SimplyConnectedSpace M]
    (N : aPs (M := M)) (G : b5S N)
    (L : bIG G.certificate.flow) :
    Nonempty {P : dBn G.certificate.flow L //
      l6j G54 G55 P} := by
  classical
  let F := G.certificate.flow
  let : SimplyConnectedSpace (F.slice 0).carrier :=
    G.certificate.cH0.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have hzero : cvj (F.slice 0) := fun _ => inferInstance
  have hconn : IsConnected (univ : Set (F.slice 0).carrier) := isConnected_univ
  let W := x8s G54 G55 L hzero
  let A := Classical.choice (pUC G54 W hconn hzero
    (fun H _ => G.certificate.cRf (Icc 0 H) isCompact_Icc))
  let P : dBn F L := {
    witness := W
    l6p := fun _ _ _ => rfl
    aNP := A
    jzE := fun t ht C =>
      x8n C (pUD G54 L hzero t ht) }
  refine ⟨⟨P, ?_⟩⟩
  constructor
  · intro T hT hpost
    rfl
  · intro T hT hpost jW4
    rfl
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u v
namespace PoincareMT.je
variable {M : Type u} {X : Type v} [Qa M] [Qa X]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qe M] [Qg M] [T3Space M] [T3Space X]
theorem pJS
    {g : RiemannianMetric 3 M} (N : nJ g)
    (e : Qn M X) (hsource : N.carrier ⊆ e.source)
    {b : ℝ} (hb0 : -N.epsilon⁻¹ < b) (hb : b < N.epsilon⁻¹) :
    Qi (closure (e '' N.awn b)) ∧
      closure (e '' N.awn b) ⊆ e '' N.carrier := by
  let : T25Space X := T3Space.t25Space
  let : T2Space X := T25Space.t2Space
  have w7 := N.ewe hb0 hb
  have aUu := w7.2.trans hsource
  rw [← e.pwn w7.1 aUu]
  exact ⟨w7.1.image_of_continuousOn (e.continuousOn.mono aUu),
    image_mono w7.2⟩
variable [Qc (Qb ℝ (Fin 3)) X] [Qf (𝓡 3) ∞ X]
  [Qe X] [Qg X]
theorem xB4
    {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
    (N : nJ g) (E : d9 h) (D : aO h)
    (e : Qn M X) (hsource : N.carrier ⊆ e.source)
    (aeS : E.connection = D)
    (o7 : E.carrier = e '' N.j9.carrier)
    (yQ : E.dD = N.j9.dD ∘ e.symm)
    {y : X} (hy : y ∈ e '' N.vQ) {r : ℝ} (hr : 0 < r)
    (hbounded : BddAbove (D.aF '' h.ball y r))
    (hnormal : aem h D (h.ball y r) = r⁻¹ ^ 2) :
    h.ball y r ⊆ e '' N.awn (N.epsilon⁻¹ / 2) := by
  let b := N.epsilon⁻¹ / 2
  have hinv : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have abo : 200 ≤ N.epsilon⁻¹ := by
    have h := inv_anti₀ N.epsilon_pos N.aBZ
    norm_num at h
    exact h
  have fXq : 16 ≤ b := by dsimp only [b]; linarith
  have hb0 : -N.epsilon⁻¹ < b := by dsimp only [b]; linarith
  have hb : b < N.epsilon⁻¹ := by dsimp only [b]; linarith
  have w7 := pJS N e hsource hb0 hb
  have hopen : IsOpen (e '' N.awn b) :=
    e.isOpen_image_of_subset_source (N.cuR hb0 hb)
      ((N.dpX b).trans hsource)
  intro z hz
  by_contra byN
  obtain ⟨gamma, axj, aTx, kN, uj, _⟩ :=
    h.cY5 y z hz
  obtain ⟨t, ht, afW, _, aeP⟩ := kN.continuousOn.fll
    zero_le_one hopen (axj.symm ▸ image_mono (fun _ hx => Or.inl hx) hy)
    (aTx.symm ▸ byN)
  have dk8 := kN.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨a, ha, _, htail, hcenter⟩ := xB5 N E e hsource
    o7 yQ fXq hb ht.1.le dk8
    (fun s hs => w7.2 (aeP hs)) (axj.symm ▸ hy) afW
  have hprefix : h.edist y (gamma a) ≤ h.pathELength gamma 0 a := by
    rw [← axj]
    exact M36.fmL h ha.1
      (kN.mono (Icc_subset_Icc_right (ha.2.le.trans ht.2)))
  have lXk : E.center ∈ h.ball y r := by
    change h.edist y E.center < ENNReal.ofReal r
    calc
      _ ≤ h.edist y (gamma a) + h.edist (gamma a) E.center :=
        M36.cuN h y (gamma a) E.center
      _ ≤ h.pathELength gamma 0 a + h.pathELength gamma a t :=
        add_le_add hprefix hcenter
      _ = h.pathELength gamma 0 t := M36.iuE h gamma ha.1 ha.2.le
      _ ≤ h.pathELength gamma 0 1 := M36.dpO h gamma le_rfl ht.2
      _ < _ := uj
  have hR : D.aF E.center ≤ r⁻¹ ^ 2 := by
    rw [← hnormal]
    have h := le_csSup hbounded (mem_image_of_mem D.aF lXk)
    simpa only [aem, image_eq_range] using h
  have jg : E.scale⁻¹ ^ 2 = D.aF E.center := by
    rw [← aeS, E.aye, inv_pow,
      ← Real.rpow_mul_natCast E.aiy.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  have bn5 : r ≤ E.scale := by
    have hsq : E.scale⁻¹ ^ 2 ≤ r⁻¹ ^ 2 := jg.trans_le hR
    have hi := (sq_le_sq₀ (inv_nonneg.mpr E.iO.le) (inv_nonneg.mpr hr.le)).mp hsq
    exact (inv_le_inv₀ E.iO hr).mp hi
  have hcontradiction : ENNReal.ofReal r ≤ h.pathELength gamma 0 1 := by
    calc
      _ ≤ ENNReal.ofReal E.scale := ENNReal.ofReal_le_ofReal bn5
      _ ≤ ENNReal.ofReal (8 * E.scale) := ENNReal.ofReal_le_ofReal (by linarith [E.iO])
      _ ≤ h.pathELength gamma a t := htail
      _ ≤ h.pathELength gamma 0 1 := M36.dpO h gamma ha.1 ht.2
  exact not_lt_of_ge hcontradiction uj
theorem xB6
    {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
    (N : nJ g) (E : d9 h) (D : aO h)
    (e : Qn M X) (hsource : N.carrier ⊆ e.source)
    (aeS : E.connection = D)
    (o7 : E.carrier = e '' N.j9.carrier)
    (yQ : E.dD = N.j9.dD ∘ e.symm)
    {y : X} (hy : y ∈ e '' N.vQ) {r : ℝ} (hr : 0 < r)
    (hbounded : BddAbove (D.aF '' h.ball y r))
    (hnormal : aem h D (h.ball y r) = r⁻¹ ^ 2) :
    Qi (closure (h.ball y r)) ∧ closure (h.ball y r) ⊆ e '' N.carrier := by
  have hinv : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have w7 := pJS N e hsource
    (b := N.epsilon⁻¹ / 2) (by linarith) (by linarith)
  have hball := closure_mono (xB4
    N E D e hsource aeS o7 yQ hy hr hbounded hnormal)
  exact ⟨w7.1.of_isClosed_subset isClosed_closure hball, hball.trans w7.2⟩
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem xFn {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (aby : b + 8 < N.epsilon⁻¹)
    {gamma : ℝ → M} {s t : ℝ} (hst : s ≤ t)
    (kN : Qp 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc s t))
    (hmem : MapsTo gamma (Icc s t) N.carrier)
    (hstart : gamma s ∈ N.awn b)
    (ax8 : gamma t ∈ frontier (N.awn (b + 8))) :
    ENNReal.ofReal (7 * N.j9.scale / 2) ≤ g.pathELength gamma s t := by
  have hcont : Ql (N.a9h b ∘ gamma) (Icc s t) :=
    (N.jPL hb (by linarith)).comp kN.continuousOn hmem
  have fVF : N.a9h b (gamma s) = b :=
    N.ir6 hstart
  have dcZ : N.a9h b (gamma t) = b + 8 :=
    N.jPM (by linarith) aby (by linarith) ax8
  obtain ⟨a, ha, eVf, aw7⟩ := hcont.jPN hst
    (by simpa only [Function.comp_apply, fVF] using (show b ≤ b + 1 by linarith))
    (by simpa only [Function.comp_apply, dcZ] using (show b + 1 < b + 8 by linarith))
  change N.a9h b (gamma a) = b + 1 at eVf
  have htail : MapsTo gamma (Icc a t) N.j9.carrier := by
    intro v hv
    have j8 : b < N.a9h b (gamma v) := by
      rcases hv.1.eq_or_lt with heq | hlt
      · subst v
        rw [eVf]
        linarith
      · exact (show b < b + 1 by linarith).trans (aw7 v ⟨hlt, hv.2⟩)
    exact (N.dUe j8).1
  have haH : (N.j9.dD (gamma a)).2 = b + 1 := by
    have j8 : b < N.a9h b (gamma a) := by rw [eVf]; linarith
    exact (N.dUe j8).2.symm.trans eVf
  have htH : (N.j9.dD (gamma t)).2 = b + 8 := by
    have j8 : b < N.a9h b (gamma t) := by rw [dcZ]; linarith
    exact (N.dUe j8).2.symm.trans dcZ
  have hA : 0 < 2 / N.j9.scale := div_pos (by norm_num) N.j9.iO
  have avZ := N.j9.jPK hA.le
    (fun _ hx v => N.j9.ir5 hx v) ha.2.le
    (kN.mono (Icc_subset_Icc_left ha.1)) htail
  rw [htH, haH, show b + 8 - (b + 1) = 7 by ring] at avZ
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 7)] at avZ
  have uj : ENNReal.ofReal (7 * N.j9.scale / 2) ≤
      g.pathELength gamma a t := by
    apply (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top).mp
    apply le_trans _ avZ
    rw [← ENNReal.ofReal_mul hA.le,
      show (2 / N.j9.scale) * (7 * N.j9.scale / 2) = 7 by
        field_simp [N.j9.iO.ne']]
  exact uj.trans (M36.dpO g gamma ha.1 le_rfl)
theorem xFo {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (aby : b + 8 < N.epsilon⁻¹)
    {y : M} (hy : y ∈ N.awn b) {r : ℝ} (hr : 0 < r)
    (bn5 : r ≤ 2 * N.j9.scale) :
    g.ball y r ⊆ N.awn (b + 8) := by
  have hb8 : -N.epsilon⁻¹ < b + 8 := by linarith
  have w7 := N.ewe hb8 aby
  have hy8 : y ∈ N.awn (b + 8) := by
    rcases hy with lP | j6
    · exact Or.inl lP
    · exact Or.inr ⟨j6.1, j6.2.1, by linarith [j6.2.2]⟩
  intro z hz
  by_contra byN
  obtain ⟨gamma, axj, aTx, kN, uj, _⟩ :=
    g.cY5 y z hz
  obtain ⟨t, ht, afW, _, aeP⟩ := kN.continuousOn.fll
    zero_le_one (N.cuR hb8 aby)
    (axj.symm ▸ hy8) (aTx.symm ▸ byN)
  have avZ := xFn N hb aby ht.1.le
    (kN.mono (Icc_subset_Icc_right ht.2))
    (fun s hs => w7.2 (aeP hs)) (axj.symm ▸ hy) afW
  have ajC := avZ.trans (M36.dpO g gamma le_rfl ht.2)
  have aao : ENNReal.ofReal r ≤ ENNReal.ofReal (7 * N.j9.scale / 2) :=
    ENNReal.ofReal_le_ofReal (by linarith [N.j9.iO])
  exact not_lt_of_ge (aao.trans ajC) uj
theorem xFp {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (aby : b + 8 < N.epsilon⁻¹)
    {y : M} (hy : y ∈ N.awn b) {r : ℝ} (hr : 0 < r)
    (bn5 : r ≤ 2 * N.j9.scale) :
    Qi (closure (g.ball y r)) ∧ closure (g.ball y r) ⊆ N.carrier := by
  have w7 := N.ewe (b := b + 8) (by linarith) aby
  have hball := closure_mono (xFo N hb aby hy hr bn5)
  exact ⟨w7.1.of_isClosed_subset isClosed_closure hball, hball.trans w7.2⟩
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem pJG (P : kD.{u})
    {tau R K rho a b : ℝ} (kB : 0 < tau) (hK : 0 < K)
    (jD : 0 < rho) (atx : 2 * rho < R) (ha : 0 < a) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {M : Type u} [Qa M] [Qc E M]
      [Qf (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M],
      ∀ (F : bY 3 M (Icc (-tau) 0))
        (dQ : Qj (𝓡 3) (𝓡 3) E M ∞),
      dQ.source = Metric.ball 0 R →
      (∀ s ∈ Icc (-tau) 0, ∀ y ∈ dQ '' Metric.ball 0 R,
        (F.connection s).iQ y ≤ K) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * rho), ∀ v,
        a * ‖v‖ ^ 2 ≤ (F.metric 0).c7 dQ x v v ∧
          (F.metric 0).c7 dQ x v v ≤ b * ‖v‖ ^ 2) →
      ∀ s ∈ Icc (-(tau / 2)) 0, ∀ x ∈ Metric.ball 0 (3 * rho / 2),
        (F.connection s).aah j (dQ x) ≤ D := by
  let lower := a * Real.exp (-54 * K * tau)
  let r := fmU lower rho
  have jG : 0 < lower := mul_pos ha (Real.exp_pos _)
  have hr : 0 < r := lWK jG jD
  obtain ⟨D, hD, axL⟩ := P.bfE 3 j K (K * tau) r
    hK (mul_pos hK kB) hr
  refine ⟨D / (tau / 2) ^ ((j : ℝ) / 2), by positivity, ?_⟩
  intro M _ _ _ _ _ F dQ hsource kq yP s hs x hx
  have hcompact := lWL (F.metric (-tau)) dQ hsource
    jD atx jG
    (fun z hz v => (fXT kB hK.le atx F dQ
      kq yP ⟨le_rfl, by linarith only [kB]⟩ hz v).1) hx
  have hmap : (fun t : ℝ => t + -tau) '' Icc 0 tau ⊆ Icc (-tau) 0 := by
    rintro _ ⟨t, ht, rfl⟩
    constructor <;> linarith only [ht.1, ht.2]
  have hnontrivial : (Icc (0 : ℝ) tau).Nontrivial :=
    ⟨0, ⟨le_rfl, kB.le⟩, tau, ⟨kB.le, le_rfl⟩, kB.ne⟩
  let G := F.translate (-tau) hmap ordConnected_Icc hnontrivial
  have htime : tau ≤ (K * tau) / K := by rw [mul_div_cancel_left₀ tau hK.ne']
  have hG0 : G.metric 0 = F.metric (-tau) := by
    change F.metric (0 + -tau) = F.metric (-tau)
    rw [zero_add]
  have hGc : Qi (closure ((G.metric 0).ball (dQ x) r)) := by
    rw [hG0]
    exact hcompact.1
  have epe : ∀ t ∈ Icc 0 tau, ∀ y ∈ (G.metric 0).ball (dQ x) r,
      (G.connection t).iQ y ≤ K := by
    intro t ht y hy
    rw [hG0] at hy
    exact kq (t + -tau) (hmap ⟨t, ht, rfl⟩) y (hcompact.2 hy)
  have bS1 : dQ x ∈ (G.metric 0).ball (dQ x) (r / 2) := by
    change (G.metric 0).edist (dQ x) (dQ x) < ENNReal.ofReal (r / 2)
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have ht : s + tau ∈ Ioc 0 tau := by
    constructor <;> linarith only [hs.1, hs.2, kB]
  have hb := axL M tau kB htime G (dQ x) hGc epe (s + tau) ht _ bS1
  change (F.connection (s + tau + -tau)).aah j (dQ x) ≤ _ at hb
  rw [add_neg_cancel_right] at hb
  apply hb.trans (div_le_div_of_nonneg_left hD.le (by positivity) ?_)
  exact Real.rpow_le_rpow (by positivity) (by linarith only [hs.1]) (by positivity)
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
open M36 rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xAA {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 0)
    {p : E} (hp : ‖aDs p‖ ≤ 1) (v : E) :
    ‖v‖ ^ 2 ≤ apG u p v v ∧
      apG u p v v ≤ 4 * ‖v‖ ^ 2 := by
  have b6x := pJl hp v
  have hsplit := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v v)
    dcO
  change aTI v v + ahr v * ahr v =
    inner ℝ v v at hsplit
  rw [real_inner_self_eq_norm_sq] at hsplit
  have hH : 0 ≤ aTI v v := by
    rw [cuM]
    exact real_inner_self_nonneg
  have hV : 0 ≤ ahr v * ahr v := mul_self_nonneg _
  have ifm : 0 ≤ asv p v v -
      ahr v * ahr v := by
    linarith only [b6x.1, hsplit, hH]
  change ‖v‖ ^ 2 ≤ (1 - u) * asv p v v +
      u * (ahr v * ahr v) ∧
    (1 - u) * asv p v v +
      u * (ahr v * ahr v) ≤ 4 * ‖v‖ ^ 2
  constructor
  · nlinarith only [b6x.1, mul_nonneg (neg_nonneg.mpr hu.2) ifm]
  · have xg : 0 ≤ 1 - u := by linarith only [hu.2]
    have hup := mul_le_mul_of_nonneg_left b6x.2 xg
    have htime := mul_le_mul_of_nonneg_right hu.1 (sq_nonneg ‖v‖)
    nlinarith only [hup, htime, mul_nonpos_of_nonpos_of_nonneg hu.2 hV]
theorem xAC (u : ℝ) (q : aZ) (s : ℝ)
    (p v w : E) :
    ada u (aw9 q s p)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (aw9 q s) p v)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (aw9 q s) p w) =
      apG u p v w := by
  have hzero := pJm q s p v w
  rw [cJh, cJh] at hzero ⊢
  simp only [ada, apG, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul] at hzero ⊢
  rw [← hzero]
  ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
open Proofs.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
theorem jUb {epsilon dUP c : ℝ}
    (hdom : ∀ r ∈ Ioo (-dUP⁻¹) dUP⁻¹,
      r + c ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (B : e8 → V →L[ℝ] V →L[ℝ] ℝ)
    (hB : akJ epsilon (fun z v w => B z v w)) :
    akJ dUP
      (awJ 1 c (fun z v w => B z v w)) := by
  intro q a b
  have hA : ContDiff ℝ ∞ (aCj 1 c) :=
    contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)
  have hmaps : MapsTo (aCj 1 c)
      ((chartAt E₂ q).target ×ˢ Ioo (-dUP⁻¹) dUP⁻¹)
      ((chartAt E₂ q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) := by
    intro p hp
    exact ⟨hp.1, by simpa only [aCj, one_mul] using hdom p.2 hp.2⟩
  have hcomp := (hB q a b).comp hA.contDiffOn hmaps
  have hprod : ContDiffOn ℝ ∞ (fun p : V =>
      aNf 1 a * aNf 1 b *
        vh (fun z v w => B z v w) (chartAt E₂ q)
          (aCj 1 c p) a b)
      ((chartAt E₂ q).target ×ˢ Ioo (-dUP⁻¹) dUP⁻¹) :=
    contDiffOn_const.mul hcomp
  exact hprod.congr fun p _ =>
    ew6 1 c B q p a b
theorem xFm
    {epsilon dUP c K : ℝ}
    (hdom : ∀ r ∈ Icc (-dUP⁻¹) dUP⁻¹,
      r + c ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (B D : e8 → V →L[ℝ] V →L[ℝ] ℝ)
    (hB : akJ epsilon (fun z v w => B z v w))
    (hD : akJ epsilon (fun z v w => D z v w))
    (m : ℕ)
    (yJ : ∀ q : aZ, ∀ r ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (fun z v w => B z v w) (chartAt E₂ q) y a b -
          vh (fun z v w => D z v w) (chartAt E₂ q) y a b)
            (0, r)‖ ≤ K) :
    ∀ q : aZ, ∀ r ∈ Icc (-dUP⁻¹) dUP⁻¹,
      ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh
            (awJ 1 c (fun z v w => B z v w)) (chartAt E₂ q) y a b -
          vh
            (awJ 1 c (fun z v w => D z v w)) (chartAt E₂ q) y a b)
            (0, r)‖ ≤ K := by
  intro q r hr j hj a b
  let f : V → ℝ := fun y =>
    vh (fun z v w => B z v w) (chartAt E₂ q) y a b -
      vh (fun z v w => D z v w) (chartAt E₂ q) y a b
  have hpoint : aCj 1 c (0, r) = (0, r + c) := by
    simp only [aCj, one_mul]
  have hmem : (0, r + c) ∈ (chartAt E₂ q).target ×ˢ
      Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    refine ⟨?_, hdom r hr⟩
    rw [bfL]
    trivial
  have hf : ContDiffAt ℝ ∞ f (aCj 1 c (0, r)) := by
    rw [hpoint]
    exact ((hB q a b).contDiffAt
      (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hmem)).sub
      ((hD q a b).contDiffAt
        (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hmem))
  have aiL (i : Fin 3) : aNf 1 i = 1 := by
    simp [aNf]
  have heq : (fun y =>
      vh
        (awJ 1 c (fun z v w => B z v w)) (chartAt E₂ q) y a b -
      vh
        (awJ 1 c (fun z v w => D z v w)) (chartAt E₂ q) y a b) =
      (fun y => (1 : ℝ) * f (aCj 1 c y)) := by
    funext y
    rw [ew6,
      ew6, aiL a, aiL b]
    simp only [one_mul, f]
  rw [heq]
  have h := pK9 (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    c 1 (by norm_num) f (0, r) j hf
  rw [hpoint] at h
  exact h.trans (yJ q _ (hdom r hr) j hj a b)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qe M] [Qg M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem xuA (N : nJ g)
    {b epsilon : ℝ} (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹)
    (hepsilon : 0 < epsilon) (bIr : epsilon ≤ 1 / 200)
    (E B : d9 g) (hEe : E.epsilon = epsilon) (hBe : B.epsilon = epsilon)
    (hED : E.connection = N.connection) (hBD : B.connection = N.connection)
    (bXv : E.carrier = N.j9.region b N.epsilon⁻¹)
    (dmW : B.carrier ⊆ N.carrier)
    (cBq : B.lK =
      N.j9.cO '' (univ ×ˢ ({b} : Set ℝ)))
    (abH : B.lK ⊆
      closure (E.region (-epsilon⁻¹) (-epsilon⁻¹ / 2)))
    (radius : M → ℝ) (bound : ℝ) (hbound : N.aan⁻¹ < bound)
    (ahJ : ∀ y ∈ N.awn b,
      0 < radius y ∧
      aem g N.connection (g.ball y (radius y)) = (radius y)⁻¹ ^ 2 ∧
      Qi (closure (g.ball y (radius y))) ∧
      closure (g.ball y (radius y)) ⊆ N.carrier ∧
      ENNReal.ofReal (bound * radius y ^ 3) ≤ m7 g (g.ball y (radius y))) :
    ∃ H : nJ g,
      H.epsilon = epsilon ∧ H.aan = N.aan ∧
      H.carrier = N.carrier ∧ H.connection = N.connection ∧
      H.vQ = closure (N.awn b) ∧ H.core = N.awn b ∧
      N.core ⊆ H.core := by
  have apj := xuC N hb hb'
  have lP : N.core ⊆ N.awn b := by
    simpa only [jTx N hb hb'] using apj.2.2
  let H : nJ g := {
    epsilon := epsilon
    epsilon_pos := hepsilon
    aBZ := bIr
    aan := N.aan
    axN := N.axN
    carrier := N.carrier
    rO := N.rO
    vQ := closure (N.awn b)
    aCB := apj.1
    core := N.awn b
    aA1 := N.aA1.mono lP
    ar6 := (jTx N hb hb').symm
    puncture := N.puncture
    aqJ := N.aqJ
    aIN := N.aIN
    connection := N.connection
    j9 := E
    afa := hEe
    aoh := by
      rw [bXv]
      exact fun _ hx => N.aoh hx.1
    baK := hED
    al8 := by
      rw [bXv]
      exact ivJ N hb hb'
    aa4 := B.lK
    tZ := B
    aA0 := hBe
    aEz := dmW
    bq1 := hBD
    ar5 := rfl
    a87 := by
      rw [bXv, xuD N hb hb']
      exact cBq
    aUy := abH
    aoY := B.abQ.trans dmW
    aFw :=
      (lXd N hb hb').trans cBq.symm
    bdR := by
      intro x hx
      apply xuE N hb hb'
      rwa [lXd N hb hb', ← cBq]
    ahx := N.ahx
    aPT := N.aPT
    aKj := N.aKj
    aUB := N.aUB
    ajj := radius
    aOC := fun y hy => (ahJ y hy).1
    a28 := fun y hy => (ahJ y hy).2.1
    aZP := fun y hy => (ahJ y hy).2.2.2.1
    boL := fun y hy => (ahJ y hy).2.2.1
    bkV := ⟨bound, hbound, fun y hy => (ahJ y hy).2.2.2.2⟩
    aND := N.aND
    aUC := N.aUC }
  exact ⟨H, rfl, rfl, rfl, rfl, rfl, rfl, lP⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V₃" => n6
variable {J : Set ℝ} (L : akC.{u} J)
private local instance : Qa L.carrier.carrier := L.carrier.topologicalSpace
private local instance : Qc E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance : Qf (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
theorem xQp
    (N : d9 (L.flow.metric 0)) (hcenter : N.center = L.base)
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun s => oP (L.flow.metric s) N.cO)) :
    ∃ N' : d9 (L.flow.metric 0),
      N'.epsilon = N.epsilon ∧ N'.center = L.base ∧
      N'.connection = L.flow.connection 0 ∧ N'.scale = 1 ∧
      ∃ K : Set L.rS.carrier, Qi K ∧ N'.carrier ⊆ K ∧
        aiP N'.epsilon (Ioc (-1 : ℝ) 0)
          (fun s => oP (L.flow.metric s) N'.cO) := by
  let B : ℝ → e8 → V₃ →L[ℝ] V₃ →L[ℝ] ℝ := fun s z =>
    let g : E₃ →L[ℝ] E₃ →L[ℝ] ℝ := (L.flow.metric s).inner (N.cO z)
    let d : V₃ →L[ℝ] E₃ :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z
    g.bilinearComp d d
  have hB : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun s z v w => B s z v w) := acg
  obtain ⟨lambda, aaY, xQL⟩ := lXX
    N.epsilon_pos (fun _ hs => hs.2) B hB
  have hzero : |(0 : ℝ)| < (1 - lambda) * N.epsilon⁻¹ := by
    rw [abs_zero]
    exact mul_pos (sub_pos.mpr aaY.2) (inv_pos.mpr N.epsilon_pos)
  have aiA : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun s => oP (L.flow.metric s)
        (N.cO ∘ ayO lambda 0)) := by
    apply (xQL 0 hzero).congr_cylinder
    intro s _hs z hz v w
    exact pHZ N _ aaY hzero hz v w
  have hc : N.center ∈ N.carrier :=
    N.abQ N.aay
  have ju : (N.dD N.center).2 = 0 := by
    have hmem := N.aay
    rw [N.amF] at hmem
    obtain ⟨⟨q, z⟩, ⟨_hq, hz⟩, hpoint⟩ := hmem
    have hz0 : z = 0 := hz
    subst z
    have mJ : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
    rw [← hpoint]
    exact congrArg Prod.snd (N.cnq (z := (q, 0)) mJ)
  have hscalar : (L.flow.connection 0).aF N.center = 1 := by
    rw [hcenter]
    exact L.bC9
  have h0 : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  have lZ : acF N.epsilon 0 (fun z v w =>
      (L.flow.connection 0).aF N.center *
        oP (L.flow.metric 0)
          (N.cO ∘ ayO lambda 0) z v w) := by
    rw [hscalar]
    simpa only [one_mul] using
      (show acF N.epsilon 0
        (oP (L.flow.metric 0)
          (N.cO ∘ ayO lambda 0)) from
        ⟨aiA.1 0 h0, aiA.2.choose, aiA.2.choose_spec.1,
          aiA.2.choose_spec.2 0 h0⟩)
  obtain ⟨N', hepsilon, bdS, _hcarrier, apV, _hinverse,
    _hsphere, aeS, _hcoord⟩ :=
    pHI N aaY hzero N.center hc ju
      (L.flow.connection 0) (by rw [hscalar]; norm_num) lZ
  have jg : N'.scale = 1 := by
    rw [N'.aye, aeS, bdS, hscalar]
    norm_num
  let S := ayO lambda 0 '' (univ ×ˢ Icc (-N.epsilon⁻¹) N.epsilon⁻¹)
  let K := N.cO '' S
  have hS := xxz N.epsilon_pos aaY hzero
  have hK : Qi K := hS.1.image_of_continuousOn
    (N.acz.continuousOn.mono hS.2)
  refine ⟨N', hepsilon, bdS.trans hcenter, aeS, jg, K, hK, ?_, ?_⟩
  · intro y hy
    let z := N'.dD y
    have hz := (N'.aa3 y hy).2
    rw [hepsilon] at hz
    have hpoint : N'.cO z = y := by
      have h := congrArg (fun p : N'.carrier => (p : L.carrier.carrier))
        (N'.dD_right y hy)
      rw [N'.cO_eq] at h
      exact h
    refine ⟨ayO lambda 0 z,
      ⟨z, ⟨mem_univ _, hz.1.le, hz.2.le⟩, rfl⟩, ?_⟩
    exact (congrFun apV z).symm.trans hpoint
  · rw [hepsilon, apV]
    exact aiA
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem gIB
    {M : Type u} [Qa M] [Qc E M]
    [Qf (𝓡 3) ∞ M] [T2Space M] {τ R K ρ a0 b0 : ℝ}
    (hτ : 0 < τ) (hK : 0 ≤ K) (hρR : 2 * ρ < R)
    (F : bY 3 M (Icc (-τ) 0))
    (Φ : Qj (𝓡 3) (𝓡 3) E M ∞)
    (kq : ∀ t ∈ Icc (-τ) 0, ∀ y ∈ Φ '' Metric.ball 0 R,
      (F.connection t).iQ y ≤ K)
    (yP : ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ v : E,
      a0 * ‖v‖ ^ 2 ≤ (F.metric 0).c7 Φ x v v ∧
        (F.metric 0).c7 Φ x v v ≤ b0 * ‖v‖ ^ 2)
    {t : ℝ} (ht : t ∈ Icc (-τ) 0) {x : E}
    (hx : x ∈ Metric.closedBall 0 (2 * ρ)) (v : E) :
    (a0 * Real.exp (-54 * K * τ)) * ‖v‖ ^ 2 ≤
        (F.metric t).c7 Φ x v v ∧
      (F.metric t).c7 Φ x v v ≤
        (b0 * Real.exp (54 * K * τ)) * ‖v‖ ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨by linarith, le_rfl⟩
  let w := mfderiv (𝓡 3) (𝓡 3) Φ x v
  have hnonneg (s : ℝ) : 0 ≤ (F.metric s).inner (Φ x) w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact ((F.metric s).pos _ _ hw).le
  have m5 : ∀ s ∈ Icc (-τ) 0,
      |(F.connection s).e4 (Φ x) w w| ≤ (27 * K) * (F.metric s).inner (Φ x) w w := by
    intro s hs
    have h := (F.connection s).bxt (Φ x) w
    have hdim : Module.finrank ℝ (Qd (𝓡 3) (Φ x)) = 3 :=
      finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at h
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (kq s hs _
        ⟨x, Metric.closedBall_subset_ball hρR hx, rfl⟩) (by norm_num)) (hnonneg s))
  have htime := F.cHo (convex_Icc (-τ) 0) (Subset.refl _)
    (Φ x) w (27 * K) m5 h0 ht
  have kB : |t - 0| ≤ τ := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hlo : Real.exp (-54 * K * τ) * (F.metric 0).c7 Φ x v v ≤
      (F.metric t).c7 Φ x v v := by
    apply le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hnonneg 0)) htime.1
    nlinarith [mul_le_mul_of_nonneg_left kB (by positivity : 0 ≤ 54 * K)]
  have hhi : (F.metric t).c7 Φ x v v ≤
      Real.exp (54 * K * τ) * (F.metric 0).c7 Φ x v v := by
    apply htime.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hnonneg 0))
    nlinarith [mul_le_mul_of_nonneg_left kB (by positivity : 0 ≤ 54 * K)]
  constructor
  · calc
      _ = Real.exp (-54 * K * τ) * (a0 * ‖v‖ ^ 2) := by ring
      _ ≤ Real.exp (-54 * K * τ) * (F.metric 0).c7 Φ x v v :=
        mul_le_mul_of_nonneg_left (yP x hx v).1 (Real.exp_pos _).le
      _ ≤ _ := hlo
  · apply hhi.trans
    calc
      _ ≤ Real.exp (54 * K * τ) * (b0 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (yP x hx v).2 (Real.exp_pos _).le
      _ = _ := by ring
theorem xN0 (P : kD.{u})
    {τ R K ρ a0 b0 : ℝ} (hτ : 0 < τ) (hK : 0 < K)
    (hρ : 0 < ρ) (hρR : 2 * ρ < R) (ha0 : 0 < a0) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {M : Type u} [Qa M] [Qc E M]
      [Qf (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M],
      ∀ (F : bY 3 M (Icc (-τ) 0))
        (Φ : Qj (𝓡 3) (𝓡 3) E M ∞),
      Φ.source = Metric.ball 0 R →
      (∀ t ∈ Icc (-τ) 0, ∀ y ∈ Φ '' Metric.ball 0 R,
        (F.connection t).iQ y ≤ K) →
      (∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ v : E,
        a0 * ‖v‖ ^ 2 ≤ (F.metric 0).c7 Φ x v v ∧
          (F.metric 0).c7 Φ x v v ≤ b0 * ‖v‖ ^ 2) →
      ∀ t ∈ Icc (-(τ / 2)) 0, ∀ x ∈ Metric.ball 0 (3 * ρ / 2),
        (F.connection t).aah j (Φ x) ≤ D := by
  let a := a0 * Real.exp (-54 * K * τ)
  let r := fmU a ρ
  have ha : 0 < a := mul_pos ha0 (Real.exp_pos _)
  have hr : 0 < r := lWK ha hρ
  obtain ⟨D, hD, axL⟩ := P.bfE 3 j K (K * τ) r
    hK (mul_pos hK hτ) hr
  refine ⟨D / (τ / 2) ^ ((j : ℝ) / 2), by positivity, ?_⟩
  intro M _ _ _ _ _ F Φ hsource kq yP t ht x hx
  have hcompact := lWL (F.metric (-τ)) Φ hsource
    hρ hρR ha
    (fun z hz v => (gIB hτ hK.le hρR F Φ kq yP
      ⟨le_rfl, by linarith⟩ hz v).1) hx
  have hmap : (fun s : ℝ => s + -τ) '' Icc 0 τ ⊆ Icc (-τ) 0 := by
    rintro _ ⟨s, hs, rfl⟩
    constructor <;> linarith [hs.1, hs.2]
  have hnontrivial : (Icc (0 : ℝ) τ).Nontrivial :=
    ⟨0, ⟨le_rfl, hτ.le⟩, τ, ⟨hτ.le, le_rfl⟩, hτ.ne⟩
  let G := F.translate (-τ) hmap ordConnected_Icc hnontrivial
  have htime : τ ≤ (K * τ) / K := by rw [mul_div_cancel_left₀ τ hK.ne']
  have hG0 : G.metric 0 = F.metric (-τ) := by
    change F.metric (0 + -τ) = F.metric (-τ)
    rw [zero_add]
  have hGc : Qi (closure ((G.metric 0).ball (Φ x) r)) := by
    rw [hG0]
    exact hcompact.1
  have epe : ∀ s ∈ Icc 0 τ, ∀ y ∈ (G.metric 0).ball (Φ x) r,
      (G.connection s).iQ y ≤ K := by
    intro s hs y hy
    rw [hG0] at hy
    exact kq (s + -τ) (hmap ⟨s, hs, rfl⟩) y (hcompact.2 hy)
  have bS1 : Φ x ∈ (G.metric 0).ball (Φ x) (r / 2) := by
    change (G.metric 0).edist (Φ x) (Φ x) < ENNReal.ofReal (r / 2)
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hs : t + τ ∈ Ioc 0 τ := by constructor <;> linarith [ht.1, ht.2]
  have hb := axL M τ hτ htime G (Φ x) hGc epe (t + τ) hs _ bS1
  change (F.connection (t + τ + -τ)).aah j (Φ x) ≤ _ at hb
  rw [add_neg_cancel_right] at hb
  apply hb.trans (div_le_div_of_nonneg_left hD.le (by positivity) ?_)
  exact Real.rpow_le_rpow (by positivity) (by linarith [ht.1]) (by positivity)
end PoincareMT.je
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.Proofs.je
variable {X : Type u} {Y : Type v} [Qa X] [Qa Y]
  [Qc (Qb ℝ (Fin 3)) X]
  [Qc (Qb ℝ (Fin 3)) Y]
  [Qf (𝓡 3) ∞ X] [Qf (𝓡 3) ∞ Y]
private theorem xlq
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    (D : Qj (𝓡 3) (𝓡 3) X Y ∞) (C : ℝ)
    (jG : ∀ x ∈ D.source, ∀ w : Qd (𝓡 3) x,
      g.inner x w w ≤ C ^ 2 * h.inner (D x) (mfderiv (𝓡 3) (𝓡 3) D x w)
        (mfderiv (𝓡 3) (𝓡 3) D x w))
    {y : Y} (hy : y ∈ D.target) (w : Qd (𝓡 3) y) :
    g.inner (D.symm y) (mfderiv (𝓡 3) (𝓡 3) D.symm y w)
      (mfderiv (𝓡 3) (𝓡 3) D.symm y w) ≤ C ^ 2 * h.inner y w w := by
  have he : D.toOpenPartialHomeomorph.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨D.mdifferentiableOn (by simp), D.symm.mdifferentiableOn (by simp)⟩
  have hd : (mfderiv (𝓡 3) (𝓡 3) D (D.symm y)).comp
      (mfderiv (𝓡 3) (𝓡 3) D.symm y) =
        ContinuousLinearMap.id ℝ (Qd (𝓡 3) y) := he.comp_symm_deriv hy
  have hw : mfderiv (𝓡 3) (𝓡 3) D (D.symm y)
      (mfderiv (𝓡 3) (𝓡 3) D.symm y w) = w := congrArg (fun A => A w) hd
  have hm := jG (D.symm y) (D.map_target hy)
    (mfderiv (𝓡 3) (𝓡 3) D.symm y w)
  rw [hw] at hm
  have hright : D.toPartialEquiv (D.symm.toPartialEquiv y) = y := D.right_inv hy
  exact hm.trans_eq (congrArg (fun z : Y => C ^ 2 * h.inner z w w) hright)
theorem lVm [RegularSpace X] [T2Space Y]
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    (D : Qj (𝓡 3) (𝓡 3) X Y ∞) {C : ℝ} (hC : 0 < C)
    (jG : ∀ x ∈ D.source, ∀ w : Qd (𝓡 3) x,
      g.inner x w w ≤ C ^ 2 * h.inner (D x) (mfderiv (𝓡 3) (𝓡 3) D x w)
        (mfderiv (𝓡 3) (𝓡 3) D x w))
    (p : X) {r : ℝ} (hr : 0 < r)
    (hcompact : Qi (closure (g.ball p r)))
    (hsource : closure (g.ball p r) ⊆ D.source) :
    h.ball (D p) (r / C) ⊆ D '' g.ball p r := by
  have hopen : IsOpen (g.ball p r) :=
    isOpen_Iio.preimage ((M36.cnk g).comp
      (continuous_const.prodMk continuous_id))
  have hDs := D.toOpenPartialHomeomorph.isOpen_image_of_subset_source hopen
    (subset_closure.trans hsource)
  have hclosure := D.toOpenPartialHomeomorph.eTH hcompact hsource
  have afW := D.toOpenPartialHomeomorph.iqR
    hopen hcompact hsource
  change IsOpen (D '' g.ball p r) at hDs
  change D '' closure (g.ball p r) = closure (D '' g.ball p r) at hclosure
  change D '' frontier (g.ball p r) = frontier (D '' g.ball p r) at afW
  have hp : p ∈ g.ball p r := by
    change g.edist p p < ENNReal.ofReal r
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hr
  have htarget : closure (D '' g.ball p r) ⊆ D.target := by
    rw [← hclosure]
    rintro _ ⟨x, hx, rfl⟩
    exact D.map_source (hsource hx)
  let k := aEY g (C⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hC))
  apply h.fUQ k D.symm hDs (mem_image_of_mem D hp)
  · intro y hy
    exact D.symm.contMDiffOn.contMDiffAt (D.open_target.mem_nhds (htarget hy))
  · intro y hy w
    have hm := xlq g h D C jG (htarget hy) w
    change (aEY g (C⁻¹ ^ 2) _).inner _ _ _ ≤ _
    rw [dpM]
    calc
      _ ≤ C⁻¹ ^ 2 * (C ^ 2 * h.inner y w w) :=
        mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      _ = _ := by field_simp
  · intro y hy
    rw [← afW] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have dzY : D.symm.toPartialEquiv (D.toPartialEquiv p) = p :=
      D.left_inv (hsource (subset_closure hp))
    have lVp : D.symm.toPartialEquiv (D.toPartialEquiv x) = x := D.left_inv (hsource hx.1)
    rw [dzY, lVp]
    have hnot : x ∉ g.ball p r := by simpa only [hopen.interior_eq] using hx.2
    have hdist : ENNReal.ofReal r ≤ g.edist p x := le_of_not_gt hnot
    change ENNReal.ofReal (r / C) ≤ (aEY g (C⁻¹ ^ 2) _).edist p x
    rw [iqQ, Real.sqrt_sq (inv_pos.mpr hC).le]
    calc
      ENNReal.ofReal (r / C) = ENNReal.ofReal C⁻¹ * ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_mul (inv_pos.mpr hC).le]
        congr 1
        rw [div_eq_mul_inv, mul_comm]
      _ ≤ _ := mul_le_mul_right hdist _
theorem pEe [T3Space X] [T3Space Y]
    [SecondCountableTopology X] [Qe X] [Qe Y]
    [Qg X] [Qg Y]
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    (D : Qj (𝓡 3) (𝓡 3) X Y ∞) {C : ℝ} (hC : 0 < C)
    (jG : ∀ x ∈ D.source, ∀ w : Qd (𝓡 3) x,
      g.inner x w w ≤ C ^ 2 * h.inner (D x) (mfderiv (𝓡 3) (𝓡 3) D x w)
        (mfderiv (𝓡 3) (𝓡 3) D x w))
    (j4 : ∀ x ∈ D.source, ∀ w : Qd (𝓡 3) x,
      h.inner (D x) (mfderiv (𝓡 3) (𝓡 3) D x w)
        (mfderiv (𝓡 3) (𝓡 3) D x w) ≤ C ^ 2 * g.inner x w w)
    (p : X) {r : ℝ} (hr : 0 < r)
    (hcompact : Qi (closure (g.ball p r)))
    (hsource : closure (g.ball p r) ⊆ D.source) :
    m7 h (h.ball (D p) (r / C)) ≤
      ENNReal.ofReal C ^ 3 * m7 g (g.ball p r) := by
  have hcover := lVm g h D hC jG p hr hcompact hsource
  have hnorm : ∀ x ∈ D.source, ∀ w : Qd (𝓡 3) x,
      h.cV (D x) (mfderiv (𝓡 3) (𝓡 3) D x w) ≤ C * g.cV x w := by
    intro x hx w
    unfold RiemannianMetric.cV
    apply (Real.sqrt_le_sqrt (j4 x hx w)).trans_eq
    rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le]
  have hopen : IsOpen (g.ball p r) :=
    isOpen_Iio.preimage ((M36.cnk g).comp
      (continuous_const.prodMk continuous_id))
  exact (measure_mono hcover).trans
    (nD.dEt g h
      D.toOpenPartialHomeomorph (D.contMDiffOn.of_le (by simp)) hC hnorm
      hopen.measurableSet (subset_closure.trans hsource))
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
variable {F : kW.{u}} {C B : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
  (e : rJ F C origin scale I U)
  (D : Qj (𝓡 3) (𝓡 3) B.carrier C.carrier ∞)
  (V : Set B.carrier) (hV : V ⊆ D.source) (hmaps : MapsTo D V U)
noncomputable def eU0 : rJ F B origin scale I V := by
  have himage (s : ℝ) (hs : s ∈ I) :
      (e.forward s hs ∘ D) '' V ⊆ e.forward s hs '' U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨D x, hmaps hx, rfl⟩
  refine {
    iO := e.iO
    aJd := e.aJd
    afN := e.afN
    forward := fun s hs => e.forward s hs ∘ D
    inverse := fun s hs => D.symm ∘ e.inverse s hs
    aa6 := fun s hs => (e.aa6 s hs).comp
      (D.contMDiffOn.mono hV) hmaps
    yF := ?_
    tA := ?_
    z7 := ?_
    aNd := fun a b hab hJ hS s hs t ht hs' ht' x hx =>
      e.aNd a b hab hJ hS s hs t ht hs' ht' (D x) (hmaps hx)
    bcA := fun s hs hT _ aXo =>
      (himage s hs).trans (e.bcA s hs hT aXo)
    aVR := fun s hs hT _ t ht ht' x hx =>
      e.aVR s hs hT t ht ht' (D x) (hmaps hx)
    aY5 := fun s hs hT _ t ht ht' x hx =>
      e.aY5 s hs hT t ht ht' (D x) (hmaps hx)
  }
  · intro s hs
    apply D.symm.contMDiffOn.comp ((e.yF s hs).mono (himage s hs))
    rintro _ ⟨x, hx, rfl⟩
    change e.inverse s hs (e.forward s hs (D x)) ∈ D.target
    rw [e.tA s hs (hmaps hx)]
    exact D.map_source (hV hx)
  · intro s hs x hx
    dsimp only [Function.comp_apply]
    rw [e.tA s hs (hmaps hx)]
    exact D.left_inv (hV hx)
  · rintro s hs _ ⟨x, hx, rfl⟩
    dsimp only [Function.comp_apply]
    rw [e.tA s hs (hmaps hx)]
    exact congrArg (fun z => e.forward s hs (D z)) (D.left_inv (hV hx))
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qa M] [T3Space M] [SecondCountableTopology M]
  [Qe M] [Qg M]
  [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
theorem xxM
    (g : RiemannianMetric 3 M) (D : aO g) (q z : M)
    {r d s k K : ℝ} (hr : 0 < r) (hd : 0 < d) (hdr : d ≤ r)
    (hs : 0 < s) (hsr : s ≤ 3 * r) (hk : 0 < k) (hK : 0 < K)
    (lZ : g.edist q z < ENNReal.ofReal (2 * r))
    (hcompact : Qi (closure (g.ball q (3 * r))))
    (kq : ∀ y ∈ g.ball q (3 * r), D.iQ y ≤ K)
    (z9 : ENNReal.ofReal (k * d ^ 3) ≤ m7 g (g.ball z d)) :
    ENNReal.ofReal ((Real.cosh (3 * r * Real.sqrt K))⁻¹ ^ 2 *
      (k * d ^ 3 / (3 * r) ^ 3) * s ^ 3) ≤
        m7 g (g.ball q s) := by
  have o9 : 0 < 3 * r := mul_pos (by norm_num) hr
  have hsub : g.ball z d ⊆ g.ball q (3 * r) := by
    intro y hy
    change g.edist q y < ENNReal.ofReal (3 * r)
    have hadd := ENNReal.add_lt_add lZ hy
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 2 * r) hd.le] at hadd
    exact ((M36.cuN g q z y).trans_lt hadd).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))
  let A := 3 * r * Real.sqrt K
  have hA : 0 < A := mul_pos o9 (Real.sqrt_pos.mpr hK)
  have hnorm : (A / (3 * r)) ^ 2 = K := by
    dsimp only [A]
    rw [mul_div_cancel_left₀ _ o9.ne', Real.sq_sqrt hK.le]
  have aqD : 0 < k * d ^ 3 / (3 * r) ^ 3 :=
    div_pos (mul_pos hk (pow_pos hd _)) (pow_pos o9 _)
  have xJh : ENNReal.ofReal ((k * d ^ 3 / (3 * r) ^ 3) * (3 * r) ^ 3) ≤
      m7 g (g.ball q (3 * r)) := by
    rw [div_mul_cancel₀ _ (pow_ne_zero _ o9.ne')]
    exact z9.trans (measure_mono hsub)
  exact wI.l0L g D q hA o9 hs hsr aqD hcompact
    (fun y hy => (kq y hy).trans_eq hnorm.symm) xJh
theorem xxL {r d k K : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hk : 0 < k) :
    0 < (Real.cosh (3 * r * Real.sqrt K))⁻¹ ^ 2 *
      (k * d ^ 3 / (3 * r) ^ 3) :=
  mul_pos (pow_pos (inv_pos.mpr (Real.cosh_pos _)) _)
    (div_pos (mul_pos hk (pow_pos hd _)) (pow_pos (mul_pos (by norm_num) hr) _))
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
noncomputable def fnv (L r : ℝ) : ℕ := Nat.ceil (L / r) + 1
theorem pLG (L r : ℝ) : 0 < fnv L r :=
  Nat.succ_pos _
theorem xIg {L r : ℝ} (hr : 0 < r) :
    L / (fnv L r : ℝ) < r := by
  have hN : 0 < (fnv L r : ℝ) := Nat.cast_pos.mpr (pLG L r)
  have cOq := Nat.le_ceil (L / r)
  have hlt : L / r < (fnv L r : ℝ) := by
    unfold fnv
    push_cast
    linarith
  exact (div_lt_iff₀ hN).mpr (by
    have h := (div_lt_iff₀ hr).mp hlt
    simpa only [mul_comm] using h)
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
theorem xxQ [T2Space M] [CompactSpace M]
    (g : RiemannianMetric 3 M) (x y : M) {L : ℝ} (hL : 0 < L)
    (hxy : g.edist x y < ENNReal.ofReal L) :
    ∃ gamma : ℝ → M, gamma 0 = x ∧ gamma 1 = y ∧
      MapsTo gamma (Icc 0 1) (g.ball x L) ∧ Ql gamma (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (gamma s) (gamma t) ≤ ENNReal.ofReal (L * |s - t|) := by
  obtain ⟨gamma, hzero, hone, hmaps, hdist⟩ :=
    g.hF3 x y hL
      isClosed_closure.isCompact hxy
  have hfinite : g.edist x y ≠ ⊤ := ne_top_of_lt (hxy.trans_le le_top)
  refine ⟨gamma, hzero, hone, hmaps, g.hG6 hfinite hdist, ?_⟩
  intro s hs t ht
  rw [hdist s hs t ht, mul_comm L, ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul' le_rfl hxy.le
theorem xIh [T3Space M] [SecondCountableTopology M]
    [Qe M] [Qg M]
    (g : RiemannianMetric 3 M) (D : aO g)
    (gamma : ℝ → M) {A L r k : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hk : 0 < k)
    (oM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (gamma s) (gamma t) ≤ ENNReal.ofReal (L * |s - t|))
    (hcompact : ∀ s ∈ Icc (0 : ℝ) 1, Qi (closure (g.ball (gamma s) (2 * r))))
    (kq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ g.ball (gamma s) (2 * r),
      D.iQ z ≤ (A / (2 * r)) ^ 2)
    (z9 : ENNReal.ofReal (k * r ^ 3) ≤ m7 g (g.ball (gamma 0) r)) :
    ENNReal.ofReal (fnw A ^ fnv L r * k * r ^ 3) ≤
      m7 g (g.ball (gamma 1) r) := by
  let N := fnv L r
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (pLG L r)
  let centers : ℕ → M := fun n => gamma ((n : ℝ) / N)
  have hmem (n : ℕ) (hn : n ≤ N) : (n : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
    exact ⟨div_nonneg (Nat.cast_nonneg _) hN.le,
      (div_le_one hN).mpr (Nat.cast_le.mpr hn)⟩
  have hstep (n : ℕ) (hn : n < N) :
      g.edist (centers (n + 1)) (centers n) < ENNReal.ofReal r := by
    have h := oM _ (hmem (n + 1) hn) _ (hmem n hn.le)
    have hdiff : |((n + 1 : ℕ) : ℝ) / N - (n : ℝ) / N| = 1 / N := by
      rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left,
        abs_of_pos (div_pos zero_lt_one hN)]
    rw [hdiff] at h
    exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by
      simpa only [mul_one_div] using xIg (L := L) hr))
  have h := xIi g D centers N hA hr hk hstep
    (fun n hn => hcompact _ (hmem (n + 1) hn))
    (fun n hn => kq _ (hmem (n + 1) hn))
    (by simpa only [centers, Nat.cast_zero, zero_div] using z9)
  simpa only [centers, div_self hN.ne', N] using h
end PoincareMT.Proofs.je
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u v
namespace PoincareMT.Proofs.je
variable {X : Type u} {Y : Type v} [Qa X] [Qa Y]
  [Qc (Qb ℝ (Fin 3)) X]
  [Qc (Qb ℝ (Fin 3)) Y]
  [Qf (𝓡 3) ∞ X] [Qf (𝓡 3) ∞ Y]
  [T3Space X] [T3Space Y] [SecondCountableTopology X]
  [Qe X] [Qe Y] [Qg X] [Qg Y]
theorem pM1
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    (C : Qj (𝓡 3) (𝓡 3) X Y ∞)
    (jG : ∀ x ∈ C.source, ∀ v : Qd (𝓡 3) x,
      g.inner x v v ≤ 4 * h.inner (C x) (mfderiv (𝓡 3) (𝓡 3) C x v)
        (mfderiv (𝓡 3) (𝓡 3) C x v))
    (j4 : ∀ x ∈ C.source, ∀ v : Qd (𝓡 3) x,
      h.inner (C x) (mfderiv (𝓡 3) (𝓡 3) C x v)
        (mfderiv (𝓡 3) (𝓡 3) C x v) ≤ 4 * g.inner x v v)
    (p : X) {r : ℝ} (hr : 0 < r)
    (hcompact : Qi (closure (g.ball p r)))
    (hsource : closure (g.ball p r) ⊆ C.source) :
    m7 h (h.ball (C p) (r / 2)) ≤
      8 * m7 g (g.ball p r) := by
  have hcover := l06 g h C jG p hr hcompact hsource
  have hnorm : ∀ x ∈ C.source, ∀ v : Qd (𝓡 3) x,
      h.cV (C x) (mfderiv (𝓡 3) (𝓡 3) C x v) ≤ 2 * g.cV x v := by
    intro x hx v
    unfold RiemannianMetric.cV
    apply (Real.sqrt_le_sqrt (j4 x hx v)).trans_eq
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have aCV : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [aCV]
  have hopen : IsOpen (g.ball p r) :=
    isOpen_Iio.preimage ((M36.cnk g).comp
      (continuous_const.prodMk continuous_id))
  have hvol := nD.dEt g h
    C.toOpenPartialHomeomorph (C.contMDiffOn.of_le (by simp))
    (by norm_num : (0 : ℝ) < 2) hnorm hopen.measurableSet (subset_closure.trans hsource)
  have h := (measure_mono hcover).trans hvol
  norm_num at h ⊢
  exact h
theorem xJ8
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    (C : Qj (𝓡 3) (𝓡 3) X Y ∞)
    (jG : ∀ x ∈ C.source, ∀ v : Qd (𝓡 3) x,
      g.inner x v v ≤ 4 * h.inner (C x) (mfderiv (𝓡 3) (𝓡 3) C x v)
        (mfderiv (𝓡 3) (𝓡 3) C x v))
    (j4 : ∀ x ∈ C.source, ∀ v : Qd (𝓡 3) x,
      h.inner (C x) (mfderiv (𝓡 3) (𝓡 3) C x v)
        (mfderiv (𝓡 3) (𝓡 3) C x v) ≤ 4 * g.inner x v v)
    (p : X) {r k : ℝ} (hr : 0 < r)
    (hcompact : Qi (closure (g.ball p r)))
    (hsource : closure (g.ball p r) ⊆ C.source)
    (z9 : ENNReal.ofReal (k * (r / 2) ^ 3) ≤
      m7 h (h.ball (C p) (r / 2))) :
    ENNReal.ofReal ((k / 64) * r ^ 3) ≤ m7 g (g.ball p r) := by
  have h := z9.trans (pM1 g h C jG j4
    p hr hcompact hsource)
  calc
    ENNReal.ofReal ((k / 64) * r ^ 3) =
        ENNReal.ofReal (1 / 8 : ℝ) * ENNReal.ofReal (k * (r / 2) ^ 3) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (1 / 8 : ℝ) * (8 * m7 g (g.ball p r)) :=
      mul_le_mul_right h _
    _ = m7 g (g.ball p r) := by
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
universe u
namespace PoincareMT.je
open nD aaI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem gHj
    {M : Type u} [Qa M] [Qc E M]
    [Qf (𝓡 3) ∞ M] [T2Space M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (f : Qj (𝓡 3) (𝓡 3) E M ∞)
    {x : E} (hx : x ∈ f.source) :
    bJf (aax (g.c7 f) x) = D.aF (f x) := by
  obtain ⟨gE, DE, V, hV, hxV, hVU, hcoeff⟩ :=
    g.eT0 f f.open_source hx f.contMDiffOn_toFun
      (fun y hy => by
        have hlocal := f.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy
        exact (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective)
  have acP : gE.jd =ᶠ[𝓝 x] g.c7 f := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact hcoeff y hy
  rw [← dnM acP, fTh DE]
  have d7 (y : E) (hy : y ∈ V) (a b : Qd (𝓡 3) y) :
      gE.inner y a b = 1 * g.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y a)
        (mfderiv (𝓡 3) (𝓡 3) f y b) := by
    rw [one_mul]
    convert! congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B a b) (hcoeff y hy) using 1
  simpa only [div_one] using DE.dEn D
    (by norm_num : (0 : ℝ) < 1) hV (f.contMDiffOn_toFun.mono hVU) d7 hxV
end PoincareMT.je
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilinear" => E →L[ℝ] E →L[ℝ] ℝ
theorem pE4
    {U K : Set E} (hU : IsOpen U) (hK : Qi K) (hKU : K ⊆ U)
    {B : E → Bilinear} (hB : ContDiffOn ℝ ∞ B U)
    (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v) (m : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖x‖ ≤ C ∧ (∀ j ≤ m, ‖iteratedFDeriv ℝ j B x‖ ≤ C) ∧
      ∀ v : E, b * ‖v‖ ^ 2 ≤ B x v v := by
  classical
  obtain ⟨b, hb, nW⟩ := bVW hK
    (hB.continuousOn.mono hKU) hpos
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have hfinite (j : Fin (m + 1)) : ∃ C : ℝ,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ (j : ℕ) B x‖ ≤ C :=
    hK.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hB hU
        (by exact_mod_cast le_top)).mono hKU)
  choose C hC using hfinite
  obtain ⟨C1, hC1⟩ := Finite.exists_le C
  refine ⟨b, hb, max 1 (max C0 C1), le_max_left _ _, ?_⟩
  intro x hx
  refine ⟨(hC0 x hx).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_,
    nW x hx⟩
  intro j hj
  exact ((hC ⟨j, by omega⟩ x hx).trans (hC1 ⟨j, by omega⟩)).trans
    ((le_max_right _ _).trans (le_max_right _ _))
theorem lV4
    {U K : Set E} (hU : IsOpen U) (hK : Qi K) (hKU : K ⊆ U)
    {B0 : E → Bilinear} (hB0 : ContDiffOn ℝ ∞ B0 U)
    (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B0 x v v)
    {B : ℕ → E → Bilinear} (m : ℕ)
    (nQ : ∀ j ≤ m, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ j (B k))
      (iteratedFDeriv ℝ j B0) atTop K) :
    ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
      ‖x‖ ≤ C ∧ (∀ j ≤ m, ‖iteratedFDeriv ℝ j (B k) x‖ ≤ C) ∧
      ∀ v : E, b * ‖v‖ ^ 2 ≤ B k x v v := by
  obtain ⟨b, hb, C, hC, hbound⟩ :=
    pE4 hU hK hKU hB0 hpos m
  let eta := min 1 (b / 2)
  have jh : 0 < eta := lt_min zero_lt_one (half_pos hb)
  have htail : ∀ᶠ k in atTop, ∀ j : Fin (m + 1), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ (j : ℕ) (B k) x - iteratedFDeriv ℝ (j : ℕ) B0 x‖ ≤ eta := by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (nQ j (by omega))) eta jh]
      with k hk x hx
    have hh := hk x hx
    rw [dist_comm, dist_eq_norm] at hh
    exact hh.le
  refine ⟨b / 2, half_pos hb, C + 1, by linarith, ?_⟩
  filter_upwards [htail] with k hk x hx
  obtain ⟨jU, qO, nW⟩ := hbound x hx
  refine ⟨jU.trans (by linarith), ?_, ?_⟩
  · intro j hj
    have hdiff := hk ⟨j, by omega⟩ x hx
    have htri := norm_le_norm_sub_add (iteratedFDeriv ℝ j (B k) x)
      (iteratedFDeriv ℝ j B0 x)
    have he1 : eta ≤ 1 := min_le_left _ _
    linarith [qO j hj]
  · intro v
    have hzero := hk ⟨0, by omega⟩ x hx
    have hdiff : ‖B k x - B0 x‖ ≤ eta := by
      have heq : iteratedFDeriv ℝ 0 (B k) x - iteratedFDeriv ℝ 0 B0 x =
          iteratedFDeriv ℝ 0 (fun y => B k y - B0 y) x := by
        ext v
        rfl
      rw [heq, norm_iteratedFDeriv_zero] at hzero
      exact hzero
    have he : ‖(B k x - B0 x) v v‖ ≤ eta * ‖v‖ ^ 2 := by
      calc
        _ ≤ ‖(B k x - B0 x) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖B k x - B0 x‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (eta * ‖v‖) * ‖v‖ := by gcongr
        _ = _ := by ring
    have jG := neg_le_of_abs_le (show |B k x v v - B0 x v v| ≤
      eta * ‖v‖ ^ 2 by simpa only [sub_apply, Real.norm_eq_abs] using he)
    have cQ := mul_le_mul_of_nonneg_right
      (show eta ≤ b / 2 from min_le_right _ _) (sq_nonneg ‖v‖)
    nlinarith [nW v]
end PoincareMT.je
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xqq
    {X : Type v} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold (𝓡 3) ∞ X] [T3Space X]
    (g : RiemannianMetric 3 X) (hg : mC g)
    {ι : Type*} (U : ι → Opens X) [∀ i, ConnectedSpace (U i)]
    (tau : ι → ℝ) (kB : ∀ i, 0 < tau i)
    (F : ∀ i, bY 3 (U i) (Icc (-tau i) 0))
    (d7 : ∀ i (x : U i) (v w : TangentSpace (𝓡 3) x),
      ((F i).metric 0).inner x v w = g.inner x.val v w)
    (yZ : ∀ i t, t ∈ Icc (-tau i) 0 → ∀ x,
      ((F i).connection t).aaO x)
    (a4A : ∀ x y z : X, ∃ i, x ∈ U i ∧ y ∈ U i ∧ z ∈ U i) :
    letI : ChartedSpace E (ULift.{u} X) := Poincare.Manifold.aMS E X
    letI : IsManifold (𝓡 3) ∞ (ULift.{u} X) := Poincare.Manifold.aTa (𝓡 3) X
    let d := Poincare.Manifold.bdh (𝓡 3) X
    let gL := g.atF d d.isLocalDiffeomorph
    let UL := fun i => bT3 d d.isLocalDiffeomorph (U i)
    mC gL ∧ (∀ i, ConnectedSpace (UL i)) ∧
      ∃ FL : ∀ i, bY 3 (UL i) (Icc (-tau i) 0),
        (∀ i (x : UL i) (v w : TangentSpace (𝓡 3) x),
          ((FL i).metric 0).inner x v w = gL.inner x.val v w) ∧
        (∀ i t, t ∈ Icc (-tau i) 0 → ∀ x,
          ((FL i).connection t).aaO x) ∧
        (∀ x y z : ULift.{u} X, ∃ i, x ∈ UL i ∧ y ∈ UL i ∧ z ∈ UL i) ∧
        ∀ DL : aO gL, ∀ x, DL.aaO x := by
  let : ChartedSpace E (ULift.{u} X) := Poincare.Manifold.aMS E X
  let : IsManifold (𝓡 3) ∞ (ULift.{u} X) := Poincare.Manifold.aTa (𝓡 3) X
  let d := Poincare.Manifold.bdh (𝓡 3) X
  let gL := g.atF d d.isLocalDiffeomorph
  let UL := fun i => bT3 d d.isLocalDiffeomorph (U i)
  let q := fun i => bm8 d d.isLocalDiffeomorph (U i)
  have hq (i : ι) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (q i) :=
    fXf d d.isLocalDiffeomorph (U i)
  let FL := fun i => (F i).caM (q i) (hq i)
    (fun t => ((F i).metric t).atF (q i) (hq i) |>.abj)
  have hconnected (i : ι) : ConnectedSpace (UL i) := by
    apply isConnected_iff_connectedSpace.mp
    exact d.toHomeomorph.isConnected_preimage.mpr
      (isConnected_iff_connectedSpace.mpr inferInstance)
  have hm (i : ι) (x : UL i) (v w : TangentSpace (𝓡 3) x) :
      ((FL i).metric 0).inner x v w = gL.inner x.val v w := by
    change ((F i).metric 0).inner (q i x)
      (mfderiv (𝓡 3) (𝓡 3) (q i) x v)
      (mfderiv (𝓡 3) (𝓡 3) (q i) x w) = _
    rw [d7, lWy]
    rfl
  have hop (i : ι) (t : ℝ) (ht : t ∈ Icc (-tau i) 0) (x : UL i) :
      ((FL i).connection t).aaO x := by
    apply (((FL i).connection t).bOd
      ((F i).connection t) (f := q i) isOpen_univ (hq i).contMDiff.contMDiffOn
      (fun _ _ _ _ => rfl) (mem_univ x)).mpr
    exact yZ i t ht (q i x)
  have htr (x y z : ULift.{u} X) : ∃ i, x ∈ UL i ∧ y ∈ UL i ∧ z ∈ UL i :=
    a4A x.down y.down z.down
  refine ⟨(xrk g hg).1, hconnected, FL, hm, hop, htr, ?_⟩
  intro DL
  apply pF5 DL UL tau kB FL hm hop
  intro x
  obtain ⟨i, hi, _, _⟩ := htr x x x
  exact ⟨i, hi⟩
theorem pFS
    {X : Type v} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold (𝓡 3) ∞ X] {g : RiemannianMetric 3 X} (D : aO g) :
    letI : ChartedSpace E (ULift.{u} X) := Poincare.Manifold.aMS E X
    letI : IsManifold (𝓡 3) ∞ (ULift.{u} X) := Poincare.Manifold.aTa (𝓡 3) X
    let d := Poincare.Manifold.bdh (𝓡 3) X
    let gL := g.atF d d.isLocalDiffeomorph
    ∀ DL : aO gL, ∀ x : ULift.{u} X,
      DL.aF x = D.aF x.down ∧
        DL.iQ x = D.iQ x.down := by
  let : ChartedSpace E (ULift.{u} X) := Poincare.Manifold.aMS E X
  let : IsManifold (𝓡 3) ∞ (ULift.{u} X) := Poincare.Manifold.aTa (𝓡 3) X
  let d := Poincare.Manifold.bdh (𝓡 3) X
  dsimp only
  intro DL x
  exact ⟨DL.av9 D (f := d) isOpen_univ
      d.contMDiff.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ x),
    DL.bj7 D (f := d) isOpen_univ
      d.contMDiff.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ x)⟩
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qa M] [Qc E M]
  [Qf (𝓡 3) ∞ M]
structure ewZ
    (g : RiemannianMetric 3 M) (p : M) (A R rho : ℝ) (N : ℕ) where
  chart : Fin (N + 1) → bm7 g R
  dRd : (chart 0).centre = p
  cRo : ∀ i, (chart i).centre ∈ g.ball p A
  gxC : ∀ i, Qi ((chart i).chart '' Metric.closedBall (0 : E) (rho / 4))
  cover : g.ball p A ⊆ ⋃ i, (chart i).chart '' Metric.closedBall (0 : E) (rho / 4)
private theorem lWU {α : Type*} [Fintype α]
    (a : α) {N : ℕ} (hN : Fintype.card α ≤ N) :
    ∃ f : Fin (N + 1) → α, f 0 = a ∧ Function.Surjective f := by
  classical
  let : Nonempty α := ⟨a⟩
  let e : α ↪ Fin N :=
    { toFun := fun x => ⟨(Fintype.equivFin α x).val,
        (Fintype.equivFin α x).isLt.trans_le hN⟩
      inj' := fun x y h => (Fintype.equivFin α).injective
        (Fin.ext (congrArg (fun z : Fin N => z.val) h)) }
  refine ⟨Fin.cases a (Function.invFun e), rfl, ?_⟩
  intro x
  exact ⟨(e x).succ, Function.leftInverse_invFun e.injective x⟩
theorem xtp
    (g : RiemannianMetric 3 M) (p : M) {A R rho : ℝ} {N : ℕ}
    (S : Finset M) (hbase : p ∈ S) (hS : (↑S : Set M) ⊆ g.ball p A)
    (hcard : S.card ≤ N) (chart : S → bm7 g R)
    (bS1 : ∀ q, (chart q).centre = q.val)
    (hcompact : ∀ q, Qi ((chart q).chart '' Metric.closedBall (0 : E) (rho / 4)))
    (hcover : g.ball p A ⊆ ⋃ q : S, (chart q).chart '' Metric.closedBall (0 : E) (rho / 4)) :
    ∃ indexed : ewZ g p A R rho N,
      ∃ f : Fin (N + 1) → S, f 0 = ⟨p, hbase⟩ ∧ Function.Surjective f ∧
        ∀ i, indexed.chart i = chart (f i) := by
  classical
  obtain ⟨f, hf0, hf⟩ := lWU (⟨p, hbase⟩ : S)
    (by simpa only [Fintype.card_coe] using hcard)
  have xtq : g.ball p A ⊆
      ⋃ i : Fin (N + 1), (chart (f i)).chart '' Metric.closedBall (0 : E) (rho / 4) := by
    intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨i, rfl⟩ := hf q
    exact mem_iUnion.mpr ⟨i, hq⟩
  refine ⟨{
    chart := fun i => chart (f i)
    dRd := (bS1 (f 0)).trans (congrArg Subtype.val hf0)
    cRo := fun i => bS1 (f i) ▸ hS (f i).property
    gxC := fun i => hcompact (f i)
    cover := xtq }, f, hf0, hf, fun _ => rfl⟩
variable [Qe M] [Qg M] [T3Space M] [SecondCountableTopology M]
theorem xs7
    (g : RiemannianMetric 3 M) (D : aO g) (p : M)
    {A R rho K : ℝ} (hA : 0 < A) (jD : 0 < rho) (atx : rho / 4 < R)
    (hK : 0 ≤ K) (hcompact : IsCompact (closure (g.ball p (5 * A))))
    (kq : ∀ x ∈ g.ball p (5 * A), D.iQ x ≤ K)
    (abp : ∀ q ∈ g.ball p A, ∃ C : bm7 g R, C.centre = q) :
    let d := min (A / 2) (rho / 4)
    Nonempty (ewZ g p A R rho
      (⌈RiemannianMetric.akE 3 K (3 * A) /
        RiemannianMetric.akE 3 K (d / 2)⌉₊ + 1)) := by
  obtain ⟨S, hbase, hS, hcard, chart, bS1, bgX, hcover⟩ :=
    xtj g D p hA jD atx hK
      hcompact kq abp
  obtain ⟨indexed, _⟩ := xtp g p S hbase hS hcard
    chart bS1 bgX hcover
  exact ⟨indexed⟩
end PoincareMT.je
end
section
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem lWR
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {τ C Z : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C) (hZ : 1 ≤ Z)
    (f : ℝ → V) (hf : ContDiffOn ℝ 1 f (Icc (-τ) 0)) (oC : ‖f 0‖ ≤ Z)
    (apU : ∀ t ∈ Ioo (-(τ / 2)) 0, ‖deriv f t‖ ≤ C * (1 + ‖f t‖)) :
    ∀ t ∈ Icc (-(τ / 2)) 0, ‖f t‖ ≤ Z * Real.exp (C * τ) := by
  have hh : ContDiffOn ℝ 1 (fun s : ℝ => f (-s)) (Icc 0 (τ / 2)) := by
    apply hf.comp contDiffOn_id.neg
    intro s hs
    change -s ∈ Icc (-τ) 0
    constructor <;> linarith [hs.1, hs.2]
  have ivr : ∀ s ∈ Ioo (0 : ℝ) (τ / 2),
      ‖deriv (fun u => f (-u)) s‖ ≤ C * (1 + ‖f (-s)‖) := by
    intro s hs
    have hmem : -s ∈ Ioo (-τ) 0 := by constructor <;> linarith [hs.1, hs.2]
    have hd := (hf.contDiffAt (Icc_mem_nhds hmem.1 hmem.2)).differentiableAt (by norm_num)
    have he : HasDerivAt (fun u => f (-u)) (-deriv f (-s)) s := by
      simpa [Function.comp_def] using hd.hasDerivAt.scomp s (hasDerivAt_id s).neg
    rw [he.deriv, norm_neg]
    exact apU (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  intro t ht
  have h := rH.po7 (by positivity : (0 : ℝ) < τ / 2)
    hh hC hZ (by simpa using oC) ivr (-t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [neg_neg, sub_zero, show (2 * C) * (τ / 2) = C * τ by ring] using h
theorem pGu (P : kD.{u})
    {τ R H ρ : ℝ} (hτ : 0 < τ) (hH : 0 < H) (hρ : 0 < ρ) (hρR : 2 * ρ < R)
    (cQ : ∀ s : ℝ, |s| ≤ 2 * ρ →
      (H * s ^ 2) * Real.exp (max 1 (H * s ^ 2)) ≤ 3) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {M : Type u} [Qa M] [Qc E M]
      [Qf (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M],
      ∀ (F : bY 3 M (Icc (-τ) 0)) (C : bm7 (F.metric 0) R),
      (∀ t ∈ Icc (-τ) 0, ∀ y ∈ C.chart '' Metric.ball 0 R,
        (F.connection t).iQ y ≤ H) →
      ∀ t ∈ Icc (-(τ / 2)) 0, ∀ x ∈ Metric.closedBall 0 ρ, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j ((F.metric t).c7 C.chart) x‖ ≤ B := by
  classical
  let a := eci H τ
  let b := ivn H τ
  have ha : 0 < a := gHv H τ
  have hb : 0 ≤ b := (xsr H τ).le
  have hsub : Icc (-(τ / 2)) 0 ⊆ Icc (-τ) 0 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have htwo : Metric.closedBall (0 : E) ρ ⊆ Metric.closedBall 0 (2 * ρ) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have o9 : Metric.closedBall (0 : E) ρ ⊆ Metric.ball 0 (3 * ρ / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  have fXg : 3 * ρ / 2 ≤ R := by linarith
  choose K hK kq using fun j => xso P hτ hH hρ hρR cQ j
  induction m with
  | zero =>
    refine ⟨b, hb, ?_⟩
    intro M _ _ _ _ _ F C z8 t ht x hx j hj
    have hj0 : j = 0 := by omega
    subst j
    rw [norm_iteratedFDeriv_zero]
    apply atf.cyO _ hb
    · exact fun v w => (F.metric t).symm _ _ _
    · intro v
      have hnn : 0 ≤ (F.metric t).c7 C.chart x v v := by
        let w := mfderiv (𝓡 3) (𝓡 3) C.chart x v
        change 0 ≤ (F.metric t).inner (C.chart x) w w
        by_cases hw : w = 0
        · simp [hw]
        · exact ((F.metric t).pos _ _ hw).le
      rw [abs_of_nonneg hnn]
      exact (C.gHB hτ hH.le F hρR cQ z8 (hsub ht) (htwo hx) v).2
  | succ q ih =>
    obtain ⟨B, hB, nW⟩ := ih
    let A := max B 1
    have hA : 1 ≤ A := le_max_right _ _
    obtain ⟨L, hL, aoC⟩ := aaI.c0V
      3 q K hK ha hb A hA
    obtain ⟨Z, hZ, yP⟩ := abq.fFi
      3 (q + 1) hρ (by linarith : ρ < 3 * ρ / 2) K hK
    let D := max Z 1
    have hD : 1 ≤ D := le_max_right _ _
    let fmW := D * Real.exp (L * τ)
    refine ⟨max B fmW, hB.trans (le_max_left _ _), ?_⟩
    intro M _ _ _ _ _ F C z8 t ht x hx j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · apply le_trans _ (le_max_right B fmW)
      let f := fun s => iteratedFDeriv ℝ (q + 1) ((F.metric s).c7 C.chart) x
      have hxR : x ∈ Metric.ball 0 R := Metric.closedBall_subset_ball hρR (htwo hx)
      have hf : ContDiffOn ℝ 1 f (Icc (-τ) 0) :=
        (rH.fUW (by linarith : -τ < 0) F
          Metric.isOpen_ball C.smooth (q + 1) hxR).of_le (by simp)
      have oC : ‖f 0‖ ≤ D := by
        apply le_trans _ (le_max_left Z 1)
        apply yP (F.metric 0) (F.connection 0) C.chart
          (C.smooth.mono (Metric.ball_subset_ball fXg))
          (fun y hy => C.invertible (Metric.ball_subset_ball fXg hy)) C.normalized
          (fun y hy w => C.gauss (Metric.ball_subset_ball fXg hy) w)
          (fun d _ y hy => kq d F C z8 0 ⟨by linarith, le_rfl⟩ y hy) x hx
      apply lWR hτ hL hD f hf oC ?_ t ht
      intro s hs
      let G := rH.flz (by linarith : -τ < 0) F
      have beh : s ∈ Icc (-(τ / 2)) 0 := Ioo_subset_Icc_self hs
      have hsG : s ∈ Ioo (-τ) 0 := ⟨by linarith [hs.1], hs.2⟩
      exact aoC G isOpen_Ioo Metric.isOpen_ball C.smooth
        (fun y hy => C.invertible hy) hsG hxR
        (fun v => (C.gHB hτ hH.le F hρR cQ z8 (hsub beh) (htwo hx) v).1)
        (fun v => (C.gHB hτ hH.le F hρR cQ z8 (hsub beh) (htwo hx) v).2)
        (fun d _ => kq d F C z8 s beh x (o9 hx))
        (fun d hd hdq => (nW F C z8 s beh x hx d hdq).trans
          ((le_max_left B 1).trans (by simpa only [pow_one] using pow_le_pow_right₀ hA hd)))
    · exact (nW F C z8 t ht x hx j (by omega)).trans (le_max_left _ _)
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} {N : Type v} [Qa M] [Qa N]
  [Qc E M] [Qc E N]
  [Qf (𝓡 3) ∞ M] [Qf (𝓡 3) ∞ N] [T3Space M]
theorem pGD
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (e : Qj (𝓡 3) (𝓡 3) M N ∞) (hsource : e.source = univ)
    (d7 : ∀ x (v w : Qd (𝓡 3) x),
      g.inner x v w = h.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w))
    (p0 : M) {A byS R rho : ℝ} (C : bm7 g R)
    (hA : 0 < A) (hAR : A ≤ byS) (fRj : R ≤ byS)
    (jD : 0 < rho) (atx : 2 * rho < R)
    (bS1 : C.centre ∈ g.ball p0 A)
    (hcover : h.ball (e p0) (6 * byS) ⊆ e.target) :
    (∀ x ∈ Metric.closedBall (0 : E) rho,
      e (C.chart x) ∈ h.ball (e p0) (A + R)) ∧
    (∀ x ∈ Metric.closedBall (0 : E) rho, ∀ y ∈ Metric.closedBall (0 : E) rho,
      h.edist (e (C.chart x)) (e (C.chart y)) = g.edist (C.chart x) (C.chart y)) := by
  have hR : 0 < R := by linarith only [jD, atx]
  have hpoint (x : E) (hx : x ∈ Metric.closedBall (0 : E) rho) :
      C.chart x ∈ g.ball p0 (A + R) := by
    have hxR : x ∈ Metric.ball (0 : E) R := Metric.closedBall_subset_ball (by linarith) hx
    have ads : g.edist C.centre (C.chart x) < ENNReal.ofReal R := by
      rw [C.distance x hxR]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr
        (by simpa only [Metric.mem_ball, dist_zero_right] using hxR)
    calc
      _ ≤ g.edist p0 C.centre + g.edist C.centre (C.chart x) :=
        M36.cuN g _ _ _
      _ < ENNReal.ofReal A + ENNReal.ofReal R := ENNReal.add_lt_add bS1 ads
      _ = ENNReal.ofReal (A + R) := (ENNReal.ofReal_add hA.le hR.le).symm
  refine ⟨fun x hx => (gHC g h e hsource d7 _ _).trans_lt
    (hpoint x hx), ?_⟩
  intro x hx y hy
  have adr (z : E) (hz : z ∈ Metric.closedBall (0 : E) rho) :
      C.chart z ∈ g.ball p0 (2 * byS) :=
    (hpoint z hz).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  exact (xs0 g h e hsource d7 p0
    (hA.trans_le hAR) hcover (adr x hx) (adr y hy)).symm
theorem xs3
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (e : Qj (𝓡 3) (𝓡 3) M N ∞) (hsource : e.source = univ)
    (d7 : ∀ x (v w : Qd (𝓡 3) x),
      g.inner x v w = h.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w))
    (p0 : M) {A byS R rho : ℝ} (C : bm7 g R)
    (hA : 0 < A) (hAR : A ≤ byS) (fRj : R ≤ byS)
    (jD : 0 < rho) (atx : 2 * rho < R)
    (bS1 : C.centre ∈ g.ball p0 A)
    (hcover : h.ball (e p0) (6 * byS) ⊆ e.target)
    (hbound : ∀ x ∈ Metric.closedBall (0 : E) (2 * rho), ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ g.c7 C.chart x v v ∧
        g.c7 C.chart x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2)
    {x y : E} (hx : x ∈ Metric.ball 0 (rho / 2))
    (hy : y ∈ Metric.ball 0 (rho / 2)) :
    (1 / 2 : ℝ) * dist x y ≤ (h.edist (e (C.chart x)) (e (C.chart y))).toReal ∧
      (h.edist (e (C.chart x)) (e (C.chart y))).toReal ≤ (3 / 2 : ℝ) * dist x y := by
  have hxy : Metric.ball (0 : E) (rho / 2) ⊆ Metric.closedBall 0 rho :=
    (Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall
  rw [(pGD g h e hsource d7 p0 C
    hA hAR fRj jD atx bS1 hcover).2 x (hxy hx) y (hxy hy)]
  exact xs4 g C jD atx hbound hx hy
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M45
theorem p0X {epsilon beta : ℝ}
    (hepsilon : 0 < epsilon) (aam : 0 < beta) (fo3 : beta ≤ 1)
    (cQ : beta * epsilon < 1 / 2) (I : a1Y.{u} epsilon beta)
    (a1V : 1 ≤ I.cJZ)
    (mK : aiP epsilon (Set.Ioc (-1 : ℝ) 0)
      (I.chO I.aG7.coordinate)) :
    Nonempty (gJC I) := by
  have hpos : 0 < beta * epsilon := mul_pos aam hepsilon
  have hprod : beta * epsilon ≤ epsilon := by nlinarith
  have aao : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon
  have uj : epsilon⁻¹ ≤ (beta * epsilon)⁻¹ := inv_anti₀ hpos hprod
  let patch := I.aG7.restrict epsilon⁻¹ aao uj
  refine ⟨{
    patch := patch
    aLn := rfl
    inverse_eq := rfl
    x9p := I.aG7.restrict_subset epsilon⁻¹ aao uj
    fnh := I.yqO a1V
    comparison := mK
    aoa := ?_
  }⟩
  intro q i j
  apply (I.p0W hpos cQ q i j).mono
  intro p hp
  refine ⟨?_, hp.2.1, iBy hpos hprod hp.2.2⟩
  exact ⟨lt_of_le_of_lt (neg_le_neg a1V) hp.1.1, hp.1.2⟩
theorem yqA {epsilon beta : ℝ}
    (hepsilon : 0 < epsilon) (aam : 0 < beta) (fo3 : beta ≤ 1)
    (cQ : beta * epsilon < 1 / 2) (I : a1Y.{u} epsilon beta)
    (a1V : 1 ≤ I.aBI) :
    Nonempty (gJC I) := by
  exact p0X hepsilon aam fo3 cQ I
    (a1V.trans I.lYE.le)
    (yqR hepsilon aam fo3 I a1V)
end PoincareMT.M45
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.rH
open M36 RiemannianMetric
theorem wLg (g₀ : k5)
    {r : ℝ} (hr : 0 < r) :
    cbU g₀ '' {v | g₀.metric.cV 0 v < r} =
      g₀.metric.ball 0 r := by
  have hcompact : Qi (closure (g₀.metric.ball 0 r)) := by
    rw [dcR g₀ hr]
    exact byJ g₀ hr.le
  obtain ⟨e, _, _, _, hexp, _, ahJ⟩ :=
    g₀.metric.lMy 0 hr hcompact
  have heq := lMz g₀ hexp
  rw [← ahJ r hr le_rfl]
  exact Set.image_congr (fun _ hv => (heq hv).symm)
end PoincareMT.rH
end
