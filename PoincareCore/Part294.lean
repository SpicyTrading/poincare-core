/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Topology.UniformSpace.Equiv
import PoincareCore.Part289
import PoincareCore.Part290
import PoincareCore.Part291
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => IsManifold
local notation:max "Qg" => ContDiff
local notation:max "Qh" => ContMDiffAt
local notation:max "Qi" => ContDiffAt
local notation:max "Qj" => DifferentiableAt
local notation:max "Qk" => ConnectedSpace
local notation:max "Ql" => NormedSpace
local notation:max "Qm" => ContDiffOn
local notation:max "Qn" => IsCompact
local notation:max "Qo" => ContMDiffOn
local notation:max "Qp" => HasDerivWithinAt
local notation:max "Qq" => MeasurableSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
open iG RiemannianMetric
private abbrev E := Qa ℝ (Fin 3)
def dnP : ℝ :=
  axf 3 / (48 * 4 ^ 3)
theorem loE :
    0 < dnP :=
  div_pos (bzK 3) (by norm_num)
variable {M : Type u} [Qb M]
  [Qq M] [BorelSpace M] [T3Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem oS1 (N : d9 g)
    (jg : N.scale = 1) (o7 : N.carrier = univ)
    (cQ : N.epsilon ≤ (1 / 200 : ℝ)) {S : ℝ} (aAO : 0 < S)
    (hS : S ≤ N.epsilon⁻¹ / 16) {q : M} (hq : q ∈ g.ball N.center S)
    {δ : ℝ} (hδ : 0 < δ) (aqC : δ ≤ 1 / 8) :
    ENNReal.ofReal (dnP * δ ^ 3) ≤
      g.e6 (g.ball q δ) := by
  let z := N.dD q
  have hs : |z.2| ≤ 2 * S :=
    (vgJ N jg o7 aAO hq).le
  have hunit : Metric.ball (0 : E) (δ / 4) ⊆ Metric.closedBall 0 1 := by
    intro x hx
    have hxnorm : ‖x‖ < δ / 4 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have z9 := (vgK N jg cQ hS
    z.1 hs measurableSet_ball hunit).1
  have aro : ENNReal.ofReal (1 / 48 : ℝ) *
      volume (Metric.ball (0 : E) (δ / 4)) =
        ENNReal.ofReal (dnP * δ ^ 3) := by
    rw [gqt 3 (div_pos hδ (by norm_num)),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 48)]
    congr 1
    unfold dnP
    ring
  rw [aro] at z9
  have hcenter : aqY N z.1 z.2 0 = q := by
    rw [dRy]
    exact N.aif (by rw [o7]; exact mem_univ _)
  have w7 := vgL N jg cQ hS z.1 hs hδ aqC
  rw [hcenter] at w7
  exact z9.trans (measure_mono w7)
end PoincareMT.nF
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ae2
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] {U : Set M}
private theorem oWW (T : ae2 U)
    (side : Bool) {K : Set M} (hK : Qn K) (hKU : K ⊆ U) :
    ∃ x ∈ T.tail side (1 / 2), x ∉ K := by
  obtain ⟨a, b, ha, _, hb, w7⟩ := T.jCW hK hKU
  cases side
  · obtain ⟨x, hx⟩ := T.c07 false
      (lt_min ha (by norm_num : (0 : ℝ) < 1 / 2))
      ((min_le_right a (1 / 2 : ℝ)).trans_lt (by norm_num))
    have hx' := (T.aIl false (lt_min ha (by norm_num))
      ((min_le_right a (1 / 2 : ℝ)).trans_lt (by norm_num))).mp hx
    refine ⟨x, (T.aIl false (by norm_num) (by norm_num)).mpr
      ⟨hx'.1, hx'.2.trans_le (min_le_right _ _)⟩, ?_⟩
    intro hxK
    have abC := (T.b1o ha hb).mp (w7 hxK)
    exact (not_lt_of_ge abC.2.1) (hx'.2.trans_le (min_le_left _ _))
  · obtain ⟨x, hx⟩ := T.c07 true
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right b (1 / 2 : ℝ)))
      (max_lt hb (by norm_num : (1 / 2 : ℝ) < 1))
    have hx' := (T.aIl true
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right b (1 / 2 : ℝ)))
      (max_lt hb (by norm_num))).mp hx
    refine ⟨x, (T.aIl true (by norm_num) (by norm_num)).mpr
      ⟨hx'.1, (le_max_right _ _).trans_lt hx'.2⟩, ?_⟩
    intro hxK
    have abC := (T.b1o ha hb).mp (w7 hxK)
    exact (not_lt_of_ge abC.2.2) ((le_max_left _ _).trans_lt hx'.2)
end PoincareMT.ae2
namespace PoincareMT.baL
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qq M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
  {X : Set M} {cap : nJ g} {iG : auu g X}
  {side : Bool}
theorem vh4 (A : baL cap iG side)
    {S : Set M} (hS : at2 iG.carrier S iG.cylinder.asu)
    (bqY : Disjoint cap.carrier S) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      Qn (closure (iG.cylinder.tail side a)) ∧
      closure (iG.cylinder.tail side a) ⊆ cap.carrier := by
  classical
  let U : TopologicalSpace.Opens M := ⟨iG.carrier, iG.rO⟩
  let O : Set M := cap.carrier ∩ iG.carrier
  let E := A.b1q
  let T := iG.cylinder
  obtain ⟨φ, lo, hi, hlo, ifH, ifI, hhi, aaW, hfix⟩ :=
    T.etw (U := U) hS
  have hs : IsConnected (Metric.sphere (0 : Qa ℝ (Fin 3)) 1) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ (by norm_num)
  let : Qk aZ := Subtype.connectedSpace hs
  let : Qk (Ioo (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Ioo zero_lt_one)
  let : Qk O := E.homeomorph.surjective.connectedSpace E.homeomorph.continuous
  let ι : O → U := fun x => ⟨x, x.property.2⟩
  let f : O → ℝ := fun x => ((φ (ι x)).2 : ℝ)
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hf : Continuous f := continuous_subtype_val.comp
    ((continuous_snd.comp φ.continuous).comp hι)
  have hfne : ∀ x ∈ (univ : Set O), f x ≠ 1 / 2 := by
    intro x _ heq
    exact disjoint_left.mp bqY x.property.1 ((aaW (ι x)).mp heq)
  obtain ⟨a₀, ha₀, jEq⟩ := A.iG_tail
  have hbound : ∃ b : ℝ, 0 < b ∧ b < 1 ∧
      ∀ x ∈ O, if side then b ≤ (T.inverse x).2 else (T.inverse x).2 ≤ b := by
    cases side
    · obtain ⟨p, hp⟩ := T.c07 false (lt_min ha₀.1 hlo)
        ((min_le_left a₀ lo).trans_lt ha₀.2)
      have hp' := (T.aIl false (lt_min ha₀.1 hlo)
        ((min_le_left a₀ lo).trans_lt ha₀.2)).mp hp
      have hpT : p ∈ T.tail false a₀ := (T.aIl false ha₀.1 ha₀.2).mpr
        ⟨hp'.1, hp'.2.trans_le (min_le_left _ _)⟩
      let pO : O := ⟨p, jEq hpT, hp'.1⟩
      have aVM : f pO < 1 / 2 := by
        change ((φ (ι pO)).2 : ℝ) < 1 / 2
        rw [hfix (ι pO) (Or.inl (hp'.2.trans_le (min_le_right _ _)))]
        exact (hp'.2.trans_le (min_le_right _ _)).trans ifH
      have abH (x : O) : f x < 1 / 2 :=
        isPreconnected_univ.gt_of_ne hf.continuousOn hfne
          ⟨pO, mem_univ _, aVM⟩ (mem_univ x)
      refine ⟨hi, (by norm_num : (0 : ℝ) < 1 / 2).trans ifI, hhi, ?_⟩
      intro x hx
      by_contra h
      have bn4 : hi < (T.inverse x).2 := lt_of_not_ge h
      have hfx := abH ⟨x, hx⟩
      change ((φ (ι ⟨x, hx⟩)).2 : ℝ) < 1 / 2 at hfx
      rw [hfix (ι ⟨x, hx⟩) (Or.inr bn4)] at hfx
      exact (not_lt_of_ge (ifI.trans bn4).le) hfx
    · obtain ⟨p, hp⟩ := T.c07 true
        (ha₀.1.trans_le (le_max_left a₀ hi)) (max_lt ha₀.2 hhi)
      have hp' := (T.aIl true
        (ha₀.1.trans_le (le_max_left a₀ hi)) (max_lt ha₀.2 hhi)).mp hp
      have hpT : p ∈ T.tail true a₀ := (T.aIl true ha₀.1 ha₀.2).mpr
        ⟨hp'.1, (le_max_left _ _).trans_lt hp'.2⟩
      let pO : O := ⟨p, jEq hpT, hp'.1⟩
      have aVM : 1 / 2 < f pO := by
        change 1 / 2 < ((φ (ι pO)).2 : ℝ)
        rw [hfix (ι pO) (Or.inr ((le_max_right _ _).trans_lt hp'.2))]
        exact ifI.trans ((le_max_right _ _).trans_lt hp'.2)
      have mo (x : O) : 1 / 2 < f x :=
        isPreconnected_univ.lt_of_ne hf.continuousOn hfne
          ⟨pO, mem_univ _, aVM⟩ (mem_univ x)
      refine ⟨lo, hlo, ifH.trans (by norm_num), ?_⟩
      intro x hx
      by_contra h
      have a1i : (T.inverse x).2 < lo := lt_of_not_ge h
      have hfx := mo ⟨x, hx⟩
      change 1 / 2 < ((φ (ι ⟨x, hx⟩)).2 : ℝ) at hfx
      rw [hfix (ι ⟨x, hx⟩) (Or.inl a1i)] at hfx
      exact (not_lt_of_ge (a1i.trans ifH).le) hfx
  obtain ⟨b, hb, hb', hbound⟩ := hbound
  obtain ⟨q, _, _, biE, dma, et1, w7⟩ :=
    A.vub
  let W := closure (cap.vQ ∪ cap.j9.region (-cap.epsilon⁻¹) q)
  obtain ⟨mlo, mhi, eoF, _, fbp, agG⟩ :=
    T.jCW E.idC
      (E.oWL.trans inter_subset_right)
  have ax8 {a : ℝ} (ha : 0 < a) (ha' : a < 1)
      (hAO : T.tail side a ⊆ O)
      (kO : ∀ x ∈ T.tail side a, (E.inverse x).2 ≠ 1 / 2)
      (nZ : (T.tail side a ∩ E.tail et1 (1 / 2)).Nonempty) :
      Qn (closure (T.tail side a)) ∧ closure (T.tail side a) ⊆ cap.carrier := by
    have afe : ContinuousOn (fun x => (E.inverse x).2) (T.tail side a) :=
      (continuous_snd.comp_continuousOn E.yF.continuousOn).mono hAO
    obtain ⟨x₀, hx₀, ihv⟩ := nZ
    have hx₀' := (E.aIl et1 (by norm_num) (by norm_num)).mp ihv
    have hsub : T.tail side a ⊆ W := by
      intro x hx
      apply w7
      apply (E.aIl et1 (by norm_num) (by norm_num)).mpr
      refine ⟨hAO hx, ?_⟩
      cases et1
      · exact (T.idB side ha ha').gt_of_ne afe kO
          ⟨x₀, hx₀, hx₀'.2⟩ hx
      · exact (T.idB side ha ha').lt_of_ne afe kO
          ⟨x₀, hx₀, hx₀'.2⟩ hx
    have hcl : closure (T.tail side a) ⊆ W := closure_minimal hsub isClosed_closure
    exact ⟨biE.of_isClosed_subset isClosed_closure hcl, hcl.trans dma⟩
  cases side
  · obtain ⟨a, ha, hamax⟩ := exists_between (lt_min ha₀.1 (lt_min eoF hb))
    have gzq : a < a₀ := hamax.trans_le (min_le_left _ _)
    have vue : a < mlo := (hamax.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hab : a < b := (hamax.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have ha' : a < 1 := hab.trans hb'
    have hAO : T.tail false a ⊆ O := by
      intro x hx
      have hx' := (T.aIl false ha ha').mp hx
      exact ⟨jEq ((T.aIl false ha₀.1 ha₀.2).mpr
        ⟨hx'.1, hx'.2.trans gzq⟩), hx'.1⟩
    have kO : ∀ x ∈ T.tail false a, (E.inverse x).2 ≠ 1 / 2 := by
      intro x hx heq
      have fPj := (E.ihc (hAO hx)).mpr heq
      have abC := (T.b1o eoF fbp).mp (agG fPj)
      have hx' := (T.aIl false ha ha').mp hx
      exact (not_lt_of_ge abC.2.1) (hx'.2.trans vue)
    let K := W ∩ T.bTj a b
    have hK : Qn K := biE.inter (T.etu ha hb')
    have hKO : K ⊆ O := by
      intro x hx
      exact ⟨dma hx.1, T.gyy ha hb' hx.2⟩
    obtain ⟨x, hxE, hxK⟩ := E.oWW et1 hK hKO
    have xQ := E.c0Y et1 (by norm_num) (by norm_num) hxE
    have hxW := w7 hxE
    have hxT : x ∈ T.tail false a := by
      apply (T.aIl false ha ha').mpr
      refine ⟨xQ.2, ?_⟩
      by_contra h
      apply hxK
      exact ⟨hxW, (T.b1o ha hb').mpr
        ⟨xQ.2, le_of_not_gt h, hbound x xQ⟩⟩
    exact ⟨a, ha, ha', ax8 ha ha' hAO kO ⟨x, hxT, hxE⟩⟩
  · obtain ⟨a, fhW, ha'⟩ := exists_between (max_lt ha₀.2 (max_lt fbp hb'))
    have gk1 : a₀ < a := (le_max_left _ _).trans_lt fhW
    have vuf : mhi < a := (le_max_left _ _).trans_lt
      ((le_max_right _ _).trans_lt fhW)
    have hba : b < a := (le_max_right _ _).trans_lt
      ((le_max_right _ _).trans_lt fhW)
    have ha : 0 < a := hb.trans hba
    have hAO : T.tail true a ⊆ O := by
      intro x hx
      have hx' := (T.aIl true ha ha').mp hx
      exact ⟨jEq ((T.aIl true ha₀.1 ha₀.2).mpr
        ⟨hx'.1, gk1.trans hx'.2⟩), hx'.1⟩
    have kO : ∀ x ∈ T.tail true a, (E.inverse x).2 ≠ 1 / 2 := by
      intro x hx heq
      have fPj := (E.ihc (hAO hx)).mpr heq
      have abC := (T.b1o eoF fbp).mp (agG fPj)
      have hx' := (T.aIl true ha ha').mp hx
      exact (not_lt_of_ge abC.2.2) (vuf.trans hx'.2)
    let K := W ∩ T.bTj b a
    have hK : Qn K := biE.inter (T.etu hb ha')
    have hKO : K ⊆ O := by
      intro x hx
      exact ⟨dma hx.1, T.gyy hb ha' hx.2⟩
    obtain ⟨x, hxE, hxK⟩ := E.oWW et1 hK hKO
    have xQ := E.c0Y et1 (by norm_num) (by norm_num) hxE
    have hxW := w7 hxE
    have hxT : x ∈ T.tail true a := by
      apply (T.aIl true ha ha').mpr
      refine ⟨xQ.2, ?_⟩
      by_contra h
      apply hxK
      exact ⟨hxW, (T.b1o hb ha').mpr
        ⟨xQ.2, hbound x xQ, le_of_not_gt h⟩⟩
    exact ⟨a, ha, ha', ax8 ha ha' hAO kO ⟨x, hxT, hxE⟩⟩
end PoincareMT.baL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter Metric
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.nF.iG
open PoincareMT.aaI
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem eto
    {B : aLo → aaT 3} {x : aLo}
    (hB : Qj ℝ B x) (u v w : aLo) :
    fderiv ℝ (fun y => B y v w) x u = (fderiv ℝ B x u) v w := by
  rw [fderiv_clm_apply (hB.clm_apply (differentiableAt_const (c := v)))
    (differentiableAt_const (c := w)),
    fderiv_clm_apply hB (differentiableAt_const (c := v))]
  simp
private theorem viU
    {B : aLo → aaT 3} (hB : Qg ℝ ∞ B)
    (x u v w z : aLo) :
    fderiv ℝ (fun y => fderiv ℝ (fun a => B a w z) y v) x u =
      (fderiv ℝ (fderiv ℝ B) x u) v w z := by
  simp_rw [eto (hB.differentiable (by simp) _) ]
  have hDB : Qj ℝ (fderiv ℝ B) x :=
    (hB.contDiffAt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [eto
    (hDB.clm_apply (differentiableAt_const (c := v)))]
  rw [fderiv_clm_apply hDB (differentiableAt_const (c := v))]
  simp
private theorem viV
    {B : aLo → aaT 3} (hB : Qg ℝ ∞ B)
    {epsilon C : ℝ} (hepsilon : 0 ≤ epsilon) (hC : 0 ≤ C)
    (hzero : ∀ v w, |B 0 v w| ≤ epsilon * ‖v‖ * ‖w‖)
    (fO : ∀ u v w, |fderiv ℝ (fun y => B y v w) 0 u| ≤
      epsilon * ‖u‖ * ‖v‖ * ‖w‖)
    (kJ : ∀ u v w z,
      |fderiv ℝ (fun y => fderiv ℝ (fun x => B x w z) y v) 0 u| ≤
        epsilon * ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ +
          C * ‖u‖ * ‖v‖ * epsilon * ‖w‖ * ‖z‖) :
    ‖aax B 0‖ ≤ (1 + C) * epsilon := by
  have h0 : ‖B 0‖ ≤ epsilon := by
    apply ContinuousLinearMap.opNorm_le_bound _ hepsilon
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    simpa only [Real.norm_eq_abs] using hzero v w
  have h1 : ‖fderiv ℝ B 0‖ ≤ epsilon := by
    apply ContinuousLinearMap.opNorm_le_bound _ hepsilon
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    rw [Real.norm_eq_abs,
      ← eto (hB.differentiable (by simp) 0)]
    exact fO u v w
  have h2 : ‖fderiv ℝ (fderiv ℝ B) 0‖ ≤ (1 + C) * epsilon := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    rw [Real.norm_eq_abs, ← viU hB]
    convert kJ u v w z using 1
    ring
  have hbound : epsilon ≤ (1 + C) * epsilon := by nlinarith
  change max ‖B 0‖ (max ‖fderiv ℝ B 0‖ ‖fderiv ℝ (fderiv ℝ B) 0‖) ≤ _
  exact max_le (h0.trans hbound) (max_le (h1.trans hbound) h2)
theorem viW
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {e : aLo → N.model.carrier}
    (he : Qh (𝓡 3) (𝓡 3) ∞ e 0)
    (hcenter : ∀ v w,
      N.afY.c7 e 0 v w = inner ℝ v w)
    (horder : 2 ≤ ⌊epsilon⁻¹⌋₊) (v w : aLo) :
    |c08 N e 0 v w| ≤ epsilon * ‖v‖ * ‖w‖ := by
  have h := viX N horder (e 0) 0 (by omega)
    (fun i => mfderiv (𝓡 3) (𝓡 3) e 0 (![v, w] i))
  have hnorm (z : aLo) :
      N.afY.cV (e 0) (mfderiv (𝓡 3) (𝓡 3) e 0 z) = ‖z‖ := by
    change Real.sqrt (N.afY.c7 e 0 z z) = ‖z‖
    rw [hcenter, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  rw [show c08 N e 0 v w =
      cRF N (e 0)
        (fun i => mfderiv (𝓡 3) (𝓡 3) e 0 (![v, w] i)) from
    oTD N he ![v, w]]
  simpa [aO.aaC,
    Fin.prod_univ_succ, hnorm, mul_assoc] using h
theorem viY
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {r s R : ℝ} (hr : 0 < r) (hrs : r < s) (hsR : s < R)
    (e : aLo → N.model.carrier)
    (he : Qo (𝓡 3) (𝓡 3) ∞ e (ball 0 R))
    (hi : ∀ x ∈ ball 0 R, (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible)
    (hcenter : ∀ v w,
      N.afY.c7 e 0 v w = inner ℝ v w)
    (afr : ∀ x ∈ ball 0 R, ∀ w,
      N.afY.c7 e x x w = inner ℝ x w)
    (horder : 2 ≤ ⌊epsilon⁻¹⌋₊) :
    ‖aax (c08 N e) 0‖ ≤
      (1 + ‖cl9‖ * 2) * epsilon := by
  obtain ⟨B, hB, cG4, kJ⟩ :=
    viK N hr hrs hsR e he hi
      hcenter afr horder
  obtain ⟨B₁, hB₁, viZ, fO⟩ :=
    viG N hr hrs hsR e he hi
      hcenter afr horder
  have vi0 : B =ᶠ[𝓝 (0 : aLo)] B₁ := cG4.trans viZ.symm
  have vi1 (u v w : aLo) :
      |fderiv ℝ (fun y => B y v w) 0 u| ≤
        epsilon * ‖u‖ * ‖v‖ * ‖w‖ := by
    have hev : (fun y => B y v w) =ᶠ[𝓝 (0 : aLo)]
        (fun y => B₁ y v w) :=
      vi0.mono (fun _ hy => congrArg (fun L : aaT 3 => L v w) hy)
    rw [hev.fderiv_eq]
    exact fO u v w
  have hzero (v w : aLo) : |B 0 v w| ≤ epsilon * ‖v‖ * ‖w‖ := by
    rw [cG4.self_of_nhds]
    exact viW N
      (he.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self (hr.trans (hrs.trans hsR)))))
      hcenter horder v w
  have hnorm := viV hB N.epsilon_pos.le
    (by positivity : 0 ≤ ‖cl9‖ * 2)
    hzero vi1 kJ
  have nQ : aax B 0 = aax (c08 N e) 0 := by
    unfold aax
    rw [cG4.self_of_nhds, cG4.fderiv_eq,
      (cG4.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact nQ ▸ hnorm
theorem lou
    {F G : aLo → aaT 3} {x : aLo}
    (hF : Qi ℝ ∞ F x) (hG : Qi ℝ ∞ G x) :
    aax (fun y => F y - G y) x = aax F x - aax G x := by
  have hF₁ : ContDiffAt ℝ 1 F x := hF.of_le (by simp)
  have hG₁ : ContDiffAt ℝ 1 G x := hG.of_le (by simp)
  have hder : fderiv ℝ (fun y => F y - G y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ F y - fderiv ℝ G y) := by
    filter_upwards [hF₁.eventually (by norm_num), hG₁.eventually (by norm_num)]
      with y hFy hGy
    exact fderiv_fun_sub (hFy.differentiableAt (by norm_num))
      (hGy.differentiableAt (by norm_num))
  have hDF : Qj ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hDG : Qj ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold aax
  rw [hder.self_of_nhds, hder.fderiv_eq, fderiv_fun_sub hDF hDG]
  rfl
theorem vi2
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {e : aLo → N.model.carrier}
    (he : Qh (𝓡 3) (𝓡 3) ∞ e 0) :
    aax (c08 N e) 0 =
      aax (fun y => N.scale • g.c7 (N.forward ∘ e) y) 0 -
        aax (N.afY.c7 e) 0 := by
  exact lou
    ((g.aii ((N.aa6 (e 0)).comp 0 he)).const_smul
      N.scale)
    (N.afY.aii he)
theorem vix
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {R : ℝ} (hR : 0 < R)
    (e : aLo → N.model.carrier)
    (he : Qo (𝓡 3) (𝓡 3) ∞ e (ball 0 R))
    (hi : ∀ x ∈ ball 0 R, (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible)
    (hcenter : ∀ v w,
      N.afY.c7 e 0 v w = inner ℝ v w)
    (afr : ∀ x ∈ ball 0 R, ∀ w,
      N.afY.c7 e x x w = inner ℝ x w)
    (horder : 2 ≤ ⌊epsilon⁻¹⌋₊) :
    dist (aax (fun y => N.scale •
      g.c7 (N.forward ∘ e) y) 0)
      (aax (N.afY.c7 e) 0) ≤
        (1 + ‖cl9‖ * 2) * epsilon := by
  rw [dist_eq_norm, ← vi2 N
    (he.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR)))]
  exact viY N
    (r := R / 3) (s := 2 * R / 3)
    (by positivity) (by linarith) (by linarith) e he hi hcenter afr horder
end PoincareMT.nF.iG
end
end
section
open Set
open scoped ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {E F : Type u} [Qe E] [Ql ℝ E]
  [FiniteDimensional ℝ E] [Qe F] [Ql ℝ F]
  {C : Set ℝ} {U : Set E}
noncomputable def lwd (C : Set ℝ) (U : Set E) (f : ℝ × E → F) :
    ℕ → ℝ × E → F
  | 0 => f
  | j + 1 => M08.aYK C U (lwd C U f j)
omit [FiniteDimensional ℝ E] in
theorem vEK (hC : UniqueDiffOn ℝ C) (hU : IsOpen U)
    (f : ℝ × E → F) (hf : Qm ℝ ∞ f (C ×ˢ U)) (j : ℕ) :
    Qm ℝ ∞ (lwd C U f j) (C ×ˢ U) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact M08.dOY hC hU _ ih
theorem jE2 [CompleteSpace F]
    {a b : ℝ} (hab : a < b) (hU : IsOpen U)
    (f : ℝ × E → F) (hf : Qm ℝ ∞ f (Icc a b ×ˢ U)) :
    Qm ℝ ∞ (fun z : E × ℝ => ∫ t in a..z.2, f (t, z.1)) (U ×ˢ Icc a b) := by
  let t₀ : Icc a b := ⟨a, le_rfl, hab.le⟩
  have hJ := vEK (uniqueDiffOn_Icc hab) hU f hf
  choose Φ hΦ hvalue using fun j =>
    vEL (uniqueDiffOn_Icc hab) hU
      (lwd (Icc a b) U f j) (hJ j)
  let Ψ : ℕ → E → C(Icc a b, F)
    | 0 => fun x => clc t₀ (Φ 0 x)
    | j + 1 => Φ j
  have hΨ (j : ℕ) : Qm ℝ ∞ (Ψ j) U := by
    cases j with
    | zero => exact (clc (E := F) t₀).contDiff.comp_contDiffOn (hΦ 0)
    | succ j => exact hΦ j
  have ht (j : ℕ) (x : E) (hx : x ∈ U) (r : Icc a b) : Qp
      (fun s => Ψ j x (projIcc a b hab.le s)) (Ψ (j + 1) x r) (Icc a b) r.val := by
    cases j with
    | zero => exact o0h t₀ r (Φ 0 x)
    | succ j =>
      change HasDerivWithinAt (fun s => Φ j x (projIcc a b hab.le s)) (Φ (j + 1) x r)
        (Icc a b) r.val
      rw [hvalue (j + 1) x hx r]
      apply (M08.dzp _ (hJ j) r.property hx).congr_of_mem _ r.property
      intro s hs
      rw [hvalue j x hx, projIcc_of_mem hab.le hs]
  have h := o0i hab t₀ hU Ψ hΨ ht
  apply h.congr
  intro z hz
  change (∫ t in a..z.2, f (t, z.1)) =
    clc t₀ (Φ 0 z.1) (projIcc a b hab.le z.2)
  rw [jqQ, projIcc_of_mem hab.le hz.2]
  apply intervalIntegral.integral_congr_Ioo_of_le hz.2.1
  intro t ht
  have htC : t ∈ Icc a b := ⟨ht.1.le, ht.2.le.trans hz.2.2⟩
  change f (t, z.1) = Φ 0 z.1 (projIcc a b hab.le t)
  rw [projIcc_of_mem hab.le htC]
  exact (hvalue 0 z.1 hz.1 ⟨t, htC⟩).symm
end PoincareMT.k6
end
section
open Set
open scoped Topology ContDiff
namespace PoincareMT.k6
variable {P E : Type*} [Qe P] [Ql ℝ P]
  [FiniteDimensional ℝ P] [Qe E] [Ql ℝ E]
  [FiniteDimensional ℝ E] {a b : ℝ}
noncomputable def ijd (C : Set ℝ) (f : ℝ × E → E) : ℕ → ℝ × E → E
  | 0 => Prod.snd
  | j + 1 => fun z => fderivWithin ℝ (ijd C f j) (C ×ˢ univ) z (1, f z)
omit [FiniteDimensional ℝ E] in
theorem vEP {C : Set ℝ} (hC : UniqueDiffOn ℝ C)
    (f : ℝ × E → E) (hf : Qm ℝ ∞ f (C ×ˢ univ)) (j : ℕ) :
    Qm ℝ ∞ (ijd C f j) (C ×ˢ univ) := by
  induction j with
  | zero => exact contDiffOn_snd
  | succ j ih =>
    exact (ih.fderivWithin (hC.prod uniqueDiffOn_univ) (by simp)).clm_apply
      (contDiffOn_const.prodMk hf)
theorem vEG (hab : a < b) (t₀ : Icc a b)
    {U : Set P} (hU : IsOpen U) (f : ℝ × E → E)
    (hf : Qm ℝ ∞ f (Icc a b ×ˢ univ)) (Φ : P → C(Icc a b, E))
    (hΦ : Qm ℝ ∞ Φ U)
    (ht : ∀ x ∈ U, ∀ r : Icc a b, Qp
      (fun s => Φ x (projIcc a b hab.le s)) (f (r.val, Φ x r)) (Icc a b) r.val) :
    Qm ℝ ∞ (dbR hab.le Φ) (U ×ˢ Icc a b) := by
  have hJ := vEP (uniqueDiffOn_Icc hab) f hf
  let Ψ : ℕ → P → C(Icc a b, E) := fun j x =>
    b9R (ijd (Icc a b) f j) (hJ j).continuousOn (Φ x)
  have hΨ (j : ℕ) : Qm ℝ ∞ (Ψ j) U :=
    (jqK (uniqueDiffOn_Icc hab) _ (hJ j)).comp_contDiffOn hΦ
  have hΨt (j : ℕ) (x : P) (hx : x ∈ U) (r : Icc a b) : Qp
      (fun s => Ψ j x (projIcc a b hab.le s)) (Ψ (j + 1) x r) (Icc a b) r.val := by
    let γ : ℝ → ℝ × E := fun s => (s, Φ x (projIcc a b hab.le s))
    have hπ : projIcc a b hab.le r.val = r := projIcc_of_mem hab.le r.property
    have hdγ : Qp γ (1, f (r.val, Φ x r)) (Icc a b) r.val :=
      (hasDerivWithinAt_id r.val (Icc a b)).prodMk (ht x hx r)
    have hγ : γ r.val ∈ Icc a b ×ˢ (univ : Set E) := ⟨r.property, mem_univ _⟩
    have hd := ((hJ j).differentiableOn (by simp) _ hγ).hasFDerivWithinAt.comp_hasDerivWithinAt
      r.val hdγ (fun s hs => ⟨hs, mem_univ _⟩)
    have hγr : γ r.val = (r.val, Φ x r) := by dsimp only [γ]; rw [hπ]
    rw [hγr] at hd
    apply hd.congr_of_mem _ r.property
    intro s hs
    change ijd (Icc a b) f j
        ((projIcc a b hab.le s).val, Φ x (projIcc a b hab.le s)) =
      ijd (Icc a b) f j (s, Φ x (projIcc a b hab.le s))
    rw [projIcc_of_mem hab.le hs]
  exact o0i hab t₀ hU Ψ hΨ hΨt
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b c : ℝ} {x y : G.Point}
private theorem lwu {p : zH G T a b x y}
    {R : agU G p} (V : aoo G p R) {t : ℝ}
    (ht : t ∈ Icc a b) (hfix : ∀ u, V.wJ (Real.sqrt t) u = R.curve (Real.sqrt t)) :
    ∀ u ∈ V.afZ, V.family t u = p.curve t := by
  have hs : Real.sqrt t ∈ nU a b :=
    ⟨Real.sqrt_le_sqrt ht.1, Real.sqrt_le_sqrt ht.2⟩
  intro u hu
  have hsq := V.azL _ hs u hu
  rw [Real.sq_sqrt (p.akW.trans ht.1)] at hsq
  rw [← hsq, hfix u, R.agrees _ hs, Real.sq_sqrt (p.akW.trans ht.1)]
theorem vFF (j5 : aaM.{u} n)
    (q : zH G T a b x y) (p : zH G T a c x (q.curve c))
    (hc : c < b) (Rp : agU G p) (Rq : agU G q)
    (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j) {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qo (gI n) (gI n) ∞ lift U)
    (hright : ∀ z ∈ U, (G.jN.cylinder j).tol9 (lift z) = z)
    (hqU : Rq.curve (Real.sqrt c) ∈ U) (w : Qa ℝ (Fin n)) :
    ∃ Vp : aoo G p Rp, ∃ Vq : aoo G q Rq,
      Vp.cms ∧ b1C Vq ∧
      (∀ u ∈ Vp.afZ ∩ Vq.afZ, Vp.family c u = Vq.family c u) ∧
      (axO Vp (Real.sqrt c)).val = ((G.jN.metric j).abS
        (lift (Rq.curve (Real.sqrt c))).1 (lift (Rq.curve (Real.sqrt c))).2 w).val ∧
      (axO Vq (Real.sqrt c)).val = ((G.jN.metric j).abS
        (lift (Rq.curve (Real.sqrt c))).1 (lift (Rq.curve (Real.sqrt c))).2 w).val := by
  have hc0 : 0 ≤ c := p.akW.trans p.ad4.le
  have doA : Real.sqrt a < Real.sqrt c := Real.sqrt_lt_sqrt p.akW p.ad4
  have ije : Real.sqrt c < Real.sqrt b := Real.sqrt_lt_sqrt hc0 hc
  have hsp : Real.sqrt c ∈ nU a c := ⟨doA.le, le_rfl⟩
  have hsq : Real.sqrt c ∈ nU a b := ⟨doA.le, ije.le⟩
  have hpoint : Rp.curve (Real.sqrt c) = Rq.curve (Real.sqrt c) := by
    rw [Rp.agrees _ hsp, Rq.agrees _ hsq, Real.sq_sqrt hc0, p.aQy]
  obtain ⟨Vp, kZD, jF2, lwr⟩ := oZH j5 Rp j lift
    hU hlift hright hsp (hpoint.symm ▸ hqU) isOpen_Ioo ⟨doA, ije⟩ w
  obtain ⟨Vq, bvl, vFG, lws⟩ := oZH j5 Rq j lift
    hU hlift hright hsq hqU isOpen_Ioo ⟨doA, ije⟩ w
  have hpa : Real.sqrt a ∈ nU a c := ⟨le_rfl, doA.le⟩
  have hqa : Real.sqrt a ∈ nU a b :=
    ⟨le_rfl, (doA.trans ije).le⟩
  have hqb : Real.sqrt b ∈ nU a b :=
    ⟨(doA.trans ije).le, le_rfl⟩
  refine ⟨Vp, Vq, ?_, ?_, ?_, ?_, lws⟩
  · apply Vp.dbI.mpr
    exact lwu Vp ⟨le_rfl, p.ad4.le⟩
      (kZD _ hpa (fun ht => (lt_irrefl _ ht.1)))
  · constructor
    · apply Vq.dbI.mpr
      exact lwu Vq ⟨le_rfl, q.ad4.le⟩
        (bvl _ hqa (fun ht => (lt_irrefl _ ht.1)))
    · apply Vq.fia.mpr
      exact lwu Vq ⟨q.ad4.le, le_rfl⟩
        (bvl _ hqb (fun ht => (lt_irrefl _ ht.2)))
  · intro u hu
    have hp := Vp.azL _ hsp u hu.1
    have hq := Vq.azL _ hsq u hu.2
    rw [Real.sq_sqrt hc0] at hp hq
    rw [← hp, ← hq, jF2, vFG, hpoint]
  · exact lwr.trans (congrArg (fun z : G.Point =>
      ((G.jN.metric j).abS (lift z).1 (lift z).2 w).val) hpoint)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ c : ℝ} {x y : G.Point}
theorem vGw (j5 : aaM.{u} n)
    (q : zH G T τ₁ τ₂ x y)
    (p : zH G T τ₁ c x (q.curve c)) (D : cIR q p)
    (d : ℝ) (hd : 0 < d) (cQ : 2 * d < D.radius) :
    ag5 G (lwP j5 q p D d hd cQ) =
      (∫ t in τ₁..(c - 2 * d), a0I G p t) +
        (∫ t in (c - 2 * d)..(c - d),
          aD5 G
            (cbl D.index D.lift p.curve q.curve (c - 3 * d / 2) (d / 2))
            (aEb G
              (cbl D.index D.lift p.curve q.curve (c - 3 * d / 2) (d / 2))) t) +
        ∫ t in (c - d)..τ₂, a0I G q t := by
  let γ := cmF D.index D.lift p.curve q.curve c D.radius d
  let F := aD5 G γ (aEb G γ)
  have ha : τ₁ < c - 2 * d := by linarith [D.c1x]
  have hab : c - 2 * d < c - d := by linarith
  have hb : c - d < τ₂ := by linarith [D.eQ4, D.radius_pos]
  have jGn (s : ℝ) (hs : s ∈ Icc (c - D.radius) c) :
      (G.jN.cylinder D.index).tol9 (D.lift (p.curve s)) = p.curve s :=
    D.fQI _ (D.fiG s hs)
  have ijO (s : ℝ) (hs : s ∈ Icc (c - D.radius) c) :
      (G.jN.cylinder D.index).tol9 (D.lift (q.curve s)) = q.curve s :=
    D.fQI _ (D.d9j s ⟨hs.1, by linarith [hs.2, D.radius_pos]⟩)
  have oL : IntervalIntegrable F volume τ₁ τ₂ :=
    (lwP j5 q p D d hd cQ).a7U
  have hleft : IntervalIntegrable F volume τ₁ (c - 2 * d) := oL.mono_set (by
    rw [uIcc_of_le ha.le, uIcc_of_le q.ad4.le]
    exact Icc_subset_Icc_right (hab.le.trans hb.le))
  have agG : IntervalIntegrable F volume (c - 2 * d) (c - d) := oL.mono_set (by
    rw [uIcc_of_le hab.le, uIcc_of_le q.ad4.le]
    exact Icc_subset_Icc ha.le hb.le)
  have hright : IntervalIntegrable F volume (c - d) τ₂ := oL.mono_set (by
    rw [uIcc_of_le hb.le, uIcc_of_le q.ad4.le]
    exact Icc_subset_Icc_left (ha.le.trans hab.le))
  have fNp : (∫ s in τ₁..(c - 2 * d), F s) =
      ∫ s in τ₁..(c - 2 * d), a0I G p s := by
    apply intervalIntegral.integral_congr_Ioo_of_le ha.le
    intro s hs
    apply gzR p ⟨hs.1, by linarith [hs.2]⟩
    filter_upwards [gt_mem_nhds hs.2] with t ht
    exact lxB D.index D.lift p.curve q.curve hd jGn
      (fun _ ht => D.lxx ht) ht.le
  have lxD : (∫ s in (c - 2 * d)..(c - d), F s) =
      ∫ s in (c - 2 * d)..(c - d),
        aD5 G
          (cbl D.index D.lift p.curve q.curve (c - 3 * d / 2) (d / 2))
          (aEb G
            (cbl D.index D.lift p.curve q.curve (c - 3 * d / 2) (d / 2))) s := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab.le
    intro s hs
    apply d86
    have hsI : s ∈ Ioo (c - D.radius) c := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    filter_upwards [isOpen_Ioo.mem_nhds hsI] with t ht
    exact ijP D.index D.lift p.curve q.curve ⟨ht.1.le, ht.2⟩
  have iiz : (∫ s in (c - d)..τ₂, F s) =
      ∫ s in (c - d)..τ₂, a0I G q s := by
    apply intervalIntegral.integral_congr_Ioo_of_le hb.le
    intro s hs
    apply gzR q ⟨(ha.trans hab).trans hs.1, hs.2⟩
    filter_upwards [lt_mem_nhds hs.1] with t ht
    exact lxC D.index D.lift p.curve q.curve hd cQ ijO ht.le
  change (∫ s in τ₁..τ₂, F s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft (agG.trans hright),
    ← intervalIntegral.integral_add_adjacent_intervals agG hright,
    fNp, lxD, iiz, add_assoc]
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
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem iik (j5 : aaM.{u} n)
    (q : G.Point) (v w : G.Horizontal q) (c : ℝ) :
    arB G.wC q v (c • w) = c * arB G.wC q v w := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  obtain ⟨A, hA⟩ := H.e4_tensor.1 q
  have heval (v w : G.Horizontal q) : arB G.wC q v w = A ![v, w] := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hA ![v, w]
  rw [H.ena q v, heval, H.ena q v w, heval]
  simpa only [smul_eq_mul, Matrix.vecCons] using A.cons_smul ![v] c w
theorem vA9 (j5 : aaM.{u} n)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP) (s c : ℝ) (W : G.Horizontal (R.curve s)) :
    aCy G R E s (c • W) = c * aCy G R E s W := by
  simp only [aCy, map_smul, Submodule.coe_smul,
    iik j5, smul_eq_mul]
  ring
theorem lu8
    (E₁ E₂ : ahK G R.curve (nU τ₁ τ₂)
      R.zP) {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (W : G.Horizontal (R.curve s)) :
    aCy G R E₁ s W = aCy G R E₂ s W := by
  have hd := eub E₁ E₂ hs
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4) s hs)
    ((R.smooth.mono R.adn s hs).mdifferentiableWithinAt (by simp))
  simp only [aCy, hd]
noncomputable def iiJ (V : aoo G p R) (s : ℝ) : ℝ :=
  derivWithin (cA7 V) (nU τ₁ τ₂) s -
    M08.a2O (nU τ₁ τ₂) V.afZ
      (aME V) (s, 0)
theorem vBa (j5 : aaM.{u} n)
    (V : aoo G p R) :
    Qm ℝ ∞ (iiJ V) (nU τ₁ τ₂) := by
  have hC : UniqueDiffOn ℝ (nU τ₁ τ₂) :=
    uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have z8 := (M08.b0C hC hP (aME V)
    (b6e j5 V)).comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ hs => ⟨hs, hzero⟩)
  exact ((gzZ V).derivWithin hC (m := ∞) (by simp)).sub z8
theorem oY3 (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (V : aoo G p R)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP) {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    iiJ V s = aCy G R E s (axO V s) := by
  obtain ⟨D⟩ := cgG V
  have hid := gz0 v8 j5 V D hs
  rw [lu8 D.bXf E
    (Ioo_subset_Icc_self hs)] at hid
  unfold iiJ
  linarith
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem iiK
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {T τ₁ τ₂ σ₁ σ₂ : ℝ} {x₁ y₁ x₂ y₂ : G.Point}
    {p₁ : zH G T τ₁ τ₂ x₁ y₁} {p₂ : zH G T σ₁ σ₂ x₂ y₂}
    (R₁ : agU G p₁) (R₂ : agU G p₂)
    {a c s₀ : ℝ} (hac : a < c)
    (hsub₁ : Icc a c ⊆ nU τ₁ τ₂)
    (cmA : Icc a c ⊆ nU σ₁ σ₂)
    (E₁ : ahK G R₁.curve (nU τ₁ τ₂)
      R₁.zP)
    (E₂ : ahK G R₂.curve (nU σ₁ σ₂)
      R₂.zP)
    (iiF : ∀ s ∈ Icc a c, ∀ Z : G.Horizontal (R₁.curve s),
      aCy G R₁ E₁ s Z = 0)
    (iiG : ∀ s ∈ Icc a c, ∀ Z : G.Horizontal (R₂.curve s),
      aCy G R₂ E₂ s Z = 0)
    (hs₀ : s₀ ∈ Icc a c) (heq : R₁.curve s₀ = R₂.curve s₀)
    (abx : HEq (R₁.zP s₀) (R₂.zP s₀)) :
    ∀ s ∈ Icc a c,
      R₁.curve s = R₂.curve s ∧ HEq (R₁.zP s) (R₂.zP s) := by
  let f := fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
    (E := G.Horizontal) (R₁.curve s) (R₁.zP s)
  let g := fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
    (E := G.Horizontal) (R₂.curve s) (R₂.zP s)
  have hfc : ContinuousOn f (Icc a c) :=
    ((gzV R₁).mono hsub₁).continuousOn
  have hgc : ContinuousOn g (Icc a c) :=
    ((gzV R₂).mono cmA).continuousOn
  let : T2Space (Bundle.TotalSpace (Qa ℝ (Fin n)) G.Horizontal) :=
    vBd (Qa ℝ (Fin n)) G.Horizontal
  let : PreconnectedSpace (Icc a c) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let A : Set (Icc a c) := {s | f s = g s}
  have hclosed : IsClosed A := isClosed_eq hfc.domRestrict hgc.domRestrict
  have hopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    have bB3 := Bundle.TotalSpace.ext_iff.mp hs
    have hlocal := vAZ jo j5 R₁ R₂ hac hsub₁ cmA
      E₁ E₂ iiF iiG s.property bB3.1 bB3.2
    apply (eventually_nhds_subtype_iff (Icc a c) s (fun t => f t = g t)).mpr
    filter_upwards [hlocal] with t ht
    exact Bundle.TotalSpace.ext ht.1 ht.2
  have bFk : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨⟨s₀, hs₀⟩, Bundle.TotalSpace.ext heq abx⟩
  intro s hs
  have hmem : (⟨s, hs⟩ : Icc a c) ∈ A := by rw [bFk]; trivial
  exact Bundle.TotalSpace.ext_iff.mp hmem
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
private theorem vzF {q r : G.Point} (h : q = r)
    (v : G.Horizontal q) : (h.symm ▸ v : G.Horizontal r).val = v.val := by
  cases h
  rfl
private theorem fP9 {q r : G.Point} (h : q = r)
    {v : G.Horizontal q} {w : G.Horizontal r} (hv : HEq v w) : v.val = w.val := by
  cases h
  exact congrArg Subtype.val (eq_of_heq hv)
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem jE4 (V : aoo G p R)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    (axO V s).val =
      mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun u => V.wJ s u) 0 (1 : ℝ) := by
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  exact (vzF (V.a0M s) (cmw V s 0)).trans
    (fh5 V hs hzero)
variable (V W : aoo G p R) (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n)) (c : ℝ)
theorem vzG
    (hW : ∀ s v, W.wJ s v = bPy V b lift η c (s, v))
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qo (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qg ℝ ∞ η)
    (hsupport : tsupport η ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hsrc : ∀ s ∈ tsupport η, R.curve s ∈ U)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    (axO W s).val = (fun v w : ahC n => v + c • w)
      (axO V s).val ((G.jN.metric b).abS
        (lift (R.curve s)).1 (lift (R.curve s)).2 (η s)).val := by
  dsimp only
  by_cases hsupp : s ∈ tsupport η
  · obtain ⟨r, hr, hrv, hshift⟩ := oYu V b lift η c hU hlift hη
      hsupport hsrc
    let P := Ioo (-r) r
    have hP : IsOpen P := isOpen_Ioo
    have hzero : (0 : ℝ) ∈ P := ⟨neg_lt_zero.mpr hr, hr⟩
    have u7 : P ⊆ V.afZ := by
      rw [V.afZ_eq]
      exact Ioo_subset_Ioo (neg_le_neg hrv) hrv
    let β := fun z : ℝ × ℝ => lift (V.wJ z.1 z.2)
    have hβ : Qo ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β
        (tsupport η ×ˢ P) :=
      hlift.comp (V.azM.mono (fun z hz =>
        V.aA2 ⟨Ioo_subset_Icc_self (hsupport hz.1), u7 hz.2⟩))
        (fun z hz => (hshift z.1 hz.1 z.2 hz.2).1)
    have hrec (t : ℝ) (ht : t ∈ tsupport η) (u : ℝ) (hu : u ∈ P) :
        (G.jN.cylinder b).tol9 (β (t, u)) = V.wJ t u :=
      hright _ (hshift t ht u hu).1
    let β' := fun z : ℝ × ℝ => ((β z).1,
      (G.jN.wA b).bCZ (β z).2 ((c * z.2) • η z.1))
    have luB : Qo ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
        (fun z => (β z).2) (tsupport η ×ˢ P) := fun z hz => (hβ z hz).snd
    have hv : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
        (𝓘(ℝ, Qa ℝ (Fin n))) ∞ (fun z : ℝ × ℝ => (c * z.2) • η z.1) :=
      (contMDiff_const.mul contMDiff_snd).smul (hη.contMDiff.comp contMDiff_fst)
    have hsp := (G.jN.wA b).dCp.comp
      (luB.prodMk hv.contMDiffOn) (fun z hz => (hshift z.1 hz.1 z.2 hz.2).2)
    have hβ' : Qo ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β'
        (tsupport η ×ˢ P) := fun z hz => (hβ z hz).fst.prodMk (hsp z hz)
    have et8 (t : ℝ) (ht : t ∈ tsupport η) (u : ℝ) (_hu : u ∈ P) :
        (G.jN.cylinder b).tol9 (β' (t, u)) = W.wJ t u := by
      rw [hW]
      simp only [bPy, if_pos ht]
      rfl
    have dos : β' (s, 0) = β (s, 0) := by
      simp only [β', mul_zero, zero_smul, TopologicalSpace.Opens.cIL, Prod.mk.eta]
    have sO := hβ.comp ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn
      (fun _ hu => ⟨hsupp, hu⟩)
    have hq := (dou b sO).contDiffAt (hP.mem_nhds hzero)
    have hlin : HasDerivAt (fun u : ℝ => (c * u) • η s) (c • η s) 0 := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id (0 : ℝ)).const_mul c).smul_const (η s)
    have hderiv : deriv (fun u => (β' (s, u)).2.val) 0 =
        deriv (fun u => (β (s, u)).2.val) 0 + c • η s := by
      apply HasDerivAt.deriv
      apply ((hq.differentiableAt (by simp)).hasDerivAt.add hlin).congr_of_eventuallyEq
      filter_upwards [hP.mem_nhds hzero] with u hu
      exact (G.jN.wA b).dCm (hshift s hsupp u hu).2
    have hY := fP6 V b hP hzero hβ hrec hsupp
    have hY' := fP6 W b hP hzero hβ' et8 hsupp
    rw [hderiv, dos] at hY'
    have hbase := (hrec s hsupp 0 hzero).trans (V.a0M s)
    have luC : β (s, 0) = lift (R.curve s) := congrArg lift (V.a0M s)
    rw [luC] at hbase hY hY'
    have hval := fP9 hbase.symm hY
    have b0b := fP9 hbase.symm hY'
    rw [b0b, hval, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
  · have heq : (fun u => W.wJ s u) = fun u => V.wJ s u :=
      funext (fun u => (hW s u).trans
        (dR3 V b lift η c hsupp))
    rw [jE4 W hs, jE4 V hs,
      heq, image_eq_zero_of_notMem_tsupport hsupp, map_zero, Submodule.coe_zero,
      smul_zero, add_zero]
    rfl
theorem vzH (Z : aoo G p R)
    (hW : ∀ s v, W.wJ s v = bPy V b lift η c (s, v))
    (hZ : ∀ s v, Z.wJ s v = bI1 R b lift η (s, v))
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qo (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qg ℝ ∞ η)
    (hsupport : tsupport η ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hsrc : ∀ s ∈ tsupport η, R.curve s ∈ U)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    axO W s = axO V s + c • axO Z s := by
  apply Subtype.ext
  rw [Submodule.coe_add, Submodule.coe_smul,
    vzG V W b lift η c hW hU hlift hright hη hsupport hsrc hs,
    fQa R b lift η Z hZ (fun t ht => hright _ (hsrc t ht)) hs]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
private theorem vzx {T τ : ℝ} {q r : G.Point}
    (h : q = r) (hq : G.e9.rW q = T - τ)
    (hr : G.e9.rW r = T - τ) (f : G.Point → ℝ)
    {Y : G.Horizontal q} {Z : G.Horizontal r} (hY : HEq Y Z) :
    baM G ⟨q, hq⟩ f Y Y =
      baM G ⟨r, hr⟩ f Z Z := by
  cases h
  cases hY
  rfl
private theorem vzy {q r : G.Point}
    (h : q = r) (f : G.Point → ℝ)
    {Y : G.Horizontal q} {Z : G.Horizontal r} (hY : HEq Y Z) :
    mvfderiv (gI n) f q Y.val = mvfderiv (gI n) f r Z.val := by
  cases h
  cases hY
  rfl
theorem oXK
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (V : aoo G p R) (D : a0L V)
    {s : ℝ} (hs : s ∈ nU a b)
    (f : G.Point → ℝ) (O : Set G.Point) (hO : IsOpen O) (hp : R.curve s ∈ O)
    (hf : Qo (gI n) (𝓘(ℝ, ℝ)) ∞ f O) :
    deriv (deriv (fun v => f (V.wJ s v))) 0 =
      baM G ⟨R.curve s, R.ay6 s hs⟩ f
        (axO V s) (axO V s) +
      mvfderiv (gI n) f (R.curve s)
        (d8Z V D s hs).val := by
  obtain ⟨j, N, P, β, hN, hsN, hP, hzero, aFO, hβ, hrec, lB⟩ :=
    luz V hs
  obtain ⟨W⟩ := cmy j v8
  let S := nU a b ∩ N
  have hsS : s ∈ S := ⟨hs, hsN⟩
  let t := (β (s, 0)).1
  let z : ℝ → G.jN.wA j := fun v => (β (s, v)).2
  let q : ℝ → Qa ℝ (Fin n) := fun v => (z v).val
  let e := (G.jN.cylinder j).toaFv
  let F : G.jN.wA j → G.Point := fun w => e.tol9 (t, w)
  let φ : G.jN.wA j → ℝ := f ∘ F
  have hF : ContMDiff (𝓡 n) (gI n) ∞ F :=
    e.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hbase : F (z 0) = R.curve s := (hrec s hsS 0 hzero).trans (V.a0M s)
  have hz : Qh (𝓘(ℝ, ℝ)) (𝓡 n) ∞ z 0 :=
    ((hβ.comp ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn
      (fun _ hv => ⟨hsS, hv⟩)) 0 hzero).snd.contMDiffAt (hP.mem_nhds hzero)
  have hφ : Qo (𝓡 n) (𝓘(ℝ, ℝ)) ∞ φ (F ⁻¹' O) :=
    hf.comp hF.contMDiffOn (fun _ hw => hw)
  have htarget : z 0 ∈ F ⁻¹' O := by
    change F (z 0) ∈ O
    rwa [hbase]
  have hchain := vzz (G.jN.wA j) (W.flow.connection t.val)
    φ (F ⁻¹' O) (hO.preimage hF.continuous) hφ z hz htarget
  have htime (r : ℝ) (hr : r ∈ S) : T - r ^ 2 ∈ (G.jN.interval j).domain := by
    rw [← lB r hr 0 hzero]
    exact (β (r, 0)).1.property
  let Γ := M08.aEa W.flow T (z 0) S (s, q 0)
  have hc : (show EuclideanSpace ℝ (Fin n) from
      (W.flow.connection t.val).connection (fun _ => deriv q 0) (z 0) (deriv q 0)) =
        Γ (deriv q 0) (deriv q 0) := by
    rw [show t.val = T - s ^ 2 from lB s hsS 0 hzero]
    exact oYs (G.jN.wA j) W.flow T htime (z 0) (z 0)
      hsS (deriv q 0) (deriv q 0)
  have hf0 : Qh (gI n) (𝓘(ℝ, ℝ)) ∞ f (F (z 0)) :=
    hf.contMDiffAt (hO.mem_nhds htarget)
  have hH := vzA (dop j v8 W)
    t (z 0) (lB s hsS 0 hzero) f hf0 (deriv q 0) (deriv q 0)
  have hdf := vzB
    (g := dCo j W) t (z 0) f hf0
      (deriv (deriv q) 0 + Γ (deriv q 0) (deriv q 0))
  have hY := fP6 V j hP hzero hβ hrec hsS
  have hA := luA V D j v8 W (z 0)
    inter_subset_left hP hzero aFO hβ hrec lB hsS
  have iJ : (fun v => f (V.wJ s v)) =ᶠ[𝓝 0] (fun v => φ (z v)) := by
    filter_upwards [hP.mem_nhds hzero] with v hv
    have ht : (β (s, v)).1 = t := Subtype.ext
      ((lB s hsS v hv).trans (lB s hsS 0 hzero).symm)
    rw [← hrec s hsS v hv]
    change f (e.tol9 ((β (s, v)).1, (β (s, v)).2)) = _
    rw [ht]
    rfl
  rw [iJ.deriv.deriv_eq]
  change deriv (deriv (fun v => φ (z v))) 0 = _
  change deriv (deriv (fun v => φ (z v))) 0 =
    (W.flow.connection t.val).k8 φ (z 0) (deriv q 0) (deriv q 0) +
      mvfderiv (𝓡 n) φ (z 0) (deriv (deriv q) 0 +
        (show EuclideanSpace ℝ (Fin n) from
          (W.flow.connection t.val).connection (fun _ => deriv q 0) (z 0) (deriv q 0))) at hchain
  rw [hc] at hchain
  exact hchain.trans ((congrArg₂ (· + ·) hH hdf).trans (congrArg₂ (· + ·)
    (vzx hbase _ _ f hY.symm)
    (vzy hbase f hA.symm)))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
noncomputable def dbH
    (v8 : aR5.{u, 0} G.wC G.oZ)
    {Y : ∀ s, G.Horizontal (R.curve s)}
    (E : ahK G R.curve (nU τ₁ τ₂) Y) :
    cbg G R.curve (nU τ₁ τ₂) where
  field := Y
  extension := E
  bCX :=
    Classical.choice (vBs R v8 E)
theorem vBD
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V)
    (lvi : luv V D) : ct7 V D = 0 := by
  obtain ⟨Q, aaL, hE, hleft, hright, hres⟩ := lvi
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  have hpair : ct7 V D =
      ∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
        aIn R Q.extension Q.extension s := by
    rcases Q with ⟨Y, E, ED⟩
    dsimp only at aaL hE ⊢
    cases aaL
    cases hE
    exact intervalIntegral.integral_congr_Ioo_of_le hab.le
      (fun s _ => euh R V D s)
  have hG := fh3 R Q Q.extension jo j5
  have ihZ : (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
      bAC G R Q s (Q.field s)) = 0 := by
    rw [← intervalIntegral.integral_zero (μ := volume) (a := Real.sqrt τ₁) (b := Real.sqrt τ₂)]
    exact intervalIntegral.integral_congr_Ioo_of_le hab.le
      (fun s hs => hres s (Ioo_subset_Icc_self hs) _)
  rw [hpair, hG, ihZ]
  simp only [cA2, hleft, hright, map_zero, sub_self]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem vBF (V : aoo G p R)
    (D : a0L V) (hmin : ajV p)
    (hfix : b1C V) (hid : jE0 V D) :
    fP5 V D = 0 := by
  have h := vzv V hmin hfix hid
  simpa only [vBy V hfix, zero_add] using h
theorem vBG
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V)
    (hmin : ajV p) (hfix : b1C V) :
    fP5 V D = 0 :=
  vBF V D hmin hfix
    (jFC v8 j5 V D)
theorem vBH (V : aoo G p R)
    (D : a0L V) (hmin : ajV p)
    (hfix : b1C V) (hid : iiq V D) :
    0 ≤ ct7 V D := by
  obtain ⟨⟨d₁, hd₁, _⟩, ⟨d₂, hd₂, heq⟩⟩ := hid
  have h := M08.lvm
    (oYp V hmin hfix) hd₁.continuousAt hd₂
  rwa [heq, fQm V D hfix, zero_add] at h
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p)
theorem oZZ
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (Y₀ P₀ : G.Horizontal (R.curve (Real.sqrt τ₁))) :
    ∃ Q : cbg G R.curve (nU τ₁ τ₂),
      Q.field (Real.sqrt τ₁) = Y₀ ∧ bjg Q (Real.sqrt τ₁) = P₀ ∧
      (∀ s ∈ nU τ₁ τ₂,
        ∀ Z : G.Horizontal (R.curve s), bAC G R Q s Z = 0) ∧
      ∀ Q' : cbg G R.curve (nU τ₁ τ₂),
        Q'.field (Real.sqrt τ₁) = Y₀ → bjg Q' (Real.sqrt τ₁) = P₀ →
        (∀ s ∈ nU τ₁ τ₂,
          ∀ Z : G.Horizontal (R.curve s), bAC G R Q' s Z = 0) →
        ∀ s ∈ nU τ₁ τ₂, Q'.field s = Q.field s := by
  obtain ⟨z, hz, hz₀⟩ := vDm R jo j5 (Y₀, P₀)
  obtain ⟨Q, aaL, hderiv, hres⟩ := hz.vDn
  have ha : Real.sqrt τ₁ ∈ nU τ₁ τ₂ :=
    ⟨le_rfl, Real.sqrt_le_sqrt p.ad4.le⟩
  have hY₀ : Q.field (Real.sqrt τ₁) = Y₀ := by
    rw [aaL]
    exact congrArg Prod.fst hz₀
  have hP₀ : bjg Q (Real.sqrt τ₁) = P₀ :=
    (hderiv _ ha).trans (congrArg Prod.snd hz₀)
  refine ⟨Q, hY₀, hP₀, hres, ?_⟩
  intro Q' hY' hP' fDW s hs
  have heq := vDo R jo j5
    (jFJ Q' fDW) (jFJ Q hres)
    (Prod.ext (hY'.trans hY₀.symm) (hP'.trans hP₀.symm)) s hs
  exact congrArg Prod.fst heq
theorem vzp
    (jo : kD.{0}) (j5 : aaM.{u} n) :
    oYl G := by
  intro T τ₁ τ₂ x y p R W E₀ atM
  obtain ⟨Q, hzero, hW, hres, _⟩ := oZZ R jo j5 0 W
  exact ⟨Q, hzero, hW, hres⟩
theorem vzq
    (jo : kD.{0}) (j5 : aaM.{u} n) :
    oYm G := by
  intro T τ₁ τ₂ x y p R W E₀ atM
  exact oZZ R jo j5 0 W
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
theorem vDu (R : agU G p)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {f g : ∀ s, G.Horizontal (R.curve s) × G.Horizontal (R.curve s)}
    (hf : bC1 R (Real.sqrt a) (Real.sqrt b) f)
    (hg : bC1 R (Real.sqrt a) (Real.sqrt b) g)
    {c : ℝ} (hc : c ∈ nU a b) (oC : f c = g c) :
    ∀ s ∈ nU a b, f s = g s := by
  let C := nU a b
  let P := fun s t : ℝ => f s = g s → f t = g t
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO
  have hlocal : ∀ t ∈ C, ∀ᶠ s in 𝓝[C] t, P t s ∧ P s t := by
    intro t ht
    obtain ⟨j, N, β, hN, htN, hβ, hrec, lB⟩ := gz3 R ht
    obtain ⟨l, r, hal, hlr, hrb, hlt, htr, cZx, iJ⟩ :=
      M08.eue hf.ordered ht.1 le_rfl ht.2 hN
        (fun s hs => (le_antisymm hs.2 hs.1) ▸ htN)
    have hsub : Icc l r ⊆ C ∩ N :=
      fun _ hs => ⟨Icc_subset_Icc hal hrb hs, cZx hs⟩
    let W := Classical.choice (cmy j v8)
    have huniq {t₀ : ℝ} (ht₀ : t₀ ∈ Icc l r) (hfg : f t₀ = g t₀) :
        ∀ s ∈ Icc l r, f s = g s :=
      lvQ j v8 hscalar W jo (β t).2
        (hβ.mono hsub) (fun s hs => hrec s (hsub hs)) (fun s hs => lB s (hsub hs))
        (hf.restrict hal hlr hrb) (hg.restrict hal hlr hrb) ht₀ hfg
    filter_upwards [iJ t ⟨le_rfl, le_rfl⟩] with s hs
    exact ⟨fun h => huniq ⟨hlt, htr⟩ h s hs, fun h => huniq hs h t ⟨hlt, htr⟩⟩
  intro s hs
  have a85 := isPreconnected_Icc.induction₂' P hlocal
    (fun _ _ _ _ _ _ hst htu => htu ∘ hst) hc hs
  exact a85 oC
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p} (V : aoo G p R)
  (b : G.jN.index)
  (v8 : aR5.{u, 0} G.wC G.oZ)
  (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
  (x₀ : G.jN.wA b) {N P : Set ℝ} (hN : IsOpen N) (hP : IsOpen P)
  {β : ℝ × ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b}
  (hβ : Qo ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β
    ((nU τ₁ τ₂ ∩ N) ×ˢ P))
  (hrec : ∀ r ∈ nU τ₁ τ₂ ∩ N, ∀ u ∈ P,
    (G.jN.cylinder b).tol9 (β (r, u)) = V.wJ r u)
  (lB : ∀ r ∈ nU τ₁ τ₂ ∩ N, ∀ u ∈ P,
    (β (r, u)).1.val = T - r ^ 2)
private theorem vCv {q r : G.Point} (h : q = r)
    {a z : G.Horizontal q} {a' z' : G.Horizontal r} (ha : HEq a a') (hz : HEq z z') :
    G.e9.q8.inner q a z = G.e9.q8.inner r a' z' := by
  cases h
  cases ha
  cases hz
  rfl
include v8 hN hP hβ hrec lB
theorem vCw {s u : ℝ}
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) (hsN : s ∈ N) (hu : u ∈ P) :
    M08.dCt (M08.ac9 W.flow T x₀)
      (M08.ay9 W.flow T x₀) (fun z => (β z).2.val) (s, u) =
      aME V (s, u) := by
  have hsC : s ∈ nU τ₁ τ₂ ∩ N := ⟨Ioo_subset_Icc_self hs, hsN⟩
  have dSb : nU τ₁ τ₂ ∩ N ∈ 𝓝 s :=
    inter_mem (Icc_mem_nhds hs.1 hs.2) (hN.mem_nhds hsN)
  have hq := gzT b hβ
  have hqd := (hq.contDiffAt (prod_mem_nhds dSb (hP.mem_nhds hu))).differentiableAt
    (by simp)
  have hA : M08.aue (fun z => (β z).2.val) (s, u) =
      derivWithin (fun r => (β (r, u)).2.val) (nU τ₁ τ₂ ∩ N) s := by
    rw [derivWithin_of_mem_nhds dSb]
    exact (M08.bkj _ hqd).deriv.symm
  have hv := oYI V b hN hβ hrec hsC hu
  have hm := vCv (hrec s hsC u hu) hv.symm hv.symm
  unfold M08.dCt
  dsimp only [Prod.fst, Prod.snd]
  rw [hA, eua b W T x₀ (β (s, u)).2 s (β (s, u)).1
    (lB s hsC u hu).symm,
    vBJ b W v8 T x₀ (β (s, u)).2 s (β (s, u)).1
      (lB s hsC u hu).symm, hm, hrec s hsC u hu]
  unfold aME
  ring
theorem vCx (D : a0L V)
    (hzero : (0 : ℝ) ∈ P) (aFO : P ⊆ V.afZ)
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) (hsN : s ∈ N) :
    M08.dSc (M08.ac9 W.flow T x₀)
      (M08.aEa W.flow T x₀ (nU τ₁ τ₂ ∩ N))
      (fun z => (β z).2.val) (s, 0) = bC0 V D s := by
  let Ω := (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) ∩ N) ×ˢ P
  let q := fun z : ℝ × ℝ => (β z).2.val
  have hΩ : IsOpen Ω := (isOpen_Ioo.inter hN).prod hP
  have hq : Qm ℝ ∞ q Ω := (gzT b hβ).mono
    (fun _ hz => ⟨⟨Ioo_subset_Icc_self hz.1.1, hz.1.2⟩, hz.2⟩)
  have hp : (s, (0 : ℝ)) ∈ Ω := ⟨⟨hs, hsN⟩, hzero⟩
  have hqd := (hq.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have dSb : nU τ₁ τ₂ ∩ N ∈ 𝓝 s :=
    inter_mem (Icc_mem_nhds hs.1 hs.2) (hN.mem_nhds hsN)
  have hA : M08.aue q (s, 0) =
      derivWithin (fun r => q (r, 0)) (nU τ₁ τ₂ ∩ N) s := by
    rw [derivWithin_of_mem_nhds dSb]
    exact (M08.bkj q hqd).deriv.symm
  have hZ := oZG hΩ q hq hp
    (M08.aEa W.flow T x₀ (nU τ₁ τ₂ ∩ N))
  change M08.ac9 W.flow T x₀ (s, q (s, 0))
    (M08.aue q (s, 0))
    (M08.a71
      (M08.aEa W.flow T x₀ (nU τ₁ τ₂ ∩ N)) q
      (M08.apJ q) (s, 0)) = _
  rw [hA, hZ]
  exact (oYH V D b v8 W x₀ hN hP hzero aFO
    hβ hrec lB ⟨Ioo_subset_Icc_self hs, hsN⟩).symm
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace Poincare.bY.ad8
open PoincareMT Poincare.VectorBundle
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
lemma wzp
    (hC : ai0.{u}) (F : bY n M J) (T₀ : ℝ)
    {t : ℝ} (ht : t ∈ interior J) (hτ : t - T₀ ≠ 0)
    (q : bXA n M) {φ : ℝ × M → ℝ} {ψ : ℝ → ℝ}
    (hφ : Qj ℝ (fun s => φ (s, q.1.val.1)) t)
    (hψ : Qj ℝ ψ t) :
    Qj ℝ (fun s => dDF F T₀ φ ψ s q) t := by
  let x := q.1.val.1
  let e := bmX.vector q.1
  let U := fun a b => q.2 (Sum.inl (a, b))
  let W := fun a => q.2 (Sum.inr a)
  have hg (a b : Fin n) : Qj ℝ
      (fun s => (F.metric s).inner x (e a) (e b)) t :=
    ((F.equation t (interior_subset ht) x (e a) (e b)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)).differentiableAt
  have hi (a b c d : Fin n) : Qj ℝ
      (fun s => bq7 (F.metric s) x ![e a, e b, e c, e d]) t :=
    (((hg a c).mul (hg b d)).sub ((hg a d).mul (hg b c))).div_const 2
  have hm := DifferentiableAt.fun_sum (u := Finset.univ) fun a _ =>
    DifferentiableAt.fun_sum (u := Finset.univ) fun b _ =>
      ((plZ hC F T₀ ht hτ x (e a) (e b)).mul_const (W a)).mul_const (W b)
  have hp := DifferentiableAt.fun_sum (u := Finset.univ) fun a _ =>
    DifferentiableAt.fun_sum (u := Finset.univ) fun b _ =>
      DifferentiableAt.fun_sum (u := Finset.univ) fun c _ =>
        (((gD6 hC F ht x (e a) (e b) (e c)).differentiableAt.mul_const
          (U a b)).mul_const (W c))
  have hr := DifferentiableAt.fun_sum (u := Finset.univ) fun a _ =>
    DifferentiableAt.fun_sum (u := Finset.univ) fun b _ =>
      DifferentiableAt.fun_sum (u := Finset.univ) fun c _ =>
        DifferentiableAt.fun_sum (u := Finset.univ) fun d _ =>
          ((((hC.bSP n M J F t (interior_subset ht) x
            (e a) (e b) (e c) (e d)).hasDerivAt
              (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.mul_const (U a b)).mul_const (U c d))
  have hgs := DifferentiableAt.fun_sum (u := Finset.univ) fun a _ =>
    DifferentiableAt.fun_sum (u := Finset.univ) fun b _ =>
      ((hg a b).mul_const (W a)).mul_const (W b)
  have his := DifferentiableAt.fun_sum (u := Finset.univ) fun a _ =>
    DifferentiableAt.fun_sum (u := Finset.univ) fun b _ =>
      DifferentiableAt.fun_sum (u := Finset.univ) fun c _ =>
        DifferentiableAt.fun_sum (u := Finset.univ) fun d _ =>
          ((hi a b c d).mul_const (U a b)).mul_const (U c d)
  exact ((((hm.add (hp.const_mul 2)).add hr).add (hφ.mul hgs)).add (hψ.mul his))
end Poincare.bY.ad8
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology RealInnerProductSpace
open Filter NormedSpace
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qk M] [T2Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem y6K
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qc (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b hb hmax))
    (f : M → ℝ) (O : Set M) (hO : IsOpen O) (hqO : A.gamma Z b ∈ O)
    (hf : Qo (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f O)
    (hvalue : f (A.gamma Z b) = A.action Z b / (2 * Real.sqrt b))
    (jG : ∀ᶠ q in 𝓝 (A.gamma Z b), f q ≤ aat F T p q b)
    (cAc : (F.connection (T - b)).laplacian f (A.gamma Z b) =
      (n : ℝ) / (2 * b) - (F.connection (T - b)).aF (A.gamma Z b) -
        bwq F T (A.gamma Z)
          (cvH F T (A.gamma Z)) b / (2 * b * Real.sqrt b)) :
    ∀ v w : Qc (𝓡 n) (A.gamma Z b),
      (F.connection (T - b)).e4 (A.gamma Z b) v w +
        (F.connection (T - b)).k8 f (A.gamma Z b) v w =
          (F.metric (T - b)).inner (A.gamma Z b) v w / (2 * b) := by
  classical
  let c := Real.sqrt b
  let q := A.gamma Z b
  let g := F.metric (T - b)
  let D := F.connection (T - b)
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hc2 : c ^ 2 = b := Real.sq_sqrt hb.le
  have dPc : c ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
    ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans hc,
      Real.sqrt_lt_sqrt hb.le hmax⟩
  have j6 : A.wJ Z c = q :=
    (A.azL Z c ⟨hc.le, dPc.2⟩).trans (congrArg (A.gamma Z) hc2)
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let R := dCn g D.v9 (jo.acO n M g D).2.1 q
  have hR (v w : Qc (𝓡 n) q) : R v w = D.e4 q v w :=
    d82 g D.v9 (jo.acO n M g D).2.1 q v w
  obtain ⟨H, hH⟩ := mly F T iE aaJ ko
    q c dPc f O hO hqO hf
  rw [hc2] at hH
  have hunit (u : Qc (𝓡 n) q) (hu : g.inner q u u = 1) :
      R u u + H u u = 1 / (2 * b) := by
    obtain ⟨e, i, hei, he⟩ := y59 g q u hu
    have he' : ∀ j k, (F.metric (T - c ^ 2)).inner (A.wJ Z c) (e j) (e k) =
        if j = k then 1 else 0 := by
      rw [hc2, j6]
      exact he
    obtain ⟨U, P, hU, _, hKU, htime, hα, hPe, hP, hpair⟩ :=
      y6a aaJ ko A Z b hb hmax e he'
    have hi := y45 jo hL aaJ ko A Z b hb hmax
      hmin f O hO hqO hf hvalue jG cAc P U hU hKU htime hα hP hpair i
    rw [hPe i, hei] at hi
    rw [hR, ← hH]
    exact hi
  have hdiag (v : Qc (𝓡 n) q) : R v v + H v v = g.inner q v v / (2 * b) := by
    by_cases hv : v = 0
    · subst v
      simp
    let u := normalize v
    have hu : g.inner q u u = 1 := by
      change ⟪u, u⟫ = (1 : ℝ)
      rw [real_inner_self_eq_norm_sq, norm_normalize hv]
      norm_num
    have ck2 : ‖v‖ • u = v := norm_smul_normalize v
    have y8f : g.inner q v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    calc
      R v v + H v v = R (‖v‖ • u) (‖v‖ • u) + H (‖v‖ • u) (‖v‖ • u) := by rw [ck2]
      _ = ‖v‖ ^ 2 * (R u u + H u u) := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      _ = g.inner q v v / (2 * b) := by rw [hunit u hu, y8f]; ring
  have y8g (v w : Qc (𝓡 n) q) : R v w = R w v := by
    rw [hR, hR]
    exact ((jo.acO n M g D).2.2.2.1 q v w 0 0).2.2.2
  have iFF (v w : Qc (𝓡 n) q) : H v w = H w v := by
    rw [← hH, ← hH]
    have h := y8h F T iE aaJ ko q c dPc
      f O hO hqO hf v w
    rwa [hc2] at h
  intro v w
  change D.e4 q v w + D.k8 f q v w = g.inner q v w / (2 * b)
  rw [← hR, hH]
  have hv := hdiag v
  have hw := hdiag w
  have hvw := hdiag (v + w)
  simp only [map_add, add_apply, y8g w v, iFF w v, g.symm q w v] at hvw
  field_simp [hb.ne'] at hv hw hvw ⊢
  nlinarith
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qk M] [T2Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem y8k
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qc (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b hb hmax)) :
    ∃ B : cKD F T p (A.gamma Z b) b,
      iFe F T p (A.gamma Z b) b B = 0 := by
  let c := Real.sqrt b
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  obtain ⟨U, P, hU, _, hKU, htime, hα, hP, hpair⟩ :=
    mkH aaJ ko A Z b hb hmax
  obtain ⟨f, Ω, N, hΩ, _, h0N, hNΩ, hf, hbase, cP4, aKL, hbij⟩ :=
    y75 F T c hc (A.wJ Z) P U hU hKU hα
      (fun i ↦ (hP i).smooth) (hpair c (hKU ⟨hc.le, le_rfl⟩))
  have ahG : ∀ s ∈ Set.Icc 0 c, ((0 : Fin n → ℝ), s) ∈ Ω :=
    fun _ hs ↦ hNΩ ⟨h0N, hs⟩
  have nT : ∀ x, f (x, 0) = p := fun x ↦ (cP4 x).trans (A.bFX Z)
  obtain ⟨B, e, hze, _, _, _, _, y8l⟩ := y77
    jo hL aaJ ko A Z b hb hmax hmin f Ω hΩ hf ahG hbase nT hbij
  have hpull : (fun z : (Fin n → ℝ) × ℝ ↦ B.representative (f (z.1, Real.sqrt z.2), z.2))
      =ᶠ[𝓝 (0, b)] (fun z ↦ ag4 F T 0 z.2 (fun t ↦ f (z.1, Real.sqrt t)) /
        (2 * Real.sqrt z.2)) := by
    filter_upwards [e.open_source.mem_nhds hze] with z hz
    exact y8l z hz
  obtain ⟨hdf, _, hd⟩ := y8m jo hL aaJ ko
    A Z b hb hmax f Ω hΩ hf ahG hbase nT B.representative
      B.eQ7 hpull hbij.2
  let O : Set M := {q | (q, b) ∈ B.neighborhood}
  have hO : IsOpen O := B.a5x.preimage (continuous_id.prodMk continuous_const)
  have hΔ := y7Q jo hL aaJ ko A Z b hb hmax hmin
    P U hU hKU htime hα hP hpair f Ω hΩ hf ahG hbase nT aKL
      B.representative O hO B.aCc B.eQ8 hdf hpull
  have hvalue : B.representative (A.gamma Z b, b) = A.action Z b / (2 * Real.sqrt b) :=
    B.touches.trans ((iFq hL A Z b hb hmax).mpr hmin)
  have hK := qfm jo aaJ ko A Z b hb hmax
  refine ⟨B, ?_⟩
  unfold iFe
  rw [hd, hΔ, hK, hvalue]
  field_simp [hb.ne', hc.ne'] <;> ring
theorem y8n
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (q : M)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    ∃ B : cKD F T p q b, iFe F T p q b B = 0 := by
  obtain ⟨Z, j6, hmin⟩ := gMI
    jo hL aaJ ko A b hb hmax q
  rw [← j6]
  exact y8k jo hL aaJ ko
    A Z b hb hmax hmin
theorem y4F
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (q : M)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : cKD F T p q b, iFe F T p q b B ≤ ε := by
  obtain ⟨B, hB⟩ := y8n jo hL aaJ ko A q b hb hmax
  exact ⟨B, hB.le.trans hε.le⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qk M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "Q" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y6o
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qc (𝓡 n) p)
    (c b : ℝ) (hc : 0 < c) (hcb : c < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b (hc.trans hcb) hmax)) :
    Function.Bijective (A.aGm Z c) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qc (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ Q (Qc (𝓡 n) : M → Type _) p
  letI : FiniteDimensional ℝ (Qc (𝓡 n) (A.gamma Z c)) :=
    VectorBundle.finiteDimensional ℝ Q (Qc (𝓡 n) : M → Type _) (A.gamma Z c)
  have aNB (W : Qc (𝓡 n) p) (hW : A.aGm Z c W = 0) : W = 0 := by
    obtain ⟨D⟩ := y6t A Z W c b hc hcb hmax
    let q := A.wJ Z (Real.sqrt c)
    let a := cct A Z W c
    let ξ : ℝ → Q := fun r ↦ (eXC A Z W q (Real.sqrt c, r)).2
    let G : Q → Q →L[ℝ] Q →L[ℝ] ℝ := fun y ↦ aqy F T q (Real.sqrt c, y)
    have hs : Real.sqrt c ∈ abF 0 b := by
      simpa only [abF, Real.sqrt_zero] using
        (show Real.sqrt c ∈ Set.Icc 0 (Real.sqrt b) from
          ⟨Real.sqrt_nonneg c, Real.sqrt_le_sqrt hcb.le⟩)
    have hP := y6u A Z W b (hc.trans hcb) hmax
      (Real.sqrt c) hs q (mem_chart_source Q q)
    have ha : Qi ℝ ∞ a 0 := D.av5
    have hξ : Qi ℝ ∞ ξ 0 := hP.snd
    have ha0 : deriv a 0 = 0 := y6v A Z W c hc (hcb.trans hmax) hW
    have jU : a 0 = (chartAt Q q) q := by
      simp only [a, cct, zero_smul, add_zero, q]
    have htarget : a 0 ∈ (chartAt Q q).target := by
      rw [jU]
      exact (chartAt Q q).map_source (mem_chart_source Q q)
    have htime : Real.sqrt c ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
      ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le (Real.sqrt_nonneg c),
        Real.sqrt_lt_sqrt hc.le (hcb.trans hmax)⟩
    have hG : Qi ℝ ∞ G (a 0) :=
      ((bGy F T iE aaJ ko q).contDiffAt
        ((isOpen_Ioo.prod (chartAt Q q).open_target).mem_nhds ⟨htime, htarget⟩)).comp
          (a 0) (contDiffAt_const.prodMk contDiffAt_id)
    have hS := D.fQy jo aaJ ko hc hcb hmax (a 0) D.aCc
    have hR : Qi ℝ ∞ D.iFp 0 :=
      ((hG.comp 0 ha).clm_apply hξ).add ((hS.fderiv_right (m := ∞) (by simp)).comp 0 ha)
    have hident := D.lwn jo hL aaJ ko hc hcb hmax
    have hR0 := lwz D.cost a D.iFp
      (D.lww jo aaJ ko hc hcb hmax)
      (D.lwx jo aaJ ko hc hcb hmax hmin)
      ha ha0 (hR.differentiableAt (by simp)) (hident.mono (fun _ h ↦ h.1))
      (hident.mono (fun _ h ↦ h.2))
    have hξ0 : deriv ξ 0 = 0 := lwA a ξ G D.cmC ha hξ hG hS
      (fun v hv ↦ bUs F T q (Real.sqrt c, a 0) htarget v hv) ha0 hR0
    have hzero : deriv (fun r ↦ eXC A Z W q (Real.sqrt c, r)) 0 = 0 := by
      have hd := (ha.differentiableAt (by simp)).hasDerivAt.prodMk
        (hξ.differentiableAt (by simp)).hasDerivAt
      rw [ha0, hξ0] at hd
      exact hd.deriv
    exact y5F jo aaJ ko A Z W b
      (hc.trans hcb) hmax (Real.sqrt c) hs q (mem_chart_source Q q) hzero
  have hinj : Function.Injective (A.aGm Z c) := by
    intro U V hUV
    apply sub_eq_zero.mp
    apply aNB
    rw [map_sub, hUV, sub_self]
  have hdim : Module.finrank ℝ (Qc (𝓡 n) p) =
      Module.finrank ℝ (Qc (𝓡 n) (A.gamma Z c)) := by
    rw [VectorBundle.finrank_eq ℝ Q (TangentSpace (𝓡 n) : M → Type _) p,
      VectorBundle.finrank_eq ℝ Q (TangentSpace (𝓡 n) : M → Type _) (A.gamma Z c)]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oz
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
  [Qq M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M]
theorem y92 (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ) :
    ∃ q : M, (∀ y : M, aat K.flow 0 p q τ ≤ aat K.flow 0 p y τ) ∧
      aat K.flow 0 p q τ ≤ 1 := by
  obtain ⟨q, hq⟩ := K.y93 p hτ
  exact ⟨q, fun y ↦ hq.trans_le (K.ees p y τ),
    hq.trans_le (K.y94 p hτ)⟩
end PoincareMT.oz
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qk M] [T3Space M] [SecondCountableTopology M]
theorem y6g {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hL : an6 F T iE) (p : M) (A : apa F T iE p) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    ∃ G : OpenPartialHomeomorph (TangentSpace (𝓡 n) p × ℝ) (M × ℝ),
      G.source = A.ahS ∧
      (∀ z, G z = (A.gamma z.1 z.2, z.2)) ∧
      ContMDiffOn ((𝓘(ℝ, TangentSpace (𝓡 n) p)).prod (𝓘(ℝ, ℝ)))
        ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞ G G.source ∧
      ContMDiffOn ((𝓡 n).prod (𝓘(ℝ, ℝ)))
        ((𝓘(ℝ, TangentSpace (𝓡 n) p)).prod (𝓘(ℝ, ℝ))) ∞ G.symm G.target ∧
      G.target ⊆ Set.univ ×ˢ Set.Ioo 0 iE ∧
      ∀ z ∈ G.target, (G.symm z).2 = z.2 := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let E := TangentSpace (𝓡 n) p
  let Φ : E × ℝ → M × ℝ := fun z ↦ (A.gamma z.1 z.2, z.2)
  let R := A.ahS
  have hR : IsOpen R := qfn F jo T iE
    aaJ ko acn hL p A
  have hRt : R ⊆ Set.univ ×ˢ Set.Ioo 0 iE := by
    rintro z ⟨⟨ht, hm, _⟩, _⟩
    exact ⟨Set.mem_univ _, ht, hm⟩
  have hinj : Set.InjOn Φ R := by
    rintro ⟨Z, τ⟩ hz ⟨W, σ⟩ hw heq
    have ht : τ = σ := congrArg Prod.snd heq
    subst σ
    obtain ⟨hτ, hm, hmin, huniq⟩ := hz.1
    obtain ⟨_, _, eXE, _⟩ := hw.1
    have j6 : A.gamma W τ = A.gamma Z τ := (congrArg Prod.fst heq).symm
    have aak := huniq (A.path W τ hτ hm)
      ((congrFun (A.aFA W τ hτ hm) 0).trans (A.bfQ W))
      ((congrFun (A.aFA W τ hτ hm) τ).trans j6) eXE
    rw [A.aFA] at aak
    exact Prod.ext (j2W A W Z τ hτ hm aak).symm rfl
  have hlocal : IsLocalHomeomorphOn Φ R := IsLocalHomeomorphOn.mk Φ R (by
    intro z hz
    obtain ⟨e, hze, _, he, _⟩ := mk6 A z
      (hRt hz).2.1 (hRt hz).2.2 hz.2
    exact ⟨e, hze, he.symm⟩)
  have hopen : IsOpenMap (R.restrict Φ) := by
    apply IsOpenMap.of_nhds_le
    intro z
    have hsub := hR.isOpenEmbedding_subtypeVal.map_nhds_eq z
    have hmap : Filter.map (R.restrict Φ) (𝓝 z) = 𝓝 (Φ z) := by
      rw [show R.restrict Φ = Φ ∘ Subtype.val from rfl, ← Filter.map_map, hsub]
      exact hlocal.map_nhds_eq z.property
    exact hmap.ge
  let G := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hinj.toPartialEquiv Φ R) hlocal.continuousOn hopen hR
  have yI (z : E × ℝ) : G z = Φ z := rfl
  have hsource : G.source = R := rfl
  have hsmooth : ContMDiffOn ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ)))
      ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞ G G.source :=
    (A.bwt.prodMk contMDiffOn_snd).mono hRt
  have htime (z : M × ℝ) (hz : z ∈ G.target) : (G.symm z).2 = z.2 :=
    congrArg Prod.snd (G.right_inv hz)
  have htarget : G.target ⊆ Set.univ ×ˢ Set.Ioo 0 iE := by
    intro z hz
    have ht := (hRt (G.map_target hz)).2
    rw [htime z hz] at ht
    exact ⟨Set.mem_univ _, ht⟩
  refine ⟨G, hsource, yI, hsmooth, ?_, htarget, htime⟩
  intro y hy
  have hx : G.symm y ∈ R := G.map_target hy
  obtain ⟨e, hxe, _, he, hinv, _⟩ := mk6 A (G.symm y)
    (hRt hx).2.1 (hRt hx).2.2 hx.2
  have hey : e (G.symm y) = y := (he hxe).trans (G.right_inv hy)
  have hye : y ∈ e.target := hey ▸ e.map_source hxe
  have iJ : ∀ᶠ w in 𝓝 y, G.symm w ∈ e.source :=
    (G.symm.continuousAt hy).preimage_mem_nhds (e.open_source.mem_nhds hxe)
  have hagree : (G.symm : M × ℝ → E × ℝ) =ᶠ[𝓝 y] e.symm := by
    filter_upwards [G.open_target.mem_nhds hy, e.open_target.mem_nhds hye, iJ] with w hw hew hsw
    have y6E : e (G.symm w) = w := (he hsw).trans (G.right_inv hw)
    exact (e.left_inv hsw).symm.trans (congrArg e.symm y6E)
  exact ((hinv.contMDiffAt (e.open_target.mem_nhds hye)).congr_of_eventuallyEq hagree).contMDiffWithinAt
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qk M] [T2Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p q : M} {b : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem y6z
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (r : aZQ F T iE p q b) :
    cic F T r.representative b q ≤
      (n : ℝ) / (2 * b) - (F.connection (T - b)).aF q -
        bwq F T r.path.curve r.bI3 b /
          (2 * b * Real.sqrt b) := by
  obtain ⟨Z, abf, _⟩ := gMK jo hL aaJ ko
    A b r.ai5 r.ad4 r.path r.fiH r.minimizing
  have j6 : A.gamma Z b = q := (abf ⟨r.ai5.le, le_rfl⟩).symm.trans r.fiI
  have aeG : Set.EqOn r.path.curve (A.path Z b r.ai5 r.ad4).curve
      (Set.Icc 0 b) := by
    rw [A.aFA]
    exact abf
  have hmin := (j26 r.path
    (A.path Z b r.ai5 r.ad4) aeG).mp r.minimizing
  let O : Set M := {x | (x, b) ∈ r.neighborhood}
  have hO : IsOpen O := r.a5x.preimage (continuous_id.prodMk continuous_const)
  have hqO : A.gamma Z b ∈ O := by rw [j6]; exact r.aCc
  have hvalue : r.representative (A.gamma Z b, b) = A.action Z b / (2 * Real.sqrt b) := by
    rw [j6]
    exact mkZ r A Z abf
  have nW : ∀ᶠ x in 𝓝 (A.gamma Z b),
      r.representative (x, b) ≤ aat F T p x b := by
    filter_upwards [hO.mem_nhds hqO] with x hx
    exact (r.cbo (x, b) hx).le
  have h := y6A jo hL aaJ ko
    A Z b r.ai5 r.ad4 hmin (fun x ↦ r.representative (x, b)) O hO hqO
    r.eQ8 hvalue nW
  rw [j6, ← mk5 jo ko r A Z abf] at h
  exact h
theorem y4E
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (r : aZQ F T iE p q b) :
    deriv (fun s ↦ r.representative (q, s)) b =
        (F.connection (T - b)).aF q - r.representative (q, b) / b +
          bwq F T r.path.curve r.bI3 b /
            (2 * b * Real.sqrt b) ∧
      aTL F T r.representative b q =
        r.representative (q, b) / b -
          bwq F T r.path.curve r.bI3 b /
            (b * Real.sqrt b) - (F.connection (T - b)).aF q ∧
      cic F T r.representative b q ≤
        (n : ℝ) / (2 * b) - (F.connection (T - b)).aF q -
          bwq F T r.path.curve r.bI3 b /
            (2 * b * Real.sqrt b) ∧
      deriv (fun s ↦ r.representative (q, s)) b +
          cic F T r.representative b q ≤
        ((n : ℝ) / 2 - r.representative (q, b)) / b ∧
      deriv (fun s ↦ r.representative (q, s)) b -
          cic F T r.representative b q +
          aTL F T r.representative b q -
          (F.connection (T - b)).aF q + (n : ℝ) / (2 * b) ≥ 0 ∧
      2 * cic F T r.representative b q -
          aTL F T r.representative b q +
          (F.connection (T - b)).aF q +
          (r.representative (q, b) - (n : ℝ)) / b ≤ 0 := by
  obtain ⟨hd, hG⟩ := y6B jo aaJ ko hL A r
  have hD := y6z jo hL aaJ ko A r
  obtain ⟨h₄, h₅, h₆⟩ := y6C r.ai5 hd hG hD
  exact ⟨hd, hG, hD, h₄, h₅, h₆⟩
end PoincareMT.xT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) {t : ℝ} (ht : t ∈ H.generalized.interval)
  (l7 : t ∉ F.lG)
include l7
theorem xlu {epsilon C : ℝ}
    (x : (H.generalized.slice t).carrier) (N : nJ (F.metric t))
    (hepsilon : N.epsilon = epsilon) (hconstant : N.aan ≤ C)
    (hx : H.history.forward t ht x ∈ N.core) :
    Nonempty (aRg (F := H.generalized) t x epsilon C) := by
  let f := jSN H t ht l7
  obtain ⟨N', he, hC, hD, lP, _⟩ := N.gFo f.symm
    (xlx H ht l7) (H.generalized.connection t)
  refine ⟨aRg.cap N' (he.trans hepsilon)
    (hC ▸ hconstant) hD ?_⟩
  rw [lP]
  exact ⟨f x, hx, f.symm_apply_apply x⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
section Isometry
variable {M X : Type u} [Qb M] [Qb X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qf (𝓡 3) ∞ M] [Qf (𝓡 3) ∞ X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
noncomputable def lVx
    (f : Diffeomorph (𝓡 3) (𝓡 3) M X ∞) (hf : ame g h f 1)
    {epsilon : ℝ} (N : amn h epsilon) :
    amn g epsilon := by
  have hi := gG7 f hf
  have bEK : bax g (f.symm ∘ N.forward) =
      bax h N.forward := by
    funext y v
    unfold bax
    rw [f.symm.mfderiv_comp (by simp)]
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, one_mul] using
      hi (N.forward y) (mfderiv (𝓡 3) (𝓡 3) N.forward y (v 0))
        (mfderiv (𝓡 3) (𝓡 3) N.forward y (v 1))
  refine {
    epsilon_pos := N.epsilon_pos
    basepoint := f.symm N.basepoint
    carrier := f.symm '' N.carrier
    arX := by rw [N.arX]; exact lVq f.symm _
    compact := N.compact.image f.symm.continuous
    model := N.model
    bSX := N.bSX
    ctt := N.ctt
    afY := N.afY
    aCP := N.aCP
    bPl := N.bPl
    forward := f.symm ∘ N.forward
    inverse := N.inverse ∘ f
    bPm := by rw [range_comp, N.bPm]
    az5 := f.symm.toHomeomorph.isOpenEmbedding.comp N.az5
    aa6 := f.symm.contMDiff.comp N.aa6
    yF := N.yF.comp f.contMDiff.contMDiffOn ?_
    tA := ?_
    z7 := ?_
    scale := N.scale
    iO := N.iO
    aj0 := by rw [bEK]; exact N.aj0
  }
  · rintro _ ⟨x, hx, rfl⟩
    change f (f.symm x) ∈ N.carrier
    rw [f.apply_symm_apply]
    exact hx
  · intro y
    simp only [Function.comp_apply, f.apply_symm_apply, N.tA y]
  · rintro _ ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, f.apply_symm_apply, N.z7 hx]
end Isometry
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) {t : ℝ} (ht : t ∈ H.generalized.interval)
  (l7 : t ∉ F.lG)
include l7
theorem xlw {epsilon C : ℝ}
    (x : (H.generalized.slice t).carrier) (N : amn (F.metric t) epsilon)
    (hx : H.history.forward t ht x ∈ N.carrier) :
    Nonempty (aRg (F := H.generalized) t x epsilon C) := by
  let f := jSN H t ht l7
  have hf : ame (H.generalized.metric t) (F.metric t) f 1 := by
    intro y v w
    change (F.metric t).inner (H.history.forward t ht y)
      (mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) y v)
      (mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) y w) = _
    rw [H.history.amg, one_mul]
  refine ⟨aRg.round (lVx f hf N) ?_⟩
  exact ⟨f x, hx, f.symm_apply_apply x⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.je
theorem lWa
    {M : Type u} {N : Type v} [Qb M] [Qb N]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qd (Qa ℝ (Fin 3)) N]
    [Qf (𝓡 3) ∞ M] [Qf (𝓡 3) ∞ N] [T2Space M]
    (phi : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞)
    {V : Set M} (hV : V ⊆ phi.source) (hcompact : Qn (closure V))
    {B : Set N} (hB : B ⊆ phi '' V) :
    B ⊆ phi.target ∧ phi.symm '' B ⊆ V ∧ Qn (closure (phi.symm '' B)) := by
  have yQ : phi.symm '' B ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hB hy
    change phi.toOpenPartialHomeomorph.symm (phi.toOpenPartialHomeomorph z) ∈ V
    rwa [phi.toOpenPartialHomeomorph.left_inv (hV hz)]
  refine ⟨?_, yQ, hcompact.of_isClosed_subset isClosed_closure (closure_mono yQ)⟩
  rintro y hy
  obtain ⟨z, hz, rfl⟩ := hB hy
  exact phi.map_source (hV hz)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem lWj
    {ι : Type*}
    {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, Qd E (M k)]
    [∀ k, Qf (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)]
    {X : Type v} [Qb X] [Qd E X]
    [Qf (𝓡 3) ∞ X] [T3Space X]
    (g : ∀ k, RiemannianMetric 3 (M k)) (h : RiemannianMetric 3 X)
    (hcomplete : mC h)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (hcover : (⋃ k, U k) = univ)
    (phi : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) X (M k) ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ι → PartialDiffeomorph (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i K, Qn K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ 0 ((g k).c7 (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ 0 (h.c7 (c i).symm)) atTop K)
    (x : X) {R : ℝ} (hR : 0 < R) :
    ∃ j, ∀ᶠ k in atTop, (g k).ball (phi k x) R ⊆ phi k '' U j := by
  let K : Set X := {z | h.edist x z ≤ ENNReal.ofReal (4 * R + 1)}
  have hK : Qn K :=
    h.aEl hcomplete x (4 * R + 1)
  have azZ := pFx
    g h U hU hmono hcover phi hsource c aJM nQ K hK
  have hclosed := lWk h hcomplete x (2 * R)
  obtain ⟨j, hj⟩ := hclosed.elim_directed_cover U hU
    (by rw [hcover]; exact subset_univ _) hmono.directed_le
  refine ⟨j, ?_⟩
  filter_upwards [azZ] with k hk
  have dqt : K ⊆ (phi k).source := by rw [hsource k]; exact hk.1
  have w7 := xpm
    h (g k) hcomplete (phi k).toOpenPartialHomeomorph
    ((phi k).contMDiffOn_toFun.of_le (by simp))
    ((phi k).contMDiffOn_invFun.of_le (by simp)) x
    (R := 4 * R + 1) (r := R) (C := 2)
    (by linarith) (by norm_num) (by linarith) dqt
    (fun z hz v => hk.2 z hz v)
  exact w7.trans (image_mono (subset_closure.trans hj))
end PoincareMT.je
end
section
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT.je
open adN
private def xrR {X : Type*} [Qb X] (E : ℕ → Set X) : Prop :=
  ∀ j, closure (E j) ⊆ E (j + 1)
private def Covers {X : Type*} (E : ℕ → Set X) : Prop := (⋃ j, E j) = univ
private theorem pGh
    {U : ℕ → Set (Qa ℝ (Fin 3))}
    {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop) :
    ∀ (i j : ℕ) (x : Piece U i) (y : Piece U j),
      Tendsto (fun k => dist (e k i x) (e k j y)) atTop (𝓝 (D i j (x, y))) := by
  intro i j x y
  exact (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
theorem xrS
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 3))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M k)]
    [∀ k, IsManifold (𝓡 3) ∞ (M k)]
    (g : ∀ k, RiemannianMetric 3 (M k))
    (adD : ∀ (k : ℕ) (x y : M k), edist x y = (g k).edist x y)
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : Piece U i × Piece U j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (L : ℕ → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e k i))
    (qO : ∀ i, ax4 (U i)
      (fun k => (g k).c7 (aeT U hU (e k i))))
    (aBS : ∀ i K, IsCompact K → K ⊆ U i →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v,
        a * ‖v‖ ^ 2 ≤
          (g k).c7 (aeT U hU (e k i)) x v v)
    {i₀ : ℕ} (p : Piece U i₀)
    (hcover : ∀ R : ℝ, 0 < R → ∃ s : Finset ℕ, ∃ K : ∀ i, Set (Piece U i),
      (∀ i ∈ s, IsCompact (K i)) ∧
        ∀ᶠ k in atTop, ball (e k i₀ p) R ⊆ ⋃ i ∈ s, e k i '' K i)
    (B : ℕ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (aHj : ∀ i, ContDiffOn ℝ ∞ (B i) (U i))
    (bfJ : ∀ i m K, IsCompact K → K ⊆ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        ((g k).c7 (aeT U hU (e k i))))
      (iteratedFDeriv ℝ m (B i)) atTop K) :
    letI : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, IsManifold (𝓡 3) ∞ (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
    letI : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
    let hpoint := pGh hD
    let O := a7W hpoint L he c hc jG hopen hconn
    ∃ hO : buN U hU O,
      ConnectedSpace (Quotient O.setoid) ∧
      letI : T2Space (Quotient O.setoid) :=
        O.ePa (eO9 hpoint L he c hc jG hopen hconn)
      letI := atE U hU O
      letI := aQU U hU O hO
      letI : LocallyCompactSpace (Quotient O.setoid) :=
        ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) _
      ∃ gQ : RiemannianMetric 3 (Quotient O.setoid), mC gQ ∧
        (∀ i (x : Piece U i) (v w : TangentSpace (𝓡 3) x),
          B i x v w = gQ.inner (O.include i x)
            (mfderiv (𝓡 3) (𝓡 3) (O.include i) x v)
            (mfderiv (𝓡 3) (𝓡 3) (O.include i) x w)) ∧
        ∃ E : ℕ → Set (Quotient O.setoid),
          (∀ j, IsOpen (E j)) ∧ (∀ j, IsConnected (E j)) ∧
          (∀ j, O.include i₀ p ∈ E j) ∧ (∀ j, IsCompact (closure (E j))) ∧
          xrR E ∧ Covers E ∧
        ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
        ∃ f : ∀ k, Quotient O.setoid → M (sigma k),
          (∀ k, Topology.IsOpenEmbedding (fun x : E k => f k x) ∧
            IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (f k) (E k) ∧
            f k (O.include i₀ p) = e (sigma k) i₀ p) ∧
          (∀ (i : ℕ) (K : Set (Piece U i)), IsCompact K → TendstoUniformlyOn
            (fun (k : ℕ) (x : Piece U i) =>
              dist (f k (O.include i x)) (e (sigma k) i x)) (fun _ => 0) atTop K) ∧
          (∀ (i m : ℕ) (K : Set (EuclideanSpace ℝ (Fin 3))),
            IsCompact K → K ⊆ U i → TendstoUniformlyOn
            (fun k => iteratedFDeriv ℝ m
              ((g (sigma k)).c7
                (aeT U hU (f k ∘ O.include i))))
            (iteratedFDeriv ℝ m (B i)) atTop K) ∧
          ∀ A : ℝ, 0 < A → ∃ j, ∀ᶠ k in atTop,
            ∀ x ∈ frontier (E j), ENNReal.ofReal A ≤
              (g (sigma k)).edist (f k (O.include i₀ p)) (f k x) := by
  classical
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, IsManifold (𝓡 3) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  let hp := pGh hD
  let O := a7W hp L he c hc jG hopen hconn
  have bfK (i : ℕ) :=
    aF4.ckD (hU i) (bfJ i 0)
  obtain ⟨hT2, aZC, hO, ayB, lV, hcoeff, d7⟩ :=
    pGd U hU hp L he c hc jG hopen hconn hsmooth g
      qO aBS B bfK aHj
  let : T2Space (Quotient O.setoid) := hT2
  let : SecondCountableTopology (Quotient O.setoid) := aZC
  let := atE U hU O
  let := aQU U hU O hO
  let : LocallyCompactSpace (Quotient O.setoid) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) _
  have aNA := fun i j => ePb
    U hU hp L he c hc jG hopen hconn hsmooth g qO aBS i j
  obtain ⟨hconnected, E, hE, hEc, hEp, hEK, ctF, a1g, sigma, oO,
      f, hf, akM, a0E, alQ⟩ :=
    ivm U hU hD L he c hc jG
      hopen hconn hsmooth aNA p hcover
  let : ConnectedSpace (Quotient O.setoid) := hconnected
  have a4k : Monotone E := monotone_nat_of_le_succ fun j =>
    subset_closure.trans (ctF j)
  have c0W := llM U hU O hO
    hE a4k a1g f (fun k => (hf k).2.1)
    L (fun k => he (sigma k)) c hc (fun k => jG (sigma k))
    (fun k => hopen (sigma k)) (fun k => hconn (sigma k))
    (fun k => hsmooth (sigma k)) akM a0E (fun k => g (sigma k)) B aHj
    (fun i m K hK hKU V hV => oO.tendsto_atTop.eventually (bfJ i m K hK hKU V hV))
  have lnL : ∀ i K, IsCompact K → K ⊆ U i → TendstoUniformlyOn
      (fun k => (g (sigma k)).c7
        (aeT U hU (f k ∘ O.include i))) (B i) atTop K := by
    intro i K hK hKU
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → EuclideanSpace ℝ (Fin 3))).comp_tendstoUniformlyOn
          (c0W i 0 K hK hKU)
  have afR := xrT U hU O hO E hE a4k a1g f
    (fun k => (hf k).2.1) (fun k => g (sigma k)) ayB lV B
    (fun i => (aHj i).continuousOn) hcoeff lnL
  have pGi : ∀ A : ℝ, 0 < A → ∃ j, ∀ᶠ k in atTop,
      ∀ x ∈ frontier (E j), ENNReal.ofReal A ≤
        (g (sigma k)).edist (f k (O.include i₀ p)) (f k x) := by
    intro A hA
    obtain ⟨j, hj⟩ := alQ A hA
    refine ⟨j, hj.mono fun k hk x hx => ?_⟩
    rw [(hf k).2.2, ← adD (sigma k)]
    exact hk x hx
  let gQ := bof U hU O hO ayB lV
  have hcomplete : mC gQ := xrU
    gQ (fun k => g (sigma k)) E hE hEK ctF a4k a1g (O.include i₀ p) hEp
    f (fun k => (hf k).1) (fun k => (hf k).2.1) afR pGi
  exact ⟨hO, hconnected, gQ, hcomplete, d7,
    E, hE, hEc, hEp, hEK, ctF, a1g, sigma, oO, f, hf,
    akM, c0W, pGi⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
universe u
namespace PoincareMT.bfZ
theorem pnI
    {S : afB.{u}} (A : bfZ S)
    (P : btn.{u})
    {p : afC S.constants} {F : kW.{u}}
    {O : adG F} (hp : S.avL p)
    (old : apF p F O)
    {Q : cbO.{u} p} {N : bMu p Q}
    (controls : dcK p F O Q N)
    (hstart : wO p.i ≤ O.H)
    (j6 : O.H < wO (p.i + 1))
    (hdomain : F.vO = Ico 0 O.H) (L : aRq F O.H) :
    ∃ R : dFO L,
      ∃ reference : edA L R.history,
        ∃ H : zX R.history.generalized O.H (F.slice L.start).carrier,
          ∃ limit : bjx H,
            ∃ horn : btY H,
              H.reference = reference.reference ∧ H.r₀ = A.ch5 N.nO ∧
              H.epsilon = S.setup.epsilon ∧ H.constant = S.setup.C ∧
              H.awW = S.aiz.awW ∧
              H.chU = L.dFP ∧ horn.limit = limit ∧
              ∃ _bridge : aGO H limit horn
                  (A.gKz hp old controls hstart j6 hdomain L
                    (gKA H horn (F.parameters.delta O.H * F.parameters.r O.H))),
                ∃ branch : cKg
                    (A.gKz hp old controls hstart j6 hdomain L
                      (gKA H horn (F.parameters.delta O.H * F.parameters.r O.H))),
                  ∃ O' : adG branch.conclusion.extension.extended,
                    O.H < O'.H ∧ O'.H ≤ wO (p.i + 1) ∧
                    O.H ∈ branch.conclusion.extension.extended.lG ∧
                    Disjoint branch.conclusion.extension.extended.lG
                      (Ioo O.H O'.H) ∧
                    (O'.H < wO (p.i + 1) →
                      branch.conclusion.extension.extended.vO = Ico 0 O'.H ∧
                        ∃ next : aRq
                            branch.conclusion.extension.extended O'.H,
                          next.start = O.H) ∧
                    (branch.conclusion.extension.extended.vO = Ico 0 O'.H →
                      ∃ next : aRq
                          branch.conclusion.extension.extended O'.H,
                        next.start = O.H) ∧
                    HEq O'.anT p.setup.anT := by
  obtain ⟨R, reference, H, limit, horn, href, hr, he, hC, hA, avE, abE,
      bridge, ⟨branch⟩⟩ :=
    A.ys0 P hp old controls hstart j6 hdomain L
  obtain ⟨U, dcL, hbound, ahM, hfree, afW, abC⟩ :=
    branch.conclusion.yab j6
  have aPF : branch.conclusion.extension.extended.n5 =
      p.setup.n5 :=
    branch.conclusion.extension.alW.trans old.alW
  let O' : adG branch.conclusion.extension.extended :=
    { H := U
      bMv := O.bMv.trans dcL
      adn := ahM
      anT := aPF ▸ p.setup.anT }
  refine ⟨R, reference, H, limit, horn, href, hr, he, hC, hA, avE, abE,
    bridge, branch, O', dcL, hbound, branch.conclusion.eV4,
    hfree, ?_, abC, ?_⟩
  · intro hlt
    exact ⟨afW hlt, abC (afW hlt)⟩
  · exact eqRec_heq _ _
end PoincareMT.bfZ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal intervalIntegral
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
variable {F : uO.{u}} {G : boH F}
  {C : l5.{u}} {aMI : RiemannianMetric 3 C.carrier}
  {center : C.carrier} {origin T A h c mu theta : ℝ}
theorem cvd.pYw
    (Q : cvd G C aMI center origin T A h c mu theta)
    (hh : 0 < h) (hc : 0 < c) (lX : theta < 1)
    (w : (G.realization.oZ.interval
      (ap5 origin (h⁻¹ ^ 2) Q.cylinder.iO Q.interval)).Point ×
        Q.source) :
    c / (2 * h ^ 2) ≤ afA G.toacL.wC
      (ato G.realization Q.cylinder w) := by
  have ht : w.1.val ∈ Ioo origin Q.top := Q.dUQ ▸ w.1.property
  have hsq : 0 < h ^ 2 := sq_pos_of_pos hh
  have hs0 : 0 ≤ (w.1.val - origin) / h ^ 2 := div_nonneg (by linarith [ht.1]) hsq.le
  have hs1 : (w.1.val - origin) / h ^ 2 < 1 := by
    apply (div_lt_iff₀ hsq).mpr
    nlinarith [ht.2, Q.gIo]
  have hden : 0 < 2 * (1 - (w.1.val - origin) / h ^ 2) * h ^ 2 := by positivity
  apply (div_le_div_of_nonneg_left hc.le hden ?_).trans (Q.dBA w)
  nlinarith [mul_nonneg hs0 hsq.le]
theorem cvd.yiA
    [CompactSpace C.carrier]
    (Q : cvd G C aMI center origin T A h c mu theta)
    (j5 : aaM.{u} 3)
    (hmu : 0 < mu) (hA : 0 < A) (hh : 0 < h) (hc : 0 < c) (lX : theta < 1)
    {budget a tau foP : ℝ} (eVq : 0 ≤ budget) (ha : 0 < a)
    (kH : budget / Real.sqrt a < mu * A ^ 2 / 4)
    (htop : budget / Real.sqrt a < -(c / 2) * (Real.log (1 - theta) + Real.log 2))
    (bCO : foP < c / (2 * h ^ 2))
    {x y : G.toacL.Point} (p : zH G.toacL T 0 tau x y)
    (hscalar : afA G.toacL.wC (p.curve a) ≤ foP)
    (aed : (∫ t in 0..tau, Real.sqrt t * bwk p t) ≤ budget)
    {b : ℝ} (hb : b ∈ Ioc a tau)
    (w : (G.realization.oZ.interval
      (ap5 origin (h⁻¹ ^ 2) Q.cylinder.iO Q.interval)).Point ×
        Q.source)
    (hinner : w.2.val ∈ aMI.ball center (A * h / 2))
    (fnE : (w.1.val - origin) / h ^ 2 ≤ 1 / 2) :
    p.curve b ≠ ato G.realization Q.cylinder w := by
  intro heq
  have hout : p.curve a ∉ Set.range (ato G.realization Q.cylinder) := by
    rintro ⟨z, hz⟩
    have nW := Q.pYw hh hc lX z
    rw [hz] at nW
    exact (not_lt_of_ge (nW.trans hscalar)) bCO
  have oT : Q.top - origin ≤ h ^ 2 := by
    nlinarith [Q.gIo, sq_nonneg h]
  obtain ⟨r, hr, hentry⟩ := pMU G j5 Q.cylinder
    Q.afN aMI Q.dUQ hmu hA hh hc lX oT kH htop
    Q.exo Q.dBA center Q.source_eq p Q.jUM ha hb.1 hb.2 hout
      w heq hinner fnE
  have hroot : budget / Real.sqrt r ≤ budget / Real.sqrt a :=
    div_le_div_of_nonneg_left eVq (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hr.1)
  have aqO := pMV (ha.trans_le hr.1) hr.2.le hb.2
    (pMW p) (ixI j5 p)
    (ixJ j5 p (ha.trans_le hr.1) hr.2.le hb.2)
    (hroot.trans_lt hentry)
  exact (not_lt_of_ge aed) aqO
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Manifold
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.wI
theorem ecu
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (x : M) (r : ℝ) :
    g.ball x r ⊆ connectedComponent x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro y hy
  obtain ⟨gamma, hzero, hone, kN, _⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hy
  exact (isPreconnected_Icc.image gamma kN.continuousOn).subset_connectedComponent
    ⟨0, ⟨le_rfl, zero_le_one⟩, hzero⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, hone⟩
theorem l1K
    (S : afB.{u}) (F : kW.{u})
    (t : ℝ) (x : (F.slice t).carrier) {B r : ℝ}
    (hB : bcJ S ≤ B) (hr : 0 < r)
    (mo : ¬ auT F t x)
    (hcenter : (F.connection t).aF x ≤ r⁻¹ ^ 2)
    (ae8 : ∀ y ∈ (F.metric t).ball x (r / (8 * B)),
      r⁻¹ ^ 2 ≤ (F.connection t).aF y →
        ajR F t y F.parameters.epsilon S.setup.C) :
    ∀ y ∈ (F.metric t).ball x (r / (8 * B)),
      (F.connection t).aF y ≤ 2 * r⁻¹ ^ 2 := by
  apply l1J (F.metric t) (F.connection t)
    (nD.atH (F.connection t))
    ((exy S).trans_le hB) hr x hcenter
  intro y hy tW v hv
  have xO := ecu (F.metric t) x
    (r / (8 * B)) hy
  have fXF : ¬ auT F t y := by
    intro hpos
    apply mo
    intro z hz
    exact hpos z (by simpa only [connectedComponent_eq xO] using hz)
  have h := jUY S F t y
    (ae8 y hy tW) fXF
  exact ((F.connection t).itY y v hv).trans
    (h.2.1.trans (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg h.1.le _)))
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qq M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] {F : uO.{u}} {T : ℝ}
theorem xU2
    (H : zX F T M) (E : awo F T)
    {t : ℝ} (htT : t < T) (l7 : t ∉ H.chU)
    (x : (E.extended.slice t).carrier)
    (hscalar : H.r₀⁻¹ ^ 2 ≤ E.extended.scalar ⟨t, x⟩) :
    aRg t x H.epsilon H.constant := by
  have hext : t ∈ E.extended.interval :=
    (E.extended.aXf t).mp ⟨x⟩
  have ht : t ∈ F.interval := by
    rcases E.eVy hext with hold | yP
    · exact hold
    · exact (htT.ne (mem_singleton_iff.mp yP)).elim
  have ae8 : cIf F H.epsilon H.constant
      (H.r₀⁻¹ ^ 2) t := by
    intro y hy
    exact ⟨H.dpF t ht (Or.inr l7) y hy⟩
  exact (pQo E t ht H.epsilon H.constant
    (H.r₀⁻¹ ^ 2) ae8 x hscalar).some
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt
theorem wU0
    {g0 : k5} (F : anL g0)
    (e : ahQ g0.metric) (A : a4w)
    {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : t₀ ∈ Ico 0 F.base.lifetime) {N : ℕ}
    (htail : ∀ k ≥ N, ∀ t ∈ Icc 0 t₀, ∀ q : aZ,
      ∀ r ∈ Icc (17 / 5 : ℝ) (23 / 5),
        ah1 t
          (oP (F.metric t)
            (amH e (k + 1 : ℕ) ∘ e.coordinate))
          ⌊ε⁻¹⌋₊ (q, r) ≤ ε ^ 2 / 4) :
    Nonempty (lKD A F ε t₀) := by
  let R : ℝ := 1 + ε⁻¹ + (N : ℝ) + 9 / 2
  have hL : 0 < ε⁻¹ := inv_pos.mpr hε
  have hN0 := Nat.cast_nonneg (α := ℝ) N
  refine ⟨{
    epsilon_pos := hε
    fNC := ht₀
    fk6 := {x | ax0 e x ≤ R}
    compact := dT2 e R
    patches := ?_ }⟩
  intro x hx
  have abo : R < ax0 e x := lt_of_not_ge hx
  obtain ⟨z, _hz, jU, jD⟩ := fU4 e
    (by dsimp [R] at abo; linarith : 3 < ax0 e x)
  have aby : (N : ℝ) + 9 / 2 < z.2 - ε⁻¹ := by
    dsimp [R] at abo
    linarith
  have ju : ε⁻¹ < z.2 := by linarith
  rw [← jU]
  refine ⟨wU1 e hL ju z.1, ?_⟩
  have lZ := wU2 e F.metric (Icc 0 t₀)
    hε htail aby
  simp only [ev1, div_one, zero_add, one_mul]
  convert! lZ using 1
theorem prE (P : kD.{0})
    {g0 : k5} (E0 : aHV g0) (F : ao0 g0) :
    F.lifetime ≤ 1 := by
  let qH : FH 3 ≃L[ℝ] Qa ℝ (Fin (Module.finrank ℝ (FH 3))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let qA : FA 3 ≃L[ℝ] Qa ℝ (Fin (Module.finrank ℝ (FA 3))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let qS : FS 3 ≃L[ℝ] Qa ℝ (Fin (Module.finrank ℝ (FS 3))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact wU3 P E0 F g0.s9 qH qA qS
    (Classical.choice inferInstance)
theorem wNq (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : anL g0) (A : a4w)
    {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : t₀ ∈ Ico 0 F.base.lifetime) :
    Nonempty (lKD A F ε t₀) := by
  let e := g0.s9
  let qH : FH 3 ≃L[ℝ] Qa ℝ (Fin (Module.finrank ℝ (FH 3))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let qA : FA 3 ≃L[ℝ] Qa ℝ (Fin (Module.finrank ℝ (FA 3))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let qS : FS 3 ≃L[ℝ] Qa ℝ (Fin (Module.finrank ℝ (FS 3))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let p : aoG e := Classical.choice inferInstance
  have bcr := prE P E0 F.base
  have ht : t₀ ∈ Ico 0 F.base.lifetime ∩ Ico 0 1 :=
    ⟨ht₀, ⟨ht₀.1, ht₀.2.trans_le bcr⟩⟩
  obtain ⟨N, hN⟩ := wU4
    P E0 F.base e qH qA qS p ht ⌊ε⁻¹⌋₊ (half_pos hε)
  apply wU0 F e A hε ht₀ (N := N)
  intro k hk t ht q r hr
  exact (hN k hk t ht q r hr).le.trans_eq (by ring)
end PoincareMT.nD
end
section
open Set MeasureTheory
open scoped Manifold ContDiff intervalIntegral
namespace PoincareMT.nD
open Proofs.M09
theorem w1d {L t : ℝ} (hL : 0 < L) (ht : t ∈ Ico (L / 2) L) :
    (L / 8) / (2 * Real.sqrt L) ≤ Real.sqrt (t - L / 8) - Real.sqrt (t - L / 4) := by
  have h1 : 0 < t - L / 4 := by linarith [ht.1]
  have h0 : 0 < t - L / 8 := by linarith [ht.1]
  have o8 : 0 ≤ Real.sqrt (t - L / 8) - Real.sqrt (t - L / 4) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hsum : Real.sqrt (t - L / 8) + Real.sqrt (t - L / 4) ≤ 2 * Real.sqrt L := by
    have ha := Real.sqrt_le_sqrt (show t - L / 8 ≤ L by linarith [ht.2])
    have hb := Real.sqrt_le_sqrt (show t - L / 4 ≤ L by linarith [ht.2])
    linarith
  apply (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hL))).mpr
  have hprod := mul_le_mul_of_nonneg_left hsum o8
  nlinarith [Real.sq_sqrt h0.le, Real.sq_sqrt h1.le]
theorem w1e {L t s : ℝ} (hL : 0 < L) (ht : t ∈ Ico (L / 2) L)
    (hs : s ∈ Icc (Real.sqrt (t - L / 4)) (Real.sqrt (t - L / 8))) :
    t - s ^ 2 ∈ Icc (L / 8) (L / 4) ∧ s ^ 2 ≤ L := by
  have h1 : 0 ≤ t - L / 4 := by linarith [ht.1]
  have h0 : 0 ≤ t - L / 8 := by linarith [ht.1]
  have hs0 : 0 ≤ s := (Real.sqrt_nonneg _).trans hs.1
  have nW := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs.1 2
  have apz := pow_le_pow_left₀ hs0 hs.2 2
  rw [Real.sq_sqrt h1] at nW
  rw [Real.sq_sqrt h0] at apz
  constructor
  · constructor <;> linarith
  · linarith [ht.2]
theorem w1f {g0 : k5}
    (F : ao0 g0) (P : kD.{0})
    {delta d C K : ℝ} (hdelta : 0 < delta) (hd : 0 < d) (hC : 1 ≤ C) (hK : 0 ≤ K)
    (aNA : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C)
    (kq : ∀ u ∈ Icc 0 (F.lifetime / 2), ∀ x : cZ,
      |(F.flow.connection u).iQ x| ≤ K)
    (f : cZ → cZ)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (Metric.ball 0 delta))
    (hdiff : ∀ u ∈ Icc 0 (F.lifetime / 2), ∀ x ∈ Metric.ball 0 delta,
      ∀ v : cZ,
        (F.flow.metric u).cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ d * ‖v‖)
    {t : ℝ} (ht : t ∈ Ico (F.lifetime / 2) F.lifetime) {z : cZ}
    (hz : z ∈ Metric.ball 0 delta) :
    let speed := d * (C / ((F.lifetime / 8) / (2 * Real.sqrt F.lifetime))) * delta
    let A := 2 * F.lifetime * (9 * K) + speed ^ 2 / 2
    (∫ s in Real.sqrt (t - F.lifetime / 4)..Real.sqrt (t - F.lifetime / 8),
      aM7 F.flow t
        (ews f (Real.sqrt (t - F.lifetime / 4))
          (Real.sqrt (t - F.lifetime / 8)) z) s) ≤ A * Real.sqrt F.lifetime := by
  dsimp only
  have hL := F.ayl
  let speed := d * (C / ((F.lifetime / 8) / (2 * Real.sqrt F.lifetime))) * delta
  let A := 2 * F.lifetime * (9 * K) + speed ^ 2 / 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h1 : 0 < t - F.lifetime / 4 := by linarith [ht.1, F.ayl]
  have h0 : 0 < t - F.lifetime / 8 := by linarith [ht.1, F.ayl]
  have h10 : t - F.lifetime / 4 < t - F.lifetime / 8 := by linarith [F.ayl]
  have hab := Real.sqrt_lt_sqrt h1.le h10
  have hmin : 0 < (F.lifetime / 8) / (2 * Real.sqrt F.lifetime) := by
    exact div_pos (by linarith [F.ayl])
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr F.ayl))
  let beta := ews f (Real.sqrt (t - F.lifetime / 4))
    (Real.sqrt (t - F.lifetime / 8)) z
  have hbound : ∀ s ∈ Icc (Real.sqrt (t - F.lifetime / 4))
      (Real.sqrt (t - F.lifetime / 8)), aM7 F.flow t beta s ≤ A := by
    intro s hs
    obtain ⟨a5u, hsL⟩ := w1e F.ayl ht hs
    have htime : t - s ^ 2 ∈ Icc 0 (F.lifetime / 2) := by
      constructor <;> linarith [a5u.1, a5u.2, F.ayl]
    have hscalar : (F.flow.connection (t - s ^ 2)).aF (beta s) ≤ 9 * K := by
      have h := M10.cS3 (F.flow.metric (t - s ^ 2))
        (F.flow.connection (t - s ^ 2)) (beta s)
      norm_num at h
      exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (kq _ htime _)) (by norm_num)))
    have oM := wUA (F.flow.metric (t - s ^ 2)) f
      hab hd.le (zero_le_one.trans hC) aNA hz hf (hdiff _ htime) s
    have djF : (F.flow.metric (t - s ^ 2)).cV (beta s)
        (jV beta s) ≤ speed := oM.trans (by
      dsimp [speed]
      gcongr
      exact w1d F.ayl ht)
    exact wSl F.flow t beta s
      (mul_nonneg (by norm_num) hK) hsL hscalar djF
  have ko : Icc (t - t) t ⊆ Ico 0 F.lifetime := by
    intro u hu
    exact ⟨by linarith [hu.1], hu.2.trans_lt ht.2⟩
  have hi := wSm F.flow P t t
    (by linarith [ht.1, F.ayl]) ko h0
    (by linarith [F.ayl]) (Real.sqrt_nonneg _) hab.le beta
    (puQ f _ _ hz hf) hbound
  apply hi.trans
  apply mul_le_mul_of_nonneg_left _ hA
  have hroot := Real.sqrt_le_sqrt (show t - F.lifetime / 8 ≤ F.lifetime by
    linarith [ht.2, F.ayl])
  linarith [Real.sqrt_nonneg (t - F.lifetime / 4)]
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance ae8y :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae8z :
    Ql ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae8A :
    Qe (afh 3) := Prod.normedAddCommGroup
noncomputable local instance ae8B :
    Ql ℝ (afh 3) := Prod.normedSpace
variable {constants : agd} {setup : a76 constants}
  {start nO A eta theta cbS : ℝ} {aA4 : ℕ → ℝ}
  {X : ∀ n, dEc.{u} setup start nO A eta theta (aA4 n) cbS}
theorem wFp
    (P : aqZ.{u})
    (standard : agj setup.n5)
    (unique : cuK setup.n5 standard)
    {R0 T K c : ℝ} (agz : cnh X R0 T K)
    (jh : Tendsto (fun n => (X n).sample.eta) atTop (𝓝 0))
    (hlim : Tendsto (fun n => (X n).sample.lifetime) atTop (𝓝 c))
    (hT : 0 < T) (hK : 0 < K) (lX : 0 < theta) (a4a : theta < 1)
    (hc : 0 ≤ c) (bBR : c ≤ theta) (m : ℕ) {C : Set E} (hC : Qn C)
    {accuracy : ℝ} (aHs : 0 < accuracy) :
    ∀ᶠ n in atTop,
      ∀ D : aSi setup.n5 (X n).data.flow
        (X n).data.time (X n).data.cuL (X n).data.cap,
      D.comparison.map = (X n).sample.comparison.map →
      ∀ t ∈ Ico (0 : ℝ) (min (X n).sample.lifetime T), t < D.lifetime →
      ∀ x ∈ C, x ∈ D.chart.source →
        ‖iteratedFDeriv ℝ m (fun y => D.coefficients (t, y)) x -
          iteratedFDeriv ℝ m (standard.flow.metric t).jd x‖ < accuracy := by
  classical
  by_contra hnot
  obtain ⟨sigma, oO, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot)
  obtain ⟨tau, kB, ⟨S⟩⟩ := (agz.subsequence oO).diagonal
  let D (n : ℕ) := (S n).restricted hT
  have hmono : StrictMono (sigma ∘ tau) := oO.comp kB
  have hR : Tendsto (fun n => (D n).radius) atTop atTop := by
    have heq : (fun n => (D n).radius) = (fun n : ℕ => R0 + (n : ℝ) + 1) :=
      funext fun n => (S n).chf
    rw [heq]
    exact tendsto_atTop_add_const_right _ 1
      (tendsto_atTop_add_const_left _ R0 tendsto_natCast_atTop_atTop)
  have lKZ : Tendsto (fun n => (D n).eta) atTop (𝓝 0) := by
    have heq : (fun n => (D n).eta) = (fun n => (X (sigma (tau n))).sample.eta) :=
      funext fun n => (S n).fUB
    rw [heq]
    exact jh.comp hmono.tendsto_atTop
  have wFq : Tendsto (fun n => (D n).lifetime) atTop (𝓝 (min c T)) :=
    (hlim.comp hmono.tendsto_atTop).min tendsto_const_nhds
  have wFr (n : ℕ) : (D n).lifetime ≤ theta :=
    (min_le_left _ _).trans ((X (sigma (tau n))).sample.cSU.trans
      (X (sigma (tau n))).data.iqq)
  have lK0 : ∀ᶠ n in atTop, ∀ t ∈ Ico (0 : ℝ) (D n).lifetime, ∀ y,
      ((D n).ordinary.flow.connection t).iQ y ≤ K :=
    Eventually.of_forall fun n => (S n).curvature
  have lZ := wFs P standard unique D hR lKZ
    lX a4a (le_min hc hT.le) ((min_le_left _ _).trans bBR)
    wFr wFq hK lK0 m hC accuracy aHs
  have hsource := lK1 D hR hC
  obtain ⟨n, jDt, gEJ⟩ := (lZ.and hsource).exists
  apply hbad (tau n)
  intro other hmap t ht lK2 x hx bcD
  have gEK : other.comparison.map = (D n).comparison.map :=
    hmap.trans (S n).ev5.symm
  rw [other.wFt (D n) gEK
    ⟨ht.1, lK2⟩ ht bcD (gEJ hx) m]
  exact jDt t ht x hx
theorem por
    (P : aqZ.{u})
    (standard : agj setup.n5)
    (unique : cuK setup.n5 standard)
    {R0 T K c : ℝ} (agz : cnh X R0 T K)
    (jh : Tendsto (fun n => (X n).sample.eta) atTop (𝓝 0))
    (hlim : Tendsto (fun n => (X n).sample.lifetime) atTop (𝓝 c))
    (hT : 0 < T) (hK : 0 < K) (lX : 0 < theta) (a4a : theta < 1)
    (hc : 0 ≤ c) (bBR : c ≤ theta) (m : ℕ) {C : Set E} (hC : Qn C)
    {accuracy : ℝ} (aHs : 0 < accuracy) :
    ∀ᶠ n in atTop,
      ∀ D : aSi setup.n5 (X n).data.flow
        (X n).data.time (X n).data.cuL (X n).data.cap,
      D.comparison.map = (X n).sample.comparison.map →
      ∀ t ∈ Ico (0 : ℝ) (min (X n).sample.lifetime T), t < D.lifetime →
      ∀ x ∈ C, x ∈ D.chart.source → ∀ j : ℕ, j ≤ m →
        ‖iteratedFDeriv ℝ j (fun y => D.coefficients (t, y)) x -
          iteratedFDeriv ℝ j (standard.flow.metric t).jd x‖ < accuracy := by
  have hall : ∀ᶠ n in atTop, ∀ j : Fin (m + 1),
      ∀ D : aSi setup.n5 (X n).data.flow
        (X n).data.time (X n).data.cuL (X n).data.cap,
      D.comparison.map = (X n).sample.comparison.map →
      ∀ t ∈ Ico (0 : ℝ) (min (X n).sample.lifetime T), t < D.lifetime →
      ∀ x ∈ C, x ∈ D.chart.source →
        ‖iteratedFDeriv ℝ j.val (fun y => D.coefficients (t, y)) x -
          iteratedFDeriv ℝ j.val (standard.flow.metric t).jd x‖ < accuracy :=
    Filter.eventually_all.mpr fun j => wFp P standard unique
      agz jh hlim hT hK lX a4a hc bBR j.val hC aHs
  filter_upwards [hall] with n hn
  intro D hmap t ht lK3 x hx hxD j hj
  exact hn ⟨j, Nat.lt_succ_of_le hj⟩ D hmap t ht lK3 x hx hxD
theorem lKX
    (P : aqZ.{u})
    (standard : agj setup.n5)
    (unique : cuK setup.n5 standard)
    {R0 T K c : ℝ} (agz : cnh X R0 T K)
    (jh : Tendsto (fun n => (X n).sample.eta) atTop (𝓝 0))
    (hlim : Tendsto (fun n => (X n).sample.lifetime) atTop (𝓝 c))
    (hT : 0 < T) (hK : 0 < K) (lX : 0 < theta) (a4a : theta < 1)
    (hc : 0 ≤ c) (bBR : c ≤ theta) {C : Set E} (hC : Qn C)
    {accuracy : ℝ} (aHs : 0 < accuracy) :
    ∀ᶠ n in atTop,
      ∀ D : aSi setup.n5 (X n).data.flow
        (X n).data.time (X n).data.cuL (X n).data.cap,
      D.comparison.map = (X n).sample.comparison.map →
      ∀ t ∈ Ico (0 : ℝ) (min (X n).sample.lifetime T), t < D.lifetime →
      ∀ x ∈ C, x ∈ D.chart.source →
        ‖aax (fun y => D.coefficients (t, y)) x -
          aax (standard.flow.metric t).jd x‖ ≤ accuracy := by
  filter_upwards [por P standard unique agz jh hlim
    hT hK lX a4a hc bBR 2 hC aHs] with n hn
  intro D hmap t ht lK3 x hx hxD
  exact flf _ _ x (fun j hj => (hn D hmap t ht lK3 x hx hxD j hj).le)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
theorem w5n (u : ℝ) (q : aZ)
    (p v : n6) (a b : Fin 3) :
    fderiv ℝ (fun p : n6 =>
      ab6 u (chartAt (Qa ℝ (Fin 2)) q) p a b) p v =
      (-128 * (1 - u) / (‖p.1‖ ^ 2 + 4) ^ 3) * inner ℝ p.1 v.1 *
        inner ℝ (oK a).1 (oK b).1 := by
  have h := (((pxJ (32 * (1 - u)) p.1).comp
    p hasFDerivAt_fst).mul_const
      (inner ℝ (oK a).1 (oK b).1)).add_const
        ((oK a).2 * (oK b).2)
  simp_rw [dUl]
  convert! congrArg (fun L : n6 →L[ℝ] ℝ => L v) h.fderiv using 1
  simp
  ring
theorem lRU (u : ℝ) (q : aZ)
    (s : ℝ) (a b : Fin 3) :
    HasFDerivAt (𝕜 := ℝ) (fun p : n6 =>
      ab6 u (chartAt (Qa ℝ (Fin 2)) q) p a b)
      0 (0, s) := by
  have xg : HasFDerivAt (𝕜 := ℝ) (fun p : n6 =>
      32 * (1 - u) / (‖p.1‖ ^ 2 + 4) ^ 2) 0 (0, s) := by
    have hf : HasFDerivAt (𝕜 := ℝ) (Prod.fst : n6 →
        Qa ℝ (Fin 2))
        (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ) (0, s) :=
      hasFDerivAt_fst
    convert! (pxJ (32 * (1 - u))
      (0 : EuclideanSpace ℝ (Fin 2))).comp ((0, s) : n6) hf using 1
    simp
  simp_rw [gGt]
  fin_cases a <;> fin_cases b <;> simp only [Matrix.diagonal] <;>
    first | exact xg | exact hasFDerivAt_const _ _
theorem dBL (u : ℝ) (q : aZ)
    (s : ℝ) (a b d : Fin 3) :
    akc u (chartAt (Qa ℝ (Fin 2)) q)
      (0, s) a b d = 0 := by
  unfold akc
  simp only [(lRU u q s _ _).fderiv]
  simp
theorem ePF (u : ℝ) (q : aZ)
    (s : ℝ) {r : ℕ} (T : n6 → (Fin r → Fin 3) → ℝ)
    (a : Fin (r + 1) → Fin 3) :
    awk u (chartAt (Qa ℝ (Fin 2)) q)
      T (0, s) a =
      fderiv ℝ (fun p => T p (fun i => a i.succ)) (0, s)
        (oK (a 0)) := by
  simp [awk, dBL]
theorem w5o (u : ℝ) (q : aZ)
    (s : ℝ) (B : abl) (a : Fin 3 → Fin 3)
    (hB : Qj ℝ (fun p : n6 =>
      vh B (chartAt (Qa ℝ (Fin 2)) q)
        p (a 1) (a 2)) (0, s)) :
    abt u (chartAt (Qa ℝ (Fin 2)) q)
      B 1 (0, s) a =
      fderiv ℝ (fun p : n6 =>
        vh B (chartAt (Qa ℝ (Fin 2)) q)
          p (a 1) (a 2)) (0, s) (oK (a 0)) := by
  rw [abt, ePF]
  change fderiv ℝ (fun p : n6 =>
    vh B (chartAt (Qa ℝ (Fin 2)) q)
      p (a 1) (a 2) -
    ab6 u (chartAt (Qa ℝ (Fin 2)) q) p (a 1) (a 2))
    (0, s) _ = _
  have h := hB.hasFDerivAt.sub (lRU u q s (a 1) (a 2))
  have he := congrArg (fun L : n6 →L[ℝ] ℝ =>
    L (oK (a 0))) h.fderiv
  simp only [sub_zero] at he
  convert! he using 1
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
noncomputable def wP :
    Qa ℝ (Fin 3) ≃L[ℝ] n6 :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 1)).trans
    (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ _)
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)))
theorem itP (p : Qa ℝ (Fin 3)) (i : Fin 2) :
    (wP p).1 i = p (Fin.castAdd 1 i) := by
  rfl
theorem itQ (p : Qa ℝ (Fin 3)) :
    (wP p).2 = p 2 := by
  rfl
theorem cTh (i : Fin 3) :
    wP (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      oK i := by
  apply Prod.ext
  · ext j
    rw [itP]
    fin_cases i <;> fin_cases j <;> simp [oK]
  · rw [itQ]
    fin_cases i <;> simp [oK]
private noncomputable def pyU :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
  let L := (ContinuousLinearMap.fst ℝ (Qa ℝ (Fin 2)) ℝ).comp
    wP.toContinuousLinearMap
  (innerSL ℝ : Qa ℝ (Fin 2) →L[ℝ]
    Qa ℝ (Fin 2) →L[ℝ] ℝ).bilinearComp L L
private noncomputable def w5E :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
  let A := (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ).comp
    wP.toContinuousLinearMap
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp A A
noncomputable def bJw (u : ℝ)
    (p : Qa ℝ (Fin 3)) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
  (32 * (1 - u) / (‖(wP p).1‖ ^ 2 + 4) ^ 2) •
      pyU + w5E
theorem dEJ (u : ℝ)
    (p v w : Qa ℝ (Fin 3)) :
    bJw u p v w =
      (32 * (1 - u) / (‖(wP p).1‖ ^ 2 + 4) ^ 2) *
        inner ℝ (wP v).1 (wP w).1 +
        (wP v).2 * (wP w).2 := by
  rfl
private theorem w5F (u : ℝ) :
    Qg ℝ ∞ (bJw u) := by
  let : Qe (Qa ℝ (Fin 3) →L[ℝ] ℝ) := inferInstance
  let : Ql ℝ (Qa ℝ (Fin 3) →L[ℝ] ℝ) := inferInstance
  let : Qe
    (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) := inferInstance
  let : Ql ℝ
    (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) := inferInstance
  have hn : Qg ℝ ∞ (fun p : Qa ℝ (Fin 3) =>
      ‖(wP p).1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_fst.comp wP.contDiff)
  have hf : Qg ℝ ∞ (fun p : Qa ℝ (Fin 3) =>
      32 * (1 - u) / (‖(wP p).1‖ ^ 2 + 4) ^ 2) :=
    contDiff_const.div ((hn.add contDiff_const).pow 2)
      (fun p => ne_of_gt (by positivity))
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight pyU
  exact (L.contDiff.comp hf).add contDiff_const
private theorem w5G (u : ℝ)
    (p v w : Qa ℝ (Fin 3)) :
    bJw u p v w = bJw u p w v := by
  rw [dEJ, dEJ,
    real_inner_comm (wP v).1 (wP w).1,
    mul_comm (wP v).2 (wP w).2]
private theorem w5H {u : ℝ} (hu : u < 1)
    (p v : Qa ℝ (Fin 3)) (hv : v ≠ 0) :
    0 < bJw u p v v := by
  have hf : 0 < 32 * (1 - u) / (‖(wP p).1‖ ^ 2 + 4) ^ 2 :=
    div_pos (mul_pos (by norm_num) (sub_pos.mpr hu)) (by positivity)
  rw [dEJ]
  by_cases fO : (wP v).1 = 0
  · have hlast : (wP v).2 ≠ 0 := by
      intro hlast
      apply hv
      apply wP.injective
      rw [map_zero]
      exact Prod.ext fO hlast
    rw [fO, inner_zero_left, mul_zero, zero_add]
    exact mul_self_pos.mpr hlast
  · exact add_pos_of_pos_of_nonneg (mul_pos hf (real_inner_self_pos.mpr fO))
      (mul_self_nonneg _)
noncomputable def ayN (u : ℝ) (hu : u < 1) :
    RiemannianMetric 3 (Qa ℝ (Fin 3)) :=
  RiemannianMetric.cyF (bJw u)
    (w5F u) (w5G u)
    (w5H hu)
noncomputable def eUl (u : ℝ) (hu : u < 1) :
    aO (ayN u hu) :=
  (ayN u hu).a6k
theorem eUr (u : ℝ) (hu : u < 1) (q : aZ)
    (p : Qa ℝ (Fin 3)) (a b : Fin 3) :
    (ayN u hu).inner p
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      ab6 u (chartAt (Qa ℝ (Fin 2)) q)
        (wP p) a b := by
  change bJw u p
    (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) = _
  rw [dEJ, cTh,
    cTh, dUl]
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
noncomputable def ddd (q : aZ) : E2 →L[ℝ] E3 :=
  (ℝ ∙ (-q : E3))ᗮ.subtypeL.comp
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
      2 (ne_zero_of_mem_unit_sphere (-q))).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
theorem pyQ (q : aZ) (p : E2) :
    ‖ddd q p‖ = ‖p‖ :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    2 (ne_zero_of_mem_unit_sphere (-q))).repr.symm.norm_map p
theorem w5y (q : aZ) (p : E2) :
    inner ℝ (q : E3) (ddd q p) = 0 := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
      2 (ne_zero_of_mem_unit_sphere (-q))).repr.symm p).property
  change inner ℝ (-q : E3) (ddd q p) = 0 at h
  simpa only [inner_neg_left, neg_eq_zero] using h
theorem pyR (q : aZ) (p : E2) :
    ((chartAt E2 q).symm p).val = stereoInvFunAux (-q : E3) (ddd q p) := rfl
private theorem pyS
    {A X Y : Type*} [Qe A] [Ql ℝ A]
    [Qe X] [Ql ℝ X]
    [Qe Y] [Ql ℝ Y]
    {f : A × X → Y} (hf : Qg ℝ ∞ f) (r : ℕ) :
    Continuous (fun p : A × X => iteratedFDeriv ℝ r (fun x => f (p.1, x)) p.2) := by
  let L := ContinuousLinearMap.inr ℝ A X
  have azW (p : A × X) :
      iteratedFDeriv ℝ r (fun x => f (p.1, x)) p.2 =
        (iteratedFDeriv ℝ r f p).compContinuousLinearMap (fun _ => L) := by
    have hs := hf.comp ((contDiff_const (c := (p.1, (0 : X)))).add contDiff_id)
    have h := L.iteratedFDeriv_comp_right hs p.2
      (i := r) (by exact_mod_cast le_top (a := (r : ℕ∞)))
    dsimp only [Function.comp_def, id_eq] at h
    rw [iteratedFDeriv_comp_add_left] at h
    simpa only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using h
  have hc := (hf.iteratedFDeriv_right (m := 0) (i := r) (by
    rw [zero_add]
    exact_mod_cast le_top (a := (r : ℕ∞)))).continuous
  exact ((ContinuousMultilinearMap.compContinuousLinearMapL
    (F := Y) (fun _ : Fin r => L)).continuous.comp hc).congr (fun p => (azW p).symm)
private theorem w5z
    {A X Y : Type*} [Qe A] [Ql ℝ A] [FiniteDimensional ℝ A]
    [Qe X] [Ql ℝ X]
    [Qe Y] [Ql ℝ Y]
    {f : A × X → Y} (hf : Qg ℝ ∞ f)
    {a : ℕ → A} {a₀ : A} (ha : Tendsto a atTop (𝓝 a₀))
    (r : ℕ) {K : Set X} (hK : Qn K) :
    TendstoUniformlyOn (fun k x => iteratedFDeriv ℝ r (fun y => f (a k, y)) x)
      (fun x => iteratedFDeriv ℝ r (fun y => f (a₀, y)) x) atTop K := by
  have hc := pyS hf r
  have hu := ((isCompact_closedBall a₀ 1).prod hK).uniformContinuousOn_of_continuous
    hc.continuousOn
  have ht := hu.tendstoUniformlyOn
    (F := fun a x => iteratedFDeriv ℝ r (fun y => f (a, y)) x)
    (Metric.mem_closedBall_self zero_le_one)
  rw [nhdsWithin_eq_nhds.mpr (Metric.closedBall_mem_nhds a₀ zero_lt_one)] at ht
  intro entourage w5A
  exact ha.eventually (ht entourage w5A)
private theorem pyT :
    Qg ℝ ∞ (fun p : (E3 × (E2 →L[ℝ] E3)) × E2 =>
      stereoInvFunAux (-p.1.1) (p.1.2 p.2)) := by
  have hw : Qg ℝ ∞ (fun p : (E3 × (E2 →L[ℝ] E3)) × E2 => p.1.2 p.2) :=
    contDiff_fst.snd.clm_apply contDiff_snd
  have hn := (contDiff_norm_sq ℝ).comp hw
  exact ((hn.add (contDiff_const (c := (4 : ℝ)))).inv (fun p => by
    change ‖p.1.2 p.2‖ ^ 2 + 4 ≠ 0
    positivity)).smul
    (((contDiff_const (c := (4 : ℝ))).smul hw).add
      ((hn.sub (contDiff_const (c := (4 : ℝ)))).smul contDiff_fst.fst.neg))
theorem w5B (q : ℕ → aZ) :
    ∃ q₀ : aZ, ∃ L : E2 →L[ℝ] E3, ∃ phi : ℕ → ℕ,
      StrictMono phi ∧ Tendsto (q ∘ phi) atTop (𝓝 q₀) ∧
      Tendsto (fun k => ddd (q (phi k))) atTop (𝓝 L) ∧
      (∀ p : E2, ‖L p‖ = ‖p‖ ∧ inner ℝ (q₀ : E3) (L p) = 0) ∧
      ∀ r : ℕ, ∀ K : Set E2, Qn K →
        TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ r (fun p => ((chartAt E2 (q (phi k))).symm p).val))
          (iteratedFDeriv ℝ r (fun p => stereoInvFunAux (-q₀ : E3) (L p))) atTop K := by
  have hframe (z : aZ) : ‖ddd z‖ ≤ 1 :=
    (ddd z).opNorm_le_bound zero_le_one (fun p => by
      rw [pyQ, one_mul])
  have hcompact : Qn ((univ : Set aZ) ×ˢ
      Metric.closedBall (0 : E2 →L[ℝ] E3) 1) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨a, _, phi, jw, hconv⟩ := hcompact.tendsto_subseq
    (x := fun k => (q k, ddd (q k)))
    (fun k => ⟨mem_univ _, by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hframe (q k)⟩)
  have hq : Tendsto (q ∘ phi) atTop (𝓝 a.1) := continuous_fst.tendsto a |>.comp hconv
  have hL : Tendsto (fun k => ddd (q (phi k))) atTop (𝓝 a.2) :=
    continuous_snd.tendsto a |>.comp hconv
  have hqa : Tendsto (fun k => ((q (phi k) : aZ) : E3)) atTop (𝓝 (a.1 : E3)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hq
  refine ⟨a.1, a.2, phi, jw, hq, hL, ?_, ?_⟩
  · intro p
    have hv : Tendsto (fun k => ddd (q (phi k)) p) atTop (𝓝 (a.2 p)) :=
      ((ContinuousLinearMap.apply ℝ E3 p).continuous.tendsto a.2).comp hL
    refine ⟨?_, ?_⟩
    · apply tendsto_nhds_unique hv.norm
      simpa only [pyQ] using (tendsto_const_nhds (x := ‖p‖))
    · apply tendsto_nhds_unique (hqa.inner hv)
      simpa only [w5y] using (tendsto_const_nhds (x := (0 : ℝ)))
  · intro r K hK
    have u7 := hqa.prodMk_nhds hL
    have nQ := w5z pyT u7 r hK
    simpa only [pyR] using nQ
theorem w5C
    (q : ℕ → aZ) (q₀ : aZ) (L : E2 →L[ℝ] E3)
    (hq : Tendsto q atTop (𝓝 q₀))
    (hL : Tendsto (fun k => ddd (q k)) atTop (𝓝 L))
    (s : ℕ → ℝ) (s₀ : ℝ) (hs : Tendsto s atTop (𝓝 s₀)) (r : ℕ) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun p : n6 =>
      (((chartAt E2 (q k)).symm p.1).val, p.2)) (0, s k)) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun p : n6 =>
        (stereoInvFunAux (-q₀ : E3) (L p.1), p.2)) (0, s₀))) := by
  have hF : Qg ℝ ∞
      (fun p : (E3 × (E2 →L[ℝ] E3)) × n6 =>
        (stereoInvFunAux (-p.1.1) (p.1.2 p.2.1), p.2.2)) :=
    (pyT.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd
  have hqa := continuous_subtype_val.continuousAt.tendsto.comp hq
  have h := ((pyS hF r).tendsto ((q₀.val, L), (0, s₀))).comp
    ((hqa.prodMk_nhds hL).prodMk_nhds (tendsto_const_nhds.prodMk_nhds hs))
  simpa only [Function.comp_def, pyR] using h
theorem lR2
    (q₀ q : aZ) (s : ℝ) (H : e8 → E3)
    (hH : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ H (q, s)) :
    Qi ℝ ∞ (fun p : E3 × ℝ => H ((aOF q₀ p.1).1, p.2)) (q.val, s) := by
  have hfst : Qh 𝓘(ℝ, E3 × ℝ) (𝓡 3) ∞ Prod.fst (q.val, s) :=
    contDiffAt_fst.contMDiffAt
  have hsnd : Qh 𝓘(ℝ, E3 × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.snd (q.val, s) :=
    contDiffAt_snd.contMDiffAt
  have hrad : Qh 𝓘(ℝ, E3 × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : E3 × ℝ => ((aOF q₀ p.1).1, p.2)) (q.val, s) :=
    (((itR q₀ (ne_zero_of_mem_unit_sphere q)).comp
      (q.val, s) hfst).fst).prodMk hsnd
  have hH' : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ H
      ((aOF q₀ q.val).1, s) := by
    simpa only [lRZ] using hH
  exact (hH'.comp (q.val, s) hrad).contDiffAt
theorem w5D
    (q : ℕ → aZ) (q₀ : aZ) (L : E2 →L[ℝ] E3)
    (hq : Tendsto q atTop (𝓝 q₀))
    (hL : Tendsto (fun k => ddd (q k)) atTop (𝓝 L))
    (s : ℕ → ℝ) (s₀ : ℝ) (hs : Tendsto s atTop (𝓝 s₀))
    (H : e8 → E3)
    (hH₀ : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ H (q₀, s₀))
    (hH : ∀ᶠ k in atTop, Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ H (q k, s k))
    (r : ℕ) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun p : n6 =>
      H ((chartAt E2 (q k)).symm p.1, p.2)) (0, s k)) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun p : n6 =>
        H ((aOF q₀ (stereoInvFunAux (-q₀ : E3) (L p.1))).1, p.2)) (0, s₀))) := by
  let F (k : ℕ) (p : n6) := (((chartAt E2 (q k)).symm p.1).val, p.2)
  let F₀ (p : n6) := (stereoInvFunAux (-q₀ : E3) (L p.1), p.2)
  let G (p : E3 × ℝ) := H ((aOF q₀ p.1).1, p.2)
  have hF₀ : Qg ℝ ∞ F₀ :=
    (contDiff_stereoInvFunAux.comp (L.contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have hF (k : ℕ) : Qg ℝ ∞ (F k) := by
    change ContDiff ℝ ∞ (fun p : n6 =>
      (stereoInvFunAux (-q k : E3) (ddd (q k) p.1), p.2))
    exact (contDiff_stereoInvFunAux.comp
      ((ddd (q k)).contDiff.comp contDiff_fst)).prodMk contDiff_snd
  have hfzero : F₀ (0, s₀) = (q₀.val, s₀) := by
    simp [F₀, stereoInvFunAux, smul_smul]
  have ewJ (k : ℕ) : F k (0, s k) = ((q k).val, s k) := by
    have hc := (chartAt E2 (q k)).left_inv (mem_chart_source E2 (q k))
    rw [aLa] at hc
    exact Prod.ext (congrArg Subtype.val hc) rfl
  have hG₀ : Qi ℝ ∞ G (F₀ (0, s₀)) := by
    rw [hfzero]
    exact lR2 q₀ q₀ s₀ H hH₀
  have hG : ∀ᶠ k in atTop, Qi ℝ ∞ G (F k (0, s k)) := by
    filter_upwards [hH] with k hk
    rw [ewJ]
    exact lR2 q₀ (q k) (s k) H hk
  have aAW : Tendsto (fun k => F k (0, s k)) atTop (𝓝 (F₀ (0, s₀))) := by
    simp_rw [ewJ, hfzero]
    exact (continuous_subtype_val.continuousAt.tendsto.comp hq).prodMk_nhds hs
  have hcomp := itu
    (f := F) (g := fun _ => G) (f₀ := F₀) (g₀ := G) (p := fun k => (0, s k)) r
    hF₀.contDiffAt hG₀ (Eventually.of_forall fun k => (hF k).contDiffAt) hG
    (fun m _ => w5C q q₀ L hq hL s s₀ hs m)
    (fun m _ => (hG₀.continuousAt_iteratedFDeriv (by
      exact_mod_cast le_top (a := (m : ℕ∞)))).tendsto.comp aAW)
  simpa only [F, F₀, G, Function.comp_def, lRZ] using hcomp
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation:max "E" n:max => EuclideanSpace ℝ (Fin n)
theorem jRm {n r : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (adQ : ℕ → E n) (p : E n)
    (nQ : ∀ a b : Fin n, Tendsto (fun k => iteratedFDeriv ℝ r
      (fun y => (aa1 k).inner y (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)) (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)) p))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ r g.jd p)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let G := E n →L[ℝ] E n →L[ℝ] ℝ
  let ev (i j : Fin n) : G →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (b j)).comp
      (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) (b i))
  let L : (E n [×r]→L[ℝ] G) →ₗ[ℝ] (Fin n → Fin n → E n [×r]→L[ℝ] ℝ) :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin r => E n) G ℝ (ev i j)).toLinearMap
  have hL : Function.Injective L := by
    intro A B hAB
    apply ContinuousMultilinearMap.ext
    intro v
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro j
    exact congrArg (fun f => f i j v) hAB
  let : FiniteDimensional ℝ (E n [×r]→L[ℝ] G) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  have hemb := L.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hL)
  apply hemb.isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have heq (g' : RiemannianMetric n (E n)) (x : E n) :
      L (iteratedFDeriv ℝ r g'.jd x) i j =
        iteratedFDeriv ℝ r (fun y => g'.inner y (b i) (b j)) x := by
    ext v
    exact (g'.eJF x (b i) (b j) r v).symm
  simpa only [Function.comp_apply, heq] using nQ i j
private theorem w6S {n : ℕ} (u v : E n) :
    Qg ℝ ∞ (fun B : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ =>
      asL B u v) := by
  have hf : Qg ℝ ∞ (fun B : E n →L[ℝ] E n →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) ℝ).contDiff
  have hf' : Qg ℝ ∞ (fun B : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) (E n →L[ℝ] ℝ)).contDiff
  unfold asL
  fun_prop
theorem pzi {n : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → E n) (p u v : E n) (r : ℕ)
    (nQ : ∀ m ≤ r + 1, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => iteratedFDeriv ℝ r ((aiq k).aeZ u v) (adQ k))
      atTop (𝓝 (iteratedFDeriv ℝ r (D.aeZ u v) p)) := by
  let G := E n →L[ℝ] E n →L[ℝ] ℝ
  let dQ : G × (E n →L[ℝ] G) → E n := fun z =>
    z.1.inverse (asL z.2 u v)
  let jet (g' : RiemannianMetric n (E n)) (y : E n) :=
    (g'.jd y, fderiv ℝ g'.jd y)
  have pzk (g' : RiemannianMetric n (E n)) (y : E n) :
      Qi ℝ ∞ (jet g') y :=
    (g'.afL y).prodMk
      ((g'.afL y).fderiv_right (by simp))
  have aaV (g' : RiemannianMetric n (E n)) (y : E n) :
      Qi ℝ ∞ dQ (jet g' y) := by
    have hi : (g'.jd y).IsInvertible := by
      convert! g'.akx y
    have hI := hi.contDiffAt_map_inverse (n := ∞) |>.comp (jet g' y) contDiffAt_fst
    exact hI.clm_apply ((w6S u v).contDiffAt.comp _ contDiffAt_snd)
  have hderiv (m : ℕ) (hm : m ≤ r) :
      Tendsto (fun k => iteratedFDeriv ℝ m (fderiv ℝ (aa1 k).jd)
        (adQ k)) atTop (𝓝 (iteratedFDeriv ℝ m (fderiv ℝ g.jd) p)) := by
    let C := continuousMultilinearCurryRightEquiv' ℝ m (E n) G
    have heq (f : E n → G) (y : E n) :
        iteratedFDeriv ℝ m (fderiv ℝ f) y = C (iteratedFDeriv ℝ (m + 1) f y) := by
      rw [iteratedFDeriv_succ_eq_comp_right]
      exact (C.apply_symm_apply _).symm
    simp_rw [heq]
    exact (C.continuous.tendsto _).comp (nQ (m + 1) (by omega))
  have aqI (m : ℕ) (hm : m ≤ r) := itv m
    (g.afL p)
    ((g.afL p).fderiv_right (by simp))
    (Eventually.of_forall fun k => (aa1 k).afL (adQ k))
    (Eventually.of_forall fun k =>
      ((aa1 k).afL (adQ k)).fderiv_right (by simp))
    (nQ m (by omega)) (hderiv m hm)
  have h := jQQ r (pzk g p)
    (fun k => pzk (aa1 k) (adQ k)) (aaV g p)
    (fun k => aaV (aa1 k) (adQ k)) aqI
  have heq (g' : RiemannianMetric n (E n)) (D' : aO g') :
      dQ ∘ jet g' = D'.aeZ u v :=
    funext fun y => (D'.bbL y u v).symm
  rw [heq g D] at h
  exact h.congr' (Eventually.of_forall fun k =>
    congrArg (fun f => iteratedFDeriv ℝ r f (adQ k)) (heq (aa1 k) (aiq k)))
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT
noncomputable def ah5.restrict {length : ℝ} {x : cZ}
    (N : ah5 length x) {l : ℝ} (hl : 0 < l) (hlL : l ≤ length) :
    ah5 l x := by
  let V : Set amy := univ ×ˢ Ioo (-l) l
  have hsub : V ⊆ univ ×ˢ Ioo (-length) length :=
    prod_mono subset_rfl (Ioo_subset_Ioo (neg_le_neg hlL) hlL)
  refine {
    length_pos := hl
    carrier := N.carrier ∩ N.inverse ⁻¹' V
    rO := N.yF.continuousOn.isOpen_inter_preimage
      N.rO (isOpen_univ.prod isOpen_Ioo)
    coordinate := N.coordinate
    inverse := N.inverse
    baW := ?_
    aZ1 := N.aZ1.mono hsub
    aZ2 := N.aZ2.mono inter_subset_left
    inverse_domain := fun _ hy => hy.2.2
    av5 := N.av5.mono hsub
    yF := N.yF.mono inter_subset_left
    brd := N.brd
  }
  apply Subset.antisymm
  · rintro y ⟨z, hz, rfl⟩
    refine ⟨N.baW ▸ mem_image_of_mem N.coordinate (hsub hz), ?_⟩
    change N.inverse (N.coordinate z) ∈ V
    rwa [N.aZ1 (hsub hz)]
  · intro y hy
    exact ⟨N.inverse y, hy.2, N.aZ2 hy.1⟩
namespace lN
theorem dbl {u : ℝ} (hu : u < 1)
    (B : abl) (z : e8) {r s : ℕ} (hrs : r ≤ s) :
    ah1 u B r z ≤ ah1 u B s z := by
  unfold ah1
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hrs 1))
    (fun k _ _ => cl6 hu z.1 z.2 _)
end lN
theorem aiP.pzF {delta epsilon : ℝ} {I : Set ℝ}
    {B : ℝ → abl} (h : aiP delta I B)
    (hd : 0 < delta) (hde : delta ≤ epsilon) (hI : ∀ u ∈ I, u < 1) :
    (∀ u ∈ I, akJ epsilon (B u)) ∧
      ∃ bound : ℝ, bound < delta ^ 2 ∧
        ∀ u ∈ I, ∀ z : e8,
          z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
            ah1 u (B u) ⌊epsilon⁻¹⌋₊ z ≤ bound := by
  have hinv : epsilon⁻¹ ≤ delta⁻¹ := inv_anti₀ hd hde
  have hsub := Ioo_subset_Ioo (neg_le_neg hinv) hinv
  refine ⟨fun u hu q a b => (h.1 u hu q a b).mono (prod_mono subset_rfl hsub), ?_⟩
  obtain ⟨bound, hb, nQ⟩ := h.2
  exact ⟨bound, hb, fun u hu z hz =>
    (lN.dbl (hI u hu) (B u) z
      (Nat.floor_mono hinv)).trans (nQ u hu z (hsub hz))⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
def w62 : l5 where
  carrier := cZ
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
noncomputable def box {J : Set ℝ} (F : bY 3 cZ J) :
    c0H (slice J) (metric F) J where
  carrier := w62
  interval := J
  bi9 := ⟨univ, isOpen_univ, (inter_univ J).symm⟩
  flow := F
  forward _ ht := (ase ht).symm
  inverse _ ht := ase ht
  az5 _ ht := (ase ht).symm.toHomeomorph.isOpenEmbedding
  aa6 _ ht := (ase ht).symm.contMDiff
  yF _ ht := (ase ht).contMDiff.contMDiffOn
  tA _ ht := (ase ht).apply_symm_apply
  z7 _ ht _ _ := (ase ht).symm_apply_apply _
  amg _ ht := amg F ht
noncomputable def aNe {J : Set ℝ} (F : bY 3 cZ J) :
    uO where
  slice := slice J
  interval := J
  aJd := F.interval
  cAw := F.nontrivial
  aXf := aXf J
  metric := metric F
  connection := connection F
  esJ := ebV J
  dni := by
    let : Qb (Σ t : ℝ, (slice J t).carrier) := ebV J
    exact (gGz J).isEmbedding.t2Space
  gxd := by
    let : Qb (Σ t : ℝ, (slice J t).carrier) := ebV J
    exact (gGz J).isEmbedding.secondCountableTopology
  cf8 := cf8 J
  dBs := dBs J
  alS := Unit
  box _ := box F
  ctu _ := by
    let : Qb (Σ t : ℝ, (slice J t).carrier) := ebV J
    exact (gGz J).symm.isOpenEmbedding
  bIK _ x := ⟨(), x.property, x.val, rfl⟩
  aAZ _ _ t _ _ _ _ h _ _ _ := by
    have hxy := congrArg (fun z : (slice J t).carrier => z.val) h
    exact Subtype.ext hxy
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.lN
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [T3Space M] [Qk M]
theorem xbz (g : RiemannianMetric 3 M)
    (x : M) {r : ℝ} (hr : 0 < r) {U : Set M} (hU : IsOpen U)
    (hcompact : Qn (closure (g.ball x r)))
    (hsub : closure (g.ball x r) ⊆ U) :
    ∃ b : ℝ, r < b ∧ closure (g.ball x b) ⊆ U := by
  let : MetricSpace M := Proofs.M09.btR g
  obtain ⟨d, hd, hthick⟩ := hcompact.exists_thickening_subset_open hU hsub
  refine ⟨r + d / 3, by linarith, ?_⟩
  rw [gGH g x (by linarith : 0 < r + d / 3)]
  have r8 := Proofs.M09.gFw g x
    (r + d / 3) r (d / 3) hr.le (by linarith) (by positivity)
  intro y hy
  apply hthick
  rw [gGH g x hr]
  exact (thickening_mono (show r + d / 3 - r + d / 3 ≤ d by linarith)
    (closedBall x r)) (r8 hy)
theorem xbA (g : RiemannianMetric 3 M)
    (D : aO g) (x : M) {r a : ℝ} (hr : 0 < r) (hra : r < a)
    (jg : aem g D (g.ball x r) = r⁻¹ ^ 2) :
    ∃ z ∈ g.ball x r, 1 < a ^ 2 * D.aF z := by
  have ha : 0 < a := hr.trans hra
  have hinv : a⁻¹ < r⁻¹ := inv_lt_inv₀ ha hr |>.mpr hra
  have xbB : a⁻¹ ^ 2 < r⁻¹ ^ 2 :=
    pow_lt_pow_left₀ hinv (inv_nonneg.mpr ha.le) (by omega)
  have hnonempty : (range fun z : g.ball x r => D.aF z.1).Nonempty := by
    have hx : x ∈ g.ball x r := by
      let : MetricSpace M := Proofs.M09.btR g
      change g.edist x x < ENNReal.ofReal r
      rw [← Proofs.M09.ebu g, edist_self]
      exact ENNReal.ofReal_pos.mpr hr
    exact ⟨D.aF x, ⟨⟨x, hx⟩, rfl⟩⟩
  change sSup (range fun z : g.ball x r => D.aF z.1) = r⁻¹ ^ 2 at jg
  obtain ⟨v, hv, hvalue⟩ := exists_lt_of_lt_csSup hnonempty (jg ▸ xbB)
  obtain ⟨z, rfl⟩ := hv
  refine ⟨z, z.property, ?_⟩
  have hmul := mul_lt_mul_of_pos_left hvalue (sq_pos_of_pos ha)
  rw [← mul_pow, mul_inv_cancel₀ ha.ne', one_pow] at hmul
  exact hmul
end PoincareMT.lN
namespace PoincareMT.nJ
theorem xbC
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [Qq M] [BorelSpace M] [T3Space M] [Qk M]
    {g : RiemannianMetric 3 M} (N : nJ g) {y : M} (hy : y ∈ N.core) :
    ∃ a b : ℝ, N.ajj y < a ∧ a < b ∧
      closure (g.ball y b) ⊆ N.carrier ∧
        ∃ z ∈ g.ball y (N.ajj y), 1 < a ^ 2 * N.connection.aF z := by
  obtain ⟨b, hb, hsub⟩ := lN.xbz g y
    (N.aOC y hy) N.rO (N.boL y hy)
    (N.aZP y hy)
  obtain ⟨a, hra, hab⟩ := exists_between hb
  exact ⟨a, b, hra, hab, hsub, lN.xbA
    g N.connection y (N.aOC y hy) hra (N.a28 y hy)⟩
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
theorem lSL {u v : ℝ}
    (huv : u ≤ v) (hv : v < 1) (q : aZ) (s : ℝ)
    {r : ℕ} (T : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) T ≤
      akP v (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) T := by
  have hu : u < 1 := huv.trans_lt hv
  have hw (a : Fin 3) :
      ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] a ≤
        ![(2 * (1 - v))⁻¹, (2 * (1 - v))⁻¹, 1] a := by
    have h := inv_anti₀ (show 0 < 2 * (1 - v) by linarith)
      (show 2 * (1 - v) ≤ 2 * (1 - u) by linarith)
    fin_cases a
    · simpa using h
    · simpa using h
    · exact le_rfl
  rw [cuO hu, cuO hv]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg (T a))
  exact Finset.prod_le_prod (fun i _ => (eUs hu (a i)).le)
    (fun i _ => hw (a i))
theorem w8R (q : aZ) (s : ℝ)
    {r : ℕ} (T : (Fin r → Fin 3) → ℝ) :
    akP 0 (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) T ≤
      2 ^ r * akP (-1 / 2)
        (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) T := by
  have hw (a : Fin 3) :
      ![(2 * (1 - (0 : ℝ)))⁻¹, (2 * (1 - (0 : ℝ)))⁻¹, 1] a ≤
        2 * ![(2 * (1 - (-1 / 2 : ℝ)))⁻¹, (2 * (1 - (-1 / 2 : ℝ)))⁻¹, 1] a := by
    fin_cases a <;> norm_num
  rw [cuO zero_lt_one,
    cuO (by norm_num : (-1 / 2 : ℝ) < 1),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have hprod := Finset.prod_le_prod
    (s := (Finset.univ : Finset (Fin r)))
    (fun i _ => (eUs zero_lt_one (a i)).le)
    (fun i _ => hw (a i))
  have cOF : (∏ i : Fin r, ![(2 * (1 - (0 : ℝ)))⁻¹,
      (2 * (1 - (0 : ℝ)))⁻¹, 1] (a i)) ≤
      2 ^ r * ∏ i : Fin r, ![(2 * (1 - (-1 / 2 : ℝ)))⁻¹,
        (2 * (1 - (-1 / 2 : ℝ)))⁻¹, 1] (a i) := by
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using hprod
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right cOF (sq_nonneg (T a))
theorem w8S {u : ℝ} (hu : u < 1)
    (q : aZ) (s A B : ℝ) {r : ℕ} (T S : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) (fun a => A * T a + B * S a) ≤
      2 * A ^ 2 * akP u
        (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) T +
      2 * B ^ 2 * akP u
        (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) S := by
  simp only [cuO hu, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have hw : 0 ≤ ∏ i, ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] (a i) :=
    Finset.prod_nonneg (fun i _ => (eUs hu (a i)).le)
  have aek : (A * T a + B * S a) ^ 2 ≤
      2 * A ^ 2 * T a ^ 2 + 2 * B ^ 2 * S a ^ 2 := by
    nlinarith only [sq_nonneg (A * T a - B * S a)]
  convert mul_le_mul_of_nonneg_left aek hw using 1
  ring
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem pAA
    {M : Type*} [Qb M] [Qd E2 M]
    [Qf (𝓡 2) ∞ M] [T2Space M]
    {g : RiemannianMetric 2 M} (D : aO g) (x : M) (c : ℝ)
    (adi : ∀ u v : Qc (𝓡 2) x,
      g.inner x u u = 1 → g.inner x v v = 1 → g.inner x u v = 0 →
        D.oH x u v = c)
    (u v : Qc (𝓡 2) x) : D.e4 x u v = c * g.inner x u v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qc (𝓡 2) x) = 2 := finrank_euclideanSpace_fin
  let b := (g.orthonormalBasis x).reindex (finCongr hdim)
  have hinner (i j : Fin 2) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  have h00 : g.inner x (b 0) (b 0) = 1 := by simp only [hinner, ite_true]
  have h11 : g.inner x (b 1) (b 1) = 1 := by simp only [hinner, ite_true]
  have h01 : g.inner x (b 0) (b 1) = 0 := by simp only [hinner, Fin.zero_ne_one, ite_false]
  have hK : D.jW x (b 0) (b 1) (b 0) (b 1) = c := by
    have h := adi (b 0) (b 1) h00 h11 h01
    simpa only [aO.oH, h00, h11, h01,
      mul_one, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one] using h
  have hpair : D.jW x (b 1) (b 0) (b 1) (b 0) = c := by
    rw [D.awa, D.ayW, neg_neg]
    exact hK
  have asQ (i j : Fin 2) : D.e4 x (b i) (b j) = c * g.inner x (b i) (b j) := by
    rw [M13.cPb D x b, Fin.sum_univ_two, hinner]
    fin_cases i <;> fin_cases j <;>
      simp [D.cec, D.cGe, hK, hpair]
  have hu : (b.repr u) 0 • b 0 + (b.repr u) 1 • b 1 = u := by
    simpa only [Fin.sum_univ_two] using b.sum_repr u
  have hv : (b.repr v) 0 • b 0 + (b.repr v) 1 • b 1 = v := by
    simpa only [Fin.sum_univ_two] using b.sum_repr v
  rw [← hu, ← hv]
  change M13.a9V D x _ _ = _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    add_apply, smul_apply, smul_eq_mul, M13.cGF, asQ]
  ring
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter Set
open scoped Topology
theorem w2P
    {X : Type*} {f f' : X → ℝ → ℝ} {A H : ℝ} (hA : 0 < A) (hH : 0 < H)
    (hpos : ∀ x t, t ∈ Ico 0 1 → 0 < f x t)
    (hderiv : ∀ x t, t ∈ Ico 0 1 → Qp (f x) (f' x t) (Ico 0 1) t)
    (hbound : ∀ x t, t ∈ Ico 0 1 → H ≤ f x t → f' x t ≤ A * (f x t) ^ 2)
    (aBT : ∀ x, Tendsto (f x) (𝓝[<] 1) atTop) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧
      ∀ x t, t ∈ Ico (1 - τ) 1 → (A * (1 - t))⁻¹ ≤ f x t := by
  let τ : ℝ := min (1 / 2) ((A * H)⁻¹ / 2)
  have hτ : 0 < τ := lt_min (by norm_num) (half_pos (inv_pos.mpr (mul_pos hA hH)))
  have e8J : τ ≤ 1 / 2 := min_le_left _ _
  have fEt : A * H * τ ≤ 1 / 2 := by
    calc
      A * H * τ ≤ A * H * ((A * H)⁻¹ / 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_pos hA hH).le
      _ = 1 / 2 := by rw [← mul_div_assoc, mul_inv_cancel₀ (mul_pos hA hH).ne']
  refine ⟨τ, hτ, e8J, ?_⟩
  intro x t ht
  have ht₀ : t ∈ Ico 0 1 := ⟨by linarith [ht.1], ht.2⟩
  apply w2O hA hH
    (hpos x) (hderiv x) (hbound x) (aBT x) ht₀
  have htime : A * H * (1 - t) ≤ A * H * τ :=
    mul_le_mul_of_nonneg_left (by linarith [ht.1]) (mul_pos hA hH).le
  linarith
theorem w2Q
    {X : Type*} {f : X → ℝ → ℝ} {A B τ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hτ : 0 < τ)
    (aBW : ∀ x t, t ∈ Icc 0 (1 - τ) → B ≤ f x t)
    (hfinal : ∀ x t, t ∈ Ico (1 - τ) 1 → (A * (1 - t))⁻¹ ≤ f x t) :
    ∃ c : ℝ, 0 < c ∧ ∀ x t, t ∈ Ico 0 1 → c / (1 - t) ≤ f x t := by
  refine ⟨min A⁻¹ (B * τ), lt_min (inv_pos.mpr hA) (mul_pos hB hτ), ?_⟩
  intro x t ht
  have hden : 0 < 1 - t := sub_pos.mpr ht.2
  by_cases aIB : 1 - τ ≤ t
  · calc
      min A⁻¹ (B * τ) / (1 - t) ≤ A⁻¹ / (1 - t) :=
        div_le_div_of_nonneg_right (min_le_left _ _) hden.le
      _ = (A * (1 - t))⁻¹ := by rw [div_eq_mul_inv, mul_inv]
      _ ≤ f x t := hfinal x t ⟨aIB, ht.2⟩
  · apply le_trans _ (aBW x t ⟨ht.1, (lt_of_not_ge aIB).le⟩)
    apply (div_le_iff₀ hden).2
    exact (min_le_right A⁻¹ (B * τ)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hB.le)
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped ContDiff
namespace PoincareMT.lN.ebR
theorem w5g
    {p velocity a6G : ℝ → ℝ → ℝ} {T K V M N A : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (hV : 0 ≤ V) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hcont : ContinuousOn (Function.uncurry p) (Icc 0 T ×ˢ Ici 0))
    (hs : ∀ t ∈ Icc 0 T, Qg ℝ ∞ (p t))
    (hbound : ∀ t ∈ Icc 0 T, ∀ r ≥ 0, p t r ≤ M)
    (hv : ∀ t ∈ Icc 0 T, ∀ r ≥ 0, |velocity t r| ≤ V)
    (hc : ∀ t ∈ Icc 0 T, ∀ r ≥ 0, a6G t r ≤ K)
    (oC : ∀ r ≥ 0,
      p 0 r ≤ btT N A (4 * N * (N + 1) + 2 * V * N + K) 0 r)
    (htip : ∀ t ∈ Icc 0 T,
      p t 0 ≤ btT N A (4 * N * (N + 1) + 2 * V * N + K) t 0)
    (cf9 : ∀ t ∈ Ioc 0 T, ∀ r > 0,
      Qp (fun s => p s r)
        (deriv (deriv (p t)) r - velocity t r * deriv (p t) r + a6G t r * p t r)
        (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ∀ r ≥ 0,
      p t r ≤ btT N A (4 * N * (N + 1) + 2 * V * N + K) t r := by
  let L := 4 * N * (N + 1) + 2 * V * N + K
  let q := btT N A L
  let w : ℝ → ℝ → ℝ := fun t r => p t r - q t r
  have hqc : Continuous (Function.uncurry q) := by
    have am5 : Continuous (fun z : ℝ × ℝ => 1 + z.2 ^ 2) :=
      continuous_const.add (continuous_snd.pow 2)
    have hlog := am5.log (fun z => by positivity)
    have harg : Continuous (fun z : ℝ × ℝ => L * z.1 - N * Real.log (1 + z.2 ^ 2)) :=
      (continuous_const.mul continuous_fst).sub (continuous_const.mul hlog)
    exact continuous_const.mul (Real.continuous_exp.comp harg)
  have hws (t : ℝ) (ht : t ∈ Icc 0 T) : Qg ℝ ∞ (w t) :=
    (hs t ht).sub (pyJ N A L t)
  have hwb (t : ℝ) (ht : t ∈ Icc 0 T) (r : ℝ) (hr : 0 ≤ r) : w t r ≤ M := by
    have hq := itN (N := N) (L := L) (t := t) (r := r) hA
    have hp := hbound t ht r hr
    dsimp only [w, q]
    linarith only [hq, hp]
  have fVr (r : ℝ) (hr : 0 ≤ r) : w 0 r ≤ 0 := sub_nonpos.mpr (oC r hr)
  have w5h (t : ℝ) (ht : t ∈ Icc 0 T) : w t 0 ≤ 0 := sub_nonpos.mpr (htip t ht)
  have w5i (t : ℝ) (ht : t ∈ Ioc 0 T) (r : ℝ) (hr : 0 < r)
      (hpos : 0 < w t r) :
      ∃ d : ℝ, Qp (fun s => w s r) d (Icc 0 T) t ∧
        d ≤ deriv (deriv (w t)) r + V * |deriv (w t) r| + K * w t r := by
    have aTf : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have hps := hs t aTf
    have hqs := pyJ N A L t
    have fO (z : ℝ) : deriv (fun y => p t y - q t y) z =
        deriv (p t) z - deriv (q t) z :=
      (((hps.differentiable (by simp) z).hasDerivAt).sub
        ((hqs.differentiable (by simp) z).hasDerivAt)).deriv
    have lRQ : deriv (w t) = fun z => deriv (p t) z - deriv (q t) z :=
      funext fO
    have kJ : deriv (deriv (w t)) r =
        deriv (deriv (p t)) r - deriv (deriv (q t)) r := by
      rw [lRQ]
      exact ((((contDiff_infty_iff_deriv.mp hps).2.differentiable (by simp) r).hasDerivAt).sub
        (((contDiff_infty_iff_deriv.mp hqs).2.differentiable (by simp) r).hasDerivAt)).deriv
    have gss := w5f (K := K) (t := t)
      hN hA hV hr.le (hv t aTf r hr.le) (hc t aTf r hr.le)
    have bFa : -velocity t r * deriv (w t) r ≤ V * |deriv (w t) r| := by
      calc
        _ ≤ |-velocity t r * deriv (w t) r| := le_abs_self _
        _ = |velocity t r| * |deriv (w t) r| := by rw [abs_mul, abs_neg]
        _ ≤ V * |deriv (w t) r| :=
          mul_le_mul_of_nonneg_right (hv t aTf r hr.le) (abs_nonneg _)
    have aQ9 := mul_le_mul_of_nonneg_right (hc t aTf r hr.le) hpos.le
    refine ⟨deriv (deriv (p t)) r - velocity t r * deriv (p t) r +
        a6G t r * p t r - L * q t r,
      (cf9 t ht r hr).sub (w5b N A L t r).hasDerivWithinAt, ?_⟩
    rw [kJ, lRQ]
    rw [lRQ] at bFa
    change deriv (deriv (q t)) r - velocity t r * deriv (q t) r +
      a6G t r * q t r ≤ L * q t r at gss
    dsimp only [w] at aQ9 ⊢
    nlinarith only [gss, bFa, aQ9]
  have mK := w5j (w := w) hT hK hV
    (hcont.sub hqc.continuousOn) hws hwb fVr w5h w5i
  intro t ht r hr
  exact sub_nonpos.mp (mK t ht r hr)
theorem lRR (N : ℕ) (A L t r : ℝ) :
    btT N A L t r = A * Real.exp (L * t) / (1 + r ^ 2) ^ N := by
  unfold btT
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by positivity)]
  ring
theorem w4g
    {p velocity a6G : ℝ → ℝ → ℝ} {T K V R : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hcont : ContinuousOn (Function.uncurry p) (Icc 0 T ×ˢ Ici 0))
    (hs : ∀ t ∈ Icc 0 T, Qg ℝ ∞ (p t))
    (hbound : ∀ t ∈ Icc 0 T, ∀ r ≥ 0, p t r ≤ 1)
    (hv : ∀ t ∈ Icc 0 T, ∀ r ≥ 0, |velocity t r| ≤ V)
    (hc : ∀ t ∈ Icc 0 T, ∀ r ≥ 0, a6G t r ≤ K)
    (oC : ∀ r, R ≤ r → p 0 r = 0)
    (cf9 : ∀ t ∈ Ioc 0 T, ∀ r > 0,
      Qp (fun s => p s r)
        (deriv (deriv (p t)) r - velocity t r * deriv (p t) r + a6G t r * p t r)
        (Icc 0 T) t) :
    ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ r ≥ 0,
      (1 + r ^ 2) ^ N * p t r ≤ C := by
  intro N
  let A := (1 + R ^ 2) ^ N
  let L := 4 * (N : ℝ) * (N + 1) + 2 * V * N + K
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hA : 0 < A := by dsimp only [A]; positivity
  have lDY : 1 ≤ A := one_le_pow₀ (by nlinarith only [sq_nonneg R])
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hstart (r : ℝ) (hr : 0 ≤ r) : p 0 r ≤ btT N A L 0 r := by
    by_cases abo : R ≤ r
    · rw [oC r abo]
      exact itN hA.le
    · have hrR : r ≤ R := (lt_of_not_ge abo).le
      have hbase : (1 + r ^ 2) ^ N ≤ A := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith only [hr, hrR]
      have ewG : 1 ≤ btT N A L 0 r := by
        rw [lRR]
        simp only [mul_zero, Real.exp_zero, mul_one]
        exact (one_le_div (by positivity)).mpr hbase
      exact (hbound 0 ⟨le_rfl, hT.le⟩ r hr).trans ewG
  have htip (t : ℝ) (ht : t ∈ Icc 0 T) : p t 0 ≤ btT N A L t 0 := by
    have hexp : 1 ≤ Real.exp (L * t) := Real.one_le_exp_iff.mpr (mul_nonneg hL ht.1)
    have ewG : 1 ≤ btT N A L t 0 := by
      rw [lRR]
      simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, one_pow, div_one] using
        one_le_mul_of_one_le_of_one_le lDY hexp
    exact (hbound t ht 0 le_rfl).trans ewG
  have mK := w5g hT hK hV hN hA.le hcont hs hbound
    hv hc hstart htip cf9
  refine ⟨A * Real.exp (L * T), mul_pos hA (Real.exp_pos _), ?_⟩
  intro t ht r hr
  have hp := mK t ht r hr
  rw [lRR] at hp
  have abK := (le_div_iff₀ (show 0 < (1 + r ^ 2) ^ N by positivity)).mp hp
  have hexp : Real.exp (L * t) ≤ Real.exp (L * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL)
  have htime := mul_le_mul_of_nonneg_left hexp hA.le
  nlinarith only [abK, htime]
end PoincareMT.lN.ebR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.lN.Uniqueness
open M04
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem px4 (g : RiemannianMetric n M) (x : M)
    (u v : Qc (𝓡 n) x) : 0 ≤ aj1 g x u v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hi (a b : Qc (𝓡 n) x) : inner ℝ a b = g.inner x a b := rfl
  exact sub_nonneg.mpr (by
    simpa only [hi, pow_two] using real_inner_mul_inner_self_le u v)
theorem w3N (D : aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hpos : ∀ y ∈ U, ∀ a b : Qc (𝓡 n) y,
      0 ≤ D.jW y a b a b + f y * aj1 g y a b)
    (u v : Qc (𝓡 n) x)
    (aag : D.jW x u v u v + f x * aj1 g x u v = 0) :
    0 ≤ D.agS D.wX x ![u, v, u, v] +
      D.laplacian f x * aj1 g x u v := by
  let S : r6 n M 4 :=
    fun y w => D.wX y w + f y * b5P g y w
  have hR := isSmoothCovariantTensor_riemannEvaluation D
  have hF := w3M
    (eso g) hf
  have hS : vX S := by
    constructor
    · intro y
      obtain ⟨A, hA⟩ := hR.1 y
      obtain ⟨B, hB⟩ := hF.1 y
      exact ⟨A + B, fun w => by simp only [add_apply, ← hA, ← hB]; rfl⟩
    · intro V hV X hX
      exact (hR.2 V hV X hX).add (hF.2 V hV X hX)
  have hpair (a b c d : Qc (𝓡 n) x) :
      S x ![a, b, c, d] = S x ![c, d, a, b] := by
    change D.jW x a b c d + f x *
        (g.inner x a c * g.inner x b d - g.inner x a d * g.inner x b c) =
      D.jW x c d a b + f x *
        (g.inner x c a * g.inner x d b - g.inner x c b * g.inner x d a)
    rw [cf3 D x a b c d,
      g.symm x c a, g.symm x d b, g.symm x c b, g.symm x d a]
    ring
  have hdiag (y : M) (a b : Qc (𝓡 n) y) :
      S y ![a, b, a, b] = D.jW y a b a b + f y * aj1 g y a b := by
    simp only [S, aO.wX, b5P,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, aj1,
      g.symm y b a, pow_two]
  have h := ica D hS hU hx hpair
    (fun y hy a b => by rw [hdiag]; exact hpos y hy a b) u v
    (by rw [hdiag]; exact aag)
  change 0 ≤ D.agS (fun y w =>
    D.wX y w + f y * b5P g y w) x ![u, v, u, v] at h
  rw [hOk D hR hF, w3L D hf] at h
  exact h
theorem w3O
    {gE : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO gE)
    {f : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hf : Qi ℝ ∞ f x)
    (hpos : ∀ᶠ y in 𝓝 x, ∀ a b : Qa ℝ (Fin n),
      0 ≤ D.jW y a b a b + f y * aj1 gE y a b)
    (u v : Qa ℝ (Fin n))
    (aag : D.jW x u v u v + f x * aj1 gE x u v = 0) :
    0 ≤ D.agS D.wX x ![u, v, u, v] +
      D.laplacian f x * aj1 gE x u v := by
  let a := D.agS D.wX x ![u, v, u, v] +
    D.laplacian f x * aj1 gE x u v
  let b := aj1 gE x u v
  have hb : 0 ≤ b := px4 gE x u v
  by_contra hbad
  have ha : a < 0 := lt_of_not_ge hbad
  let δ := -a / (2 * (b + 1))
  have hδ : 0 < δ := div_pos (neg_pos.mpr ha) (by positivity)
  obtain ⟨q, hq, ayF, j4, ab7⟩ := w3P D hf hδ
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp (hpos.and j4)
  have hshift : ∀ y ∈ U, ∀ c d : Qc (𝓡 n) y,
      0 ≤ D.jW y c d c d + q y * aj1 gE y c d := by
    intro y hy c d
    exact ((hUsub hy).1 c d).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (hUsub hy).2 (px4 gE y c d)))
  have h := w3N D
    (contMDiff_iff_contDiff.mpr hq) hU hxU hshift u v (by rw [ayF]; exact aag)
  have hbound := mul_le_mul_of_nonneg_right ab7 hb
  have c0C : 2 * δ * (b + 1) = -a := by
    dsimp only [δ]
    field_simp
  change 0 ≤ D.agS D.wX x ![u, v, u, v] +
    D.laplacian q x * b at h
  change D.laplacian q x * b ≤ (D.laplacian f x + δ) * b at hbound
  have he : D.agS D.wX x ![u, v, u, v] +
      D.laplacian f x * b = a := rfl
  nlinarith
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.Uniqueness
theorem xex
    (g : RiemannianMetric 3 cZ) (D : aO g)
    (hcomplete : mC g) (p : cZ) :
    ∃ u : cZ → ℝ,
      Qh (𝓡 3) 𝓘(ℝ, ℝ) ∞ u p ∧ u p = 0 ∧
      (∀ᶠ y in 𝓝 p, (g.edist p y).toReal ^ 2 ≤ u y) ∧ D.laplacian u p = 6 := by
  let c := extChartAt (𝓡 3) p
  let B := g.c7 c.symm
  let V := {v : cZ | Real.sqrt (B (c p) v v) < 1}
  have hV : IsOpen V := by
    apply isOpen_lt _ continuous_const
    exact Real.continuous_sqrt.comp
      ((continuous_const.clm_apply continuous_id).clm_apply continuous_id)
  have h0V : (0 : cZ) ∈ V := by simp [V]
  have hcompact := Proofs.M09.bri g hcomplete p 1
  obtain ⟨e, he, he0, cyD, arf⟩ :=
    g.kOo p (R := 1) (by norm_num) hcompact
  change ContMDiffOn (𝓡 3) (𝓡 3) ∞ e V at he
  change HasFDerivAt e (ContinuousLinearMap.id ℝ cZ) 0 at cyD
  have bZ3 : Qi ℝ ∞ e 0 :=
    contMDiffAt_iff_contDiffAt.mp (he.contMDiffAt (hV.mem_nhds h0V))
  let H := bZ3.toOpenPartialHomeomorph e
    (f' := ContinuousLinearEquiv.refl ℝ cZ) cyD (by simp)
  have h0H : (0 : cZ) ∈ H.source :=
    bZ3.mem_toOpenPartialHomeomorph_source
      (f' := ContinuousLinearEquiv.refl ℝ cZ) cyD (by simp)
  have hpH : p ∈ H.target := by
    rw [← he0]
    exact H.map_source h0H
  have hzero : H.symm p = 0 := by
    rw [← he0]
    exact H.left_inv h0H
  have hEH : HasFDerivAt H
      (ContinuousLinearEquiv.refl ℝ cZ).toContinuousLinearMap
      (H.symm p) := by
    change HasFDerivAt e (ContinuousLinearMap.id ℝ cZ) (H.symm p)
    rw [hzero]
    exact cyD
  have hInv : HasFDerivAt H.symm (ContinuousLinearMap.id ℝ cZ) p := by
    exact H.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℝ cZ) hpH hEH
  have lTF : Qi ℝ ∞ H.symm p := by
    apply H.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℝ cZ) hpH hEH
    change ContDiffAt ℝ ∞ e (H.symm p)
    rw [hzero]
    exact bZ3
  let u : cZ → ℝ := fun y => g.jd p (H.symm y) (H.symm y)
  have hu : Qi ℝ ∞ u p :=
    (contDiffAt_const.clm_apply lTF).clm_apply lTF
  refine ⟨u, contMDiffAt_iff_contDiffAt.mpr hu, ?_, ?_, ?_⟩
  · simp [u, hzero]
  · have xeE : ∀ᶠ y in 𝓝 p, H.symm y ∈ V :=
      hInv.continuousAt.preimage_mem_nhds (by simpa only [hzero] using hV.mem_nhds h0V)
    filter_upwards [xeE, H.open_target.mem_nhds hpH] with y hy hyH
    obtain ⟨_, _, _, _, _, _, _, hdist⟩ := arf (H.symm y) hy
    have hright : e (H.symm y) = y := H.right_inv hyH
    rw [hright] at hdist
    have hB : B (c p) (H.symm y) (H.symm y) = g.inner p (H.symm y) (H.symm y) := by
      exact RiemannianMetric.bHH g p _ _
    change g.edist p y ≤ ENNReal.ofReal (Real.sqrt (B (c p) (H.symm y) (H.symm y))) at hdist
    rw [hB] at hdist
    have hnonneg : 0 ≤ g.inner p (H.symm y) (H.symm y) := by
      by_cases hz : H.symm y = 0
      · simp [hz]
      · exact (g.pos p _ hz).le
    have hh := ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hdist
    have hs := (sq_le_sq₀ ENNReal.toReal_nonneg (Real.sqrt_nonneg _)).mpr hh
    rw [Real.sq_sqrt hnonneg] at hs
    exact hs
  · exact xeF D lTF hzero hInv
end PoincareMT.lN.Uniqueness
end
section
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
local notation "Proofs.M03.contMDiffOn_family_metric_pair" => PoincareMT.bY.Local.contMDiffOn_family_metric_pair
local notation "Proofs.M03.contMDiffOn_connection_family_apply" => PoincareMT.bY.Local.contMDiffOn_connection_family_apply
local notation "M04.contMDiffOn_flow_ricciEvaluation" => PoincareMT.aaH.contMDiffOn_flow_ricciEvaluation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness.bkf
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
theorem w4L {J : Set ℝ} (F : bY n V J)
    (u v : V) : Qm ℝ ∞
      (fun p : ℝ × V => (F.metric p.1).inner p.2 u v) (J ×ˢ univ) := by
  have hu := jRU
    (contDiff_const (c := u) : Qg ℝ ∞ (fun _ : V => u))
  have hv := jRU
    (contDiff_const (c := v) : Qg ℝ ∞ (fun _ : V => v))
  have h := Proofs.M03.contMDiffOn_family_metric_pair (U := univ) F.smooth _ _
    hu.contMDiffOn hv.contMDiffOn
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffOn
theorem w4O {J : Set ℝ} (F : bY n V J)
    (u v : V) : Qm ℝ ∞
      (fun p : ℝ × V => (F.connection p.1).e4 p.2 u v) (J ×ˢ univ) := by
  let X : Fin 2 → V → V := ![fun _ => u, fun _ => v]
  have hX (i : Fin 2) : Qo (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x => Bundle.TotalSpace.mk' V x (E := Qc (𝓡 n)) (X i x)) univ := by
    fin_cases i
    · exact (jRU (contDiff_const (c := u))).contMDiffOn
    · exact (jRU (contDiff_const (c := v))).contMDiffOn
  have h := M04.contMDiffOn_flow_ricciEvaluation F isOpen_univ hX
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffOn
end PoincareMT.lN.Uniqueness.bkf
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Matrix
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e (i : Fin 3) : cZ := EuclideanSpace.single i 1
theorem gGs (s : ℝ) :
    aav (bTZ s) (e 0) = Real.cos s • e 0 + Real.sin s • e 1 := by
  ext i
  fin_cases i <;>
    simp [aav, bTZ, e, EuclideanSpace.single,
      dotProduct]
theorem jRb (s : ℝ) :
    aav (bTZ s) (e 1) = -Real.sin s • e 0 + Real.cos s • e 1 := by
  ext i
  fin_cases i <;>
    simp [aav, bTZ, e, EuclideanSpace.single,
      dotProduct]
theorem itM (s : ℝ) :
    aav (bTZ s) (e 2) = e 2 := by
  ext i
  fin_cases i <;>
    simp [aav, bTZ, e, EuclideanSpace.single,
      dotProduct]
theorem pyF (s r : ℝ) :
    aav (bTZ s) (r • e 2) = r • e 2 := by
  change Matrix.toEuclideanLin (bTZ s).1 (r • e 2) = _
  rw [map_smul]
  exact congrArg (r • ·) (itM s)
noncomputable def ai8
    (g : RiemannianMetric 3 cZ) (r : ℝ) : ℝ :=
  g.inner (r • e 2) (e 2) (e 2)
noncomputable def aEZ
    (g : RiemannianMetric 3 cZ) (r : ℝ) : ℝ :=
  g.inner (r • e 2) (e 0) (e 0)
theorem eUk
    (g : RiemannianMetric 3 cZ)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    (r : ℝ) (u v : cZ) :
    g.inner (r • e 2) u v =
      aEZ g r * (u 0 * v 0 + u 1 * v 1) +
        ai8 g r * (u 2 * v 2) := by
  let p := r • e 2
  have alH (s : ℝ) (a b : cZ) :
      g.inner p (aav (bTZ s) a)
        (aav (bTZ s) b) = g.inner p a b := by
    have h := nY (bTZ s) p a b
    rw [cJG] at h
    change g.inner (aav (bTZ s) (r • e 2))
      (aav (bTZ s) a)
      (aav (bTZ s) b) = _ at h
    rw [pyF] at h
    exact h
  have h20 : g.inner p (e 2) (e 0) = 0 := by
    have h := alH Real.pi (e 2) (e 0)
    simp only [itM, gGs, Real.cos_pi, Real.sin_pi,
      neg_one_smul, zero_smul, add_zero, map_neg] at h
    linarith only [h]
  have h21 : g.inner p (e 2) (e 1) = 0 := by
    have h := alH Real.pi (e 2) (e 1)
    simp only [itM, jRb, Real.cos_pi, Real.sin_pi,
      neg_zero, zero_smul, neg_one_smul, zero_add, map_neg] at h
    linarith only [h]
  have h01 : g.inner p (e 0) (e 1) = 0 := by
    have h := alH (Real.pi / 2) (e 0) (e 1)
    simp only [gGs, jRb, Real.cos_pi_div_two,
      Real.sin_pi_div_two, zero_smul, one_smul, zero_add, neg_one_smul, add_zero,
      map_neg, g.symm p (e 1) (e 0)] at h
    linarith only [h]
  have h11 : g.inner p (e 1) (e 1) = g.inner p (e 0) (e 0) := by
    have h := alH (Real.pi / 2) (e 0) (e 0)
    simpa only [gGs, Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_smul, one_smul, zero_add] using h
  have h02 : g.inner p (e 0) (e 2) = 0 := (g.symm p _ _).trans h20
  have h12 : g.inner p (e 1) (e 2) = 0 := (g.symm p _ _).trans h21
  have h10 : g.inner p (e 1) (e 0) = 0 := (g.symm p _ _).trans h01
  have hexp (a : cZ) : a = a 0 • e 0 + a 1 • e 1 + a 2 • e 2 := by
    ext i
    fin_cases i <;> simp [e, EuclideanSpace.single]
  calc
    _ = g.inner p (u 0 • e 0 + u 1 • e 1 + u 2 • e 2)
          (v 0 • e 0 + v 1 • e 1 + v 2 • e 2) := by
      rw [← hexp u, ← hexp v]
    _ = _ := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        h20, h21, h01, h02, h12, h10, h11, mul_zero, zero_add, add_zero]
      change _ = g.inner p (e 0) (e 0) * _ + g.inner p (e 2) (e 2) * _
      ring
theorem az8 (g : RiemannianMetric 3 cZ) (r : ℝ) :
    0 < ai8 g r := by
  apply g.pos
  intro h
  have hh := congrArg (fun v : cZ => v 2) h
  simp [e, EuclideanSpace.single] at hh
theorem a1W (g : RiemannianMetric 3 cZ) (r : ℝ) :
    0 < aEZ g r := by
  apply g.pos
  intro h
  have hh := congrArg (fun v : cZ => v 0) h
  simp [e, EuclideanSpace.single] at hh
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.Uniqueness
noncomputable def bAZ {g₀ : k5}
    (G : ao0 g₀) (p : cZ)
    (t : ℝ) (x : cZ) : ℝ :=
  1 + ((G.flow.metric t).edist p x).toReal ^ 2
theorem pBg
    {g₀ : k5} (G : ao0 g₀)
    {T K : ℝ} (hT : T < G.lifetime) (hK : 0 ≤ K)
    (hRm : ∀ t ∈ Icc 0 T, ∀ x : cZ,
      (G.flow.connection t).iQ x ≤ K)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t)
    (p q : cZ) :
    ((G.flow.metric s).edist p q).toReal ≤
      Real.exp (3 * K * (t - s)) * ((G.flow.metric t).edist p q).toReal := by
  have hnorm (x : cZ) (v : Qc (𝓡 3) x) :
      (G.flow.metric s).cV x v ≤
        Real.exp (3 * K * (t - s)) * (G.flow.metric t).cV x v := by
    have h := (M04.tangentNorm_comparison_at_of_curvature_bound G.flow
      ⟨hs.1, hs.2.trans_lt hT⟩ ⟨ht.1, ht.2.trans_lt hT⟩ hst hK x
      (fun τ hτ => hRm τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩ x) v).1
    have he : Real.exp (3 * K * (t - s)) * Real.exp (-3 * K * (t - s)) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1
      congr 1
      ring
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (3 * K * (t - s))).le
    simpa only [Nat.cast_ofNat, ← mul_assoc, he, one_mul] using hh
  have hdist := RiemannianMetric.pyu
    (G.flow.metric t) (G.flow.metric s) (Real.exp_pos (3 * K * (t - s))) hnorm p q
  have hfin := (G.flow.metric t).edist_ne_top p q
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hdist
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using hreal
theorem xew
    (P : kD.{0}) {g₀ : k5}
    (G : ao0 g₀) {T : ℝ} (hT : 0 ≤ T) (aFN : T < G.lifetime) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ∈ Icc 0 T, ∀ p q : cZ,
        0 < ((G.flow.metric t).edist p q).toReal → ∀ ε > 0,
        ∃ ψ : ℝ → cZ → ℝ, ∃ v : ℝ,
          Qh (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ t) q ∧
          ψ t q = bAZ G p t q ∧
          (∀ᶠ y in 𝓝 q, bAZ G p t y ≤ ψ t y) ∧
          (∀ s ∈ Icc 0 t, bAZ G p s q ≤ ψ s q) ∧
          HasDerivAt (fun s => ψ s q) v t ∧
          -(12 * K + 8) * bAZ G p t q - ε ≤
            v - (G.flow.connection t).laplacian (ψ t) q := by
  obtain ⟨K, hK, hbound⟩ := G.bf1 T hT aFN
  have hRm (t : ℝ) (ht : t ∈ Icc 0 T) (x : cZ) :
      (G.flow.connection t).iQ x ≤ K :=
    (le_abs_self _).trans (hbound t ht x)
  refine ⟨K, hK, ?_⟩
  intro t ht p q hd ε hε
  let d := ((G.flow.metric t).edist p q).toReal
  have hd' : 0 < d := hd
  have hfin := (G.flow.metric t).edist_ne_top p q
  have hq : q ∈ (G.flow.metric t).ball p (d + 1) := by
    change (G.flow.metric t).edist p q < ENNReal.ofReal (d + 1)
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < d + 1)).mpr (by dsimp [d]; linarith)
  have hcompact := Proofs.M09.bri
    (G.flow.metric t) (G.complete P ⟨ht.1, ht.2.trans_lt aFN⟩) p (d + 1)
  obtain ⟨U, u, hU, hqU, hu, huq, j4, oR, ab7⟩ :=
    M04.liC (G.flow.connection t) p q (d + 1) K
      hcompact hq hd hK (fun y _ => hRm t ht y) (ε / (2 * d)) (by positivity)
  let ψ : ℝ → cZ → ℝ := fun s y =>
    1 + (Real.exp (3 * K * (t - s)) * u y) ^ 2
  have hψt : ψ t = fun y => 1 + (u y) ^ 2 := by
    funext y
    simp [ψ]
  have pBj := hu.contMDiffAt (hU.mem_nhds hqU)
  have hup : ∀ᶠ y in 𝓝 q, 0 < u y := pBj.continuousAt.eventually
    (lt_mem_nhds (by simpa only [huq] using hd))
  have oD : ∀ᶠ y in 𝓝 q, bAZ G p t y ≤ ψ t y := by
    filter_upwards [hU.mem_nhds hqU, hup] with y hy hyp
    rw [hψt]
    have hh := ENNReal.toReal_le_of_le_ofReal hyp.le (j4 y hy)
    exact add_le_add (le_refl 1) (sq_le_sq₀ ENNReal.toReal_nonneg hyp.le |>.mpr hh)
  have htime : ∀ s ∈ Icc 0 t, bAZ G p s q ≤ ψ s q := by
    intro s hs
    have hh := pBg G aFN hK hRm
      ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2 p q
    have hnonneg : 0 ≤ Real.exp (3 * K * (t - s)) * u q := by rw [huq]; positivity
    change 1 + _ ^ 2 ≤ 1 + _ ^ 2
    apply add_le_add le_rfl
    apply (sq_le_sq₀ ENNReal.toReal_nonneg hnonneg).mpr
    simpa only [huq] using hh
  have he : HasDerivAt (fun s : ℝ => Real.exp (3 * K * (t - s))) (-3 * K) t := by
    convert! (((hasDerivAt_const t t).sub (hasDerivAt_id t)).const_mul (3 * K)).exp using 1
    simp
  have hderiv : HasDerivAt (fun s => ψ s q) (-6 * K * d ^ 2) t := by
    convert! ((he.mul_const (u q)).pow 2).const_add 1 using 1
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul, huq]
    dsimp only [d]
    ring
  let φ : ℝ → ℝ := fun z => 1 + z ^ 2
  have hφ : Qg ℝ ∞ φ := contDiff_const.add (contDiff_id.pow 2)
  have hφd : deriv φ = fun z => 2 * z := by
    funext z
    have hh : HasDerivAt φ (2 * z) z := by
      convert! ((hasDerivAt_id z).pow 2).const_add 1 using 1
      simp
    exact hh.deriv
  have xeG : deriv (deriv φ) (u q) = 2 := by rw [hφd]; simp
  have xeH : (G.flow.connection t).laplacian (ψ t) q =
      2 * d * (G.flow.connection t).laplacian u q +
        2 * M04.aOX (G.flow.metric t) u q := by
    rw [hψt]
    change (G.flow.connection t).laplacian (fun y => φ (u y)) q = _
    rw [M04.c7B (G.flow.connection t) hU hu hφ hqU, xeG, hφd, huq]
  have cyd : 2 * d * (ε / (2 * d)) = ε :=
    mul_div_cancel₀ ε (mul_ne_zero two_ne_zero hd'.ne')
  have afdz : (G.flow.connection t).laplacian (ψ t) q ≤ 8 + 6 * K * d ^ 2 + ε := by
    rw [xeH]
    have hh := mul_le_mul_of_nonneg_left ab7 (by positivity : 0 ≤ 2 * d)
    have b4M : 2 * d * ((3 : ℝ) / d + 3 * K * d + ε / (2 * d)) =
        6 + 6 * K * d ^ 2 + ε := by
      rw [mul_add, mul_add, cyd]
      field_simp [hd'.ne']
      ring
    change 2 * d * (G.flow.connection t).laplacian u q ≤
      2 * d * (3 / d + 3 * K * d + ε / (2 * d)) at hh
    rw [b4M] at hh
    nlinarith [oR]
  refine ⟨ψ, -6 * K * d ^ 2, ?_, ?_, oD, htime, hderiv, ?_⟩
  · rw [hψt]
    exact contMDiffAt_const.add (pBj.pow 2)
  · simp only [hψt, huq, bAZ]
  · change -(12 * K + 8) * (1 + d ^ 2) - ε ≤ _
    nlinarith [sq_nonneg d]
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem jni
    {g : RiemannianMetric 3 cZ} (D : aO g)
    {f h : cZ → ℝ} {x : cZ}
    (hf : Qi ℝ ∞ f x) (hh : Qi ℝ ∞ h x)
    (v w : cZ) :
    D.k8 (fun y => f y + h y) x v w =
      D.k8 f x v w + D.k8 h x v w := by
  have fO : fderiv ℝ (fun y => f y + h y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y + fderiv ℝ h y) := by
    filter_upwards [(hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      (hh.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hyf hyh
    exact (hyf.differentiableAt (by simp)).hasFDerivAt.add
      (hyh.differentiableAt (by simp)).hasFDerivAt |>.fderiv
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.add
    ((hh.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt (fun y => fderiv ℝ f y + fderiv ℝ h y) _ x at hd
  rw [D.cOA (hf.add hh),
    D.cOA hf, D.cOA hh,
    fO.fderiv_eq, hd.fderiv, fO.eq_of_nhds]
  simp only [add_apply]
  ring
theorem pBi
    {g : RiemannianMetric 3 cZ} (D : aO g)
    {f h : cZ → ℝ} {x : cZ}
    (hf : Qh (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x)
    (hh : Qh (𝓡 3) 𝓘(ℝ, ℝ) ∞ h x) :
    D.laplacian (fun y => f y + h y) x = D.laplacian f x + D.laplacian h x := by
  simp only [aO.laplacian,
    jni D (contMDiffAt_iff_contDiffAt.mp hf) (contMDiffAt_iff_contDiffAt.mp hh),
    Finset.sum_add_distrib]
theorem eob
    {g : RiemannianMetric 3 cZ} (D : aO g)
    {f : cZ → ℝ} {x : cZ}
    (hf : Qh (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x) (c : ℝ) :
    D.laplacian (fun y => c + f y) x = D.laplacian f x := by
  rw [pBi D contMDiffAt_const hf, M10.flT, zero_add]
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
private theorem sNy {d : ℕ}
    (F : ℕ → aW → Qa ℝ (Fin d)) (a : aW)
    {t : ℝ} (ht : 0 < t)
    (heq : EquicontinuousAt (fun j z =>
      (F j (a + t • z), fderiv ℝ (fun y => F j (a + t • y)) z)) 0) :
    EquicontinuousAt (fun j z => (F j z, fderiv ℝ (F j) z)) a := by
  let B := max 1 t⁻¹
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let q := fun x : aW => t⁻¹ • (x - a)
  have hq : Tendsto q (𝓝 a) (𝓝 0) := by
    have hc : Continuous q := by dsimp only [q]; fun_prop
    simpa only [q, sub_self, smul_zero] using hc.tendsto a
  apply Metric.equicontinuousAt_iff_right.mpr
  intro epsilon hepsilon
  filter_upwards [hq.eventually (Metric.equicontinuousAt_iff_right.mp heq
    (epsilon / B) (div_pos hepsilon hB))] with x hx
  intro j
  have hid : a + t • q x = x := by dsimp only [q]; simp [smul_smul, ht.ne']
  have h := hx j
  simp only [smul_zero, add_zero, dxz, hid, Prod.dist_eq] at h
  have hv : dist (F j a) (F j x) < epsilon / B := (max_lt_iff.mp h).1
  have hd : dist (t • fderiv ℝ (F j) a) (t • fderiv ℝ (F j) x) < epsilon / B :=
    (max_lt_iff.mp h).2
  have hv' : dist (F j a) (F j x) < epsilon := by
    have hEB : epsilon / B ≤ epsilon := (div_le_self hepsilon.le (le_max_left _ _))
    exact hv.trans_le hEB
  have hd' : dist (fderiv ℝ (F j) a) (fderiv ℝ (F j) x) < epsilon := by
    have he : dist (fderiv ℝ (F j) a) (fderiv ℝ (F j) x) =
        t⁻¹ * dist (t • fderiv ℝ (F j) a) (t • fderiv ℝ (F j) x) := by
      rw [dist_eq_norm, dist_eq_norm,
        ← smul_sub t (fderiv ℝ (F j) a) (fderiv ℝ (F j) x),
        norm_smul, Real.norm_of_nonneg ht.le]
      field_simp
    rw [he]
    calc
      _ ≤ B * dist (t • fderiv ℝ (F j) a) (t • fderiv ℝ (F j) x) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
      _ < B * (epsilon / B) := mul_lt_mul_of_pos_left hd hB
      _ = epsilon := by field_simp
  exact max_lt hv' hd'
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
set_option maxHeartbeats 3200000 in
theorem sNv
    (g : RiemannianMetric n M) {d : ℕ} (e : M → EuclideanSpace ℝ (Fin d))
    (he : ContMDiff (𝓡 n) (𝓡 d) ∞ e) (yA : aKE (n := n) e)
    (alpha : ℕ → ℝ) (f : ℕ → aZ → M)
    (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (ha : Tendsto alpha atTop (𝓝 1)) (har : ∀ j, 1 ≤ alpha j ∧ alpha j ≤ 2)
    (heq : ∀ j, dxD g (alpha j) (f j))
    (center : ℕ → aZ) (scale : ℕ → ℝ)
    (hs : ∀ j, 0 < scale j ∧ scale j ≤ 1)
    (v0 : C(aW, M)) {C : ℝ} (hC : 0 ≤ C)
    (hlim : Tendsto (fun j => (⟨(fun z =>
        f j ((chartAt aW (center j)).symm (scale j • z))),
      ((hf j).comp ((aTh (center j)).comp
        (contDiff_id.const_smul (scale j)).contMDiff)).continuous⟩ : C(aW, M)))
      atTop (𝓝 v0))
    (oR : ∀ j z, ‖fderiv ℝ
      (fun y => e (f j ((chartAt aW (center j)).symm (scale j • y)))) z‖ ≤ C) :
    let v := fun j z => f j ((chartAt aW (center j)).symm (scale j • z))
    Equicontinuous (fun j z => (e (v j z), fderiv ℝ (e ∘ v j) z)) := by
  let v := fun j z => f j ((chartAt aW (center j)).symm (scale j • z))
  have hv (j : ℕ) : ContMDiff (𝓡 2) (𝓡 n) ∞ (v j) :=
    (hf j).comp ((aTh (center j)).comp
      (contDiff_id.const_smul (scale j)).contMDiff)
  change Equicontinuous (fun j z => (e (v j z), fderiv ℝ (e ∘ v j) z))
  intro a
  obtain ⟨p, L, r, t, N, A, F, hr, ht, hA, hF, hKt, lC, hU, nQ, hsource, hres⟩ :=
    sNx g e he yA alpha f hf ha har heq center scale hs
      v0 hC hlim oR a
  let K := Metric.closedBall ((extChartAt (𝓡 n) p) (v0 a)) r
  let U := fun j z => L (e (v (j + N) (a + t • z)))
  let lambda := fun j z => alG (scale (j + N) • (a + t • z))
  let rho := fun j => scale (j + N) * t
  let c := fun j => alpha (j + N) - 1
  let source := fun j => faj g p (U j) (lambda j) (rho j) (c j)
  have himage (z : aW) (hz : z ∈ Metric.closedBall (0 : aW) 2) :
      a + t • z ∈ Metric.closedBall a (4 * t) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le]
    have hzn : ‖z‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    nlinarith [norm_nonneg z]
  have htarget (j : ℕ) : MapsTo (U j) (Metric.ball (0 : aW) 2) K := by
    intro z hz
    have h := lC j (a + t • z) (himage z (Metric.ball_subset_closedBall hz))
    change L (e (v (j + N) (a + t • z))) ∈ K
    have hx : L (e (v (j + N) (a + t • z))) =
        (extChartAt (𝓡 n) p) (v (j + N) (a + t • z)) := h.2.2.self_of_nhds
    rw [hx]
    exact h.2.1
  have hsc (j : ℕ) : ContinuousOn (source j) (Metric.ball (0 : aW) 2) := by
    apply sM8 g p (U j) (lambda j) Metric.isOpen_ball
      (isCompact_closedBall _ _) hKt (hU j)
      (buW.1.comp
        ((contDiff_const.add (contDiff_id.const_smul t)).const_smul (scale (j + N))))
      (htarget j) (fun x _ => buW.2 _)
      (mul_pos (hs (j + N)).1 ht)
  obtain ⟨delta, B, hdelta, hB, hmod⟩ := sM7
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hres delta hdelta)
  have aru (j : ℕ) (z : aW) (hz : z ∈ Metric.closedBall (0 : aW) (1 / 4))
      (i : Fin 2) :
      ‖fderiv ℝ (U (j + N1)) z (b i) - fderiv ℝ (U (j + N1)) 0 (b i)‖ ≤
        (B * (A + F)) * Real.sqrt (Real.sqrt (dist z 0)) :=
    hmod n A F hA hF (U (j + N1)) (source (j + N1)) (hU (j + N1)) (hsc (j + N1))
      (nQ (j + N1)) (hsource (j + N1)) (hN1 (j + N1) (Nat.le_add_left _ _))
      i z hz 0 (Metric.mem_closedBall_self (by norm_num))
  let W := fun j z => v (j + N1 + N) (a + t • z)
  have hW (j : ℕ) : ContMDiff (𝓡 2) (𝓡 n) ∞ (W j) :=
    (hv (j + N1 + N)).comp (contDiff_const.add (contDiff_id.const_smul t)).contMDiff
  have sNz (j : ℕ) (z : aW) : ‖fderiv ℝ (e ∘ W j) z‖ ≤ t * C := by
    change ‖fderiv ℝ (fun y => (e ∘ v (j + N1 + N)) (a + t • y)) z‖ ≤ _
    rw [dxz, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (oR _ _) ht.le
  have kLW (j : ℕ) (z : aW) (hz : z ∈ Metric.closedBall (0 : aW) (1 / 4)) :
      W j z ∈ (extChartAt (𝓡 n) p).source ∧ (extChartAt (𝓡 n) p) (W j z) ∈ K ∧
      (fun q => L (e q)) =ᶠ[𝓝 (W j z)] extChartAt (𝓡 n) p :=
    lC (j + N1) (a + t • z) (himage z ((Metric.closedBall_subset_closedBall (by norm_num)) hz))
  have abK : EquicontinuousAt (fun j z => (e (W j z), fderiv ℝ (e ∘ W j) z)) 0 := by
    apply sM5 e he W hW p L (isCompact_closedBall _ _)
      hKt 0 (by norm_num : (0 : ℝ) < 1 / 4) (mul_nonneg ht.le hC)
      (mul_nonneg hB.le (add_nonneg hA hF)) kLW sNz
    exact aru
  have htail : EquicontinuousAt (fun j z =>
      (e (v (j + (N1 + N)) z), fderiv ℝ (e ∘ v (j + (N1 + N))) z)) a := by
    simpa only [Nat.add_assoc, W, Function.comp_def] using
      sNy (fun j => e ∘ v (j + N1 + N)) a ht abK
  apply sM4 _ a (N1 + N) _ htail
  intro j
  have hc := contMDiff_iff_contDiff.mp (he.comp (hv j))
  exact hc.continuous.continuousAt.prodMk (hc.continuous_fderiv (by simp)).continuousAt
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Topology ContDiff ENNReal Convolution
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem bxA {E : Type*} [Qe E]
    {f : Plane → E} {a : Plane} {r : ℝ} {p : ℝ≥0∞}
    (hf : ContinuousOn f (Metric.closedBall a r)) :
    MemLp f p (volume.restrict (Metric.ball a r)) := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball a r)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (Metric.ball a r) < ⊤)⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn hf
  apply (memLp_const C).of_le
    ((hf.mono Metric.ball_subset_closedBall).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact (hC x (Metric.ball_subset_closedBall hx)).trans (le_abs_self C)
theorem sMv {m : ℕ}
    {F : Qa ℝ (Fin m) → ℝ} (hF : Qg ℝ 1 F)
    {C : ℝ} (hC : 0 < C)
    (hDF : ∀ y, ‖fderiv ℝ F y‖ ≤ C * (1 + ‖y‖ ^ 2)) (y : Qa ℝ (Fin m)) :
    ‖F y‖ ≤ (C + ‖F 0‖ + 1) * (1 + ‖y‖ ^ 4) := by
  have hc := convex_closedBall (0 : Qa ℝ (Fin m)) ‖y‖
  have h := hc.norm_image_sub_le_of_norm_fderiv_le
      (x := 0) (y := y) (C := C * (1 + ‖y‖ ^ 2))
      (fun x _ => hF.differentiable (by norm_num) x)
      (fun x hx => (hDF x).trans (mul_le_mul_of_nonneg_left (by
        have hx' : ‖x‖ ≤ ‖y‖ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
        nlinarith [norm_nonneg x, norm_nonneg y]) hC.le))
      (Metric.mem_closedBall.mpr (by simp))
      (Metric.mem_closedBall.mpr (by simp))
  simp only [sub_zero] at h
  have hp : ‖y‖ + ‖y‖ ^ 3 ≤ 1 + ‖y‖ ^ 4 := by
    nlinarith only [mul_nonneg (sq_nonneg (‖y‖ - 1))
      (by positivity : 0 ≤ ‖y‖ ^ 2 + ‖y‖ + 1)]
  have hn : ‖F y‖ ≤ ‖F y - F 0‖ + ‖F 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (F y - F 0) (F 0)
  nlinarith [mul_nonneg (norm_nonneg (F 0)) (pow_nonneg (norm_nonneg y) 4),
    mul_le_mul_of_nonneg_left hp hC.le]
private theorem nUe {m : ℕ} {p : ℝ≥0∞} {O : Set Plane}
    (hO : MeasurableSet O) {v : ℕ → Plane → Qa ℝ (Fin m)}
    {u U : Plane → Qa ℝ (Fin m)} (he : EqOn U u O)
    (hlim : Tendsto (fun j => eLpNorm (v j - U) p volume) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (v j - u) p (volume.restrict O)) atTop (𝓝 0) := by
  have hb (j : ℕ) : eLpNorm (v j - u) p (volume.restrict O) ≤
      eLpNorm (v j - U) p volume := by
    calc
      _ = eLpNorm (v j - U) p (volume.restrict O) := eLpNorm_congr_ae (by
        filter_upwards [ae_restrict_mem hO] with x hx
        simp only [Pi.sub_apply, he hx])
      _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hb
theorem gmB {m : ℕ}
    {u : Plane → Qa ℝ (Fin m)}
    {W : Fin 2 → Plane → Qa ℝ (Fin m)} {a : Plane} {R r : ℝ}
    (_hr : 0 < r) (hrR : r < R)
    (hu : MemLp u 4 (volume.restrict (Metric.ball a R)))
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict (Metric.ball a R)))
    (hw : ∀ i b, aaK i (fun x => W i x b) (fun x => u x b)
      (Metric.ball a R))
    {F : Qa ℝ (Fin m) → ℝ} (hF : Qg ℝ 1 F)
    {C : ℝ} (hC : 0 < C) (hDF : ∀ y, ‖fderiv ℝ F y‖ ≤ C * (1 + ‖y‖ ^ 2))
    (i : Fin 2) :
    aaK i (fun x => fderiv ℝ F (u x) (W i x))
      (fun x => F (u x)) (Metric.ball a r) := by
  let O : Set Plane := Metric.ball a R
  let I : Set Plane := Metric.ball a r
  let U : Plane → Qa ℝ (Fin m) := O.indicator u
  let Q : Plane → Qa ℝ (Fin m) := O.indicator (W i)
  have hU : MemLp U 4 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr hu
  have hQ : MemLp Q 2 volume :=
    (memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet).mpr (hW i)
  have hUl : LocallyIntegrable U volume := hU.locallyIntegrable (by norm_num)
  have hQl : LocallyIntegrable Q volume := hQ.locallyIntegrable (by norm_num)
  let ε : ℕ → ℝ := fun j => ((R - r) / 4) * (1 / 2 : ℝ) ^ j
  have hε (j : ℕ) : 0 < ε j :=
    mul_pos (div_pos (sub_pos.mpr hrR) (by norm_num)) (pow_pos (by norm_num) _)
  have hεb (j : ℕ) : ε j ≤ (R - r) / 4 :=
    mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hεz : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((R - r) / 4)
  let v : ℕ → Plane → Qa ℝ (Fin m) := fun j =>
    azq (hε j) ⋆[lsmul ℝ ℝ, volume] U
  let q : ℕ → Plane → Qa ℝ (Fin m) := fun j =>
    azq (hε j) ⋆[lsmul ℝ ℝ, volume] Q
  have hv (j : ℕ) : Qg ℝ ∞ (v j) :=
    (bOg (hε j)).contDiff_convolution_left (lsmul ℝ ℝ)
      (crc (hε j)) hUl
  have hq (j : ℕ) : Qg ℝ ∞ (q j) :=
    (bOg (hε j)).contDiff_convolution_left (lsmul ℝ ℝ)
      (crc (hε j)) hQl
  have hd (j : ℕ) (x : Plane) (hx : x ∈ I) :
      fderiv ℝ (v j) x (EuclideanSpace.single i 1) = q j x := by
    apply gmy Metric.isOpen_ball.measurableSet (hw i) hUl hQl
      (crc (hε j)) (bOg (hε j))
    rw [g8O]
    intro y hy
    have hy' := Metric.mem_closedBall.mp hy
    have hx' := Metric.mem_ball.mp hx
    exact Metric.mem_ball.mpr (by linarith [dist_triangle y x a, hεb j])
  have hsub : I ⊆ O := Metric.ball_subset_ball hrR.le
  have hvl : Tendsto (fun j => eLpNorm (v j - u) 4 (volume.restrict I)) atTop (𝓝 0) :=
    nUe Metric.isOpen_ball.measurableSet (fun x hx => indicator_of_mem (hsub hx) u)
      (jhk (by norm_num) (by norm_num) hU hε hεz)
  have hql : Tendsto (fun j => eLpNorm (q j - W i) 2 (volume.restrict I)) atTop (𝓝 0) :=
    nUe Metric.isOpen_ball.measurableSet
      (fun x hx => indicator_of_mem (hsub hx) (W i))
      (jhk (by norm_num) (by norm_num) hQ hε hεz)
  let : IsFiniteMeasure (volume.restrict I) :=
    ⟨by simpa only [I, Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (Metric.ball a r) < ⊤)⟩
  have cYm (j : ℕ) : MemLp (v j) 4 (volume.restrict I) :=
    bxA (hv j).continuous.continuousOn
  have bVQ (j : ℕ) : MemLp (q j) 2 (volume.restrict I) :=
    bxA (hq j).continuous.continuousOn
  have huI : MemLp u 4 (volume.restrict I) := hu.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hWI : MemLp (W i) 2 (volume.restrict I) :=
    (hW i).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hbase (z : Qa ℝ (Fin m)) (w : Qa ℝ (Fin m)) :
      ‖F z‖ ≤ (C + ‖F 0‖ + 1) * (1 + ‖z‖ ^ 4 + ‖w‖ ^ 2) :=
    (sMv hF hC hDF z).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖w‖]) (by positivity))
  have hderiv (z : Qa ℝ (Fin m)) (w : Qa ℝ (Fin m)) :
      ‖fderiv ℝ F z w‖ ≤ C * (1 + ‖z‖ ^ 4 + ‖w‖ ^ 2) := by
    have hb := (fderiv ℝ F z).le_opNorm w |>.trans
      (mul_le_mul_of_nonneg_right (hDF z) (norm_nonneg w))
    have hp : (1 + ‖z‖ ^ 2) * ‖w‖ ≤ 1 + ‖z‖ ^ 4 + ‖w‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖w‖ - 1), sq_nonneg (‖w‖ - ‖z‖ ^ 2)]
    exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hp hC.le])
  have nUf : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have hAc : Continuous (fun z : Qa ℝ (Fin m) × Qa ℝ (Fin m) =>
      fderiv ℝ F z.1 z.2) := (nUf.comp continuous_fst).clm_apply continuous_snd
  obtain ⟨sMw, sMx, sMy⟩ := nUg cYm huI bVQ hWI hvl hql
    (fun _ z => F z.1)
    (Eventually.of_forall fun _ => (hF.continuous.comp continuous_fst).continuousAt)
    (fun j => (hF.continuous.comp (hv j).continuous).aestronglyMeasurable)
    (hF.continuous.comp_aestronglyMeasurable huI.1) (by positivity : 0 < C + ‖F 0‖ + 1)
    (fun j => Eventually.of_forall fun x => hbase (v j x) (q j x))
    (Eventually.of_forall fun x => hbase (u x) (W i x))
  obtain ⟨sMz, d3G, sMA⟩ := nUg cYm huI bVQ hWI hvl hql
    (fun _ z => fderiv ℝ F z.1 z.2) (Eventually.of_forall fun _ => hAc.continuousAt)
    (fun j => ((nUf.comp (hv j).continuous).clm_apply (hq j).continuous).aestronglyMeasurable)
    (hAc.comp_aestronglyMeasurable (huI.1.prodMk hWI.1)) hC
    (fun j => Eventually.of_forall fun x => hderiv (v j x) (q j x))
    (Eventually.of_forall fun x => hderiv (u x) (W i x))
  apply sMB sMx d3G sMw sMz (fun j => ?_) sMy sMA
  have hcomp : ContDiff ℝ 1 (fun x => F (v j x)) := hF.comp ((hv j).of_le (by simp))
  apply gmC (aaK.of_contDiff (i := i) Metric.isOpen_ball hcomp)
    Filter.EventuallyEq.rfl
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  have he := (hF.differentiable (by norm_num) (v j x)).hasFDerivAt.comp x
    ((hv j).differentiable (by simp) x).hasFDerivAt
  change HasFDerivAt (fun y => F (v j y)) _ x at he
  rw [he.fderiv]
  simp only [ContinuousLinearMap.comp_apply, hd j x hx]
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qd Plane S] [Qf (𝓡 2) ∞ S]
  (T : awe (M := S))
set_option maxHeartbeats 800000 in
theorem s8x
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 ∈ (T.bands p i).faces.carrier)
    (hcap : ∀ v s, q.1 ∉ ((T.caps v).face s).carrier) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  classical
  by_cases j8 : q.1 ∈ (T.bands p i).faces.akV ∪ (T.bands p i).faces.ajW
  · obtain ⟨j, k, hjk, u, hu, he⟩ :=
      T.s8y p i hcap j8
    by_cases j4 : u = T.length
    · exact T.s8z g p j k hjk q
        (he.symm.trans (congrArg ((T.chains p).b0e j.succ) j4))
    · exact T.s8A g p j k hjk q hcap
        ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 j4⟩, he⟩
  · exact T.s8B g p i q hq hcap
      (fun h => j8 (Or.inl h)) (fun h => j8 (Or.inr h))
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qd Plane S] [Qf (𝓡 2) ∞ S]
  (T : awe (M := S))
theorem n36
    (p : T.decomposition.vertices) (R : T.decomposition.regions) {z : Plane}
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hq : ∃ s, (chartAt Plane (T.chart R : S)).symm z ∈ ((T.caps p).face s).carrier)
    (wD : ∀ s, (chartAt Plane (T.chart R : S)).symm z ∈
      ((T.caps p).face s).carrier → T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (chartAt Plane (T.chart R : S)).symm z ∉ (T.bands a.1 a.2).faces.carrier) :
    (chartAt Plane (T.chart R : S)).symm ⁻¹' (⋃ s, ((T.caps p).face s).carrier)
      =ᶠ[𝓝 z] (interior (T.refined.mesh R).tobzA.support)ᶜ := by
  apply s9Z
    (s90 _ _ (T.caps p).n37
      (T.refined.source R hz))
  exact T.n38 p R hz hq wD sW
theorem n3p
    (p : T.decomposition.vertices) (R : T.decomposition.regions)
    (c : AffineBasis (Fin 3) ℝ Plane)
    (hz : c 0 ∈ (T.refined.mesh R).tobzA.support)
    (hq : ∃ s, (chartAt Plane (T.chart R : S)).symm (c 0) ∈ ((T.caps p).face s).carrier)
    (wD : ∀ s, (chartAt Plane (T.chart R : S)).symm (c 0) ∈
      ((T.caps p).face s).carrier → T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (chartAt Plane (T.chart R : S)).symm (c 0) ∉ (T.bands a.1 a.2).faces.carrier)
    (lP : (T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) :
    (chartAt Plane (T.chart R : S)).symm ⁻¹' (⋃ s, ((T.caps p).face s).carrier)
      =ᶠ[𝓝 (c 0)] {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0} := by
  have hcap := T.n36 p R hz hq wD sW
  have hi := dNF lP
  rw [← fF3 c]
  filter_upwards [hcap, hi] with z hz hi
  exact hz.trans (congrArg Not hi)
theorem n3q
    (p : T.decomposition.vertices) (R : T.decomposition.regions)
    (c : AffineBasis (Fin 3) ℝ Plane)
    (hz : c 0 ∈ (T.refined.mesh R).tobzA.support)
    (hq : ∃ s, (chartAt Plane (T.chart R : S)).symm (c 0) ∈ ((T.caps p).face s).carrier)
    (wD : ∀ s, (chartAt Plane (T.chart R : S)).symm (c 0) ∈
      ((T.caps p).face s).carrier → T.region p s = R)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      (chartAt Plane (T.chart R : S)).symm (c 0) ∉ (T.bands a.1 a.2).faces.carrier)
    (lP : (T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
      {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0}) :
    (chartAt Plane (T.chart R : S)).symm ⁻¹' (⋃ s, ((T.caps p).face s).carrier)
      =ᶠ[𝓝 (c 0)] {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := by
  have hcap := T.n36 p R hz hq wD sW
  have hi := dNF lP
  rw [← hoN c]
  filter_upwards [hcap, hi] with z hz hi
  exact hz.trans (congrArg Not hi)
end PoincareMT.Topology.Surface.awe
end
