/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.Slope
import PoincareCore.Part271
import PoincareCore.Part272
import PoincareCore.Part259
import PoincareCore.Part273
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => ContDiffOn
local notation:max "Qg" => Diffeomorph
local notation:max "Qh" => ContMDiff
local notation:max "Qi" => ChartedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.nF
open iG PoincareMT.Proofs.nF.aUz
private abbrev E := Qe ℝ (Fin 3)
private theorem oSZ (v : E) :
    ‖v‖ ^ 2 = ‖(avt v).1‖ ^ 2 +
      (avt v).2 ^ 2 := by
  simp [fhh, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ]
  ring
private theorem vgy {x : Qe ℝ (Fin 2)}
    (hx : ‖x‖ ≤ 1) : (1 / 2 : ℝ) ≤ bkL x ∧
      bkL x ≤ 1 := by
  have hx0 := norm_nonneg x
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith
  have hd : 0 < (‖x‖ ^ 2 + 4) ^ 2 := by positivity
  unfold bkL
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [sq_nonneg (‖x‖ ^ 2), sq_nonneg (1 - ‖x‖ ^ 2)]
  · apply (div_le_iff₀ hd).mpr
    nlinarith [sq_nonneg (‖x‖ ^ 2)]
variable {M : Type u} [Qb M]
  [Qi (Qe ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem oS0 (N : d9 g)
    (jg : N.scale = 1) (q : aZ) (s : ℝ) {x : E}
    (hx : x ∈ bTg N q s) (hxnorm : ‖x‖ ≤ 1) (v : E) :
    (1 / 2 : ℝ) * ‖v‖ ≤
        g.cV (aqY N q s x)
          (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) x v) ∧
      g.cV (aqY N q s x)
          (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) x v) ≤ 4 * ‖v‖ := by
  let u := (awU s x).1
  let z := bfN q (awU s x)
  let w : n6 :=
    (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qe ℝ (Fin 2)) q).symm u
      (avt v).1, (avt v).2)
  have hu : u = (avt x).1 := by
    simp [u, awU]
  have hu1 : ‖u‖ ≤ 1 := by
    rw [hu]
    have hnorm := oSZ x
    nlinarith [norm_nonneg (avt x).1, norm_nonneg x,
      sq_nonneg (avt x).2]
  have zF : a1I z w w =
      2 * bkL u * ‖(avt v).1‖ ^ 2 +
        (avt v).2 ^ 2 := by
    dsimp only [a1I, ada, z, w,
      bfN]
    rw [jCG]
    rw [real_inner_self_eq_norm_sq]
    ring
  obtain ⟨vgz, vgA⟩ := vgy hu1
  have hnorm := oSZ v
  have baf : ‖v‖ ^ 2 ≤ a1I z w w ∧
      a1I z w w ≤ 2 * ‖v‖ ^ 2 := by
    rw [zF]
    have hl := mul_le_mul_of_nonneg_right vgz
      (sq_nonneg ‖(avt v).1‖)
    have hh := mul_le_mul_of_nonneg_right vgA
      (sq_nonneg ‖(avt v).1‖)
    constructor <;> nlinarith [sq_nonneg (avt v).2]
  have hnonneg : 0 ≤ a1I z w w :=
    (sq_nonneg ‖v‖).trans baf.1
  have ae2P : ‖v‖ ≤ Real.sqrt (a1I z w w) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hnonneg]
    exact baf.1
  have ae2Q : Real.sqrt (a1I z w w) ≤ 2 * ‖v‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hnonneg]
    nlinarith [sq_nonneg ‖v‖]
  have oM := N.fOE z hx.2 w
  rw [jg] at oM
  rw [d8k N q s hx]
  change (1 / 2 : ℝ) * ‖v‖ ≤ g.cV (N.cO z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z w) ∧
    g.cV (N.cO z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z w) ≤ 4 * ‖v‖
  constructor <;> nlinarith [oM.1, oM.2]
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Manifold IsManifold
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.iG
open PoincareMT.aaI PoincareMT.Proofs.nF.aUz
private abbrev CE := Qe ℝ (Fin 3)
private abbrev SE := Qe ℝ (Fin 2)
private abbrev CI := (𝓡 2).prod 𝓘(ℝ, ℝ)
variable {M : Type u} [Qb M]
  [Qi (Qe ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem vtZ [T2Space M]
    (N : d9 g) (D : aO g)
    (q : aZ) (s : ℝ) {x : CE}
    (hx : x ∈ bTg N q s) (v w : CE) :
    byo (aax (bmL N q s) x) v w =
      D.e4 (aqY N q s x)
        (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) x v)
        (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) x w) := by
  let Q : ℝ := N.scale⁻¹ ^ 2
  have hQ : 0 < Q := pow_pos (inv_pos.mpr N.iO) 2
  let gs : RiemannianMetric 3 M := M13.ado g Q hQ
  let Ds : aO gs := M13.aol D Q hQ
  have hcoeff : bmL N q s =
      gs.c7 (aqY N q s) := by
    funext y
    ext a b
    rfl
  rw [hcoeff, fhV Ds
    (bTf N q s)
    (dBS N q s)
    (fun _ hy => fhc N q s hy) hx]
  have jg := M13.cGE g gs
    (Diffeomorph.refl (𝓡 3) M ∞) Q hQ
    (M13.aNS g Q hQ) D Ds (aqY N q s x)
    (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) x v)
    (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) x w)
  simpa only [Diffeomorph.coe_refl, mfderiv_id, ContinuousLinearMap.id_apply,
    id_eq] using jg
theorem oWS
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v : CE) :
    mfderiv (𝓡 3) (𝓡 3) (aqY N q s) 0 v =
      mfderiv CI (𝓡 3) N.cO (q, s)
        (avt v) := by
  have hc : (chartAt SE q).symm 0 = q := by
    rw [← aLa q]
    exact (chartAt SE q).left_inv (mem_chart_source _ q)
  have hd : mfderiv (𝓡 2) (𝓡 2) (chartAt SE q).symm 0 =
      ContinuousLinearMap.id ℝ SE := by
    have h := mfderivWithin_range_extChartAt_symm (I := 𝓡 2) (x := q)
    have hr : range (𝓡 2) = univ := by ext x; simp
    rw [hr, mfderivWithin_univ] at h
    rw [← aLa q]
    convert! h using 1
  rw [d8k N q s
    (cgq N q hs), cAM]
  change mfderiv CI (𝓡 3) N.cO ((chartAt SE q).symm 0, s)
    (mfderiv (𝓡 2) (𝓡 2) (chartAt SE q).symm 0
      (avt v).1, (avt v).2) = _
  rw [hc, hd]
  rfl
theorem vt0 [T2Space M]
    (N : d9 g) (D : aO g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v w : CE) :
    byo (aax (bmL N q s) 0) v w =
      D.e4 (N.cO (q, s))
        (mfderiv CI (𝓡 3) N.cO (q, s) (avt v))
        (mfderiv CI (𝓡 3) N.cO (q, s) (avt w)) := by
  rw [vtZ N D q s
    (cgq N q hs),
    oWS N q hs v,
    oWS N q hs w, dRy]
end PoincareMT.nF.iG
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
namespace ajc
variable {S : Type*} [Qb S] [T2Space S]
  [Qi Plane S] [IsManifold (𝓡 2) ∞ S]
  {F : Qa Plane S} {lo : ℝ → ℝ}
  {a b ua wa ub wb ra rb : ℝ} (B : ajc F lo a b ua wa ub wb ra rb)
omit [T2Space S] in
theorem jlG : Disjoint B.akV B.ajW := by
  rw [← B.cGN, ← B.cyZ]
  apply disjoint_left.mpr
  rintro q ⟨x, hx, hxq⟩ ⟨y, hy, hyq⟩
  have hxs : m8.symm (0, x) ∈ B.coordinates.source :=
    B.a2C (by simpa only [B.a7A, mem_ofPred_eq, mem_Icc,
      ContinuousLinearEquiv.apply_symm_apply] using
      (show (0 : ℝ) ∈ Icc 0 1 ∧ x ∈ Icc 0 (B.height 0) from ⟨by simp, hx⟩))
  have hys : m8.symm (1, y) ∈ B.coordinates.source :=
    B.a2C (by simpa only [B.a7A, mem_ofPred_eq, mem_Icc,
      ContinuousLinearEquiv.apply_symm_apply] using
      (show (1 : ℝ) ∈ Icc 0 1 ∧ y ∈ Icc 0 (B.height 1) from ⟨by simp, hy⟩))
  have h := congrArg (fun z => (m8 z).1)
    (B.coordinates.injOn hxs hys (hxq.trans hyq.symm))
  simp at h
omit [T2Space S] in
theorem kQW : B.akV ⊆ B.carrier := by
  rw [← B.cGN, B.bOw]
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨_, ?_, rfl⟩
  simpa only [B.a7A, mem_ofPred_eq, mem_Icc,
    ContinuousLinearEquiv.apply_symm_apply] using
    (show (0 : ℝ) ∈ Icc 0 1 ∧ x ∈ Icc 0 (B.height 0) from ⟨by simp, hx⟩)
omit [T2Space S] in
theorem ho5 : B.ajW ⊆ B.carrier := by
  rw [← B.cyZ, B.bOw]
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨_, ?_, rfl⟩
  simpa only [B.a7A, mem_ofPred_eq, mem_Icc,
    ContinuousLinearEquiv.apply_symm_apply] using
    (show (1 : ℝ) ∈ Icc 0 1 ∧ x ∈ Icc 0 (B.height 1) from ⟨by simp, hx⟩)
end ajc
namespace afO.aNz
variable {S : Type*} [Qb S] [T2Space S]
  [Qi Plane S] [IsManifold (𝓡 2) ∞ S]
  {D : afO (M := S)}
  {P : ∀ p : D.vertices, aeO D.radius (p : S)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → S}
  {caps : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
  {e : D.ajr} {R : D.regions} {a b trim : ℝ} {terminal : Bool}
  {G : D.aE6 e R (chartAt Plane (chart R)).symm a b}
  (E : D.aNz P region chart caps e R G terminal trim)
omit [T2Space S] in
theorem jlx {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    chartAt Plane (chart R) (D.ahk e terminal trim) + r • E.direction ∈
      (chartAt Plane (chart R)).target := by
  rw [← E.gpf, E.direction_eq]
  simpa only [E.ab0_region] using
    (caps (D.afi e terminal)).jlH E.ab0
      (decide (E.aZt = 1)) hr
end afO.aNz
namespace awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qi Plane S] [IsManifold (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem n4f
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    {q : S} (hq : q ∈ (T.bands p i).faces.carrier)
    (hl : i ≠ (T.graphs p).asn → q ∉ (T.bands p i).faces.akV)
    (hr : i ≠ (T.graphs p).asR → q ∉ (T.bands p i).faces.ajW)
    (a : T.decomposition.aGD T.chart T.cut T.graphs)
    (hR : a.1.1.1 = p.1.1) (ha : q ∈ (T.bands a.1 a.2).faces.carrier) :
    a = ⟨p, i⟩ := by
  by_cases he : a.1.1.2 = p.1.2
  · have hp : a.1 = p := Subtype.ext (Prod.ext hR he)
    rcases a with ⟨p', j⟩
    dsimp at hp
    subst p'
    by_cases hji : j = i
    · subst j
      rfl
    by_cases hnext : i.succ = j.castSucc
    · have hi : i ≠ (T.graphs p).asR := by
        intro hi
        have hv := congrArg Fin.val hnext
        rw [hi, (T.graphs p).b9r] at hv
        simp only [Fin.val_last, Fin.val_castSucc] at hv
        omega
      have j8 := T.rE_adjacent p i j hnext
      have hright := (T.bands p i).ho6 ((T.graphs p).aAR i).le
      simp only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply] at hright
      exact False.elim (hr hi (hright.symm ▸ j8 ▸ (show q ∈
        (T.bands p i).faces.carrier ∩ (T.bands p j).faces.carrier from ⟨hq, ha⟩)))
    by_cases aeH : j.succ = i.castSucc
    · have hi : i ≠ (T.graphs p).asn := by
        intro hi
        have hv := congrArg Fin.val aeH
        rw [hi, (T.graphs p).ceY] at hv
        simp only [Fin.val_zero, Fin.val_succ] at hv
        omega
      have j8 := T.rE_adjacent p j i aeH
      have hleft := (T.bands p i).ho7 ((T.graphs p).aAR i).le
      simp only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply, ← aeH] at hleft
      exact False.elim (hl hi (hleft.symm ▸ j8 ▸ (show q ∈
        (T.bands p j).faces.carrier ∩ (T.bands p i).faces.carrier from ⟨ha, hq⟩)))
    have o8 : i.val + 1 < j.val ∨ j.val + 1 < i.val := by
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have hn : i.val + 1 ≠ j.val := fun h => hnext (Fin.ext h)
      have hp : j.val + 1 ≠ i.val := fun h => aeH (Fin.ext h)
      omega
    exact False.elim ((Set.disjoint_left.mp (T.gpm
      ⟨p, i⟩ ⟨p, j⟩ (Or.inr ⟨rfl, o8⟩))) hq ha)
  · exact False.elim ((Set.disjoint_left.mp (T.gpm
      a ⟨p, i⟩ (Or.inl he))) ha hq)
theorem fFU (p : T.decomposition.vertices) (s : Bool × Bool)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (v : T.decomposition.vertices) (j : Bool × Bool)
    (hq : (((T.caps p).face s).boundary 0).map t ∈ ((T.caps v).face j).carrier) :
    v = p ∧ j = s := by
  have hp : (((T.caps p).face s).boundary 0).map t ∈ ((T.caps p).face s).carrier :=
    ((T.caps p).d4o s s ht).mpr rfl
  have hv : v = p := by
    by_contra hne
    exact (disjoint_left.mp (T.jlE v p hne j s)) hq hp
  subst v
  exact ⟨rfl, ((T.caps p).d4o s j ht).mp hq⟩
theorem n4g
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (v : T.decomposition.vertices) (s : Bool × Bool) {q : S}
    (wD : T.region v s = p.1.1)
    (hcap : ∀ w j, q ∈ ((T.caps w).face j).carrier → T.region w j = p.1.1 →
      w = v ∧ j = s)
    (sW : ∀ a : T.decomposition.aGD T.chart T.cut T.graphs,
      a.1.1.1 = p.1.1 → q ∈ (T.bands a.1 a.2).faces.carrier → a = ⟨p, i⟩) :
    T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
      T.caps T.region p.1.1 =ᶠ[𝓝 q]
        (((T.caps v).face s).carrier ∪ (T.bands p i).faces.carrier : Set S) := by
  obtain ⟨N, hN, hqN, n4h⟩ :=
    T.decomposition.n4i T.caps T.region wD hcap
  let I := {a : T.decomposition.aGD T.chart T.cut T.graphs //
    a.1.1.1 = p.1.1}
  have hb : ∀ᶠ z in 𝓝 q, ∀ a : I, a.1 ≠ ⟨p, i⟩ →
      z ∉ (T.bands a.1.1 a.1.2).faces.carrier := by
    apply Filter.eventually_all.mpr
    intro a
    by_cases ha : a.1 = ⟨p, i⟩
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h ha))
    · have hn : q ∉ (T.bands a.1.1 a.1.2).faces.carrier := fun h => ha (sW a.1 a.2 h)
      filter_upwards [(T.bands a.1.1 a.1.2).faces.aoL.isOpen_compl.mem_nhds hn]
        with z hz
      exact fun _ => hz
  filter_upwards [hN.mem_nhds hqN, hb] with z hzN hz
  apply propext
  have hc : z ∈ T.decomposition.aYG T.caps T.region p.1.1 ↔
      z ∈ ((T.caps v).face s).carrier := by
    constructor
    · intro h
      exact (n4h ▸ (show z ∈ N ∩ T.decomposition.aYG T.caps T.region p.1.1
        from ⟨hzN, h⟩)).2
    · intro h
      exact (n4h.symm ▸ (show z ∈ N ∩ ((T.caps v).face s).carrier from ⟨hzN, h⟩)).2
  have hb' : z ∈ T.decomposition.eoO T.chart T.cut T.graphs T.chains
      T.bands p.1.1 ↔ z ∈ (T.bands p i).faces.carrier := by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := mem_iUnion.mp h
      have he : a.1 = ⟨p, i⟩ := by_contra (fun hn => hz a hn ha)
      have he' := congrArg (fun b : T.decomposition.aGD T.chart T.cut T.graphs =>
        (T.bands b.1 b.2).faces.carrier) he
      exact he' ▸ ha
    · intro h
      exact mem_iUnion.mpr ⟨⟨⟨p, i⟩, rfl⟩, h⟩
  exact or_congr hc hb'
theorem n4c
    (p : T.decomposition.aoB) (hr : T.length < 1) :
    let q := (chartAt Plane (T.chart p.1.1 : S)).symm
      (chartAt Plane (T.chart p.1.1 : S)
        (T.decomposition.ahk p.1.2 false (T.cut p.1.2 false)) +
          T.length • (T.aRS p).direction)
    T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
      T.caps T.region p.1.1 =ᶠ[𝓝 q]
        (((T.caps (T.decomposition.afi p.1.2 false)).face (T.aRS p).ab0).carrier ∪
          (T.bands p (T.graphs p).asn).faces.carrier : Set S) := by
  let q := (chartAt Plane (T.chart p.1.1 : S)).symm
    (chartAt Plane (T.chart p.1.1 : S)
      (T.decomposition.ahk p.1.2 false (T.cut p.1.2 false)) +
        T.length • (T.aRS p).direction)
  have hl : q ∈ (T.bands p (T.graphs p).asn).faces.akV := by
    rw [T.goX p]
    exact ⟨T.length, ⟨T.length_pos.le, le_rfl⟩, rfl⟩
  apply T.n4g p (T.graphs p).asn
    (T.decomposition.afi p.1.2 false) (T.aRS p).ab0
    (T.aRS p).ab0_region
  · intro w j hq _
    rw [(T.aRS p).ckL] at hq
    apply T.fFU _ _ (v := w) (j := j) _ hq
    split_ifs <;> constructor <;> linarith [T.length_pos]
  · intro a hR ha
    apply T.n4f p (T.graphs p).asn
      ((T.bands p (T.graphs p).asn).faces.kQW hl)
      (fun h => (h rfl).elim) _ a hR ha
    intro _ hright
    exact (disjoint_left.mp (T.bands p (T.graphs p).asn).faces.jlG)
      hl hright
theorem n4d
    (p : T.decomposition.aoB) (hr : T.length < 1) :
    let q := (chartAt Plane (T.chart p.1.1 : S)).symm
      (chartAt Plane (T.chart p.1.1 : S)
        (T.decomposition.ahk p.1.2 true (T.cut p.1.2 true)) +
          T.length • (T.aRT p).direction)
    T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
      T.caps T.region p.1.1 =ᶠ[𝓝 q]
        (((T.caps (T.decomposition.afi p.1.2 true)).face (T.aRT p).ab0).carrier ∪
          (T.bands p (T.graphs p).asR).faces.carrier : Set S) := by
  let q := (chartAt Plane (T.chart p.1.1 : S)).symm
    (chartAt Plane (T.chart p.1.1 : S)
      (T.decomposition.ahk p.1.2 true (T.cut p.1.2 true)) +
        T.length • (T.aRT p).direction)
  have hr' : q ∈ (T.bands p (T.graphs p).asR).faces.ajW := by
    rw [T.hog p]
    exact ⟨T.length, ⟨T.length_pos.le, le_rfl⟩, rfl⟩
  apply T.n4g p (T.graphs p).asR
    (T.decomposition.afi p.1.2 true) (T.aRT p).ab0
    (T.aRT p).ab0_region
  · intro w j hq _
    rw [(T.aRT p).ckL] at hq
    apply T.fFU _ _ (v := w) (j := j) _ hq
    split_ifs <;> constructor <;> linarith [T.length_pos]
  · intro a hR ha
    apply T.n4f p (T.graphs p).asR
      ((T.bands p (T.graphs p).asR).faces.ho5 hr')
      _ (fun h => (h rfl).elim) a hR ha
    intro _ hleft
    exact (disjoint_left.mp (T.bands p (T.graphs p).asR).faces.jlG)
      hleft hr'
omit [T2Space S] in
private theorem n4j
    (v : T.decomposition.vertices) (s : Bool × Bool) :
    ((T.caps v).face s).carrier ⊆ (chartAt Plane (T.chart (T.region v s) : S)).source := by
  rw [(T.caps v).aCZ s]
  rintro _ ⟨z, hz, rfl⟩
  exact (T.caps v).eoP s
    (((T.caps v).coordinates s).map_source ((T.caps v).aVt s hz))
omit [T2Space S] [Qi Plane S] [IsManifold (𝓡 2) ∞ S] in
private theorem n4k
    (F : Qa S Plane) {K : Set S} (hK : K ⊆ F.source)
    {z : Plane} (hz : z ∈ F.target) :
    F.symm z ∈ K ↔ z ∈ F '' K := by
  constructor
  · intro h
    exact ⟨F.symm z, h, F.right_inv hz⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [F.left_inv (hK hx)]
theorem s9c
    (p : T.decomposition.aoB) (hr : T.length < 1) :
    let B := T.bands p (T.graphs p).asn
    ∀ᶠ z in 𝓝 (chartAt Plane (T.chart p.1.1 : S)
      (T.decomposition.ahk p.1.2 false (T.cut p.1.2 false)) +
        T.length • (T.aRS p).direction),
      (chartAt Plane (T.chart p.1.1 : S)).symm z ∈
        T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
          T.caps T.region p.1.1 ↔
        0 ≤ B.aLQ false z ∨ B.aVv false z ≤ 0 := by
  have hqs := (T.aRS p).jlx ⟨T.length_pos.le, hr.le⟩
  have hg := (T.n4c p hr).comp_tendsto
    ((chartAt Plane (T.chart p.1.1 : S)).symm.continuousAt hqs)
  have hc := T.n4j
    (T.decomposition.afi p.1.2 false) (T.aRS p).ab0
  rw [(T.aRS p).ab0_region] at hc
  have hs := union_subset hc
    (T.bands p (T.graphs p).asn).gpn
  filter_upwards [hg, T.s98 p hr,
    (chartAt Plane (T.chart p.1.1 : S)).open_target.mem_nhds hqs] with z hz hf hzs
  exact (Iff.of_eq hz).trans ((n4k
    (chartAt Plane (T.chart p.1.1 : S)) hs hzs).trans hf)
theorem s9g
    (p : T.decomposition.aoB) (hr : T.length < 1) :
    let B := T.bands p (T.graphs p).asR
    ∀ᶠ z in 𝓝 (chartAt Plane (T.chart p.1.1 : S)
      (T.decomposition.ahk p.1.2 true (T.cut p.1.2 true)) +
        T.length • (T.aRT p).direction),
      (chartAt Plane (T.chart p.1.1 : S)).symm z ∈
        T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
          T.caps T.region p.1.1 ↔
        0 ≤ B.aLQ true z ∨ B.aVv true z ≤ 0 := by
  have hqs := (T.aRT p).jlx ⟨T.length_pos.le, hr.le⟩
  have hg := (T.n4d p hr).comp_tendsto
    ((chartAt Plane (T.chart p.1.1 : S)).symm.continuousAt hqs)
  have hc := T.n4j
    (T.decomposition.afi p.1.2 true) (T.aRT p).ab0
  rw [(T.aRT p).ab0_region] at hc
  have hs := union_subset hc
    (T.bands p (T.graphs p).asR).gpn
  filter_upwards [hg, T.s99 p hr,
    (chartAt Plane (T.chart p.1.1 : S)).open_target.mem_nhds hqs] with z hz hf hzs
  exact (Iff.of_eq hz).trans ((n4k
    (chartAt Plane (T.chart p.1.1 : S)) hs hzs).trans hf)
end awe
end PoincareMT.Topology.Surface
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qi Plane S] [IsManifold (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem tbC
    (e : T.decomposition.ajr) {t : ℝ}
    (ht : t ∈ Ioo (T.cut e false) (1 - T.cut e true))
    (p : T.decomposition.vertices) (s : Bool × Bool) :
    (T.decomposition.edge e.1 e.2).map t ∉ ((T.caps p).face s).carrier := by
  intro hc
  have bCe : t ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [(T.ceZ e false).1, (T.ceZ e true).1, ht.1, ht.2]
  have hK : (T.decomposition.edge e.1 e.2).map t ∈
      acU T.decomposition.centers T.decomposition.radius := by
    rw [← T.decomposition.cGI]
    exact mem_iUnion.mpr ⟨e, mem_image_of_mem _ (Ioo_subset_Icc_self bCe)⟩
  have cW : (T.decomposition.edge e.1 e.2).map t ∈ frontier
      (connectedComponentIn
        (acU T.decomposition.centers T.decomposition.radius)ᶜ
          (T.region p s : S)) :=
    ⟨T.fbr p s hc, fun h => connectedComponentIn_subset _ _ (interior_subset h) hK⟩
  let a : T.decomposition.aoB :=
    ⟨(T.region p s, e), (T.decomposition.fF8 e t bCe (T.region p s)).mp cW⟩
  have hcover : (T.decomposition.edge e.1 e.2).map t ∈ ⋃ i, (T.graphs a).c8s i := by
    rw [(T.graphs a).n44]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self ht)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hcover
  have hb : (T.decomposition.edge e.1 e.2).map t ∈ (T.bands a i).faces.carrier := by
    have h := hi
    change (T.decomposition.edge e.1 e.2).map t ∈
      (T.decomposition.edge a.1.2.1 a.1.2.2).map ''
        Icc ((T.graphs a).cut i.castSucc) ((T.graphs a).cut i.succ) at h
    rw [← T.rE_boundary a i] at h
    exact h.1
  have jG : (T.decomposition.edge e.1 e.2).map t ∈ (T.bands a i).faces.akz := by
    rw [(T.chains a).go3 (T.bands a) i]
    exact hi
  have hrY : (T.decomposition.edge e.1 e.2).map t ∈
      T.decomposition.aYG T.caps T.region a.1.1 :=
    mem_iUnion.mpr ⟨⟨(p, s), rfl⟩, hc⟩
  have nZ := T.rE_caps a i ▸
    (show (T.decomposition.edge e.1 e.2).map t ∈
      (T.bands a i).faces.carrier ∩
        T.decomposition.aYG T.caps T.region a.1.1 from ⟨hb, hrY⟩)
  rcases nZ with hleft | hright
  · split_ifs at hleft with fO
    · subst i
      have j8 : (T.decomposition.edge e.1 e.2).map t ∈
          ((T.bands a (T.graphs a).asn).faces.ajE false).map '' Icc (0 : ℝ) 1 := by
        rw [(T.bands a (T.graphs a).asn).faces.aVu]
        change (T.decomposition.edge e.1 e.2).map t ∈
          (T.bands a (T.graphs a).asn).faces.akV
        rwa [T.goX a]
      have heq := (T.bands a (T.graphs a).asn).faces.n45
        false jG j8
      have hstart := (T.bands a (T.graphs a).asn).go0
        ((T.graphs a).aAR (T.graphs a).asn).le
      have jU := (T.bands a (T.graphs a).asn).faces.jlQ 0
      simp only [AffineMap.lineMap_apply_zero] at jU
      rw [← jU, hstart, (T.graphs a).ceY, (T.graphs a).aJ7] at heq
      have hte := T.decomposition.bzX e.1 e.2
        (Ioo_subset_Icc_self bCe)
        (show T.cut e false ∈ Icc (0 : ℝ) 1 from
          ⟨(T.ceZ e false).1.le, by linarith [(T.ceZ e false).2]⟩) heq
      exact ht.1.ne hte.symm
    · exact hleft
  · split_ifs at hright with hlast
    · subst i
      have j8 : (T.decomposition.edge e.1 e.2).map t ∈
          ((T.bands a (T.graphs a).asR).faces.ajE true).map '' Icc (0 : ℝ) 1 := by
        rw [(T.bands a (T.graphs a).asR).faces.aVu]
        change (T.decomposition.edge e.1 e.2).map t ∈
          (T.bands a (T.graphs a).asR).faces.ajW
        rwa [T.hog a]
      have heq := (T.bands a (T.graphs a).asR).faces.n45
        true jG j8
      have hstart := (T.bands a (T.graphs a).asR).go1
        ((T.graphs a).aAR (T.graphs a).asR).le
      have jU := (T.bands a (T.graphs a).asR).faces.jlR 0
      simp only [AffineMap.lineMap_apply_zero] at jU
      rw [← jU, hstart, (T.graphs a).b9r, (T.graphs a).aId] at heq
      have hte := T.decomposition.bzX e.1 e.2
        (Ioo_subset_Icc_self bCe)
        (show 1 - T.cut e true ∈ Icc (0 : ℝ) 1 from
          ⟨by linarith [(T.ceZ e true).2], by linarith [(T.ceZ e true).1]⟩) heq
      exact ht.2.ne hte
    · exact hright
omit [T2Space S] in
theorem n4e
    (p : T.decomposition.vertices) (s : Bool × Bool) (e : T.decomposition.ajr) :
    Disjoint ((T.caps p).face s).carrier
      ((T.decomposition.edge e.1 e.2).map '' Ioo (T.cut e false) (1 - T.cut e true)) := by
  apply disjoint_left.mpr
  rintro q hq ⟨t, ht, rfl⟩
  exact T.tbC e ht p s hq
end PoincareMT.Topology.Surface.awe
end
end
section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open PoincareMT.M25.abJ
namespace Real
noncomputable def d06 (f : ℝ → ℝ) (m u b s : ℝ) : ℝ :=
  (1 - bAx m u s) * deriv f s + bAx m u s * ((b - s)⁻¹) ^ 2
noncomputable def cxz (f : ℝ → ℝ) (l m u b s : ℝ) : ℝ :=
  f l + ∫ t in l..s, d06 f m u b t
variable {f : ℝ → ℝ} {L l m u U b s : ℝ}
theorem adcx (hmu : m < u) (hs : s ≤ m) :
    d06 f m u b s = deriv f s := by
  simp [d06, ePe hmu hs]
theorem npv (hmu : m < u) (hs : u ≤ s) :
    d06 f m u b s = ((b - s)⁻¹) ^ 2 := by
  simp [d06, esX hmu hs]
theorem npw (hmu : m < u) (huU : u < U)
    (hf : Qf ℝ ∞ f (Ioo L U)) :
    Qf ℝ ∞ (d06 f m u b) (Ioo L b) := by
  apply isOpen_Ioo.contDiffOn_iff.mpr
  intro s hs
  have hB : ContDiffAt ℝ ∞ (fun t : ℝ => ((b - t)⁻¹) ^ 2) s :=
    ((contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.mpr hs.2.ne')).pow 2
  by_cases hsu : s ≤ u
  · have hfs : ContDiffAt ℝ ∞ (deriv f) s :=
      (hf.deriv_of_isOpen isOpen_Ioo (by simp)).contDiffAt
        (isOpen_Ioo.mem_nhds ⟨hs.1, hsu.trans_lt huU⟩)
    exact ((contDiffAt_const.sub (dRh m u).contDiffAt).mul hfs).add
      ((dRh m u).contDiffAt.mul hB)
  · apply hB.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (lt_of_not_ge hsu)] with t ht
    exact npv hmu ht.le
theorem rQP (hmu : m < u)
    (hfderiv : ∀ s ∈ Icc l u, 0 < deriv f s) (hs : s ∈ Ico l b) :
    0 < d06 f m u b s := by
  have hB : 0 < ((b - s)⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr (sub_pos.mpr hs.2))
  by_cases hsu : s ≤ u
  · have hfd := hfderiv s ⟨hs.1, hsu⟩
    have hη := gxQ m u s
    rcases hη.1.eq_or_lt with hzero | hpos
    · simp [d06, hzero.symm, hfd]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hη.2) hfd.le) (mul_pos hpos hB)
  · rw [npv hmu (lt_of_not_ge hsu).le]
    exact hB
theorem npy (hmu : m < u) (huU : u < U)
    (hf : Qf ℝ ∞ f (Ioo L U)) (hl : l ∈ Ioo L b) (hs : s ∈ Ioo L b) :
    IntervalIntegrable (d06 f m u b) volume l s :=
  ((npw hmu huU hf).continuousOn.mono
    (ordConnected_Ioo.uIcc_subset hl hs)).intervalIntegrable
theorem kwY (hmu : m < u) (huU : u < U)
    (hf : Qf ℝ ∞ f (Ioo L U)) (hl : l ∈ Ioo L b) (hs : s ∈ Ioo L b) :
    HasDerivAt (cxz f l m u b)
      (d06 f m u b s) s := by
  have hH := (npw (b := b) hmu huU hf).continuousOn
  exact (intervalIntegral.integral_hasDerivAt_right
    (npy hmu huU hf hl hs)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hH s hs)
    (hH.continuousAt (isOpen_Ioo.mem_nhds hs))).const_add (f l)
theorem kwX (hmu : m < u) (huU : u < U)
    (hf : Qf ℝ ∞ f (Ioo L U)) (hl : l ∈ Ioo L b) :
    Qf ℝ ∞ (cxz f l m u b) (Ioo L b) := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr
  refine ⟨fun s hs =>
    (kwY hmu huU hf hl hs).differentiableAt.differentiableWithinAt,
    ?_⟩
  apply (npw hmu huU hf).congr
  intro s hs
  exact (kwY hmu huU hf hl hs).deriv
@[simp] theorem npt (f : ℝ → ℝ) (l m u b : ℝ) :
    cxz f l m u b l = f l := by
  simp [cxz]
theorem rQN (hLl : L < l) (hmu : m < u) (huU : u < U)
    (hf : Qf ℝ ∞ f (Ioo L U)) :
    EqOn (cxz f l m u b) f (Icc l m) := by
  intro s hs
  have hsub : Icc l s ⊆ Ioo L U := fun t ht =>
    ⟨hLl.trans_le ht.1, (ht.2.trans hs.2).trans_lt (hmu.trans huU)⟩
  have hcongr : (∫ t in l..s, d06 f m u b t) =
      ∫ t in l..s, deriv f t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    exact fun t ht => adcx hmu (ht.2.trans hs.2)
  rw [cxz, hcongr,
    intervalIntegral.integral_deriv_of_contDiffOn_Icc ((hf.mono hsub).of_le (by simp)) hs.1]
  ring
theorem nps (hLl : L < l) (hmu : m < u)
    (huU : u < U) (hlb : l < b) (hf : Qf ℝ ∞ f (Ioo L U))
    (hfderiv : ∀ s ∈ Icc l u, 0 < deriv f s) :
    StrictMonoOn (cxz f l m u b) (Ico l b) := by
  have hsub : Ico l b ⊆ Ioo L b := fun _ hx => ⟨hLl.trans_le hx.1, hx.2⟩
  apply strictMonoOn_of_deriv_pos (convex_Ico l b)
    ((kwX hmu huU hf ⟨hLl, hlb⟩).continuousOn.mono hsub)
  intro s hs
  have hs' := interior_subset hs
  rw [(kwY hmu huU hf ⟨hLl, hlb⟩ (hsub hs')).deriv]
  exact rQP hmu hfderiv hs'
theorem npu (hLl : L < l) (hmu : m < u)
    (huU : u < U) (hlb : l < b) (hf : Qf ℝ ∞ f (Ioo L U))
    (hfderiv : ∀ s ∈ Icc l u, 0 < deriv f s) (hs : s ∈ Ico l b) :
    0 < deriv (cxz f l m u b) s := by
  rw [(kwY hmu huU hf ⟨hLl, hlb⟩
    ⟨hLl.trans_le hs.1, hs.2⟩).deriv]
  exact rQP hmu hfderiv hs
theorem rQO (hLl : L < l) (hmu : m < u)
    (huU : u < U) (hlb : l < b) (hf : Qf ℝ ∞ f (Ioo L U))
    (hfderiv : ∀ s ∈ Icc l u, 0 < deriv f s) (hfpos : 0 < f l)
    (hs : s ∈ Ico l b) : 0 < cxz f l m u b s := by
  have hmono := (nps hLl hmu huU hlb hf hfderiv).monotoneOn
  have hle := hmono (show l ∈ Ico l b from ⟨le_rfl, hlb⟩) hs hs.1
  rw [npt] at hle
  exact hfpos.trans_le hle
theorem rQM (hLl : L < l) (hlm : l < m)
    (hmu : m < u) (huU : u < U) (hub : u < b)
    (hf : Qf ℝ ∞ f (Ioo L U)) (hs : s ∈ Ico u b) :
    cxz f l m u b s =
      cxz f l m u b u + (b - s)⁻¹ - (b - u)⁻¹ := by
  have hLu : L < u := (hLl.trans hlm).trans hmu
  have hl : l ∈ Ioo L b := ⟨hLl, ((hlm.trans hmu).trans hub)⟩
  have hu : u ∈ Ioo L b := ⟨hLu, hub⟩
  have hs' : s ∈ Ioo L b := ⟨hLu.trans_le hs.1, hs.2⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (npy hmu huU hf hl hu)
    (npy hmu huU hf hu hs')
  have hcongr : (∫ t in u..s, d06 f m u b t) =
      ∫ t in u..s, ((b - t)⁻¹) ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    exact fun t ht => npv hmu ht.1
  have hBint : IntervalIntegrable (fun t : ℝ => ((b - t)⁻¹) ^ 2) volume u s := by
    apply ContinuousOn.intervalIntegrable_of_Icc hs.1
    intro t ht
    exact (((continuousAt_const.sub continuousAt_id).inv₀
      (sub_ne_zero.mpr (ht.2.trans_lt hs.2).ne')).pow 2).continuousWithinAt
  have hA : ∀ t ∈ uIcc u s, HasDerivAt (fun z : ℝ => (b - z)⁻¹)
      (((b - t)⁻¹) ^ 2) t := by
    rw [uIcc_of_le hs.1]
    intro t ht
    simpa only [id_eq, Pi.inv_apply, neg_neg, one_div, inv_pow] using!
      ((hasDerivAt_id t).const_sub b).inv (sub_ne_zero.mpr (ht.2.trans_lt hs.2).ne')
  have adcy := intervalIntegral.integral_eq_sub_of_hasDerivAt hA hBint
  simp only [cxz]
  rw [← hsplit, hcongr, adcy]
  ring
end Real
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M25
theorem adgG
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {eta : ℝ} (jh : 0 < eta)
    (e : Fin 3 → OpenPartialHomeomorph e8 M)
    (hsource : ∀ i : Fin 3,
      (e i).source = univ ×ˢ Ioo (-eta) (1 + eta))
    (hsmooth : ∀ i : Fin 3,
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (e i) (e i).source ∧
      ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (e i).symm (e i).target)
    (fq : ∀ i : Fin 3,
      range (fun q : aZ => e i (q, 1)) =
        range (fun q : aZ => e (i + 1) (q, 0)))
    (hinter : ∀ i : Fin 3,
      (e i '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
          (e (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
        range (fun q : aZ => e (i + 1) (q, 0)))
    (hcover : (⋃ i : Fin 3, e i '' (univ ×ˢ Icc (0 : ℝ) 1)) = univ) :
    let K : Fin 3 → Set M := fun i => e i '' (univ ×ˢ Icc (0 : ℝ) 1)
    ∃ (D : Fin 3 → Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞)
      (delta : ℝ),
      0 < delta ∧ delta < eta ∧ delta < 1 / 8 ∧
      (∀ (i : Fin 3) (z : e8),
        (D i z).1 = z.1 ∧ ((D i).symm z).1 = z.1) ∧
      (∀ (i : Fin 3) (q : aZ),
        D i (q, 0) = (q, 0) ∧ D i (q, 1) = (q, 1)) ∧
      (∀ (i : Fin 3) (q : aZ) (s : ℝ),
        0 < deriv (fun t : ℝ => (D i (q, t)).2) s) ∧
      (∀ i : Fin 3,
        D i '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 ∧
        D i ⁻¹' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 ∧
        D i '' (univ ×ˢ Ioo (0 : ℝ) 1) = univ ×ˢ Ioo (0 : ℝ) 1 ∧
        D i ⁻¹' (univ ×ˢ Ioo (0 : ℝ) 1) = univ ×ˢ Ioo (0 : ℝ) 1) ∧
      (∀ (i : Fin 3) (q : aZ) (s : ℝ),
        s ∈ Ioo (-delta) delta →
          e i (q, s) ∈ (e (i - 1)).target ∧
          (e i (q, s) ∈ K i ↔ 0 ≤ s) ∧
          (e i (q, s) ∈ K (i - 1) ↔ s ≤ 0) ∧
          e i (q, s) ∉ K (i + 1) ∧
          (D i (q, s)).2 = s ∧
          (D (i - 1) ((e (i - 1)).symm (e i (q, s)))).2 = 1 + s) := by
  classical
  dsimp only
  obtain ⟨r, hr, fd1, _hreighth, jG, j4⟩ :=
    adgH jh e hsource hsmooth fq
      hinter hcover
  have rSu (i : Fin 3) : univ ×ˢ Ioo (-r) r ⊆ (e i).source := by
    intro z hz
    rw [hsource i]
    exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have adgI (i : Fin 3) : univ ×ˢ Ioo (1 - r) (1 + r) ⊆ (e i).source := by
    intro z hz
    rw [hsource i]
    exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have cZu (i : Fin 3) (q : aZ) : (q, (0 : ℝ)) ∈ (e i).source := by
    rw [hsource i]
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  have adgJ (i : Fin 3) (q : aZ) : (q, (1 : ℝ)) ∈ (e i).source := by
    rw [hsource i]
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  let g1 : Fin 3 → e8 → ℝ := fun i z =>
    1 + ((e (i + 1)).symm (e i z)).2
  have hg1 (i : Fin 3) :
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (g1 i)
        (univ ×ˢ Ioo (1 - r) (1 + r)) := by
    have adx := (hsmooth (i + 1)).2.comp ((hsmooth i).1.mono (adgI i))
      (fun z hz => (j4 i z.1 z.2 hz.2).1)
    exact contMDiff_const.contMDiffOn.add (contMDiff_snd.comp_contMDiffOn adx)
  have adgK (i : Fin 3) (q : aZ) : g1 i (q, 1) = 1 := by
    have hx : e i (q, 1) ∈ range (fun p : aZ => e (i + 1) (p, 0)) := by
      rw [← fq i]
      exact ⟨q, rfl⟩
    obtain ⟨p, hp⟩ := hx
    dsimp only [g1]
    rw [← hp, (e (i + 1)).left_inv (cZu (i + 1) p)]
    simp
  have hd1 (i : Fin 3) (q : aZ) (s : ℝ)
      (hs : s ∈ Ioo (1 - r) (1 + r)) :
      0 < deriv (fun t : ℝ => g1 i (q, t)) s := by
    simpa only [g1, deriv_const_add] using (j4 i q s hs).2
  have hext (i : Fin 3) :=
    Diffeomorph.adcJ
      (I := 𝓡 2) (K := aZ) Prod.snd (g1 i) hr
      contMDiff_snd.contMDiffOn (hg1 i) (fun _ => rfl) (adgK i)
      (by intro q s _; simp) (hd1 i)
  choose rho D jD _hror _hrhoEighth aTm nT hderiv nW tW
    j0X adgL eUL adgM using hext
  let tau : Fin 3 → e8 → ℝ := fun i z =>
    ((e (i - 1)).symm (e i z)).2
  have kB (i : Fin 3) : ContinuousOn (tau i) (univ ×ˢ Ioo (-r) r) := by
    exact ((e (i - 1)).symm.continuousOn.comp
      ((e i).continuousOn.mono (rSu i))
      (fun z hz => (jG i z.1 z.2 hz.2).1)).snd
  have ggA (i : Fin 3) (q : aZ) : tau i (q, 0) = 1 := by
    have hb := fq (i - 1)
    rw [sub_add_cancel] at hb
    have hx : e i (q, 0) ∈ range (fun p : aZ => e (i - 1) (p, 1)) := by
      rw [hb]
      exact ⟨q, rfl⟩
    obtain ⟨p, hp⟩ := hx
    dsimp only [tau]
    rw [← hp, (e (i - 1)).left_inv (adgJ (i - 1) p)]
  let O : Fin 3 → Set e8 := fun i =>
    (univ ×ˢ Ioo (-r) r) ∩ tau i ⁻¹' Ioo (1 - rho (i - 1)) (1 + rho (i - 1))
  have hO (i : Fin 3) : IsOpen (O i) :=
    (kB i).isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo) isOpen_Ioo
  have sO (i : Fin 3) : (univ : Set aZ) ×ˢ {(0 : ℝ)} ⊆ O i := by
    rintro ⟨q, s⟩ ⟨_, hs⟩
    have hs0 : s = 0 := mem_singleton_iff.mp hs
    subst s
    refine ⟨⟨mem_univ _, by constructor <;> linarith⟩, ?_⟩
    change 1 - rho (i - 1) < tau i (q, 0) ∧ tau i (q, 0) < 1 + rho (i - 1)
    rw [ggA i q]
    constructor <;> linarith [jD (i - 1)]
  have sW (i : Fin 3) : ∃ a : ℝ, 0 < a ∧ univ ×ˢ Ioo (-a) a ⊆ O i := by
    obtain ⟨U, V, _, hV, hU, hV0, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton (hO i) (sO i)
    have h0V : (0 : ℝ) ∈ V := hV0 (mem_singleton 0)
    obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0V)
    refine ⟨a, ha, ?_⟩
    intro z hz
    have hzV : z.2 ∈ V := hball (by simpa [Real.dist_eq] using abs_lt.mpr hz.2)
    exact hUV ⟨hU (mem_univ z.1), hzV⟩
  choose a ha z8 using sW
  let m : Fin 3 → ℝ := fun i => min (rho i) (a i)
  have hm (i : Fin 3) : 0 < m i := lt_min (jD i) (ha i)
  have hmin : 0 < min r (min (1 / 8 : ℝ) (min (m 0) (min (m 1) (m 2)))) :=
    lt_min hr (lt_min (by norm_num) (lt_min (hm 0) (lt_min (hm 1) (hm 2))))
  obtain ⟨delta, hd, cQ⟩ := exists_between hmin
  obtain ⟨hdr, cQ⟩ := lt_min_iff.mp cQ
  obtain ⟨nqA, cQ⟩ := lt_min_iff.mp cQ
  obtain ⟨hd0, cQ⟩ := lt_min_iff.mp cQ
  obtain ⟨hd1, hd2⟩ := lt_min_iff.mp cQ
  have hdm (i : Fin 3) : delta < m i := by
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  have feM (i : Fin 3) : delta < rho i := (hdm i).trans_le (min_le_left _ _)
  have hda (i : Fin 3) : delta < a i := (hdm i).trans_le (min_le_right _ _)
  refine ⟨D, delta, hd, hdr.trans fd1, nqA, aTm, nT, hderiv,
    (fun i => ⟨j0X i, adgL i, eUL i, adgM i⟩), ?_⟩
  intro i q s hs
  have hsr : s ∈ Ioo (-r) r := by constructor <;> linarith [hs.1, hs.2]
  obtain ⟨htarget, b9Z, b4o, kO⟩ := jG i q s hsr
  refine ⟨htarget, b9Z, b4o, kO, ?_, ?_⟩
  · exact nW i ⟨mem_univ _, by constructor <;> linarith [hs.1, hs.2, feM i]⟩
  · have hsa : s ∈ Ioo (-(a i)) (a i) := by
      constructor <;> linarith [hs.1, hs.2, hda i]
    have adgN : ((e (i - 1)).symm (e i (q, s))).2 ∈
        Ioo (1 - rho (i - 1)) (1 + rho (i - 1)) :=
      (z8 i (show (q, s) ∈ univ ×ˢ Ioo (-(a i)) (a i) from ⟨mem_univ q, hsa⟩)).2
    have hvalue : (D (i - 1) ((e (i - 1)).symm (e i (q, s)))).2 =
        g1 (i - 1) ((e (i - 1)).symm (e i (q, s))) :=
      tW (i - 1) ⟨mem_univ _, adgN⟩
    have kxq : (q, s) ∈ (e i).source := rSu i ⟨mem_univ q, hsr⟩
    rw [hvalue]
    simp only [g1, sub_add_cancel, (e (i - 1)).right_inv htarget,
      (e i).left_inv kxq]
end PoincareMT.M25
end
section
open Set Metric IsManifold
open scoped Manifold ContDiff
namespace PoincareMT.M25.abJ
set_option maxHeartbeats 800000 in
theorem addq
    (hS : ca5)
    (F : aZ × ℝ → vG)
    (cDt : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      F (univ ×ˢ Ioo (-1 : ℝ) 1))
    (awv : InjOn F (univ ×ˢ Ioo (-1 : ℝ) 1))
    (hdis : Disjoint (F '' (univ ×ˢ Ioo (-1 : ℝ) 1))
      ((fun z => -F z) '' (univ ×ˢ Ioo (-1 : ℝ) 1)))
    (q0 : aZ) :
    let pole := -F (q0, 0)
    let theta := aK0 pole
    let psi := fun z : aZ × ℝ => theta (F z)
    bIR psi ∧
    ∃ (S : aY1 psi (1 / 4))
      (e : OpenPartialHomeomorph E3 vG),
      e.source = ball 0 (S.radial (7 / 8)) ∧
      e.target = (fun x : E3 => theta.symm (S.chart x)) ''
        ball 0 (S.radial (7 / 8)) ∧
      (e : E3 → vG) =
        (fun x => theta.symm (S.chart x)) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      Disjoint e.target ((fun x : vG => -x) '' e.target) ∧
      (∀ (q : aZ) (t : ℝ), t ∈ Icc (1 / 4) (7 / 8) →
        e (S.radial t • (S.amf q).val) = F (q, S.side * t) ∧
        e.symm (F (q, S.side * t)) =
          S.radial t • (S.amf q).val) ∧
      (∀ t ∈ Icc (1 / 4 : ℝ) (7 / 8),
        let K := e '' closedBall 0 (S.radial t)
        IsCompact K ∧ IsConnected K ∧
        interior K = e '' ball 0 (S.radial t) ∧
        frontier K = F '' (univ ×ˢ ({S.side * t} : Set ℝ)) ∧
        Disjoint K ((fun x : vG => -x) '' K)) := by
  classical
  let Omega : Set e8 := univ ×ˢ Ioo (-1 : ℝ) 1
  let pole := -F (q0, 0)
  let theta := aK0 pole
  let psi := fun z : aZ × ℝ => theta (F z)
  have hq0 : (q0, 0) ∈ Omega := ⟨mem_univ _, by norm_num, by norm_num⟩
  have hsource : MapsTo F Omega theta.source := by
    intro z hz
    rw [cUG]
    change F z ≠ pole
    intro heq
    exact disjoint_left.mp hdis ⟨z, hz, rfl⟩ ⟨(q0, 0), hq0, heq.symm⟩
  have rRc : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞
      psi Omega := by
    intro z
    exact (cDt z).comp 𝓘(ℝ, E3) E3
      (rRd pole ⟨F z.1, hsource z.2⟩)
  have aad : bIR psi := by
    refine ⟨rRc.contMDiffOn, ?_, ?_⟩
    · intro z hz w hw heq
      exact awv hz hw (theta.injOn (hsource hz) (hsource hw) heq)
    · intro z hz
      exact ((rRc ⟨z, hz⟩).mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨S⟩ := hS psi aad (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨D, hDs, _, hDf, hDd, hDi⟩ := S.e6s
  let P := D.trans theta.symm
  have hPs : P.source = ball 0 S.radius := by
    change D.source ∩ D ⁻¹' theta.target = ball 0 S.radius
    rw [c36, preimage_univ, inter_univ, hDs]
  have hPf : (P : E3 → vG) = fun x => theta.symm (S.chart x) := by
    funext x
    change theta.symm (D x) = theta.symm (S.chart x)
    rw [hDf]
  have hPt : P.target ⊆ theta.source := fun _ hx => hx.1
  have addt (x : vG) (hx : x ∈ P.target) : theta x ∈ D.target := hx.2
  have bIQ := c37 pole
  have hPd : ContMDiffOn (𝓡 3) (𝓡 3) ∞ P P.source := by
    rw [hPf, hPs]
    apply (contMDiffOn_symm_of_mem_maximalAtlas bIQ).comp S.a4n.contMDiffOn
    intro x _
    rw [c36]
    exact mem_univ _
  have ggp : ContMDiffOn (𝓡 3) (𝓡 3) ∞ P.symm P.target := by
    exact hDi.contMDiffOn.comp
      ((contMDiffOn_of_mem_maximalAtlas bIQ).mono hPt) addt
  have c6p {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (7 / 8)) :
      t ∈ Ico (1 / 4 : ℝ) 1 := ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
  have bj3 {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (7 / 8)) :
      S.side * t ∈ Ioo (-1 : ℝ) 1 := by
    rcases mul_self_eq_one_iff.mp S.dBP with hs | hs
    · rw [hs, one_mul]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [hs, neg_one_mul]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hvec (q : aZ) {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (7 / 8)) :
      S.radial t • (S.amf q).val ∈ P.source := by
    rw [hPs, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp (S.amf q).property, mul_one,
      abs_of_pos (S.bqT t (c6p ht))]
    exact S.cIm t (c6p ht)
  have rRe (q : aZ) (t : ℝ) (ht : t ∈ Icc (1 / 4) (7 / 8)) :
      P (S.radial t • (S.amf q).val) = F (q, S.side * t) := by
    rw [hPf]
    change theta.symm (S.chart (S.radial t • (S.amf q).val)) = _
    rw [S.cRC q t (c6p ht)]
    exact theta.left_inv (hsource ⟨mem_univ _, bj3 ht⟩)
  let e := P.restrOpen (ball 0 (S.radial (7 / 8))) isOpen_ball
  have o9 : (7 / 8 : ℝ) ∈ Icc (1 / 4 : ℝ) (7 / 8) := by norm_num
  have b9E : ball (0 : E3) (S.radial (7 / 8)) ⊆ P.source := by
    rw [hPs]
    exact ball_subset_ball (S.cIm _ (c6p o9)).le
  have hes : e.source = ball 0 (S.radial (7 / 8)) := inter_eq_right.mpr b9E
  have hef : (e : E3 → vG) = (P : E3 → vG) := rfl
  have hei : (e.symm : vG → E3) = (P.symm : vG → E3) := rfl
  have addu : e.target ⊆ P.target := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := e.image_source_eq_target.symm ▸ hx
    exact P.map_source hy.1
  have het : e.target = (fun x : E3 => theta.symm (S.chart x)) ''
      ball 0 (S.radial (7 / 8)) := by
    rw [← e.image_source_eq_target, hes, hef, hPf]
  have hed : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source := hPd.mono inter_subset_left
  have b5z : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target := ggp.mono addu
  have acX (q : aZ) (t : ℝ) (ht : t ∈ Icc (1 / 4) (7 / 8)) :
      e (S.radial t • (S.amf q).val) = F (q, S.side * t) ∧
      e.symm (F (q, S.side * t)) = S.radial t • (S.amf q).val := by
    refine ⟨rRe q t ht, ?_⟩
    rw [hei, ← rRe q t ht]
    exact P.left_inv (hvec q ht)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let N : vG ≃ₜ vG :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := neg_neg
      right_inv := neg_neg
      continuous_toFun := (contMDiff_neg_sphere (n := 3) (m := ∞)).continuous
      continuous_invFun := (contMDiff_neg_sphere (n := 3) (m := ∞)).continuous }
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let A := F '' Omega
  let AN := (fun z => -F z) '' Omega
  have hOc : IsConnected Omega := isConnected_univ.prod
    ((convex_Ioo (-1 : ℝ) 1).isConnected (nonempty_Ioo.mpr (by norm_num)))
  have hANc : IsConnected AN := hOc.image (fun z => -F z)
    (N.continuous.comp_continuousOn cDt.contMDiffOn.continuousOn)
  have hpAN : pole ∈ AN := ⟨(q0, 0), hq0, rfl⟩
  have ahJ (t : ℝ) (ht : t ∈ Icc (1 / 4 : ℝ) (7 / 8)) :
      let K := e '' closedBall 0 (S.radial t)
      IsCompact K ∧ IsConnected K ∧
      interior K = e '' ball 0 (S.radial t) ∧
      frontier K = F '' (univ ×ˢ ({S.side * t} : Set ℝ)) ∧
      Disjoint K ((fun x : vG => -x) '' K) := by
    let K := e '' closedBall 0 (S.radial t)
    have hrt := S.bqT t (c6p ht)
    have hrR := S.cIm t (c6p ht)
    have hK : IsCompact K := P.g07 hPs hrR
    have hKc : IsConnected K :=
      ((convex_closedBall (0 : E3) (S.radial t)).isConnected
        (nonempty_closedBall.mpr hrt.le)).image P
        (P.continuousOn.mono (by rw [hPs]; exact closedBall_subset_ball hrR))
    have hKi : interior K = e '' ball 0 (S.radial t) :=
      P.rQ3 hPs hrt hrR
    have hKf : frontier K = F '' (univ ×ˢ ({S.side * t} : Set ℝ)) := by
      rw [show K = P '' closedBall 0 (S.radial t) from rfl,
        P.rQ4 hPs hrt hrR, hPf]
      rw [show (fun x : E3 => theta.symm (S.chart x)) = theta.symm ∘ S.chart from rfl,
        image_comp, S.kw1 (c6p ht)]
      ext x
      constructor
      · rintro ⟨_, ⟨q, _, rfl⟩, rfl⟩
        refine ⟨(q, S.side * t), ⟨mem_univ _, mem_singleton _⟩, ?_⟩
        exact (theta.left_inv (hsource ⟨mem_univ _, bj3 ht⟩)).symm
      · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
        have hst : s = S.side * t := hs
        subst s
        exact ⟨psi (q, S.side * t), ⟨q, mem_univ _, rfl⟩,
          theta.left_inv (hsource ⟨mem_univ _, bj3 ht⟩)⟩
    have bkB : frontier K ⊆ A := by
      rw [hKf]
      rintro x ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
      have hst : s = S.side * t := hs
      exact ⟨(q, s), ⟨mem_univ _, hst.symm ▸ bj3 ht⟩, rfl⟩
    have hpK : pole ∉ K := by
      intro hx
      have hh := hPt (P.e6r hPs hrR hx)
      rw [cUG] at hh
      exact hh rfl
    have addx : Disjoint AN (frontier K) :=
      disjoint_left.mpr fun _ hx hy => disjoint_left.mp hdis (bkB hy) hx
    have addy : AN ⊆ interior K ∪ Kᶜ := by
      intro x hx
      by_cases hi : x ∈ interior K
      · exact Or.inl hi
      · exact Or.inr fun hk => disjoint_left.mp addx hx ⟨subset_closure hk, hi⟩
    have rRf : AN ⊆ Kᶜ := by
      rcases hANc.isPreconnected.subset_or_subset isOpen_interior hK.isClosed.isOpen_compl
          (disjoint_left.mpr fun _ hx hy => hy (interior_subset hx)) addy with hi | ho
      · exact (hpK (interior_subset (hi hpAN))).elim
      · exact ho
    have bJS : A ⊆ (N '' K)ᶜ := by
      rintro x ⟨z, hz, rfl⟩ ⟨y, hy, heq⟩
      have hny : -F z = y := by
        have hh := congrArg (fun v : vG => -v) heq
        change -(-y) = -F z at hh
        simpa only [neg_neg] using hh.symm
      exact rRf ⟨z, hz, hny⟩ hy
    have hNK : IsCompact (N '' K) := hK.image N.continuous
    have bDX : frontier (N '' K) ⊆ AN := by
      rw [← N.image_frontier]
      rintro x ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := bkB hy
      exact ⟨z, hz, rfl⟩
    have eZd : K ⊆ interior (N '' K) ∪ (N '' K)ᶜ := by
      intro x hx
      by_cases hi : x ∈ interior (N '' K)
      · exact Or.inl hi
      · exact Or.inr fun hn => rRf (bDX ⟨subset_closure hn, hi⟩) hx
    have chA : F (q0, S.side * t) ∈ frontier K := by
      rw [hKf]
      exact ⟨(q0, S.side * t), ⟨mem_univ _, mem_singleton _⟩, rfl⟩
    have dCg : K ⊆ (N '' K)ᶜ := by
      rcases hKc.isPreconnected.subset_or_subset isOpen_interior hNK.isClosed.isOpen_compl
          (disjoint_left.mpr fun _ hx hy => hy (interior_subset hx)) eZd with hi | ho
      · exact (bJS (bkB chA)
          (interior_subset (hi (hK.isClosed.frontier_subset chA)))).elim
      · exact ho
    exact ⟨hK, hKc, hKi, hKf, disjoint_left.mpr fun _ hx hy => dCg hx hy⟩
  have rRg : e.target ⊆ e '' closedBall 0 (S.radial (7 / 8)) := by
    rw [← e.image_source_eq_target, hes]
    exact image_mono ball_subset_closedBall
  have i6l : Disjoint e.target ((fun x : vG => -x) '' e.target) :=
    ((ahJ (7 / 8) o9).2.2.2.2).mono rRg (image_mono rRg)
  exact ⟨aad, S, e, hes, het, hef.trans hPf, hed, b5z, i6l, acX, ahJ⟩
end PoincareMT.M25.abJ
end
section
open Set Metric
open scoped Manifold ContDiff
namespace PoincareMT.M25.abJ.cgm
theorem rRF
    {f : aZ → aZ} (D : cgm f)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ d : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ x, ‖d x‖ = ‖x‖) ∧
      (∀ x, ‖d.symm x‖ = ‖x‖) ∧
      EqOn (d : E3 → E3) D.isometry (closedBall 0 a) ∧
      EqOn (d.symm : E3 → E3) D.isometry.symm (closedBall 0 a) ∧
      (∀ (q : aZ) (r : ℝ), b ≤ r →
        d (r • q.val) = r • (f q).val) ∧
      (∀ (q : aZ) (r : ℝ), b ≤ r →
        d.symm (r • (f q).val) = r • q.val) ∧
      (∀ R : ℝ, d '' ball 0 R = ball 0 R) ∧
      (∀ R : ℝ, d '' closedBall 0 R = closedBall 0 R) := by
  classical
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  obtain ⟨q0, hq0⟩ := (NormedSpace.sphere_nonempty (E := E3)).mpr
    (show (0 : ℝ) ≤ 1 by norm_num)
  obtain ⟨Q, hQs, hQt, hQf, a4m, add5, hQ, hQi⟩ :=
    kwW (n := 2) (⟨q0, hq0⟩ : aZ)
  let T := D.d8g a b
  have cvP (p : aZ × ℝ) : (T p).2 = p.2 := rfl
  have npM (p : aZ × ℝ) : (T.symm p).2 = p.2 := rfl
  have npN {x : E3} (hx : x ≠ 0) : x ∈ Q.target := by
    simpa only [hQt, mem_compl_iff, mem_singleton_iff] using hx
  have clL (p : aZ × ℝ) (hp : 0 < p.2) : ‖Q p‖ = p.2 := by
    rw [hQf, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp p.1.property,
      mul_one, abs_of_pos hp]
  have bdQ {x : E3} (hx : x ≠ 0) : T (Q.symm x) ∈ Q.source := by
    rw [hQs]
    exact ⟨mem_univ _, by rw [cvP, a4m]; exact norm_pos_iff.mpr hx⟩
  have add6 {x : E3} (hx : x ≠ 0) : T.symm (Q.symm x) ∈ Q.source := by
    rw [hQs]
    exact ⟨mem_univ _, by rw [npM, a4m]; exact norm_pos_iff.mpr hx⟩
  let F : E3 → E3 := fun x => if x = 0 then 0 else Q (T (Q.symm x))
  let G : E3 → E3 := fun x => if x = 0 then 0 else Q (T.symm (Q.symm x))
  have hF {x : E3} (hx : x ≠ 0) : F x = Q (T (Q.symm x)) := if_neg hx
  have hG {x : E3} (hx : x ≠ 0) : G x = Q (T.symm (Q.symm x)) := if_neg hx
  have bEy (x : E3) : ‖F x‖ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [F, hx]
    · rw [hF hx, clL _ (by rw [cvP, a4m]; exact norm_pos_iff.mpr hx),
        cvP, a4m]
  have buS (x : E3) : ‖G x‖ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [G, hx]
    · rw [hG hx, clL _ (by rw [npM, a4m]; exact norm_pos_iff.mpr hx),
        npM, a4m]
  have hFne {x : E3} (hx : x ≠ 0) : F x ≠ 0 :=
    norm_pos_iff.mp (by rw [bEy]; exact norm_pos_iff.mpr hx)
  have hGne {x : E3} (hx : x ≠ 0) : G x ≠ 0 :=
    norm_pos_iff.mp (by rw [buS]; exact norm_pos_iff.mpr hx)
  have hGF (x : E3) : G (F x) = x := by
    by_cases hx : x = 0
    · simp [F, G, hx]
    · rw [hG (hFne hx), hF hx, Q.left_inv (bdQ hx), T.symm_apply_apply,
        Q.right_inv (npN hx)]
  have hFG (x : E3) : F (G x) = x := by
    by_cases hx : x = 0
    · simp [F, G, hx]
    · rw [hF (hGne hx), hG hx, Q.left_inv (add6 hx), T.apply_symm_apply,
        Q.right_inv (npN hx)]
  have emQ : EqOn F D.isometry (closedBall 0 a) := by
    intro x apn
    by_cases hx : x = 0
    · simp [F, hx]
    · have hxn : ‖x‖ ≤ a := mem_closedBall_zero_iff.mp apn
      have ht := D.lnF hab (Q.symm x)
        (by rw [a4m]; exact hxn)
      rw [hF hx, ht, hQf, a4m]
      change ‖x‖ • D.isometry (Q.symm x).1.val = D.isometry x
      rw [add5 x hx, map_smul, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have erf : EqOn G D.isometry.symm (closedBall 0 a) := by
    intro x hx
    have cvO : G x ∈ closedBall 0 a := by
      simpa only [mem_closedBall_zero_iff, buS] using hx
    apply D.isometry.injective
    rw [D.isometry.apply_symm_apply, ← emQ cvO, hFG]
  have hsmooth (H : E3 → E3)
      (K : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (aZ × ℝ) (aZ × ℝ) ∞)
      (A : E3 ≃ₗᵢ[ℝ] E3) (iJ : EqOn H A (closedBall 0 a))
      (aHg : ∀ x ≠ 0, H x = Q (K (Q.symm x))) :
      Qh (𝓡 3) (𝓡 3) ∞ H := by
    intro x
    by_cases hx : x = 0
    · subst x
      have hA : Qh (𝓡 3) (𝓡 3) ∞ (A : E3 → E3) :=
        A.toContinuousLinearEquiv.toDiffeomorph.contMDiff
      apply hA.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds (0 : E3) ha] with y hy
      exact iJ (ball_subset_closedBall hy)
    · have hlocal : ContMDiffOn (𝓡 3) (𝓡 3) ∞
          (fun y => Q (K (Q.symm y))) Q.target :=
        hQ.comp_contMDiffOn (K.contMDiff.comp_contMDiffOn hQi)
      apply (hlocal.contMDiffAt (Q.open_target.mem_nhds (npN hx))).congr_of_eventuallyEq
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact aHg y hy
  let d : Qg (𝓡 3) (𝓡 3) E3 E3 ∞ :=
    { toFun := F
      invFun := G
      left_inv := hGF
      right_inv := hFG
      contMDiff_toFun := hsmooth F T D.isometry emQ (fun _ hx => hF hx)
      contMDiff_invFun := hsmooth G T.symm D.isometry.symm erf (fun _ hx => hG hx) }
  have o9 (q : aZ) (r : ℝ) (hr : b ≤ r) :
      d (r • q.val) = r • (f q).val := by
    have hrpos : 0 < r := (ha.trans hab).trans_le hr
    have hne : r • q.val ≠ 0 :=
      smul_ne_zero hrpos.ne' (ne_zero_of_mem_unit_sphere q)
    change F (r • q.val) = _
    rw [hF hne, ← hQf (q, r), Q.left_inv (by rw [hQs]; exact ⟨mem_univ _, hrpos⟩),
      D.vcA hab (q, r) hr, hQf]
  refine ⟨d, bEy, buS, emQ, erf, o9, ?_, ?_, ?_⟩
  · intro q r hr
    calc
      d.symm (r • (f q).val) = d.symm (d (r • q.val)) := congrArg d.symm (o9 q r hr).symm
      _ = r • q.val := d.symm_apply_apply _
  · intro R
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change F x ∈ ball 0 R
      simpa only [mem_ball_zero_iff, bEy] using hx
    · intro hy
      refine ⟨d.symm y, ?_, d.apply_symm_apply y⟩
      change G y ∈ ball 0 R
      simpa only [mem_ball_zero_iff, buS] using hy
  · intro R
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change F x ∈ closedBall 0 R
      simpa only [mem_closedBall_zero_iff, bEy] using hx
    · intro hy
      refine ⟨d.symm y, ?_, d.apply_symm_apply y⟩
      change G y ∈ closedBall 0 R
      simpa only [mem_closedBall_zero_iff, buS] using hy
end PoincareMT.M25.abJ.cgm
end
section
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ.aY1
theorem add7
    {W : Type u} [TopologicalSpace W] [ChartedSpace E3 W]
    [IsManifold (𝓡 3) ∞ W]
    (a3D : Diffeomorph (𝓡 3) (𝓡 3) W E3 ∞)
    (e : OpenPartialHomeomorph (aZ × ℝ) W)
    {a b c h δ tl tm : ℝ}
    (S : aY1 (fun p => a3D (e (p.1, c + h * p.2))) δ)
    (hsource : e.source = univ ×ˢ Ioo a b)
    (j6 : ∀ d ∈ Ioo a b, IsCompact (e.aJZ b d)ᶜ)
    (hh : 0 < h) (ha : a < c - h) (hb : c + h < b)
    (hδ : 0 ≤ δ) (hlo : δ < tl) (hlm : tl < tm) (hhi : tm < 1) :
    let l := c + h * tl
    let m := c + h * tm
    let rL := S.radial tl
    let rM := S.radial tm
    ∃ I : OpenPartialHomeomorph W E3,
      I.source = interior (e.aJZ b m)ᶜ ∧
      I.target = ball 0 rM ∧
      (I.symm : E3 → W) = (fun z => a3D.symm (S.chart z)) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ I I.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ I.symm I.target ∧
      (∀ x ∈ I.source, S.chart (I x) = a3D x) ∧
      (∀ q : aZ, ∀ t ∈ Ico δ tm,
        e (q, c + h * t) ∈ I.source ∧
        I (e (q, c + h * t)) = S.radial t • (S.amf q).1) ∧
      I.source ∪ e.aJZ b l = univ ∧
      I.source ∩ e.aJZ b l = e '' (univ ×ˢ Ioo l m) ∧
      I.target ∪ {z : E3 | rL < ‖z‖} = univ ∧
      I.target ∩ {z : E3 | rL < ‖z‖} = {z : E3 | rL < ‖z‖ ∧ ‖z‖ < rM} := by
  let l := c + h * tl
  let m := c + h * tm
  let rL := S.radial tl
  let rM := S.radial tm
  have htl : tl ∈ Ico δ 1 := ⟨hlo.le, hlm.trans hhi⟩
  have htm : tm ∈ Ico δ 1 := ⟨(hlo.trans hlm).le, hhi⟩
  have ju (t : ℝ) (ht : t ∈ Ico δ 1) : c + h * t ∈ Ioo a b := by
    have ht0 : 0 ≤ t := hδ.trans ht.1
    have hmul := mul_lt_mul_of_pos_left ht.2 hh
    have hnonneg : 0 ≤ h * t := mul_nonneg hh.le ht0
    constructor <;> nlinarith
  have hl : l ∈ Ioo a b := ju tl htl
  have hm : m ∈ Ioo a b := ju tm htm
  have eFj : l < m := by
    change c + h * tl < c + h * tm
    linarith [mul_lt_mul_of_pos_left hlm hh]
  have hrLM : rL < rM := S.bjd htl htm hlm
  have hrM : rM < S.radius := S.cIm tm htm
  have kH := S.npL
    a3D.toHomeomorph e hsource j6 hh ha hb hδ (hlo.trans (hlm.trans hhi))
  obtain ⟨C, hCs, _, hC, _, hCi⟩ := S.e6s
  have cQ : ball (0 : E3) rM ⊆ C.source := by
    rw [hCs]
    exact ball_subset_ball hrM.le
  let CM := C.restrOpen (ball 0 rM) isOpen_ball
  have npO : CM.source = ball 0 rM := inter_eq_right.mpr cQ
  have i6n : (CM : E3 → E3) = S.chart := hC
  have rRJ : CM.target = S.chart '' ball 0 rM := by
    rw [← CM.image_source_eq_target, npO, i6n]
  have add9 : CM.target ⊆ C.target := by
    rw [rRJ, ← hC]
    rintro x ⟨z, hz, rfl⟩
    exact C.map_source (cQ hz)
  let I := a3D.toHomeomorph.transOpenPartialHomeomorph CM.symm
  have hIt : I.target = ball 0 rM := npO
  have hIi : (I.symm : E3 → W) = fun z => a3D.symm (S.chart z) := by
    funext z
    change a3D.symm (CM z) = a3D.symm (S.chart z)
    rw [i6n]
  have hIs : I.source = interior (e.aJZ b m)ᶜ := by
    rw [S.addM
      a3D.toHomeomorph e hsource j6 hh ha hb hδ htm]
    change a3D ⁻¹' CM.target = a3D.symm '' (S.chart '' ball 0 rM)
    rw [rRJ]
    ext x
    constructor
    · intro hx
      exact ⟨a3D x, hx, a3D.symm_apply_apply x⟩
    · rintro ⟨z, hz, rfl⟩
      change a3D (a3D.symm z) ∈ S.chart '' ball 0 rM
      rwa [a3D.apply_symm_apply]
  have cW : frontier (e.aJZ b m) = e.bMG m := by
    calc
      frontier (e.aJZ b m) = frontier (e.aJZ b m)ᶜ :=
        (frontier_compl _).symm
      _ = frontier (a3D.symm '' (S.chart '' closedBall 0 rM)) := by
        rw [S.rRx
          a3D.toHomeomorph e hsource j6 hh ha hb hδ htm]
        rfl
      _ = e.bMG m := by
        simpa only [kH, one_mul, Diffeomorph.coe_toHomeomorph_symm, rM, m] using
          S.npJ a3D.toHomeomorph e htm
  have hclosure : closure (e.aJZ b m) =
      e.aJZ b m ∪ e.bMG m := by
    rw [closure_eq_self_union_frontier, cW]
  have lML : closure (e.aJZ b m) ⊆ e.aJZ b l := by
    rw [hclosure]
    apply union_subset ((e.adb6 b) eFj.le)
    rintro x ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
    have hs' : s = m := hs
    exact ⟨(q, s), ⟨mem_univ _, hs' ▸ ⟨eFj, hm.2⟩⟩, rfl⟩
  have e0p : I.source = (closure (e.aJZ b m))ᶜ := by
    rw [hIs, interior_compl]
  have sO (x : W) (hx : x ∈ e.target) :
      x ∈ e.bMG m ↔ (e.symm x).2 = m := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzm : z.2 = m := hz.2
      have hzs : z ∈ e.source := by
        rw [hsource]
        exact ⟨mem_univ _, hzm ▸ hm⟩
      rw [e.left_inv hzs]
      exact hzm
    · intro hxm
      exact ⟨e.symm x, ⟨mem_univ _, hxm⟩, e.right_inv hx⟩
  refine ⟨I, hIs, hIt, hIi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ CM.symm CM.target :=
      hCi.contMDiffOn.mono add9
    exact hi.comp a3D.contMDiff.contMDiffOn (fun _ hx => hx)
  · rw [hIi, hIt]
    exact a3D.symm.contMDiff.comp_contMDiffOn
      (S.a4n.mono (ball_subset_ball hrM.le)).contMDiffOn
  · intro x hx
    change S.chart (CM.symm (a3D x)) = a3D x
    rw [← i6n]
    exact CM.right_inv hx
  · intro q t ht
    have ht1 : t ∈ Ico δ 1 := ⟨ht.1, ht.2.trans hhi⟩
    have hv : S.radial t • (S.amf q).1 ∈ CM.source := by
      rw [npO, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
        mem_sphere_zero_iff_norm.mp (S.amf q).2, mul_one,
        abs_of_pos (S.bqT t ht1)]
      exact S.bjd ht1 htm ht.2
    have ad6 : S.chart (S.radial t • (S.amf q).1) =
        a3D (e (q, c + h * t)) := by
      simpa only [kH, one_mul] using S.cRC q t ht1
    constructor
    · change a3D (e (q, c + h * t)) ∈ CM.target
      rw [← ad6, ← i6n]
      exact CM.map_source hv
    · change CM.symm (a3D (e (q, c + h * t))) =
        S.radial t • (S.amf q).1
      rw [← ad6, ← i6n, CM.left_inv hv]
  · rw [e0p]
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hx : x ∈ closure (e.aJZ b m)
    · exact Or.inr (lML hx)
    · exact Or.inl hx
  · ext x
    constructor
    · rintro ⟨hxI, hxL⟩
      have hxnot : x ∉ closure (e.aJZ b m) := by
        rwa [e0p] at hxI
      obtain ⟨hxt, hs⟩ := (e.ggm hsource hl.1 x).mp hxL
      have hsm : (e.symm x).2 < m := by
        by_contra! hle
        rcases hle.lt_or_eq with hlt | heq
        · exact hxnot (subset_closure
            ((e.ggm hsource hm.1 x).mpr ⟨hxt, hlt, hs.2⟩))
        · apply hxnot
          rw [hclosure]
          exact Or.inr ((sO x hxt).mpr heq.symm)
      exact ⟨e.symm x, ⟨mem_univ _, hs.1, hsm⟩, e.right_inv hxt⟩
    · rintro ⟨z, ⟨_, hz⟩, rfl⟩
      have hzs : z ∈ e.source := by
        rw [hsource]
        exact ⟨mem_univ _, hl.1.trans hz.1, hz.2.trans hm.2⟩
      refine ⟨?_, ⟨z, ⟨mem_univ _, hz.1, hz.2.trans hm.2⟩, rfl⟩⟩
      rw [e0p]
      intro hx
      rw [hclosure] at hx
      rcases hx with hxM | hxS
      · have hs := ((e.ggm hsource hm.1 (e z)).mp hxM).2.1
        rw [e.left_inv hzs] at hs
        exact lt_asymm hz.2 hs
      · have hs := (sO (e z) (e.map_source hzs)).mp hxS
        rw [e.left_inv hzs] at hs
        exact hz.2.ne hs
  · rw [hIt]
    ext z
    simp only [mem_union, mem_ball_zero_iff, mem_ofPred_eq, mem_univ, iff_true]
    by_cases hz : ‖z‖ < rM
    · exact Or.inl hz
    · exact Or.inr (hrLM.trans_le (le_of_not_gt hz))
  · rw [hIt]
    ext z
    simp only [mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq]
    change (‖z‖ < rM ∧ rL < ‖z‖) ↔ (rL < ‖z‖ ∧ ‖z‖ < rM)
    exact and_comm
end PoincareMT.M25.abJ.aY1
end
section
open Set Metric
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
theorem adnz (ψ : aZ × ℝ → E3)
    (hψ : bIR ψ) (B : cxA E3 E3)
    (fq : B.boundary = ψ '' (univ ×ˢ {0}))
    (δ : ℝ) (hδ : 0 < δ) (_hδ1 : δ < 1) : Nonempty (aY1 ψ δ) := by
  obtain ⟨side, kH, lU, abY⟩ := adqR ψ hψ B fq
  obtain ⟨g, hg⟩ := adqZ ψ hψ B fq
  obtain ⟨R, hRs, hRf, hR, hRi, ns0⟩ := adqr ψ hψ g kH
  have hRS : sphere (0 : E3) 1 ⊆ R.source := by
    intro x hx
    rw [hRs]
    have hn := mem_sphere_zero_iff_norm.mp hx
    exact ⟨by linarith, by linarith⟩
  have nmj (x : E3) (hx : x ∈ sphere (0 : E3) 1) : R x = B.chart x := by
    let q : aZ := ⟨x, hx⟩
    have h := ns0 (g.symm q) 0 (by norm_num) (by norm_num)
    simp only [add_zero, one_smul, g.apply_symm_apply, mul_zero] at h
    exact h.trans (by simpa only [g.apply_symm_apply] using (hg (g.symm q)).symm)
  have cjI (x : E3) (hx : x ∈ R.source) (hn : 1 < ‖x‖) : R x ∉ B.cdP := by
    have hx2 : ‖x‖ < 2 := (hRs ▸ hx).2
    exact abY ⟨(g.symm (dvQ x), ‖x‖ - 1),
      ⟨mem_univ _, by constructor <;> linarith⟩, (hRf x).symm⟩
  obtain ⟨C, hCi, hCc, _hCb, hmatch⟩ :=
    adq0 B R hR hRi hRS nmj cjI
  obtain ⟨J, hJs, hJ, hJi, nbU, adq1⟩ :=
    adqm C R hRs hR hRi hmatch
      (fun x hx hn => by rw [hCc]; exact cjI x hx hn)
  have himage : R '' {x : E3 | 1 ≤ ‖x‖ ∧ ‖x‖ < 2} =
      (fun p : aZ × ℝ => ψ (p.1, side * p.2)) '' (univ ×ˢ Ico 0 1) := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨(g.symm (dvQ x), ‖x‖ - 1),
        ⟨mem_univ _, by constructor <;> linarith [hx.1, hx.2]⟩, (hRf x).symm⟩
    · rintro y ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
      have hr : 0 < 1 + s := by linarith [hs.1]
      refine ⟨(1 + s) • (g q : E3), ?_, ns0 q s (by linarith [hs.1]) hs.2⟩
      simp only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        norm_eq_of_mem_sphere, mul_one]
      constructor <;> linarith [hs.1, hs.2]
  have iOo : J '' ball 0 2 = J.target := by
    rw [← hJs]
    exact J.image_source_eq_target
  refine ⟨{
    side := side
    dBP := kH
    inside := B.inside
    cl3 := B.cl3
    jCi := B.jCi
    fg4 := B.fg4
    oRj := fq ▸ B.nsZ
    gya := fq ▸ B.gya
      (Module.one_lt_rank_of_one_lt_finrank (by simp [E3]))
    d8f := lU
    radius := 2
    chart := J
    amf := g
    radial := fun s => 1 + s
    a4n := hJs ▸ hJ
    jCj := hJs ▸ J.injOn
    ie7 := by rw [nbU, hCi, himage]
    ctO := ⟨J.symm, iOo.symm ▸ hJi,
      fun x hx => J.left_inv (hJs.symm ▸ hx)⟩
    bjd := fun _ _ _ _ hab => by dsimp; linarith
    bqT := fun s hs => by linarith [hs.1, hδ]
    cIm := fun s hs => by linarith [hs.2]
    cRC := ?_ }⟩
  intro q s hs
  have hs0 : 0 ≤ s := le_trans hδ.le hs.1
  have hr : 0 < 1 + s := by linarith
  have hn : ‖(1 + s) • (g q : E3)‖ = 1 + s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere, mul_one]
  rw [adq1 _ (by rw [hn]; linarith) (by rw [hn]; linarith [hs.2])]
  exact ns0 q s (by linarith) hs.2
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.M25.abJ
private instance i7g : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
theorem adnH (p : aZ)
    (f : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ) :
    ∃ (A : E3 ≃ₗᵢ[ℝ] E3)
      (N : ℝ → aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
      (k : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
      (U : Set aZ),
      Qh (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × aZ => N q.1 q.2) ∧
      (∀ x, N 0 x = azv A x) ∧
      (∀ x, N 1 (k x) = f x) ∧
      IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, k x = x := by
  let R := cxB p f
  obtain ⟨L, hL, hLp⟩ := adnG p p f
  change (L : E3 →L[ℝ] E3) = fderiv ℝ R (p : E3) at hL
  let B := a4P p L
  let g := f.trans B.symm
  let Q : E3 → E3 := fun x => L.symm (R x)
  have hR : DifferentiableAt ℝ R (p : E3) :=
    (nsm p f (ne_zero_of_mem_unit_sphere p)).differentiableAt
      (by simp)
  have hQ : DifferentiableAt ℝ Q (p : E3) :=
    (L.symm : E3 →L[ℝ] E3).differentiableAt.comp (p : E3) hR
  have hQp : Q (p : E3) = (p : E3) := by
    change L.symm (cxB p f (p : E3)) = (p : E3)
    rw [kyb, ← hLp, L.symm_apply_apply]
  have hDQ : fderiv ℝ Q (p : E3) = ContinuousLinearMap.id ℝ E3 := by
    have hd := (L.symm : E3 →L[ℝ] E3).hasFDerivAt.comp (p : E3) hR.hasFDerivAt
    change HasFDerivAt Q
      ((L.symm : E3 →L[ℝ] E3).comp (fderiv ℝ R (p : E3))) (p : E3) at hd
    rw [← hL, ContinuousLinearEquiv.coe_symm_comp_coe] at hd
    exact hd.fderiv
  have hgQ (q : aZ) : g q = aNj p (Q (q : E3)) := by
    change (a4P p L).symm (f q) =
      aNj p (L.symm (cxB p f (q : E3)))
    rw [adnI, kyb]
  have hgp : g p = p := by rw [hgQ, hQp, cDd]
  obtain ⟨W, hW, hW0, hh, hh0, hdh0⟩ :=
    adnK p g Q hQ hQp hDQ hgQ
  obtain ⟨r, hr, _, D, hD, hDI, hD0, hD1, aUU, _⟩ :=
    adnL hW hW0 hh hh0 hdh0
  let T := bNU (-p)
  have htarget (y : ℝ × ℝ) : y ∈ T.target :=
    i7h (-p) ▸ mem_univ y
  obtain ⟨C, hC, _, hCs, _, _, bM2⟩ :=
    rU0 (𝓡 2) T
      (i7h (-p)) (i7i (-p))
      (g1u (-p)) D hD hDI
      (isCompact_closedBall (0 : ℝ × ℝ) (2 * r))
      (fun t x hx => (aUU t x hx).1)
  have hC0 (x : aZ) : C 0 x = x := by
    by_cases hx : x ∈ T.source
    · rw [hC 0 x hx, hD0 0 le_rfl, T.left_inv hx]
    · apply (bM2 0 x _).1
      rintro ⟨y, _, heq⟩
      exact hx (heq ▸ T.map_target (htarget y))
  have hps : p ∈ T.source := by
    simpa only [T, ggP, mem_compl_iff, mem_singleton_iff] using
      ne_neg_of_mem_unit_sphere ℝ p
  let U := (T.source ∩ T ⁻¹' ball (0 : ℝ × ℝ) r) ∩ g ⁻¹' T.source
  have hU : IsOpen U :=
    (T.continuousOn.isOpen_inter_preimage T.open_source isOpen_ball).inter
      (T.open_source.preimage g.continuous)
  have hpU : p ∈ U := by
    refine ⟨⟨hps, ?_⟩, ?_⟩
    · change T p ∈ ball (0 : ℝ × ℝ) r
      rw [nsn]
      exact mem_ball_self hr
    · change g p ∈ T.source
      rw [hgp]
      exact hps
  have hC1 (x : aZ) (hx : x ∈ U) : C 1 x = g x := by
    rw [hC 1 x hx.1.1, hD1 1 le_rfl _ (ball_subset_closedBall hx.1.2)]
    change T.symm (T (g (T.symm (T x)))) = g x
    rw [T.left_inv hx.1.1, T.left_inv hx.2]
  let k := g.trans (C 1).symm
  have hk (x : aZ) (hx : x ∈ U) : k x = x := by
    change (C 1).symm (g x) = x
    rw [← hC1 x hx, (C 1).symm_apply_apply]
  obtain ⟨A, H, hH, _, hH0, hH1⟩ := adnC L
  let V (t : ℝ) := a4P p (H (1 - t))
  have hrev : ContDiff ℝ ∞ (fun q : ℝ × E3 => H (1 - q.1) q.2) :=
    hH.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have hVs : Qh (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × aZ => V q.1 q.2) :=
    adnM p (fun t => H (1 - t)) hrev
  have hV0 (x : aZ) : V 0 x = azv A x := by
    change aNj p (H (1 - 0) (x : E3)) = azv A x
    rw [sub_zero, hH1 1 le_rfl]
    exact adnN p x A
  have hV1 (x : aZ) : V 1 x = B x := by
    change aNj p (H (1 - 1) (x : E3)) =
      aNj p (L (x : E3))
    rw [sub_self, hH0 0 le_rfl]
  let N (t : ℝ) := (C t).trans (V t)
  have hNs : Qh (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × aZ => N q.1 q.2) :=
    hVs.comp (contMDiff_fst.prodMk hCs)
  refine ⟨A, N, k, U, hNs, ?_, ?_, hU, hpU, hk⟩
  · intro x
    change V 0 (C 0 x) = azv A x
    rw [hC0, hV0]
  · intro x
    change V 1 (C 1 ((C 1).symm (g x))) = f x
    rw [(C 1).apply_symm_apply, hV1]
    exact B.apply_symm_apply (f x)
end PoincareMT.M25.abJ
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw.aUX
private abbrev E2 := Qe Real (Fin 2)
private abbrev E3 := Qe Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private instance : ConnectedSpace S1 := isConnected_iff_connectedSpace.mp
  (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) zero_le_one)
variable {v : E3} {g : S2 → E3} {B : Set Real}
  {D : adw v g B} {C : Set S2} {h : S2 → Real} {a b : Real}
theorem muT (A : aUX D C h a b)
    (haD : a ≤ D.center) (q : S1) {t : Real} (ht : t ∈ Icc D.center b) :
    (q, t) ∈ A.chart.source := by
  rw [A.source]
  exact ⟨mem_univ _, by linarith [ht.1, A.avI],
    by linarith [ht.2, A.avI]⟩
theorem zND (A : aUX D C h a b)
    (haD : a ≤ D.center) (hDb : D.center < b) :
    A.chart '' (univ ×ˢ Ioo (a - A.delta) D.center) ⊆ D.chart '' ball 0 1 := by
  let V := A.chart '' (univ ×ˢ Ioo (a - A.delta) D.center)
  have hsub : univ ×ˢ Ioo (a - A.delta) D.center ⊆ A.chart.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    rw [A.source]
    exact ⟨mem_univ _, ht.1, by linarith [ht.2, A.avI]⟩
  have hconn : IsPreconnected V :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image A.chart
      (A.chart.continuousOn.mono hsub)
  have cW : Disjoint V (frontier (D.chart '' ball (0 : E2) 1)) := by
    rw [bBe.dcV zero_lt_one D.chart D.source D.smooth D.bru,
      ← A.boundary]
    apply disjoint_left.mpr
    rintro p ⟨⟨q, t⟩, hqt, rfl⟩ ⟨r, hr⟩
    have heq := congrArg Prod.snd (A.chart.injOn
      (A.muT haD r ⟨le_rfl, hDb.le⟩) (hsub hqt) hr)
    exact (ne_of_lt hqt.2.2) heq.symm
  obtain ⟨p, hp⟩ := D.cvZ.nonempty
  have a4g : p ∈ closure (D.chart '' ball (0 : E2) 1) := by
    rw [bBe.cnm zero_lt_one D.chart D.source]
    exact image_mono sphere_subset_closedBall hp
  obtain ⟨q, hq⟩ := A.boundary.symm ▸ hp
  let O := A.chart '' (univ ×ˢ Ioo (a - A.delta) b)
  have hOs : univ ×ˢ Ioo (a - A.delta) b ⊆ A.chart.source := by
    rintro ⟨r, t⟩ ⟨_, ht⟩
    rw [A.source]
    exact ⟨mem_univ _, ht.1, by linarith [ht.2, A.avI]⟩
  have hO : IsOpen O := A.chart.isOpen_image_of_subset_source
    (isOpen_univ.prod isOpen_Ioo) hOs
  have hpO : p ∈ O := by
    rw [← hq]
    exact mem_image_of_mem _ ⟨mem_univ _, by linarith [A.avI], hDb⟩
  obtain ⟨z, hzO, hzD⟩ := mem_closure_iff.mp a4g O hO hpO
  obtain ⟨⟨r, t⟩, hrt, rfl⟩ := hzO
  have ht : t < D.center := by
    by_contra hle
    have hge := le_of_not_gt hle
    have hh := A.fq1 (image_mono ball_subset_closedBall hzD)
    rw [A.by4 r t ⟨hge, hrt.2.2.le⟩] at hh
    have heq : t = D.center := le_antisymm hh hge
    have d8F : A.chart (r, t) ∈ frontier (D.chart '' ball (0 : E2) 1) := by
      rw [bBe.dcV zero_lt_one D.chart D.source D.smooth
        D.bru, ← A.boundary, heq]
      exact mem_range_self r
    exact d8F.2 ((D.chart.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans D.source)).interior_eq.symm ▸ hzD)
  exact Poincare.Topology.c3I
    (D.chart.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans D.source))
    hconn cW ⟨_, mem_image_of_mem _ ⟨mem_univ _, hrt.2.1, ht⟩, hzD⟩
theorem qwU (A : aUX D C h a b)
    (haD : a ≤ D.center) {c : Real} (hDc : D.center < c) (hcb : c ≤ b)
    (q : S1) {t : Real} (ht : t ∈ Ico D.center c) :
    A.chart (q, t) ∈ _root_.interior (A.bGK c) := by
  let O := A.chart '' (univ ×ˢ Ioo (a - A.delta) c)
  have hOs : univ ×ˢ Ioo (a - A.delta) c ⊆ A.chart.source := by
    rintro ⟨r, s⟩ ⟨_, hs⟩
    rw [A.source]
    exact ⟨mem_univ _, hs.1, by linarith [hs.2, A.avI]⟩
  have hO : IsOpen O := A.chart.isOpen_image_of_subset_source
    (isOpen_univ.prod isOpen_Ioo) hOs
  apply interior_maximal (t := O) ?_ hO
  · exact mem_image_of_mem _ ⟨mem_univ _, by linarith [ht.1, A.avI], ht.2⟩
  · rintro p ⟨⟨r, s⟩, ⟨_, hs⟩, rfl⟩
    by_cases hsd : s < D.center
    · exact Or.inl (image_mono ball_subset_closedBall
        (A.zND haD (hDc.trans_le hcb)
          (mem_image_of_mem _ ⟨mem_univ _, hs.1, hsd⟩)))
    · exact Or.inr (mem_image_of_mem _ ⟨mem_univ _, le_of_not_gt hsd, hs.2.le⟩)
theorem qq9 (A : aUX D C h a b)
    (haD : a ≤ D.center) {c : Real} (hDc : D.center < c) (hcb : c ≤ b) :
    D.chart '' closedBall (0 : E2) 1 ⊆ _root_.interior (A.bGK c) := by
  rintro p ⟨x, hx, rfl⟩
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hx) with hlt | heq
  · apply interior_maximal (t := D.chart '' ball (0 : E2) 1)
      (fun y hy => Or.inl (image_mono ball_subset_closedBall hy))
      (D.chart.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans D.source))
    exact mem_image_of_mem _ (mem_ball_zero_iff.mpr hlt)
  · have hb : D.chart x ∈ range (fun q : S1 => A.chart (q, D.center)) := by
      rw [A.boundary]
      exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr heq)
    obtain ⟨q, hq⟩ := hb
    rw [← hq]
    exact A.qwU haD hDc hcb q ⟨le_rfl, hDc⟩
theorem zB2 (A : aUX D C h a b)
    (haD : a ≤ D.center) {c : Real} (hDc : D.center < c) (hcb : c ≤ b) :
    frontier (A.bGK c) ⊆ range (fun q : S1 => A.chart (q, c)) := by
  intro p hp
  have hpK := (A.mrg haD hcb).isClosed.frontier_subset hp
  rcases hpK with hpD | ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
  · exact (hp.2 (A.qq9 haD hDc hcb hpD)).elim
  · rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact (hp.2 (A.qwU haD hDc hcb q ⟨ht.1, hlt⟩)).elim
    · exact mem_range_self q
theorem mrf (A : aUX D C h a b)
    {c : Real} (hDc : D.center ≤ c) (hcb : c ≤ b)
    {p : S2} (hp : p ∈ A.bGK c) : inner Real v (g p) ≤ c := by
  rcases hp with hp | ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
  · exact (A.fq1 hp).trans hDc
  · rw [A.by4 q t ⟨ht.1, ht.2.trans hcb⟩]
    exact ht.2
theorem zB1 (A : aUX D C h a b)
    (haD : a ≤ D.center) {c : Real} (hc : c ∈ Icc D.center b) :
    let f := fun q : S1 => A.chart (q, c)
    ContMDiff (𝓡 1) (𝓡 2) ∞ f ∧ Injective f ∧
      ∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) f q) := by
  let f : S1 → S2 := fun q => A.chart (q, c)
  let j : S2 → S1 := fun p => (A.chart.symm p).1
  have hs (q : S1) := A.muT haD q hc
  have hf : ContMDiff (𝓡 1) (𝓡 2) ∞ f := fun q =>
    (A.smooth.contMDiffAt (A.chart.open_source.mem_nhds (hs q))).comp q
      ((contMDiff_id.prodMk contMDiff_const) q)
  have hjf : j ∘ f = id := by
    funext q
    exact congrArg Prod.fst (A.chart.left_inv (hs q))
  refine ⟨hf, (fun p q hpq => congrArg Prod.fst (A.chart.injOn (hs p) (hs q) hpq)), ?_⟩
  intro q
  have hj : MDifferentiableAt (𝓡 2) (𝓡 1) j (f q) :=
    (contMDiff_fst.contMDiffAt.comp (f q)
      (A.bru.contMDiffAt
        (A.chart.open_target.mem_nhds (A.chart.map_source (hs q))))).mdifferentiableAt (by simp)
  have hd := mfderiv_comp q hj (hf.mdifferentiable (by simp) q)
  rw [hjf, mfderiv_id] at hd
  intro x y hxy
  have hh := congrArg (mfderiv (𝓡 2) (𝓡 1) j (f q)) hxy
  exact (congrArg (fun L => L x) hd).trans (hh.trans (congrArg (fun L => L y) hd).symm)
end Poincare.Manifold.kG.adw.aUX
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private theorem zW0
    {X ι : Type*} [Qb X] [Finite ι]
    {C K : Set X} {E : ι → Set X}
    (hC : IsPreconnected C) (hK : IsClosed K) (hE : ∀ i, IsClosed (E i))
    (hpair : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hcover : C = K ∪ ⋃ i, E i)
    (aph : ∀ i, IsConnected (K ∩ E i)) : IsPreconnected K := by
  classical
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hK]
  intro U V hU hV hUV hdis
  let L : Set ι := {i | K ∩ E i ⊆ U}
  let R : Set ι := {i | K ∩ E i ⊆ V}
  let U' := (K ∩ U) ∪ ⋃ i ∈ L, E i
  let V' := (K ∩ V) ∪ ⋃ i ∈ R, E i
  have kH (i : ι) : i ∈ L ∨ i ∈ R :=
    isPreconnected_iff_subset_of_disjoint_closed.mp (aph i).isPreconnected U V hU hV
      (inter_subset_left.trans hUV) (by rw [hdis.inter_eq, inter_empty])
  have hU' : IsClosed U' := (hK.inter hU).union (L.toFinite.isClosed_biUnion (fun i _ => hE i))
  have hV' : IsClosed V' := (hK.inter hV).union (R.toFinite.isClosed_biUnion (fun i _ => hE i))
  have aKY : Disjoint U' V' := by
    apply Set.disjoint_left.mpr
    rintro x (hxU | hxU) (hxV | hxV)
    · exact Set.disjoint_left.mp hdis hxU.2 hxV.2
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxV
      exact Set.disjoint_left.mp hdis hxU.2 (hi ⟨hxU.1, hxi⟩)
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU
      exact Set.disjoint_left.mp hdis (hi ⟨hxV.1, hxi⟩) hxV.2
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxV
      by_cases hij : i = j
      · subst j
        obtain ⟨y, hy⟩ := (aph i).nonempty
        exact Set.disjoint_left.mp hdis (hi hy) (hj hy)
      · exact Set.disjoint_left.mp (hpair hij) hxi hxj
  have asK : C ⊆ U' ∪ V' := by
    rw [hcover]
    rintro x (hx | hx)
    · rcases hUV hx with hxU | hxV
      · exact Or.inl (Or.inl ⟨hx, hxU⟩)
      · exact Or.inr (Or.inl ⟨hx, hxV⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rcases kH i with hiL | hiR
      · exact Or.inl (Or.inr (mem_iUnion_of_mem i (mem_iUnion_of_mem hiL hi)))
      · exact Or.inr (Or.inr (mem_iUnion_of_mem i (mem_iUnion_of_mem hiR hi)))
  have hKsub : K ⊆ C := hcover ▸ subset_union_left
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC U' V' hU' hV' asK
      (by rw [aKY.inter_eq, inter_empty]) with hleft | hright
  · left
    intro x hx
    rcases hleft (hKsub hx) with hxU | hxE
    · exact hxU.2
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxE
      exact hi ⟨hx, hxi⟩
  · right
    intro x hx
    rcases hright (hKsub hx) with hxV | hxE
    · exact hxV.2
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxE
      exact hi ⟨hx, hxi⟩
private abbrev E2 := Qe Real (Fin 2)
private abbrev E3 := Qe Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private instance : ConnectedSpace S1 := isConnected_iff_connectedSpace.mp
  (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) zero_le_one)
private theorem zW1
    (F : Qa (S1 × Real) S2) {h : S2 → Real} {a b c : Real}
    (hab : a ≤ b) (hbc : b ≤ c) (hsub : univ ×ˢ Icc a b ⊆ F.source)
    (ju : ∀ q t, t ∈ Icc a b → h (F (q, t)) = t) :
    IsConnected ((F '' (univ ×ˢ Icc a b)) ∩ h ⁻¹' Icc b c) := by
  have heq : (F '' (univ ×ˢ Icc a b)) ∩ h ⁻¹' Icc b c =
      range (fun q : S1 => F (q, b)) := by
    ext p
    constructor
    · rintro ⟨⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩, hp⟩
      have hht := ju q t ht
      have htb : t = b := le_antisymm ht.2 (by simpa only [hht] using hp.1)
      exact ⟨q, by rw [htb]⟩
    · rintro ⟨q, rfl⟩
      refine ⟨mem_image_of_mem F ⟨mem_univ _, hab, le_rfl⟩, ?_⟩
      change h (F (q, b)) ∈ Icc b c
      rw [ju q b ⟨hab, le_rfl⟩]
      exact ⟨le_rfl, hbc⟩
  rw [heq]
  have hcont : Continuous (fun q : S1 => F (q, b)) :=
    F.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun q => hsub ⟨mem_univ _, hab, le_rfl⟩)
  simpa only [image_univ] using isConnected_univ.image _ hcont.continuousOn
private theorem zW2
    (F : Qa (S1 × Real) S2) {h : S2 → Real} {a b c : Real}
    (hab : a ≤ b) (hbc : b ≤ c) (hsub : univ ×ˢ Icc b c ⊆ F.source)
    (ju : ∀ q t, t ∈ Icc b c → h (F (q, t)) = t) :
    IsConnected ((F '' (univ ×ˢ Icc b c)) ∩ h ⁻¹' Icc a b) := by
  have heq : (F '' (univ ×ˢ Icc b c)) ∩ h ⁻¹' Icc a b =
      range (fun q : S1 => F (q, b)) := by
    ext p
    constructor
    · rintro ⟨⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩, hp⟩
      have hht := ju q t ht
      have htb : t = b := le_antisymm (by simpa only [hht] using hp.2) ht.1
      exact ⟨q, by rw [htb]⟩
    · rintro ⟨q, rfl⟩
      refine ⟨mem_image_of_mem F ⟨mem_univ _, le_rfl, hbc⟩, ?_⟩
      change h (F (q, b)) ∈ Icc a b
      rw [ju q b ⟨le_rfl, hbc⟩]
      exact ⟨hab, le_rfl⟩
  rw [heq]
  have hcont : Continuous (fun q : S1 => F (q, b)) :=
    F.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun q => hsub ⟨mem_univ _, le_rfl, hbc⟩)
  simpa only [image_univ] using isConnected_univ.image _ hcont.continuousOn
namespace adw.axt
variable {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
theorem fq5 (A : axt v g B C)
    (D : adw v g B) (hD : D ∈ A.caps) :
    D.center ∈ Ioo A.lowerBound A.upperBound := by
  obtain ⟨p, hp⟩ := D.cvZ.nonempty
  have hpC := ((dr8 A.caps A.eYt A.ezJ D hD).superset hp).1
  have hh := ((A.cUo p hpC).eq_of_nhds).trans (D.cv4 p hp)
  exact hh ▸ A.fq9 p hpC
theorem zW3 (A : axt v g B C) (i : A.a67) :
    IsCompact (A.c3O i) := by
  rcases i with D | D
  · let F := A.lower D.1.1 D.1.2 D.2
    have hsource : univ ×ˢ Icc D.1.1.center A.adT ⊆ F.chart.source := by
      rintro ⟨q, t⟩ ⟨_, ht⟩
      rw [F.source]
      exact ⟨mem_univ _, by linarith [(A.fq5 D.1.1 D.1.2).1, F.avI, ht.1],
        by linarith [F.avI, ht.2]⟩
    exact (isCompact_univ.prod isCompact_Icc).image_of_continuousOn (F.chart.continuousOn.mono hsource)
  · let F := A.upper D.1.1 D.1.2 D.2
    change IsCompact F.region
    rw [F.cnr]
    have hsource : univ ×ˢ Icc A.adM D.1.1.center ⊆ F.chart.source := by
      rintro ⟨q, t⟩ ⟨_, ht⟩
      rw [F.source]
      exact ⟨mem_univ _, by linarith [F.reflected.avI, ht.1],
        by linarith [(A.fq5 D.1.1 D.1.2).2, F.reflected.avI, ht.2]⟩
    exact (isCompact_univ.prod isCompact_Icc).image_of_continuousOn (F.chart.continuousOn.mono hsource)
theorem zW4 (A : axt v g B C) (i : A.a67) :
    IsConnected (A.f3a ∩ A.c3O i) := by
  have heq : A.f3a ∩ A.c3O i =
      A.c3O i ∩ A.height ⁻¹' Icc A.adT A.adM := by
    ext p
    exact ⟨fun hp => ⟨hp.2, hp.1.2⟩,
      fun hp => ⟨⟨A.j54 i hp.1, hp.2⟩, hp.1⟩⟩
  rw [heq]
  rcases i with D | D
  · let F := A.lower D.1.1 D.1.2 D.2
    apply zW1 F.chart D.2.le A.bwz.le
    · rintro ⟨q, t⟩ ⟨_, ht⟩
      rw [F.source]
      exact ⟨mem_univ _, by linarith [(A.fq5 D.1.1 D.1.2).1, F.avI, ht.1],
        by linarith [F.avI, ht.2]⟩
    · intro q t ht
      have hpC := F.retained (mem_image_of_mem F.chart
        (show (q, t) ∈ univ ×ˢ Icc D.1.1.center A.adT from ⟨mem_univ _, ht⟩))
      exact ((A.cUo _ hpC).eq_of_nhds).trans (F.by4 q t ht)
  · let F := A.upper D.1.1 D.1.2 D.2
    change IsConnected (F.region ∩ _)
    rw [F.cnr]
    apply zW2 F.chart A.bwz.le D.2.le
    · rintro ⟨q, t⟩ ⟨_, ht⟩
      rw [F.source]
      exact ⟨mem_univ _, by linarith [F.reflected.avI, ht.1],
        by linarith [(A.fq5 D.1.1 D.1.2).2, F.reflected.avI, ht.2]⟩
    · intro q t ht
      have hpR : F.chart (q, t) ∈ F.region := F.cnr.superset
        (mem_image_of_mem _ ⟨mem_univ _, ht⟩)
      exact ((A.cUo _ (F.retained hpR)).eq_of_nhds).trans (F.by4 q t ht)
theorem zW5 (A : axt v g B C)
    (hC : IsPreconnected C) (hclosed : IsClosed C) : IsPreconnected A.f3a := by
  apply zW0 hC
    (hclosed.inter (isClosed_Icc.preimage A.dsc.continuous))
    (fun i => (A.zW3 i).isClosed) A.pairwise_disjoint
    A.qqv A.zW4
end adw.axt
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw.axt
open Poincare.Geometry.Manifold
private abbrev E2 := Qe Real (Fin 2)
private abbrev E3 := Qe Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
variable {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
abbrev aE1 (A : axt v g B C) :=
  {D : {D // D ∈ A.caps} // D.1.center < A.adT}
abbrev aLu (A : axt v g B C) :=
  {D : {D // D ∈ A.caps} // A.adM < D.1.center}
instance (A : axt v g B C) : Fintype A.aE1 := by
  classical
  infer_instance
instance (A : axt v g B C) : Fintype A.aLu := by
  classical
  infer_instance
def bhT (A : axt v g B C) (i : A.aE1) : S1 → S2 :=
  fun q => (A.lower i.1.1 i.1.2 i.2).chart (q, A.adT)
def bt5 (A : axt v g B C) (i : A.aLu) : S1 → S2 :=
  fun q => (A.upper i.1.1 i.1.2 i.2).chart (q, A.adM)
theorem j6l (A : axt v g B C) :
    {p | inner Real v (g p) ∈ Icc A.adT A.adM} ⊆ C := by
  intro p hp
  rw [A.ezJ]
  intro hcap
  obtain ⟨D, hD, x, hx, hxp⟩ := by simpa only [mem_iUnion, mem_image] using hcap
  have hout := A.j6c D hD x (ball_subset_closedBall hx)
  rw [← D.bGJ x (ball_subset_closedBall hx), hxp] at hout
  rcases hout with hl | hu
  · exact (not_lt_of_ge hp.1) hl
  · exact (not_lt_of_ge hp.2) hu
theorem gN1 (A : axt v g B C)
    (i : A.aE1) (q : S1) : inner Real v (g (A.bhT i q)) = A.adT :=
  (A.lower i.1.1 i.1.2 i.2).by4 q A.adT ⟨i.2.le, le_rfl⟩
theorem mvc (A : axt v g B C)
    (i : A.aLu) (q : S1) : inner Real v (g (A.bt5 i q)) = A.adM :=
  (A.upper i.1.1 i.1.2 i.2).by4 q A.adM ⟨le_rfl, i.2.le⟩
theorem j57 (A : axt v g B C)
    (i : A.aE1) (q : S1) : A.bhT i q ∈ A.c3O (.inl i) :=
  mem_image_of_mem _ ⟨mem_univ q, i.2.le, le_rfl⟩
theorem j58 (A : axt v g B C)
    (i : A.aLu) (q : S1) : A.bt5 i q ∈ A.c3O (.inr i) := by
  change A.bt5 i q ∈ (A.upper i.1.1 i.1.2 i.2).region
  rw [(A.upper i.1.1 i.1.2 i.2).cnr]
  exact mem_image_of_mem _ ⟨mem_univ q, le_rfl, i.2.le⟩
theorem ezM (A : axt v g B C) :
    (⋃ i, range (A.bhT i)) = {p | inner Real v (g p) = A.adT} := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨i, q, rfl⟩ := by simpa only [mem_iUnion, mem_range] using hp
    exact A.gN1 i q
  · intro p hp
    have hpC := A.j6l
      (show inner Real v (g p) ∈ Icc A.adT A.adM by
        rw [hp]; exact ⟨le_rfl, A.bwz.le⟩)
    have hph : A.height p = A.adT := (A.cUo p hpC).eq_of_nhds.trans hp
    have hcov := A.ezX.superset ⟨hpC, hph.le⟩
    obtain ⟨D, hD, hDc, ⟨q, t⟩, ⟨_, ht⟩, heq⟩ := by
      simpa only [mem_iUnion, aUX.region, mem_image, mem_prod] using hcov
    have htc : t = A.adT := by
      have hh := (A.lower D hD hDc).by4 q t ht
      rw [heq, hp] at hh
      exact hh.symm
    exact mem_iUnion.mpr ⟨⟨⟨D, hD⟩, hDc⟩, q, by simpa [bhT, htc] using heq⟩
theorem gNX (A : axt v g B C) :
    (⋃ i, range (A.bt5 i)) = {p | inner Real v (g p) = A.adM} := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨i, q, rfl⟩ := by simpa only [mem_iUnion, mem_range] using hp
    exact A.mvc i q
  · intro p hp
    have hpC := A.j6l
      (show inner Real v (g p) ∈ Icc A.adT A.adM by
        rw [hp]; exact ⟨A.bwz.le, le_rfl⟩)
    have hph : A.height p = A.adM := (A.cUo p hpC).eq_of_nhds.trans hp
    have hcov := A.ezY.superset ⟨hpC, hph.ge⟩
    obtain ⟨D, hD, hcD, hpD⟩ := by simpa only [mem_iUnion] using hcov
    rw [(A.upper D hD hcD).cnr] at hpD
    obtain ⟨⟨q, t⟩, ⟨_, ht⟩, heq⟩ := hpD
    have htc : t = A.adM := by
      have hh := (A.upper D hD hcD).by4 q t ht
      rw [heq, hp] at hh
      exact hh.symm
    exact mem_iUnion.mpr ⟨⟨⟨D, hD⟩, hcD⟩, q, by simpa [bt5, htc] using heq⟩
theorem mu7
    (F : Qa (S1 × Real) S2)
    (hF : ContMDiffOn Iprod (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) Iprod ∞ F.symm F.target)
    (t : Real) (ht : ∀ q, (q, t) ∈ F.source) :
    Qh (𝓡 1) (𝓡 2) ∞ (fun q : S1 => F (q, t)) ∧
      Injective (fun q : S1 => F (q, t)) ∧
      ∀ q : S1, Injective (mfderiv (𝓡 1) (𝓡 2) (fun q : S1 => F (q, t)) q) := by
  let D : PartialDiffeomorph Iprod (𝓡 2) (S1 × Real) S2 ∞ :=
    { F with contMDiffOn_toFun := hF, contMDiffOn_invFun := hFi }
  refine ⟨?_, ?_, ?_⟩
  · intro q
    exact (hF.contMDiffAt (F.open_source.mem_nhds (ht q))).comp q
      ((contMDiff_id.prodMk contMDiff_const) q)
  · intro q q' heq
    exact congrArg Prod.fst (F.injOn (ht q) (ht q') heq)
  · intro q
    have hpair : MDifferentiableAt (𝓡 1) Iprod (fun q : S1 => (q, t)) q :=
      ((contMDiff_id (n := ∞)).prodMk (contMDiff_const (c := t)) q).mdifferentiableAt (by simp)
    have hloc : IsLocalDiffeomorphAt Iprod (𝓡 2) ∞ F (q, t) :=
      D.isLocalDiffeomorphAt Iprod (𝓡 2) ∞ (ht q)
    change Injective (mfderiv (𝓡 1) (𝓡 2) (F ∘ fun q : S1 => (q, t)) q)
    rw [mfderiv_comp q (hloc.contMDiffAt.mdifferentiableAt (by simp)) hpair]
    apply (hloc.mfderivToContinuousLinearEquiv (by simp)).injective.comp
    change Injective (mfderiv (𝓡 1) Iprod
      (fun q : S1 => (id q, (fun _ : S1 => t) q)) q)
    rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,
      mfderiv_id, mfderiv_const]
    intro u w heq
    exact congrArg Prod.fst heq
theorem zNy
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g) (hv : ‖v‖ = 1)
    (s : S1 → S2) (hs : Qh (𝓡 1) (𝓡 2) ∞ s) (hsi : Injective s)
    (hsd : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) s q))
    {c : Real} (hh : ∀ q, inner Real v (g (s q)) = c) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, (Real ∙ v)ᗮ) ∞
      (fun q => (Real ∙ v)ᗮ.orthogonalProjectionOnto (g (s q))) := by
  have hgs : Qh (𝓡 1) (𝓡 3) ∞ (g ∘ s) := hg.contMDiff.comp hs
  have hgd (q : S1) : Injective (mfderiv (𝓡 1) (𝓡 3) (g ∘ s) q) := by
    rw [mfderiv_comp q (hg.contMDiff.mdifferentiable (by simp) (s q))
      (hs.mdifferentiable (by simp) q)]
    exact (ccE hg (s q)).comp (hsd q)
  exact bj0
    ((Real ∙ v)ᗮ.orthogonalProjectionOnto.contMDiff.comp hgs)
    (g6c hv hh (hg.isEmbedding.injective.comp hsi))
    (jeb hv hgs hh hgd)
theorem eeN (A : axt v g B C) (i : A.aE1) :
    Qh (𝓡 1) (𝓡 2) ∞ (A.bhT i) ∧ Injective (A.bhT i) ∧
      ∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) (A.bhT i) q) := by
  let F := A.lower i.1.1 i.1.2 i.2
  apply mu7 F.chart F.smooth F.bru A.adT
  intro q
  rw [F.source]
  exact ⟨mem_univ _, by linarith [A.eYA, F.avI], by linarith [F.avI]⟩
theorem j59 (A : axt v g B C) (i : A.aLu) :
    Qh (𝓡 1) (𝓡 2) ∞ (A.bt5 i) ∧ Injective (A.bt5 i) ∧
      ∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) (A.bt5 i) q) := by
  let F := A.upper i.1.1 i.1.2 i.2
  apply mu7 F.chart F.smooth F.bru A.adM
  intro q
  rw [F.source]
  exact ⟨mem_univ _, by linarith [F.reflected.avI],
    by linarith [A.eYB, F.reflected.avI]⟩
theorem gN2 (A : axt v g B C) :
    Injective (fun z : A.aE1 × S1 => A.bhT z.1 z.2) := by
  rintro ⟨i, q⟩ ⟨j, z⟩ heq
  change A.bhT i q = A.bhT j z at heq
  have hij : i = j := by
    by_contra hne
    exact disjoint_left.mp (A.pairwise_disjoint (fun h => hne (Sum.inl.inj h)))
      (A.j57 i q) (heq.symm ▸ A.j57 j z)
  subst j
  exact Prod.ext rfl ((A.eeN i).2.1 heq)
theorem j7V (A : axt v g B C) :
    Injective (fun z : A.aLu × S1 => A.bt5 z.1 z.2) := by
  rintro ⟨i, q⟩ ⟨j, z⟩ heq
  change A.bt5 i q = A.bt5 j z at heq
  have hij : i = j := by
    by_contra hne
    exact disjoint_left.mp (A.pairwise_disjoint (fun h => hne (Sum.inr.inj h)))
      (A.j58 i q) (heq.symm ▸ A.j58 j z)
  subst j
  exact Prod.ext rfl ((A.j59 i).2.1 heq)
end Poincare.Manifold.kG.adw.axt
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem cEJ.q43
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] {A L : SimplicialComplex ℝ E} [Fintype A.faces]
    (hLA : L ≤ A)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (kL : ∀ t ∈ A.faces, (∀ v ∈ t, v ∈ L.vertices) → t ∈ L.faces)
    (aIs : ∀ t ∈ L.faces, t.card ≤ 2)
    {n : ℕ} {p : Fin (n + 3) → E} (hpi : Function.Injective p)
    (hpv : range p = L.vertices)
    (hpf : ∀ s : Finset E, s ∈ L.faces ↔ s.Nonempty ∧
      ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)})
    (abz : ∀ v ∈ L.vertices, IsConnected (A.link v).space)
    (D : cEJ A L p) :
    ∃ c : m9 1 (1 / 8) ≃ₜ (A.ai9 L).space,
      c.f8 ∧ c.symm.f8 ∧
      (∀ x : m9 1 (1 / 8), (c x : E) ∈ L.space ↔ depth 1 x = 0) ∧
      ∀ x : m9 1 (1 / 8),
        (c x : E) ∈
          (A.aaB.auK (A.ai9 L)).space ↔
        depth 1 x = -(1 / 8 : ℝ) ∨ depth 1 x = 1 / 8 := by
  classical
  let B := fun j ↦ (A.m6 {p j}).space
  let J := fun j ↦ (A.m6 {p j, p (finRotate (n + 3) j)}).space
  obtain ⟨hadj, lZ, _, _, acH, _, _, hcover⟩ :=
    A.gQ2 L hLA kL p hpi hpv hpf
  have hnext (j : Fin (n + 2)) : finRotate (n + 3) j.castSucc = j.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    · rfl
    · intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at hh
      omega
  have hadj' (j : Fin (n + 2)) : B j.castSucc ∩ B j.succ = J j.castSucc := by
    simpa only [B, J, hnext] using hadj j
  have cmT : B 0 ∩ B (Fin.last (n + 2)) = J (Fin.last (n + 2)) := by
    simpa only [B, J, finRotate_last] using lZ
  obtain ⟨sigma, oO, himage, ae5, abD⟩ :=
    q3v B J D.joint D.map D.dIX D.lower D.upper hadj' cmT acH
  have mJ := q3w B D.map sigma ae5 L.space D.axis
  obtain ⟨c, hc, hci, p8, lP⟩ :=
    q3x sigma oO abD L.space mJ
  have htarget : sigma '' (alP 0 ×ˢ Icc (0 : ℝ) (n + 3)) =
      (A.ai9 L).space := himage.trans hcover
  let c' := c.trans (Homeomorph.setCongr htarget)
  have hc' : c'.f8 := by
    obtain ⟨f, hf, hval⟩ := hc
    exact ⟨f, hf, hval⟩
  have j8 : ∀ z ∈ alP 0 ×ˢ Icc (0 : ℝ) (n + 3),
      sigma z ∈
        (A.aaB.auK (A.ai9 L)).space ↔
        z.1.2 = -1 ∨ z.1.2 = 1 := by
    let t : Fin (n + 4) → ℝ := fun i ↦ i.val
    have ht : StrictMono t := fun _ _ h ↦ Nat.cast_lt.mpr h
    intro z hz
    have hzt : z.2 ∈ Icc (t 0) (t (Fin.last (n + 3))) := by
      simpa only [t, Fin.val_zero, Fin.val_last, Nat.cast_zero, Nat.cast_add, Nat.cast_ofNat]
        using hz.2
    obtain ⟨i, hi⟩ := ht.monotone.bpv hzt
    have hi' : z.2 ∈ Icc (i.val : ℝ) (i.val + 1) := by
      simpa only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hi
    rw [ae5 i ⟨z, hz.1, hi'⟩]
    exact D.abf8 hpure k9 hLA kL aIs hpi hpv hpf abz i _
  refine ⟨c', hc', hc'.symm, lP, ?_⟩
  intro x
  obtain ⟨s, hs, hx⟩ := a4R
    (show (0 : ℝ) < 1 / 8 by norm_num) (show 4 * (1 / 8 : ℝ) < 1 by norm_num) x
  have hu := arO.mp x.property
  let u : Icc (-(1 / 8 : ℝ)) (1 / 8) := ⟨depth 1 x, hu⟩
  have hxs : x = ⟨aen 1 (by norm_num) ((s : AddCircle (4 * (1 : ℝ))), u),
      _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ :=
    Subtype.ext                        hx
  have hv : (c x : E) = sigma ((0, 8 * (u : ℝ)), ((n : ℝ) + 3) / 4 * s) := by
    rw [hxs]
    exact p8 s (by simpa only [mul_one] using hs) u
  change (c x : E) ∈ _ ↔ _
  rw [hv]
  have hsource : ((0, 8 * (u : ℝ)), ((n : ℝ) + 3) / 4 * s) ∈
      alP 0 ×ˢ Icc (0 : ℝ) (n + 3) := by
    refine ⟨(kkf _).mpr ⟨rfl, ?_⟩, ?_⟩
    · constructor <;> linarith [u.property.1, u.property.2]
    · have hn : 0 < (n : ℝ) + 3 := by positivity
      have hs' : s ∈ Icc (0 : ℝ) 4 := by simpa only [mul_one] using hs
      constructor <;> nlinarith [hs'.1, hs'.2]
  rw [j8 _ hsource]
  change (8 * depth 1 x = -1 ∨ 8 * depth 1 x = 1) ↔ _
  constructor <;> rintro (h | h)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU.cjg
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
  {D : a9E step K j R Rim}
  {a b : K.space} {W : Set s.Carrier} {ε : ℝ}
  (N : cjg D a b W ε)
theorem eim : N.support.space ⊆ (N.window.right.trans N.chart).target := by
  intro z hz
  exact ⟨N.aTZ hz, N.window.bG6.symm.subset
    ((N.bc4 (N.chart.map_target (N.aTZ hz))).2.2)⟩
theorem iT4 (u : I) (x : t.Carrier) :
    N.ambient u x ∈ (N.window.right.trans N.chart).source ↔
      x ∈ (N.window.right.trans N.chart).source := by
  let B := N.window.right.trans N.chart
  have hout (y : t.Carrier) (hy : y ∉ B.source) : N.ambient u y = y := by
    apply N.outside u
    rintro ⟨z, hz, rfl⟩
    exact hy (B.map_target (N.eim hz))
  constructor
  · intro hx
    by_contra hn
    exact hn (hout x hn ▸ hx)
  · intro hx
    by_contra hn
    have heq : N.ambient u x = x := (N.ambient u).injective (hout (N.ambient u x) hn)
    exact hn (heq.symm ▸ hx)
theorem iT5 (u : I) {x : t.Carrier}
    (hx : x ∈ (N.window.right.trans N.chart).source) :
    (N.window.right.trans N.chart) (N.ambient u x) =
      N.motion.map u ((N.window.right.trans N.chart) x) := by
  let B := N.window.right.trans N.chart
  rw [N.formula u hx]
  change B (B.symm (N.motion.map u (B x))) = N.motion.map u (B x)
  apply B.right_inv
  by_cases hz : B x ∈ N.support.space
  · exact N.eim ((N.motion.carrier u).subset
      (mem_image_of_mem (N.motion.map u) hz))
  · rw [N.motion.outside u (B x) (fun h ↦ hz (interior_subset h))]
    exact B.map_source hx
theorem iT3 :
    (N.window.right.trans N.chart) ''
      ((N.ambient 1 ∘ D.endpoint) '' K.space ∩ (N.window.right.trans N.chart).source) ∩
        N.support.space = N.bnE.space := by
  let B := N.window.right.trans N.chart
  have duz (z : V3) : N.motion.map 1 z ∈ N.support.space ↔ z ∈ N.support.space := by
    constructor
    · intro hz
      obtain ⟨y, hy, heq⟩ := (N.motion.carrier 1).symm.subset hz
      exact (N.motion.map 1).injective heq ▸ hy
    · intro hz
      exact (N.motion.carrier 1).subset (mem_image_of_mem (N.motion.map 1) hz)
  rw [N.e3e]
  apply Subset.antisymm
  · rintro z ⟨⟨y, ⟨⟨x, hx, hxy⟩, hyB⟩, hyz⟩, hzJ⟩
    have hxy' : N.ambient 1 (D.endpoint x) = y := hxy
    have hxB : D.endpoint x ∈ B.source :=
      (N.iT4 1 _).mp (hxy'.symm ▸ hyB)
    have heq : N.motion.map 1 (B (D.endpoint x)) = z :=
      (N.iT5 1 hxB).symm.trans ((congrArg B hxy).trans hyz)
    refine ⟨B (D.endpoint x), N.ayU.symm.subset ?_, heq⟩
    exact ⟨⟨D.endpoint x, ⟨mem_image_of_mem _ hx, hxB⟩, rfl⟩,
      (duz _).mp (heq.symm ▸ hzJ)⟩
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨⟨v, ⟨⟨x, hx, hxv⟩, hvB⟩, hvy⟩, hyJ⟩ := N.ayU.subset hy
    have hxB : D.endpoint x ∈ B.source := hxv.symm ▸ hvB
    have hxy : B (D.endpoint x) = y := (congrArg B hxv).trans hvy
    refine ⟨⟨N.ambient 1 (D.endpoint x),
      ⟨⟨x, hx, rfl⟩, (N.iT4 1 _).mpr hxB⟩, ?_⟩, (duz _).mpr hyJ⟩
    rw [N.iT5 1 hxB, hxy]
theorem iT2 (u : I) :
    (N.ambient u ∘ D.endpoint) '' K.space ∩ N.window.left.source =
      D.endpoint '' K.space ∩ N.window.left.source := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, hyx⟩, hxl⟩
    have heq : D.endpoint y = x := (N.ambient u).injective
      (hyx.trans (N.dhn u hxl).symm)
    exact ⟨⟨y, hy, heq⟩, hxl⟩
  · rintro ⟨⟨y, hy, rfl⟩, hyl⟩
    exact ⟨⟨y, hy, N.dhn u hyl⟩, hyl⟩
theorem mWh :
    ∃ Small : Set t.Carrier, IsCompact Small ∧
      IsCompact (Small ∪ N.ambient 1 '' Small) ∧
      Small ∪ N.ambient 1 '' Small ⊆
        (N.window.right.trans N.chart).symm '' interior N.support.space ∧
      Small ∪ N.ambient 1 '' Small ⊆
        (step.projection ∘ step.inclusion) ⁻¹' W ∧
      D.projected a ∈ (step.projection ∘ step.inclusion) '' Small ∧
      ∀ u, EqOn (N.ambient u) id (D.endpoint '' K.space \ Small) := by
  let B := N.window.right.trans N.chart
  let Small := B.symm '' closedBall (0 : V3) N.radius
  obtain ⟨hS, f5A, hSJ, hfix⟩ := iQE B
    (D.endpoint '' K.space) N.support.space N.source.space N.fixed.space N.radius
    N.eDz N.eim N.ayU N.bU8
    N.motion N.ambient N.formula N.outside N.eio
  refine ⟨Small, hS, f5A, hSJ, ?_, ?_, hfix⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := hSJ hx
    have hzB := N.eim (interior_subset hz)
    have hsource := B.map_target hzB
    have jU : N.window.right (B.symm z) ∈ N.chart.source := hsource.2
    rw [N.window.arF] at jU
    exact (N.bc4 jU).1
  · have h0J : (0 : V3) ∈ N.support.space := interior_subset N.cWd
    have h0B := N.eim h0J
    refine ⟨B.symm 0, ⟨0, ?_, rfl⟩, ?_⟩
    · simpa only [mem_closedBall, dist_self] using N.radius_pos.le
    · change (step.projection ∘ step.inclusion) (N.window.right.symm (N.chart.symm 0)) =
        D.projected a
      exact (congrFun N.window.arF _).symm.trans
        ((N.window.right.right_inv h0B.2).trans
          ((congrArg N.chart.symm N.centered).symm.trans (N.chart.left_inv N.point)))
end Geometry.aaU.cjg
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry PreAbstractSimplicialComplex.afK
open AbstractSimplicialComplex
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
open Classical in
theorem q6X
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (sign : Finset E → ZMod 2)
    (hcancel : ∀ t ∈ K.faces, t.card = 3 → ∀ u ∈ K.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1) :
    Even K.aiu := by
  classical
  let : Fintype K.vertices := (K.asy hK).fintype
  let KA := K.lJ.toPreAbstractSimplicialComplex
  let v : K.vertices ↪ E := Function.Embedding.subtype _
  let label : K.vertices ↪ ℕ :=
    ⟨fun x ↦ number x, fun x y h ↦ Subtype.ext (aBt x.property y.property h)⟩
  let sigma : Triangle KA → ZMod 2 := fun t ↦ sign (t.val.map v)
  have hc (t u : Triangle KA) (htu : t ≠ u) (s : Edge KA)
      (hst : s.val ⊆ t.val) (hsu : s.val ⊆ u.val) :
      (sigma t + aqM label t.val s.val) +
        (sigma u + aqM label u.val s.val) = 1 := by
    have h := hcancel _ t.property.1 (by simpa using t.property.2)
      _ u.property.1 (by simpa using u.property.2)
      (fun h ↦ htu (Subtype.ext (Finset.map_injective v h)))
      (s.val.map v) (by simpa using s.property.2)
      (Finset.map_subset_map.mpr hst) (Finset.map_subset_map.mpr hsu)
    simp only [v, PoincareMT.aY.dO.mS1] at h
    convert! h
  have htwo (e : Edge KA) : (azV KA e).card = 2 := by
    rw [K.cwO]
    exact k9 _ e.property.1 (by simpa only [Finset.card_map] using e.property.2)
  have hl (x : K.vertices) :
      (K.aaQ {x.val}).lJ.pZ.Preconnected := by
    apply ((K.aaQ {x.val}).bns
      (K.cwM hK _) ?_).preconnected
    simpa only [K.aYo] using abz x.val x.property
  obtain ⟨k, hk⟩ := K.mVK
    (fun s hs ↦ by obtain ⟨t, ht, hc, hst⟩ := hpure s hs; exact ⟨t, ht, hst, hc⟩)
    (fun x ↦ by convert! hl x) label sigma
    (by intro t u htu s hst hsu; convert! hc t u htu s hst hsu) htwo
  rw [K.dut]
  refine ⟨(k : ℤ) - Nat.card (Edge KA), ?_⟩
  simp only [Nat.card_eq_fintype_card, KA] at hk ⊢
  omega
open Classical in
theorem kjV
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) :
    letI : Fintype K.vertices := (K.asy hK).fintype
    let KA := K.lJ.toPreAbstractSimplicialComplex
    K.aiu + (Module.finrank (ZMod 2) (LinearMap.ker (ak5 KA)) : ℤ) =
      Module.finrank (ZMod 2) (LinearMap.range (apR KA)) + 2 := by
  classical
  dsimp only
  let : Fintype K.vertices := (K.asy hK).fintype
  let KA := K.lJ.toPreAbstractSimplicialComplex
  have htri := K.eCE
    (K.eCF hK
      (fun s hs ↦ by obtain ⟨t, ht, hc, hst⟩ := hpure s hs; exact ⟨t, ht, hst, hc⟩)
      hconn (fun v hv ↦ by simpa only [K.aYo] using abz v hv))
  have htwo (e : Edge KA) : (azV KA e).card = 2 := by
    rw [K.cwO]
    exact k9 _ e.property.1 (by simpa only [Finset.card_map] using e.property.2)
  have h0 := (apR KA).finrank_range_add_finrank_ker
  rw [K.lJ.f9e
    (K.bns hK hconn), Module.finrank_pi] at h0
  have h1 := (ak5 KA).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h1
  have h2 := (ak5 KA).dualMap.finrank_range_add_finrank_ker
  rw [kjT KA htwo htri,
    LinearMap.finrank_range_dualMap_eq_finrank_range,
    Subspace.dual_finrank_eq, Module.finrank_pi] at h2
  rw [K.dut]
  simp only [Nat.card_eq_fintype_card, KA] at h0 h1 h2 ⊢
  omega
open Classical in
theorem mVJ
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (sign : Finset E → ZMod 2)
    (hcancel : ∀ t ∈ K.faces, t.card = 3 → ∀ u ∈ K.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    (hne : K.aiu ≠ 2) :
    letI : Fintype K.vertices := (K.asy hK).fintype
    let KA := K.lJ.toPreAbstractSimplicialComplex
    K.aiu ≤ 0 ∧
      Module.finrank (ZMod 2) (LinearMap.range (apR KA)) + 2 ≤
        Module.finrank (ZMod 2) (LinearMap.ker (ak5 KA)) := by
  classical
  have hle := K.f9H hK hpure hconn abz
    (fun i : Empty ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim)
    (fun i ↦ i.elim) (fun i ↦ i.elim)
    (by intro s hs hc; simpa using k9 s hs hc)
  norm_num at hle
  obtain ⟨k, hk⟩ := K.q6X hK hpure abz
    k9 number aBt sign hcancel
  have atw : K.aiu ≤ 0 := by omega
  have hrank := K.kjV hK hpure hconn abz k9
  exact ⟨atw, by dsimp only at hrank ⊢; omega⟩
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open scoped unitInterval
namespace PoincareMT.aY.dO.Annuli
local notation "Q2" => sphere (0 : Fin 2 → ℝ) 1
local notation "Ann" => m9 1 (1 / 8 : ℝ)
local notation "J" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] {W N S B : Set E}
theorem abd1 : ¬ (ContinuousMap.id Q2).Nullhomotopic := by
  intro h
  let : ContractibleSpace Q2 := (contractible_iff_id_nullhomotopic Q2).mpr h
  exact iSp
    (Path.Homotopic.Quotient.eq.mpr (SimplyConnectedSpace.paths_homotopic _ _))
omit [Qd ℝ E] [FiniteDimensional ℝ E] in
theorem abd2
    (c : Ann ≃ₜ N) (gamma : Q2 ≃ₜ S) (hSN : S ⊆ N) (hNW : N ⊆ W)
    (lP : ∀ x : Ann, (c x : E) ∈ S ↔ depth 1 x = 0)
    (side : Bool) (hBN : B ⊆ N)
    (oW : ∀ x : Ann, (c x : E) ∈ B ↔
      depth 1 x = if side then (1 / 8 : ℝ) else -(1 / 8 : ℝ))
    (radial : C(W, Q2))
    (hleft : ∀ u, radial ⟨gamma u, hNW (hSN (gamma u).property)⟩ = u) :
    ∃ k : C(Q2, B),
      (⟨fun u ↦ radial ⟨k u, hNW (hBN (k u).property)⟩,
        radial.continuous.comp ((continuous_subtype_val.comp k.continuous).subtype_mk _)⟩ :
          C(Q2, Q2)).Homotopic (ContinuousMap.id Q2) := by
  obtain ⟨e, _, he⟩ := PoincareMT.aY.gU3
  let g : C(Q2, N) := ⟨fun u ↦ ⟨gamma u, hSN (gamma u).property⟩,
    (continuous_subtype_val.comp gamma.continuous).subtype_mk _⟩
  let q : C(Q2, Q2 ×ˢ J) :=
    ⟨fun u ↦ e (c.symm (g u)), e.continuous.comp (c.symm.continuous.comp g.continuous)⟩
  have ajO (u : Q2) : (q u : (Fin 2 → ℝ) × ℝ).2 = 0 := by
    change (e (c.symm (g u)) : (Fin 2 → ℝ) × ℝ).2 = 0
    rw [he, (lP (c.symm (g u))).mp (by
      rw [c.apply_symm_apply]
      exact (gamma u).property), mul_zero]
  let a : ℝ := if side then 1 else -1
  have hta (t : unitInterval) : (t : ℝ) * a ∈ J := by
    cases side <;> simp only [a, Bool.false_eq_true, if_false, if_true, mul_one, mul_neg_one]
    all_goals constructor <;> linarith [t.property.1, t.property.2]
  let p : C(unitInterval × Q2, Q2 ×ˢ J) := {
    toFun := fun z ↦ ⟨((q z.2 : (Fin 2 → ℝ) × ℝ).1, (z.1 : ℝ) * a),
      (q z.2).property.1, hta z.1⟩
    continuous_toFun := by fun_prop }
  let m : C(unitInterval × Q2, N) :=
    ⟨fun z ↦ c (e.symm (p z)), c.continuous.comp (e.symm.continuous.comp p.continuous)⟩
  have hm0 (u : Q2) : m (0, u) = g u := by
    have hp : p (0, u) = q u := by
      apply Subtype.ext
      change ((q u : (Fin 2 → ℝ) × ℝ).1, (0 : ℝ) * a) = (q u).val
      apply Prod.ext
      · rfl
      · change (0 : ℝ) * a = (q u : (Fin 2 → ℝ) × ℝ).2
        rw [zero_mul, ajO]
    change c (e.symm (p (0, u))) = g u
    rw [hp]
    exact (congrArg c (e.symm_apply_apply _)).trans (c.apply_symm_apply _)
  have hmB (u : Q2) : (m (1, u) : E) ∈ B := by
    apply (oW _).mpr
    have ht := he (e.symm (p (1, u)))
    rw [e.apply_symm_apply] at ht
    change (1 : ℝ) * a = 8 * depth 1 (e.symm (p (1, u))) at ht
    cases side <;> simp only [a, Bool.false_eq_true, if_false, if_true] at ht ⊢ <;> linarith
  let k : C(Q2, B) := ⟨fun u ↦ ⟨m (1, u), hmB u⟩,
    (continuous_subtype_val.comp
      (m.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  refine ⟨k, ⟨?_⟩⟩
  exact {
    toFun := fun z ↦ radial ⟨m (unitInterval.symm z.1, z.2),
      hNW (m (unitInterval.symm z.1, z.2)).property⟩
    continuous_toFun := radial.continuous.comp ((continuous_subtype_val.comp
      (m.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd))).subtype_mk _)
    map_zero_left := by intro u; simp only [unitInterval.symm_zero]; rfl
    map_one_left := by
      intro u
      simp only [unitInterval.symm_one]
      exact (congrArg radial (Subtype.ext (congrArg (fun x : N ↦ (x : E)) (hm0 u)))).trans
        (hleft u) }
omit [FiniteDimensional ℝ E] in
theorem abaZ
    (c : Ann ≃ₜ N) (gamma : Q2 ≃ₜ S) (hSN : S ⊆ N) (hNW : N ⊆ W)
    (lP : ∀ x : Ann, (c x : E) ∈ S ↔ depth 1 x = 0)
    (side : Bool) (hBN : B ⊆ N)
    (oW : ∀ x : Ann, (c x : E) ∈ B ↔
      depth 1 x = if side then (1 / 8 : ℝ) else -(1 / 8 : ℝ))
    (radial : C(W, Q2))
    (hleft : ∀ u, radial ⟨gamma u, hNW (hSN (gamma u).property)⟩ = u)
    {T Q : Set E} (hTW : T ⊆ W) (hBT : B ⊆ T) :
    ¬ c8 (ℝ × ℝ) T Q := by
  intro aj9
  obtain ⟨k, hk⟩ := abd2 c gamma hSN hNW lP
    side hBN oW radial hleft
  obtain ⟨_, D, _, hcv, hne, H, _, _⟩ := aj9
  let : ContractibleSpace D := hcv.contractibleSpace (hne.mono interior_subset)
  let : ContractibleSpace T := H.contractibleSpace
  let kT : C(Q2, T) := ⟨fun u ↦ ⟨k u, hBT (k u).property⟩,
    (continuous_subtype_val.comp k.continuous).subtype_mk _⟩
  let rT : C(T, Q2) := ⟨fun x ↦ radial ⟨x, hTW x.property⟩,
    radial.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hn := ((id_nullhomotopic T).comp_left kT).comp_right rT
  obtain ⟨u, hu⟩ := hn
  apply abd1
  exact ⟨u, hk.symm.trans hu⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Left" => Set.prod Q (Icc (-1 : ℝ) (-1 / 2))
local notation "Middle" => Set.prod Q (Icc (-1 / 2 : ℝ) 0)
local notation "Right" => Set.prod Q (Icc (0 : ℝ) 1)
theorem abbD
    {E X : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {O I : Set E} {f : E → X} {g : (V2 × ℝ) → X} (hdis : Disjoint O I)
    (a0e : O ≃ₜ Left) (a59 : I ≃ₜ Right)
    (hO : a0e.f8) (hI : a59.f8)
    (gUN : ∀ x : O, g (a0e x) = f x)
    (gUO : ∀ x : I, g (a59 x) = f x)
    (af9 : ∀ z ∈ Middle, ∀ w ∈ Cyl, g w = g z → w = z) :
    ∃ j : (O ∪ I : Set E) → V2 × ℝ,
      Function.Injective j ∧ Continuous j ∧
      (∃ J : E → V2 × ℝ, fF J (O ∪ I) ∧
        ∀ x : (O ∪ I : Set E), J x = j x) ∧
      (∀ x : O, j ⟨x, Or.inl x.property⟩ = (a0e x : V2 × ℝ)) ∧
      (∀ x : I, j ⟨x, Or.inr x.property⟩ = (a59 x : V2 × ℝ)) ∧
      range j = Left ∪ Right ∧ (∀ x, j x ∈ Cyl) ∧ (∀ x, g (j x) = f x) ∧
      {v : (V2 × ℝ) × (V2 × ℝ) |
        v.1 ∈ Cyl ∧ v.2 ∈ Cyl ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
        (fun v : (O ∪ I : Set E) × (O ∪ I : Set E) ↦ (j v.1, j v.2)) ''
          {v | f v.1 = f v.2 ∧ (v.1 : E) ≠ v.2} ∧
      aac g Cyl =
        j '' {x : (O ∪ I : Set E) | ∃ y : (O ∪ I : Set E),
          f x = f y ∧ (x : E) ≠ y} := by
  let jO : O → V2 × ℝ := fun x ↦ a0e x
  let jI : I → V2 × ℝ := fun x ↦ a59 x
  let j := bBt hdis jO jI
  have hrO : range jO = Left := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (a0e x).property
    · intro hy
      exact ⟨a0e.symm ⟨y, hy⟩, congrArg Subtype.val (a0e.apply_symm_apply ⟨y, hy⟩)⟩
  have hrI : range jI = Right := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (a59 x).property
    · intro hy
      exact ⟨a59.symm ⟨y, hy⟩, congrArg Subtype.val (a59.apply_symm_apply ⟨y, hy⟩)⟩
  have hLR : Disjoint Left Right := by
    apply disjoint_left.mpr
    intro z hz hw
    linarith [hz.2.2, hw.2.1]
  have hji : Function.Injective j := dYP hdis
    (Subtype.val_injective.comp a0e.injective) (Subtype.val_injective.comp a59.injective)
    (by rw [hrO, hrI]; exact hLR)
  obtain ⟨JO, hJO, abcP⟩ := hO
  obtain ⟨JI, hJI, abcR⟩ := hI
  have hjc : Continuous j := eCZ hdis
    hJO.isCompact.isClosed hJI.isCompact.isClosed
    (continuous_subtype_val.comp a0e.continuous) (continuous_subtype_val.comp a59.continuous)
  have bJ1 : ∃ J : E → V2 × ℝ, fF J (O ∪ I) ∧
      ∀ x : (O ∪ I : Set E), J x = j x := dY5 hdis jO jI
    ⟨JO, hJO, fun x ↦ (abcP x).symm⟩ ⟨JI, hJI, fun x ↦ (abcR x).symm⟩
  have hrange : range j = Left ∪ Right := by rw [c5d, hrO, hrI]
  have hcover : range j ∪ Middle = Cyl := by
    rw [hrange]
    ext z
    constructor
    · rintro ((hz | hz) | hz)
      · exact ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
      · exact ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
      · exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    · intro hz
      by_cases hlo : z.2 ≤ -1 / 2
      · exact Or.inl (Or.inl ⟨hz.1, hz.2.1, hlo⟩)
      · by_cases hhi : 0 ≤ z.2
        · exact Or.inl (Or.inr ⟨hz.1, hhi, hz.2.2⟩)
        · exact Or.inr ⟨hz.1, (lt_of_not_ge hlo).le, (lt_of_not_ge hhi).le⟩
  have aas : ∀ x, g (j x) = f x := dYQ hdis gUN gUO
  exact ⟨j, hji, hjc, bJ1,
    fun x ↦ cja hdis jO jI _ x.property,
    fun x ↦ cwS hdis jO jI _ x.property,
    hrange, fun x ↦ hcover.subset (Or.inl (mem_range_self x)), aas,
    eCR j hji hcover aas af9,
    e2r j hji hcover aas af9⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Left" => Set.prod Q (Icc (-1 : ℝ) (-1 / 2))
local notation "Middle" => Set.prod Q (Icc (-1 / 2 : ℝ) 0)
local notation "Right" => Set.prod Q (Icc (0 : ℝ) 1)
theorem abcx
    {E X : Type*} [Qb E] {O I U A B : Set E} {D : Set P2}
    {f : E → X} {a : P2 → X} {g : (V2 × ℝ) → X} {iG : Set X}
    (outer : Cyl ≃ₜ O) (inner : Cyl ≃ₜ I)
    (a0e : O ≃ₜ Left) (br0 : D ≃ₜ Middle) (a59 : I ≃ₜ Right)
    (hOU : O ⊆ U) (hIU : I ⊆ U)
    (hpre : ∀ x ∈ U, f x ∈ iG ↔ x ∈ A ∪ B)
    (o9 : ∀ x : Cyl, (outer x : E) ∈ A ∪ B ↔ x.val.2 = 1)
    (hinner : ∀ x : Cyl, (inner x : E) ∈ A ∪ B ↔ x.val.2 = -1)
    (eAI : ∀ x : O, (a0e x).val.2 = ((outer.symm x).val.2 - 3) / 4)
    (cV4 : ∀ x : I, (a59 x).val.2 = ((inner.symm x).val.2 + 1) / 2)
    (ha : InjOn a D) (hO : ∀ x : O, g (a0e x) = f x)
    (hA : ∀ x : D, g (br0 x) = a x) (hI : ∀ x : I, g (a59 x) = f x)
    (gUS : a '' D ⊆ iG) :
    ∀ z ∈ Middle, ∀ w ∈ Cyl, g w = g z → w = z := by
  apply abcM a0e br0 a59 ha hO hA hI gUS
  · intro x hx
    have hmem := (hpre x (hOU x.property)).mp hx
    have ajN := (o9 (outer.symm x)).mp (by simpa using hmem)
    rw [eAI, ajN]
    norm_num
  · intro x hx
    have hmem := (hpre x (hIU x.property)).mp hx
    have ajN := (hinner (inner.symm x)).mp (by simpa using hmem)
    rw [cV4, ajN]
    norm_num
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => (Set.prod Q (Icc (-1 : ℝ) 1) : Set E)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
def dY6 (b : Bool) : Set E :=
  {x | x ∈ Cyl ∧ x.2 = if b then 1 else -1}
theorem abcT (b : Bool) :
    fF
      (fun s : ℝ ↦ (ab3 b ((32 * s : ℝ) : Circle) : P2)) (Icc 0 1) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  let v : ℝ := if b then 1 else -1
  let p : ℝ →ᴬ[ℝ] P2 := ((32 : ℝ) • ContinuousAffineMap.id ℝ ℝ).prod
    (ContinuousAffineMap.const ℝ ℝ v)
  have hp : fF p (Icc 0 1) :=
    ⟨K, hK, hKs, K.wY p⟩
  have hmap : MapsTo p (Icc 0 1) (rectangle (4 * (8 : ℝ)) 1) := by
    intro s hs
    refine ⟨⟨by change 0 ≤ 32 * s; linarith [hs.1],
      by change 32 * s ≤ 4 * 8; linarith [hs.2]⟩, ?_⟩
    change v ∈ Icc (-1 : ℝ) 1
    cases b <;> norm_num [v]
  have h := (cpr
    (L := 8) (d := 1) (by norm_num) (by norm_num)).comp hp hmap
  apply h.congr
  intro s hs
  change aRz 8 (32 * s, v) = aen 8 (by norm_num) ((32 * s : ℝ), v)
  exact (bBr (L := 8) (t := v) (by norm_num)
    (by cases b <;> norm_num [v]) ⟨by linarith [hs.1], by linarith [hs.2]⟩).symm
theorem q5O (b : Bool) {D : Set P2} {T : Set E}
    (copy : D ≃ₜ T) (hcopy : copy.f8) (hDS : D ⊆ Ann)
    (lW : ∀ z : Circle, (ab3 b z : P2) ∈ D)
    (hTC : T ⊆ Cyl) (kL : dY6 b ⊆ T)
    (oW : ∀ x : D, (copy x).val.2 = (if b then 1 else -1) ↔
      depth 8 x = if b then 1 else -1) :
    ∃ gamma : Circle ≃ₜ dY6 b,
      (∀ z : Circle, (gamma z : E) = copy ⟨ab3 b z, lW z⟩) ∧
      fF
        (fun s : ℝ ↦ (gamma ((32 * s : ℝ) : Circle) : E)) (Icc 0 1) := by
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let g : Circle → dY6 b := fun z ↦
    ⟨copy ⟨ab3 b z, lW z⟩,
      hTC (copy ⟨ab3 b z, lW z⟩).property,
      (oW _).mpr (bcZ b z)⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (copy.continuous.comp
      ((continuous_subtype_val.comp (b3t b)).subtype_mk _))
  have hgi : Function.Injective g := by
    intro z w h
    have hh := copy.injective (Subtype.ext
      (congrArg (fun y : dY6 b ↦ (y : E)) h))
    exact fvv b (Subtype.ext (congrArg (fun y : D ↦ (y : P2)) hh))
  have hgs : Function.Surjective g := by
    intro x
    let y : D := copy.symm ⟨x, kL x.property⟩
    have hxy : (copy y : E) = x := congrArg Subtype.val (copy.apply_symm_apply _)
    have hy : depth 8 y = if b then 1 else -1 := (oW y).mp (by
      rw [hxy]
      exact x.property.2)
    obtain ⟨z, hz⟩ := (beC b).symm.subset
      (show (⟨y, hDS y.property⟩ : Ann) ∈ {p : Ann | depth 8 (p : P2) = if b then 1 else -1}
        from hy)
    refine ⟨z, Subtype.ext ?_⟩
    change (copy ⟨ab3 b z, lW z⟩ : E) = x
    have heq : (⟨ab3 b z, lW z⟩ : D) = y :=
      Subtype.ext (congrArg (fun p : Ann ↦ (p : P2)) hz)
    rw [heq, hxy]
  let gamma := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hgi, hgs⟩) hg
  refine ⟨gamma, fun _ ↦ rfl, ?_⟩
  obtain ⟨F, hF, hFv⟩ := hcopy
  apply (hF.comp (abcT b) (fun s _ ↦ lW _)).congr
  intro s _
  exact (hFv ⟨ab3 b ((32 * s : ℝ) : Circle), lW _⟩).symm
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.iTk
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (lP : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p : D.sample → ℝ × V3) (hps : p ∈ s) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (x y : E) (C : arZ e f S R x y) (J : ax3 (D.sample → ℝ × V3)),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source ∧
      (D.complex.jZ p).n9 (fun z ↦ C.chart (D.inverse z)) ∧
      (∀ z ∈ (D.complex.jZ p).space,
        z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) ∧
      J.disk = (D.complex.m6 s).space ∧
      J.rim = ((D.complex.m6 s).link (s.centroid ℝ id)).space ∧
      J.coordinate = (fun j z => C.chart (D.inverse z) j.castSucc) ∧
      J.center = s.centroid ℝ id ∧
      ∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
        t ∈ ((D.complex.jZ p).ayT
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).faces ∧
        s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  obtain ⟨x, y, C, hC, n8, mJ, aer, hJ, hJA, ahM⟩ :=
    D.mU6 lP s hs hcard p hps
  let K := D.complex.m6 s
  let N (j : Fin 2) := (D.complex.jZ p).ayT
    {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}
  let _ (j : Fin 2) : Fintype (N j).faces :=
    ((D.complex.jZ p).bUR _
      (SimplicialComplex.bnr D.aJU p)).fintype
  choose t ht u hu hst hsu htc huc htu hco hI hmI hbI hzero fq hneg hpos bLB nZ
    using ahM
  let endpoint (j : Fin 2) (b : Bool) := if b then (u j).centroid ℝ id else (t j).centroid ℝ id
  have c2b : K.space ⊆ (D.complex.jZ p).space := by
    intro z hz
    have hzV := SimplicialComplex.zV
      (D.complex.a04 (Finset.singleton_subset_iff.mpr hps)) hz
    obtain ⟨v, hv, hzv⟩ := SimplicialComplex.mem_space_iff.mp hzV
    obtain ⟨w, hw, hvw⟩ := D.complex.bHa
      (D.aKw (D.axis.ala hs hps)) hv
    exact (D.complex.jZ p).convexHull_subset_space hw (hvw hzv)
  have hKK : K.space ⊆ D.complex.space := c2b.trans
    (SimplicialComplex.zV (show D.complex.jZ p ≤ D.complex
      from fun _ ht => ht.1))
  let lam (j : Fin 2) (z : D.sample → ℝ × V3) := C.chart (D.inverse z) j.castSucc
  have hcont (j : Fin 2) : ContinuousOn (lam j) K.space :=
    (continuous_apply j.castSucc).comp_continuousOn
      (C.chart.continuousOn.comp (D.bbs.continuousOn.mono hKK)
        (fun _ hz => hC (c2b hz)))
  have hball (j : Fin 2) : c8 ℝ (K.space ∩ {z | lam j z = 0})
      {endpoint j false, endpoint j true} := by
    rw [← hzero j]
    exact hI j
  have hmid (j : Fin 2) : s.centroid ℝ id ∈ (K.space ∩ {z | lam j z = 0}) \
      {endpoint j false, endpoint j true} := by
    rw [← hzero j]
    exact hmI j
  have lW (j : Fin 2) : (K.link (s.centroid ℝ id)).space ∩ {z | lam j z = 0} =
      {endpoint j false, endpoint j true} := by
    change (K.link (s.centroid ℝ id)).space ∩ {z | lam j z = 0} =
      {(t j).centroid ℝ id, (u j).centroid ℝ id}
    rw [← fq j, hzero j]
    ext z
    exact ⟨fun hz => ⟨⟨hJ.1 hz.1, hz.2⟩, hz.1⟩, fun hz => ⟨hz.2, hz.1.2⟩⟩
  have mD : (K.space ∩ {z | lam 0 z = 0}) ∩
      (K.space ∩ {z | lam 1 z = 0}) = {s.centroid ℝ id} := by
    rw [← hJA]
    ext z
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0.1, (mJ z (c2b h0.1)).mpr
        ⟨interior_subset (lP (D.inverse z).property), h0.2, h1.2⟩⟩
    · rintro ⟨hz, hzA⟩
      have h := (mJ z (c2b hz)).mp hzA
      exact ⟨⟨hz, h.2.1⟩, hz, h.2.2⟩
  let J : ax3 (D.sample → ℝ × V3) := {
    disk := K.space
    rim := (K.link (s.centroid ℝ id)).space
    coordinate := lam
    center := s.centroid ℝ id
    endpoint := endpoint
    cV1 := hJ
    a8N := hcont
    iTp := hball
    cWd := hmid
    iTq := lW
    f9A := mD
    dY9 := by intro j b; cases b; exact hneg j; exact hpos j
    iTr := by intro j; rw [← hzero j]; exact bLB j }
  refine ⟨x, y, C, J, hC, n8, mJ, rfl, rfl, rfl, rfl, ?_⟩
  intro j b
  cases b
  · exact ⟨t j, ht j, hst j, htc j, rfl⟩
  · exact ⟨u j, hu j, hsu j, huc j, rfl⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open Geometry.aaU
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
structure bnC (d : cEK L retained) where
  model : bY0 d.stage (aNW L retained)
  aia : Bool → SimplicialComplex ℝ (model.sample → ℝ × V3)
  mark : SimplicialComplex ℝ (model.sample → ℝ × V3)
  mTE : mark ≤ model.boundary
  cV3 : mark.faces = (aia false).faces ∪ (aia true).faces
  e2M : ∀ s ∈ model.complex.faces,
    (∀ v ∈ s, v ∈ mark.vertices) → s ∈ mark.faces
  bwS : ∀ b, aia b ≤ model.boundary
  disjoint : Disjoint (aia false).space (aia true).space
  parametrization : ∀ b, Q2 ≃ₜ (aia b).space
  gUG : ∀ b, (parametrization b).f8
  mTA : ∀ (b : Bool) (u : Q2),
    (parametrization b u : model.sample → ℝ × V3) =
      model.graph (d.stage.aRB d.ayU b u)
theorem abaO (d : cEK L retained)
    (hsource : closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source) :
    Nonempty (bnC L retained d) := by
  classical
  let N := d.f9c
  let g := fun b ↦ N.graph ∘ d.stage.ehT b
  obtain ⟨abw, hgi, hgB, eCB⟩ := abax L retained d hsource
  obtain ⟨K, B, U, Q, n, P, gamma, hK, hKN, hBK, hBs, dI0,
      hUB, e02, hUs, eMo, bQP, hQ⟩ :=
    N.complex.q4W N.boundary N.finite N.boundary_le
      g abw hgi hgB eCB
  let J : N.region ≃ₜ K.space :=
    N.homeomorph.trans (Homeomorph.setCongr hKN.aaN.symm)
  have hJ (x : N.region) : (J x : N.sample → ℝ × V3) = N.graph x := N.bnB x
  have hInv (z : K.space) : (N.inverse z : d.stage.Carrier) = (J.symm z : d.stage.Carrier) :=
    N.aU4 ⟨z, hKN.aaN.subset z.property⟩
  have fq : B.space = N.graph '' frontier N.region := hBs.trans N.bM0
  have ac6 : ∀ p ∈ K.vertices, ∃ T : Qa d.stage.Carrier V3,
      MapsTo (fun z ↦ (N.inverse z : d.stage.Carrier)) (K.jZ p).space T.source ∧
      (∀ i, (d.stage.charts i).symm.trans T ∈ jz V3) ∧
      (K.jZ p).n9 (fun z ↦ T (N.inverse z)) ∧
      (T.source ⊆ N.region ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ T.source, y ∈ N.region ↔ 0 ≤ ell (T y)) := by
    intro p hp
    obtain ⟨v, hv, hsub, bG5⟩ := hKN.mTD (F := V3) N.finite hp
    obtain ⟨T, hT, lV, hPL, hreg⟩ := N.stars v hv
    exact ⟨T, hT.mono_left hsub, lV, bG5 _ hPL, hreg⟩
  let : Fintype K.vertices := (K.asy hK).fintype
  let : Fintype B.vertices := (B.asy (hK.subset hBK)).fintype
  have hQK (b : Bool) : Q b ≤ K := (hQ b).2.1.trans hBK
  let : Fintype (Q false).vertices :=
    ((Q false).asy (hK.subset (hQK false))).fintype
  have hrank : Module.finrank (ZMod 2)
      (LinearMap.ker (ak5 K.lJ.toPreAbstractSimplicialComplex)) ≤
      Module.finrank (ZMod 2)
        (LinearMap.range (apR K.lJ.toPreAbstractSimplicialComplex)) + 1 := by
    have hq := hQ false
    apply K.q4V (Q false)
      (hK.subset (hQK false)) (hQK false) (P false)
      hq.2.2.2.2.1 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1 N.ayI
      d.stage.deformation (fun x ↦ d.stage.ci6.subset (mem_range_self x))
      N.deformation (fun x ↦ N.ci6.subset (mem_range_self x)) J
      (d.stage.aRB d.ayU false)
      (fun u ↦ d.stage.fvw d.ayU false (mem_range_self u))
      ?_ d.terminal
    intro u
    rw [hJ, hq.2.2.1]
    exact ⟨u, u.property, rfl⟩
  let u0 : Q2 := acZ 0
  have hu0 : (endpoint false, (u0 : V2)) ∈ d.cMt.space :=
    d.ayU.symm.subset ⟨sphere_subset_closedBall (aOb false), u0.property⟩
  have cW : d.map (endpoint false, (u0 : V2)) ∈ frontier (aNW L retained) :=
    (d.brS ⟨(endpoint false, u0),
      sphere_subset_closedBall (aOb false), u0.property⟩).mpr
        (aOb false)
  have ehU := d.stage.ki5
    N.compact.isClosed N.ayI N.fvz hu0 cW
    N.endpoint N.deformation N.ci6 K hK B hBK dI0 J N.graph N.inverse
    hJ hInv fq (by
      intro p hp
      obtain ⟨T, hT, _, hPL, hreg⟩ := ac6 p hp
      exact ⟨T, hT, hPL, hreg⟩) hrank
  let model : bY0 d.stage (aNW L retained) := {
    N with
    complex := K
    boundary := B
    finite := hK
    boundary_le := hBK
    ki3 := dI0
    image := hKN.aaN.trans N.image
    bM0 := fq
    homeomorph := J
    bnB := hJ
    aU4 := hInv
    bbs := hKN.aaN.symm ▸ N.bbs
    stars := ac6
    ki4 := hrank
    gUF := ehU }
  exact ⟨{
    model := model
    aia := Q
    mark := U
    mTE := hUB
    cV3 := e02
    e2M := eMo
    bwS := fun b ↦ (hQ b).2.1
    disjoint := bQP
    parametrization := gamma
    gUG := fun b ↦ (hQ b).2.2.2.2.2.2.2.1
    mTA := fun b u ↦ (hQ b).2.2.2.2.2.2.2.2.2 u }⟩
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem q5e
    {E : Type*} [Qb E] {U A B : Set E}
    (hU : IsPreconnected U) (hA : IsClosed A) (hAB : A ⊆ B)
    (kO : Disjoint U (B \ interior A)) :
    U ⊆ interior A ∨ U ⊆ Bᶜ := by
  have cW : frontier A ⊆ B \ interior A := by
    intro x hx
    exact ⟨hAB (hA.closure_eq ▸ hx.1), hx.2⟩
  rcases abiD hU hA (kO.mono_right cW)
      with hi | ho
  · exact Or.inl hi
  · exact Or.inr (fun x hx hxB ↦ disjoint_left.mp kO hx
      ⟨hxB, fun aga ↦ ho hx (interior_subset aga)⟩)
private theorem gaC {n : ℕ} (P : Polygon V2 (n + 3))
    (hP : P.vH) (hPi : Function.Injective P) :
    interior (closure P.inside) = P.inside ∧
      frontier (closure P.inside) = P.boundary ℝ := by
  obtain ⟨_, hi, hf, _⟩ := cET P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP hPi (convex_univ : Convex ℝ (univ : Set V2))
      (subset_univ _)
  exact ⟨hi, hf⟩
theorem kkT {m n : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hI : I.vH) (hIi : Function.Injective I)
    (ake : closure I.inside ⊆ P.inside) :
    P.boundary ℝ ⊆ closure P.inside \ I.inside ∧
      I.boundary ℝ ⊆ closure P.inside \ I.inside := by
  obtain ⟨hiP, hfP⟩ := gaC P hP hPi
  obtain ⟨hiI, hfI⟩ := gaC I hI hIi
  constructor
  · intro x hx
    have hxf : x ∈ frontier (closure P.inside) := hfP.symm ▸ hx
    refine ⟨by simpa using hxf.1, ?_⟩
    intro hxI
    exact hxf.2 (hiP.symm ▸ ake (subset_closure hxI))
  · intro x hx
    have hxf : x ∈ frontier (closure I.inside) := hfI.symm ▸ hx
    have hxI : x ∈ closure I.inside := by simpa using hxf.1
    exact ⟨subset_closure (ake hxI), fun hxi ↦ hxf.2 (hiI.symm ▸ hxi)⟩
theorem gVH {m n : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3))
    (hI : I.vH) (hIi : Function.Injective I)
    (ake : closure I.inside ⊆ P.inside)
    {U : Set V2} (hU : IsPreconnected U)
    (kO : Disjoint U (closure P.inside \ I.inside)) :
    U ⊆ I.inside ∨ U ⊆ (closure P.inside)ᶜ := by
  have hi := (gaC I hI hIi).1
  have h := q5e hU isClosed_closure
    (ake.trans subset_closure) (by simpa only [hi] using kO)
  simpa only [hi] using h
theorem q9Y {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hQ : Q.vH) (hQi : Function.Injective Q)
    (fq : Q.boundary ℝ ⊆ P.inside) : closure Q.inside ⊆ P.inside := by
  let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let P' := P.aUZ a.toLinearEquiv.toAffineEquiv.toAffineMap
  let Q' := Q.aUZ a.toLinearEquiv.toAffineEquiv.toAffineMap
  have hp := P.cLE hP hPi
    a.toLinearEquiv.toAffineEquiv.toAffineMap a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ ↦ a.symm_apply_apply _)
  have hq := Q.cLE hQ hQi
    a.toLinearEquiv.toAffineEquiv.toAffineMap a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ ↦ a.symm_apply_apply _)
  have hb : Q'.boundary ℝ ⊆ P'.inside := by
    rw [Polygon.bYD, Polygon.dZp]
    exact image_mono fq
  have h := P'.ef8 Q'
    hp.2.1 hp.1 hq.2.1 hq.1 hb
  change closure (Q.aUZ _).inside ⊆ (P.aUZ _).inside at h
  rw [Q.c5E a, P.dZp a] at h
  intro x hx
  exact a.injective.mem_set_image.mp (h (mem_image_of_mem a hx))
private theorem abkG {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hQ : Q.vH) (hQi : Function.Injective Q)
    (hdis : Disjoint (P.boundary ℝ) (Q.boundary ℝ)) :
    closure Q.inside ⊆ P.inside ∨ closure P.inside ⊆ Q.inside ∨
      Disjoint (closure P.inside) (closure Q.inside) := by
  let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let P' := P.aUZ a.toLinearEquiv.toAffineEquiv.toAffineMap
  let Q' := Q.aUZ a.toLinearEquiv.toAffineEquiv.toAffineMap
  have hp := P.cLE hP hPi
    a.toLinearEquiv.toAffineEquiv.toAffineMap a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ ↦ a.symm_apply_apply _)
  have hq := Q.cLE hQ hQi
    a.toLinearEquiv.toAffineEquiv.toAffineMap a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ ↦ a.symm_apply_apply _)
  have hd : Disjoint (P'.boundary ℝ) (Q'.boundary ℝ) := by
    rw [Polygon.bYD, Polygon.bYD]
    exact hdis.image a.injective.injOn (subset_univ _) (subset_univ _)
  have h := P'.mTM Q' hp.2.1 hp.1 hq.2.1 hq.1 hd
  change closure (P.aUZ _).inside ⊆ (Q.aUZ _).inside ∨
    closure (Q.aUZ _).inside ⊆ (P.aUZ _).inside ∨ _ at h
  rw [P.c5E a, Q.c5E a,
    P.dZp a, Q.dZp a] at h
  rcases h with h | h | h
  · exact Or.inr (Or.inl (fun x hx ↦ a.injective.mem_set_image.mp (h (mem_image_of_mem a hx))))
  · exact Or.inl (fun x hx ↦ a.injective.mem_set_image.mp (h (mem_image_of_mem a hx)))
  · exact Or.inr (Or.inr (disjoint_left.mpr (fun x hx hy ↦
      disjoint_left.mp h (mem_image_of_mem a hx) (mem_image_of_mem a hy))))
private theorem q9Z {m : ℕ} (P : Polygon V2 (m + 3))
    (hP : P.vH) (hPi : Function.Injective P) :
    IsConnected (P.boundary ℝ) := by
  let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let P' := P.aUZ a.toLinearEquiv.toAffineEquiv.toAffineMap
  have hp := P.cLE hP hPi
    a.toLinearEquiv.toAffineEquiv.toAffineMap a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ ↦ a.symm_apply_apply _)
  have h := (P'.cvZ hp.2.1 hp.1).image a.symm a.symm.continuous.continuousOn
  simpa only [P', Polygon.bYD, image_image, ContinuousLinearEquiv.coe_toLinearEquiv,
    AffineEquiv.coe_toAffineMap, LinearEquiv.coe_toAffineEquiv, a.symm_apply_apply,
    image_id'] using h
theorem abkH {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hP₀ : P₀.vH) (dZx : Function.Injective P₀)
    (hI₀ : I₀.vH) (c5F : Function.Injective I₀)
    (hP₁ : P₁.vH) (eDJ : Function.Injective P₁)
    (hI₁ : I₁.vH) (cWn : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    (hdis : Disjoint (closure P₀.inside \ I₀.inside) (closure P₁.inside \ I₁.inside)) :
    closure P₁.inside ⊆ I₀.inside ∨ closure P₀.inside ⊆ I₁.inside ∨
      Disjoint (closure P₀.inside) (closure P₁.inside) := by
  have hb₀ := (kkT P₀ I₀ hP₀ dZx hI₀ c5F hn₀).1
  have hb₁ := (kkT P₁ I₁ hP₁ eDJ hI₁ cWn hn₁).1
  have j5V := gVH P₀ I₀ hI₀ c5F hn₀
    (q9Z P₁ hP₁ eDJ).isPreconnected (hdis.symm.mono_left hb₁)
  have mp5 := gVH P₁ I₁ hI₁ cWn hn₁
    (q9Z P₀ hP₀ dZx).isPreconnected (hdis.mono_left hb₀)
  rcases abkG P₀ P₁ hP₀ dZx hP₁ eDJ (hdis.mono hb₀ hb₁)
      with hn | hn | hd
  · rcases j5V with hi | ho
    · exact Or.inl (q9Y I₀ P₁ hI₀ c5F hP₁ eDJ hi)
    · exact False.elim (ho (P₁.aWK 0)
        (subset_closure (hn (hb₁ (P₁.aWK 0)).1)))
  · rcases mp5 with hi | ho
    · exact Or.inr (Or.inl
        (q9Y I₁ P₀ hI₁ cWn hP₀ dZx hi))
    · exact False.elim (ho (P₀.aWK 0)
        (subset_closure (hn (hb₀ (P₀.aWK 0)).1)))
  · exact Or.inr (Or.inr hd)
theorem abkI {m n : ℕ} {L d : ℝ}
    (hd : 0 < d) {A : Set V2} (c : m9 L d ≃ₜ A)
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hI : I.vH) (hIi : Function.Injective I)
    (o7 : A = closure P.inside \ I.inside) (reverse : Bool)
    (hout : ∀ p, (c p : V2) ∈ P.boundary ℝ ↔ depth L p = if reverse then d else -d)
    (hin : ∀ p, (c p : V2) ∈ I.boundary ℝ ↔ depth L p = if reverse then -d else d)
    (p : m9 L d) (hp : depth L p = 0) :
    (c p : V2) ∈ P.inside \ closure I.inside := by
  obtain ⟨hiP, hfP⟩ := gaC P hP hPi
  obtain ⟨hiI, hfI⟩ := gaC I hI hIi
  have hc := o7.subset (c p).property
  have abkJ : (c p : V2) ∉ P.boundary ℝ := by
    intro h
    have h' := (hout p).mp h
    cases reverse <;> simp only [Bool.false_eq_true, ↓reduceIte] at h' <;> linarith
  have abkK : (c p : V2) ∉ I.boundary ℝ := by
    intro h
    have h' := (hin p).mp h
    cases reverse <;> simp only [Bool.false_eq_true, ↓reduceIte] at h' <;> linarith
  constructor
  · by_contra h
    exact abkJ (hfP ▸ ⟨subset_closure hc.1, fun hx ↦ h (hiP ▸ hx)⟩)
  · intro hx
    exact abkK (hfI ▸ ⟨subset_closure hx, fun hx ↦ hc.2 (hiI ▸ hx)⟩)
theorem abkL {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hI₀ : I₀.vH) (c5F : Function.Injective I₀)
    (hI₁ : I₁.vH) (cWn : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    {U : Set V2} (hU : IsPreconnected U) (hUD : U ⊆ D2)
    (cAU : Disjoint U (closure P₀.inside \ I₀.inside))
    (bPu : Disjoint U (closure P₁.inside \ I₁.inside)) :
    U ⊆ I₁.inside ∨ U ⊆ D2 \ closure P₀.inside ∨
      U ⊆ I₀.inside \ closure P₁.inside := by
  rcases gVH P₁ I₁ hI₁ cWn hn₁ hU bPu with hi | ho₁
  · exact Or.inl hi
  rcases gVH P₀ I₀ hI₀ c5F hn₀ hU cAU with hi₀ | ho₀
  · exact Or.inr (Or.inr (fun x hx ↦ ⟨hi₀ hx, ho₁ hx⟩))
  · exact Or.inr (Or.inl (fun x hx ↦ ⟨hUD hx, ho₀ hx⟩))
theorem abkM {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hI₀ : I₀.vH) (c5F : Function.Injective I₀)
    (hI₁ : I₁.vH) (cWn : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    {U : Set V2} (hU : IsPreconnected U) (hUD : U ⊆ D2)
    (cAU : Disjoint U (closure P₀.inside \ I₀.inside))
    (bPu : Disjoint U (closure P₁.inside \ I₁.inside)) :
    U ⊆ closure I₁.inside ∪ (D2 \ P₀.inside) ∨
      Disjoint U (closure I₁.inside ∪ (D2 \ P₀.inside)) := by
  rcases abkL P₀ I₀ P₁ I₁ hI₀ c5F hI₁ cWn hn₀ hn₁
      hU hUD cAU bPu with hi | ho | hm
  · exact Or.inl (fun x hx ↦ Or.inl (subset_closure (hi hx)))
  · exact Or.inl (fun x hx ↦ Or.inr ⟨(ho hx).1,
      fun hxp ↦ (ho hx).2 (subset_closure hxp)⟩)
  · apply Or.inr
    apply disjoint_left.mpr
    intro x hx hk
    rcases hk with hi | ho
    · exact (hm hx).2 (subset_closure (hn₁ hi))
    · exact ho.2 (hn₀ (subset_closure (hm hx).1))
theorem abkN {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hI₀ : I₀.vH) (c5F : Function.Injective I₀)
    (hI₁ : I₁.vH) (cWn : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    {U : Set V2} (hU : IsPreconnected U) (hUD : U ⊆ D2)
    (cAU : Disjoint U (closure P₀.inside \ I₀.inside))
    (bPu : Disjoint U (closure P₁.inside \ I₁.inside)) :
    U ⊆ I₀.inside ∨ U ⊆ I₁.inside ∨ U ⊆ D2 \ (closure P₀.inside ∪ closure P₁.inside) := by
  rcases gVH P₀ I₀ hI₀ c5F hn₀ hU cAU with hi | ho₀
  · exact Or.inl hi
  rcases gVH P₁ I₁ hI₁ cWn hn₁ hU bPu with hi | ho₁
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (fun x hx ↦ ⟨hUD hx, fun h ↦ h.elim (ho₀ hx) (ho₁ hx)⟩))
theorem mYb {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hQ : Q.vH) (hQi : Function.Injective Q)
    {G : Set V2} (dZy : Disjoint G (P.boundary ℝ ∪ Q.boundary ℝ)) :
    Disjoint ((closure Q.inside ∪ (D2 \ P.inside)) ∩ G)
      (closure P.inside \ Q.inside) := by
  obtain ⟨hiP, hfP⟩ := gaC P hP hPi
  obtain ⟨hiQ, hfQ⟩ := gaC Q hQ hQi
  apply disjoint_left.mpr
  rintro x ⟨hk, hg⟩ ⟨c1b, abkO⟩
  apply disjoint_left.mp dZy hg
  rcases hk with lp4 | ho
  · exact Or.inr (hfQ ▸ ⟨subset_closure lp4, fun h ↦ abkO (hiQ ▸ h)⟩)
  · exact Or.inl (hfP ▸ ⟨subset_closure c1b, fun h ↦ ho.2 (hiP ▸ h)⟩)
theorem abkP {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hP₀ : P₀.vH) (dZx : Function.Injective P₀)
    (hI₀ : I₀.vH) (c5F : Function.Injective I₀)
    (hP₁ : P₁.vH) (eDJ : Function.Injective P₁)
    (hI₁ : I₁.vH) (cWn : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    (hdis : Disjoint (closure P₀.inside) (closure P₁.inside))
    {G : Set V2} (abkQ : Disjoint G (P₀.boundary ℝ ∪ I₀.boundary ℝ))
    (abkR : Disjoint G (P₁.boundary ℝ ∪ I₁.boundary ℝ)) :
    Disjoint (((closure I₀.inside ∪ closure I₁.inside) ∪
      (D2 \ (P₀.inside ∪ P₁.inside))) ∩ G)
      ((closure P₀.inside \ I₀.inside) ∪ (closure P₁.inside \ I₁.inside)) := by
  have h₀ := mYb P₀ I₀ hP₀ dZx hI₀ c5F abkQ
  have h₁ := mYb P₁ I₁ hP₁ eDJ hI₁ cWn abkR
  apply disjoint_left.mpr
  rintro x ⟨hk, hg⟩ (hc₀ | hc₁)
  · rcases hk with (hi₀ | hi₁) | ho
    · exact disjoint_left.mp h₀ ⟨Or.inl hi₀, hg⟩ hc₀
    · exact disjoint_left.mp hdis hc₀.1 (subset_closure (hn₁ hi₁))
    · exact disjoint_left.mp h₀ ⟨Or.inr ⟨ho.1, fun h ↦ ho.2 (Or.inl h)⟩, hg⟩ hc₀
  · rcases hk with (hi₀ | hi₁) | ho
    · exact disjoint_left.mp hdis (subset_closure (hn₀ hi₀)) hc₁.1
    · exact disjoint_left.mp h₁ ⟨Or.inl hi₁, hg⟩ hc₁
    · exact disjoint_left.mp h₁ ⟨Or.inr ⟨ho.1, fun h ↦ ho.2 (Or.inr h)⟩, hg⟩ hc₁
end dO
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
theorem aT0.abkC
    (D : aT0 old i) (j : Fin 2)
    {A : Set V2} {L d : ℝ} (hd : 0 < d) (c : m9 L d ≃ₜ A)
    (hA : A ⊆ (D.clips j.castSucc).space)
    (agG : (fun p : m9 L d ↦ (c p : V2)) '' {p | depth L p = 0} =
      old.pieces (if j = 0 then i else old.mate i))
    {m n : ℕ} (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hI : I.vH) (hIi : Function.Injective I)
    (ake : closure I.inside ⊆ P.inside)
    (o7 : A = closure P.inside \ I.inside) (reverse : Bool)
    (hout : ∀ p, (c p : V2) ∈ P.boundary ℝ ↔ depth L p = if reverse then d else -d)
    (hin : ∀ p, (c p : V2) ∈ I.boundary ℝ ↔ depth L p = if reverse then -d else d) :
    old.pieces (if j = 0 then i else old.mate i) ⊆ P.inside \ closure I.inside ∧
      Disjoint (aac f D2) (P.boundary ℝ ∪ I.boundary ℝ) ∧
      ∀ k, k ≠ (if j = 0 then i else old.mate i) →
        Disjoint (old.pieces k) (closure P.inside \ I.inside) := by
  have hstrict : old.pieces (if j = 0 then i else old.mate i) ⊆
      P.inside \ closure I.inside := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := agG.symm.subset hx
    exact _root_.dO.abkI hd c P I hP hPi hI hIi
      o7 reverse hout hin p hp
  have htrace (x : V2) (hx : x ∈ A) (hd : x ∈ aac f D2) :
      x ∈ old.pieces (if j = 0 then i else old.mate i) :=
    (D.q8U j).subset ⟨hA hx, hd⟩
  have hb := _root_.dO.kkT P I hP hPi hI hIi ake
  refine ⟨hstrict, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro x hx hxb
    have hxA : x ∈ A := o7.symm.subset (hxb.elim (fun h => hb.1 h) (fun h => hb.2 h))
    obtain ⟨p, hp, hpx⟩ := agG.symm.subset (htrace x hxA hx)
    change (c p : V2) = x at hpx
    change depth L (p : (ℝ × ℝ)) = 0 at hp
    rcases hxb with hxP | hxI
    · have hxp : (c p : V2) ∈ P.boundary ℝ := by rw [hpx]; exact hxP
      have h := (hout p).mp hxp
      cases reverse <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> linarith [hp]
    · have hxi : (c p : V2) ∈ I.boundary ℝ := by rw [hpx]; exact hxI
      have h := (hin p).mp hxi
      cases reverse <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> linarith [hp]
  · intro k hk
    apply disjoint_left.mpr
    intro x hx hxC
    exact disjoint_left.mp (old.disjoint hk) hx
      (htrace x (o7.symm.subset hxC) (old.aDw k hx))
theorem anM.abkD
    (old : anM e f R) (a b : old.Index)
    {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hP₀ : P₀.vH) (dZx : Function.Injective P₀)
    (hI₀ : I₀.vH) (c5F : Function.Injective I₀)
    (hI₁ : I₁.vH) (cWn : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    (aF5 : closure P₁.inside ⊆ I₀.inside)
    (gVI : old.pieces a ⊆ P₀.inside \ closure I₀.inside)
    (gVJ : old.pieces b ⊆ P₁.inside \ closure I₁.inside)
    (cAU : ∀ k, k ≠ a → Disjoint (old.pieces k) (closure P₀.inside \ I₀.inside))
    (bPu : ∀ k, k ≠ b → Disjoint (old.pieces k) (closure P₁.inside \ I₁.inside))
    (dI1 : Disjoint (aac f D2) (P₀.boundary ℝ ∪ I₀.boundary ℝ))
    (dI2 : Disjoint (aac f D2) (P₁.boundary ℝ ∪ I₁.boundary ℝ)) :
    let K := closure I₁.inside ∪ (D2 \ P₀.inside)
    (∀ k, old.pieces k ⊆ K ∨ Disjoint (old.pieces k) K) ∧
      Disjoint (old.pieces a ∪ old.pieces b) K ∧
      ¬ old.pieces a ⊆ K ∧ ¬ old.pieces b ⊆ K ∧
      Disjoint (K ∩ aac f D2) (closure P₀.inside \ I₁.inside) := by
  let K := closure I₁.inside ∪ (D2 \ P₀.inside)
  have ha : Disjoint (old.pieces a) K := by
    apply disjoint_left.mpr
    intro x hx hk
    rcases hk with hi | ho
    · exact (gVI hx).2 (subset_closure (aF5 (subset_closure (hn₁ hi))))
    · exact ho.2 (gVI hx).1
  have hb : Disjoint (old.pieces b) K := by
    apply disjoint_left.mpr
    intro x hx hk
    rcases hk with hi | ho
    · exact (gVJ hx).2 hi
    · exact ho.2 (hn₀ (subset_closure (aF5 (subset_closure (gVJ hx).1))))
  refine ⟨?_, disjoint_union_left.mpr ⟨ha, hb⟩, ?_, ?_, ?_⟩
  · intro k
    by_cases hka : k = a
    · exact Or.inr (hka ▸ ha)
    by_cases hkb : k = b
    · exact Or.inr (hkb ▸ hb)
    exact _root_.dO.abkM
      P₀ I₀ P₁ I₁ hI₀ c5F hI₁ cWn hn₀ hn₁ (old.connected k).isPreconnected
      (fun x hx ↦ (old.aDw k hx).1) (cAU k hka) (bPu k hkb)
  · intro h
    obtain ⟨x, hx⟩ := (old.connected a).nonempty
    exact disjoint_left.mp ha hx (h hx)
  · intro h
    obtain ⟨x, hx⟩ := (old.connected b).nonempty
    exact disjoint_left.mp hb hx (h hx)
  · apply _root_.dO.mYb P₀ I₁ hP₀ dZx hI₁ cWn
    exact disjoint_union_right.mpr
      ⟨dI1.mono_right subset_union_left, dI2.mono_right subset_union_right⟩
theorem anM.abkE
    (old : anM e f R) (a b : old.Index)
    {m₀ n₀ m₁ n₁ : ℕ}
    (P₀ : Polygon V2 (m₀ + 3)) (I₀ : Polygon V2 (n₀ + 3))
    (P₁ : Polygon V2 (m₁ + 3)) (I₁ : Polygon V2 (n₁ + 3))
    (hP₀ : P₀.vH) (dZx : Function.Injective P₀)
    (hI₀ : I₀.vH) (c5F : Function.Injective I₀)
    (hP₁ : P₁.vH) (eDJ : Function.Injective P₁)
    (hI₁ : I₁.vH) (cWn : Function.Injective I₁)
    (hn₀ : closure I₀.inside ⊆ P₀.inside) (hn₁ : closure I₁.inside ⊆ P₁.inside)
    (hdis : Disjoint (closure P₀.inside) (closure P₁.inside))
    (gVI : old.pieces a ⊆ P₀.inside \ closure I₀.inside)
    (gVJ : old.pieces b ⊆ P₁.inside \ closure I₁.inside)
    (cAU : ∀ k, k ≠ a → Disjoint (old.pieces k) (closure P₀.inside \ I₀.inside))
    (bPu : ∀ k, k ≠ b → Disjoint (old.pieces k) (closure P₁.inside \ I₁.inside))
    (dI1 : Disjoint (aac f D2) (P₀.boundary ℝ ∪ I₀.boundary ℝ))
    (dI2 : Disjoint (aac f D2) (P₁.boundary ℝ ∪ I₁.boundary ℝ)) :
    let K := (closure I₀.inside ∪ closure I₁.inside) ∪ (D2 \ (P₀.inside ∪ P₁.inside))
    (∀ k, old.pieces k ⊆ K ∨ Disjoint (old.pieces k) K) ∧
      (∀ k, k ≠ a → k ≠ b → old.pieces k ⊆ K) ∧
      Disjoint (old.pieces a ∪ old.pieces b) K ∧
      ¬ old.pieces a ⊆ K ∧ ¬ old.pieces b ⊆ K ∧
      Disjoint (K ∩ aac f D2)
        ((closure P₀.inside \ I₀.inside) ∪ (closure P₁.inside \ I₁.inside)) := by
  let K := (closure I₀.inside ∪ closure I₁.inside) ∪ (D2 \ (P₀.inside ∪ P₁.inside))
  have ha : Disjoint (old.pieces a) K := by
    apply disjoint_left.mpr
    intro x hx hk
    rcases hk with (hi₀ | hi₁) | ho
    · exact (gVI hx).2 hi₀
    · exact disjoint_left.mp hdis (subset_closure (gVI hx).1)
        (subset_closure (hn₁ hi₁))
    · exact ho.2 (Or.inl (gVI hx).1)
  have hb : Disjoint (old.pieces b) K := by
    apply disjoint_left.mpr
    intro x hx hk
    rcases hk with (hi₀ | hi₁) | ho
    · exact disjoint_left.mp hdis (subset_closure (hn₀ hi₀))
        (subset_closure (gVJ hx).1)
    · exact (gVJ hx).2 hi₁
    · exact ho.2 (Or.inr (gVJ hx).1)
  have hret (k) (hka : k ≠ a) (hkb : k ≠ b) : old.pieces k ⊆ K := by
    rcases _root_.dO.abkN
        P₀ I₀ P₁ I₁ hI₀ c5F hI₁ cWn hn₀ hn₁ (old.connected k).isPreconnected
        (fun x hx ↦ (old.aDw k hx).1) (cAU k hka) (bPu k hkb)
        with hi₀ | hi₁ | ho
    · exact fun x hx ↦ Or.inl (Or.inl (subset_closure (hi₀ hx)))
    · exact fun x hx ↦ Or.inl (Or.inr (subset_closure (hi₁ hx)))
    · exact fun x hx ↦ Or.inr ⟨(ho hx).1, fun h ↦ (ho hx).2
        (h.elim (fun h ↦ Or.inl (subset_closure h)) (fun h ↦ Or.inr (subset_closure h)))⟩
  refine ⟨?_, hret, disjoint_union_left.mpr ⟨ha, hb⟩, ?_, ?_, ?_⟩
  · intro k
    by_cases hka : k = a
    · exact Or.inr (hka ▸ ha)
    by_cases hkb : k = b
    · exact Or.inr (hkb ▸ hb)
    exact Or.inl (hret k hka hkb)
  · intro h
    obtain ⟨x, hx⟩ := (old.connected a).nonempty
    exact disjoint_left.mp ha hx (h hx)
  · intro h
    obtain ⟨x, hx⟩ := (old.connected b).nonempty
    exact disjoint_left.mp hb hx (h hx)
  · exact _root_.dO.abkP P₀ I₀ P₁ I₁
      hP₀ dZx hI₀ c5F hP₁ eDJ hI₁ cWn hn₀ hn₁ hdis dI1 dI2
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.ax3
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] (J : ax3 E)
theorem cL0 (j : Fin 2) (b : Bool) :
    c8 (ℝ × ℝ) (J.disk ∩ {z | side b (J.coordinate j z)})
      ((J.rim ∩ {z | side b (J.coordinate j z)}) ∪ J.axis j) := by
  have h := J.cV1.eiy (J.coordinate j)
    (J.a8N j) (J.iTp j) (J.mU9 j) rfl (J.iTq j)
    ⟨J.endpoint j.rev false, J.gav j.rev false, by
      simpa only [Fin.rev_rev, Bool.false_eq_true, if_false] using J.dY9 j.rev false⟩
    ⟨J.endpoint j.rev true, J.gav j.rev true, by
      simpa only [Fin.rev_rev, if_true] using J.dY9 j.rev true⟩
  cases b
  · exact h.1
  · simpa only [side, axis, if_true, union_comm] using h.2
theorem iU8 (b c : Bool) :
    c8 (ℝ × ℝ) (J.quarter b c)
      ((J.quarter b c ∩ J.rim) ∪ (J.radius 0 c ∪ J.radius 1 b)) := by
  let D := J.disk ∩ {z | side b (J.coordinate 0 z)}
  let rim := (J.rim ∩ {z | side b (J.coordinate 0 z)}) ∪ J.axis 0
  have asP : D ∩ {z | J.coordinate 1 z = 0} = J.radius 1 b := by
    rw [J.iVc]
    ext z
    exact ⟨fun hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩,
      fun hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩⟩
  have mXT : rim ∩ {z | J.coordinate 1 z = 0} = {J.center, J.endpoint 1 b} := by
    apply Subset.antisymm
    · rintro z ⟨hz | hz, hz1⟩
      · have hzR : z ∈ J.radius 1 b := (J.iVc 1 b).symm.subset
          ⟨⟨J.cV1.1 hz.1, hz1⟩, hz.2⟩
        exact Or.inr ((J.mXU 1 b).subset ⟨hzR, hz.1⟩)
      · exact Or.inl (J.f9A.subset ⟨hz, hz.1, hz1⟩)
    · rintro z (rfl | rfl)
      · exact ⟨Or.inr (J.cWd 0).1, J.center_zero 1⟩
      · have haR : J.endpoint 1 b ∈ J.radius 1 b := right_mem_segment ℝ _ _
        exact ⟨Or.inl ⟨J.gav 1 b, J.gaw 1 b _ haR⟩,
          (J.dZa 1 b haR).2⟩
  have h := (J.cL0 0 b).eiy (J.coordinate 1)
    ((J.a8N 1).mono inter_subset_left) (J.kkL 1 b)
    (J.gat 1 b).symm asP mXT
    ⟨J.endpoint 0 false, Or.inr (J.dZa 0 false (right_mem_segment ℝ _ _)),
      J.dY9 0 false⟩
    ⟨J.endpoint 0 true, Or.inr (J.dZa 0 true (right_mem_segment ℝ _ _)),
      J.dY9 0 true⟩
  have hball : c8 (ℝ × ℝ) (D ∩ {z | side c (J.coordinate 1 z)})
      ((rim ∩ {z | side c (J.coordinate 1 z)}) ∪ J.radius 1 b) := by
    cases c
    · exact h.1
    · simpa only [D, rim, side, if_true, union_comm] using h.2
  have o7 : D ∩ {z | side c (J.coordinate 1 z)} = J.quarter b c := by
    ext z
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have o9 : (J.rim ∩ {z | side b (J.coordinate 0 z)}) ∩
      {z | side c (J.coordinate 1 z)} = J.quarter b c ∩ J.rim := by
    ext z
    exact ⟨fun h => ⟨⟨J.cV1.1 h.1.1, h.1.2, h.2⟩, h.1.1⟩,
      fun h => ⟨⟨h.2, h.1.2.1⟩, h.1.2.2⟩⟩
  have fq : (rim ∩ {z | side c (J.coordinate 1 z)}) ∪ J.radius 1 b =
      (J.quarter b c ∩ J.rim) ∪ (J.radius 0 c ∪ J.radius 1 b) := by
    have hr : J.radius 0 c = J.axis 0 ∩ {z | side c (J.coordinate 1 z)} := J.iVc 0 c
    change (((J.rim ∩ {z | side b (J.coordinate 0 z)}) ∪ J.axis 0) ∩
      {z | side c (J.coordinate 1 z)}) ∪ J.radius 1 b = _
    rw [union_inter_distrib_right, o9, ← hr, union_assoc]
  simpa only [o7, fq] using hball
theorem iU6 (b c : Bool) : J.quarter b c ∩ J.axis 0 = J.radius 0 c := by
  rw [J.iVc]
  ext z
  constructor
  · exact fun hz => ⟨hz.2, hz.1.2.2⟩
  · intro hz
    refine ⟨⟨hz.1.1, ?_, hz.2⟩, hz.1⟩
    have hz0 : J.coordinate 0 z = 0 := hz.1.2
    cases b <;> simp [side, hz0]
theorem iU7 (b c : Bool) : J.quarter b c ∩ J.axis 1 = J.radius 1 b := by
  rw [J.iVc]
  ext z
  constructor
  · exact fun hz => ⟨hz.2, hz.1.2.1⟩
  · intro hz
    refine ⟨⟨hz.1.1, hz.2, ?_⟩, hz.1⟩
    have hz1 : J.coordinate 1 z = 0 := hz.1.2
    cases c <;> simp [side, hz1]
theorem mXR (b c : Bool) :
    c8 ℝ (J.radius 0 c ∪ J.radius 1 b) {J.endpoint 0 c, J.endpoint 1 b} ∧
    c8 ℝ (J.quarter b c ∩ J.rim) {J.endpoint 0 c, J.endpoint 1 b} ∧
    (J.radius 0 c ∪ J.radius 1 b) ∩ (J.quarter b c ∩ J.rim) =
      {J.endpoint 0 c, J.endpoint 1 b} := by
  let U := J.radius 0 c ∪ J.radius 1 b
  let O := J.quarter b c ∩ J.rim
  have hR0 : J.radius 0 c ⊆ J.quarter b c :=
    fun _ hz => ((J.iU6 b c).symm.subset hz).1
  have hR1 : J.radius 1 b ⊆ J.quarter b c :=
    fun _ hz => ((J.iU7 b c).symm.subset hz).1
  have hU : c8 ℝ U {J.endpoint 0 c, J.endpoint 1 b} := by
    have hinter : segment ℝ (J.endpoint 0 c) J.center ∩
        segment ℝ J.center (J.endpoint 1 b) = {J.center} := by
      simpa only [radius, segment_symm (𝕜 := ℝ) (J.endpoint 0 c) J.center]
        using J.kkJ b c
    have h := e3t (J.gat 0 c)
      (J.gat 1 b).symm hinter
    simpa only [U, radius, segment_symm (𝕜 := ℝ) (J.endpoint 0 c) J.center] using h
  have rP : J.endpoint 0 c ≠ J.endpoint 1 b := by
    intro h
    exact J.gat 0 c ((J.kkJ b c).subset
      ⟨right_mem_segment ℝ _ _, h.symm ▸ right_mem_segment ℝ _ _⟩)
  have hUO : U ∩ O = {J.endpoint 0 c, J.endpoint 1 b} := by
    apply Subset.antisymm
    · rintro z ⟨hz | hz, _, hzq⟩
      · exact Or.inl ((J.mXU 0 c).subset ⟨hz, hzq⟩)
      · exact Or.inr ((J.mXU 1 b).subset ⟨hz, hzq⟩)
    · rintro z (rfl | rfl)
      · exact ⟨Or.inl (right_mem_segment ℝ _ _), hR0 (right_mem_segment ℝ _ _),
          J.gav 0 c⟩
      · exact ⟨Or.inr (right_mem_segment ℝ _ _), hR1 (right_mem_segment ℝ _ _),
          J.gav 1 b⟩
  obtain ⟨O', hO', oL, hinter⟩ := (J.iU8 b c).bG2
    hU subset_union_right rP
  have bnl : O' = O := by
    apply Subset.antisymm
    · intro z hz
      by_cases hzU : z ∈ U
      · exact (hUO.symm.subset (hinter.subset ⟨hzU, hz⟩)).2
      · exact (oL.subset (Or.inr hz)).resolve_right hzU
    · intro z hz
      by_cases hzU : z ∈ U
      · exact hO'.1 (hUO.subset ⟨hzU, hz⟩)
      · exact (oL.symm.subset (Or.inl hz)).resolve_left hzU
  have fTy : c8 ℝ O {J.endpoint 0 c, J.endpoint 1 b} := by
    rw [← bnl]
    exact hO'
  exact ⟨hU, fTy, hUO⟩
theorem mXV (b c : Bool) :
    J.quarter b c ∩ J.quarter b (!c) = J.radius 1 b ∧
    J.quarter b c ∩ J.quarter (!b) c = J.radius 0 c ∧
    J.quarter b c ∩ J.quarter (!b) (!c) = {J.center} := by
  have hboth (b : Bool) {x : ℝ} (h : side b x) (h' : side (!b) x) : x = 0 := by
    cases b
    · exact le_antisymm h h'
    · exact le_antisymm h' h
  have hm (b c : Bool) : J.center ∈ J.quarter b c := by
    refine ⟨(J.cWd 0).1.1, ?_, ?_⟩
    · cases b <;> simp [side, J.center_zero]
    · cases c <;> simp [side, J.center_zero]
  refine ⟨?_, ?_, ?_⟩
  · apply Subset.antisymm
    · intro z hz
      exact (J.iU7 b c).subset
        ⟨hz.1, hz.1.1, hboth c hz.1.2.2 hz.2.2.2⟩
    · intro z hz
      exact ⟨((J.iU7 b c).symm.subset hz).1,
        ((J.iU7 b (!c)).symm.subset hz).1⟩
  · apply Subset.antisymm
    · intro z hz
      exact (J.iU6 b c).subset
        ⟨hz.1, hz.1.1, hboth b hz.1.2.1 hz.2.2.1⟩
    · intro z hz
      exact ⟨((J.iU6 b c).symm.subset hz).1,
        ((J.iU6 (!b) c).symm.subset hz).1⟩
  · apply Subset.antisymm
    · intro z hz
      exact J.f9A.subset
        ⟨⟨hz.1.1, hboth b hz.1.2.1 hz.2.2.1⟩, hz.1.1, hboth c hz.1.2.2 hz.2.2.2⟩
    · rintro z rfl
      exact ⟨hm b c, hm (!b) (!c)⟩
omit [FiniteDimensional ℝ E] in
theorem abjz : (⋃ b : Bool, ⋃ c : Bool, J.quarter b c) = J.disk := by
  ext z
  constructor
  · intro hz
    obtain ⟨b, c, hz⟩ := mem_iUnion₂.mp hz
    exact hz.1
  · intro hz
    have kH (x : ℝ) : ∃ b : Bool, side b x := by
      rcases le_total x 0 with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨b, hb⟩ := kH (J.coordinate 0 z)
    obtain ⟨c, hc⟩ := kH (J.coordinate 1 z)
    exact mem_iUnion₂.mpr ⟨b, c, hz, hb, hc⟩
end PoincareMT.aY.dO.ax3
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open dO
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem oG.aaqw
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (T M : SimplicialComplex ℝ V3) (hT : T.faces.Finite)
    (fT : V3 → V2) (hfT : fF fT T.space) (f50 : InjOn fT T.space)
    {n : ℕ} (L : Polygon V3 (n + 3))
    (hL : L.vH) (hLi : Function.Injective L)
    {m : ℕ} (R : Polygon V3 (m + 3))
    (hR : R.vH) (hRi : Function.Injective R)
    {d : Set V3} (hd : c8 P2 d (R.boundary ℝ))
    (hdS : d ⊆ sphere (0 : V3) 1)
    (aNN : s.map '' R.boundary ℝ = Q.symm '' L.boundary ℝ)
    {O : Set V3} (hO : IsOpen O) (hLO : L.boundary ℝ ⊆ O) (hOQ : O ⊆ Q.target)
    (bYH : ∀ x ∈ O, Q.symm x ∈ S ↔ x ∈ M.space)
    (aZ6 : ∀ x ∈ O, x ∈ L.boundary ℝ ↔ x ∈ T.space ∧ x ∈ M.space)
    (bbo : ∀ w ∈ L.boundary ℝ, ∀ V : Set V3, IsOpen V → w ∈ V →
      ∃ B : Qa V3 C3,
        w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
        k7 B B.source ∧
        k7 B.symm B.target ∧
        (∀ x ∈ B.source, x ∈ M.space ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, x ∈ T.space ↔ (B x).1.1 = 0) :
    ∃ (k : ℕ) (sigma : C3 → V3),
      fF sigma (oN ×ˢ Icc (0 : ℝ) (k + 3)) ∧
      MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (k + 3)) O ∧
      L.boundary ℝ ⊆ interior (sigma '' (oN ×ˢ Icc (0 : ℝ) (k + 3))) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (k + 3)),
        sigma x ∈ T.space ↔ (x : C3).1 ∈ alP 0) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (k + 3)),
        Q.symm (sigma x) ∈ S ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (k + 3)),
        sigma x ∈ L.boundary ℝ ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ => sigma ((0, 0), t)) '' Icc (0 : ℝ) (k + 3) = L.boundary ℝ ∧
      ∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (k + 3)),
        sigma x = sigma y ↔ (x : C3).1 = (y : C3).1 ∧
          ((x : C3).2 = (y : C3).2 ∨
            ((x : C3).2 = 0 ∧ (y : C3).2 = k + 3) ∨
            ((y : C3).2 = 0 ∧ (x : C3).2 = k + 3)) := by
  classical
  obtain ⟨p, A, q, F, hp, hpA, hA, hAS, hRA, hAopen, hF, hFq,
      f, g, hf, hg, hfi, hgi, hgf, hfg, hfA, hfq, hFf,
      r, P, hPi, hP, hPb, baD, bLk, U, hU, hrU, hSU, B, hB⟩ :=
    s.aaqx R hR hRi hd hdS
  let V := O ∩ (Q.target ∩ Q.symm ⁻¹' U)
  have hV : IsOpen V := hO.inter (Q.symm.isOpen_inter_preimage hU)
  have hLV : L.boundary ℝ ⊆ V := by
    intro x hx
    exact ⟨hLO hx, hOQ (hLO hx), hrU (aNN.symm.subset ⟨x, hx, rfl⟩)⟩
  obtain ⟨J, hJ, hLJ, hJV⟩ :=
    SimplicialComplex.a3s L.bJ6 hV hLV
  have hJQ : J.space ⊆ Q.target := fun _ hx => (hJV hx).2.1
  obtain ⟨Ps, hPs, qNq, _, mEg⟩ := s.dHM Q hQ J hJ hJQ
  obtain ⟨v, hv, hvS, hvi, qNr, aaqy, bJC⟩ :=
    s.kcy Q hQ J Ps hJ hJQ hPs qNq
  have hvA : MapsTo v Ps.space A := by
    intro x hx
    have hxJ := (qNq.subset hx).2
    have hxU : Q.symm x ∈ U := (hJV hxJ).2.2
    have hxS : Q.symm x ∈ S := (mEg x hxJ).mpr hx
    obtain ⟨y, hy, hyx⟩ := hSU.subset ⟨hxS, hxU⟩
    have hvy : v x = y := by
      have hmap : s.map (v x) = s.map y := (qNr x hx).trans hyx.symm
      rw [s.map_eq ⟨v x, hvS hx⟩, s.map_eq ⟨y, hAS hy.1⟩] at hmap
      exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hmap))
    exact hvy ▸ hy.1
  let E := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let iMJ : V3 → V2 := E ∘ f ∘ v
  have aaqz : fF iMJ Ps.space :=
    (hf.comp hv hvA).postcomp E.toContinuousAffineEquiv.toContinuousAffineMap
  have aaqA : InjOn iMJ Ps.space := by
    intro x hx y hy heq
    exact hvi hx hy (hfi (hvA hx) (hvA hy) (E.injective heq))
  let marks : Fin 3 → SimplicialComplex ℝ V3 := ![T, Ps, L.aSn hL]
  have hmarks (j : Fin 3) : (marks j).faces.Finite := by
    fin_cases j
    · exact hT
    · exact hPs
    · exact L.bew hL
  have hPL : (marks 2).space = L.boundary ℝ := L.a69 hL
  have hlocal (x : V3) (hx : x ∈ interior J.space) :
      x ∈ Ps.space ↔ x ∈ M.space :=
    (mEg x (interior_subset hx)).symm.trans (bYH x (hJV (interior_subset hx)).1)
  have mEh (x : V3) (hx : x ∈ interior J.space) :
      x ∈ L.boundary ℝ ↔ x ∈ (marks 0).space ∧ x ∈ (marks 1).space := by
    change x ∈ L.boundary ℝ ↔ x ∈ T.space ∧ x ∈ Ps.space
    rw [hlocal x hx]
    exact aZ6 x (hJV (interior_subset hx)).1
  have abp : ∀ x ∈ L.boundary ℝ, ∃ H : Qa V3 V3,
      x ∈ H.source ∧ H ∈ jz V3 ∧
      ∀ (j : Fin 2) y, y ∈ H.source →
        (y ∈ (marks j.castSucc).space ↔ H y j.castSucc = 0) := by
    intro x hx
    obtain ⟨B, hxB, hBJ, hBx, hB, hBi, hBM, hBT⟩ :=
      bbo x hx (interior J.space) isOpen_interior (hLJ hx)
    have kcz (y : V3) (hy : y ∈ B.source) : y ∈ Ps.space ↔ (B y).2 = 0 :=
      (hlocal y (hBJ hy)).trans (hBM y hy)
    obtain ⟨H, hH, hxH, hHs, hHx, aaqB⟩ :=
      qNs B hB hBi hxB hBx
        (fun j : Fin 2 => (marks j.castSucc).space) hBT kcz
    exact ⟨H, hxH, hH, aaqB⟩
  let coords : Fin 2 → V3 → V2 := ![fT, iMJ]
  have aae (j : Fin 2) : fF (coords j) (marks j.castSucc).space := by
    fin_cases j
    · exact hfT
    · exact aaqz
  have aaqC (j : Fin 2) : InjOn (coords j) (marks j.castSucc).space := by
    fin_cases j
    · exact f50
    · exact aaqA
  obtain ⟨k, sigma, aUT, kcA, hInt, cD6, aIK, a5l, bYF⟩ :=
    aap0 marks hmarks L hL hLi hPL
      isOpen_interior hLJ mEh abp coords aae aaqC
  refine ⟨k, sigma, aUT, fun x hx => (hJV (interior_subset (kcA hx))).1,
    hInt, cD6 0, ?_, aIK, a5l, bYF⟩
  intro x
  exact (mEg (sigma x) (interior_subset (kcA x.property))).trans (cD6 1 x)
theorem oG.qNt
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (T M : SimplicialComplex ℝ V3) (hT : T.faces.Finite)
    (fT : V3 →ᴬ[ℝ] V2) (f50 : InjOn fT T.space)
    {n : ℕ} (L : Polygon V3 (n + 3))
    (hL : L.vH) (hLi : Function.Injective L)
    {m : ℕ} (R : Polygon V3 (m + 3))
    (hR : R.vH) (hRi : Function.Injective R)
    {d : Set V3} (hd : c8 P2 d (R.boundary ℝ))
    (hdS : d ⊆ sphere (0 : V3) 1)
    (aNN : s.map '' R.boundary ℝ = Q.symm '' L.boundary ℝ)
    {O : Set V3} (hO : IsOpen O) (hLO : L.boundary ℝ ⊆ O) (hOQ : O ⊆ Q.target)
    (bYH : ∀ x ∈ O, Q.symm x ∈ S ↔ x ∈ M.space)
    (aZ6 : ∀ x ∈ O, x ∈ L.boundary ℝ ↔ x ∈ T.space ∧ x ∈ M.space)
    (bbo : ∀ w ∈ L.boundary ℝ, ∀ V : Set V3, IsOpen V → w ∈ V →
      ∃ B : Qa V3 C3,
        w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
        k7 B B.source ∧
        k7 B.symm B.target ∧
        (∀ x ∈ B.source, x ∈ M.space ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, x ∈ T.space ↔ (B x).1.1 = 0) :
    ∃ (k : ℕ) (sigma : C3 → V3),
      fF sigma (oN ×ˢ Icc (0 : ℝ) (k + 3)) ∧
      MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (k + 3)) O ∧
      L.boundary ℝ ⊆ interior (sigma '' (oN ×ˢ Icc (0 : ℝ) (k + 3))) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (k + 3)),
        sigma x ∈ T.space ↔ (x : C3).1 ∈ alP 0) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (k + 3)),
        Q.symm (sigma x) ∈ S ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (k + 3)),
        sigma x ∈ L.boundary ℝ ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ => sigma ((0, 0), t)) '' Icc (0 : ℝ) (k + 3) = L.boundary ℝ ∧
      ∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (k + 3)),
        sigma x = sigma y ↔ (x : C3).1 = (y : C3).1 ∧
          ((x : C3).2 = (y : C3).2 ∨
            ((x : C3).2 = 0 ∧ (y : C3).2 = k + 3) ∨
            ((y : C3).2 = 0 ∧ (x : C3).2 = k + 3)) := by
  exact s.aaqw Q hQ T M hT fT
    ((T.wY fT).afb hT) f50 L hL hLi R hR hRi
    hd hdS aNN hO hLO hOQ bYH aZ6 bbo
end PoincareMT.aY
end
section
noncomputable section
open Set Geometry
namespace PoincareMT.aY
theorem aaPW
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (s : Finset E) (hind : AffineIndependent ℝ ((↑) : s → E)) (hcard : s.card = 3) :
    c8 (ℝ × ℝ) (convexHull ℝ (s : Set E))
      (intrinsicFrontier ℝ (convexHull ℝ (s : Set E))) := by
  classical
  let hi : ∀ a ∈ ({s} : Set (Finset E)), AffineIndependent ℝ ((↑) : a → E) := by
    rintro a rfl
    exact hind
  let hx : ∀ a ∈ ({s} : Set (Finset E)), ∀ b ∈ ({s} : Set (Finset E)),
      convexHull ℝ (a : Set E) ∩ convexHull ℝ (b : Set E) ⊆
        convexHull ℝ ((a : Set E) ∩ b) := by
    rintro a rfl b rfl
    simp
  let K := SimplicialComplex.dYo {s} hi hx
  have hs : s ∈ K.faces := by
    exact ⟨Finset.card_pos.mp (by omega), s, by simp, Finset.Subset.rfl⟩
  obtain ⟨v0, v1, v2, h01, h02, h12, am4⟩ := Finset.card_eq_three.mp hcard
  obtain ⟨F, R, hRF, _, _, _, _, n8, _⟩ :=
    K.gRl h01 h02 h12 (am4 ▸ hs)
  let Δ := convexHull ℝ (range aDv.atV)
  have htarget : F '' Δ = convexHull ℝ (s : Set E) := by
    simpa only [am4, Finset.coe_insert, Finset.coe_singleton] using n8
  have oq := (aDv.atV.dgr
    aDv.ciL).affine_image F hRF.injective.injOn
  have lW : F '' frontier Δ = intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyΔ : y ∈ Δ :=
        ((Set.finite_range _).isCompact_convexHull ℝ).isClosed.frontier_subset hy
      have hFx := htarget.subset (mem_image_of_mem F hyΔ)
      apply (fsX F R hRF htarget hFx).mp
      rwa [hRF y]
    · intro hx
      have hxT : x ∈ convexHull ℝ (s : Set E) := by
        have hc := frontier_subset_closure (intrinsicFrontier_subset_frontier hx)
        simpa only [s.finite_toSet.isCompact_convexHull ℝ |>.isClosed.closure_eq] using hc
      obtain ⟨y, hy, rfl⟩ := htarget.symm.subset hxT
      refine ⟨y, ?_, rfl⟩
      have hh := (fsX F R hRF htarget
        (htarget.subset (mem_image_of_mem F hy))).mpr hx
      rwa [hRF y] at hh
  rw [htarget, lW] at oq
  exact oq
local notation "V3" => (Fin 3 → ℝ)
end PoincareMT.aY
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem a4S.qWx
    {E X : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces)
    (Q : Qa X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {S : Set X} (arx : a4S Q S g s A) :
    ∃ (γ : Type) (_ : Finite γ) (d r : γ → Set E),
      (Pairwise fun i j => Disjoint (d i) (d j)) ∧
      g '' (⋃ i, d i) = S ∩ (g '' convexHull ℝ (s : Set E)) ∧
      (⋃ i, d i) ⊆ convexHull ℝ (s : Set E) ∧
      ∀ i, c8 ℝ (d i) (r i) ∧
        r i = d i ∩ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) ∧
        ∀ a : Finset E, a ⊆ s → a.card = 2 → ¬ r i ⊆ convexHull ℝ (a : Set E) := by
  classical
  obtain ⟨γ, hγ, d, r, hdis, aar, htarget, awT⟩ :=
    arx.aatc K g hgi hs Q A hmap hA
  obtain ⟨B, hleft, hright, cGs, lKN⟩ :=
    aazh K g hgi hs Q A hmap hA
  let T := convexHull ℝ (A '' (s : Set E))
  let H := convexHull ℝ (s : Set E)
  have hBi : InjOn B T := hright.injOn
  have hdT (i) : d i ⊆ T := fun _ hx => (htarget (mem_iUnion.mpr ⟨i, hx⟩)).1
  have hnonempty : T.Nonempty := ((K.nonempty_of_mem_faces hs).to_set.image A).convexHull
  have mHO : InjOn B (affineSpan ℝ T) :=
    B.toAffineMap.bYI (convex_convexHull ℝ _) hnonempty hBi
  have hBH : B '' T = H := by
    refine Subset.antisymm cGs.image_subset ?_
    intro x hx
    have hAx : A x ∈ T :=
      (A.toAffineMap.image_convexHull (s : Set E)).subset (mem_image_of_mem A hx)
    exact ⟨A x, hAx, hleft hx⟩
  have cW : B '' intrinsicFrontier ℝ T = intrinsicFrontier ℝ H :=
    (B.toAffineMap.dtp T mHO).symm.trans
      (congrArg (intrinsicFrontier ℝ) hBH)
  have cAK : IsClosed T :=
    ((s.finite_toSet.image A).isCompact_convexHull ℝ).isClosed
  have hgd (i) : g '' (B '' d i) = Q.symm '' d i := by
    rw [image_image]
    exact image_congr (fun x hx => lKN (hdT i hx))
  refine ⟨γ, hγ, fun i => B '' d i, fun i => B '' r i, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    have heq : y = z := hBi (hdT i hy) (hdT j hz) (hyx.trans hzx.symm)
    exact disjoint_left.mp (hdis hij) hy (heq.symm ▸ hz)
  · rw [image_iUnion]
    simp_rw [hgd]
    rwa [image_iUnion] at aar
  · rintro x hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact cGs (hdT i hy)
  · intro i
    refine ⟨(awT i).1.affine_image B (hBi.mono (hdT i)), ?_, ?_⟩
    · change B '' r i = (B '' d i) ∩ intrinsicFrontier ℝ H
      rw [(awT i).2.1]
      apply Subset.antisymm
      · rintro x ⟨y, hy, rfl⟩
        exact ⟨mem_image_of_mem B hy.1, cW.subset (mem_image_of_mem B hy.2)⟩
      · rintro x ⟨⟨y, hy, hyx⟩, ag8⟩
        obtain ⟨z, hz, hzx⟩ := cW.symm.subset ag8
        have heq : y = z := hBi (hdT i hy) (intrinsicFrontier_subset cAK hz)
          (hyx.trans hzx.symm)
        exact ⟨y, ⟨hy, heq.symm ▸ hz⟩, hyx⟩
    · intro a has ha hsub
      apply (awT i).2.2 a has ha
      intro y hy
      have hBy := hsub (mem_image_of_mem B hy)
      have hAy : A (B y) = y := hright (hdT i ((awT i).1.1 hy))
      exact (A.toAffineMap.image_convexHull (a : Set E)).subset ⟨B y, hBy, hAy⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem e3W (p : (T.marked 2).vertices)
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) (hps : (p : T.index → ℝ × V3) ∈ s) :
    let : Fintype T.ambient.faces := T.finite.fintype
    (T.ambient.m6 s).space ⊆ ((T.aiQ p).link p).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.aiQ p
  have hpK : {(p : T.index → ℝ × V3)} ∈ T.ambient.faces :=
    T.ambient.down_closed (T.arG 2 hs)
      (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty _)
  have ab8 : N.jZ p = N := (T.dhH p).2.2.1
  change (T.ambient.m6 s).space ⊆ (N.link p).space
  intro x hx
  obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hx
  have hfN : f ∈ N.faces := T.ambient.a04
    (Finset.singleton_subset_iff.mpr hps) hf
  have aSL : (p : T.index → ℝ × V3) ∉ f := by
    intro hpf
    obtain ⟨u, hu, hsu, hup⟩ := hf.2 p hpf
    have he : (⟨u, hu⟩ : T.ambient.faces) = ⟨{(p : T.index → ℝ × V3)}, hpK⟩ :=
      T.ambient.aGt (by
        simpa only [Finset.centroid_singleton, id_eq] using hup)
    have bL1 : u = {(p : T.index → ℝ × V3)} := congrArg Subtype.val he
    have hle := Finset.card_le_card hsu
    rw [bL1, Finset.card_singleton, hcard] at hle
    omega
  have hfst : f ∈ (N.jZ p).faces := ab8.symm ▸ hfN
  exact (N.link p).convexHull_subset_space ⟨hfN, aSL, hfst.2⟩ hxf
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem fw3 (p : (T.marked 2).vertices) :
    c8 P2 (T.apH {(p : T.index → ℝ × V3)})
      (T.ak6 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ∧
    ((p : T.index → ℝ × V3) ∈ (T.marked 1).space →
      ∃ a z : T.index → ℝ × V3, a ≠ z ∧
        c8 ℝ
          (T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) {a, z} ∧
        c8 ℝ
          (T.apH {(p : T.index → ℝ × V3)} ∩ ((T.aiQ p).link p).space)
          {a, z} ∧
        (T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ∩
          (T.apH {(p : T.index → ℝ × V3)} ∩ ((T.aiQ p).link p).space) =
            {a, z}) := by
  classical
  let N := T.aiQ p
  let B := T.apH {(p : T.index → ℝ × V3)}
  have hBN : B ⊆ N.space := (T.cpR p).subset.trans inter_subset_left
  have hBD (x : N.space) : (x : T.index → ℝ × V3) ∈ B ↔
      (x : T.index → ℝ × V3) ∈ (T.marked 2).space := by
    change (x : T.index → ℝ × V3) ∈ T.apH {(p : T.index → ℝ × V3)} ↔ _
    rw [T.cpR]
    exact and_iff_right x.property
  obtain ⟨boundary, C, L, G, hC, hcv, hz, hrep, hG, hbp, ace, _, _, aj9, cW⟩ :=
    T.iWB p
  have hinter (hp : (p : T.index → ℝ × V3) ∉ (T.marked 1).space) (x : N.space) :
      ((x : T.index → ℝ × V3) ∈ (T.marked 2).space ↔ (G x : C3).2 = 0) ∧
        (x : T.index → ℝ × V3) ∉ (T.marked 1).space := by
    have hfalse : boundary ≠ true := fun h => hp (hbp.mp h)
    constructor
    · simpa only [hfalse, Bool.false_eq_true, false_implies, true_and] using aj9 x
    · exact fun h => hfalse ((cW x).mp h).1
  have fq (hp : (p : T.index → ℝ × V3) ∈ (T.marked 1).space) (x : N.space) :
      ((x : T.index → ℝ × V3) ∈ (T.marked 2).space ↔
        (G x : C3).2 = 0 ∧ 0 ≤ (G x : C3).1.1) ∧
      ((x : T.index → ℝ × V3) ∈ (T.marked 1).space ↔ (G x : C3).1.1 = 0) := by
    have aRU := hbp.mpr hp
    constructor
    · simpa only [aRU, true_implies, and_comm] using aj9 x
    · simpa only [aRU, true_and] using cW x
  obtain ⟨kL, aeB, q0, q1, hq, mJ, hcap, nZ⟩ :=
    afP.m1v hC hcv hz L hrep
  obtain ⟨g, hg, ag6⟩ := hG.symm
  have hginj : InjOn g C := by
    intro x hx y hy hxy
    have he : G.symm ⟨x, hx⟩ = G.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [ag6] using hxy
    exact congrArg Subtype.val (G.symm.injective he)
  have himage (U : Set C3) (S : Set (T.index → ℝ × V3))
      (hUC : U ⊆ C) (hSN : S ⊆ N.space)
      (hiff : ∀ x : N.space, (G x : C3) ∈ U ↔ (x : T.index → ℝ × V3) ∈ S) :
      g '' U = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h : (G.symm ⟨y, hUC hy⟩ : T.index → ℝ × V3) ∈ S := (hiff _).mp (by
        simpa only [G.apply_symm_apply] using hy)
      rwa [ag6] at h
    · intro hx
      refine ⟨G ⟨x, hSN hx⟩, (hiff _).mpr hx, ?_⟩
      rw [← ag6, G.symm_apply_apply]
  have eiU : frontier C ∩ {x : C3 | x.2 = 0 ∧ 0 ≤ x.1.1} ⊆ C :=
    fun _ hx => hC.isClosed.frontier_subset hx.1
  by_cases ah0 : (p : T.index → ℝ × V3) ∈ (T.marked 1).space
  · have hbase : g '' (C ∩ {x : C3 | x.2 = 0 ∧ 0 ≤ x.1.1}) = B := by
      apply himage _ _ inter_subset_left hBN
      intro x
      exact ⟨fun hx => (hBD x).mpr (((fq ah0 x).1).mpr hx.2),
        fun hx => ⟨(G x).property, ((fq ah0 x).1).mp ((hBD x).mp hx)⟩⟩
    have o9 : g '' (frontier C ∩ {x : C3 | x.2 = 0 ∧ 0 ≤ x.1.1}) =
        B ∩ (N.link p).space := by
      apply himage _ _ eiU (inter_subset_left.trans hBN)
      intro x
      constructor
      · intro hx
        exact ⟨(hBD x).mpr (((fq ah0 x).1).mpr hx.2), (ace x).mpr hx.1⟩
      · intro hx
        exact ⟨(ace x).mp hx.2, ((fq ah0 x).1).mp ((hBD x).mp hx.1)⟩
    have eCa : g '' (C ∩ {x : C3 | x.2 = 0 ∧ x.1.1 = 0}) =
        B ∩ (T.marked 1).space := by
      apply himage _ _ inter_subset_left (inter_subset_left.trans hBN)
      intro x
      constructor
      · intro hx
        exact ⟨(hBD x).mpr (((fq ah0 x).1).mpr ⟨hx.2.1, hx.2.2.ge⟩),
          ((fq ah0 x).2).mpr hx.2.2⟩
      · intro hx
        exact ⟨(G x).property, (((fq ah0 x).1).mp ((hBD x).mp hx.1)).1,
          ((fq ah0 x).2).mp hx.2⟩
    have hball := aeB.aqT hg inter_subset_left hginj
    rw [hbase, image_union, o9, eCa] at hball
    refine ⟨?_, fun _ => ?_⟩
    · rwa [T.cWy]
    · have hq0 : q0 ∈ C := (mJ.1 (by simp)).1
      have hq1 : q1 ∈ C := (mJ.1 (by simp)).1
      refine ⟨g q0, g q1, fun heq => hq (hginj hq0 hq1 heq), ?_, ?_, ?_⟩
      · have h := mJ.aqT hg inter_subset_left hginj
        simpa only [eCa, image_pair] using h
      · have h := hcap.aqT hg eiU hginj
        simpa only [o9, image_pair] using h
      · rw [← eCa, ← o9, ← hginj.image_inter inter_subset_left eiU,
          nZ, image_pair]
  · have hbase : g '' (C ∩ {x : C3 | x.2 = 0}) = B := by
      apply himage _ _ inter_subset_left hBN
      intro x
      exact ⟨fun hx => (hBD x).mpr (((hinter ah0 x).1).mpr hx.2),
        fun hx => ⟨(G x).property, ((hinter ah0 x).1).mp ((hBD x).mp hx)⟩⟩
    have o9 : g '' (frontier C ∩ {x : C3 | x.2 = 0}) =
        B ∩ (N.link p).space := by
      apply himage _ _ (fun _ hx => hC.isClosed.frontier_subset hx.1)
        (inter_subset_left.trans hBN)
      intro x
      constructor
      · intro hx
        exact ⟨(hBD x).mpr (((hinter ah0 x).1).mpr hx.2), (ace x).mpr hx.1⟩
      · intro hx
        exact ⟨(ace x).mp hx.2, ((hinter ah0 x).1).mp ((hBD x).mp hx.1)⟩
    have m1w : B ∩ (T.marked 1).space = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (hinter ah0 ⟨x, hBN hx.1⟩).2 hx.2
    have hball := kL.aqT hg inter_subset_left hginj
    rw [hbase, o9] at hball
    refine ⟨?_, fun hp => (ah0 hp).elim⟩
    rwa [T.cWy, m1w, union_empty]
open Classical in
theorem duV (p : (T.marked 2).vertices) :
    c8 P2 (T.apH {(p : T.index → ℝ × V3)})
      (T.ak6 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) :=
  (T.fw3 p).1
open Classical in
theorem iWD (p : (T.marked 2).vertices)
    (ah0 : (p : T.index → ℝ × V3) ∈ (T.marked 1).space) :
    ∃ a z : T.index → ℝ × V3, a ≠ z ∧
      c8 ℝ
        (T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) {a, z} ∧
      c8 ℝ
        (T.apH {(p : T.index → ℝ × V3)} ∩ ((T.aiQ p).link p).space)
        {a, z} ∧
      (T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ∩
        (T.apH {(p : T.index → ℝ × V3)} ∩ ((T.aiQ p).link p).space) =
          {a, z} :=
  (T.fw3 p).2 ah0
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem rti
    {ι : Type*} {e : ι → Qa X0 V3}
    (phi psi : C(H0, H0)) {R D : Set X0} (hR : IsCompact R)
    {cut a b : ℝ} (ha : cut < a) (hab : a ≤ b) (hb : b < cut + p)
    (he : j3 e (R ∩ wM phi ⁻¹'
      AddCircle.nV p a b))
    (cW : frontier (R ∩ wM phi ⁻¹'
        AddCircle.nV p a b) =
      ((R ∩ wM phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM phi ⁻¹' {(a : C0)}) ∪
          (R ∩ wM phi ⁻¹' {(b : C0)})))
    (hD : IsClosed D) (hDR : D ⊆ interior R)
    (nT : ∀ x ∉ D, q5 psi x = q5 phi x)
    (kO : ∀ x ∈ D, wM psi x ≠ (a : C0) ∧
      wM psi x ≠ (b : C0)) :
    j3 e (R ∩ wM psi ⁻¹' AddCircle.nV p a b) ∧
      frontier (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
        ((R ∩ wM psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
          ((R ∩ wM psi ⁻¹' {(a : C0)}) ∪
            (R ∩ wM psi ⁻¹' {(b : C0)})) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let q (f : C(H0, H0)) : C(R, C0) :=
    (wM f).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hset (f : C(H0, H0)) (A : Set C0) :
      Subtype.val '' ((q f) ⁻¹' A) = R ∩ wM f ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx⟩, hy, rfl⟩
  have aQt (f : C(H0, H0)) :
      Subtype.val '' ((q f) ⁻¹' frontier (AddCircle.nV p a b)) =
        (R ∩ wM f ⁻¹' {(a : C0)}) ∪
          (R ∩ wM f ⁻¹' {(b : C0)}) := by
    rw [AddCircle.d0i p ha hab hb]
    rw [show ({(a : C0), (b : C0)} : Set C0) = {(a : C0)} ∪ {(b : C0)} by
      ext; simp [or_comm], preimage_union, image_union, hset, hset]
  have he' : j3 e (Subtype.val '' ((q phi) ⁻¹' AddCircle.nV p a b)) := by
    rw [hset]; exact he
  have hf' : frontier (Subtype.val '' ((q phi) ⁻¹' AddCircle.nV p a b)) =
      (Subtype.val '' ((q phi) ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        Subtype.val '' ((q phi) ⁻¹' frontier (AddCircle.nV p a b)) := by
    rw [aQt, hset]; exact cW
  obtain ⟨hPL, hf⟩ := acr.m8O
    hR (q phi) (q psi) (AddCircle.br5 p a b).isClosed
    he' hf' hD hDR
    (by
      intro x hx
      change wM psi x = wM phi x
      rw [bnI, bnI, nT x hx])
    (by
      intro x hx
      rw [AddCircle.d0i p ha hab hb]
      exact fun h => h.elim (kO x hx).1 (kO x hx).2)
  rw [hset] at hPL
  rw [aQt, hset] at hf
  exact ⟨hPL, hf⟩
theorem ab8q
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    (phi psi : C(H0, H0)) {R D : Set X0} (hR : IsCompact R)
    {cut a b : ℝ} (ha : cut < a) (hab : a < b) (hb : b < cut + p)
    (aJO : ∀ side : Bool,
      let N := R ∩ wM phi ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      j3 e N ∧ frontier N = (N ∩ frontier R) ∪
        ((R ∩ wM phi ⁻¹' {(a : C0)}) ∪
          (R ∩ wM phi ⁻¹' {(b : C0)})))
    (hD : IsClosed D) (hDR : D ⊆ interior R)
    (nT : ∀ x ∉ D, q5 psi x = q5 phi x)
    (kO : ∀ x ∈ D, wM psi x ≠ (a : C0) ∧
      wM psi x ≠ (b : C0)) :
    ∀ side : Bool,
      let N := R ∩ wM psi ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      j3 e N ∧ frontier N = (N ∩ frontier R) ∪
        ((R ∩ wM psi ⁻¹' {(a : C0)}) ∪
          (R ∩ wM psi ⁻¹' {(b : C0)})) := by
  intro side
  cases side
  · exact rti phi psi hR
      ha hab.le hb (aJO false).1 (aJO false).2 hD hDR nT kO
  · have hf : frontier (R ∩ wM phi ⁻¹'
        AddCircle.nV p b (a + p)) =
        ((R ∩ wM phi ⁻¹' AddCircle.nV p b (a + p)) ∩
          frontier R) ∪ ((R ∩ wM phi ⁻¹' {(b : C0)}) ∪
            (R ∩ wM phi ⁻¹' {((a + p : ℝ) : C0)})) := by
      rw [AddCircle.coe_add_period, union_comm (R ∩ wM phi ⁻¹' {(b : C0)})]
      exact (aJO true).2
    obtain ⟨hPL, cW⟩ := rti
      phi psi hR (cut := (a + b) / 2) (by linarith : (a + b) / 2 < b)
      (by linarith : b ≤ a + p) (by linarith : a + p < (a + b) / 2 + p)
      (aJO true).1 hf hD hDR nT (by
        intro x hx
        rw [AddCircle.coe_add_period]
        exact ⟨(kO x hx).2, (kO x hx).1⟩)
    rw [AddCircle.coe_add_period,
      union_comm (R ∩ wM psi ⁻¹' {(b : C0)})] at cW
    exact ⟨hPL, cW⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "V2" => (Fin 2 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => (Set.ofPred (fun z : Disk => (z : V2) ∈ sphere (0 : V2) 1))
local notation "Q0" => afz.trans ahg
theorem ab39
    {ι κ η : Type*} [Fintype η]
    {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (heR : j3 e R)
    (j : η → V2 → X0) (hj : ∀ i, e5 e (j i) Disk)
    (hji : ∀ i, Topology.IsEmbedding (fun z : Disk => j i z))
    (hjR : ∀ i, MapsTo (j i) Disk R)
    (lW : ∀ i, ∀ z : Disk, (z : V2) ∈ sphere (0 : V2) 1 ↔ j i z ∈ frontier R)
    (hdis : Pairwise (fun i k => Disjoint (j i '' Disk) (j k '' Disk)))
    {cut alpha beta aZj a b : ℝ}
    (aal : cut < alpha) (hab : alpha < beta) (aam : beta < cut + p)
    (ha : aZj < a) (horder : a < b) (hb : b < aZj + p)
    (fO : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (theta : η → C0) (apq : ∀ i, ∀ z : Disk, aau phi (j i z) = theta i)
    (i0G : ∀ i, ∀ z ∈ sphere (0 : V2) 1,
      rG phi (j i z) ∈ ({(alpha : C0), (beta : C0)} : Set C0) ∨
      wM phi (j i z) ∈ ({(a : C0), (b : C0)} : Set C0))
    (hinj : ∀ i, InjOn (fun z => q5 phi (j i z)) (sphere (0 : V2) 1)) :
    ∃ (v w : η → V2 → ℝ) (q : η → V2 → X0)
      (E : η → Disk ≃ₜ (Icc alpha beta ×ˢ Icc a b)) (psi : C(H0, H0)),
      (∀ i, fF (v i) Disk) ∧
      (∀ i, fF (w i) Disk) ∧
      (∀ i, (E i).f8) ∧
      (∀ i, ∀ z : Disk, (E i z : ℝ × ℝ) = (v i z, w i z)) ∧
      (∀ i, ∀ z ∈ Disk, v i z ∈ Icc alpha beta ∧ w i z ∈ Icc a b) ∧
      (∀ i, e5 d (q i) Disk) ∧
      (∀ i, ∀ z ∈ Disk, Q0 (q i z) = ((theta i, (w i z : C0)), (v i z : C0))) ∧
      (∀ i, InjOn (q i) Disk) ∧
      (∀ i, EqOn (q i) (fun z => q5 phi (j i z)) (sphere (0 : V2) 1)) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      aau psi = aau phi ∧
      (∀ i, ∀ z : Disk, q5 psi (j i z) = q i z) ∧
      (R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta) ∧
      (R ⊆ wM psi ⁻¹' AddCircle.nV p a b) ∧
      ∃ G : (q5 phi).HomotopyRel
          (q5 psi) (interior R)ᶜ,
        (∀ t x, (Q0 (G (t, x))).1.1 = aau phi x) ∧
        ∀ t x, x ∈ R → (Q0 (G (t, x))).2 ∈ AddCircle.nV p alpha beta ∧
          (Q0 (G (t, x))).1.2 ∈ AddCircle.nV p a b := by
  classical
  have hex (i : η) := ab4a
    hd jw (j i) (hj i) aal hab aam ha horder hb
      (fun z hz => fO (hjR i hz)) (fun z hz => kJ (hjR i hz))
      (theta i) (fun z hz => apq i ⟨z, hz⟩) (i0G i) (hinj i)
  choose v w q E hv hw hE aZA hq aae hqi fq qD hqD H hH using hex
  have hrange (i : η) (z : V2) (hz : z ∈ Disk) :
      v i z ∈ Icc alpha beta ∧ w i z ∈ Icc a b := by
    have h := (E i ⟨z, hz⟩).property
    rwa [aZA] at h
  have zW (i : η) (z : Disk) : (Q0 (qD i z)).1.1 =
      (Q0 (q5 phi (j i z))).1.1 := by
    rw [hqD, aae i z z.property]
    exact (apq i z).symm
  have ab4b (i : η) (z : Disk) : (Q0 (qD i z)).2 ∈ AddCircle.nV p alpha beta := by
    rw [hqD, aae i z z.property]
    exact ⟨v i z, (hrange i z z.property).1, rfl⟩
  have ab4c (i : η) (z : Disk) : (Q0 (qD i z)).1.2 ∈ AddCircle.nV p a b := by
    rw [hqD, aae i z z.property]
    exact ⟨w i z, (hrange i z z.property).2, rfl⟩
  obtain ⟨psi, aad, aXE, auY, aap, hbase, c7p, ab4d, G, i0q, dKj⟩ :=
    ab4e hd jw F heR
      j hj hji hjR lW hdis q hq qD (fun i z => (hqD i z).symm) zW H
      aal hab.le aam ha horder.le hb kJ ab4c fO ab4b
  exact ⟨v, w, q, E, psi, hv, hw, hE, aZA, hrange, hq, aae, hqi, fq, aad, aXE, auY,
    aap, fun i z => (hbase i z).trans (hqD i z), c7p, ab4d, G, i0q, dKj⟩
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab2P
    {E ι : Type*} [Qb E]
    {e : ι → Qa X0 V3}
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    (K : Bool → Set E) (hK : ∀ s, IsCompact (K s))
    {rho : ℝ} (jD : 0 < rho) (c : Bool → E × ℝ → X0)
    (hi : ∀ s, IsEmbedding (fun z : K s ×ˢ Icc (-rho) rho => c s z))
    (hopen : ∀ s eps, 0 < eps → eps ≤ rho → IsOpen (c s '' (K s ×ˢ Ioo (-eps) eps)))
    (H : ∀ s, K s ≃ₜ
      (rG phi ⁻¹' {if s then (b : C0) else (a : C0)} : Set X0))
    (hzero : ∀ s (x : K s), c s (x, 0) = (H s x : X0))
    (g : ∀ s, C(K s, C0 × C0)) (hg : ∀ s, IsCoveringMap (g s))
    (ad7 : ∀ s (x : K s) t, t ∈ Icc (-rho) rho →
      Q0 (q5 phi (c s (x, t))) =
        (g s x, (if s then (b : C0) else (a : C0)) +
          (((if s then -1 else 1) * t : ℝ) : C0))) :
    ∀ side : Bool, IsCoveringMap (cxn phi
      (frontier (rG phi ⁻¹' AddCircle.nV p
        (if side then b else a) (if side then a + p else b)))) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  have hcomp := ejM p (rG phi) ha hab hb cW
  have kpM (side : Bool) : frontier (rG phi ⁻¹'
      AddCircle.nV p (if side then b else a) (if side then a + p else b)) =
      rG phi ⁻¹' {(a : C0), (b : C0)} := by
    cases side
    · exact cW
    · simpa only [↓reduceIte, hcomp] using he.compl_interior.2.trans cW
  obtain ⟨r, hr, _, aMH⟩ := rqE
    phi F ha hab hb K hK jD c hi hopen H hzero g hg ad7 kpM
  intro side
  obtain ⟨collar, cover, hB, _, _, hiB, _, bx7, _, hcover, hvalue⟩ := aMH side
  exact ab2Q phi hB hr.le
    collar hiB bx7 cover hcover (fun x => hvalue x 0 ⟨by linarith, hr.le⟩)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab2V
    {E ι κ : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {η : Bool → Type*} [∀ s, Finite (η s)]
    {e : ι → Qa X0 V3} {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (J : Bool → SimplicialComplex ℝ E) (hJ : ∀ s, (J s).faces.Finite)
    {r : ℝ} (hr : 0 < r) (c : Bool → E × ℝ → X0)
    (hc : ∀ s, e5 e (c s) ((J s).space ×ˢ Icc (-r) r))
    (hi : ∀ s, Topology.IsEmbedding (fun z : (J s).space ×ˢ Icc (-r) r => c s z))
    (hopen : ∀ s, ∀ eps : ℝ, 0 < eps → eps ≤ r →
      IsOpen (c s '' ((J s).space ×ˢ Ioo (-eps) eps)))
    (hdis : Disjoint (c false '' ((J false).space ×ˢ Icc (-r) r))
      (c true '' ((J true).space ×ˢ Icc (-r) r)))
    (theta : Bool → C0) (sigma : Bool → ℝ) (oO : ∀ s, sigma s ≠ 0)
    (H : ∀ s, (J s).space ≃ₜ (rG phi ⁻¹' {theta s} : Set X0))
    (hzero : ∀ s, ∀ x : (J s).space, c s (x, 0) = H s x)
    (hinj : ∀ s, ∀ x : rG phi ⁻¹' {theta s},
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C((rG phi ⁻¹' {theta s} : Set X0), X0)) x))
    (ad7 : ∀ s, ∀ x : (J s).space, ∀ t ∈ Icc (-r) r,
      Q0 (q5 phi (c s (x, t))) =
        ((Q0 (q5 phi (c s (x, 0)))).1,
          theta s + ((sigma s * t : ℝ) : C0)))
    (K : ∀ s, η s → SimplicialComplex ℝ E)
    (hcover : ∀ s, (⋃ i, (K s i).space) = (J s).space)
    (hK : ∀ s i, (K s i).faces.Finite)
    (hdisjoint : ∀ s, Pairwise fun i j => Disjoint (K s i).space (K s j).space)
    (u : ∀ s, η s → ℝ × ℝ → E)
    (hu : ∀ s i, fF (u s i) (Icc 0 p ×ˢ Icc 0 p))
    (himage : ∀ s i, u s i '' (Icc 0 p ×ˢ Icc 0 p) = (K s i).space)
    (abD : ∀ s i (z w : aqa.Square p),
      u s i (z.1, z.2) = u s i (w.1, w.2) ↔
        aqa.projection p z = aqa.projection p w) :
    ∃ (g : ∀ s, C((J s).space, C0 × C0)) (psi : C(H0, H0)) (A : Set X0),
      (∀ s, IsCoveringMap (g s)) ∧ IsCompact A ∧
      A ⊆ (c false '' ((J false).space ×ˢ Ioo (-(r / 2)) (r / 2))) ∪
        (c true '' ((J true).space ×ˢ Ioo (-(r / 2)) (r / 2))) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      (∀ x ∉ A, q5 psi x = q5 phi x) ∧
      (∀ s, ∀ x : (J s).space, ∀ t ∈ Icc (-(r / 4)) (r / 4),
        Q0 (q5 psi (c s (x, t))) =
          (g s x, theta s + ((sigma s * t : ℝ) : C0))) ∧
      ∀ s, IsLocalHomeomorphOn (q5 psi)
        (c s '' ((J s).space ×ˢ Ioo (-(r / 4)) (r / 4))) := by
  classical
  choose h hval u7 using fun s i => ab2W
    hd (K s i) (hK s i) (u s i) (hu s i) (himage s i) (abD s i)
  have hf (s : Bool) := abZ2 phi F
    (J s) hr (c s) (hc s) (theta s) (H s) (hzero s) (hinj s)
  have hex (s : Bool) := dKg.ab2X
    (J s) (K s) (hcover s) (hK s) (hdisjoint s) (hJ s) hd (theta s)
    (e4V phi (J s) hr (c s) (hc s)) (hf s) (h s)
    (fun i => u7 s i (theta s))
  choose M g hdet hg oA HG abw using hex
  obtain ⟨psi, A, hA, bj6, aad, aXE, auY, hnormal, nT, kL, hlocal⟩ :=
    jw.abZ8 hd F J hJ hr c hc hi hopen hdis
      theta sigma oO ad7 g hg (fun s => (HG s).some) abw
  exact ⟨g, psi, A, hg, hA, bj6, aad, aXE, auY, hnormal, nT, kL, hlocal⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abUC
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d) (he : j3 e R)
    (f : C(R, R)) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (abC : ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
      ∀ (K : SimplicialComplex ℝ V3), K.faces.Finite → ∀ q : V3 → R,
        e5 d (fun z => (q z : X)) K.space →
        MapsTo (fun z => (q z : X)) K.space (wQ (ContinuousMap.id H) uv.1 uv.2) →
        e5 e (fun z => (f (q z) : X)) K.space) :
    aa8 d e f := by
  classical
  have bnf : (a : C) ≠ (b : C) := by
    intro h
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico 0 (0 + p) from ⟨ha.le, by simpa using hab.trans hb⟩)
      (show b ∈ Ico 0 (0 + p) from ⟨(ha.trans hab).le, by simpa using hb⟩)).mp h
    exact hab.ne heq
  apply gXQ (E := V3) d e hd.domain he f
  intro x
  let phase : C(R, C) := (aZi (ContinuousMap.id H)).comp
    ⟨aoO (Fin 1) (Fin 2) L,
      (aoO (Fin 1) (Fin 2) L).continuous⟩
  have ewX : ∃ c v : ℝ, phase x ≠ (c : C) ∧
      ((c = a ∧ v = b) ∨ (c = b ∧ v = a + p)) := by
    by_cases hx : phase x = (a : C)
    · exact ⟨b, a + p, by rw [hx]; exact bnf, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨a, b, hx, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨c, v, hxc, hcv⟩ := ewX
  obtain ⟨K, q, z, hK, hq, hiq, hqz, hrange, akv, ajN⟩ :=
    abWR hd x c hxc
  obtain ⟨J, hJ, aiE, hcover⟩ :=
    abWS hd c v K hK q akv ajN
  let : Finite J := hJ.to_subtype
  have roE (N : J) : N.val.faces.Finite ∧ N.val.space ⊆ K.space ∧
      (MapsTo (fun u => (q u : X)) N.val.space (wQ (ContinuousMap.id H) a b) ∨
        MapsTo (fun u => (q u : X)) N.val.space (wQ (ContinuousMap.id H) b (a + p))) := by
    obtain ⟨hN, hNK, hcase⟩ := aiE N N.property
    refine ⟨hN, hNK, ?_⟩
    rcases hcv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcase
    · rcases hcase with h | h
      · exact Or.inr h
      · exact Or.inl (by simpa only [kph] using h)
  have hPL (N : J) : e5 e (fun u => (f (q u) : X)) N.val.space := by
    obtain ⟨hN, hNK, hcase⟩ := roE N
    have hqN := akv.restrict_finite N hN hNK
    rcases hcase with h | h
    · exact abC (a, b) (Or.inl rfl) N hN q hqN h
    · exact abC (b, a + p) (Or.inr rfl) N hN q hqN h
  have asK : K.space ⊆ ⋃ N : J, N.val.space := by
    intro u hu
    obtain ⟨N, hNJ, huN⟩ := mem_iUnion₂.mp (hcover hu)
    exact mem_iUnion.mpr ⟨⟨N, hNJ⟩, huN⟩
  have hfq : ContinuousOn (fun u => (f (q u) : X)) K.space :=
    continuous_subtype_val.comp_continuousOn (f.continuous.comp_continuousOn hq)
  exact ⟨K, q, z, hK, hq, hiq, hqz, hrange, akv,
    dJD he.cover he.compatible K hK
      (fun N : J => N.val) (fun N => (roE N).1) hfq hPL asK⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "T" => (Fin 2 → AddCircle (4 * (128 : ℝ)))
theorem abW2 (f : C(H, H))
    (hfix : ∀ x ∈ B, f x = x) :
    ∃ n : Fin 2 → ℤ, Nonempty ((f.comp
      ⟨c5W n, (c5W n).continuous⟩).HomotopyRel
        (ContinuousMap.id H) B) := by
  let E := ejs
  let f' : C(unitInterval × T, unitInterval × T) :=
    (⟨E, E.continuous⟩ : C(H, unitInterval × T)).comp
      (f.comp ⟨E.symm, E.symm.continuous⟩)
  have fq (z : unitInterval × T) (hz : z.1 = 0 ∨ z.1 = 1) : f' z = z := by
    have hb : E.symm z ∈ B := (roy _).mpr (by
      change (E (E.symm z)).1 = 0 ∨ (E (E.symm z)).1 = 1
      rwa [E.apply_symm_apply])
    change E (f (E.symm z)) = z
    rw [hfix _ hb, E.apply_symm_apply]
  obtain ⟨n, ⟨G⟩⟩ := abW3 f'
    (fun z => fq (0, z) (Or.inl rfl))
    (fun z => fq (1, z) (Or.inr rfl))
  refine ⟨n, ⟨{
    toFun := fun z => E.symm (G (z.1, E z.2))
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · intro x
    rw [G.apply_zero]
    change E.symm (E (f (E.symm (eEv n (E x))))) = f (c5W n x)
    rw [E.symm_apply_apply]
    rfl
  · intro x
    rw [G.apply_one]
    exact E.symm_apply_apply x
  · intro t x hx
    change E.symm (G (t, E x)) = f (c5W n x)
    rw [G.eq_fst t ((roy x).mp hx)]
    change E.symm (E (f (E.symm (eEv n (E x))))) = f (c5W n x)
    rw [E.symm_apply_apply]
    rfl
theorem abUD
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (g : H ≃ₜ H)
    (hg : aa8 d e ⟨bjS (Fin 1) (Fin 2) L g,
      (bjS (Fin 1) (Fin 2) L g).continuous⟩)
    (hfix : ∀ x ∈ B, g x = x)
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ h : H ≃ₜ H,
      bbz e d (bjS (Fin 1) (Fin 2) L h) ∧
      Nonempty (phi.HomotopyRel ⟨h, h.continuous⟩ B) ∧
      Nonempty ((ContinuousMap.id H).HomotopyRel ⟨h, h.continuous⟩ B) := by
  obtain ⟨n, ⟨G⟩⟩ := abW2 ⟨g, g.continuous⟩ hfix
  let k : H ≃ₜ H := (c5W n).trans g
  let K := bjS (Fin 1) (Fin 2) L k
  have hK : aa8 d e ⟨K, K.continuous⟩ := by
    have hcomp := hg.comp (abW4 hd n)
    have heq : (⟨bjS (Fin 1) (Fin 2) L g,
        (bjS (Fin 1) (Fin 2) L g).continuous⟩ : C(R, R)).comp
        (acD (Fin 1) (Fin 2) L
          ⟨c5W n, (c5W n).continuous⟩) = ⟨K, K.continuous⟩ := by
      apply ContinuousMap.ext
      intro x
      change (aoO (Fin 1) (Fin 2) L).symm
        (g ((aoO (Fin 1) (Fin 2) L)
          ((aoO (Fin 1) (Fin 2) L).symm _))) = _
      rw [Homeomorph.apply_symm_apply]
      rfl
    simpa only [heq, preimage_univ, inter_univ, aa8] using hcomp
  let G' : (ContinuousMap.id H).HomotopyRel ⟨k.symm, k.symm.continuous⟩ B := {
    toFun := fun z => k.symm (G z)
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro x
      rw [G.apply_zero]
      exact k.symm_apply_apply x
    map_one_left := by intro x; rw [G.apply_one]; rfl
    prop' := by
      intro t x hx
      change k.symm (G (t, x)) = x
      rw [G.eq_fst t hx]
      exact k.symm_apply_apply x }
  refine ⟨k.symm, ?_, ⟨F.symm.trans G'⟩, ⟨G'⟩⟩
  change bbz e d K.symm
  exact hK.m8F.m8G
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry amA
namespace PoincareMT.aY.acr
open dO.Annuli
open Classical in
theorem abZg
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsPathConnected K.space) (hLK : L ≤ K)
    (gamma : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ L.space) (kN : gamma.f8)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ L.faces then 1 else 2)
    (b : L.space)
    (dhW : Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (SimplicialComplex.zV hLK)) b))
    (hlocal : ∀ x : L.space,
      ∃ c : Qa (L.space × Ico (0 : ℝ) 1) K.space,
        aeM x ∈ c.source ∧ ∀ a, aeM a ∈ c.source →
          c (aeM a) = Set.inclusion (SimplicialComplex.zV hLK) a) :
    K.aiu = 1 := by
  have hinc := cVz L (hK.subset hLK) gamma kN
  obtain ⟨J, hJ, hJs, eg5, q7⟩ := kjZ
    K L hK hLK hinc.2.2.1.nonempty hinc.1
  have hpJ := iTK K L J q7 hpure hinc.2.1 hinc.2.2.1.nonempty
  have heJ := mVQ K L J q7 fq hinc.2.2.2.1
  have hlJ := kj0 K L J q7 hpure hLK
    hinc.2.1 hinc.2.2.1 abz
  have hcap := rpe K L hK hLK hconn
    gamma kN b dhW hlocal
  let : SimplyConnectedSpace J.space := hJs.symm ▸ hcap
  have htwo := rps J hJ hpJ heJ hlJ
  rw [hinc.2.2.2.2, sub_zero] at eg5
  omega
open Classical in
theorem abZh
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsPathConnected K.space) (hLK : L ≤ K)
    (gamma : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ L.space) (kN : gamma.f8)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ L.faces then 1 else 2)
    (b : L.space)
    (dhW : Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (SimplicialComplex.zV hLK)) b))
    (hlocal : ∀ x : L.space,
      ∃ c : Qa (L.space × Ico (0 : ℝ) 1) K.space,
        aeM x ∈ c.source ∧ ∀ a, aeM a ∈ c.source →
          c (aeM a) = Set.inclusion (SimplicialComplex.zV hLK) a) :
    c8 (ℝ × ℝ) K.space L.space := by
  exact iTG K L hK hpure abz hconn.isConnected
    (abZg K L hK hpure abz hconn hLK
      gamma kN fq b dhW hlocal) hLK gamma kN fq
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry amA wZ
namespace PoincareMT.aY.acr
open dO.Annuli
open Classical in
theorem abZi
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsPathConnected K.space)
    (L : Bool → SimplicialComplex ℝ E) (hLK : ∀ side, L side ≤ K)
    (gamma : ∀ side, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (L side).space)
    (kN : ∀ side, (gamma side).f8)
    (hdis : Disjoint (L false).space (L true).space)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ side, s ∈ (L side).faces then 1 else 2)
    (b : (L false).space)
    (dhW : Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (SimplicialComplex.zV (hLK false))) b))
    (hlocal : ∀ x : (L false).space,
      ∃ c : Qa ((L false).space × Ico (0 : ℝ) 1) K.space,
        aeM x ∈ c.source ∧ ∀ a, aeM a ∈ c.source →
          c (aeM a) = Set.inclusion (SimplicialComplex.zV (hLK false)) a) :
    K.aiu = 0 := by
  have hinc (side : Bool) := cVz (L side) (hK.subset (hLK side))
    (gamma side) (kN side)
  have hbd (s : Finset E) (hs : s ∈ K.faces) (hsc : s.card = 2) :
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ (L false).faces ∨ s ∈ (L true).faces then 1 else 2 := by
    simpa only [Bool.exists_bool] using fq s hs hsc
  obtain ⟨J, hJ, hJs, eg5, q7⟩ := kjZ
    K (L false) hK (hLK false) (hinc false).2.2.1.nonempty (hinc false).1
  have hpJ := iTK K (L false) J q7 hpure
    (hinc false).2.1 (hinc false).2.2.1.nonempty
  have heJ := abZj K (L false) J q7
    (L true) hdis hbd (hinc false).2.2.2.1
  have hlJ := kj0 K (L false) J q7 hpure (hLK false)
    (hinc false).2.1 (hinc false).2.2.1 abz
  have abZk : ∃ e ∈ J.faces, e.card = 2 ∧
      {t : Finset (E × ℝ) | t ∈ J.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 1 := by
    obtain ⟨x, hx⟩ := (hinc true).2.2.1.nonempty
    obtain ⟨s, hs, _⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨e, he, hec, _⟩ := (hinc true).2.1 s hs
    let z : E → E × ℝ := fun x => (x, 0)
    refine ⟨e.image z, (q7 _).mpr (Or.inl ⟨e, hLK true he, rfl⟩), ?_, ?_⟩
    · rw [Finset.card_image_iff.mpr (fun _ _ _ _ h => congrArg Prod.fst h)]
      exact hec
    · have h := rpt K (L false) J q7
        (L true) hdis e hec (hbd e (hLK true he) hec)
      simpa only [he, if_true] using h
  have hcap := rpe K (L false) hK (hLK false)
    hconn (gamma false) (kN false) b dhW hlocal
  let : SimplyConnectedSpace J.space := hJs.symm ▸ hcap
  have hone := rpu J hJ hpJ heJ hlJ abZk
  rw [(hinc false).2.2.2.2, sub_zero] at eg5
  omega
open Classical in
theorem qVl
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsPathConnected K.space)
    (L : Bool → SimplicialComplex ℝ E) (hLK : ∀ side, L side ≤ K)
    (gamma : ∀ side, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (L side).space)
    (kN : ∀ side, (gamma side).f8)
    (hdis : Disjoint (L false).space (L true).space)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ side, s ∈ (L side).faces then 1 else 2)
    (b : (L false).space)
    (dhW : Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (SimplicialComplex.zV (hLK false))) b))
    (hlocal : ∀ x : (L false).space,
      ∃ c : Qa ((L false).space × Ico (0 : ℝ) 1) K.space,
        aeM x ∈ c.source ∧ ∀ a, aeM a ∈ c.source →
          c (aeM a) = Set.inclusion (SimplicialComplex.zV (hLK false)) a) :
    ∃ A : m9 8 1 ≃ₜ K.space, A.f8 ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = -1 ↔ (A p : E) ∈ (L false).space) ∧
      (∀ p : m9 8 1, depth 8 (p : ℝ × ℝ) = 1 ↔ (A p : E) ∈ (L true).space) := by
  exact mVA K hK hpure abz hconn.isConnected
    (abZi K hK hpure abz hconn L hLK
      gamma kN hdis fq b dhW hlocal) L hLK gamma kN hdis fq
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU.bbC
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ A} {j : A → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : wZ.m9 8 1} {W : Set s.Carrier} {ε : ℝ}
  (N : bbC step D.endpoint R wS a b W ε)
  (aq5 : D.K.space = wZ.m9 8 1)
include aq5
theorem rBM
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.source.space) (hvJ : v ∈ interior N.support.space)
    (alA : 0 < (N.coordinates v).1.1)
    (aom : (N.coordinates v).2 = 0) :
    v ∈ closure (N.arP.space ∩ {z | 0 < (N.coordinates z).2}) ∧
      v ∈ closure (N.arP.space ∩ {z | (N.coordinates z).2 < 0}) := by
  obtain ⟨H, a6S, bkv, _, aer, hflat⟩ :=
    N.rBN aq5 hW hv hvJ alA aom
  let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
  have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
  have a58 := N.arP.wY shift.toContinuousAffineMap
  let aDF := a58.afc shift.injective.injOn
  have bKh : aDF.space = shift '' N.arP.space :=
    a58.akX shift.injective.injOn
  let height : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp N.coordinates.toContinuousLinearMap
  have ju (z : V3) : height (shift z) = (N.coordinates z).2 := by
    change (N.coordinates (-v + z)).2 = (N.coordinates z).2
    rw [map_add, map_neg]
    change -(N.coordinates v).2 + (N.coordinates z).2 = (N.coordinates z).2
    rw [aom, neg_zero, zero_add]
  have ajv := eCH aDF height
    (N.coordinates.symm ((0, 0), 1))
    (by change (N.coordinates (N.coordinates.symm ((0, 0), 1))).2 = 1
        rw [N.coordinates.apply_symm_apply])
    H a6S bkv hflat (fun z hz ↦ by rw [bKh]; exact aer z hz)
  have pull (test : ℝ → Prop)
      (hcl : (0 : V3) ∈ closure (aDF.space ∩ {x | test (height x)})) :
      v ∈ closure (N.arP.space ∩ {x | test ((N.coordinates x).2)}) := by
    apply _root_.mem_closure_iff.mpr
    intro O hO hvO
    obtain ⟨z, hzO, hzK, hzt⟩ := _root_.mem_closure_iff.mp hcl (shift '' O)
      (shift.toHomeomorph.isOpenMap _ hO) ⟨v, hvO, hshift⟩
    obtain ⟨x, xQ, rfl⟩ := hzO
    have hxK : x ∈ N.arP.space :=
      shift.injective.mem_set_image.mp (bKh.subset hzK)
    have e2c : test ((N.coordinates x).2) := by
      rw [← ju x]
      exact hzt
    exact ⟨x, xQ, hxK, e2c⟩
  exact ⟨pull (fun x ↦ 0 < x) ajv.1, pull (fun x ↦ x < 0) ajv.2⟩
theorem acyg
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.arP.vertices)
    (hvJ : v ∈ interior N.support.space) (alA : 0 < (N.coordinates v).1.1)
    (aom : (N.coordinates v).2 = 0) :
    ((N.arP.link v).space ∩ {z | (N.coordinates z).2 = 0}).ncard = 2 ∧
      (∃ z ∈ (N.arP.link v).space, 0 < (N.coordinates z).2) ∧
      ∃ z ∈ (N.arP.link v).space, (N.coordinates z).2 < 0 := by
  have hvK : v ∈ N.arP.vertices := hv
  have hvP : v ∈ N.source.space :=
    N.bKl.subset (N.arP.vertices_subset_space hv)
  obtain ⟨H, a6S, bkv, aNc, aer, hflat⟩ :=
    N.rBN aq5 hW hvP hvJ alA aom
  let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
  have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
  have a58 := N.arP.wY shift.toContinuousAffineMap
  let aDF := a58.afc shift.injective.injOn
  have cIJ : aDF.faces.Finite := a58.apx shift.injective.injOn
    (N.ci7.subset N.bQ7)
  have bKh : aDF.space = shift '' N.arP.space :=
    a58.akX shift.injective.injOn
  have dt1 : (0 : V3) ∈ aDF.vertices := by
    rw [a58.aTS shift.injective.injOn]
    exact ⟨v, hvK, hshift⟩
  let height : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp N.coordinates.toContinuousLinearMap
  have ju (z : V3) : height (shift z) = (N.coordinates z).2 := by
    change (N.coordinates (-v + z)).2 = (N.coordinates z).2
    rw [map_add, map_neg]
    change -(N.coordinates v).2 + (N.coordinates z).2 = (N.coordinates z).2
    rw [aom, neg_zero, zero_add]
  have aqU (z : V3) (hz : z ∈ H.source) :
      (z ∈ aDF.space ↔ (H z).1.1 = 0) ∧ (height z = 0 ↔ (H z).2 = 0) := by
    refine ⟨?_, hflat z hz⟩
    rw [bKh]
    exact aer z hz
  have cEx := iQL aDF cIJ dt1
    height.toLinearMap H a6S bkv aNc
      (fun z hz ↦ and_congr (aqU z hz).1 (aqU z hz).2)
  have awY := eCH aDF height
    (N.coordinates.symm ((0, 0), 1))
    (by change (N.coordinates (N.coordinates.symm ((0, 0), 1))).2 = 1
        rw [N.coordinates.apply_symm_apply])
    H a6S bkv (fun z hz ↦ (aqU z hz).2) (fun z hz ↦ (aqU z hz).1)
  have ajv := aDF.f8f
    cIJ dt1 height.toLinearMap awY.1 awY.2
  have ace : (aDF.link 0).space = shift '' (N.arP.link v).space := by
    have h := a58.blI shift.injective.injOn hvK
    change (aDF.link (shift v)).space = shift '' (N.arP.link v).space at h
    simpa only [hshift] using h
  have aUI : shift '' ((N.arP.link v).space ∩
      {z | (N.coordinates z).2 = 0}) =
      (aDF.link 0).space ∩ {z | height z = 0} := by
    rw [ace]
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      exact ⟨mem_image_of_mem shift hz, (ju z).trans hz0⟩
    · rintro ⟨⟨z, hz, rfl⟩, hz0⟩
      exact ⟨z, ⟨hz, (ju z).symm.trans hz0⟩, rfl⟩
  change ((aDF.link 0).space ∩ {z | height z = 0}).ncard = 2 at cEx
  rw [← aUI, shift.injective.injOn.ncard_image] at cEx
  obtain ⟨⟨u, hu, hupos⟩, v', hv', ceM⟩ := ajv
  obtain ⟨u', hu', rfl⟩ := ace.subset hu
  obtain ⟨v'', hv'', rfl⟩ := ace.subset hv'
  exact ⟨cEx, ⟨u', hu', by
    calc
      0 < height (shift u') := hupos
      _ = (N.coordinates u').2 := ju u'⟩,
    v'', hv'', by
      calc
        (N.coordinates v'').2 = height (shift v'') := (ju v'').symm
        _ < 0 := ceM⟩
end Geometry.aaU.bbC
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qc U] [Qd ℝ U]
  [Qc V] [Qd ℝ V]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ V} {j : V → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
namespace dvF
variable (F : dvF D)
theorem acxw :
    Continuous (fun z : I × t.Carrier ↦ F.composite z.1 z.2) :=
  q0C F.motion F.continuous _
theorem acxx :
    Continuous (fun z : I × t.Carrier ↦ (F.composite z.1).symm z.2) :=
  aa2z F.motion F.b6b _
theorem acxy : ∀ x, F.composite 0 x = x :=
  q0E F.motion 0 F.zero _
theorem iTY (u : I) :
    (F.composite u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R := by
  have h (l : List (Fin F.size)) :
      (a7j F.motion l u) ⁻¹' (t.projection ⁻¹' R) =
        t.projection ⁻¹' R := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change (a7j F.motion l u) ⁻¹'
        ((F.motion a u) ⁻¹' (t.projection ⁻¹' R)) = _
      rw [F.region, ih]
  exact h _
theorem rBB (u : I) :
    (F.composite u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS := by
  have h (l : List (Fin F.size)) :
      (a7j F.motion l u) ⁻¹' (t.projection ⁻¹' wS) =
        t.projection ⁻¹' wS := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change (a7j F.motion l u) ⁻¹'
        ((F.motion a u) ⁻¹' (t.projection ⁻¹' wS)) = _
      rw [F.mark, ih]
  exact h _
theorem mV7 [FiniteDimensional ℝ V] :
    e5 t.charts (F.composite 1 ∘ D.endpoint) D.K.space ∧
      IsEmbedding (fun x : D.K.space => F.composite 1 (D.endpoint x)) ∧
      MapsTo (F.composite 1 ∘ D.endpoint) D.K.space (t.projection ⁻¹' R) ∧
      (∀ x ∈ D.K.space, F.composite 1 (D.endpoint x) ∈ frontier (t.projection ⁻¹' R) ↔
        x ∈ A₀.space) ∧
      MapsTo (F.composite 1 ∘ D.endpoint) A₀.space (t.projection ⁻¹' wS) := by
  have hPL (l : List (Fin F.size)) : e5 t.charts
      (a7j F.motion l 1 ∘ D.endpoint) D.K.space := by
    induction l with
    | nil => exact (D.states D.length).bnz
    | cons a l ih =>
      exact ih.cwp D.K D.a9B (F.motion a 1)
        t.cover (F.afd a 1)
  have cW : (F.composite 1) ⁻¹' frontier (t.projection ⁻¹' R) =
      frontier (t.projection ⁻¹' R) := by
    rw [(F.composite 1).preimage_frontier, F.iTY]
  refine ⟨hPL _, (F.composite 1).isEmbedding.comp (D.states D.length).embedding, ?_, ?_, ?_⟩
  · intro x hx
    change D.endpoint x ∈ (F.composite 1) ⁻¹' (t.projection ⁻¹' R)
    rw [F.iTY]
    exact (D.states D.length).region hx
  · intro x hx
    exact (Set.ext_iff.mp cW (D.endpoint x)).trans ((D.states D.length).proper x hx)
  · intro x hx
    change D.endpoint x ∈ (F.composite 1) ⁻¹' (t.projection ⁻¹' wS)
    rw [F.rBB]
    exact (D.states D.length).mark hx
end dvF
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU.cjy
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ A} {j : A → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : D.K.space} {W : Set s.Carrier} {ε : ℝ}
  (N : cjy step D.K D.endpoint R a b W ε)
theorem mWj
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.fixed.space) (hvJ : v ∈ interior N.support.space)
    (hzero : (N.coordinates v).2 = 0) :
    ∃ x y : D.K.space, x ≠ y ∧
      D.endpoint x ∈ N.window.left.source ∧
      D.endpoint y ∈ N.window.right.source ∧
      D.projected x = N.chart.symm v ∧ D.projected y = N.chart.symm v ∧
      N.chart.symm v ∈ N.chart.source ∧ N.chart.symm v ∉ D.cw7 := by
  have hvP : v ∈ N.source.space := (N.bU8.subset hv).1
  have hv0 : v ≠ 0 := by
    intro heq
    exact (N.bU8.subset hv).2 (heq.symm ▸ mem_ball_self N.radius_pos)
  let z := N.chart.symm v
  have hzQ : z ∈ N.chart.source := N.chart.map_target
    (N.aTZ (interior_subset hvJ))
  have hQz : N.chart z = v := N.chart.right_inv
    (N.aTZ (interior_subset hvJ))
  obtain ⟨⟨xr, ⟨⟨ur, hur, hru⟩, hxr⟩, hrv⟩, _⟩ := N.ayU.subset hvP
  have hyr : (step.projection ∘ step.inclusion) xr = z := by
    have hxQ : N.window.right xr ∈ N.chart.source := hxr.2
    rw [congrFun N.window.arF xr] at hxQ
    apply N.chart.injOn hxQ hzQ
    change N.chart (N.window.right xr) = v at hrv
    rw [congrFun N.window.arF xr] at hrv
    exact hrv.trans hQz.symm
  have hl : z ∈ (step.projection ∘ step.inclusion) ''
      (D.endpoint '' D.K.space ∩ N.window.left.source) :=
    (N.eih z hzQ).mpr (by rw [hQz]; exact hzero)
  obtain ⟨xl, ⟨⟨ul, hul, hlu⟩, hxl⟩, hly⟩ := hl
  let x : D.K.space := ⟨ul, hul⟩
  let y : D.K.space := ⟨ur, hur⟩
  have hne : x ≠ y := by
    intro heq
    exact N.window.disjoint.ne_of_mem hxl hxr.1
      (hlu.symm.trans ((congrArg D.endpoint (congrArg Subtype.val heq)).trans hru))
  have hxz : D.projected x = z :=
    (congrArg (step.projection ∘ step.inclusion) hlu).trans hly
  have hyz : D.projected y = z :=
    (congrArg (step.projection ∘ step.inclusion) hru).trans hyr
  refine ⟨x, y, hne, hlu.symm ▸ hxl, hru.symm ▸ hxr.1, hxz, hyz, hzQ, ?_⟩
  intro he
  have hzE : z ∈ ((fun z : A × A => D.projected z.1) '' D.bnM) := by
    refine ⟨((x : A), (y : A)), ?_, hxz⟩
    exact (D.ksE x.property y.property
      (fun heq => hne (Subtype.ext heq)) (hxz.trans hyz.symm)).mpr (hxz.symm ▸ he)
  have hcenter : z = D.projected a := hW ⟨(N.bc4 hzQ).1, hzE⟩
  exact hv0 (hQz.symm.trans ((congrArg N.chart hcenter).trans N.centered))
theorem mWg
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.fixed.space) (hvJ : v ∈ interior N.support.space)
    (hzero : (N.coordinates v).2 = 0) :
    ∃ (x y : D.K.space) (left right : Qa t.Carrier s.Carrier)
      (T : Qa s.Carrier V3) (coord : V3 ≃L[ℝ] C3),
      D.endpoint x ∈ N.window.left.source ∧ D.endpoint y ∈ N.window.right.source ∧
      D.endpoint x ∈ left.source ∧ D.endpoint y ∈ right.source ∧
      D.projected x = N.chart.symm v ∧ D.projected y = N.chart.symm v ∧
      (left : t.Carrier → s.Carrier) = step.projection ∘ step.inclusion ∧
      (right : t.Carrier → s.Carrier) = step.projection ∘ step.inclusion ∧
      N.chart.symm v ∈ T.source ∧ T (N.chart.symm v) = 0 ∧
      (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
      (∀ z ∈ T.source, z ∈ (step.projection ∘ step.inclusion) ''
        (D.endpoint '' D.K.space ∩ left.source) ↔ (coord (T z)).2 = 0) ∧
      ∀ z ∈ T.source, z ∈ (step.projection ∘ step.inclusion) ''
        (D.endpoint '' D.K.space ∩ right.source) ↔ (coord (T z)).1.1 = 0 := by
  obtain ⟨x, y, hne, hxl, hyr, hxz, hyz, hzQ, hex⟩ :=
    N.mWj hW hv hvJ hzero
  obtain ⟨w, T, horder, hzT, _, aGz, aw1, _, _, hTl, hTr⟩ :=
    D.gVd x.property y.property
      (fun he ↦ hne (Subtype.ext he)) (hxz.trans hyz.symm) (hxz.symm ▸ hex)
      N.chart.source N.chart.open_source (hxz.symm ▸ hzQ)
  have fvY : N.chart.symm v ∈ T.source := hxz ▸ hzT
  have fvZ : T (N.chart.symm v) = 0 := by simpa only [hxz] using aGz
  rcases horder with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨x, y, w.left, w.right, T, cVP.symm,
      hxl, hyr, hx, hy, hxz, hyz, w.aU2, w.arF, fvY, fvZ, aw1,
      hTl, hTr⟩
  · let perm : C3 ≃ₗ[ℝ] C3 :=
      { toFun := fun z ↦ ((z.2, z.1.2), z.1.1)
        invFun := fun z ↦ ((z.2, z.1.2), z.1.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact ⟨x, y, w.right, w.left, T,
      cVP.symm.trans perm.toContinuousLinearEquiv,
      hxl, hyr, hx, hy, hxz, hyz, w.arF, w.aU2, fvY, fvZ, aw1,
      hTr, hTl⟩
end Geometry.aaU.cjy
end
section
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
theorem acrU
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (Source N L : SimplicialComplex ℝ V2)
    (axH : Source.faces.Finite) (hN : N.faces.Finite) (hLN : L ≤ N)
    (hNs : N.space = Ann)
    {f g : V2 → X} (hf : e5 e f Source.space)
    (hfi : InjOn f Source.space) (hg : e5 e g N.space)
    (hgi : InjOn g N.space)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (lW : ∀ x ∈ Source.space, x ∉ interior Source.space → f x ∈ frontier R)
    (kZ : ∀ x ∈ N.space, g x ∈ frontier R ↔ x ∈ frontier Ann)
    {c : ℝ} (hc : 0 ≤ c)
    (hLs : L.space = N.space ∩ {x | bVk x ≤ c})
    (aeu : Disjoint (f '' Source.space) (g '' (N.vertices ∩ L.space)))
    (ac6 : ∀ p ∈ N.vertices, ∃ B : Qa X V3,
      MapsTo g (N.jZ p).space B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      (N.jZ p).n9 (B ∘ g))
    (aaD : ∀ s ∈ N.faces, s ∉ L.faces →
      ∃ (B : Qa X V3) (A : V2 →ᴬ[ℝ] V3),
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        Disjoint B.source (frontier R) ∧ MapsTo g (convexHull ℝ (s : Set V2)) B.source ∧
        EqOn (B ∘ g) A (convexHull ℝ (s : Set V2)))
    (j8 : ∀ a ∈ N.faces, a.card = 2 →
      convexHull ℝ (a : Set V2) ⊆ {x | x ∈ N.space ∧ bVk x = c} →
      (f '' Source.space ∩ (g '' convexHull ℝ (a : Set V2))).Finite ∧
        apP e (f '' Source.space) N g a)
    (fq : ∀ x ∈ N.space \ interior N.space, g x ∈ f '' Source.space →
      ∃ C : aes e (f '' Source.space) (g '' N.space) (g x) true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2)
    (ad6 : ∀ x ∈ L.space, x ∈ interior N.space → g x ∈ f '' Source.space →
      Nonempty (aes e (f '' Source.space) (g '' N.space) (g x) false)) :
    ∃ (F : X ≃ₜ X) (W : Set X),
      IsOpen W ∧ EqOn F id W ∧ g '' L.space ⊆ W ∧ EqOn F id (frontier R) ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      e5 e (F ∘ f) Source.space ∧ InjOn (F ∘ f) Source.space ∧
      (∀ x ∈ Source.space, x ∉ interior Source.space → F (f x) = f x) ∧
      (∀ x ∈ N.space \ interior N.space, g x ∈ (F ∘ f) '' Source.space →
        ∃ C : aes e ((F ∘ f) '' Source.space) (g '' N.space) (g x) true,
          ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) ∧
      (∀ x ∈ interior N.space, g x ∈ (F ∘ f) '' Source.space →
        Nonempty (aes e ((F ∘ f) '' Source.space)
          (g '' N.space) (g x) false)) ∧
      Nonempty (aIt Source.space N.space (F ∘ f) g
        (N.space \ interior N.space)) := by
  classical
  have hL : L.faces.Finite := hN.subset hLN
  have cok : IsClosed (g '' L.space) :=
    ((L.adC hL).image_of_continuousOn
      (hg.continuousOn.mono (fun x hx => by
        obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
        exact N.convexHull_subset_space (hLN hs) hxs))).isClosed
  have eUP : N.space \ interior N.space ⊆ L.space := by
    intro x hx
    have ag8 : x ∈ frontier Ann := by
      rw [← hNs, (N.adC hN).isClosed.frontier_eq]
      exact hx
    refine hLs.symm.subset ⟨hx.1, ?_⟩
    change bVk x ≤ c
    rw [(gei (hNs.subset hx.1)).mpr ag8]
    exact hc
  let Z := g '' L.space ∪ frontier R
  have hZ : IsClosed Z := cok.union isClosed_frontier
  have hmark : ∀ x ∈ N.space, g x ∈ Z ↔ x ∈ L.space := by
    intro x hx
    constructor
    · rintro (⟨y, hy, hyx⟩ | ag8)
      · have hyN := (hLs.subset hy).1
        exact hgi hyN hx hyx ▸ hy
      · have acs3 := (kZ x hx).mp ag8
        refine hLs.symm.subset ⟨hx, ?_⟩
        change bVk x ≤ c
        rw [(gei (hNs.subset hx)).mpr acs3]
        exact hc
    · exact fun hxL => Or.inl (mem_image_of_mem g hxL)
  have geh : Disjoint (f '' Source.space ∩ Z) (g '' N.vertices) := by
    apply disjoint_left.mpr
    rintro y ⟨hyS, hyZ⟩ ⟨x, hxV, rfl⟩
    exact disjoint_left.mp aeu hyS
      ⟨x, ⟨hxV, (hmark x (N.vertices_subset_space hxV)).mp hyZ⟩, rfl⟩
  let : Finite (N.acf 3) := N.bwK hN 3
  let : Fintype (N.acf 3) := Fintype.ofFinite _
  let faces := Finset.univ.filter (fun s : N.acf 3 => s.1 ∉ L.faces)
  have hmem (s : N.acf 3) : s ∈ faces ↔ s.1 ∉ L.faces := by simp [faces]
  choose B A hB bBg hmap hA using
    fun s : {s : N.acf 3 // s.1 ∉ L.faces} => aaD s.1.1 s.1.2.1 s.2
  let B' (s : N.acf 3) := if hs : s.1 ∉ L.faces then B ⟨s, hs⟩ else e (hcover (g 0)).choose
  let A' (s : N.acf 3) := if hs : s.1 ∉ L.faces then A ⟨s, hs⟩ else 0
  have u6 : ∀ a ∈ L.faces, a.card = 2 → (∃ s ∈ faces, a ⊆ s.1) →
      (f '' Source.space ∩ (g '' convexHull ℝ (a : Set V2))).Finite ∧
        apP e (f '' Source.space) N g a := by
    intro a ha ha2 n8
    obtain ⟨s, hs, has⟩ := n8
    exact j8 a (hLN ha) ha2 (acsB N L hLN
      i2G hLs ha s.2.1 ((hmem s).mp hs) has)
  obtain ⟨F, W, hW, hfix, hLW, bDQ, akw, auc, hfF, hFi, gc7, _, jsT, aqt⟩ :=
    acrK Source axH hf hfi hcover he N L hN hLN
      g hg.continuousOn hgi hg ac6 hZ hmark geh faces u6 subset_union_right lW
      (fun s hs => (hmem s).mp hs) (fun s hs => (hmem s).mpr hs) B'
      (by intro s hs; simpa only [B', dif_pos ((hmem s).mp hs)] using hB ⟨s, (hmem s).mp hs⟩)
      (by intro s hs; simpa only [B', dif_pos ((hmem s).mp hs)] using bBg ⟨s, (hmem s).mp hs⟩)
      A'
      (by intro s hs; simpa only [B', dif_pos ((hmem s).mp hs)] using hmap ⟨s, (hmem s).mp hs⟩)
      (by intro s hs; simpa only [B', A', dif_pos ((hmem s).mp hs)] using hA ⟨s, (hmem s).mp hs⟩)
      eUP (fun x hx hxf => ⟨(fq x hx hxf).choose⟩) ad6
  refine ⟨F, W, hW, hfix, hLW, bDQ, akw, auc, hfF, hFi, gc7, ?_, jsT, aqt⟩
  intro x hx hxf
  have hxW := hLW (mem_image_of_mem g (eUP hx))
  have himage : (F ∘ f) '' Source.space = F '' (f '' Source.space) :=
    (image_image F f Source.space).symm
  have ajL : g x ∈ f '' Source.space := by
    rw [himage] at hxf
    obtain ⟨y, hy, hyx⟩ := hxf
    exact F.injective (hyx.trans (hfix hxW).symm) ▸ hy
  obtain ⟨C, hC⟩ := fq x hx ajL
  rw [himage]
  refine ⟨C.kr8 F hW hxW hfix, ?_⟩
  intro z hz
  exact hC z hz.1
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
open Classical in
theorem aoJ.gbr
    (T : aoJ e R j) :
    (⋃ p : (T.marked 2).vertices, T.apH {(p : T.index → ℝ × V3)}) =
      (T.marked 2).space := by
  classical
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp hx
    exact hp.2
  · intro hx
    have hxn := (T.marked 2).c4t
      (show T.marked 2 ≤ T.marked 2 from le_rfl) hx
    rw [(T.marked 2).cVy] at hxn
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxn
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
    exact (T.eEc {p}).symm.subset hxp
open Classical in
theorem gdR.iWT
    {T : aoJ e R j} (P : gdR T) :
    ∃ g : (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3),
      fF g ((T.marked 2).space ×ˢ I) ∧
      InjOn g ((T.marked 2).space ×ˢ I) ∧
      g '' ((T.marked 2).space ×ˢ I) =
        ⋃ p : (T.marked 2).vertices, T.ad3 {(p : T.index → ℝ × V3)} ∧
      (∀ x ∈ (T.marked 2).space, g (x, 0) = x) ∧
      ∀ x ∈ (T.marked 2).space ×ˢ I,
        g x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space := by
  classical
  let E := T.index → ℝ × V3
  let : Finite (T.marked 2).vertices :=
    ((T.marked 2).asy (T.aDd 2)).to_subtype
  let S : (T.marked 2).vertices → Set (E × ℝ) := fun p => T.apH {(p : E)} ×ˢ I
  have hcover : (⋃ p, S p) = (T.marked 2).space ×ˢ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact ⟨T.gbr.subset (mem_iUnion.mpr ⟨p, hp.1⟩), hp.2⟩
    · rintro ⟨hx, ht⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp (T.gbr.symm.subset hx)
      exact mem_iUnion.mpr ⟨p, hp, ht⟩
  let g : E × ℝ → E := fun x => if hx : x ∈ ⋃ p, S p then
    P.map (mem_iUnion.mp hx).choose x else 0
  have hvalue (p : (T.marked 2).vertices) (x : E × ℝ) (hx : x ∈ S p) :
      g x = P.map p x := by
    have hu : x ∈ ⋃ q, S q := mem_iUnion.mpr ⟨p, hx⟩
    dsimp only [g]
    rw [dif_pos hu]
    exact P.agrees _ p x ⟨⟨(mem_iUnion.mp hu).choose_spec.1, hx.1⟩, hx.2⟩
  have hPL : fF g ((T.marked 2).space ×ˢ I) := by
    rw [← hcover]
    exact fF.iUnion fun p =>
      (P.afd p).congr fun x hx => (hvalue p x hx).symm
  have htarget (p : (T.marked 2).vertices) (x : E × ℝ) (hx : x ∈ S p) :
      P.map p x ∈ T.ad3 {(p : E)} :=
    (P.image_eq p).subset ⟨x, hx, rfl⟩
  have hinj : InjOn g ((T.marked 2).space ×ˢ I) := by
    intro x hx y hy hxy
    obtain ⟨p, hxp⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    obtain ⟨q, hyq⟩ := mem_iUnion.mp (hcover.symm.subset hy)
    have hmaps : P.map p x = P.map q y :=
      (hvalue p x hxp).symm.trans (hxy.trans (hvalue q y hyq))
    have hint : P.map p x ∈ T.ad3 {(p : E)} ∩ T.ad3 {(q : E)} :=
      ⟨htarget p x hxp, hmaps.symm ▸ htarget q y hyq⟩
    obtain ⟨z, hz, hzx⟩ := (P.cEu p q).symm.subset hint
    have bcz : z = x := P.injective p ⟨hz.1.1, hz.2⟩ hxp hzx
    subst z
    exact P.injective q ⟨hz.1.2, hz.2⟩ hyq ((P.agrees p q x hz).symm.trans hmaps)
  refine ⟨g, hPL, hinj, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover.symm.subset hx)
      rw [hvalue p x hp]
      exact mem_iUnion.mpr ⟨p, htarget p x hp⟩
    · intro hy
      obtain ⟨p, hp⟩ := mem_iUnion.mp hy
      obtain ⟨x, hx, hxy⟩ := (P.image_eq p).symm.subset hp
      exact ⟨x, hcover.subset (mem_iUnion.mpr ⟨p, hx⟩), (hvalue p x hx).trans hxy⟩
  · intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (T.gbr.symm.subset hx)
    exact (hvalue p (x, 0) ⟨hp, by norm_num⟩).trans (P.central p x hp)
  · intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    rw [hvalue p x hp]
    exact P.proper p x hp
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem iW3 {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hsF : s ∉ (T.marked 1).faces) :
    T.apH s ∩ (T.marked 1).space = ∅ := by
  classical
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  have hnot : s ∉ (T.marked 3).faces := fun h => hsF (T.eD2 h)
  change (T.ad3 s ∩ (T.marked 2).space) ∩ (T.marked 1).space = ∅
  rw [T.eEc, T.kpJ]
  exact (T.marked 3).bh1
    ((T.marked 2).nonempty_of_mem_faces hs) hnot
open Classical in
theorem m1t (p : (T.marked 2).vertices)
    {x : T.index → ℝ × V3} (hxN : x ∈ (T.aiQ p).space)
    (hxF : x ∈ (T.marked 1).space) : (p : T.index → ℝ × V3) ∈ (T.marked 1).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  by_contra hn
  have hnot : {(p : T.index → ℝ × V3)} ∉ (T.marked 1).faces :=
    fun h => hn ((T.marked 1).vertices_subset_space h)
  have he : (T.aiQ p).space ∩ (T.marked 1).space = ∅ := by
    rw [show (T.aiQ p).space =
      (T.ambient.m6 {(p : T.index → ℝ × V3)}).space from rfl,
      T.ambient.aQO
        (T.marked 1) (T.arG 1)]
    exact (T.marked 1).bh1
      (Finset.singleton_nonempty _) hnot
  exact he.subset ⟨hxN, hxF⟩
end PoincareMT.aY.aoJ
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
open PoincareMT.aY.aqa
namespace PoincareMT.aY.ash.aLA
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  {P : SimpleGraph K.vertices}
  {D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex)}
  {hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P}
  {k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2}
  {hP : P ≤ K.lJ.pZ}
  [Fintype (ayD K P D)]
  {labels : ayD K P D ≃ Fin 2}
  (A : aLA K P D hD k9 hP labels)
  (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
local notation "sm" => A.af8 K P D hD k9 hP labels
private def ktI (i : Fin 4) : Square 1 :=
  ![(⟨1,by norm_num⟩,⟨0,by norm_num⟩),
    (⟨1,by norm_num⟩,⟨1,by norm_num⟩),
    (⟨0,by norm_num⟩,⟨1,by norm_num⟩),
    (⟨0,by norm_num⟩,⟨0,by norm_num⟩)] i
private theorem acEG (i : Fin 4) : projection 1 (ktI i) = 0 := by
  apply (achz 1 _).mpr
  fin_cases i <;> simp [ktI]
include hbound
theorem acEH
    (hrev : ∀ i : Fin 4, sm (A.a8v (A.aYt i)) =
      sm (A.bdb i)) : Nonempty (aGT 1 K) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨C,H,G,e,d,hC,hH,hG,acR,htop,hleft,hright⟩ :=
    A.acEI hbound hrev
  let Q : Square 1 ≃ₜ A.carrier := (ks3 1).trans C
  have hQB (t : Icc (0 : ℝ) 1) : (Q (ag3 1 0 false t)).val = e t := acR t
  have hQT (t : Icc (0 : ℝ) 1) : (Q (ag3 1 0 true t)).val = H (e t) := htop t
  have hQL (t : Icc (0 : ℝ) 1) : (Q (ag3 1 1 false t)).val = d t := hleft t
  have hQR (t : Icc (0 : ℝ) 1) : (Q (ag3 1 1 true t)).val = G (d t) := hright t
  have acEJ (i : Fin 4) : (Q (ktI i)).val = A.bic i := by
    fin_cases i
    · change (Q ((⟨1,by norm_num⟩,⟨0,by norm_num⟩) : Square 1)).val = A.bic 0
      apply (A.c6b hbound 0).subset
      constructor
      · rw [show ((⟨1,by norm_num⟩,⟨0,by norm_num⟩) : Square 1) = ag3 1 0 false ⟨1,by norm_num⟩ from rfl,hQB]
        exact (e _).property
      · rw [show ((⟨1,by norm_num⟩,⟨0,by norm_num⟩) : Square 1) = ag3 1 1 true ⟨0,by norm_num⟩ from rfl,hQR]
        exact (G (d _)).property
    · change (Q ((⟨1,by norm_num⟩,⟨1,by norm_num⟩) : Square 1)).val = A.bic 1
      apply (A.c6b hbound 1).subset
      constructor
      · rw [show ((⟨1,by norm_num⟩,⟨1,by norm_num⟩) : Square 1) = ag3 1 1 true ⟨1,by norm_num⟩ from rfl,hQR]
        exact (G (d _)).property
      · rw [show ((⟨1,by norm_num⟩,⟨1,by norm_num⟩) : Square 1) = ag3 1 0 true ⟨1,by norm_num⟩ from rfl,hQT]
        exact (H (e _)).property
    · change (Q ((⟨0,by norm_num⟩,⟨1,by norm_num⟩) : Square 1)).val = A.bic 2
      apply (A.c6b hbound 2).subset
      constructor
      · rw [show ((⟨0,by norm_num⟩,⟨1,by norm_num⟩) : Square 1) = ag3 1 0 true ⟨0,by norm_num⟩ from rfl,hQT]
        exact (H (e _)).property
      · rw [show ((⟨0,by norm_num⟩,⟨1,by norm_num⟩) : Square 1) = ag3 1 1 false ⟨1,by norm_num⟩ from rfl,hQL]
        exact (d _).property
    · change (Q ((⟨0,by norm_num⟩,⟨0,by norm_num⟩) : Square 1)).val = A.bic 3
      apply (A.c6b hbound 3).subset
      constructor
      · rw [show ((⟨0,by norm_num⟩,⟨0,by norm_num⟩) : Square 1) = ag3 1 1 false ⟨0,by norm_num⟩ from rfl,hQL]
        exact (d _).property
      · rw [show ((⟨0,by norm_num⟩,⟨0,by norm_num⟩) : Square 1) = ag3 1 0 false ⟨0,by norm_num⟩ from rfl,hQB]
        exact (e _).property
  have hcenter (z : Square 1) (hz : sm (Q z) = A.ape.center) :
      projection 1 z = 0 := by
    have hf : (Q z).val ∈ A.carrier ∩ sm ⁻¹' {A.ape.center} := ⟨(Q z).property,hz⟩
    rw [A.nhk hbound] at hf
    obtain ⟨i,hi⟩ := hf
    have he : (Q z).val = (Q (ktI (A.matching.symm i))).val := by
      rw [acEJ]
      change (Q z).val = A.a6c (A.matching (A.matching.symm i)) A.ape.center
      rw [A.matching.apply_symm_apply]
      exact hi.symm
    have hz' := Q.injective (Subtype.ext he)
    rw [hz',acEG]
  have hop := A.rEb hrev
  have hfH (p : A.aIx 0) (hp : sm p ≠ A.ape.center) :
      A.carrier ∩ sm ⁻¹' {sm p} = {p.val,(H p).val} := by
    have h := A.nhT hbound 0
    rw [show A.aYt 0 = 2 from hop 0] at h
    exact h H hH p hp
  have hfG (p : A.aIx 3) (hp : sm p ≠ A.ape.center) :
      A.carrier ∩ sm ⁻¹' {sm p} = {p.val,(G p).val} := by
    have h := A.nhT hbound 3
    rw [show A.aYt 3 = 1 from hop 3] at h
    exact h G hG p hp
  have ktJ (t : Icc (0 : ℝ) 1) (hp : sm (e t) ≠ A.ape.center)
      (z : Square 1) (hz : sm (Q z) = sm (e t)) :
      projection 1 z = projection 1 (ag3 1 0 false t) := by
    have hf : (Q z).val ∈ A.carrier ∩ sm ⁻¹' {sm (e t)} := ⟨(Q z).property,hz⟩
    rw [hfH (e t) hp] at hf
    rcases hf with hf | hf
    · have he : z = ag3 1 0 false t := Q.injective (Subtype.ext (hf.trans (hQB t).symm))
      rw [he]
    · have he : z = ag3 1 0 true t := Q.injective (Subtype.ext (hf.trans (hQT t).symm))
      rw [he]
      exact rCR 1 0 true t
  have ktK (t : Icc (0 : ℝ) 1) (hp : sm (d t) ≠ A.ape.center)
      (z : Square 1) (hz : sm (Q z) = sm (d t)) :
      projection 1 z = projection 1 (ag3 1 1 false t) := by
    have hf : (Q z).val ∈ A.carrier ∩ sm ⁻¹' {sm (d t)} := ⟨(Q z).property,hz⟩
    rw [hfG (d t) hp] at hf
    rcases hf with hf | hf
    · have he : z = ag3 1 1 false t := Q.injective (Subtype.ext (hf.trans (hQL t).symm))
      rw [he]
    · have he : z = ag3 1 1 true t := Q.injective (Subtype.ext (hf.trans (hQR t).symm))
      rw [he]
      exact rCR 1 1 true t
  have acEK (z w : Square 1) (hzw : sm (Q z) = sm (Q w)) :
      projection 1 z = projection 1 w := by
    by_cases hc : sm (Q z) = A.ape.center
    · exact (hcenter z hc).trans (hcenter w (hzw.symm.trans hc)).symm
    rcases A.rDk hbound (Q z).property (Q w).property hzw with he | lW
    · exact congrArg (projection 1) (Q.injective (Subtype.ext he))
    have hi : ∃ i : Fin 4, (Q z).val ∈ A.aIx i := by
      exact mem_iUnion.mp (A.geG.symm.subset lW.1)
    obtain ⟨i,hi⟩ := hi
    fin_cases i
    · let p : A.aIx 0 := ⟨(Q z).val,hi⟩
      let t := e.symm p
      have hpe : (e t).val = (Q z).val := congrArg Subtype.val (e.apply_symm_apply p)
      have hp : sm (e t) ≠ A.ape.center := by rw [hpe]; exact hc
      exact (ktJ t hp z (congrArg sm hpe.symm)).trans
        (ktJ t hp w (hzw.symm.trans (congrArg sm hpe.symm))).symm
    · let p : A.aIx 1 := ⟨(Q z).val,hi⟩
      let t := d.symm (G.symm p)
      have hpe : (G (d t)).val = (Q z).val := by
        rw [show d t = G.symm p from d.apply_symm_apply (G.symm p),G.apply_symm_apply]
      have hsource : sm (Q z) = sm (d t) :=
        (congrArg sm hpe).symm.trans (hG (d t))
      have hp : sm (d t) ≠ A.ape.center := by rw [← hsource]; exact hc
      exact (ktK t hp z hsource).trans (ktK t hp w (hzw.symm.trans hsource)).symm
    · let p : A.aIx 2 := ⟨(Q z).val,hi⟩
      let t := e.symm (H.symm p)
      have hpe : (H (e t)).val = (Q z).val := by
        rw [show e t = H.symm p from e.apply_symm_apply (H.symm p),H.apply_symm_apply]
      have hsource : sm (Q z) = sm (e t) :=
        (congrArg sm hpe).symm.trans (hH (e t))
      have hp : sm (e t) ≠ A.ape.center := by rw [← hsource]; exact hc
      exact (ktJ t hp z hsource).trans (ktJ t hp w (hzw.symm.trans hsource)).symm
    · let p : A.aIx 3 := ⟨(Q z).val,hi⟩
      let t := d.symm p
      have hpe : (d t).val = (Q z).val := congrArg Subtype.val (d.apply_symm_apply p)
      have hp : sm (d t) ≠ A.ape.center := by rw [hpe]; exact hc
      exact (ktK t hp z (congrArg sm hpe.symm)).trans
        (ktK t hp w (hzw.symm.trans (congrArg sm hpe.symm))).symm
  let f : C(Square 1,K.space) :=
    ⟨fun z => ⟨sm (Q z),A.af8_image.subset (mem_image_of_mem _ (Q z).property)⟩,
      by change Continuous (fun z => (⟨(Q z).val.1.1,_⟩ : K.space)); fun_prop⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨p,hp,hpx⟩ := A.af8_image.symm.subset hx
    obtain ⟨z,hz⟩ := Q.surjective ⟨p,hp⟩
    refine ⟨z,Subtype.ext ?_⟩
    change sm (Q z) = x
    rw [hz]
    exact hpx
  obtain ⟨c,hc,hcv⟩ := hC
  let F := sm ∘ c
  have hm : MapsTo c (aMN 1) A.carrier := by
    intro x hx
    rw [← hcv ⟨x,hx⟩]
    exact (C ⟨x,hx⟩).property
  have hF : fF F (aMN 1) := A.nhY.comp hc hm
  have hvalue (z : Square 1) : F (z.1,z.2) = sm (Q z) := by
    change sm (c ((ks3 1 z).1)) = sm ((C (ks3 1 z)).val)
    rw [← hcv (ks3 1 z)]
  refine ⟨aGT.acBI (p := 1) f F hF hvalue hsurj ?_ ?_⟩
  · intro i t
    rw [hvalue,hvalue]
    fin_cases i
    · change sm (Q (ag3 1 0 false t)) = sm (Q (ag3 1 0 true t))
      rw [hQB,hQT]
      exact (hH (e t)).symm
    · change sm (Q (ag3 1 1 false t)) = sm (Q (ag3 1 1 true t))
      rw [hQL,hQR]
      exact (hG (d t)).symm
  · intro z w hzw
    exact acEK z w ((hvalue z).symm.trans (hzw.trans (hvalue w)))
noncomputable def acEL
    (hrev : ∀ i : Fin 4, sm (A.a8v (A.aYt i)) =
      sm (A.bdb i)) : aGT 1 K :=
  Classical.choice (A.acEH hbound hrev)
noncomputable def acCY
    (hrev : ∀ i : Fin 4, sm (A.a8v (A.aYt i)) =
      sm (A.bdb i)) : aGT 64 K :=
  (letI : Fact (0 < (64 : ℝ)) := ⟨by norm_num⟩; (A.acEL hbound hrev).acEM 64)
end PoincareMT.aY.ash.aLA
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Classical
open AbstractSimplicialComplex PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem ktQ
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (F : (ℝ × ℝ) → E)
    (hF : L.n9 F) {t : Finset (ℝ × ℝ)} (ht : t ∈ L.faces)
    (hi : InjOn F (convexHull ℝ (t : Set (ℝ × ℝ))))
    (R : E →ᴬ[ℝ] (ℝ × ℝ)) {T : Set E} (hRi : InjOn R T)
    (hmap : MapsTo F (convexHull ℝ (t : Set (ℝ × ℝ))) T)
    (p : Fin 3 → ℝ × ℝ) (hpi : Function.Injective p) (hpt : Finset.univ.image p = t) :
    AffineIndependent ℝ ((R ∘ F) ∘ p) := by
  let e : Fin 3 ↪ t := ⟨fun i ↦ ⟨p i, hpt ▸ Finset.mem_image.mpr
    ⟨i, Finset.mem_univ _, rfl⟩⟩, fun i j h ↦ hpi (congrArg Subtype.val h)⟩
  have geN : AffineIndependent ℝ p := (L.indep ht).comp_embedding e
  have geQ : convexHull ℝ (range p) ⊆ convexHull ℝ (t : Set (ℝ × ℝ)) := by
    apply convexHull_mono
    rintro x ⟨i, rfl⟩
    exact hpt ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨a, ha⟩ := (hF.postcomp R) t ht
  have hai : InjOn a (convexHull ℝ (range p)) := by
    intro x hx y hy hxy
    exact hi (geQ hx) (geQ hy)
      (hRi (hmap (geQ hx)) (hmap (geQ hy))
        ((ha (geQ hx)).trans (hxy.trans (ha (geQ hy)).symm)))
  have hind := a.toAffineMap.c4o geN hai
  have he : a.toAffineMap ∘ p = (R ∘ F) ∘ p := by
    funext i
    exact (ha (geQ (subset_convexHull ℝ _ (mem_range_self i)))).symm
  rwa [he] at hind
private theorem acFe (x y : ℝ) (h : x * y < 0) :
    aS3 (SignType.sign x) + aS3 (SignType.sign y) = 1 := by
  rcases mul_neg_iff.mp h with h | h
  · rw [sign_pos h.1, sign_neg h.2]
    norm_num [aS3]
  · rw [sign_neg h.1, sign_pos h.2]
    norm_num [aS3]
theorem rEl
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (F : (ℝ × ℝ) → E)
    (hF : L.n9 F) (a b x : ℝ × ℝ)
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (ht : {a, b, x} ∈ L.faces)
    (hi : InjOn F (convexHull ℝ ({a, b, x} : Set (ℝ × ℝ))))
    (R : E →ᴬ[ℝ] (ℝ × ℝ)) {T : Set E} (hRi : InjOn R T)
    (hmap : MapsTo F (convexHull ℝ ({a, b, x} : Set (ℝ × ℝ))) T) :
    axS (R (F b) - R (F a)) (R (F x) - R (F a)) ≠ 0 := by
  have hp : Function.Injective ![a, b, x] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have himage : Finset.univ.image ![a, b, x] = {a, b, x} := by
    ext z
    simp [Fin.exists_fin_succ, eq_comm]
  have hind := ktQ L F hF ht
    (by simpa only [Finset.coe_insert, Finset.coe_singleton] using hi) R hRi
    (by simpa only [Finset.coe_insert, Finset.coe_singleton] using hmap)
    ![a, b, x] hp himage
  exact fyX _ hind
theorem acFf
    (K : SimplicialComplex ℝ E) (number : E → ℕ) (a1a : Finset E → ZMod 2)
    (charts : Finset E → E →ᴬ[ℝ] (ℝ × ℝ))
    (abp : ∀ T ∈ K.faces, T.card = 3 →
      InjOn (charts T) (convexHull ℝ (T : Set E)) ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
        aS3 (SignType.sign
          (axS (charts T b - charts T a) (charts T c - charts T a))) =
          dO.aSr number T a b)
    (hcancel : ∀ T ∈ K.faces, ∀ U ∈ K.faces, T.card = 3 → U.card = 3 → T ≠ U →
      ∀ a b : E, a ≠ b → {a, b} ⊆ T → {a, b} ⊆ U →
      (a1a T + aqM number T {a, b}) +
        (a1a U + aqM number U {a, b}) = 1)
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (F : (ℝ × ℝ) → E)
    (hF : L.n9 F) (a b x y : ℝ × ℝ)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y)
    (ht : {a, x, b} ∈ L.faces) (hu : {a, b, y} ∈ L.faces)
    (hi : InjOn F (convexHull ℝ ({a, x, b} : Set (ℝ × ℝ)) ∪
      convexHull ℝ ({a, b, y} : Set (ℝ × ℝ))))
    (T U : Finset E) (hTf : T ∈ K.faces) (hUf : U ∈ K.faces)
    (hTc : T.card = 3) (hUc : U.card = 3)
    (hT : MapsTo F (convexHull ℝ ({a, x, b} : Set (ℝ × ℝ)))
      (convexHull ℝ (T : Set E)))
    (hU : MapsTo F (convexHull ℝ ({a, b, y} : Set (ℝ × ℝ)))
      (convexHull ℝ (U : Set E))) :
    (a1a T + aS3 (SignType.sign
      (axS (charts T (F b) - charts T (F a))
        (charts T (F x) - charts T (F a))))) +
    (a1a U + aS3 (SignType.sign
      (axS (charts U (F b) - charts U (F a))
        (charts U (F y) - charts U (F a))))) = 1 := by
  have haT : a ∈ convexHull ℝ ({a, x, b} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have hbT : b ∈ convexHull ℝ ({a, x, b} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have hxT : x ∈ convexHull ℝ ({a, x, b} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have haU : a ∈ convexHull ℝ ({a, b, y} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have hbU : b ∈ convexHull ℝ ({a, b, y} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have hyU : y ∈ convexHull ℝ ({a, b, y} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  by_cases hTU : T = U
  · subst U
    have hmap : MapsTo F (convexHull ℝ ({a, x, b} : Set (ℝ × ℝ)) ∪
        convexHull ℝ ({a, b, y} : Set (ℝ × ℝ))) (convexHull ℝ (T : Set E)) :=
      fun _ hz ↦ hz.elim (fun h ↦ hT h) (fun h ↦ hU h)
    have hpair := acCB L (charts T ∘ F)
      (hF.postcomp (charts T)) a b x y hab hax hay hbx hby hxy ht hu
      ((abp T hTf hTc).1.comp hi hmap)
    have hp := acFe _ _ hpair
    dsimp only [Function.comp_apply] at hp
    linear_combination (norm := ring_nf) hp
    simp only [show (2 : ZMod 2) = 0 from rfl, mul_zero, sub_zero]
  · obtain ⟨v, w, c, d, hvw, hcv, hcw, hdv, hdw, hTv, hUv, havw, hbvw⟩ :=
      K.acEd hTf hUf hTc hUc hTU
        (hT haT) (hU haU) (hT hbT) (hU hbU)
        (fun h ↦ hab (hi (Or.inl haT) (Or.inl hbT) h))
    have hset : ({a, b, x} : Set (ℝ × ℝ)) = {a, x, b} := by
      ext z; simp [or_comm, or_left_comm]
    have hfin : ({a, b, x} : Finset (ℝ × ℝ)) = {a, x, b} := by
      ext z; simp [or_comm, or_left_comm]
    have hRn := rEl L F hF a b x hab hax hbx
      (hfin.symm ▸ ht) (by rw [hset]; exact hi.mono subset_union_left)
      (charts T) (abp T hTf hTc).1 (by rw [hset]; exact hT)
    have hSn := rEl L F hF a b y hab hay hby hu
      (hi.mono subset_union_right) (charts U) (abp U hUf hUc).1 hU
    apply acCA number T U (a1a T) (a1a U)
      (charts T) (charts U) v w c d (F a) (F b) (F x) (F y) havw hbvw
    · simpa only [hTv, Finset.coe_insert, Finset.coe_singleton] using hT hxT
    · simpa only [hUv, Finset.coe_insert, Finset.coe_singleton] using hU hyU
    · exact (abp T hTf hTc).2 v (by simp [hTv]) w (by simp [hTv])
        c (by simp [hTv]) hvw hcv.symm hcw.symm
    · exact (abp U hUf hUc).2 v (by simp [hUv]) w (by simp [hUv])
        d (by simp [hUv]) hvw hdv.symm hdw.symm
    · exact hRn
    · exact hSn
    · exact hcancel T hTf U hUf hTc hUc hTU v w hvw
        (by simp [hTv]) (by simp [hUv])
end PoincareMT.aY.ash
end
section
open Set Metric Geometry
namespace PoincareMT.aY
open afP
local notation "V0" => (Fin 0 → ℝ)
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "L1" => afI (Fin 2)
local notation "L2" => afI (Fin 1)
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "X1" => lY (Fin 1) (Fin 2) L1
local notation "X2" => lY (Fin 2) (Fin 1) L2
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "R1" => p7 (Fin 1) (Fin 2) L1
local notation "R2" => p7 (Fin 2) (Fin 1) L2
local notation "Y0" => ((Set.singleton c4n)ᶜ : Set X0)
theorem abM1
    (wall :
      (∀ e : Y0 → Qa Y0 V3, b2X e) ∧
      (∀ (U : TopologicalSpace.Opens X1) (charts : Set (Qa U V3)),
        b2X (fun c : charts => (c : Qa U V3))) ∧
      (∀ (U : TopologicalSpace.Opens X2) (charts : Set (Qa U V3)),
        b2X (fun c : charts => (c : Qa U V3))))
    (brown : dhy)
    (cWJ : gTu)
    (prime :
      (∀ charts : Set (Qa X0 V3),
        ccO (Fin 0) (Fin 3) L0
          (fun c : charts => (c : Qa X0 V3))) ∧
      (∀ charts : Set (Qa X1 V3),
        ccO (Fin 1) (Fin 2) L1
          (fun c : charts => (c : Qa X1 V3))) ∧
      (∀ charts : Set (Qa X2 V3),
        ccO (Fin 2) (Fin 1) L2
          (fun c : charts => (c : Qa X2 V3))))
    (approximation :
      (∀ (charts : Set (Qa X0 V3))
        (d : (V0 × V3) → Qa X0 V3),
        dhz
          (fun c : charts => (c : Qa X0 V3)) d R0) ∧
      (∀ (charts : Set (Qa X1 V3))
        (d : (V1 × V2) → Qa X1 V3),
        dhz
          (fun c : charts => (c : Qa X1 V3)) d R1) ∧
      (∀ (charts : Set (Qa X2 V3))
        (d : (V2 × V1) → Qa X2 V3),
        dhz
          (fun c : charts => (c : Qa X2 V3)) d R2))
    (rigidity :
      (∀ (charts : Set (Qa X0 V3))
        (d : (V0 × V3) → Qa X0 V3),
        cMU (Fin 0) (Fin 3) L0
          (fun c : charts => (c : Qa X0 V3)) d) ∧
      (∀ (charts : Set (Qa X1 V3))
        (d : (V1 × V2) → Qa X1 V3),
        cMU (Fin 1) (Fin 2) L1
          (fun c : charts => (c : Qa X1 V3)) d) ∧
      (∀ (charts : Set (Qa X2 V3))
        (d : (V2 × V1) → Qa X2 V3),
        cMU (Fin 2) (Fin 1) L2
          (fun c : charts => (c : Qa X2 V3)) d)) :
    bwH V3 ∅ ∧
      (∀ J : Finset (Fin 3), J.card = 1 → bwH V3 J) ∧
      (∀ J : Finset (Fin 3), J.card = 2 → bwH V3 J) := by
  refine ⟨abLy (by simp)
    wall.1 brown prime.1 approximation.1 rigidity.1, ?_, ?_⟩
  · intro J hJ
    exact abKg
      (by simp) J hJ wall.2.1 brown cWJ prime.2.1 approximation.2.1 rigidity.2.1
  · intro J hJ
    exact abM5 (by simp) J hJ
      wall.2.2 brown (fun charts => cWJ.1.2 L2 inferInstance charts
        (fun c : charts => (c : Qa X2 V3)))
      prime.2.2 approximation.2.2 rigidity.2.2
end PoincareMT.aY
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M74
noncomputable def eAU (g : ℝ → ℝ) (a0 a b k r : ℝ) : ℝ :=
  if r ≤ a0 then k * r else k * r + bAx a b r * (g r - k * r)
theorem j9y (g : ℝ → ℝ) {a0 a b k r : ℝ}
    (hab : a < b) (hr : r ≤ a) : eAU g a0 a b k r = k * r := by
  unfold eAU
  split_ifs
  · rfl
  · rw [ePe hab hr]
    ring
theorem qDe (g : ℝ → ℝ) {a0 a b k r : ℝ}
    (ha : a0 < a) (hab : a < b) (hr : b ≤ r) :
    eAU g a0 a b k r = g r := by
  rw [eAU, if_neg (by linarith), esX hab hr]
  ring
theorem z45 {a b : ℝ} (hab : a < b) (r : ℝ) :
    0 ≤ deriv (bAx a b) r := by
  have hm : Monotone (bAx a b) := by
    intro x y hxy
    apply Real.smoothTransition.monotone
    exact div_le_div_of_nonneg_right (sub_le_sub_right hxy a) (sub_pos.mpr hab).le
  exact hm.deriv_nonneg
theorem qDf {g : ℝ → ℝ} {a0 a b k R r : ℝ}
    (ha : a0 < a) (hab : a < b) (hg : Qf ℝ ∞ g (Ioo a0 R)) (hr : r < R) :
    ContDiffAt ℝ ∞ (eAU g a0 a b k) r := by
  by_cases hra : r < a
  · have hlin : ContDiffAt ℝ ∞ (fun t : ℝ => k * t) r :=
      contDiffAt_const.mul contDiffAt_id
    apply hlin.congr_of_eventuallyEq
    filter_upwards [isOpen_Iio.mem_nhds hra] with t ht
    exact j9y g hab (le_of_lt ht)
  · have hrg : r ∈ Ioo a0 R := ⟨ha.trans_le (le_of_not_gt hra), hr⟩
    have hsmooth : ContDiffAt ℝ ∞
        (fun t => k * t + bAx a b t * (g t - k * t)) r :=
      (contDiffAt_const.mul contDiffAt_id).add
        ((dRh a b).contDiffAt.mul
          ((hg.contDiffAt (isOpen_Ioo.mem_nhds hrg)).sub
            (contDiffAt_const.mul contDiffAt_id)))
    apply hsmooth.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hrg.1] with t ht
    exact if_neg (not_le_of_gt ht)
theorem qDg {g : ℝ → ℝ} {a0 a b k R r : ℝ}
    (ha : a0 < a) (hab : a < b) (hk : 0 < k)
    (hg : Qf ℝ ∞ g (Ioo a0 R))
    (hgd : ∀ x ∈ Ico a R, 0 < deriv g x)
    (hbound : ∀ x ∈ Ico a R, k * x ≤ g x) (hr : r < R) :
    0 < deriv (eAU g a0 a b k) r := by
  have hlin : HasDerivAt (fun t : ℝ => k * t) k r := by
    simpa using (hasDerivAt_id r).const_mul k
  by_cases hra : r < a
  · have ae3 : eAU g a0 a b k =ᶠ[𝓝 r] (fun t => k * t) := by
      filter_upwards [isOpen_Iio.mem_nhds hra] with t ht
      exact j9y g hab (le_of_lt ht)
    rw [ae3.deriv_eq, hlin.deriv]
    exact hk
  · have hrg : r ∈ Ioo a0 R := ⟨ha.trans_le (le_of_not_gt hra), hr⟩
    have hrI : r ∈ Ico a R := ⟨le_of_not_gt hra, hr⟩
    have alb : DifferentiableAt ℝ (bAx a b) r :=
      (dRh a b).contDiffAt.differentiableAt (by simp)
    have myx := (hg.contDiffAt (isOpen_Ioo.mem_nhds hrg)).differentiableAt (by simp)
    have kL := hlin.add (alb.hasDerivAt.mul (myx.hasDerivAt.sub hlin))
    change HasDerivAt (fun t => k * t + bAx a b t * (g t - k * t))
      (k + (deriv (bAx a b) r * (g r - k * r) +
        bAx a b r * (deriv g r - k))) r at kL
    have ae3 : eAU g a0 a b k =ᶠ[𝓝 r]
        (fun t => k * t + bAx a b t * (g t - k * t)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hrg.1] with t ht
      exact if_neg (not_le_of_gt ht)
    rw [ae3.deriv_eq, kL.deriv]
    have c7N := (gxQ a b r).1
    have fD8 := (gxQ a b r).2
    have aPp : 0 < (1 - bAx a b r) * k + bAx a b r * deriv g r := by
      by_cases h1 : bAx a b r = 1
      · simpa only [h1, sub_self, zero_mul, one_mul, zero_add] using hgd r hrI
      · have hlt : bAx a b r < 1 := lt_of_le_of_ne fD8 h1
        exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hk)
          (mul_nonneg c7N (hgd r hrI).le)
    have bn1 := mul_nonneg (z45 hab r) (sub_nonneg.mpr (hbound r hrI))
    nlinarith
theorem z46 {g : ℝ → ℝ} {a0 a b k R : ℝ}
    (ha : a0 < a) (hab : a < b) (hk : 0 < k)
    (hg : Qf ℝ ∞ g (Ioo a0 R))
    (hgd : ∀ x ∈ Ico a R, 0 < deriv g x)
    (hbound : ∀ x ∈ Ico a R, k * x ≤ g x) :
    StrictMonoOn (eAU g a0 a b k) (Iio R) := by
  apply strictMonoOn_of_deriv_pos (convex_Iio R)
  · intro r hr
    exact (qDf ha hab hg hr).continuousAt.continuousWithinAt
  · intro r hr
    have hrR : r ∈ Iio R := interior_subset hr
    exact qDg ha hab hk hg hgd hbound hrR
end PoincareMT.M74
end
section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M74
open M25.abJ
local notation "ICollar" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem qDE (q0 : aZ) (x : cZ) :
    ‖x‖ • (bDK q0 x).1 = x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [bDK, dif_neg hx]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
private noncomputable def dfC (q0 : aZ)
    (K : Qg ICollar ICollar e8 e8 ∞)
    (x : cZ) : cZ :=
  ‖x‖ • (K (bDK q0 x, ‖x‖)).1.1
private theorem qDF (q0 : aZ)
    (K : Qg ICollar ICollar e8 e8 ∞) :
    dfC q0 K 0 = 0 := by simp [dfC]
private theorem j9L (q0 : aZ)
    (K : Qg ICollar ICollar e8 e8 ∞)
    (x : cZ) : ‖dfC q0 K x‖ = ‖x‖ := by
  rw [dfC, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x),
    mem_sphere_zero_iff_norm.mp (K (bDK q0 x, ‖x‖)).1.2, mul_one]
private theorem z5H (q0 : aZ)
    (K : Qg ICollar ICollar e8 e8 ∞)
    {x : cZ} (hx : x ≠ 0) :
    bDK q0 (dfC q0 K x) = (K (bDK q0 x, ‖x‖)).1 :=
  j9x q0 _ (norm_pos_iff.mpr hx)
private theorem qDG (q0 : aZ)
    (K : Qg ICollar ICollar e8 e8 ∞)
    (hK : ∀ p, (K p).2 = p.2) (x : cZ) :
    dfC q0 K.symm (dfC q0 K x) = x := by
  by_cases hx : x = 0
  · simp only [hx, qDF]
  · change ‖dfC q0 K x‖ •
      (K.symm (bDK q0 (dfC q0 K x), ‖dfC q0 K x‖)).1.1 = x
    rw [j9L, z5H q0 K hx]
    have hin : ((K (bDK q0 x, ‖x‖)).1, ‖x‖) =
        K (bDK q0 x, ‖x‖) :=
      Prod.ext rfl (hK (bDK q0 x, ‖x‖)).symm
    rw [hin, K.symm_apply_apply]
    exact qDE q0 x
private noncomputable def z5I (q0 : aZ)
    (K : Qg ICollar ICollar e8 e8 ∞)
    (hK : ∀ p, (K p).2 = p.2) : cZ ≃ cZ where
  toFun := dfC q0 K
  invFun := dfC q0 K.symm
  left_inv := qDG q0 K hK
  right_inv := by
    have hsymm (p : e8) : (K.symm p).2 = p.2 := by
      have h := congrArg Prod.snd (K.apply_symm_apply p)
      simpa only [hK] using h
    exact qDG q0 K.symm hsymm
private theorem qDH (q0 : aZ)
    (K : Qg ICollar ICollar e8 e8 ∞)
    {x : cZ} (hx : x ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (dfC q0 K) x := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp [cZ]⟩
  have hn : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y : cZ => ‖y‖) x :=
    (contDiffAt_norm ℝ hx).contMDiffAt
  have hi : ContMDiffAt (𝓡 3) ICollar ∞
      (fun y => (bDK q0 y, ‖y‖)) x :=
    (myw q0 hx).prodMk hn
  have hk : ContMDiffAt (𝓡 3) ICollar ∞
      (fun y => K (bDK q0 y, ‖y‖)) x :=
    K.contMDiff.contMDiffAt.comp x hi
  have hq : ContMDiffAt (𝓡 3) (𝓡 2) ∞
      (fun y => (K (bDK q0 y, ‖y‖)).1) x :=
    contMDiff_fst.contMDiffAt.comp x hk
  have hv : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (fun y => (K (bDK q0 y, ‖y‖)).1.1) x :=
    contMDiff_coe_sphere.contMDiffAt.comp x hq
  exact hn.smul hv
private theorem qDI {f : aZ → aZ}
    (D : cgm f) (q0 : aZ) {a b : ℝ} (hab : a < b)
    {x : cZ} (hx : ‖x‖ ≤ a) :
    dfC q0 (d8g D a b) x = D.isometry x := by
  rw [dfC, lnF D hab _ hx]
  change ‖x‖ • D.isometry (bDK q0 x).1 = D.isometry x
  rw [← D.isometry.map_smul, qDE]
noncomputable def eZu {f : aZ → aZ}
    (D : cgm f) (q0 : aZ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    Qg (𝓡 3) (𝓡 3) cZ cZ ∞ := by
  let K := d8g D a b
  have hK (p : e8) : (K p).2 = p.2 := rfl
  let e := z5I q0 K hK
  have hinv {x : cZ} (hx : ‖x‖ ≤ a) : e.symm x = D.isometry.symm x := by
    have hn : ‖e.symm x‖ = ‖x‖ := j9L q0 K.symm x
    have cQ : ‖e.symm x‖ ≤ a := by rw [hn]; exact hx
    have yI : D.isometry (e.symm x) = x :=
      (qDI D q0 hab cQ).symm.trans (e.apply_symm_apply x)
    have h := congrArg D.isometry.symm yI
    simpa only [D.isometry.symm_apply_apply] using h
  refine {
    toEquiv := e
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · intro x
    by_cases hx : x = 0
    · subst x
      apply D.isometry.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : cZ) ha] with y hy
      exact qDI D q0 hab (mem_ball_zero_iff.mp hy).le
    · exact qDH q0 K hx
  · intro x
    by_cases hx : x = 0
    · subst x
      have hlin : ContDiff ℝ ∞ D.isometry.symm :=
        D.isometry.symm.toContinuousLinearEquiv.contDiff
      apply hlin.contMDiff.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : cZ) ha] with y hy
      exact hinv (mem_ball_zero_iff.mp hy).le
    · exact qDH q0 K.symm hx
@[simp] theorem z5J {f : aZ → aZ}
    (D : cgm f) (q0 : aZ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (x : cZ) :
    eZu D q0 ha hab x =
      ‖x‖ • (D.isotopy (bAx a b ‖x‖) (bDK q0 x)).1 := rfl
@[simp] theorem afwE {f : aZ → aZ}
    (D : cgm f) (q0 : aZ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    eZu D q0 ha hab 0 = 0 := qDF q0 _
@[simp] theorem z5K {f : aZ → aZ}
    (D : cgm f) (q0 : aZ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (x : cZ) :
    ‖eZu D q0 ha hab x‖ = ‖x‖ := j9L q0 _ x
@[simp] theorem afwF {f : aZ → aZ}
    (D : cgm f) (q0 : aZ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (x : cZ) :
    ‖(eZu D q0 ha hab).symm x‖ = ‖x‖ := j9L q0 _ x
theorem z5L {f : aZ → aZ}
    (D : cgm f) (q0 : aZ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {x : cZ} (hx : b ≤ ‖x‖) :
    eZu D q0 ha hab x = ‖x‖ • (f (bDK q0 x)).1 := by
  rw [z5J, esX hab hx, D.ie6]
theorem qDJ {f : aZ → aZ}
    (D : cgm f) (q0 q : aZ) {a b r : ℝ}
    (ha : 0 < a) (hab : a < b) (hr : b ≤ r) :
    eZu D q0 ha hab (r • q.1) = r • (f q).1 := by
  have hrpos : 0 < r := ha.trans_le (hab.le.trans hr)
  have hn : ‖r • q.1‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos,
      mem_sphere_zero_iff_norm.mp q.2, mul_one]
  rw [z5L D q0 ha hab (by rw [hn]; exact hr), hn,
    j9x q0 q hrpos]
end PoincareMT.M74
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahm
open M74 M25.abJ
variable {A : l5.{u}} (B : ahm A)
  (d : Qg (𝓡 3) (𝓡 3) A.carrier aBi ∞)
theorem qDu :
    B.bpm d '' (univ ×ˢ {0}) =
      B.aDb d '' (B.map '' sphere (0 : cZ) (3 / 2)) := by
  ext y
  constructor
  · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
    have hs0 : s = 0 := hs
    subst s
    refine ⟨B.map ((3 / 2 : ℝ) • q.1), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp q.2]
      norm_num
    · norm_num [bpm, c4b, ccJ, brE]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    let q : aZ := ⟨(2 / 3 : ℝ) • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp hx]
      norm_num⟩
    refine ⟨(q, 0), ⟨mem_univ _, mem_singleton 0⟩, ?_⟩
    norm_num [bpm, c4b, ccJ, brE, q, smul_smul]
theorem z5k (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    B.bpm d (q, s) ∈
      B.aDb d '' (B.map '' Metric.closedBall (0 : cZ) (3 / 2))ᶜ := by
  have hs1 : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have ht := j9B hs1
  have hh : 1 / 2 < ccJ s :=
    (lt_div_iff₀ (by linarith [hs.1] : 0 < 2 + s)).mpr (by linarith [hs.1])
  have hn : ‖(1 + ccJ s) • q.1‖ = 1 + ccJ s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]),
      mem_sphere_zero_iff_norm.mp q.2, mul_one]
  apply mem_image_of_mem
  apply (B.z5l (by norm_num) (mem_ball_zero_iff.mpr ?_)).mpr
  · change 3 / 2 < ‖(1 + ccJ s) • q.1‖
    rw [hn]
    linarith
  · change ‖(1 + ccJ s) • q.1‖ < 2
    rw [hn]
    linarith [ht.2]
theorem z5m {δ : ℝ}
    (D : aY1 (B.bpm d) δ) :
    D.inside = B.aDb d ''
      (B.map '' Metric.closedBall (0 : cZ) (3 / 2))ᶜ := by
  let U := (B.aDb d) ''
    ((B.map '' ball (0 : cZ) (3 / 2)) \ {B.map 0})
  let V := (B.aDb d) '' (B.map '' Metric.closedBall (0 : cZ) (3 / 2))ᶜ
  let S := B.bpm d '' (univ ×ˢ {0})
  have hU : IsOpen U := B.qDs d (by norm_num)
  have hV : IsOpen V := B.z5n d (by norm_num) (by norm_num)
  have hUV : Disjoint U V := B.z5o d (by norm_num)
  have hcover : U ∪ V = Sᶜ := by
    rw [show S = B.aDb d '' (B.map '' sphere (0 : cZ) (3 / 2)) from
      B.qDu d]
    exact B.qDv d (by norm_num) (by norm_num)
  have hins : D.inside ⊆ U ∪ V := by
    rw [hcover]
    intro x hx hxs
    exact Set.disjoint_left.mp D.oRj hx hxs
  obtain ⟨x, hx⟩ := exists_norm_eq cZ (by norm_num : (0 : ℝ) ≤ 1)
  let q : aZ := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
  have hpV : B.bpm d (q, 1 / 2) ∈ V :=
    B.z5k d q (by norm_num)
  have hpD : B.bpm d (q, 1 / 2) ∈ D.inside := by
    apply D.d8f
    refine ⟨(q, -(1 / 2)), ⟨mem_univ _, by norm_num⟩, ?_⟩
    rw [B.j9C d D]
    norm_num
  have hDV : D.inside ⊆ V := D.fg4.isPreconnected.subset_right_of_subset_union
    hU hV hUV hins ⟨_, hpD, hpV⟩
  let T := univ \ (D.inside ∪ S)
  have hTU : T ⊆ U := by
    apply D.gya.isPreconnected.subset_left_of_subset_union hU hV hUV
    · intro y hy
      rw [hcover]
      exact fun hys => hy.2 (Or.inr hys)
    · have hnU : B.bpm d (q, -(1 / 2)) ∈ U := by
        rw [show U = B.bpm d '' (univ ×ˢ Ioo (-1) 0) from
          (B.myB d).symm]
        exact mem_image_of_mem _ ⟨mem_univ _, by norm_num⟩
      refine ⟨B.bpm d (q, -(1 / 2)), ⟨mem_univ _, ?_⟩, hnU⟩
      rintro (hD | hS)
      · exact Set.disjoint_left.mp hUV hnU (hDV hD)
      · have z5p : B.bpm d (q, -(1 / 2)) ∈ Sᶜ := by
          rw [← hcover]
          exact Or.inl hnU
        exact z5p hS
  apply subset_antisymm hDV
  intro y hy
  by_contra hyD
  have hyS : y ∈ Sᶜ := by
    rw [← hcover]
    exact Or.inr hy
  have hyT : y ∈ T := ⟨mem_univ _, fun h => h.elim hyD hyS⟩
  exact Set.disjoint_left.mp hUV (hTU hyT) hy
theorem myy {δ : ℝ}
    (D : aY1 (B.bpm d) δ) :
    D.chart '' ball (0 : cZ) D.radius = univ := by
  rw [D.ie7, B.z5m d D]
  apply eq_univ_of_forall
  intro y
  by_cases hyS : y ∈ B.bpm d '' (univ ×ˢ {0})
  · obtain ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩ := hyS
    have hs0 : s = 0 := hs
    subst s
    exact Or.inr ⟨(q, 0), ⟨mem_univ _, by norm_num⟩, by simp⟩
  · rw [B.qDu d] at hyS
    have j9D : y ∈ B.aDb d ''
        ((B.map '' ball (0 : cZ) (3 / 2)) \ {B.map 0}) ∪
        B.aDb d '' (B.map '' Metric.closedBall (0 : cZ) (3 / 2))ᶜ := by
      rw [B.qDv d (by norm_num) (by norm_num)]
      exact hyS
    rcases j9D with hyU | hyV
    · rw [← B.myB d] at hyU
      obtain ⟨p, hp, rfl⟩ := hyU
      right
      refine ⟨(p.1, -p.2), ⟨mem_univ _, by constructor <;> linarith [hp.2.1, hp.2.2]⟩, ?_⟩
      rw [B.j9C d D]
      simp
    · exact Or.inl hyV
end PoincareMT.ahm
end
