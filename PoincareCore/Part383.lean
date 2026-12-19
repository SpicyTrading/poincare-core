/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.SetTheory.Cardinal.NatCard
import PoincareCore.Part378
import PoincareCore.Part377
import PoincareCore.Part379
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => PartialDiffeomorph
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => IsManifold
local notation:max "Qi" => Diffeomorph
local notation:max "Qj" => IsCompact
local notation:max "Qk" => IntervalIntegrable
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => DiscreteTopology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem xEt {f k g : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ ∞ f x) (hk : ContDiffAt ℝ ∞ k x)
    (hg : ContDiffAt ℝ ∞ g x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f y - g y) x‖ ≤
      ‖iteratedFDeriv ℝ j (fun y => f y - k y) x‖ +
        ‖iteratedFDeriv ℝ j (fun y => k y - g y) x‖ := by
  change ‖iteratedFDeriv ℝ j (f - g) x‖ ≤
    ‖iteratedFDeriv ℝ j (f - k) x‖ + ‖iteratedFDeriv ℝ j (k - g) x‖
  rw [iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast le_top))
      (hg.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast le_top))
      (hk.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_sub_apply (hk.of_le (by exact_mod_cast le_top))
      (hg.of_le (by exact_mod_cast le_top))]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _
theorem xCT
    {g0 : k5} (standard : agj g0)
    {theta A v gamma : ℝ} (lX : theta < 1) (hA : 0 < A) (jUj : v ≤ theta)
    {z : cZ}
    (N : a6W standard.atlas standard.flow v gamma z
      (Icc (-v * (standard.flow.connection v).aF z) 0))
    (E : d9 (standard.flow.metric v)) (oQ : E.epsilon = 2 * gamma)
    (hmap : E.cO = N.patch.coordinate)
    (hsource : E.carrier ⊆ g0.metric.ball 0 A) :
    ∃ adu delta : ℝ, 0 < adu ∧ 0 < delta ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5), HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      ∀ (comparison : atT F S A eta e initial.chart)
        (hh : 0 < F.parameters.h t) (s H c : ℝ), s ∈ Icc 0 theta →
      Icc 0 s ⊆ J → |s - v| < delta →
      |H - (standard.flow.connection v).aF z| < delta → |c| < delta →
      0 < H ∧ ∃ lB : MapsTo (fun u : ℝ => s + u / H) (Icc (-H * s) 0) J,
        aiP (3 * gamma) (Icc (-H * s) 0)
          (dUO e initial comparison hh E s H c lB) := by
  let q := (standard.flow.connection v).aF z
  have hq : 0 < q := N.ahx
  have kN : 0 < gamma := N.epsilon_pos
  let T := (theta + 1) / 2
  have hT : 0 < T := by dsimp only [T]; linarith only [N.agF.1, jUj]
  have ct4 : theta < T := by dsimp only [T]; linarith only [lX]
  have hT1 : T < 1 := by dsimp only [T]; linarith only [lX]
  have hI : Icc 0 T ⊆ Ico 0 standard.flow.base.lifetime := by
    intro w hw
    refine ⟨hw.1, ?_⟩
    rw [standard.aNY]
    exact hw.2.trans_lt hT1
  let G : bY 3 cZ (Icc 0 T) := {
    metric := standard.flow.metric
    connection := standard.flow.connection
    interval := ordConnected_Icc
    nontrivial := ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, hT.ne⟩
    smooth := standard.flow.base.flow.smooth.mono (prod_mono hI Subset.rfl)
    equation := fun w hw y a b =>
      (standard.flow.base.flow.equation w (hI hw) y a b).mono hI }
  have hv : v ∈ Icc 0 T := ⟨N.agF.1, jUj.trans ct4.le⟩
  have acg : aiP gamma (Icc (-v * q) 0)
      (fun u p a b => q *
        oP (G.metric (v + u / q)) E.cO p a b) := by
    rw [hmap]
    exact N.close
  let L := q + 1
  have hL : 0 < L := by dsimp only [L]; linarith only [hq]
  obtain ⟨kappa, aaS, zQ⟩ :=
    xEu kN (L * T)
  obtain ⟨delta, hdelta, aZq⟩ := xBv
    hT kN G E oQ hv hq acg (half_pos aaS)
  let m := Nat.floor (3 * gamma)⁻¹
  have hm : m ≤ Nat.floor E.epsilon⁻¹ := by
    apply Nat.floor_mono
    apply inv_anti₀ E.epsilon_pos
    rw [oQ]
    linarith only [kN]
  obtain ⟨lZz, afeU, aar⟩ := pJH
    standard lX hA hL E hsource m hm
  let adu := min (1 / ((m : ℝ) + 1)) (kappa / (2 * lZz))
  have aqQ : 0 < adu := lt_min (by positivity) (div_pos aaS (by positivity))
  refine ⟨adu, delta, aqQ, hdelta, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh auU comparison hh
    s H c hs hJ hsv hHq hc
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ct4.le⟩
  obtain ⟨hH, hHL, hdom, href⟩ := aZq s hsT H c hsv hHq hc
  have gH5 (u : ℝ) (hu : u ∈ Icc (-H * s) 0) : s + u / H ∈ Icc 0 s := by
    obtain ⟨w, hw, _, lB⟩ := pKF hH hs.1 hu
    rw [lB]
    exact ⟨mul_nonneg hs.1 hw.1, by nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hw.2)]⟩
  have lB : MapsTo (fun u : ℝ => s + u / H) (Icc (-H * s) 0) J :=
    fun u hu => hJ (gH5 u hu)
  have eVc : eta ≤ 1 / ((m : ℝ) + 1) := auU.trans (min_le_left _ _)
  have ad7 : lZz * eta ≤ kappa / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * lZz)).mp
      (auU.trans (min_le_right _ _))
    nlinarith only [h]
  have zL := aar F z5 S hS t hT hn i J U e initial eta jh eVc
    comparison hh
  cases z5
  cases hS
  let B := dUO e initial comparison hh E s H c lB
  have aHj := xEv e initial comparison hh E s H c lB
    hsource (fun r hr => hdom r ⟨hr.1.le, hr.2.le⟩)
  have yJ := xEw e initial comparison hh E s H c
    lB hsource hdom m (fun u hu => zL (s + u / H) (lB hu)
      ((gH5 u hu).2.trans hs.2) H hH hHL)
  refine ⟨hH, lB, aHj, 6 * gamma ^ 2, ?_, ?_⟩
  · nlinarith only [sq_pos_of_pos kN]
  · intro u hu z0 hz0
    obtain ⟨w, hw, hueq, xEx⟩ := pKF hH hs.1 hu
    have ref := href w hw
    dsimp only at ref
    rw [← hueq] at ref
    let D : abl := fun p a b => H * awJ 1 c
      (oP (standard.flow.metric (s * w)) E.cO) p a b
    let C := eU4 u (-q * v * (1 - w)) (fun p a b => q *
      awJ 1 c
        (oP (standard.flow.metric (v * w)) E.cO) p a b)
    obtain ⟨bPr, xEy, xEz⟩ := ref
    change akJ (3 * gamma) C at bPr
    let linear : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun p =>
      let A : V →L[ℝ] E₃ := mfderiv Ic (𝓡 3) E.cO p
      let M : E₃ →L[ℝ] E₃ →L[ℝ] ℝ :=
        (standard.flow.metric (s * w)).inner (E.cO p)
      H • M.bilinearComp A A
    have z8 : akJ E.epsilon (fun p a b => linear p a b) :=
      (b2g
        (standard.flow.metric (s * w)) E.acz).const_mul
    have cYD : akJ (3 * gamma) D :=
      jUb (fun r hr => hdom r ⟨hr.1.le, hr.2.le⟩) linear z8
    have huT : u ∈ Icc (-(L * T)) 0 := by
      refine ⟨?_, hu.2⟩
      have hprod : H * s ≤ L * T := mul_le_mul hHL hsT.2 hs.1 hL.le
      linarith only [hu.1, hprod]
    apply zQ u huT (B u) C (aHj u hu) bPr xEy ?_ z0 hz0
    intro p r hr j hj a b
    have hpoint : (0, r) ∈ (chartAt E₂ p).target ×ˢ
        Ioo (-(3 * gamma)⁻¹) (3 * gamma)⁻¹ := by
      refine ⟨?_, hr⟩
      rw [bfL]
      trivial
    have hnhds := ((chartAt E₂ p).open_target.prod isOpen_Ioo).mem_nhds hpoint
    have hf := (aHj u hu p a b).contDiffAt hnhds
    have hk := (cYD p a b).contDiffAt hnhds
    have hg := (bPr p a b).contDiffAt hnhds
    have adp := xEt hf hk hg j
    have he1 := yJ u hu p r ⟨hr.1.le, hr.2.le⟩ j hj a b
    rw [xEx] at he1
    have he2 := xEz p r hr j hj a b
    exact adp.trans (add_le_add (he1.trans ad7) he2 |>.trans
      (by linarith only [aaS]))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je
theorem xu0 {g0 : k5}
    (standard : agj g0) {theta Lambda : ℝ}
    (aWv : 0 ≤ theta) (lX : theta < 1) (aA9 : 1 < Lambda) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc 0 theta, ∀ v ∈ Icc 0 theta,
      |s - v| < delta → ∀ x : cZ, ∀ w : TangentSpace (𝓡 3) x,
        (standard.flow.metric s).cV x w ≤
          Lambda * (standard.flow.metric v).cV x w ∧
        (standard.flow.metric v).cV x w ≤
          Lambda * (standard.flow.metric s).cV x w := by
  obtain ⟨K, hK, hbound⟩ := lXc standard aWv lX
  refine ⟨Real.log Lambda / K, div_pos (Real.log_pos aA9) hK, ?_⟩
  intro s hs v hv iJ x w
  have hexp : Real.exp (K * |s - v|) ≤ Lambda := by
    calc
      _ ≤ Real.exp (Real.log Lambda) := Real.exp_le_exp.mpr (by
        have h := (le_div_iff₀ hK).mp iJ.le
        nlinarith only [h])
      _ = Lambda := Real.exp_log (zero_lt_one.trans aA9)
  refine ⟨(hbound v hv s hs x w).trans
    (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)), ?_⟩
  have h := hbound s hs v hv x w
  rw [abs_sub_comm v s] at h
  exact h.trans (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
theorem pHm {g0 : k5}
    (standard : agj g0) {theta A v : ℝ}
    (lX : theta < 1) (hA : 0 < A) (hv : v ∈ Icc 0 theta)
    (N : nJ (standard.flow.metric v))
    (aeS : N.connection = standard.flow.connection v)
    (hsource : N.carrier ⊆ g0.metric.ball 0 A) :
    ∃ adu delta : ℝ, 0 < adu ∧ 0 < delta ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5), HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      ∀ (comparison : atT F S A eta e initial.chart)
        (_hh : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J),
      s ≤ theta → |s - v| < delta →
      let q := aXu e initial comparison s hs
      let Q := (F.parameters.h t)⁻¹ ^ 2
      ∃ H : nJ (F.metric (t + s / Q)),
        H.epsilon = N.epsilon ∧ H.aan = N.aan ∧
        H.connection = F.connection (t + s / Q) ∧
        H.core = q '' N.core ∧ H.carrier = q '' N.carrier := by
  have chM : v ∈ Ico 0 standard.flow.base.lifetime := by
    rw [standard.aNY]
    exact ⟨hv.1, hv.2.trans_lt lX⟩
  have m5 (x : cZ) (w : TangentSpace (𝓡 3) x) :
      0 ≤ N.connection.e4 x w w := by
    rw [aeS]
    exact M04.c0D (standard.flow.connection v) x
      (standard.bk5 v chM x) w
  obtain ⟨Lambda, aA9, nu, hnu, hcap⟩ := pHn N
    (standard.complete v chM) m5
  let L := Real.sqrt Lambda
  have hL : 1 < L := by
    simpa only [Real.sqrt_one] using (Real.sqrt_lt_sqrt (by norm_num) aA9)
  have alq : 0 < L := zero_lt_one.trans hL
  have bOR : L * L = Lambda := Real.mul_self_sqrt (zero_lt_one.trans aA9).le
  obtain ⟨pHo, xu1, dEY⟩ :=
    xu0 standard (hv.1.trans hv.2) lX hL
  obtain ⟨gHE, b0r, c2P, b0s, aVy⟩ :=
    jTB standard lX hA hnu
  obtain ⟨jTC, jTD, lXm, dUK, xu2⟩ :=
    pHp standard lX hA hv N.j9
      (N.baK.trans aeS) (N.aoh.trans hsource)
  obtain ⟨ivO, dmX, fmZ, fLv, xu3⟩ :=
    pHp standard lX hA hv N.tZ
      (N.bq1.trans aeS) (N.aEz.trans hsource)
  have j4 : 0 < L ^ 2 - 1 := by nlinarith only [hL]
  have eLe : 0 < L⁻¹ := inv_pos.mpr alq
  have xu4 : L⁻¹ < 1 := (inv_lt_one₀ alq).mpr hL
  have jG : 0 < 1 - L⁻¹ ^ 2 := by nlinarith only [eLe, xu4]
  let adu := min (min gHE jTC) (min ivO (min (L ^ 2 - 1) (1 - L⁻¹ ^ 2)))
  let delta := min (min b0r jTD) (min dmX pHo)
  refine ⟨adu, delta, lt_min (lt_min c2P lXm)
    (lt_min fmZ (lt_min j4 jG)),
    lt_min (lt_min b0s dUK) (lt_min fLv xu1), ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh aqQ comparison hh s hs hst iJ
  have xu5 : eta ≤ gHE := aqQ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have xu6 : eta ≤ jTC := aqQ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have lXn : eta ≤ ivO := aqQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have gzg : eta ≤ L ^ 2 - 1 :=
    aqQ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have fJV : eta ≤ 1 - L⁻¹ ^ 2 :=
    aqQ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have eN3 : |s - v| < b0r :=
    iJ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have k5g : |s - v| < jTD :=
    iJ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have fLY : |s - v| < dmX :=
    iJ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have xu7 : |s - v| < pHo :=
    iJ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨bAV, dp0, _, xu8, lXo, _, _, lXp, lXq⟩ :=
    xu2 F z5 S hS t hT hn i J U e initial eta jh xu6 comparison hh s hs hst k5g
  obtain ⟨bP0, fVb, _, xu9, lXr, lXs, _, _, _⟩ :=
    xu3 F z5 S hS t hT hn i J U e initial eta jh lXn comparison hh s hs hst fLY
  have dUL := aVy F z5 S hS t hT hn i J U e initial eta jh xu5
    comparison hh s hs hst v hv eN3
  have dbJ : s ∈ Icc 0 theta := ⟨(comparison.choose_spec.2.2.1 s hs).1, hst⟩
  let q := aXu e initial comparison s hs
  let Q := (F.parameters.h t)⁻¹ ^ 2
  have hQ : 0 < Q := sq_pos_of_pos (inv_pos.mpr hh)
  let g' := aEY (F.metric (t + s / Q)) Q hQ
  let D' := byK (F.metric (t + s / Q))
    (F.connection (t + s / Q)) Q hQ
  let lXt : d9 g' := bAV.cJC Q hQ
  let pHq : d9 g' := bP0.cJC Q hQ
  let : CompactSpace (F.slice (t + s / Q)).carrier :=
    isCompact_univ_iff.mp (F.aLV _ (e.afN ⟨s, hs, rfl⟩))
  have aWh : q.source = F.n5.metric.ball 0 A :=
    ddz e initial comparison s hs
  have xva : lXt.connection = D' :=
    congrArg (fun D => M13.aol D Q hQ) xu8
  have xvb : pHq.connection = D' :=
    congrArg (fun D => M13.aol D Q hQ) xu9
  have aMn : lXt.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) =
      q '' N.j9.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) :=
    lXq _ _ (by rw [N.afa]) (by
      rw [N.afa]
      have h := inv_pos.mpr N.epsilon_pos
      linarith)
  cases z5
  cases hS
  have acM (x : cZ) (hx : x ∈ N.carrier) :
      |D'.aF (q x) - N.connection.aF x| ≤ nu ∧
      |aje g' D' (q x) - aje (standard.flow.metric v)
        N.connection x| ≤ nu ∧
      |(D'.laplacian D'.aF (q x) + 2 * D'.z6 (q x)) -
        (N.connection.laplacian N.connection.aF x +
          2 * N.connection.z6 x)| ≤ nu := by
    have aWX : ‖(D'.aF (q x), aje g' D' (q x),
        D'.laplacian D'.aF (q x) + 2 * D'.z6 (q x)) -
        (N.connection.aF x,
          aje (standard.flow.metric v) N.connection x,
          N.connection.laplacian N.connection.aF x +
            2 * N.connection.z6 x)‖ ≤ nu := by
      rw [aeS,
        xvc e initial comparison hh s hs (hsource hx)]
      exact dUL x (hsource hx)
    exact ⟨(norm_fst_le _).trans aWX, (norm_fst_le _).trans ((norm_snd_le _).trans aWX),
      (norm_snd_le _).trans ((norm_snd_le _).trans aWX)⟩
  have azZ (x : cZ) (hx : x ∈ q.source)
      (w : TangentSpace (𝓡 3) x) :
      g'.cV (q x) (mfderiv (𝓡 3) (𝓡 3) q x w) ≤
          Lambda * (standard.flow.metric v).cV x w ∧
        (standard.flow.metric v).cV x w ≤
          Lambda * g'.cV (q x) (mfderiv (𝓡 3) (𝓡 3) q x w) := by
    have aar := pHr e initial comparison hh jh alq
      gzg fJV s hs (aWh ▸ hx) w
    have htime := dEY s dbJ v hv xu7 x w
    constructor
    · calc
        _ ≤ L * (standard.flow.metric s).cV x w := aar.1
        _ ≤ L * (L * (standard.flow.metric v).cV x w) :=
          mul_le_mul_of_nonneg_left htime.1 alq.le
        _ = _ := by rw [← mul_assoc, bOR]
    · calc
        _ ≤ L * (standard.flow.metric s).cV x w := htime.2
        _ ≤ L * (L * g'.cV (q x) (mfderiv (𝓡 3) (𝓡 3) q x w)) :=
          mul_le_mul_of_nonneg_left aar.2 alq.le
        _ = _ := by rw [← mul_assoc, bOR]
  obtain ⟨H, hHe, hHC, _, bk8, _, ivH, _, _, _, _⟩ :=
    hcap g' D' q.toOpenPartialHomeomorph q.contMDiffOn_toFun q.contMDiffOn_invFun
      (by change N.carrier ⊆ q.source; rw [aWh]; exact hsource)
      (fun x hx w => (azZ x hx w).1) (fun x hx w => (azZ x hx w).2)
      acM lXt pHq (dp0.trans N.afa)
      (fVb.trans N.aA0) xva xvb lXo lXr
      (by rw [N.ar5]; exact lXs) lXp aMn
  obtain ⟨K, hKe, hKC, hKD, ebZ, bXU⟩ :=
    pHs (F.metric (t + s / Q)) (F.connection (t + s / Q)) hQ H
  exact ⟨K, hKe.trans hHe, hKC.trans hHC, hKD, ebZ.trans bk8, bXU.trans ivH⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (t : ℕ → ℝ)
  (ht : ∀ k, t k ∈ (history k).generalized.interval)
  (x : ∀ k, ((history k).generalized.slice (t k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (t k)).aF
    ((history k).history.forward (t k) (ht k) (x k)))
  (alf : Tendsto (fun k => ((F k).connection (t k)).aF
    ((history k).history.forward (t k) (ht k) (x k))) atTop atTop)
local notation "V" => aDa F W history t ht x al4 alf
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history t ht x al4 alf)
  (acV H))
private local instance afjk : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afjl : Qe
    (Qa ℝ (Fin 3)) G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afjm : Qh (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
theorem xPN
    (hfinite : H ≠ ⊤) (rho : ℕ → ℕ) (jD : StrictMono rho)
    {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (sources : ∀ R : ℝ, 0 < R → ∀ err : ℝ, 0 < err →
      let U := (G.limit.flow.metric 0).ball G.limit.base R
      ∀ᶠ k : ℕ in atTop, U ⊆ G.exhaustion.space (rho k) ∧
        ∃ b : ℝ, b < -T ∧
          ∃ E : rJ (F (G.subsequence (rho k))) G.limit.rS
              (t (G.subsequence (rho k))) ((V).scale (G.subsequence (rho k)))
              (Icc b 0) U,
            (∀ s (_hs : s ∈ Icc (-H.toReal) 0)
              (hsG : s ∈ Icc (-G.exhaustion.time (rho k)) 0)
              (hsE : s ∈ Icc b 0), ∀ z ∈ U,
                E.forward s hsE z = (history (G.subsequence (rho k))).history.forward
                  (t (G.subsequence (rho k)) + s / (V).scale (G.subsequence (rho k)))
                  (bei G (rho k) s hsG)
                  ((G.embedding (rho k)).forward s hsG z)) ∧
            (∀ s hs z, z ∈ U →
              |((F (G.subsequence (rho k))).connection
                (t (G.subsequence (rho k)) +
                  s / (V).scale (G.subsequence (rho k)))).iQ
                  (E.forward s hs z)| ≤ B * (V).scale (G.subsequence (rho k))) ∧
            (∀ s hs z, z ∈ U →
              ((F (G.subsequence (rho k))).connection
                (t (G.subsequence (rho k)) +
                  s / (V).scale (G.subsequence (rho k)))).agn
                  (E.forward s hs z) ≤ err * (V).scale (G.subsequence (rho k)))) :
    cu5
      (bJA V (G.subsequence ∘ rho)
        (G.ahP.comp jD)) T := by
  let : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
  refine ⟨B, hB, fun A hA err zL => ?_⟩
  have w7 := jD.tendsto_atTop.eventually
    (G.pt7 A hA)
  filter_upwards [sources (2 * A) (by positivity) err zL, w7] with k hk hcap
  obtain ⟨oD, b, hb, E, hmap, hnorm, abH⟩ := hk
  let U := (G.limit.flow.metric 0).ball G.limit.base (2 * A)
  have hU : IsOpen U := M04.bcl _ _ _
  let e0 := (G.embedding (rho k)).restrict (Subset.refl _) oD
  have zero : (0 : ℝ) ∈ Icc (-G.exhaustion.time (rho k)) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 (rho k)).le, le_rfl⟩
  have aMu : ∀ s (hs : s ∈ Icc (-G.exhaustion.time (rho k)) 0)
      (hsE : s ∈ Icc b 0), ∀ z ∈ U,
        E.forward s hsE z = (history (G.subsequence (rho k))).history.forward
          (t (G.subsequence (rho k)) + s / (V).scale (G.subsequence (rho k)))
          (((history (G.subsequence (rho k))).generalized.aXf _).mp
            ⟨e0.forward s hs z⟩) (e0.forward s hs z) := by
    intro s hs hsE z hz
    have hdomain := G.exhaustion.afN (rho k) hs
    rw [chS hfinite] at hdomain
    exact hmap s ⟨hdomain.1.le, hdomain.2⟩ hs hsE z hz
  have captured : ∀ y ∈ (V).aj2 (G.subsequence (rho k)) A,
      ∃ z ∈ U, e0.aaF 0 zero z =
        (⟨t (G.subsequence (rho k)), y⟩ :
          (history (G.subsequence (rho k))).generalized.point) := by
    intro y hy
    obtain ⟨z, hz, hzero, hpoint⟩ := hcap y hy
    exact ⟨z, hz.1, hpoint⟩
  exact jTv.mpr
    (xO7 F W history t ht x al4 alf
      (G.subsequence (rho k)) hT hb hU E e0 zero aMu hnorm abH captured)
theorem xyb
    {D : aew.{u}} (hdec : fmS D)
    {rho : ℕ → ℕ} (jD : StrictMono rho) {T : ℝ}
    (abo : cTm D < ENNReal.ofReal T)
    (abC : cu5 (bJA D rho jD) T) :
    False := by
  have hT : 0 < T := ENNReal.ofReal_pos.mp (bot_le.trans_lt abo)
  have hmem : ENNReal.ofReal T ∈ fXm
      (bJA D rho jD) := by
    intro t _ht htT
    apply lW5 abC
    exact ((ENNReal.ofReal_lt_ofReal_iff hT).mp htT).le
  have hle : ENNReal.ofReal T ≤ cTm
      (bJA D rho jD) := le_sSup hmem
  rw [xtM hdec jD] at hle
  exact (not_lt_of_ge hle) abo
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
local notation "V" => aDa F W history zG ajo
  ajD al4 alf
variable {J : Set ℝ} (G : ab9
  (aDa F W history zG ajo ajD al4 alf) J)
private local instance affH : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance affI :
    Qe (Qa ℝ (Fin 3)) G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance affJ : Qh (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
theorem xNM
    (k : ℕ) {c bXW R Bold eta : ℝ} (b2t : 0 < bXW) (_hR : 0 < R)
    (hc : c ≤ -bXW)
    (hsource : (G.limit.flow.metric 0).ball G.limit.base R ⊆ G.exhaustion.space k)
    (E : rJ (F (G.subsequence k)) G.limit.rS
      (zG (G.subsequence k)) ((V).scale (G.subsequence k)) (Icc c 0)
      ((G.limit.flow.metric 0).ball G.limit.base R))
    (hzero : ∀ x ∈ (G.limit.flow.metric 0).ball G.limit.base R,
      E.forward 0 ⟨hc.trans (neg_nonpos.mpr b2t.le), le_rfl⟩ x =
        (history (G.subsequence k)).history.forward
          (zG (G.subsequence k) + 0 / (V).scale (G.subsequence k))
          (bei G k 0
            ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩)
          ((G.embedding k).forward 0
            ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩ x))
    (baf : ∀ x ∈ (G.limit.flow.metric 0).ball G.limit.base R,
      ∀ v : Qd (𝓡 3) x,
        (G.embedding k).abL 0
            ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩ x v v ≤
          2 * (G.limit.flow.metric 0).inner x v v)
    (C : aJN V (G.subsequence k) (2 * R) bXW Bold eta) :
    ∀ s (hs : s ∈ Icc (-bXW) 0),
      ∀ x ∈ (G.limit.flow.metric 0).ball G.limit.base R,
        |((F (G.subsequence k)).connection
            (zG (G.subsequence k) + s / (V).scale (G.subsequence k))).iQ
          (E.forward s ⟨hc.trans hs.1, hs.2⟩ x)| ≤ Bold * (V).scale (G.subsequence k) ∧
        ((F (G.subsequence k)).connection
            (zG (G.subsequence k) + s / (V).scale (G.subsequence k))).agn
          (E.forward s ⟨hc.trans hs.1, hs.2⟩ x) ≤ eta * (V).scale (G.subsequence k) := by
  have htime (s : ℝ) (hs : s ∈ Icc (-bXW) 0) :
      zG (G.subsequence k) + s / (V).scale (G.subsequence k) ∈
        (history (G.subsequence k)).generalized.interval :=
    ((history (G.subsequence k)).generalized.aXf _).mp
      ⟨C.embedding.forward s hs (ajD (G.subsequence k))⟩
  have hball : IsOpen ((V).aj2 (G.subsequence k) (2 * R)) :=
    M04.bcl _ _ _
  obtain ⟨Cp, hCp, _hCpMetric⟩ := (history (G.subsequence k)).ecm
    (((V).flow (G.subsequence k)).slice ((V).base (G.subsequence k)).1)
    (zG (G.subsequence k)) ((V).scale (G.subsequence k))
    (Icc (-bXW) 0) ((V).aj2 (G.subsequence k) (2 * R))
    ordConnected_Icc hball htime C.embedding
  intro s hs x hx
  let exC : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  let jVe : (0 : ℝ) ∈ Icc (-bXW) 0 := ⟨neg_nonpos.mpr b2t.le, le_rfl⟩
  obtain ⟨y, hy, hxy⟩ := xNs
    (G.embedding k) (G.exhaustion.ak0 k) exC (G.limit.flow.metric 0)
    G.limit.base x ((V).base (G.subsequence k)) (G.ay7 k exC)
    hx hsource baf
  have hy' : y ∈ (V).aj2 (G.subsequence k) (2 * R) := hy
  have hpoint := hxy.trans (C.aL2 jVe y hy').symm
  have yI : (G.embedding k).forward 0 exC x =
      C.embedding.forward 0 jVe y := eq_of_heq (Sigma.mk.inj hpoint).2
  have yP : E.forward 0 ⟨hc.trans (neg_nonpos.mpr b2t.le), le_rfl⟩ x =
      Cp.forward 0 jVe y := by
    rw [hzero x hx, hCp 0 jVe y hy', yI]
  have hEq := ivo E Cp hs.2
    (fun _ hz => ⟨hc.trans (hs.1.trans hz.1), hz.2⟩)
    (fun _ hz => ⟨hs.1.trans hz.1, hz.2⟩) x hx y hy' yP
  rw [hEq, hCp s hs y hy',
    (history (G.subsequence k)).dqx,
    (history (G.subsequence k)).ewU]
  exact ⟨C.apC s hs y hy', C.bA1 s hs y hy'⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance afiH : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afiI :
    Qe (Qa ℝ (Fin 3)) G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance afiJ : Qh (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
noncomputable def dFl (t : ℝ) (k : ℕ) : ℝ :=
  if t ∈ Icc (-G.exhaustion.time k) 0 then t else 0
theorem fnK (t : ℝ) (k : ℕ) :
    dFl G t k ∈ Icc (-G.exhaustion.time k) 0 := by
  classical
  unfold dFl
  split_ifs with ht
  · exact ht
  · exact ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
theorem pOj (t : ℝ) (ht : t ∈ J) :
    ∀ᶠ k : ℕ in atTop, dFl G t k = t := by
  filter_upwards [G.exhaustion.bJr {t} isCompact_singleton
    (singleton_subset_iff.mpr ht)] with k hk
  exact if_pos (hk (mem_singleton t))
noncomputable def cTw (t : ℝ) (k : ℕ) : ℝ :=
  (V.base (G.subsequence k)).1 + dFl G t k / V.scale (G.subsequence k)
theorem iyd (t : ℝ) (k : ℕ) :
    cTw G t k ∈ (V.flow (G.subsequence k)).interval :=
  bei G k (dFl G t k)
    (fnK G t k)
noncomputable def exD
    (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i)) (t : ℝ) (k : ℕ) :
    Qf (𝓡 3) (𝓡 3) G.limit.rS.carrier
      ((F (G.subsequence k)).slice (cTw G t k)).carrier ∞ :=
  cCx (G.embedding k) (G.exhaustion.ak0 k)
    (R (G.subsequence k)) (dFl G t k)
    (fnK G t k) (iyd G t k)
theorem xOV
    (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i)) (t : ℝ) (k : ℕ) :
    (exD G F R t k).source = G.exhaustion.space k :=
  ddH (G.embedding k) (G.exhaustion.ak0 k)
    (R (G.subsequence k)) (dFl G t k)
    (fnK G t k) (iyd G t k)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xOY
    {ι : Type*} (F : ℕ → kW.{u}) (t Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
    {X : Type v} [Qb X] [Qe E X]
    [Qh (𝓡 3) ∞ X] [T2Space X] [T3Space X] [ConnectedSpace X]
    (h : RiemannianMetric 3 X) (D : aO h)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (bjv : (⋃ k, U k) = univ) (hcompact : ∀ j, Qj (closure (U j)))
    (p : X) (hp : ∀ j, p ∈ U j)
    (phi : ∀ k, Qf (𝓡 3) (𝓡 3) X ((F k).slice (t k)).carrier ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ι → Qf (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i j K, Qj K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ j
        ((ac3 ((F k).metric (t k)) (Q k) (hQ k)).c7
          (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ j (h.c7 (c i).symm)) atTop K)
    (x : X) (bIW : 0 < D.aF x)
    (ahJ : ∀ R : ℝ, 0 < R → ∃ j, ∀ᶠ k in atTop,
      (ac3 ((F k).metric (t k)) (Q k) (hQ k)).ball (phi k x) R ⊆ phi k '' U j)
    {epsilon C : ℝ} (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2)
    (eUN : epsilon ≤ 1 / 200) (hC : 0 < C)
    (ae8 : ∀ᶠ k in atTop,
      ajR (F k) (t k) (phi k x) epsilon C) :
    (∃ W : d9 h, W.connection = D ∧ W.epsilon = 2 * epsilon ∧
      D.aF x ≤ (4 * max 1 C) * D.aF W.center ∧
      h.edist x W.center < ENNReal.ofReal (4 * C * D.aF x ^ (-1 / 2 : ℝ))) ∨
        Qj (univ : Set X) := by
  let g := fun k => (F k).metric (t k)
  let gQ := fun k => ac3 (g k) (Q k) (hQ k)
  have ach := pFp
    gQ h D U hU hmono bjv hcompact p hp phi hsource c aJM nQ x bIW ahJ
      hepsilon cQ
  have hcap := xPj
    g Q hQ h D U hU hmono bjv hcompact p hp phi hsource c aJM nQ
      x bIW ahJ hepsilon cQ hC
  have xO := pFg
    g Q hQ h D U hU hmono bjv phi hsource c aJM nQ x bIW ahJ hC
  have aeV := pFh
    g Q hQ h D U hU hmono bjv phi hsource c aJM nQ x bIW ahJ eUN
  obtain ⟨k, ecf, b5e, lWe, lWf, lWg⟩ :=
    (ach.and (hcap.and (xO.and (aeV.and ae8)))).exists
  cases lWg with
  | b9 N hx =>
      obtain ⟨W, dET, dEU, bkS, _⟩ :=
        ecf (N.b9.rescale (Q k) (hQ k)) N.aaX hx
      refine Or.inl ⟨W, dEU, dET, ?_, ?_⟩
      · rw [bkS]
        have hA : (1 : ℝ) ≤ 4 * max 1 C := by linarith [le_max_left (1 : ℝ) C]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hA bIW.le
      · rw [bkS]
        rw [M36.baX]
        exact ENNReal.ofReal_pos.mpr (by positivity)
  | cap N he hNC _ hx =>
      obtain ⟨W, dET, dEU, _, dB2, xPV, _⟩ := b5e N he hNC hx
      exact Or.inl ⟨W, dEU, dET, dB2, xPV⟩
  | component N hx => exact Or.inr (lWe ((F k).connection (t k)) N hx)
  | round N hx => exact Or.inr (lWf ((F k).connection (t k)) N hx)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aKp
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem xnk
    {a b c : ℝ} (hac : a < c) (hcb : c ≤ b)
    (F0 : bY n M (Icc a c)) (F1 : bY n M (Ioc a b))
    (d7 : ∀ t ∈ Ioc a c, F0.metric t = F1.metric t) :
    ∃ G : bY n M (Icc a b),
      (∀ t ∈ Icc a c, G.metric t = F0.metric t) ∧
      (∀ t ∈ Ioc a b, G.metric t = F1.metric t) := by
  classical
  let g (t : ℝ) := if t ≤ a then F0.metric t else F1.metric t
  let D (t : ℝ) : aO (g t) := by
    dsimp only [g]
    split_ifs
    · exact F0.connection t
    · exact F1.connection t
  have hg0 (t : ℝ) (ht : t ∈ Icc a c) : g t = F0.metric t := by
    dsimp only [g]
    split_ifs with hta
    · rfl
    · exact (d7 t ⟨lt_of_not_ge hta, ht.2⟩).symm
  have hg1 (t : ℝ) (ht : t ∈ Ioc a b) : g t = F1.metric t :=
    if_neg (not_le_of_gt ht.1)
  have asQ {g₀ g₁ : RiemannianMetric n M} (D₀ : aO g₀)
      (D₁ : aO g₁) (heq : g₀ = g₁) (x : M)
      (v w : Qd (𝓡 n) x) : D₀.e4 x v w = D₁.e4 x v w := by
    subst g₁
    have h := D₀.bgB D₁ (f := id) isOpen_univ
        contMDiff_id.contMDiffOn
        (fun _ _ _ _ => by simp only [mfderiv_id]; rfl)
        (mem_univ x) v w
    simp only [mfderiv_id] at h
    convert h using 1
    rfl
  have k8j : RiemannianMetric.ahF g (Icc a c) := by
    apply F0.smooth.congr
    intro p hp
    rw [hg0 p.1 hp.1]
  have h7n : RiemannianMetric.ahF g (Ioc a b) := by
    apply F1.smooth.congr
    intro p hp
    rw [hg1 p.1 hp.1]
  have hsmooth : RiemannianMetric.ahF g (Icc a b) := by
    intro p hp
    by_cases hpa : p.1 ≤ a
    · have hpc : p.1 < c := hpa.trans_lt hac
      apply (k8j p ⟨⟨hp.1.1, hpc.le⟩, hp.2⟩).mono_of_mem_nhdsWithin
      have hn : ∀ᶠ q : ℝ × M in 𝓝 p, q.1 < c :=
        continuous_fst.continuousAt.eventually (Iio_mem_nhds hpc)
      filter_upwards [self_mem_nhdsWithin,
        Filter.Eventually.filter_mono nhdsWithin_le_nhds hn] with q hq hqc
      exact ⟨⟨hq.1.1, hqc.le⟩, hq.2⟩
    · have hap : a < p.1 := lt_of_not_ge hpa
      apply (h7n p ⟨⟨hap, hp.1.2⟩, hp.2⟩).mono_of_mem_nhdsWithin
      have hn : ∀ᶠ q : ℝ × M in 𝓝 p, a < q.1 :=
        continuous_fst.continuousAt.eventually (Ioi_mem_nhds hap)
      filter_upwards [self_mem_nhdsWithin,
        Filter.Eventually.filter_mono nhdsWithin_le_nhds hn] with q hq haq
      exact ⟨⟨haq, hq.1.2⟩, hq.2⟩
  have bVO (t : ℝ) (ht : t ∈ Icc a b) (x : M)
      (v w : Qd (𝓡 n) x) :
      HasDerivWithinAt (fun s => (g s).inner x v w)
        (-2 * (D t).e4 x v w) (Icc a b) t := by
    by_cases hta : t ≤ a
    · have afdM : t = a := le_antisymm hta ht.1
      subst t
      have hder : HasDerivWithinAt (fun s => (g s).inner x v w)
          (-2 * (F0.connection a).e4 x v w) (Icc a c) a := by
        apply (F0.equation a ⟨le_rfl, hac.le⟩ x v w).congr_of_mem
        · intro s hs
          rw [hg0 s hs]
        · exact ⟨le_rfl, hac.le⟩
      have iJ : Icc a c ∈ 𝓝[Icc a b] a := by
        filter_upwards [self_mem_nhdsWithin,
          Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hac)] with s hs hsc
        exact ⟨hs.1, hsc.le⟩
      rw [asQ (D a) (F0.connection a) (hg0 a ⟨le_rfl, hac.le⟩)]
      exact hder.mono_of_mem_nhdsWithin iJ
    · have hat : a < t := lt_of_not_ge hta
      have hder : HasDerivWithinAt (fun s => (g s).inner x v w)
          (-2 * (F1.connection t).e4 x v w) (Ioc a b) t := by
        apply (F1.equation t ⟨hat, ht.2⟩ x v w).congr_of_mem
        · intro s hs
          rw [hg1 s hs]
        · exact ⟨hat, ht.2⟩
      have iJ : Ioc a b ∈ 𝓝[Icc a b] t := by
        filter_upwards [self_mem_nhdsWithin,
          Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hat)] with s hs has
        exact ⟨has, hs.2⟩
      rw [asQ (D t) (F1.connection t) (hg1 t ⟨hat, ht.2⟩)]
      exact hder.mono_of_mem_nhdsWithin iJ
  let G : bY n M (Icc a b) :=
    { metric := g
      connection := D
      interval := ordConnected_Icc
      nontrivial := ⟨a, ⟨le_rfl, hac.le.trans hcb⟩,
        b, ⟨hac.le.trans hcb, le_rfl⟩, (hac.trans_le hcb).ne⟩
      smooth := hsmooth
      equation := bVO }
  exact ⟨G, hg0, hg1⟩
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aKp
variable {g₀ : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem xnO
    (hC : kD.{u})
    (E : amG g₀ K P slice metric T)
    [CompactSpace (slice E.kQ).carrier]
    (v : Ico E.kQ T) (x : (slice E.kQ).carrier)
    (hpos : ∀ y ∈ connectedComponent x, ∀ u w : Qd (𝓡 3) y,
      aO.afl (E.aiO.metric v.1) y u w →
        0 < (E.aiO.connection v.1).oH y u w)
    {q : (slice E.kQ).carrier} (hq : q ∈ connectedComponent x)
    (l7 : q ∈ E.aBF) :
    ∃ B s : ℝ, s < T ∧ ∀ t ∈ Ioo (max v.1 s) T, ∀ y ∈ connectedComponent x,
      (E.aiO.connection t).iQ y ≤ B := by
  by_contra hbound
  push Not at hbound
  have hfloor := xni hC E.aiO x v.2.2
    (fun t ht => ⟨v.2.1.trans ht.1, ht.2⟩) hpos hbound
  rw [E.aBF_eq] at l7
  obtain ⟨Bq, xnP⟩ := l7
  obtain ⟨s, hs, htail⟩ := hfloor (Bq + 1)
  obtain ⟨t, ht, hst, htq⟩ := xnP s hs.2
  have h := htail t ⟨hst, ht.2⟩ q hq
  linarith only [h, htq]
theorem xnQ
    (E : amG g₀ K P slice metric T)
    (v : Ico E.kQ T) (x : (slice E.kQ).carrier)
    {B s : ℝ} (hs : s < T)
    (hbound : ∀ t ∈ Ioo (max v.1 s) T, ∀ y ∈ connectedComponent x,
      (E.aiO.connection t).iQ y ≤ B) :
    connectedComponent x ⊆ E.aBF := by
  intro y hy
  rw [E.aBF_eq]
  refine ⟨9 * B, ?_⟩
  intro t0 ht0
  obtain ⟨t, ht, htT⟩ := exists_between (max_lt (max_lt v.2.2 hs) ht0)
  have hvs : max v.1 s < t := (le_max_left _ _).trans_lt ht
  have hvt : v.1 < t := (le_max_left _ _).trans_lt hvs
  refine ⟨t, ⟨v.2.1.trans hvt.le, htT⟩, (le_max_right _ _).trans_lt ht, ?_⟩
  have hscalar := (le_abs_self ((E.aiO.connection t).aF y)).trans
    (M10.cS3 (E.aiO.metric t) (E.aiO.connection t) y)
  have hnorm := hbound t ⟨hvs, htT⟩ y hy
  norm_num only [Nat.cast_ofNat, Nat.reducePow] at hscalar
  nlinarith only [hscalar, hnorm]
theorem xnR
    (hC : kD.{u})
    (E : amG g₀ K P slice metric T)
    [CompactSpace (slice E.kQ).carrier]
    (v : Ico E.kQ T) (x : (slice E.kQ).carrier)
    (hpos : ∀ y ∈ connectedComponent x, ∀ u w : Qd (𝓡 3) y,
      aO.afl (E.aiO.metric v.1) y u w →
        0 < (E.aiO.connection v.1).oH y u w)
    {q : (slice E.kQ).carrier} (hq : q ∈ connectedComponent x)
    (l7 : q ∈ E.aBF) :
    connectedComponent x ⊆ E.aBF := by
  obtain ⟨B, s, hs, hbound⟩ :=
    xnO hC E v x hpos hq l7
  exact xnQ E v x hs hbound
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xK4
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {nO : ℝ} (aqL : 0 < nO) (akr : nO ≤ p.r (Fin.last p.i)) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ nO ∧
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          a4C p nO cutoff F O →
          ∀ T : ℝ, T ∈ abg O → wO p.i ≤ T →
            ∀ x : (F.slice T).carrier,
              (F.connection T).aF x ≤ nO⁻¹ ^ 2 →
              ∃ e : rJ F (F.slice T) T 1 (Icc (-rho ^ 2) 0)
                ((F.metric T).ball x (2 * rho)),
                (∀ hs y, y ∈ (F.metric T).ball x (2 * rho) → HEq (e.forward 0 hs y) y) ∧
                ∀ s hs y, y ∈ (F.metric T).ball x (2 * rho) →
                  (F.connection (T + s / 1)).iQ (e.forward s hs y) ≤
                    rho⁻¹ ^ 2 := by
  let PA : ecb.{u} := {
    acO := P.m04.acO 3
    azp := P.m04.azp 3
    ay4 := P.m04.ay4 3
    bfE := P.m04.bfE 3
    aj0 := P.m04.aj0 3
  }
  obtain ⟨B⟩ := lVK P PA S.setup.C S.setup.eca
  obtain ⟨Bs, hBs, _hCBs, wA⟩ := xK7.{u} S.setup.C
  let A := max Bs (max 1 (aTJ S B))
  have xLa : Bs ≤ A := le_max_left _ _
  have hA : 1 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have agt : 0 < A := zero_lt_one.trans_le hA
  have hBA : aTJ S B ≤ A :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨r0, hr0, pNe, cJ1, ap3, hnext, o8, xLb⟩ :=
    xLc S.setup.C B.bo6 aqL
  let d := r0 ^ 2 / (64 * A)
  let rho := cCw A r0
  have hd : 0 < d := div_pos (sq_pos_of_pos hr0) (by positivity)
  have ddh : d ≤ r0 ^ 2 := div_le_self (sq_nonneg r0) (by linarith)
  have jD : 0 < rho := pNf hA hr0
  have l1I : rho ≤ nO := (pNg hA hr0).trans pNe
  have aed : 64 * A * r0⁻¹ ^ 2 * d ≤ 1 := by
    dsimp only [d]
    have heq : 64 * A * r0⁻¹ ^ 2 * (r0 ^ 2 / (64 * A)) = 1 := by
      field_simp [hr0.ne', agt.ne']
    exact heq.le
  obtain ⟨params⟩ := jUT S p jD
  obtain ⟨pNh, xLd, xLe, _hcommonScalar, common⟩ :=
    l0i P.towI S p hp aqL akr jD params
  let cutoff := min pNh (min (bwj p.setup.epsilon params.c r0)
    (B.delta S.setup.n5 S.constants))
  have aix : 0 < cutoff := lt_min xLd
    (lt_min (gIh p.setup.epsilon_pos params.c_pos hr0) (B.avI _ _))
  have agh : cutoff ≤ pNh := min_le_left _ _
  have xLf : cutoff ≤ bwj p.setup.epsilon params.c r0 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have xLg : cutoff ≤ B.delta S.setup.n5 S.constants :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨rho, jD, l1I, cutoff, aix, agh.trans xLe, ?_⟩
  intro F O inputs T hTO hTi x nW
  have awR : F.n5 = S.setup.n5 := by
    rw [inputs.old.alW, hp.ayk]
  have hC : F.parameters.C = S.setup.C := by rw [inputs.old.C_eq, hp.ayk]
  have gHZ : 1 / 32 ≤ wO (p.i - 1) := bro _
  have cJ0 : wO p.i = 2 * wO (p.i - 1) := by
    calc
      wO p.i = wO (p.i - 1 + 1) := by
        rw [Nat.sub_add_cancel p.i_pos]
      _ = 2 * wO (p.i - 1) := by
        unfold wO
        rw [pow_succ]
        ring
  have acR : wO (p.i - 1) < T - d := by
    rw [cJ0] at hTi
    linarith only [hTi, gHZ, ddh, xLb]
  have ko : Icc (T - d) T ⊆ abg O ∩ aOG p := by
    intro t ht
    have hlo := acR.trans_le ht.1
    have hhi := ht.2.trans_lt hTO.2
    exact ⟨⟨by linarith only [hlo, gHZ], hhi⟩,
      hlo.le, hhi.trans_le inputs.b62.2⟩
  have htime : Icc (T - d) T ⊆ F.vO :=
    fun _ ht => O.adn (ko ht).1
  have ae8 : ∀ y ∈ (F.metric T).ball x (r0 / (8 * Bs)),
      r0⁻¹ ^ 2 ≤ (F.connection T).aF y →
        ajR F T y F.parameters.epsilon S.setup.C := by
    intro y _hy tW
    simpa only [hC] using inputs.canonical T hTO (O.adn hTO) y
      (hnext.trans tW)
  have xLh := wA F T x (nO⁻¹ ^ 2) r0 S.setup.C_pos.le hr0
    nW hnext o8 ae8
  let U := (F.metric T).ball x (r0 / (8 * A))
  have hUopen : IsOpen U := isOpen_Iio.preimage
    ((M36.cnk (F.metric T)).comp
      (continuous_const.prodMk continuous_id))
  have gt6 : x ∈ U := by
    change (F.metric T).edist x x < ENNReal.ofReal (r0 / (8 * A))
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr (div_pos hr0 (by positivity))
  have xLi : U ⊆ (F.metric T).ball x (r0 / (8 * Bs)) := by
    intro y hy
    apply hy.trans_le (ENNReal.ofReal_le_ofReal ?_)
    exact div_le_div_of_nonneg_left hr0.le (by positivity) (by linarith only [xLa])
  have auz : apl F (abg O ∩ Iio T) nO :=
    fun t ht => inputs.canonical t ht.1
  have aGp : ∀ t ∈ abg O ∩
      Ico (wO (p.i - 1)) O.H,
      F.parameters.delta t ≤ B.delta S.setup.n5 S.constants := by
    intro t ht
    exact (inputs.overlap t ⟨ht.1, ht.2.1, ht.2.2.trans_le inputs.b62.2⟩).trans
      xLg
  have apU : ∀ t ∈ Ioo (T - d) T, t ∉ F.lG →
      ∀ y : (F.slice t).carrier, r0⁻¹ ^ 2 ≤ (F.connection t).aF y →
        |(F.connection t).laplacian (F.connection t).aF y +
          2 * (F.connection t).z6 y| ≤ A * (F.connection t).aF y ^ 2 := by
    intro t ht _hnot y tW
    have bOQ : 1 / (r0⁻¹ ^ 2) = r0 ^ 2 := by field_simp
    have hs : t ∈ Ico (T - 1 / (r0⁻¹ ^ 2)) T := by
      rw [bOQ]
      exact ⟨by linarith only [ht.1, ddh], ht.2⟩
    have h := iwN S B p O awR
      inputs.old.aZ0 hC ⟨hTi, hTO.2⟩ (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num; simpa only [inv_pow] using cJ1) ap3 hnext
      inputs.amQ auz aGp hs y tW
    exact h.2.2.trans (mul_le_mul_of_nonneg_right hBA (sq_nonneg _))
  obtain ⟨_caps, floor, _confine⟩ := common F O (inputs.cb3 agh)
  have hcap : ∀ t ∈ Ioc (T - d) T,
      ∀ (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
      ∀ i : Fin (F.event t hT).w6,
      ∀ y ∈ ((F.event t hT).caps i).carrier,
        4 * r0⁻¹ ^ 2 < (F.connection t).aF y := by
    intro t ht hT _ i y hy
    have hw := ko (Ioc_subset_Icc_self ht)
    have hdelta : F.parameters.delta t ≤ bwj F.parameters.epsilon params.c r0 := by
      rw [inputs.old.aaX]
      exact (inputs.overlap t hw).trans xLf
    exact (ixg F hw.1.1 params.c_pos hr0 hdelta).trans_le
      (floor t hT hw.1 hw.2.1 i y hy)
  let P44 : aqZ.{u} :=
    { curvature := P.m04, a4h := P.m13.a4h }
  obtain ⟨e, agZ, hscalar⟩ := xK8 P44 inputs.amQ
    hd.le agt hr0 aed htime U hUopen ⟨x, gt6⟩
    (fun y hy => xLh y (xLi hy)) apU hcap
  have xLj : r0 ≤ 1 / 200 := pNe.trans (akr.trans
    ((p.bd5 _).trans (p.setup.a3g.trans (min_le_left _ _))))
  have kq := xK9 P.towI inputs.amQ hr0 xLj e hscalar
  have ddG : Icc (-rho ^ 2) 0 ⊆ Icc (-d) 0 := by
    intro s hs
    exact ⟨by linarith only [hs.1, pNi hA hr0], hs.2⟩
  have ecH : (F.metric T).ball x (2 * rho) ⊆ U := by
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (pNj hA hr0))
  refine ⟨e.restrict ddG ordConnected_Icc ecH, ?_, ?_⟩
  · exact fun hs y hy => agZ (ddG hs) y (ecH hy)
  · intro s hs y hy
    exact (kq s (ddG hs) y (ecH hy)).trans
      (pNk hA hr0)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xKF
    (P : aBn.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {nO cutoff rho : ℝ} (akr : nO ≤ p.r (Fin.last p.i))
    (params : dqM S p rho)
    (ixG : cutoff ≤ 1)
    (ixH : cutoff ≤ Real.sqrt params.bXV / (2 * p.setup.epsilon))
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O)
    {T r : ℝ} {hT : 0 < T} {hTF : T ∈ F.vO} {x : (F.slice T).carrier}
    (H : cJ5 T hT hTF x r)
    (hnew : wO p.i ≤ T) (hTH : T ≤ O.H)
    {b : ℝ} (hb : b ∈ Icc (-T) 0)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hcompact : Qj (U : Set (F.slice T).carrier)) (hx : x ∈ U)
    (e : rJ F (F.slice T) T 1 (Icc b 0) U)
    (agZ : ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y)
    (aoM : b < -3 * params.bXV)
    (caps : cCv p O inputs.old params.A params.eta params.theta) :
    ∃ C : blj H.e9.geometry.toacL T
      (wO (p.i - 1))
      ((H.e9.geometry.ag2 T).identification H.center).val,
        C.barrier = aPZ p := by
  have aR9 : T ≤ wO (p.i + 1) := hTH.trans inputs.b62.2
  have hstart : 0 ≤ wO (p.i - 1) := by unfold wO; positivity
  have aj4 : wO (p.i - 1) < T := by
    have aby := (gIk p hnew aR9).1
    linarith
  have ko : Icc 0 T ⊆ H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    exact fun _ hs => hs
  have ahM : Icc (T + b) T ⊆ H.e9.history.generalized.interval := by
    apply Subset.trans _ ko
    exact Icc_subset_Icc (by linarith [hb.1]) le_rfl
  obtain ⟨K, hK, w7⟩ := xKD H.e9 U hcompact
    e ahM agZ H.agF H.center ⟨x, hx⟩ H.bfG aoM
    (show -3 * params.bXV < 0 by linarith [params.cvc])
  let Z := dFe H.e9.geometry.toacL T
    (wO (p.i - 1))
    ((H.e9.geometry.ag2 T).identification H.center).val (aPZ p)
  have beh : ∀ v ∈ Z, T - 2 * params.bXV ≤ v.1 → v ∈ K := by
    rintro v ⟨tau, kB, hbound, y, path, afT, age, aoM, rfl⟩ lB
    have abf := path.ay6 age aoM
    change (path.curve age).1 = T - age at abf
    apply w7 path aoM
    rw [abf] at lB
    linarith [params.cvc]
  apply l0v H.e9.history H.e9.geometry
    hstart aj4 ko (l0w p aR9)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (exv p).le)
  · intro tau _htau hbound y path afT
    exact pLO P p H inputs.amQ aR9 path hbound afT
  · intro t ht b2s
    by_cases aR4 : t < T - 2 * params.bXV
    · exact xKz P S p hp akr params ixG
        ixH inputs H hTH caps ht b2s aR4
    · have pMZ : T - 2 * params.bXV ≤ t := le_of_not_gt aR4
      refine ⟨K, hK, ?_, K, hK, (T - t) / 2, by linarith [ht.2], ?_⟩
      · intro v hv hvt
        exact beh v hv (hvt.symm ▸ pMZ)
      · intro v hv hvt
        exact beh v hv (pMZ.trans hvt.1)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem lW4
    {C : agd} (p : afC C)
    {F : kW.{u}} (O : adG F) {base Q T : ℝ}
    (hbase : base ∈ Ico (wO p.i) O.H)
    (hT : 0 ≤ T) (hQ : 64 * (T + 1) ≤ Q) :
    Icc (base - T / Q) base ⊆ F.vO := by
  have a3W : 0 < Q := by linarith
  have tO : T / Q ≤ 1 / 64 := (div_le_iff₀ a3W).mpr (by linarith)
  have cBM : 1 / 32 ≤ wO p.i :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (by norm_num)
  intro s hs
  exact O.adn ⟨by linarith [hbase.1, hs.1], hs.2.trans_lt hbase.2⟩
private theorem ivC {F : kW.{u}} {s t : ℝ}
    {x : (F.slice s).carrier} {y : (F.slice t).carrier} (hst : s = t) (hxy : HEq x y) :
    (F.connection s).aF x = (F.connection t).aF y := by
  cases hst
  cases hxy
  rfl
theorem xtv
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    {K : ℝ} (hK : 1 ≤ K) (p : afC S.constants)
    {F : kW.{u}} (O : adG F)
    (awR : F.n5 = S.setup.n5)
    (aPY : F.aj5 = S.constants) (hC : F.parameters.C = S.setup.C)
    {base Q r eta : ℝ} (hBase : base ∈ Ico (wO p.i) O.H)
    (aN1 : 64 * (2 * cCn S B K + 1) ≤ Q)
    (aAE : B.bo6 ≤ Q) (aCi : r⁻¹ ^ 2 ≤ Q)
    (awX : ai7 F)
    (auz : apl F (abg O ∩ Iio base) r)
    (aGp : ∀ t ∈ abg O ∩
        Ico (wO (p.i - 1)) O.H,
      F.parameters.delta t ≤ B.delta S.setup.n5 S.constants)
    (P : aBn.{u}) (U : Set (F.slice base).carrier)
    (hU : IsOpen U) (hne : U.Nonempty)
    (bGm : ∀ x ∈ U, (F.connection base).aF x ≤ (2 * K) * Q)
    (jh : 0 < eta) (bT5 : bP8 (8 * K) eta ≤ Q) :
    ∃ (b : ℝ) (hb : b ∈ Icc (-2 * cCn S B K) 0),
      ∃ e : rJ F (F.slice base) base Q (Icc b 0) U,
        (∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x) ∧
        (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U,
          (F.connection (base + s / Q)).aF (e.forward s hs x) ≤ (8 * K) * Q ∧
          |(F.connection (base + s / Q)).iQ (e.forward s hs x)| ≤
            (13 * max (8 * K) 1) * Q ∧
          (F.connection (base + s / Q)).agn (e.forward s hs x) ≤ eta * Q) ∧
        (b < -cCn S B K ∨
          b ∈ Icc (-cCn S B K) 0 ∧
            ∃ hT : base + b / Q ∈ F.lG,
              ∀ [Nonempty (F.slice (base + b / Q)).carrier],
                ∃ i : Fin (F.event (base + b / Q) hT).w6,
                  (e.forward b ⟨le_rfl, hb.2⟩ '' U ∩
                    ((F.event (base + b / Q) hT).caps i).carrier).Nonempty) := by
  have hd := (jTs S B hK).1
  have hT : 0 ≤ 2 * cCn S B K := by positivity
  have hQ : 0 < Q := by linarith
  have ko : Icc (base + (-2 * cCn S B K) / Q) base ⊆
      F.vO := by
    rw [show base + (-2 * cCn S B K) / Q =
      base - 2 * cCn S B K / Q by ring]
    exact lW4 p O hBase hT aN1
  obtain ⟨b, hb, e, agZ, hstop⟩ := pGR F hQ
    (by linarith only [hd]) ko U hU hne
  have aR9 : ∀ x ∈ U, (F.connection (base + 0 / Q)).aF
      (e.forward 0 ⟨hb.2, le_rfl⟩ x) ≤ (2 * K) * Q := by
    intro x hx
    rw [ivC (by simp) (agZ _ x hx)]
    exact bGm x hx
  refine ⟨b, hb, e, agZ,
    xtw S B hK p O awR aPY hC
      hBase aN1 aAE aCi awX auz aGp P e hb aR9
      jh bT5, ?_⟩
  by_cases atN : b < -cCn S B K
  · exact Or.inl atN
  · refine Or.inr ⟨⟨le_of_not_gt atN, hb.2⟩, hstop.resolve_left ?_⟩
    intro heq
    apply atN
    rw [heq]
    linarith only [hd]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.M51
open auj
def wEu
    (S : afB.{u})
    (N : aKm S)
    (C : a0R S N)
    (F₀ : kW.{u}) (n : ℕ) :=
  {X : Σ F : kW.{u}, bq9 S N C n F //
    X.2.extension.extended.parameters = F₀.parameters ∧
      X.2.observation.H = wO (n + 2)}
noncomputable def wEv
    {S : afB.{u}}
    {N : aKm S}
    {C : a0R S N}
    (A : bfZ S) (P : btn.{u})
    (d : ℝ) (hd : (auj.schedule S N C).Delta 0 ≤ d)
    (count : ∀ (B : ℝ) (V₀ : ℝ≥0∞) (hMin : ℝ),
      0 < B → V₀ ≠ (⊤ : ℝ≥0∞) → 0 < hMin →
      ∃ bound : ℕ, ∀ (G : kW.{u}) (O : adG G),
        G.n5 = S.setup.n5 →
        G.aj5 = S.constants → O.H ≤ B →
        ea4 G O →
        m7 (G.metric 0) univ ≤ V₀ →
        (∀ t ∈ G.lG ∩ abg O,
          G.parameters.delta t ≤ d ∧ hMin ≤ G.parameters.h t) →
        ∀ A : Finset ℝ,
          (↑A : Set ℝ) ⊆ G.lG ∩ abg O →
            A.card ≤ bound)
    (delta : ℝ → ℝ) {F₀ : kW.{u}}
    (X₀ : bq9 S N C 0 F₀)
    (hdelta : ∀ t, 0 ≤ t → F₀.parameters.delta t = delta t)
    (bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F₀.parameters.r t = (auj.schedule S N C).r j ∧
      F₀.parameters.kappa t = (auj.schedule S N C).kappa j ∧
      F₀.parameters.h t = S.setup.selector.h
        (delta t * F₀.parameters.r t) (delta t))
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (auj.schedule S N C).Delta j) :
    ∀ n, wEu S N C F₀ n
  | 0 => by
      let Y := Classical.choose (X₀.complete A P d hd count delta hdelta bk3 j8)
      have hY := Classical.choose_spec
        (X₀.complete A P d hd count delta hdelta bk3 j8)
      exact ⟨⟨F₀, Y⟩, ⟨Y.extension.a1T,
        by simpa only [bv6] using hY⟩⟩
  | n + 1 => by
      let previous := wEv A P d hd count delta X₀ hdelta bk3 j8 n
      let X := previous.val
      have fUq : X.1.parameters = F₀.parameters :=
        X.2.extension.a1T.symm.trans previous.property.1
      have ip6 : ∀ t, 0 ≤ t → X.1.parameters.delta t = delta t := by
        intro t ht
        calc
          X.1.parameters.delta t = F₀.parameters.delta t := by rw [fUq]
          _ = delta t := hdelta t ht
      have ip7 : ∀ j t, t ∈ auk j → 0 ≤ t →
          X.1.parameters.r t = (auj.schedule S N C).r j ∧
          X.1.parameters.kappa t = (auj.schedule S N C).kappa j ∧
          X.1.parameters.h t = S.setup.selector.h
            (delta t * X.1.parameters.r t) (delta t) := by
        intro j t ht ht0
        simpa only [fUq] using bk3 j t ht ht0
      have fq : X.2.observation.H =
          wO ((aFf S N C n).i + 1) := by
        simpa only [bv6] using previous.property.2
      let Y := Classical.choose (X.2.promote ip6 ip7 j8 fq)
      have lKA : Y.extension = X.2.extension :=
        (Classical.choose_spec (X.2.promote ip6 ip7 j8 fq)).1
      have hsource : Y.extension.extended = X.2.extension.extended :=
        congrArg (fun E : aC8 X.1 => E.extended) lKA
      let lKB := bq9.bsk Y
      let ip8 : bq9 S N C (n + 1) X.2.extension.extended :=
        hsource ▸ lKB
      have fUr : X.2.extension.extended.parameters = F₀.parameters :=
        X.2.extension.a1T.trans fUq
      have dB9 : ∀ t, 0 ≤ t →
          X.2.extension.extended.parameters.delta t = delta t := by
        intro t ht
        calc
          X.2.extension.extended.parameters.delta t = F₀.parameters.delta t := by
            rw [fUr]
          _ = delta t := hdelta t ht
      have ip9 : ∀ j t, t ∈ auk j → 0 ≤ t →
          X.2.extension.extended.parameters.r t = (auj.schedule S N C).r j ∧
          X.2.extension.extended.parameters.kappa t =
            (auj.schedule S N C).kappa j ∧
          X.2.extension.extended.parameters.h t = S.setup.selector.h
            (delta t * X.2.extension.extended.parameters.r t) (delta t) := by
        intro j t ht ht0
        simpa only [fUr] using bk3 j t ht ht0
      let Z := Classical.choose
        (ip8.complete A P d hd count delta dB9 ip9 j8)
      have hZ := Classical.choose_spec
        (ip8.complete A P d hd count delta dB9 ip9 j8)
      exact ⟨⟨X.2.extension.extended, Z⟩,
        ⟨Z.extension.a1T.trans fUr,
          by simpa only [bv6] using hZ⟩⟩
def wEw
    (S : afB.{u})
    (N : aKm S)
    (C : a0R S N)
    (F₀ : kW.{u}) (k n : ℕ) :=
  {X : Σ F : kW.{u}, bq9 S N C (k + n) F //
    X.2.extension.extended.parameters = F₀.parameters ∧
      X.2.observation.H = wO (k + n + 2)}
noncomputable def pnY
    {S : afB.{u}}
    {N : aKm S}
    {C : a0R S N}
    (A : bfZ S) (P : btn.{u})
    (d : ℝ) (hd : (auj.schedule S N C).Delta 0 ≤ d)
    (count : ∀ (B : ℝ) (V₀ : ℝ≥0∞) (hMin : ℝ),
      0 < B → V₀ ≠ (⊤ : ℝ≥0∞) → 0 < hMin →
      ∃ bound : ℕ, ∀ (G : kW.{u}) (O : adG G),
        G.n5 = S.setup.n5 →
        G.aj5 = S.constants → O.H ≤ B →
        ea4 G O →
        m7 (G.metric 0) univ ≤ V₀ →
        (∀ t ∈ G.lG ∩ abg O,
          G.parameters.delta t ≤ d ∧ hMin ≤ G.parameters.h t) →
        ∀ A : Finset ℝ,
          (↑A : Set ℝ) ⊆ G.lG ∩ abg O →
            A.card ≤ bound)
    (delta : ℝ → ℝ) {F₀ : kW.{u}} (k : ℕ)
    (X₀ : bq9 S N C k F₀)
    (hdelta : ∀ t, 0 ≤ t → F₀.parameters.delta t = delta t)
    (bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F₀.parameters.r t = (auj.schedule S N C).r j ∧
      F₀.parameters.kappa t = (auj.schedule S N C).kappa j ∧
      F₀.parameters.h t = S.setup.selector.h
        (delta t * F₀.parameters.r t) (delta t))
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (auj.schedule S N C).Delta j) :
    ∀ n, wEw S N C F₀ k n
  | 0 => by
      let Y := Classical.choose (X₀.complete A P d hd count delta hdelta bk3 j8)
      have hY := Classical.choose_spec
        (X₀.complete A P d hd count delta hdelta bk3 j8)
      exact ⟨⟨F₀, Y⟩, ⟨Y.extension.a1T,
        by simpa only [bv6] using hY⟩⟩
  | n + 1 => by
      let previous := pnY A P d hd count delta k X₀ hdelta bk3 j8 n
      let X := previous.val
      have fUq : X.1.parameters = F₀.parameters :=
        X.2.extension.a1T.symm.trans previous.property.1
      have ip6 : ∀ t, 0 ≤ t → X.1.parameters.delta t = delta t := by
        intro t ht
        calc
          X.1.parameters.delta t = F₀.parameters.delta t := by rw [fUq]
          _ = delta t := hdelta t ht
      have ip7 : ∀ j t, t ∈ auk j → 0 ≤ t →
          X.1.parameters.r t = (auj.schedule S N C).r j ∧
          X.1.parameters.kappa t = (auj.schedule S N C).kappa j ∧
          X.1.parameters.h t = S.setup.selector.h
            (delta t * X.1.parameters.r t) (delta t) := by
        intro j t ht ht0
        simpa only [fUq] using bk3 j t ht ht0
      have fq : X.2.observation.H =
          wO ((aFf S N C (k + n)).i + 1) := by
        simpa only [bv6] using previous.property.2
      let Y := Classical.choose (X.2.promote ip6 ip7 j8 fq)
      have lKA : Y.extension = X.2.extension :=
        (Classical.choose_spec (X.2.promote ip6 ip7 j8 fq)).1
      have hsource : Y.extension.extended = X.2.extension.extended :=
        congrArg (fun E : aC8 X.1 => E.extended) lKA
      let lKB := bq9.bsk Y
      let ip8 : bq9 S N C (k + (n + 1)) X.2.extension.extended :=
        hsource ▸ lKB
      have fUr : X.2.extension.extended.parameters = F₀.parameters :=
        X.2.extension.a1T.trans fUq
      have dB9 : ∀ t, 0 ≤ t →
          X.2.extension.extended.parameters.delta t = delta t := by
        intro t ht
        calc
          X.2.extension.extended.parameters.delta t = F₀.parameters.delta t := by
            rw [fUr]
          _ = delta t := hdelta t ht
      have ip9 : ∀ j t, t ∈ auk j → 0 ≤ t →
          X.2.extension.extended.parameters.r t = (auj.schedule S N C).r j ∧
          X.2.extension.extended.parameters.kappa t =
            (auj.schedule S N C).kappa j ∧
          X.2.extension.extended.parameters.h t = S.setup.selector.h
            (delta t * X.2.extension.extended.parameters.r t) (delta t) := by
        intro j t ht ht0
        simpa only [fUr] using bk3 j t ht ht0
      let Z := Classical.choose
        (ip8.complete A P d hd count delta dB9 ip9 j8)
      have hZ := Classical.choose_spec
        (ip8.complete A P d hd count delta dB9 ip9 j8)
      exact ⟨⟨X.2.extension.extended, Z⟩,
        ⟨Z.extension.a1T.trans fUr,
          by simpa only [bv6] using hZ⟩⟩
theorem wCs
    {S : afB.{u}}
    {N : aKm S}
    {C : a0R S N}
    (A : bfZ S) (P : btn.{u})
    (d : ℝ) (hd : (auj.schedule S N C).Delta 0 ≤ d)
    (count : ∀ (B : ℝ) (V₀ : ℝ≥0∞) (hMin : ℝ),
      0 < B → V₀ ≠ (⊤ : ℝ≥0∞) → 0 < hMin →
      ∃ bound : ℕ, ∀ (G : kW.{u}) (O : adG G),
        G.n5 = S.setup.n5 →
        G.aj5 = S.constants → O.H ≤ B →
        ea4 G O →
        m7 (G.metric 0) univ ≤ V₀ →
        (∀ t ∈ G.lG ∩ abg O,
          G.parameters.delta t ≤ d ∧ hMin ≤ G.parameters.h t) →
        ∀ A : Finset ℝ,
          (↑A : Set ℝ) ⊆ G.lG ∩ abg O →
            A.card ≤ bound)
    (delta : ℝ → ℝ) {F₀ : kW.{u}} (k : ℕ)
    (X₀ : bq9 S N C k F₀)
    (hdelta : ∀ t, 0 ≤ t → F₀.parameters.delta t = delta t)
    (bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F₀.parameters.r t = (auj.schedule S N C).r j ∧
      F₀.parameters.kappa t = (auj.schedule S N C).kappa j ∧
      F₀.parameters.h t = S.setup.selector.h
        (delta t * F₀.parameters.r t) (delta t))
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (auj.schedule S N C).Delta j) :
    ∃ stage : ∀ n : ℕ, Σ F : kW.{u}, bq9 S N C (k + n) F,
      (stage 0).1 = F₀ ∧
      ∀ n, (stage (n + 1)).1 = (stage n).2.extension.extended ∧
        (stage n).2.observation.H = wO (k + n + 2) ∧
        (stage n).2.extension.extended.parameters = F₀.parameters := by
  let nodes := pnY A P d hd count delta k X₀ hdelta bk3 j8
  refine ⟨fun n => (nodes n).val, ?_, ?_⟩
  · rfl
  · intro n
    have hn := (nodes n).property
    exact ⟨rfl, hn.2, hn.1⟩
structure bk2
    (F : ℕ → kW.{u})
    (E : ∀ n, aC8 (F n)) (n k : ℕ) where
  extension : aC8 (F n)
  iqa : extension.extended = F (n + k)
namespace bk2
theorem pnf {F G : kW.{u}} (h : F = G)
    (E : aC8 F) :
    (h ▸ E : aC8 G).extended = E.extended := by
  cases h
  rfl
@[simp] theorem ae8o
    (F : kW.{u}) {t : ℝ} (ht : t ∈ F.vO)
    (x : (F.slice t).carrier) :
    (aC8.refl F).identify t ht x = x := by
  rfl
noncomputable def append {F G : kW.{u}}
    (D : aC8 F) (hD : D.extended = G)
    (E : aC8 G) : aC8 F :=
  D.trans (hD.symm ▸ E)
@[simp] theorem jNv {F G : kW.{u}}
    (D : aC8 F) (hD : D.extended = G)
    (E : aC8 G) : (append D hD E).extended = E.extended := by
  subst G
  rfl
@[simp] theorem wEx {F G : kW.{u}}
    (D : aC8 F) (hD : D.extended = G) :
    append D hD (aC8.refl G) = D := by
  subst G
  cases D
  rfl
theorem append_assoc {F G H : kW.{u}}
    (D : aC8 F) (hD : D.extended = G)
    (E : aC8 G) (hE : E.extended = H)
    (Q : aC8 H) :
    append (append D hD E) ((jNv D hD E).trans hE) Q =
      append D hD (append E hE Q) := by
  subst G
  subst H
  rfl
noncomputable def dpA {F G : kW.{u}}
    (D : aC8 F) (hD : D.extended = G)
    (t : ℝ) (ht : t ∈ F.vO) :
    Qi (𝓡 3) (𝓡 3) (F.slice t).carrier (G.slice t).carrier ∞ :=
  hD ▸ D.identify t ht
theorem pnZ {F G : kW.{u}}
    (D : aC8 F) (hD : D.extended = G)
    {t : ℝ} (ht : t ∈ F.vO) : t ∈ G.vO :=
  hD ▸ D.bhC ht
theorem wEy {F G H : kW.{u}}
    (D : aC8 F) (hD : D.extended = G)
    (E : aC8 G) (hE : E.extended = H)
    (t : ℝ) (ht : t ∈ F.vO) :
    dpA (append D hD E) ((jNv D hD E).trans hE) t ht =
      (dpA D hD t ht).trans (dpA E hE t (pnZ D hD ht)) := by
  subst G
  subst H
  rfl
noncomputable def chain
    (F : ℕ → kW.{u})
    (E : ∀ n, aC8 (F n))
    (hE : ∀ n, (E n).extended = F (n + 1))
    (n : ℕ) : ∀ k, bk2 F E n k
  | 0 => ⟨aC8.refl (F n), rfl⟩
  | k + 1 => by
      let previous := chain F E hE n k
      exact ⟨append previous.extension previous.iqa (E (n + k)),
        (jNv previous.extension previous.iqa (E (n + k))).trans
          (hE (n + k))⟩
theorem wEz
    (F : ℕ → kW.{u})
    (E : ∀ n, aC8 (F n))
    (hE : ∀ n, (E n).extended = F (n + 1)) (n k l : ℕ) :
    (chain F E hE n (k + l)).extension =
      append (chain F E hE n k).extension (chain F E hE n k).iqa
        (chain F E hE (n + k) l).extension := by
  induction l with
  | zero => simp only [Nat.add_zero, chain, wEx]
  | succ l ih =>
    simp only [Nat.add_succ, chain]
    rw [← append_assoc]
    simp only [← ih]
    congr! 2 <;> (change n + (k + l) = n + k + l; omega)
noncomputable def between
    (F : ℕ → kW.{u})
    (E : ∀ n, aC8 (F n))
    (hE : ∀ n, (E n).extended = F (n + 1)) (n m : ℕ) (_h : n ≤ m) :
    aC8 (F n) := (chain F E hE n (m - n)).extension
theorem gEs
    (F : ℕ → kW.{u})
    (E : ∀ n, aC8 (F n))
    (hE : ∀ n, (E n).extended = F (n + 1)) (n m : ℕ) (h : n ≤ m) :
    (between F E hE n m h).extended = F m :=
  (chain F E hE n (m - n)).iqa.trans (congrArg F (Nat.add_sub_of_le h))
@[simp] theorem wDP
    (F : ℕ → kW.{u})
    (E : ∀ n, aC8 (F n))
    (hE : ∀ n, (E n).extended = F (n + 1)) (n : ℕ) :
    between F E hE n n le_rfl = aC8.refl (F n) := by
  unfold between
  rw [Nat.sub_self]
  rfl
theorem wEA
    (F : ℕ → kW.{u})
    (E : ∀ n, aC8 (F n))
    (hE : ∀ n, (E n).extended = F (n + 1)) (n m k : ℕ)
    (hnm : n ≤ m) (hmk : m ≤ k) :
    between F E hE n k (hnm.trans hmk) =
      append (between F E hE n m hnm) (gEs F E hE n m hnm)
        (between F E hE m k hmk) := by
  change (chain F E hE n (k - n)).extension =
    append (chain F E hE n (m - n)).extension
      ((chain F E hE n (m - n)).iqa.trans (congrArg F (Nat.add_sub_of_le hnm)))
      (chain F E hE m (k - m)).extension
  have hlen : k - n = (m - n) + (k - m) := by omega
  rw [hlen, wEz]
  congr! 3
  omega
noncomputable def gEt
    (F : ℕ → kW.{u})
    (E : ∀ n, aC8 (F n))
    (hE : ∀ n, (E n).extended = F (n + 1)) (n m : ℕ) (hnm : n ≤ m)
    (t : ℝ) (ht : t ∈ (F n).vO) :
    Qi (𝓡 3) (𝓡 3) ((F n).slice t).carrier ((F m).slice t).carrier ∞ :=
  dpA (between F E hE n m hnm) (gEs F E hE n m hnm) t ht
theorem lKn
    (F : ℕ → kW.{u})
    (E : ∀ n, aC8 (F n))
    (hE : ∀ n, (E n).extended = F (n + 1)) (n m : ℕ) (hnm : n ≤ m)
    {t : ℝ} (ht : t ∈ (F n).vO) : t ∈ (F m).vO :=
  pnZ (between F E hE n m hnm) (gEs F E hE n m hnm) ht
theorem wDQ
    (F : ℕ → kW.{u})
    (E : ∀ n, aC8 (F n))
    (hE : ∀ n, (E n).extended = F (n + 1)) (n m k : ℕ)
    (hnm : n ≤ m) (hmk : m ≤ k) (t : ℝ) (ht : t ∈ (F n).vO) :
    gEt F E hE n k (hnm.trans hmk) t ht =
      (gEt F E hE n m hnm t ht).trans
        (gEt F E hE m k hmk t (lKn F E hE n m hnm ht)) := by
  have h := wEy (between F E hE n m hnm)
    (gEs F E hE n m hnm) (between F E hE m k hmk)
    (gEs F E hE m k hmk) t ht
  simpa only [gEt, lKn,
    ← wEA F E hE n m k hnm hmk] using h
end bk2
end PoincareMT.M51
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (dd7)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem l95 (j5 : aaM.{u} 3)
    {T tau : ℝ} (kB : 0 < tau) {x y : G.Point}
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hzero : t 0 = 0) (hlast : t (Fin.last m) = Real.sqrt tau)
    (g : ℝ → G.Point)
    (hg : Qg (𝓘(ℝ, ℝ)) (gI 3) ∞ g (Icc 0 (Real.sqrt tau)))
    (lB : ∀ s ∈ Icc 0 (Real.sqrt tau), G.e9.rW (g s) = T - s ^ 2)
    (hx : g 0 = x) (hy : g (Real.sqrt tau) = y)
    (j : Fin m → G.jN.index)
    (theta : ∀ i, ℝ → (G.oZ.interval (G.jN.interval (j i))).Point)
    (alpha : ∀ i, ℝ → G.jN.wA (j i))
    (lX : ∀ i, Qg (𝓘(ℝ, ℝ)) (𝓡∂ 1) 1 (theta i)
      (Icc (t i.castSucc) (t i.succ)))
    (aal : ∀ i, Qg (𝓘(ℝ, ℝ)) (𝓡 3) 1 (alpha i)
      (Icc (t i.castSucc) (t i.succ)))
    (aiE : ∀ i, EqOn g
      (fun s => (G.jN.cylinder (j i)).tol9 (theta i s, alpha i s))
      (Icc (t i.castSucc) (t i.succ)))
    (v : ∀ i, M08.axc (Qa ℝ (Fin 3)) (t i.castSucc) (t i.succ))
    (hv : ∀ i, (v i : ℝ → Qa ℝ (Fin 3))
      =ᵐ[volume.restrict (Icc (t i.castSucc) (t i.succ))]
        deriv (fun r => (alpha i r).val)) :
    ∃ p : zH G T 0 tau x y,
      p.curve = (fun s => g (Real.sqrt s)) ∧
      ag5 G p = ∑ i, b67 (j i) (theta i) (alpha i) (v i) := by
  let C := Icc 0 (Real.sqrt tau)
  have hsub : nU 0 tau ⊆ C := by
    simp only [nU, Real.sqrt_zero, C, Subset.rfl]
  have foX : ∀ s ∈ nU 0 tau,
      G.e9.rW (g s) = T - s ^ 2 := fun s hs => lB s (hsub hs)
  have hgx : g (Real.sqrt 0) = x := by simpa only [Real.sqrt_zero] using hx
  let p := k6.eQG j5 (le_refl 0) kB g
    (hg.mono hsub) foX hgx hy
  have afT : (∫ s in 0..Real.sqrt tau, k6.a4q G g C s) =
      ag5 G p := by
    simpa only [Real.sqrt_zero] using k6.fP7
      j5 (le_refl 0) kB g hg hsub foX hgx hy
  have hdensity := k6.ijf j5
    (uniqueDiffOn_Icc (Real.sqrt_pos.mpr kB)) hg
  have hint : Qk (k6.a4q G g C) volume 0 (Real.sqrt tau) :=
    hdensity.continuousOn.intervalIntegrable_of_Icc (Real.sqrt_nonneg tau)
  have hab (i : Fin m) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have pZ7 (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ C :=
    Icc_subset_Icc (hzero ▸ ht (Fin.zero_le _)) (hlast ▸ ht (Fin.le_last _))
  have pZ8 (i : Fin m) : Qk (k6.a4q G g C) volume
      (t i.castSucc) (t i.succ) := hint.mono_set (by
    rw [uIcc_of_le (hab i), uIcc_of_le (Real.sqrt_nonneg tau)]
    exact pZ7 i)
  refine ⟨p, rfl, ?_⟩
  rw [← afT]
  calc
    _ = ∫ s in t 0..t (Fin.last m), k6.a4q G g C s := by rw [hzero, hlast]
    _ = ∑ i : Fin m, ∫ s in t i.castSucc..t i.succ, k6.a4q G g C s :=
      (M08.dd7 t _ pZ8).2.symm
    _ = _ := Finset.sum_congr rfl (fun i _ =>
      (ynG j5 (j i) (hab i) (theta i) (alpha i) g (pZ7 i)
        (lX i) (aal i) (aiE i) (pZ8 i) (v i) (hv i)).symm)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (auF)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (btF)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (bdT)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (bJE)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (iBj)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (iBk)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
set_option maxHeartbeats 800000 in
theorem ynW
    (j5 : aaM.{u} 3) (j : G.jN.index)
    (x0 : G.jN.wA j) {T a b : ℝ} (hab : a < b)
    (theta : ℝ → (G.oZ.interval (G.jN.interval j)).Point)
    (lX : Qg (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ theta (Icc a b))
    (lB : ∀ s ∈ Icc a b, (theta s).val = T - s ^ 2)
    (alpha : ℝ → G.jN.wA j) (aal : Ql alpha (Icc a b))
    (w : M08.axc (Qa ℝ (Fin 3)) a b)
    (anz : ∀ s ∈ Icc a b, (alpha s).val = (alpha a).val + ∫ r in a..s, w r)
    (hmin : ∀ beta : ℝ → G.jN.wA j, Ql beta (Icc a b) →
      beta a = alpha a → beta b = alpha b →
      ∀ v : M08.axc (Qa ℝ (Fin 3)) a b,
      (∀ s ∈ Icc a b, (beta s).val = (beta a).val + ∫ r in a..s, v r) →
      b67 j theta alpha w ≤ b67 j theta beta v) :
    ContDiffOn ℝ ∞ (fun s => (alpha s).val) (Icc a b) := by
  let E := Qa ℝ (Fin 3)
  let B := k6.cuf (G.jN.wA j)
    (G.jN.metric j).metric T x0
  let V := k6.cgL j theta x0
  let S : Set E := G.jN.wA j
  have hS : IsOpen S := (G.jN.wA j).isOpen
  have htime (s : ℝ) (hs : s ∈ Icc a b) :
      T - s ^ 2 ∈ (G.jN.interval j).domain := by
    rw [← lB s hs]
    exact (theta s).property
  have hB := k6.gAE (G.jN.wA j)
    (G.jN.metric j).metric (G.jN.metric j).smooth T x0 htime
  have hV := k6.ijQ j theta x0 j5 lX
  let DB := M08.auF (Icc a b) S B
  let DV := M08.auF (Icc a b) S V
  have hDB := M08.btF (uniqueDiffOn_Icc hab) hS B hB
  have hDV := M08.btF (uniqueDiffOn_Icc hab) hS V hV
  have hsrc : MapsTo alpha (Icc a b) (chartAt E x0).source := by
    rw [(G.jN.wA j).bAE]
    exact mapsTo_univ _ _
  have jU (z : G.jN.wA j) : extChartAt (𝓡 3) x0 z = z.val := by
    rw [extChartAt_coe]
    rfl
  have hsym (z : ℝ × E) (hz : z ∈ Icc a b ×ˢ S) (v v' : E) : B z v v' = B z v' v := by
    have hleft := k6.fQK (G.jN.wA j)
      (G.jN.metric j).metric T x0 ⟨z.2, hz.2⟩ z.1 v v'
    have hright := k6.fQK (G.jN.wA j)
      (G.jN.metric j).metric T x0 ⟨z.2, hz.2⟩ z.1 v' v
    exact hleft.trans ((((G.jN.metric j).metric (T - z.1 ^ 2)).symm _ v v').trans
      hright.symm)
  apply ynY hab hS B V DB DV hB hV.continuousOn hDB hDV
    (fun z hz => M08.bdT hS B hB hz.1 hz.2)
    (fun z hz => M08.bdT hS V hV hz.1 hz.2)
    hsym (fun z hz v hv =>
      k6.lxF _ _ T x0 z.1 hz.2 v hv)
    (fun s => (alpha s).val) (continuous_subtype_val.comp_continuousOn aal)
    (fun s _ => (alpha s).property) w anz
  · intro eta jh hsupp
    have c2P : eta a = 0 := image_eq_zero_of_notMem_tsupport
      (fun ha => (lt_irrefl a) (hsupp ha).1)
    have fmZ : eta b = 0 := image_eq_zero_of_notMem_tsupport
      (fun hb => (lt_irrefl b) (hsupp hb).2)
    have hnu : Ql (deriv eta) (Icc a b) :=
      (jh.continuous_deriv (by simp)).continuousOn
    have ynZ : MemLp (deriv eta) 2 (volume.restrict (Icc a b)) :=
      (M08.bJE hnu).mono_exponent le_top
    obtain ⟨K, _, hKt, _, delta, hdelta, _, hshift⟩ :=
      M08.iBj x0 alpha aal hsrc eta jh.continuous.continuousOn
    let f (e : ℝ) := ∫ s in a..b,
      B (s, (alpha s).val + e • eta s) (w s + e • deriv eta s) (w s + e • deriv eta s) / 2 +
        V (s, (alpha s).val + e • eta s)
    have hbase : b67 j theta alpha w = f 0 := by
      simpa only [f, zero_smul, add_zero] using pZ2
        j5 j x0 hab.le theta lX.continuousOn lB alpha aal w w EventuallyEq.rfl
    have hn : Ioo (-delta) delta ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (neg_lt_zero.mpr hdelta) hdelta
    filter_upwards [hn] with e he
    have htarget : MapsTo (fun s => extChartAt (𝓡 3) x0 (alpha s) + e • eta s)
        (Icc a b) (extChartAt (𝓡 3) x0).target :=
      fun _ hs => hKt (hshift e (abs_lt.mpr he) hs)
    obtain ⟨beta, v, aam, hleft, hright, _, _, hv, yn2, yn3⟩ :=
      M08.iBk hab.le x0 alpha aal hsrc w
        (by simpa only [jU] using anz) eta (deriv eta) jh.continuous.continuousOn
        (fun s _ => ((jh.differentiable (by simp)) s).hasDerivAt)
        ynZ c2P fmZ e htarget
    have afT : b67 j theta beta v = f e := by
      rw [pZ2 j5 j x0 hab.le theta
        lX.continuousOn lB beta aam v (fun s => w s + e • deriv eta s) hv]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hab.le] at hs
      have hbc := yn2 s hs
      simp only [jU] at hbc
      simp only [hbc, B, V]
    change f 0 ≤ f e
    rw [← hbase, ← afT]
    apply hmin beta aam hleft hright v
    simpa only [jU] using yn3
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem mag (j5 : aaM.{u} 3)
    {T tau s : ℝ} {x y : G.Point} (hs : s ∈ Ioo 0 (Real.sqrt tau))
    (p : ℕ → zH G T 0 tau x y)
    (gamma : ℝ → G.Point) (kN : Continuous gamma)
    (hlim :
      let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
        ⟨(k6.bCY G.e9).toRiemannianMetric⟩
      let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
      TendstoUniformlyOn (fun k r => (p k).curve (r ^ 2)) gamma atTop (Icc 0 (Real.sqrt tau)))
    {D L : ℝ} (zQ : ∀ k,
      IntervalIntegrable (k6.aFz (p k)) volume 0 (Real.sqrt tau) ∧
      (∫ r in 0..Real.sqrt tau, k6.aFz (p k) r) ≤ D)
    (afT : Tendsto (fun k => ag5 G (p k)) atTop (𝓝 L)) :
    ∃ R : cTO gamma 0 (Real.sqrt tau), R.action ≤ L ∧
      ∃ j : Fin R.count, R.node j.castSucc < s ∧ s < R.node j.succ := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
    ⟨(k6.bCY G.e9).toRiemannianMetric⟩
  let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
  obtain ⟨m, t, e, l, r, K, N, j, ht, hta, htb, hp, htail, axB⟩ :=
    ynH hs gamma kN (fun k r => (p k).curve (r ^ 2)) hlim
  have aPA (i : Fin m) : Icc (l i) (r i) ⊆ Icc 0 (Real.sqrt tau) :=
    Icc_subset_Icc (hp i).1 (hp i).2.2.1
  have lP (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc (l i) (r i) :=
    Icc_subset_Icc (hp i).2.2.2.1 (hp i).2.2.2.2.1
  have hK (i : Fin m) : IsCompact (K i) := (hp i).2.2.2.2.2.1
  have ccd (i : Fin m) : MapsTo gamma (Icc (l i) (r i)) (K i) :=
    fun z hz => interior_subset ((hp i).2.2.2.2.2.2.1 (mem_image_of_mem gamma hz))
  have hKU (i : Fin m) : K i ⊆ (e i).source := (hp i).2.2.2.2.2.2.2.1
  let q (k : ℕ) := p (k + N)
  have eyq : TendstoUniformlyOn (fun k r => (q k).curve (r ^ 2)) gamma atTop
      (Icc 0 (Real.sqrt tau)) := by
    intro U hU
    exact (tendsto_add_atTop_nat N).eventually (hlim U hU)
  obtain ⟨w, anz, aaj⟩ := yn6 j5 q gamma kN
    t ht hta htb e K hK hKU
    (fun i k z hz => htail (k + N) (Nat.le_add_left N k) i (lP i hz))
    (fun i z hz => ccd i (lP i hz)) eyq (fun k => zQ (k + N))
    (afT.comp (tendsto_add_atTop_nat N))
  let R : cTO gamma 0 (Real.sqrt tau) := {
    count := m
    node := t
    monotone := ht
    first := hta
    last := htb
    gauge := e
    left := l
    right := r
    eWj := aPA
    bem := lP
    near := fun i => (hp i).2.2.2.2.2.2.2.2
    source := fun i z hz => hKU i (ccd i hz)
    velocity := w
    primitive := anz }
  exact ⟨R, aaj, j, axB.2.1, axB.2.2.1⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem yh4
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (Z : G.Horizontal x)
    {b : ℝ} (hb : 0 < b) (fUA : T - b ^ 2 ∈ I.domain)
    {K : Set G.Point} (hK : Qj K) (C : ℝ)
    (hbound : ∀ s ∈ Ioc 0 b, (Z, s) ∈ E.domain →
      (brt E Z s).proj ∈ K ∧
        G.e9.q8.inner (brt E Z s).proj
          (brt E Z s).2 (brt E Z s).2 ≤ C) :
    (Z, b) ∈ E.domain := by
  let S : Set (Icc (0 : ℝ) b) := {s | (Z, s.val) ∈ E.domain}
  have hT : T ∈ I.domain := by
    rw [← G.e9.ct9]
    exact ⟨x, E.a0H⟩
  have htime := k6.jGq hT hb.le fUA
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨U, hU, hsU, hsub⟩ := E.d8W (Z, s.val) hs
    have iJ : {t : Icc (0 : ℝ) b | (Z, t.val) ∈ U} ∈ 𝓝 s :=
      (hU.preimage (continuous_const.prodMk continuous_subtype_val)).mem_nhds hsU
    apply mem_of_superset iJ
    intro t ht
    exact hsub ⟨ht, t.property.1, htime t.val t.property⟩
  have hclosed : IsClosed S := by
    apply IsSeqClosed.isClosed
    intro u s hu abE
    by_cases hs0 : s.val = 0
    · change (Z, s.val) ∈ E.domain
      rw [hs0]
      exact E.bkW Z
    have hs : 0 < s.val := lt_of_le_of_ne s.property.1 (Ne.symm hs0)
    by_cases cZm : ∃ k, s.val ≤ (u k).val
    · obtain ⟨k, hk⟩ := cZm
      exact (E.bIZ Z).out (E.bkW Z) (hu k) ⟨s.property.1, hk⟩
    have aeP (k : ℕ) : (u k).val < s.val :=
      lt_of_not_ge (fun hk => cZm ⟨k, hk⟩)
    have hsk : Tendsto (fun k => (u k).val) atTop (𝓝 s.val) :=
      continuous_subtype_val.continuousAt.tendsto.comp abE
    have hbelow : ∀ᶠ k in atTop, 0 < (u k).val ∧ (u k).val < s.val :=
      (hsk.eventually (Ioi_mem_nhds hs)).and (Eventually.of_forall aeP)
    have zW : ∀ᶠ k in atTop,
        (brt E Z (u k).val).proj ∈ K ∧
          G.e9.q8.inner (brt E Z (u k).val).proj
            (brt E Z (u k).val).2 (brt E Z (u k).val).2 ≤ C := by
      filter_upwards [hbelow] with k hk
      exact hbound (u k).val ⟨hk.1, (u k).property.2⟩ (hu k)
    obtain ⟨z, _, fjd⟩ := (l88 G hK C).exists_mapClusterPt
      (tendsto_principal.mpr zW)
    obtain ⟨r, hsr, _, akt⟩ := pYr jo j5 E Z
      hs hsk (fun k => hu k) hbelow z fjd
    exact (E.bIZ Z).out (E.bkW Z) akt ⟨s.property.1, hsr⟩
  let : PreconnectedSpace (Icc (0 : ℝ) b) := Subtype.preconnectedSpace isPreconnected_Icc
  have fMR : S = univ := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ
    ⟨⟨0, le_rfl, hb.le⟩, E.bkW Z⟩
  exact (Set.ext_iff.mp fMR ⟨b, hb.le, le_rfl⟩).mpr (mem_univ _)
theorem pYs (E : acB G T x)
    {Z : G.Horizontal x} {b s : ℝ} (hZ : (Z, b) ∈ E.domain) (hb : 0 < b)
    (hs : 0 < s) (hsb : s ≤ b) :
    brt E Z s = TotalSpace.mk' (Qa ℝ (Fin n))
      (E := G.Horizontal) ((E.adZ Z b hZ hb).curve s)
      ((E.adZ Z b hZ hb).zP s) := by
  let R := E.adZ Z b hZ hb
  have hC : nU 0 (b ^ 2) = Icc 0 b := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hb.le]
  have hsub : Icc 0 s ⊆ nU 0 (b ^ 2) := by
    rw [hC]
    exact Icc_subset_Icc_right hsb
  have hpoint : EqOn (E.gamma Z) R.curve (Icc 0 s) := by
    intro r hr
    exact (k6.cmx E Z hZ hb (hsub hr)).symm
  have hsC : s ∈ Icc 0 s := ⟨hs.le, le_rfl⟩
  have abx := k6.d9d (G := G) hpoint hsC
  rw [k6.fQr R hsub hsC
    (uniqueDiffOn_Icc hs s hsC)] at abx
  exact TotalSpace.ext (hpoint hsC) abx
theorem pYt
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {b : ℝ} (hb : 0 < b)
    {Zk : ℕ → G.Horizontal x} {Z : G.Horizontal x} (hZk : Tendsto Zk atTop (𝓝 Z))
    (akt : ∀ k, (Zk k, b) ∈ E.domain)
    {K : Set G.Point} (hK : Qj K) (C : ℝ)
    (aak : ∀ k s, s ∈ Icc 0 b → E.gamma (Zk k) s ∈ K)
    (oM : ∀ k s, s ∈ Icc 0 b →
      G.e9.q8.inner ((E.adZ (Zk k) b (akt k) hb).curve s)
        ((E.adZ (Zk k) b (akt k) hb).zP s)
        ((E.adZ (Zk k) b (akt k) hb).zP s) ≤ C) :
    (Z, b) ∈ E.domain := by
  apply yh4 jo j5 E Z hb
    (E.cII (akt 0)).2 hK C
  intro s hs hZ
  have hprefix (k : ℕ) : (Zk k, s) ∈ E.domain :=
    (E.bIZ (Zk k)).out (E.bkW (Zk k)) (akt k) ⟨hs.1.le, hs.2⟩
  apply pYq E hK C hZk hs.1 hZ hprefix
  intro k
  rw [pYs E (akt k) hb hs.1 hs.2]
  refine ⟨?_, oM k s ⟨hs.1.le, hs.2⟩⟩
  change (E.adZ (Zk k) b (akt k) hb).curve s ∈ K
  rw [k6.cmx E (Zk k) (akt k) hb
    (by simpa only [nU, Real.sqrt_zero, Real.sqrt_sq hb.le]
      using (show s ∈ Icc 0 b from ⟨hs.1.le, hs.2⟩))]
  exact aak k s ⟨hs.1.le, hs.2⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
theorem pYp
    (j5 : aaM.{u} n) {B : ℝ}
    (hB : ag5 G p < B)
    (hmin : ∀ (z : G.Point) (q : zH G T a b x z),
      ag5 G q < B → ag5 G p ≤ ag5 G q)
    (V : aoo G p R) (hfix : V.cms) :
    IsLocalMin (a5G V) 0 := by
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hcont := (k6.ltY j5 V).continuousOn.continuousAt
    (hP.mem_nhds hzero)
  have iJ : ∀ᶠ v in 𝓝 (0 : ℝ), a5G V v < B := by
    apply hcont.eventually (gt_mem_nhds _)
    simpa only [k6.fh4] using hB
  filter_upwards [hP.mem_nhds hzero, iJ] with v hv aed
  obtain ⟨q, hq⟩ := k6.lug j5 V hfix hv
  change a5G V 0 ≤ a5G V v
  rw [k6.fh4, ← hq]
  exact hmin _ q (hq ▸ aed)
theorem yiq
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) {B : ℝ}
    (hB : ag5 G p < B) (hp : ajV p)
    (hmin : ∀ (z : G.Point) (q : zH G T a b x z),
      ag5 G q < B → ag5 G p ≤ ag5 G q)
    (W : G.Horizontal (R.curve (Real.sqrt b))) :
    G.e9.q8.inner (R.curve (Real.sqrt b))
      (R.zP (Real.sqrt b)) W = 0 := by
  obtain ⟨V, hfix, hleft, hright⟩ :=
    k6.oX3 j5 W
  obtain ⟨E⟩ := k6.dCl R
  have fO := k6.fP1 v8 j5 E
    (fun _ ht Z => k6.dR0
      v8 j5 hp E ht Z) V hleft
  rw [hright] at fO
  exact (pYp j5 hB hmin V hfix).hasDerivAt_eq_zero
    fO
theorem l87
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) {B : ℝ}
    (hB : ag5 G p < B) (hp : ajV p)
    (hmin : ∀ (z : G.Point) (q : zH G T a b x z),
      ag5 G q < B → ag5 G p ≤ ag5 G q) :
    R.zP (Real.sqrt b) = 0 := by
  by_contra hne
  have hpos := G.e9.q8.pos (R.curve (Real.sqrt b))
    (R.zP (Real.sqrt b)) hne
  exact (ne_of_gt hpos) (yiq v8 j5 hB hp hmin _)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.M08
export PoincareMT.acL (bJE)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (eWk)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (dd7)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem ymL {a c b s : ℝ} {gamma : ℝ → G.Point}
    (hleft : Qg (𝓘(ℝ, ℝ)) (gI 3) 1 gamma (Icc a c))
    (hright : Qg (𝓘(ℝ, ℝ)) (gI 3) 1 gamma (Icc c b))
    (hs : s ∈ Ioo a b) (hsc : s ≠ c) :
    ContMDiffAt (𝓘(ℝ, ℝ)) (gI 3) 1 gamma s := by
  rcases lt_or_gt_of_ne hsc with hsc | hcs
  · exact (hleft s ⟨hs.1.le, hsc.le⟩).contMDiffAt (Icc_mem_nhds hs.1 hsc)
  · exact (hright s ⟨hcs.le, hs.2.le⟩).contMDiffAt (Icc_mem_nhds hcs hs.2)
set_option synthInstance.maxHeartbeats 800000 in
theorem ylV (j5 : aaM.{u} 3)
    {a c b : ℝ} (gamma : ℝ → G.Point) (kN : Continuous gamma)
    (hleft : Qg (𝓘(ℝ, ℝ)) (gI 3) 1 gamma (Icc a c))
    (hright : Qg (𝓘(ℝ, ℝ)) (gI 3) 1 gamma (Icc c b))
    (R : cTO gamma a b)
    (aev : ∀ i, (R.velocity i : ℝ → Qa ℝ (Fin 3))
      =ᵐ[volume.restrict (Icc (R.node i.castSucc) (R.node i.succ))]
        deriv (fun s => ((R.gauge i).lift (gamma s)).2.val)) :
    Qk (k6.a4q G gamma (Icc a b)) volume a b ∧
      R.action = ∫ s in a..b, k6.a4q G gamma (Icc a b) s := by
  let D := k6.a4q G gamma (Icc a b)
  have hscalar := ((j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC).bdO.continuous
  have hV : Continuous (fun s => 2 * s ^ 2 *
      afA G.wC (gamma s)) :=
    (continuous_const.mul (continuous_id.pow 2)).mul (hscalar.comp kN)
  have aqP (i : Fin R.count) :
      Qk D volume (R.node i.castSucc) (R.node i.succ) ∧
      dFL (R.gauge i) gamma (R.velocity i) =
        ∫ s in R.node i.castSucc..R.node i.succ, D s := by
    let e := R.gauge i
    let l := R.node i.castSucc
    let r := R.node i.succ
    have hlr : l ≤ r := R.monotone (Fin.castSucc_le_succ i)
    have hsub : Icc l r ⊆ Icc a b :=
      Icc_subset_Icc (R.first ▸ R.monotone (Fin.zero_le _))
        (R.last ▸ R.monotone (Fin.le_last _))
    have hsrc : MapsTo gamma (Icc l r) e.source :=
      fun _ hs => R.source i (R.bem i hs)
    let B s := (1 / 2 : ℝ) • edv e.index e.lift e.center (gamma s)
    let Q s := B s (R.velocity i s) (R.velocity i s)
    let V s := 2 * s ^ 2 * afA G.wC (gamma s)
    have hB : Ql B (Icc l r) :=
      (continuousOn_const : Ql (fun _ : ℝ => (1 / 2 : ℝ)) (Icc l r)).smul
        ((l9S e.index e.lift e.center e.smooth).comp
          kN.continuousOn hsrc)
    have ymM : MemLp B ⊤ (volume.restrict (Icc l r)) :=
      M08.bJE (f := B) (a := l) (b := r) hB
    have hQ : Qk Q volume l r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlr).mpr
        (M08.eWk B ymM (R.velocity i))
    have csq : Qk V volume l r := hV.intervalIntegrable _ _
    have heq : D =ᵐ[volume.restrict (Icc l r)] fun s => Q s + V s := by
      have hmem : ∀ᵐ s ∂volume.restrict (Icc l r), s ∈ Ioo l r := by
        rw [← restrict_Ioo_eq_restrict_Icc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [aev i, hmem, (volume.restrict (Icc l r)).ae_ne c]
        with s hv hs hsc
      have hsab : s ∈ Ioo a b :=
        ⟨(hsub ⟨le_rfl, hlr⟩).1.trans_lt hs.1,
          hs.2.trans_le (hsub ⟨hlr, le_rfl⟩).2⟩
      have hg := ymL hleft hright hsab hsc
      have hlift := (e.smooth.contMDiffAt (e.c3k.mem_nhds
        (hsrc (Ioo_subset_Icc_self hs)))).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      have hpair := hlift.comp s hg
      have hrec : gamma =ᶠ[𝓝 s] fun z =>
          (G.jN.cylinder e.index).tol9
            ((e.lift (gamma z)).1, (e.lift (gamma z)).2) := by
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
        exact (e.right_inv (gamma z) (hsrc hz)).symm
      have hden := pZS e.index
        (fun z => (e.lift (gamma z)).1) (fun z => (e.lift (gamma z)).2) gamma
        (Icc_mem_nhds hsab.1 hsab.2) hrec
        (hpair.fst.mdifferentiableAt (by simp)) (hpair.snd.mdifferentiableAt (by simp))
      dsimp only [D]
      rw [hden]
      dsimp only [Q, B, V]
      rw [hv, smul_apply, smul_apply, smul_eq_mul, jYI]
      rw [e.right_inv (gamma s) (hsrc (Ioo_subset_Icc_self hs))]
      exact add_comm _ _
    have io7 : D =ᵐ[volume.restrict (uIoc l r)] fun s => Q s + V s := by
      rw [uIoc_of_le hlr]
      exact ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) heq
    refine ⟨(hQ.add csq).congr_ae io7.symm, ?_⟩
    change (∫ s in l..r, Q s) + (∫ s in l..r, V s) = ∫ s in l..r, D s
    rw [← intervalIntegral.integral_add hQ csq]
    exact intervalIntegral.integral_congr_ae_restrict io7.symm
  have hsum := M08.dd7 R.node D (fun i => (aqP i).1)
  refine ⟨?_, ?_⟩
  · simpa only [R.first, R.last] using hsum.1
  · unfold cTO.action
    simp_rw [(aqP _).2]
    simpa only [R.first, R.last] using hsum.2
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v w
namespace PoincareMT.aho
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
set_option maxHeartbeats 600000 in
private theorem pSv
    {n : ℕ} {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g) (q : M)
    (p : Qa ℝ (Fin n)) (hp : p ∈ (extChartAt (𝓡 n) q).target) :
    ∃ gd : Σ gE : RiemannianMetric n (Qa ℝ (Fin n)), aO gE,
      gd.1.jd =ᶠ[𝓝 p] g.c7 (extChartAt (𝓡 n) q).symm ∧
      gd.2.aF p = D.aF ((extChartAt (𝓡 n) q).symm p) := by
  let c := extChartAt (𝓡 n) q
  have hpos : ∀ z ∈ c.target, ∀ v : Qa ℝ (Fin n), v ≠ 0 →
      0 < g.c7 c.symm z v v := by
    intro z hz v hv
    apply g.pos
    intro hzero
    have hi : (mfderiv (𝓡 n) (𝓡 n) c.symm z).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hz
    apply hv
    apply hi.injective
    rw [map_zero]
    convert! hzero using 1
  obtain ⟨gE, DE, V, hV, hpV, hsub, heq⟩ := RiemannianMetric.aIZ
    (isOpen_extChartAt_target q) hp (g.c7 c.symm)
    (g.apf q) (fun _ _ _ _ => g.symm _ _ _) hpos
  refine ⟨⟨gE, DE⟩, Filter.Eventually.mono (hV.mem_nhds hpV) heq, ?_⟩
  apply DE.av9 D hV
    ((contMDiffOn_extChartAt_symm q).mono hsub) (hx := hpV)
  intro z hz a b
  exact congrArg (fun B => B a b) (heq z hz)
private theorem x0Y
    {n : ℕ} {ι : Type w} {l : Filter ι}
    {aa1 : ι → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (p a b : Qa ℝ (Fin n)) (r : ℕ)
    (h : Tendsto (fun i => iteratedFDeriv ℝ r (aa1 i).jd p) l
      (𝓝 (iteratedFDeriv ℝ r g.jd p))) :
    Tendsto (fun i => iteratedFDeriv ℝ r (fun z => (aa1 i).inner z a b) p) l
      (𝓝 (iteratedFDeriv ℝ r (fun z => g.inner z a b) p)) := by
  let E := Qa ℝ (Fin n)
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ b).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a)
  have heq (g' : RiemannianMetric n E) :
      iteratedFDeriv ℝ r (fun z => g'.inner z a b) p =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ r g'.jd p) := by
    ext z
    exact g'.eJF p a b r z
  have hpost := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin r => E) (E →L[ℝ] E →L[ℝ] ℝ) ℝ L).continuous.tendsto _).comp h
  change Tendsto (fun i => L.compContinuousMultilinearMap
    (iteratedFDeriv ℝ r (aa1 i).jd p)) l
    (𝓝 (L.compContinuousMultilinearMap (iteratedFDeriv ℝ r g.jd p))) at hpost
  rw [← heq g] at hpost
  exact hpost.congr (fun i => (heq (aa1 i)).symm)
theorem x0Z
    {n : ℕ} {M : Type u} {X : Type v} {ι : Type w} {l : Filter ι}
    [Qb M] [Qb X]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin n)) X]
    [Qh (𝓡 n) ∞ M] [Qh (𝓡 n) ∞ X]
    (aa1 : ι → RiemannianMetric n M) (aiq : ∀ i, aO (aa1 i))
    (g : RiemannianMetric n X) (D : aO g)
    (qM : M) (qX : X) (p : Qa ℝ (Fin n))
    (hpM : p ∈ (extChartAt (𝓡 n) qM).target)
    (hpX : p ∈ (extChartAt (𝓡 n) qX).target)
    (qO : ∀ r : ℕ, r ≤ 2 →
      Tendsto (fun i => iteratedFDeriv ℝ r
        ((aa1 i).c7 (extChartAt (𝓡 n) qM).symm) p) l
        (𝓝 (iteratedFDeriv ℝ r
          (g.c7 (extChartAt (𝓡 n) qX).symm) p))) :
    Tendsto (fun i => (aiq i).aF ((extChartAt (𝓡 n) qM).symm p)) l
      (𝓝 (D.aF ((extChartAt (𝓡 n) qX).symm p))) := by
  classical
  choose gd hgd using fun i => pSv (aa1 i) (aiq i) qM p hpM
  obtain ⟨gD, hcoeff, hscalar⟩ := pSv g D qX p hpX
  have bJa (r : ℕ) (hr : r ≤ 2) :
      Tendsto (fun i => iteratedFDeriv ℝ r (gd i).1.jd p) l
        (𝓝 (iteratedFDeriv ℝ r gD.1.jd p)) := by
    rw [(hcoeff.iteratedFDeriv ℝ r).self_of_nhds]
    exact (qO r hr).congr (fun i => (((hgd i).1.iteratedFDeriv ℝ r).self_of_nhds).symm)
  have h := aO.d3a
    (fun i => (gd i).2) gD.2 p (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fun r hr a b => x0Y p _ _ r (bJa r hr))
  rw [hscalar] at h
  exact h.congr (fun i => (hgd i).2)
end PoincareMT.aho
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
private theorem jRr (g : RiemannianMetric 3 cZ)
    (x : cZ) (i : Fin (Module.finrank ℝ (Qd (𝓡 3) x))) :
    g.cV x (g.orthonormalBasis x i) = 1 := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : cZ → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Real.sqrt (inner ℝ (g.orthonormalBasis x i) (g.orthonormalBasis x i)) = 1
  rw [real_inner_self_eq_norm_sq, (g.orthonormalBasis x).norm_eq_one]
  norm_num
theorem w7J
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (hD : D.adt) (x : cZ) (v : Qd (𝓡 3) x) :
    |mvfderiv (𝓡 3) D.aF x v| ≤
      9 * D.aah 1 x * g.cV x v := by
  have hdim : Module.finrank ℝ (Qd (𝓡 3) x) = 3 :=
    finrank_euclideanSpace_fin
  rw [← D.e9n hD x v]
  calc
    _ ≤ ∑ i, |D.j7 D.v9 x
      ![v, g.orthonormalBasis x i, g.orthonormalBasis x i]| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qd (𝓡 3) x)),
        3 * D.aah 1 x * g.cV x v := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Nat.cast_ofNat, jRr, mul_one] using
        D.fkb hD x v
          (g.orthonormalBasis x i) (g.orthonormalBasis x i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        hdim, nsmul_eq_mul]; ring
theorem w7K
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (hD : D.adt) (x : cZ) :
    D.z6 x ≤ 81 * (D.aah 0 x) ^ 2 := by
  have hdim : Module.finrank ℝ (Qd (𝓡 3) x) = 3 :=
    finrank_euclideanSpace_fin
  have hb (i j : Fin (Module.finrank ℝ (Qd (𝓡 3) x))) :
      (D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2 ≤
        (3 * D.aah 0 x) ^ 2 := by
    have h := D.fkP hD x
      (g.orthonormalBasis x i) (g.orthonormalBasis x j)
    simp only [Nat.cast_ofNat, jRr, mul_one] at h
    exact (sq_abs _).symm.trans_le ((sq_le_sq₀ (abs_nonneg _) (by
      have hnonneg : 0 ≤ D.aah 0 x := Real.sqrt_nonneg _
      positivity)).mpr h)
  calc
    D.z6 x ≤ ∑ _i : Fin (Module.finrank ℝ (Qd (𝓡 3) x)),
        ∑ _j : Fin (Module.finrank ℝ (Qd (𝓡 3) x)),
          (3 * D.aah 0 x) ^ 2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb i j))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        hdim, nsmul_eq_mul]; ring
theorem w7F (P : kD.{0}) :
    ∃ delta A : ℝ, 0 < delta ∧ 0 < A ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
        ∀ T : ℝ, 1 / 2 ≤ T → T ≤ 1 →
        ∀ (F : bY 3 cZ (Icc 0 T)) (x : cZ)
          (N : ah5 epsilon⁻¹ x), mC (F.metric 0) →
          (∀ s ∈ Icc (0 : ℝ) T,
            acF epsilon (s - T) (oP (F.metric s) N.coordinate)) →
          (∀ v : Qd (𝓡 3) x,
            |mvfderiv (𝓡 3) (F.connection T).aF x v| ≤
              A * (F.metric T).cV x v) ∧
          |(F.connection T).laplacian (F.connection T).aF x +
            2 * (F.connection T).z6 x| ≤ A := by
  obtain ⟨delta, hdelta, hderiv⟩ := w7G P
  obtain ⟨C0, hC0, hzero⟩ := hderiv 0
  obtain ⟨C1, hC1, hone⟩ := hderiv 1
  obtain ⟨C2, hC2, htwo⟩ := hderiv 2
  refine ⟨delta, 9 * C1 + 27 * C2 + 162 * C0 ^ 2 + 1, hdelta, by positivity, ?_⟩
  intro epsilon he bWZ T gGC d8M F x N hcomplete lZ
  have h0 := hzero epsilon he bWZ T gGC d8M F x N hcomplete lZ
  have h1 := hone epsilon he bWZ T gGC d8M F x N hcomplete lZ
  have h2 := htwo epsilon he bWZ T gGC d8M F x N hcomplete lZ
  have hD := P.acO 3 cZ (F.metric T) (F.connection T)
  constructor
  · intro v
    have h := w7J (F.connection T) hD x v
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg C0]
  · have h := (F.connection T).fS2 hD x
    have hr := w7K (F.connection T) hD x
    have hr0 : 0 ≤ (F.connection T).z6 x :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hk0 : 0 ≤ (F.connection T).aah 0 x := Real.sqrt_nonneg _
    have aek := (sq_le_sq₀ hk0 hC0.le).mpr h0
    have hsum := abs_add_le ((F.connection T).laplacian (F.connection T).aF x)
      (2 * (F.connection T).z6 x)
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hr0)] at hsum
    norm_num only [Nat.cast_ofNat, pow_succ, pow_zero] at h
    nlinarith
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.aiF
private def w7A {M N : Type*}
    [Qb M] [Qb N]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qe (Qa ℝ (Fin 3)) N]
    (phi : Qf (𝓡 3) (𝓡 3) M N ∞)
    (V : Set M) (hV : IsOpen V) : Qf (𝓡 3) (𝓡 3) M N ∞ where
  toPartialEquiv := phi.toPartialEquiv.restr V
  open_source := phi.open_source.inter hV
  open_target := (phi.toOpenPartialHomeomorph.restrOpen V hV).open_target
  contMDiffOn_toFun := phi.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := phi.contMDiffOn_invFun.mono inter_subset_left
theorem lSp (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (j : ℕ) (K : Set L.limit.rS.carrier) (hK : IsCompact K)
    (hKU : K ⊆ L.exhaustion.space j) {eta : ℝ} (jh : 0 < eta) (a0o : eta < 1) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    ∃ k₀ : ℕ, j ≤ k₀ ∧ ∀ k ≥ k₀,
      let f : L.limit.rS.carrier → cZ :=
        fun z => ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      ∀ y : L.limit.carrier.carrier, ∀ r : ℝ, 0 < r →
        closure ((L.limit.flow.metric 0).ball y r) ⊆ interior K →
        (E.flow.metric (t (L.subsequence k))).ball (f y)
          (r / Real.sqrt ((afJ P E t x ht hR).scale (L.subsequence k) /
            (1 - eta))) ⊆ f '' (L.limit.flow.metric 0).ball y r := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  obtain ⟨k₀, dp2, acM⟩ := fWl
    P E t x ht hR L j K hK hKU eta jh
  refine ⟨k₀, dp2, ?_⟩
  intro k hk
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (L.embedding k).iO
  have he : 0 < 1 - eta := sub_pos.mpr a0o
  have hA : 0 < Real.sqrt (Q / (1 - eta)) := Real.sqrt_pos.mpr (div_pos hQ he)
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  have htime := ((L.embedding k).forward 0 hzero L.limit.base).property
  let phi := dqj E.flow.base.flow (L.embedding k)
    (L.exhaustion.ak0 k) 0 hzero htime
  let psi := w7A phi (interior K) isOpen_interior
  intro f y r hr hball
  have hcompact : IsCompact (closure ((L.limit.flow.metric 0).ball y r)) :=
    hK.of_isClosed_subset isClosed_closure (hball.trans interior_subset)
  apply w7z (L.limit.flow.metric 0)
    (E.flow.metric (t (L.subsequence k))) psi hA hr y hcompact
  · intro z hz
    exact ⟨L.exhaustion.avu (dp2.trans hk)
      (hKU (interior_subset (hball hz))), hball hz⟩
  · intro z hz v
    have hzK : z ∈ K := interior_subset hz.2
    have h := (abs_le.mp (acM k hk z hzK v)).1
    change -(eta * (L.limit.flow.metric 0).inner z v v) ≤
      Q * (E.flow.metric (t (L.subsequence k))).inner (psi z)
        (mfderiv (𝓡 3) (𝓡 3) psi z v) (mfderiv (𝓡 3) (𝓡 3) psi z v) -
          (L.limit.flow.metric 0).inner z v v at h
    have afR : (L.limit.flow.metric 0).inner z v v ≤ Q / (1 - eta) *
        (E.flow.metric (t (L.subsequence k))).inner (psi z)
          (mfderiv (𝓡 3) (𝓡 3) psi z v) (mfderiv (𝓡 3) (𝓡 3) psi z v) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ he).mpr
      nlinarith
    exact (Real.sqrt_le_sqrt afR).trans_eq (Real.sqrt_mul (div_nonneg hQ.le he.le) _)
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
namespace PoincareMT.lN
variable {M N : Type*} [Qb M] [Qb N]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qe (Qa ℝ (Fin 3)) N]
  [Qh (𝓡 3) ∞ M] [Qh (𝓡 3) ∞ N]
private theorem w7u
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N) (f : M → N)
    {U : Set M} (hU : IsOpen U) (hf : Qg (𝓡 3) (𝓡 3) ∞ f U)
    {C : ℝ≥0} (hbound : ∀ z ∈ U, ∀ v : Qd (𝓡 3) z,
      h.cV (f z) (mfderiv (𝓡 3) (𝓡 3) f z v) ≤ C * g.cV z v)
    {x₀ x y : M} {r : ℝ≥0}
    (hball : ∀ z, g.edist x₀ z < (r : ℝ≥0∞) + r + r → z ∈ U)
    (hx : g.edist x₀ x < r) (hy : g.edist x₀ y < r) :
    h.edist (f x) (f y) ≤ (C : ℝ≥0∞) * g.edist x y := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  have hd : g.edist x y < (r : ℝ≥0∞) + r := by
    calc
      g.edist x y ≤ g.edist x x₀ + g.edist x₀ y := Manifold.riemannianEDist_triangle
      _ < (r : ℝ≥0∞) + r := ENNReal.add_lt_add
        (by simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using hx) hy
  let : (𝓝[>] (g.edist x y)).NeBot := nhdsGT_neBot_of_exists_gt ⟨_, hd⟩
  have hlim : Tendsto (fun R : ℝ≥0∞ => (C : ℝ≥0∞) * R)
      (𝓝[>] (g.edist x y)) (𝓝 ((C : ℝ≥0∞) * g.edist x y)) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hd)] with R hR a2H
  obtain ⟨gamma, hstart, j6, hsmooth, uj, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt (I := 𝓡 3) hR zero_lt_one
  have hmaps : MapsTo gamma (Icc (0 : ℝ) 1) U := by
    intro s hs
    apply hball
    have hprefix : g.edist x (gamma s) ≤ g.pathELength gamma 0 1 :=
      (Manifold.riemannianEDist_le_pathELength hsmooth.contMDiffOn hstart rfl hs.1).trans
        (Manifold.pathELength_mono le_rfl hs.2)
    calc
      g.edist x₀ (gamma s) ≤ g.edist x₀ x + g.edist x (gamma s) :=
        Manifold.riemannianEDist_triangle
      _ ≤ g.edist x₀ x + g.pathELength gamma 0 1 := add_le_add_right hprefix _
      _ < (r : ℝ≥0∞) + (r + r) := ENNReal.add_lt_add hx (uj.trans a2H)
      _ = (r : ℝ≥0∞) + r + r := (add_assoc _ _ _).symm
  have himage : Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 (f ∘ gamma) (Icc 0 1) :=
    (hf.of_le (by simp)).comp hsmooth.contMDiffOn hmaps
  have hdist : h.edist (f x) (f y) ≤ h.pathELength (f ∘ gamma) 0 1 :=
    Manifold.riemannianEDist_le_pathELength himage (congrArg f hstart)
      (congrArg f j6) zero_le_one
  have abf := eS1 g h f hU hf C.coe_nonneg
    hbound gamma 0 1 hsmooth.contMDiffOn hmaps
  rw [ENNReal.ofReal_coe_nnreal] at abf
  exact hdist.trans (abf.trans (mul_le_mul' le_rfl uj.le))
theorem pzr
    [T3Space M] [T3Space N] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (phi : Qf (𝓡 3) (𝓡 3) M N ∞)
    {U : Set M} (hU : IsOpen U) (ebW : U ⊆ phi.source) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z ∈ U, ∀ v : Qd (𝓡 3) z,
      h.cV (phi z) (mfderiv (𝓡 3) (𝓡 3) phi z v) ≤ C * g.cV z v)
    {A : Set M} (hA : MeasurableSet A) (hAU : A ⊆ U) :
    m7 h (phi '' A) ≤
      ENNReal.ofReal (C ^ 3) * m7 g A := by
  let : EMetricSpace M := g.toEMetricSpace
  let : EMetricSpace N := h.toEMetricSpace
  let c : ℝ≥0 := ⟨C, hC⟩
  let mu := ((m7 h).restrict phi.target).map phi.invFun
  have hlocal : ∀ x ∈ U, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∀ B : Set M, MeasurableSet B → B ⊆ V →
        mu B ≤ ENNReal.ofReal (C ^ 3) * m7 g B := by
    intro x hx
    obtain ⟨epsilon, hepsilon, cQ⟩ := EMetric.mem_nhds_iff.mp
      (hU.mem_nhds hx)
    obtain ⟨r, hr, azm⟩ := ENNReal.exists_nnreal_pos_mul_lt
      (a := (3 : ℝ≥0∞)) (by norm_num) hepsilon.ne'
    have a4A : (r : ℝ≥0∞) + r + r < epsilon := by
      convert azm using 1
      ring
    have hball : ∀ z, g.edist x z < (r : ℝ≥0∞) + r + r → z ∈ U := by
      intro z hz
      apply cQ
      change edist z x < epsilon
      rw [edist_comm]
      exact hz.trans a4A
    let V := {z : M | g.edist x z < (r : ℝ≥0∞)}
    have hV : IsOpen V := isOpen_lt (continuous_const.edist continuous_id) continuous_const
    have hxV : x ∈ V := by
      change edist x x < (r : ℝ≥0∞)
      simpa only [edist_self] using (ENNReal.coe_pos.mpr hr)
    have hVU : V ⊆ U := by
      intro z hz
      apply hball z
      exact hz.trans_le ((le_add_of_nonneg_right (show 0 ≤ (r : ℝ≥0∞) from bot_le)).trans
        (le_add_of_nonneg_right (show 0 ≤ (r : ℝ≥0∞) from bot_le)))
    have hlip : LipschitzOnWith c phi V := by
      intro y hy z hz
      exact w7u g h phi hU
        (phi.contMDiffOn_toFun.mono ebW) (C := c) hbound hball hy hz
    refine ⟨V, hV, hxV, ?_⟩
    intro B hB hBV
    have aE4 : mu B = m7 h (phi '' B) :=
      M10.dbT phi.toOpenPartialHomeomorph
        (m7 h) hB ((hBV.trans hVU).trans ebW)
    rw [aE4]
    have dDH := (hlip.mono hBV).hausdorffMeasure_image_le (d := (3 : ℝ)) (by norm_num)
    rw [show (c : ℝ≥0∞) ^ (3 : ℝ) = (c : ℝ≥0∞) ^ (3 : ℕ) from
      ENNReal.rpow_natCast _ _] at dDH
    have xg : (c : ℝ≥0∞) ^ 3 = ENNReal.ofReal (C ^ 3) := by
      rw [ENNReal.ofReal_pow hC]
      exact congrArg (fun a : ℝ≥0∞ => a ^ (3 : ℕ)) ENNReal.ofReal_coe_nnreal.symm
    rw [xg] at dDH
    change aO1 3 * Measure.hausdorffMeasure (3 : ℝ) (phi '' B) ≤
      ENNReal.ofReal (C ^ 3) *
        (aO1 3 * Measure.hausdorffMeasure (3 : ℝ) B)
    exact (mul_le_mul' le_rfl dDH).trans_eq (mul_left_comm _ _ _)
  have ahv := M10.ebz hlocal hA hAU
  have aE4 : mu A = m7 h (phi '' A) :=
    M10.dbT phi.toOpenPartialHomeomorph
      (m7 h) hA (hAU.trans ebW)
  exact aE4 ▸ ahv
theorem pzs
    [T3Space M] [T3Space N] [SecondCountableTopology N]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (phi : Qf (𝓡 3) (𝓡 3) M N ∞)
    {U : Set M} (hU : IsOpen U) (ebW : U ⊆ phi.source) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z ∈ U, ∀ v : Qd (𝓡 3) z,
      g.cV z v ≤ C * h.cV (phi z) (mfderiv (𝓡 3) (𝓡 3) phi z v))
    {A : Set M} (hA : IsOpen A) (hAU : A ⊆ U) :
    m7 g A ≤
      ENNReal.ofReal (C ^ 3) * m7 h (phi '' A) := by
  let psi : Qf (𝓡 3) (𝓡 3) M N ∞ := {
    toPartialEquiv := phi.toPartialEquiv.restr U
    open_source := phi.open_source.inter hU
    open_target := (phi.toOpenPartialHomeomorph.restrOpen U hU).open_target
    contMDiffOn_toFun := phi.contMDiffOn_toFun.mono inter_subset_left
    contMDiffOn_invFun := phi.contMDiffOn_invFun.mono inter_subset_left
  }
  have bo3 : A ⊆ psi.source := fun _ hx => ⟨ebW (hAU hx), hAU hx⟩
  have himage : IsOpen (psi '' A) :=
    psi.toOpenPartialHomeomorph.isOpen_image_of_subset_source hA bo3
  have htarget : psi '' A ⊆ psi.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact psi.map_source (bo3 hz)
  have yQ := pzv g h psi C
    (fun z hz => hbound z hz.2)
  have z9 := pzr h g psi.symm
    psi.open_target Subset.rfl hC yQ himage.measurableSet htarget
  have heq : psi.invFun '' (psi '' A) = A := by
    rw [image_image]
    apply subset_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have hleft : psi.invFun (psi z) = z := psi.left_inv (bo3 hz)
      change psi.invFun (psi z) ∈ A
      rwa [hleft]
    · intro z hz
      exact ⟨z, hz, psi.left_inv (bo3 hz)⟩
  change m7 g (psi.invFun '' (psi '' A)) ≤
    ENNReal.ofReal (C ^ 3) * m7 h (phi '' A) at z9
  rwa [heq] at z9
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.ah5
theorem w92 {epsilon u ell L : ℝ}
    {x y : cZ} (N : ah5 epsilon⁻¹ x)
    (g : RiemannianMetric 3 cZ) (he : 0 < epsilon)
    (aZV : epsilon ≤ 1 / 24) (hu : u ∈ Icc (-1) 0)
    (hL : L < ell) (atN : ell < epsilon⁻¹)
    (lZ : acF epsilon u (oP g N.coordinate))
    (hy : y ∈ N.carrier) (jRH : |(N.inverse y).2| ≤ L) :
    g.ball y ((ell - L) / 2) ⊆ N.carrier := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : cZ → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro z hz
  by_contra hout
  obtain ⟨gamma, hzero, hone, hsmooth, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hz
  have hstart : gamma 0 ∈ N.coordinate '' (univ ×ˢ Ioo (-ell) ell) := by
    rw [hzero]
    exact ⟨N.inverse y, ⟨mem_univ _, abs_lt.mp (jRH.trans_lt hL)⟩,
      N.aZ2 hy⟩
  obtain ⟨t, ht, abC, bqV⟩ := N.w9J atN
    gamma hsmooth.continuousOn hstart (hone ▸ hout)
  let clock : ℝ → ℝ := fun s => t * s
  let eta := gamma ∘ clock
  have lB : ContDiff ℝ 1 clock := contDiff_const.mul contDiff_id
  have cuX : MapsTo clock (Icc (0 : ℝ) 1) (Icc 0 t) := by
    intro s hs
    exact ⟨mul_nonneg ht.1.le hs.1,
      (mul_le_mul_of_nonneg_left hs.2 ht.1.le).trans_eq (mul_one t)⟩
  have cQ : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2
  have jh : Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 eta (Icc 0 1) :=
    (hsmooth.mono cQ).comp lB.contMDiff.contMDiffOn cuX
  have himage : MapsTo eta (Icc (0 : ℝ) 1) N.carrier :=
    fun s hs => N.fWq atN (abC _ (cuX hs))
  have hmon : MonotoneOn clock (Icc (0 : ℝ) 1) := by
    intro a _ b _ hab
    exact mul_le_mul_of_nonneg_left hab ht.1.le
  have hd : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 3) gamma (Icc (clock 0) (clock 1)) := by
    simpa only [clock, mul_zero, mul_one] using
      (hsmooth.mono cQ).mdifferentiableOn one_ne_zero
  have u7 : g.pathELength eta 0 1 = g.pathELength gamma 0 t := by
    have h := Manifold.pathELength_comp_of_monotoneOn (I := 𝓡 3) (M := cZ) zero_le_one
      hmon (lB.differentiable one_ne_zero).differentiableOn hd
    convert! h using 1
    simp only [clock, mul_zero, mul_one]
    rfl
  have ebY : g.pathELength eta 0 1 ≤ g.pathELength gamma 0 1 :=
    u7.le.trans (Manifold.pathELength_mono le_rfl ht.2)
  have hax := N.lSr g he aZV hu lZ eta jh himage
  have dAU : eta 0 = y := by simpa only [eta, Function.comp_apply, clock, mul_zero] using hzero
  have d7k : eta 1 = gamma t := by simp only [eta, Function.comp_apply, clock, mul_one]
  rw [dAU, d7k, edist_dist, Real.dist_eq] at hax
  have bWB : ell - L ≤ |(N.inverse y).2 - (N.inverse (gamma t)).2| := by
    have h := abs_sub_abs_le_abs_sub (N.inverse (gamma t)).2 (N.inverse y).2
    rw [bqV, abs_sub_comm (N.inverse (gamma t)).2 (N.inverse y).2] at h
    linarith only [h, jRH]
  have hbound := (ENNReal.ofReal_le_ofReal bWB).trans hax
  have hstrict : 2 * g.pathELength eta 0 1 < ENNReal.ofReal (ell - L) := by
    calc
      2 * g.pathELength eta 0 1 ≤ 2 * g.pathELength gamma 0 1 := mul_le_mul_right ebY 2
      _ < 2 * ENNReal.ofReal ((ell - L) / 2) :=
        ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) uj
      _ = ENNReal.ofReal (2 * ((ell - L) / 2)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal (ell - L) := by congr 1; ring
  exact (not_lt_of_ge hbound) hstrict
end PoincareMT.ah5
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem xbv (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (coordinate : e8 → L.limit.rS.carrier)
      (delta epsilon S : ℝ) (_hd : 0 < delta) (_he : 0 < epsilon) (_hS : 0 < S)
      (_hde : delta ≤ epsilon / 4)
      (_hcoord : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
        (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹))
      (j : ℕ) (_hspace : MapsTo coordinate (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹)
        (L.exhaustion.space j))
      (I J : Set ℝ) (_hJ : IsCompact J) (_hJt : J ⊆ Iic 0) (_hIJ : I ⊆ J)
      (_hC : aiP delta I
        (fun u z v w => S * oP (L.limit.flow.metric u) coordinate z v w)),
      let F (k : ℕ) (z : L.limit.rS.carrier) :=
        ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence k)
      ∃ N : ℕ, ∀ k ≥ N, aiP epsilon I
        (fun u z v w => (S * Q k) *
          oP (E.flow.metric (t (L.subsequence k) + u / Q k))
            (F k ∘ coordinate) z v w) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro coordinate delta epsilon S hd he hS hde jU j oD I J hJ hJt hIJ hC
  let F (k : ℕ) (z : L.limit.rS.carrier) :=
    ((L.embedding k).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence k)
  let B (k : ℕ) (u : ℝ) : abl := fun z v w => (S * Q k) *
    oP (E.flow.metric (t (L.subsequence k) + u / Q k))
      (F k ∘ coordinate) z v w
  let C (u : ℝ) : abl := fun z v w =>
    S * oP (L.limit.flow.metric u) coordinate z v w
  have hinv : epsilon⁻¹ < delta⁻¹ := inv_strictAnti₀ hd (by linarith)
  have lU : (univ : Set aZ) ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹ ⊆
      univ ×ˢ Ioo (-delta⁻¹) delta⁻¹ := by
    intro z hz
    exact ⟨mem_univ _, (neg_lt_neg hinv).trans_le hz.2.1, hz.2.2.trans_lt hinv⟩
  have hsmooth (k : ℕ) (hk : j ≤ k) (u A : ℝ) :
      akJ delta (fun z v w => A *
        oP (E.flow.metric (t (L.subsequence k) + u / Q k))
          (F k ∘ coordinate) z v w) := by
    have htime : t (L.subsequence k) + 0 / Q k ∈ Ico 0 E.flow.base.lifetime :=
      ((L.embedding k).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ L.limit.base).property
    have hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (F k) (L.exhaustion.space k) :=
      (ase htime).contMDiff.comp_contMDiffOn
        ((L.embedding k).aa6 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩)
    exact ewM _ _ delta A
      (hF.comp jU (fun z hz => L.exhaustion.avu hk (oD hz)))
  have fWp (D : abl) (hD : akJ delta D)
      (q : aZ) (s : ℝ) (hs : s ∈ Icc (-epsilon⁻¹) epsilon⁻¹) (a b : Fin 3) :
      ContDiffAt ℝ ∞ (fun y => vh D
        (chartAt E2 q) y a b) (0, s) := by
    apply (hD q a b).contDiffAt
    apply ((chartAt E2 q).open_target.prod isOpen_Ioo).mem_nhds
    exact ⟨by rw [bVK]; trivial,
      (neg_lt_neg hinv).trans_le hs.1, hs.2.trans_lt hinv⟩
  have bPr (u A : ℝ) : akJ delta
      (fun z v w => A * oP (L.limit.flow.metric u) coordinate z v w) :=
    ewM (L.limit.flow.metric u) coordinate delta A jU
  obtain ⟨N, hN⟩ := pzB ⌊epsilon⁻¹⌋₊ J hJ
    (fun u hu => (hJt hu).trans_lt zero_lt_one) epsilon⁻¹
    (fun k => B (k + j)) (fun _ => C)
    (fun k u _ => fWp _ (hsmooth (k + j) (Nat.le_add_left _ _) u (S * Q (k + j))))
    (fun _ u _ => fWp _ (bPr u S)) (by
      intro r _ a b eta jh
      obtain ⟨K, hK⟩ := pzC P E t x ht hR L
        coordinate (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹) (isOpen_univ.prod isOpen_Ioo)
        jU epsilon⁻¹ lU j (fun q s hs => oD (lU ⟨mem_univ q, hs⟩))
        J hJ hJt r a b (eta / S) (div_pos jh hS)
      refine ⟨K, ?_⟩
      intro k hk u hu q s hs
      have hbase := hK (k + j) (hk.trans (Nat.le_add_right _ _)) u hu q s hs
      let f (y : n6) :=
        vh (fun z v w => Q (k + j) *
          oP (E.flow.metric (t (L.subsequence (k + j)) + u / Q (k + j)))
            (F (k + j) ∘ coordinate) z v w) (chartAt E2 q) y a b -
        vh
          (oP (L.limit.flow.metric u) coordinate) (chartAt E2 q) y a b
      have hf : ContDiffAt ℝ r f (0, s) := by
        have fO := fWp _ (hsmooth (k + j) (Nat.le_add_left _ _) u (Q (k + j)))
          q s hs a b
        have kJ := fWp _ (bPr u 1) q s hs a b
        simp only [one_mul] at kJ
        exact (fO.sub kJ).of_le (by norm_cast; exact le_top)
      have heq : (fun y => vh (B (k + j) u)
          (chartAt E2 q) y a b - vh (C u)
            (chartAt E2 q) y a b) = S • f := by
        funext y
        change (S * Q (k + j)) * _ - S * _ = S * (Q (k + j) * _ - _)
        dsimp only [vh]
        ring
      rw [heq, iteratedFDeriv_const_smul_apply hf, norm_smul, Real.norm_eq_abs,
        abs_of_pos hS]
      simpa only [mul_comm] using (lt_div_iff₀ hS).mp hbase)
    (epsilon ^ 2 / 8) (by positivity)
  refine ⟨N + j, fun k hk => ?_⟩
  have hjk : j ≤ k := by omega
  have hkj : N ≤ k - j := by omega
  apply hC.pzD (eta := epsilon ^ 2 / 8) hd (by linarith)
    (fun u hu => (hJt (hIJ hu)).trans_lt zero_lt_one)
  · intro u _ q a b
    exact (hsmooth k hjk u (S * Q k) q a b).mono
      (prod_mono subset_rfl (Ioo_subset_Ioo (neg_le_neg hinv.le) hinv.le))
  · have hsq := pow_le_pow_left₀ hd.le hde 2
    nlinarith [sq_pos_of_pos he]
  · intro u hu z hz
    have h := (hN (k - j) hkj u (hIJ hu) z ⟨hz.1.le, hz.2.le⟩).le
    simpa only [Nat.sub_add_cancel hjk] using h
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN
theorem w8g
    {M N : Type*} [Qb M] [Qb N]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qe (Qa ℝ (Fin 3)) N]
    [Qh (𝓡 3) ∞ M] [Qh (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N) (f : M → N)
    (U : Set M) (hU : IsOpen U) (hf : Qg (𝓡 3) (𝓡 3) ∞ f U)
    (x : M) (r C : ℝ) (hC : 0 < C) (hball : g.ball x r ⊆ U)
    (hbound : ∀ z ∈ U, ∀ v : Qd (𝓡 3) z,
      h.cV (f z) (mfderiv (𝓡 3) (𝓡 3) f z v) ≤ C * g.cV z v) :
    f '' g.ball x r ⊆ h.ball (f x) (C * r) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨gamma, hstart, j6, hsmooth, uj, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt
      (show g.edist x y < ENNReal.ofReal r from hy) zero_lt_one
  have hmaps : MapsTo gamma (Icc (0 : ℝ) 1) U := by
    intro s hs
    apply hball
    have hprefix : g.edist x (gamma s) ≤ g.pathELength gamma 0 1 :=
      (Manifold.riemannianEDist_le_pathELength hsmooth.contMDiffOn hstart rfl hs.1).trans
        (Manifold.pathELength_mono le_rfl hs.2)
    exact hprefix.trans_lt uj
  have himage : Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 (f ∘ gamma) (Icc 0 1) :=
    (hf.of_le (by simp)).comp hsmooth.contMDiffOn hmaps
  have hdist : h.edist (f x) (f y) ≤ h.pathELength (f ∘ gamma) 0 1 :=
    Manifold.riemannianEDist_le_pathELength himage (congrArg f hstart)
      (congrArg f j6) zero_le_one
  have abf := eS1 g h f hU hf hC.le
    hbound gamma 0 1 hsmooth.contMDiffOn hmaps
  have hstrict := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hC).ne'
    ENNReal.ofReal_ne_top uj
  exact ((hdist.trans abf).trans_lt hstrict).trans_eq (ENNReal.ofReal_mul hC.le).symm
namespace aiF
theorem pzJ
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (r : ℝ) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ᶠ k in atTop,
      let Q := (afJ P E t x ht hR).scale (L.subsequence k)
      let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
      let G : RiemannianMetric 3 cZ :=
        M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
      let phi : L.limit.rS.carrier → cZ :=
        fun z => ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      phi '' (L.limit.flow.metric 0).ball L.limit.base r ⊆
        G.ball (x (L.subsequence k)) (2 * r) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  let g := L.limit.flow.metric 0
  let K : Set L.limit.rS.carrier := closure (g.ball L.limit.base r)
  have hcomplete : mC g := L.limit.complete 0 L.limit.zero_mem
  have hK : IsCompact K := Proofs.M09.bri g hcomplete L.limit.base r
  obtain ⟨j, hj⟩ := hK.elim_directed_cover L.exhaustion.space L.exhaustion.ak0
    (fun z _ => by rw [L.exhaustion.bDj]; exact mem_univ z)
    (fun i j => ⟨max i j, L.exhaustion.avu (le_max_left _ _),
      L.exhaustion.avu (le_max_right _ _)⟩)
  obtain ⟨N, hjN, acM⟩ := fWl
    P E t x ht hR L j K hK hj 1 zero_lt_one
  filter_upwards [eventually_ge_atTop N] with k hk
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (afJ P E t x ht hR).aez (L.subsequence k)
  let G : RiemannianMetric 3 cZ :=
    M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  let phi : L.limit.rS.carrier → cZ :=
    fun z => ((L.embedding k).forward 0 hzero z).val
  have hbase : phi L.limit.base = x (L.subsequence k) :=
    congrArg (fun p : (aNe E.flow.base.flow).point => p.2.val)
      (L.ay7 k _)
  have htime := ((L.embedding k).forward 0 hzero L.limit.base).property
  have hsub : g.ball L.limit.base r ⊆ L.exhaustion.space k :=
    fun _ hz => L.exhaustion.avu (hjN.trans hk) (hj (subset_closure hz))
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ phi (g.ball L.limit.base r) :=
    ((ase htime).contMDiff.comp_contMDiffOn
      ((L.embedding k).aa6 0 hzero)).mono hsub
  have hopen : IsOpen (g.ball L.limit.base r) := by
    let : EMetricSpace L.limit.carrier.carrier := g.toEMetricSpace
    change IsOpen {z | edist L.limit.base z < ENNReal.ofReal r}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have oM (y : L.limit.rS.carrier) (hy : y ∈ g.ball L.limit.base r)
      (v : TangentSpace (𝓡 3) y) :
      G.cV (phi y) (mfderiv (𝓡 3) (𝓡 3) phi y v) ≤ 2 * g.cV y v := by
    have h := (abs_le.mp (acM k hk y (subset_closure hy) v)).2
    have hv : 0 ≤ g.inner y v v := by
      by_cases hv : v = 0
      · simp only [hv, map_zero, le_refl]
      · exact (g.pos y v hv).le
    have hbound : 1 * G.inner (phi y) (mfderiv (𝓡 3) (𝓡 3) phi y v)
        (mfderiv (𝓡 3) (𝓡 3) phi y v) ≤ 4 * g.inner y v v := by
      change Q * (E.flow.metric (t (L.subsequence k))).inner (phi y)
        (mfderiv (𝓡 3) (𝓡 3) phi y v) (mfderiv (𝓡 3) (𝓡 3) phi y v) -
          g.inner y v v ≤ 1 * g.inner y v v at h
      change 1 * (Q * (E.flow.metric (t (L.subsequence k))).inner (phi y)
        (mfderiv (𝓡 3) (𝓡 3) phi y v) (mfderiv (𝓡 3) (𝓡 3) phi y v)) ≤ _
      linarith only [h, hv]
    have oM := gGB g G phi y v
      zero_lt_one (by norm_num : (0 : ℝ) ≤ 4) hbound
    norm_num at oM ⊢
    exact oM
  change phi '' g.ball L.limit.base r ⊆ G.ball (x (L.subsequence k)) (2 * r)
  rw [← hbase]
  exact w8g g G phi (g.ball L.limit.base r)
    hopen hf L.limit.base r 2 (by norm_num) Subset.rfl oM
end aiF
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem xcl
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (N : d9 (L.limit.flow.metric 0)) (_he : N.epsilon ≤ 1 / 24)
      (_hcompact : IsCompact (closure N.carrier))
      (j : ℕ) (_hstage : closure N.carrier ⊆ L.exhaustion.space j)
      (I J : Set ℝ) (_hJ : IsCompact J) (_hJt : J ⊆ Iic 0) (_hIJ : I ⊆ J)
      (_hclose : aiP N.epsilon I
        (fun u => oP (L.limit.flow.metric u) N.cO)),
      let F (k : ℕ) (z : L.limit.rS.carrier) :=
        ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence k)
      ∀ᶠ k in atTop, aiP N.epsilon I
        (fun u z v w => Q k *
          oP (E.flow.metric (t (L.subsequence k) + u / Q k))
            (F k ∘ N.cO) z v w) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro N he hcompact j agz I J hJ hJt hIJ lZ
  let F (k : ℕ) (z : L.limit.rS.carrier) :=
    ((L.embedding k).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence k)
  let B (k : ℕ) (u : ℝ) : abl := fun z v w => Q k *
    oP (E.flow.metric (t (L.subsequence k) + u / Q k))
      (F k ∘ N.cO) z v w
  let C (u : ℝ) := oP (L.limit.flow.metric u) N.cO
  have hsmooth (k : ℕ) (hk : j ≤ k) (u : ℝ) :
      akJ N.epsilon (B k u) := by
    have htime : t (L.subsequence k) + 0 / Q k ∈ Ico 0 E.flow.base.lifetime :=
      ((L.embedding k).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ L.limit.base).property
    have hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (F k) (L.exhaustion.space k) :=
      (ase htime).contMDiff.comp_contMDiffOn
        ((L.embedding k).aa6 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩)
    exact ewM _ _ N.epsilon (Q k)
      (hF.comp N.acz (fun z hz => L.exhaustion.avu hk
        (agz (subset_closure (N.cCb.map_source hz)))))
  have bPr (u : ℝ) : akJ N.epsilon (C u) := by
    simpa only [one_mul] using ewM
      (L.limit.flow.metric u) N.cO N.epsilon 1 N.acz
  have hAt (D : abl) (hD : akJ N.epsilon D)
      (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a b : Fin 3) :
      ContDiffAt ℝ ∞ (fun y => vh D (chartAt E2 q) y a b)
        (0, s) := by
    apply (hD q a b).contDiffAt
    apply ((chartAt E2 q).open_target.prod isOpen_Ioo).mem_nhds
    exact ⟨by rw [bVK]; trivial, hs⟩
  obtain ⟨eta, jh, aby⟩ := lZ.pzA
    (fun u hu => (hJt (hIJ hu)).trans_lt zero_lt_one)
  obtain ⟨K, hK⟩ := pAH ⌊N.epsilon⁻¹⌋₊ J hJ
    (fun u hu => (hJt hu).trans_lt zero_lt_one) N.epsilon⁻¹
    (fun k => B (k + j)) (fun _ => C)
    (fun k u _ => hAt _ (hsmooth (k + j) (Nat.le_add_left _ _) u))
    (fun _ u _ => hAt _ (bPr u)) (by
      intro r hr a b d hd
      obtain ⟨K, hK⟩ := pzZ P E t x ht hR L
        N he hcompact j agz J hJ hJt r hr a b d hd
      exact ⟨K, fun k hk => hK (k + j) (hk.trans (Nat.le_add_right _ _))⟩) eta jh
  filter_upwards [eventually_ge_atTop (K + j)] with k hk
  have hjk : j ≤ k := by omega
  have hkj : K ≤ k - j := by omega
  apply aby (B k) (fun u _ => hsmooth k hjk u)
  intro u hu z hz
  have h := (hK (k - j) hkj u (hIJ hu) z hz).le
  simpa only [Nat.sub_add_cancel hjk] using h
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem lST
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (N : d9 (L.limit.flow.metric 0)) (_he : N.epsilon ≤ 1 / 24)
      (_hconnection : N.connection = L.limit.flow.connection 0)
      (_hcompact : IsCompact (closure N.carrier))
      (j : ℕ) (_hstage : closure N.carrier ⊆ L.exhaustion.space j),
      ∀ᶠ k in atTop,
      let f (z : L.limit.rS.carrier) :=
        ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      acF N.epsilon 0 (fun z v w =>
        (E.flow.connection (t (L.subsequence k))).aF (f N.center) *
          oP (E.flow.metric (t (L.subsequence k)))
            (f ∘ N.cO) z v w) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro N he aeS hcompact j agz
  let F (k : ℕ) (z : L.limit.rS.carrier) :=
    ((L.embedding k).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence k)
  let S := N.scale⁻¹ ^ 2
  have hS : 0 < S := sq_pos_of_pos (inv_pos.mpr N.iO)
  have hQ (k : ℕ) : 0 < Q k :=
    (afJ P E t x ht hR).aez (L.subsequence k)
  have hscalar : S = (L.limit.flow.connection 0).aF N.center := by
    dsimp only [S]
    rw [N.aye, ← Real.rpow_neg N.aiy.le,
      ← Real.rpow_natCast, ← Real.rpow_mul N.aiy.le]
    norm_num
    rw [aeS]
  let B (k : ℕ) : abl := fun z v w => (S * Q (k + j)) *
    oP (E.flow.metric (t (L.subsequence (k + j))))
      (F (k + j) ∘ N.cO) z v w
  let C : abl := fun z v w =>
    S * oP (L.limit.flow.metric 0) N.cO z v w
  let a (k : ℕ) := ((E.flow.connection (t (L.subsequence (k + j)))).aF
    (F (k + j) N.center) / Q (k + j)) / S
  have hC : acF N.epsilon 0 C := N.aj0.close
  have hsmooth (k : ℕ) (A : ℝ) : akJ N.epsilon
      (fun z v w => A * oP (E.flow.metric (t (L.subsequence (k + j))))
        (F (k + j) ∘ N.cO) z v w) := by
    have htime : t (L.subsequence (k + j)) + 0 / Q (k + j) ∈
        Ico 0 E.flow.base.lifetime :=
      ((L.embedding (k + j)).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 (k + j)).le, le_rfl⟩ L.limit.base).property
    have hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (F (k + j))
        (L.exhaustion.space (k + j)) :=
      (ase htime).contMDiff.comp_contMDiffOn
        ((L.embedding (k + j)).aa6 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 (k + j)).le, le_rfl⟩)
    exact ewM _ _ N.epsilon A
      (hF.comp N.acz (fun z hz =>
        L.exhaustion.avu (Nat.le_add_left _ _)
          (agz (subset_closure (N.cCb.map_source hz)))))
  have ha : Tendsto a atTop (𝓝 1) := by
    have h := (pzn P E t x ht hR L N.center).div_const S
    rw [← hscalar, div_self hS.ne'] at h
    exact h.comp (tendsto_add_atTop_nat j)
  have hAt (D : abl) (hD : akJ N.epsilon D)
      (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (i j : Fin 3) :
      ContDiffAt ℝ ∞ (fun y => vh D (chartAt E2 q) y i j)
        (0, s) := by
    apply (hD q i j).contDiffAt
    apply ((chartAt E2 q).open_target.prod isOpen_Ioo).mem_nhds
    exact ⟨by rw [bVK]; trivial, hs⟩
  have nQ : ∀ r ≤ ⌊N.epsilon⁻¹⌋₊, ∀ i b : Fin 3, ∀ eta : ℝ, 0 < eta →
      ∃ K : ℕ, ∀ k ≥ K, ∀ q : aZ, ∀ s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹,
        ‖iteratedFDeriv ℝ r (fun y => vh (B k)
          (chartAt E2 q) y i b - vh C
            (chartAt E2 q) y i b) (0, s)‖ < eta := by
    intro r hr i b eta jh
    obtain ⟨K, hK⟩ := pzZ P E t x ht hR L
      N he hcompact j agz {0} isCompact_singleton (by simp) r hr i b
      (eta / S) (div_pos jh hS)
    refine ⟨K, ?_⟩
    intro k hk q s hs
    have hbase := hK (k + j) (hk.trans (Nat.le_add_right _ _)) 0 (mem_singleton 0) q s hs
    simp only [zero_div, add_zero] at hbase
    let f (y : n6) :=
      vh (fun z v w => Q (k + j) *
        oP (E.flow.metric (t (L.subsequence (k + j))))
          (F (k + j) ∘ N.cO) z v w) (chartAt E2 q) y i b -
      vh
        (oP (L.limit.flow.metric 0) N.cO) (chartAt E2 q) y i b
    have kJ := ewM
      (L.limit.flow.metric 0) N.cO N.epsilon 1 N.acz
    simp only [one_mul] at kJ
    have hf : ContDiffAt ℝ r f (0, s) :=
      ((hAt _ (hsmooth k (Q (k + j))) q s hs i b).sub
        (hAt _ kJ q s hs i b)).of_le (by norm_cast; exact le_top)
    have heq : (fun y => vh (B k) (chartAt E2 q) y i b -
        vh C (chartAt E2 q) y i b) = S • f := by
      funext y
      change (S * Q (k + j)) * _ - S * _ = S * (Q (k + j) * _ - _)
      dsimp only [vh]
      ring
    rw [heq, iteratedFDeriv_const_smul_apply hf, norm_smul, Real.norm_eq_abs, abs_of_pos hS]
    simpa only [mul_comm] using (lt_div_iff₀ hS).mp hbase
  have lZ := w9m N.epsilon_pos hC
    B (fun k => hsmooth k (S * Q (k + j))) a ha nQ
  obtain ⟨K, hK⟩ := eventually_atTop.mp lZ
  filter_upwards [eventually_ge_atTop (K + j)] with k hk
  have hjk : j ≤ k := by omega
  have hkj : K ≤ k - j := by omega
  have h := hK (k - j) hkj
  have heq : (fun z v w => a (k - j) * B (k - j) z v w) =
      (fun z v w => (E.flow.connection (t (L.subsequence k))).aF (F k N.center) *
        oP (E.flow.metric (t (L.subsequence k)))
          (F k ∘ N.cO) z v w) := by
    funext z v w
    dsimp only [a, B]
    rw [Nat.sub_add_cancel hjk]
    field_simp [hS.ne', (hQ k).ne']
  change acF N.epsilon 0 (fun z v w =>
    (E.flow.connection (t (L.subsequence k))).aF (F k N.center) *
      oP (E.flow.metric (t (L.subsequence k)))
        (F k ∘ N.cO) z v w)
  rw [← heq]
  exact h
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem w96
    (P : aov) (atlas : a4w)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (g : RiemannianMetric 3 L.limit.rS.carrier) (N : d9 g)
      (_hcenter : N.center = L.limit.base)
      (j : ℕ) (_hstage : closure N.carrier ⊆ L.exhaustion.space j)
      (delta epsilon : ℝ) (_hd : 0 < delta) (_he : 0 < epsilon)
      (_hehalf : epsilon < 1 / 2) (_hNd : N.epsilon ≤ delta)
      (_hde : delta ≤ epsilon / 4)
      (_hclose : aiP delta (Ioc (-(1 + epsilon)) 0)
        (fun u => oP (L.limit.flow.metric u) N.cO)),
      ∀ᶠ k in atTop, Nonempty (a6W atlas E.flow (t (L.subsequence k))
        epsilon (x (L.subsequence k)) (Ioc (-(1 + epsilon)) 0)) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro g N hcenter j agz delta epsilon hd he aSk hNd hde lZ
  have pz8 : (univ : Set aZ) ×ˢ Ioo (-delta⁻¹) delta⁻¹ ⊆
      univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    prod_mono subset_rfl (Ioo_subset_Ioo
      (neg_le_neg (inv_anti₀ N.epsilon_pos hNd)) (inv_anti₀ N.epsilon_pos hNd))
  have oD : MapsTo N.cO (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹)
      (L.exhaustion.space j) := fun _ hz =>
    agz (subset_closure (N.cCb.map_source (pz8 hz)))
  obtain ⟨K, hK⟩ := w7O P E t x ht hR L N.cO
    delta epsilon hd he hde (N.acz.mono pz8) j oD
    (Ioc (-(1 + epsilon)) 0) (Icc (-(1 + epsilon)) 0) isCompact_Icc
    (fun _ hu => hu.2) (fun _ hu => ⟨hu.1.le, hu.2⟩) lZ
  have htime := L.exhaustion.bJr (Icc (-(1 + epsilon)) 0) isCompact_Icc (by
    intro u hu
    simpa [acV] using hu.2)
  filter_upwards [eventually_ge_atTop j, eventually_ge_atTop K, htime] with k hj hk htk
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : Q = (E.flow.connection (t (L.subsequence k))).aF
      (x (L.subsequence k)) := cCa P E t x ht hR (L.subsequence k)
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  have iua : t (L.subsequence k) + 0 / Q ∈ Ico 0 E.flow.base.lifetime :=
    ((L.embedding k).forward 0 hzero L.limit.base).property
  let f := dqj E.flow.base.flow (L.embedding k)
    (L.exhaustion.ak0 k) 0 hzero iua
  have hsub : N.carrier ⊆ f.source := fun _ hy =>
    L.exhaustion.avu hj (agz (subset_closure hy))
  have hbase : f L.limit.base = x (L.subsequence k) := by
    have hb := L.ay7 k hzero
    exact congrArg (fun p : (aNe E.flow.base.flow).point => p.2.val) hb
  have hNe : N.epsilon ≤ epsilon := hNd.trans (hde.trans (by linarith))
  let iub := (N.fWn f hsub).restrict
    (inv_pos.mpr he) (inv_anti₀ N.epsilon_pos hNe)
  let patch : ah5 epsilon⁻¹ (x (L.subsequence k)) :=
    { iub with
      brd := by
        obtain ⟨q, hq⟩ := iub.brd
        exact ⟨q, hq.trans ((congrArg f hcenter).trans hbase)⟩ }
  refine ⟨{
    agF := ht (L.subsequence k)
    epsilon_pos := he
    aiJ := aSk
    ahx := E.ahx (ht (L.subsequence k)) (x (L.subsequence k))
    patch := patch
    eTu := ?_
    close := ?_
  }⟩
  · intro u hu
    have h := ((L.embedding k).forward u (htk ⟨hu.1.le, hu.2⟩) L.limit.base).property
    change t (L.subsequence k) + u / Q ∈ Ico 0 E.flow.base.lifetime at h
    rwa [hQ] at h
  · have h := hK k hk
    change aiP epsilon (Ioc (-(1 + epsilon)) 0)
      (fun u z v w => Q * oP
        (E.flow.metric (t (L.subsequence k) + u / Q)) patch.coordinate z v w) at h
    change aiP epsilon (Ioc (-(1 + epsilon)) 0)
      (fun u z v w => (E.flow.connection (t (L.subsequence k))).aF
        (x (L.subsequence k)) * oP
          (E.flow.metric (t (L.subsequence k) + u /
            (E.flow.connection (t (L.subsequence k))).aF (x (L.subsequence k))))
          patch.coordinate z v w)
    rwa [hQ] at h
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
open lN.aiF
noncomputable def toOrdinarySlice (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (N : d9 (F.metric t)) (aeS : N.connection = F.connection t) :
    d9 (metric F t) := by
  let e := ase ht
  let U := e.symm '' N.carrier
  have himage (y : (slice J t).carrier) (hy : y ∈ U) : e y ∈ N.carrier := by
    rcases hy with ⟨x, hx, rfl⟩
    exact hx
  let c : axX N.epsilon ≃ₜ U := N.coordinate.trans
    (e.symm.toHomeomorph.subtype (p := fun x => x ∈ N.carrier)
      (q := fun y => y ∈ U) (fun x => by
        constructor
        · intro hx
          exact ⟨x, hx, rfl⟩
        · rintro ⟨z, hz, heq⟩
          exact e.symm.injective heq ▸ hz))
  have hscalar : (lN.aiF.connection F t).aF (e.symm N.center) =
      N.connection.aF N.center := by
    rw [aeS]
    exact scalar_eq P F ht N.center
  refine {
    epsilon := N.epsilon
    epsilon_pos := N.epsilon_pos
    aiJ := N.aiJ
    scale := N.scale
    iO := N.iO
    center := e.symm N.center
    connection := lN.aiF.connection F t
    aiy := hscalar.symm ▸ N.aiy
    aye := N.aye.trans (congrArg (fun r : ℝ => r ^ (-1 / 2 : ℝ))
      hscalar.symm)
    carrier := U
    rO := e.symm.toHomeomorph.isOpenMap _ N.rO
    coordinate := c
    cO := e.symm ∘ N.cO
    cO_eq := fun z => congrArg e.symm (N.cO_eq z)
    acz := e.symm.contMDiff.comp_contMDiffOn N.acz
    dD := N.dD ∘ e
    aa3 := fun y hy => N.aa3 (e y) (himage y hy)
    dD_left := ?_
    dD_right := ?_
    afX := N.afX.comp e.contMDiff.contMDiffOn
      (fun y hy => himage y hy)
    lK := e.symm '' N.lK
    amF := by rw [N.amF, image_image]; rfl
    aay := mem_image_of_mem e.symm N.aay
    abQ := image_mono N.abQ
    aj0 := ?_
  }
  · intro z
    change N.dD (e (e.symm (N.coordinate z).val)) = (z.1, z.2.val)
    rw [e.apply_symm_apply]
    exact N.dD_left z
  · intro y hy
    apply Subtype.ext
    change e.symm (N.coordinate ((N.dD (e y)).1,
      ⟨(N.dD (e y)).2, _⟩)).val = y
    exact (congrArg e.symm (congrArg Subtype.val
      (N.dD_right (e y) (himage y hy)))).trans (e.symm_apply_apply y)
  · constructor
    change acF N.epsilon 0 (fun z v w => N.scale⁻¹ ^ 2 *
      oP (metric F t)
        ((ase ht).symm ∘ N.cO) z v w)
    rw [xaJ]
    exact N.aj0.close
theorem toOrdinarySlice_region (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (N : d9 (F.metric t)) (aeS : N.connection = F.connection t)
    (a b : ℝ) :
    (N.toOrdinarySlice P F ht aeS).region a b =
      (ase ht).symm '' N.region a b := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hax, hxb⟩
    exact ⟨x, ⟨hx, hax, hxb⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hax, hxb⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hax, hxb⟩
end PoincareMT.d9
end
section
open Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
noncomputable def RiemannianMetric.enf
    {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x : Qa ℝ (Fin n)) {ι : Type*}
    (b : Module.Basis ι ℝ (Qa ℝ (Fin n))) :
    (r : Fin 3) → ι → ι →
      ContinuousMultilinearMap ℝ (fun _ : Fin r.val => Qa ℝ (Fin n)) ℝ :=
  fun r i j => iteratedFDeriv ℝ r.val (fun y => g.inner y (b i) (b j)) x
theorem aO.nQc
    {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (D : aO g) (x : Qa ℝ (Fin n))
    {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (Qa ℝ (Fin n))) {α : ℝ} (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (h : RiemannianMetric n (Qa ℝ (Fin n))) (D' : aO h),
      (∀ r : ℕ, r ≤ 2 → ∀ i j : ι,
        ‖iteratedFDeriv ℝ r (fun y => h.inner y (b i) (b j)) x -
          iteratedFDeriv ℝ r (fun y => g.inner y (b i) (b j)) x‖ < δ) →
      |D'.aF x - D.aF x| < α ∧
        ∀ i j : ι, |D'.e4 x (b i) (b j) - D.e4 x (b i) (b j)| < α := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let Data := (h : RiemannianMetric n (Qa ℝ (Fin n))) × aO h
  let J := fun p : Data => p.1.enf x b
  let L := Filter.comap J (𝓝 (g.enf x b))
  have hJ : Tendsto J L (𝓝 (g.enf x b)) := tendsto_comap
  have qO (r : ℕ) (hr : r ≤ 2) (i j : ι) :
      Tendsto (fun p : Data => iteratedFDeriv ℝ r
        (fun y => p.1.inner y (b i) (b j)) x) L
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b i) (b j)) x)) := by
    let k : Fin 3 := ⟨r, by omega⟩
    exact ((continuous_apply j).tendsto _).comp
      (((continuous_apply i).tendsto _).comp
        (((continuous_apply k).tendsto _).comp hJ))
  let F := fun p : Data =>
    (p.2.aF x, fun i j : ι => p.2.e4 x (b i) (b j))
  let y₀ := (D.aF x, fun i j : ι => D.e4 x (b i) (b j))
  have hF : Tendsto F L (𝓝 y₀) :=
    (aO.d3a
      (fun p : Data => p.2) D x b qO).prodMk_nhds
      (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
        aO.fDk
          (fun p : Data => p.2) D x (b i) (b j) b qO)
  obtain ⟨δ, hδ, hbound⟩ := (Metric.nhds_basis_ball.comap J).mem_iff.mp
    (hF (Metric.ball_mem_nhds y₀ hα))
  refine ⟨δ, hδ, ?_⟩
  intro h D' hj
  have lZ : J ⟨h, D'⟩ ∈ Metric.ball (g.enf x b) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro r
    rw [dist_pi_lt_iff hδ]
    intro i
    rw [dist_pi_lt_iff hδ]
    intro j
    simpa only [dist_eq_norm, J, RiemannianMetric.enf] using
      hj r.val (by omega) i j
  have h := hbound lZ
  simpa only [Set.mem_preimage, Metric.mem_ball, F, y₀, Prod.dist_eq,
    max_lt_iff, dist_pi_lt_iff hα, Real.dist_eq] using h
end PoincareMT
end
section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT
open q6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
theorem sJ2 (g : RiemannianMetric n M)
    (regular : fDZ g) : nTi g := by
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (Qa ℝ (Fin n)) M
  intro alpha f ha har hf hn hmin heq
  have ajC := (nTj g alpha f ha
    (fun j => (har j).1) hf hn hmin).2.1
  have ha2 (j : ℕ) : 1 ≤ alpha j ∧ alpha j ≤ 2 := ⟨(har j).1, by linarith [(har j).2]⟩
  have equation := fun (p : M) (u : aW → Qa ℝ (Fin n))
    (V : Fin 2 → aW → Qa ℝ (Fin n)) (center : aW) (radius : ℝ)
    (S : aRJ g p 1 u V center radius) (hs : ContDiffAt ℝ ∞ u center) =>
      nTB S hs
  by_cases hbounded : ∃ B : ℝ, ∀ j p, 2 * aPv g (f j) p ≤ B
  · obtain ⟨B, hB⟩ := hbounded
    exact sNc g regular equation alpha f hf hn ha ha2 heq ajC hB
  · exact sMY g regular equation alpha f hf ha ha2 heq ajC hbounded
end PoincareMT
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp adw Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qc E2 S2}
private theorem cDg (data : ayn M P p e) (y : E3) :
    data.toalJ.flatten y 2 = inner Real (M.v : E3) y :=
  (data.bjF (data.D y)).trans (data.brz y)
theorem zON
    (data : ayn M P p e)
    (Φ : Real → Real → Qi (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qi (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh) :
    {q : S2 | inner Real (M.v : E3) (data.toalJ.aa7 q) =
        data.ends.adM} =
      ⋃ j : data.ends.aLu,
        data.am9 (data.labels.symm (.inr j)) '' sphere (0 : E2) 1 := by
  let d := data.toalJ
  have hb : data.ends.adM ∈ d.I := ⟨data.ends.bwz.le, le_rfl⟩
  ext q
  constructor
  · intro hq
    have hy : d.flatten (d.aa7 q) ∈ d.aqh := by
      refine mem_iUnion.mpr ⟨data.ends.adM, mem_iUnion.mpr ⟨hb, ?_⟩⟩
      refine ⟨?_, (cDg data _).trans hq⟩
      change Saddle.toE3 (Saddle.toE2 (d.flatten (d.aa7 q))) data.ends.adM ∈
        d.flatten '' (d.aa7 '' sphere (0 : E3) 1)
      have hc : Saddle.toE3 (Saddle.toE2 (d.flatten (d.aa7 q))) data.ends.adM =
          d.flatten (d.aa7 q) := by
        rw [← hq, ← cDg data]
        ext k
        fin_cases k <;> rfl
      rw [hc]
      exact mem_image_of_mem _ (mem_image_of_mem _ q.property)
    rw [← eY1 data Φ χ H hH hχ apm] at hy
    obtain ⟨y, hy, hHy⟩ := hy
    obtain ⟨z, hz⟩ := mem_iUnion.mp hy
    obtain ⟨hzI, hy⟩ := mem_iUnion.mp hz
    obtain ⟨w, ⟨a, rfl⟩, hw⟩ := hy.1
    have hwy : d.flatten (g a) = y := by
      rw [hw]
      ext k
      fin_cases k
      · rfl
      · rfl
      · exact hy.2.symm
    have ha : inner Real (M.v : E3) (g a) = data.ends.adM := by
      have ht := congrArg (fun x : E3 => x 2) hHy
      rw [hH] at ht
      change y 2 = d.flatten (d.aa7 q) 2 at ht
      rw [← hwy, cDg, cDg] at ht
      exact ht.trans hq
    have hac : a ∈ ⋃ j, range (data.ends.bt5 j) := by
      rw [data.ends.gNX]
      exact ha
    obtain ⟨j, c, rfl⟩ := mem_iUnion.mp hac
    let i := data.labels.symm (.inr j)
    have agN : data.labels i = .inr j := data.labels.apply_symm_apply _
    have lW : d.flatten (d.aa7 q) ∈
        range (fun c : S1 => d.flatten (d.aa7 (data.am9 i c))) := by
      rw [← iI6 data Φ χ H hH hχ apm ae0 i]
      refine ⟨c, ?_⟩
      simp only [a01, agN]
      change H (d.flatten (g (data.ends.bt5 j c))) = _
      rw [hwy]
      exact hHy
    obtain ⟨x, hx⟩ := lW
    exact mem_iUnion.mpr ⟨j, x, x.property,
      Subtype.val_injective (d.aa7.injective (d.flatten.injective hx))⟩
  · intro hq
    obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.mp hq
    exact (j71 data Φ χ H hH hχ apm ae0
      (data.labels.symm (.inr j)) j (data.labels.apply_symm_apply _)).2 x hx
theorem zOO
    (data : ayn M P p e)
    (Φ : Real → Real → Qi (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qi (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    {r : Real} (hr : 0 < r)
    (Q : Qi (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real (M.v : E3) (Q y) = inner Real (M.v : E3) y)
    (C : data.ends.aLu → Qc (S1 × Real) S2)
    (hCs : ∀ j, (C j).source = univ ×ˢ Ioo (-r) r)
    (aAA : ∀ j q z, z ∈ Ioo (-r) r →
      Q (data.toalJ.aa7 (C j (q, z))) =
        (-data.ends.adM + z) • (-(M.v : E3)) +
          ((Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
            (data.toalJ.aa7 (C j (q, 0))) : E3))
    (bwB : ∀ j, range (fun q : S1 => C j (q, 0)) =
      data.am9 (data.labels.symm (.inr j)) '' sphere (0 : E2) 1) :
    ∃ δ : Real, 0 < δ ∧ δ < r ∧ ∀ z ∈ Icc (-δ) δ,
      (fun q : S2 => Q (data.toalJ.aa7 q)) ''
        {q : S2 | inner Real (-(M.v : E3)) (data.toalJ.aa7 q) =
          -data.ends.adM + z} =
      ⋃ j, range (fun q : S1 => (-data.ends.adM + z) • (-(M.v : E3)) +
        ((Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
          (data.toalJ.aa7 (C j (q, 0))) : E3)) := by
  have bog (y : E3) : inner Real (-(M.v : E3)) (Q y) = inner Real (-(M.v : E3)) y := by
    simp only [inner_neg_left, hQ]
  let m : S2 → E3 := fun q => data.toalJ.aa7 q
  let h : S2 → Real := fun q => inner Real (-(M.v : E3)) (m q)
  have hh : Continuous h := continuous_const.inner
    (data.toalJ.aa7.contMDiff.continuous.comp continuous_subtype_val)
  have hCh (j) (q : S1) (z : Real) (hz : z ∈ Ioo (-r) r) :
      h (C j (q, z)) = -data.ends.adM + z := by
    have ht := congrArg Prod.fst ((aDg (by simpa only [norm_neg] using norm_eq_of_mem_sphere M.v)).symm_apply_apply
      (-data.ends.adM + z, (Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
        (m (C j (q, 0)))))
    change inner Real (-(M.v : E3)) ((-data.ends.adM + z) • (-(M.v : E3)) +
      ((Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto (m (C j (q, 0))) : E3)) = _ at ht
    change inner Real (-(M.v : E3)) (m (C j (q, z))) = _
    rw [← bog, aAA j q z hz]
    exact ht
  have hcover : {q | h q = -data.ends.adM} ⊆ ⋃ j, range (fun q : S1 => C j (q, 0)) := by
    change {q : S2 | inner Real (-(M.v : E3)) (data.toalJ.aa7 q) = _} ⊆ _
    have heq : {q : S2 | inner Real (-(M.v : E3)) (data.toalJ.aa7 q) =
        -data.ends.adM} =
        {q : S2 | inner Real (M.v : E3) (data.toalJ.aa7 q) =
          data.ends.adM} := by
      ext q
      simp only [mem_ofPred_eq, inner_neg_left, neg_inj]
    rw [heq, zON data Φ χ H hH hχ apm ae0]
    exact iUnion_mono (fun j => (bwB j).ge)
  obtain ⟨δ, hδ, hδr, ao2⟩ := qxF hh hr C hCs hCh hcover
  refine ⟨δ, hδ, hδr, ?_⟩
  intro z hz
  change (fun q => Q (m q)) '' {q | h q = -data.ends.adM + z} = _
  rw [ao2 z hz, image_iUnion]
  apply iUnion_congr
  intro j
  rw [← range_comp]
  apply congrArg range
  funext q
  exact aAA j q z ⟨by linarith [hz.1], by linarith [hz.2]⟩
theorem zOP
    (data : ayn M P p e)
    (Φ : Real → Real → Qi (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qi (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    {r : Real} (hr : 0 < r)
    (Q : Qi (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real (M.v : E3) (Q y) = inner Real (M.v : E3) y)
    (C : data.ends.aLu → Qc (S1 × Real) S2)
    (hCs : ∀ j, (C j).source = univ ×ˢ Ioo (-r) r)
    (aAA : ∀ j q z, z ∈ Ioo (-r) r →
      Q (data.toalJ.aa7 (C j (q, z))) =
        (-data.ends.adM + z) • (-(M.v : E3)) +
          ((Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
            (data.toalJ.aa7 (C j (q, 0))) : E3))
    (bwB : ∀ j, range (fun q : S1 => C j (q, 0)) =
      data.am9 (data.labels.symm (.inr j)) '' sphere (0 : E2) 1) :
    ∃ δ : Real, 0 < δ ∧ δ < r ∧ δ < data.ends.adM - data.ends.adT ∧
      ∀ z ∈ Icc 0 δ,
        (Q '' (data.toalJ.flatten.symm ''
          data.toalJ.aqh)) ∩
            {y | inner Real (-(M.v : E3)) y = -data.ends.adM + z} =
        ⋃ j, range (fun q : S1 => (-data.ends.adM + z) • (-(M.v : E3)) +
          ((Hemisphere.Plane (-(M.v : E3))).orthogonalProjectionOnto
            (data.toalJ.aa7 (C j (q, 0))) : E3)) := by
  have bog (y : E3) : inner Real (-(M.v : E3)) (Q y) = inner Real (-(M.v : E3)) y := by
    simp only [inner_neg_left, hQ]
  obtain ⟨ε, hε, hεr, ao2⟩ :=
    zOO data Φ χ H hH hχ apm ae0
      hr Q hQ C hCs aAA bwB
  let δ := min ε (data.ends.adM - data.ends.adT) / 2
  have o8 : 0 < data.ends.adM - data.ends.adT := sub_pos.mpr data.ends.bwz
  have hδ : 0 < δ := half_pos (lt_min hε o8)
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_left ε (data.ends.adM - data.ends.adT)]
  have mvv : δ < data.ends.adM - data.ends.adT := by
    dsimp [δ]; linarith [min_le_right ε (data.ends.adM - data.ends.adT)]
  refine ⟨δ, hδ, hδε.trans hεr, mvv, ?_⟩
  intro z hz
  rw [← ao2 z ⟨by linarith [hz.1], hz.2.trans hδε.le⟩]
  ext y
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hy⟩
    have hx' : data.toalJ.flatten
        (data.toalJ.flatten.symm x) ∈
          data.toalJ.aqh := by simpa only [Diffeomorph.apply_symm_apply] using hx
    obtain ⟨⟨q, hq, heq⟩, _⟩ := (frw data _).mp hx'
    refine ⟨⟨q, hq⟩, ?_, congrArg Q heq⟩
    change inner Real (-(M.v : E3)) (data.toalJ.aa7 q) = _
    rw [heq, ← bog]
    exact hy
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨data.toalJ.aa7 q, ?_, rfl⟩, ?_⟩
    · refine ⟨data.toalJ.flatten
        (data.toalJ.aa7 q), ?_, Diffeomorph.symm_apply_apply _ _⟩
      apply (frw data _).mpr
      refine ⟨mem_image_of_mem _ q.property, ?_⟩
      change data.ends.adT ≤ _ ∧ _ ≤ data.ends.adM
      have hqh : inner Real (M.v : E3) (data.toalJ.aa7 q) =
          data.ends.adM - z := by
        change inner Real (-(M.v : E3)) (data.toalJ.aa7 q) =
          -data.ends.adM + z at hq
        rw [inner_neg_left] at hq
        linarith
      rw [hqh]
      constructor <;> linarith [hz.1, hz.2]
    · change inner Real (-(M.v : E3)) (Q (data.toalJ.aa7 q)) = _
      rw [bog]
      exact hq
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem cWa.q7y
    {X ι : Type*} [Qb X]
    {e : ι → Qc X V3} {f : P2 → X} {S : Set P2} {R : Set X}
    {M : asJ f S} {i : M.Index} {l d : ℝ}
    (D : cWa (e := e) (R := R) M i l d) :
    ∃ (B : ∀ k, azb l d (D.source k))
      (τ : P2 × ℝ → X) (idx : Fin 2 → M.Index),
      e5 e τ (aeU l d) ∧
      τ '' aeU l d ⊆ interior R ∧
      (∀ z ∈ aeU l d, ∀ w ∈ aeU l d,
        τ z = τ w ↔ z.1 = w.1 ∧
          (z.2 : AddCircle (4 * l)) = (w.2 : AddCircle (4 * l))) ∧
      (∀ k t, t ∈ Icc 0 (4 * l) → ∀ u : Icc (-d) d,
        f ((B k).chart ⟨aen l (by linarith [D.depth_pos, D.a7g])
          ((t : AddCircle (4 * l)), u), ax1 D.depth_pos D.a7g _ u⟩) =
          τ (a05 k u, t)) ∧
      S ∩ f ⁻¹' (τ '' aeU l d) = D.source 0 ∪ D.source 1 ∧
      (∀ k, (fun p : m9 l d ↦ ((B k).chart p : P2)) ''
        {p | depth l p = 0} = M.pieces (idx k)) ∧
      ∀ k x, x ∈ D.source k → x ∈ aac f S → x ∈ M.pieces (idx k) := by
  classical
  obtain ⟨B, τ, hτ, himage, abD, hzero, hvalue⟩ :=
    q7z (ContinuousLinearEquiv.refl ℝ P2) e
      D.depth_pos D.a7g D.source D.chart D.bwT f D.iG
      D.iG_PL D.iG_fibers D.cWb
  let idx : Fin 2 → M.Index := fun k ↦ if D.label k = 0 then i else M.mate i
  have aqP (k) : (if D.label k = 0 then M.pieces i else M.pieces (M.mate i)) =
      M.pieces (idx k) := by dsimp [idx]; split_ifs <;> rfl
  have agG (k) (p : m9 l d) :
      ((B k).chart p : P2) ∈ M.pieces (idx k) ↔ depth l p = 0 := by
    rw [← aqP k]
    have hh := D.middle k ((D.chart k).symm ((B k).chart p))
    simpa only [Homeomorph.apply_symm_apply] using hh.trans (hzero k p)
  have hsource (k) : M.pieces (idx k) ⊆ D.source k := by
    rw [← aqP k, ← D.fvJ k]
    rintro x ⟨p, _, rfl⟩
    exact (D.chart k p).property
  refine ⟨B, τ, idx, hτ, himage.subset.trans D.iG_interior, abD, hvalue, ?_, ?_, ?_⟩
  · rw [himage, D.b3s]
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
  · intro k
    apply Subset.antisymm
    · rintro x ⟨p, hp, rfl⟩
      exact (agG k p).mpr hp
    · intro x hx
      let p := (B k).chart.symm ⟨x, hsource k hx⟩
      have hv : ((B k).chart p : P2) = x := congrArg Subtype.val ((B k).chart.apply_symm_apply _)
      exact ⟨p, (agG k p).mp (hv.symm ▸ hx), hv⟩
  · intro k x hx hdbl
    rw [← aqP k]
    exact (D.abc3 k).subset ⟨hx, hdbl⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem asJ.q6A
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3} {f : P2 → X} {R : Set X}
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    (M : asJ f J.space)
    (hf : e5 e f J.space) (he : j3 e R)
    (hin : MapsTo f J.space R)
    (cW : ∀ x ∈ J.space, f x ∈ frontier R ↔ x ∈ frontier J.space)
    (biL : Disjoint (aac f J.space) (frontier J.space))
    (mD : ∀ x ∈ J.space, ∀ y ∈ J.space, x ≠ y → f x = f y →
      Nonempty (arZ e f J.space R x y))
    (i : M.Index) (hself : M.mate i = i) :
    ∃ g : P2 → X, e5 e g J.space ∧ MapsTo g J.space R ∧
      EqOn g f (frontier J.space) ∧
      (∀ x ∈ J.space, g x ∈ frontier R ↔ x ∈ frontier J.space) ∧
      Disjoint (aac g J.space) (frontier J.space) ∧
      Qj (aac g J.space) ∧
      (∀ x ∈ J.space, ∀ y ∈ J.space, x ≠ y → g x = g y →
        Nonempty (arZ e g J.space R x y)) ∧
      IsLocallyInjective (fun x : J.space ↦ g x) ∧
      Nonempty (asJ g J.space) ∧
      Nat.card (ConnectedComponents (aac g J.space)) <
        Nat.card (ConnectedComponents (aac f J.space)) := by
  obtain ⟨D⟩ := M.abc5 J hJ rfl hf he mD
    (eDk hin cW biL) cW i hself
    (L := 1) (d := 1 / 8) (by norm_num) (by norm_num)
  have agG : (fun p : m9 1 (1 / 8 : ℝ) ↦ (D.chart p : P2)) ''
      {p | depth 1 p = 0} = M.pieces i := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      exact (D.middle p).mpr hp
    · intro x hx
      have hxT := (D.eDq.symm.subset hx).1
      let p := D.chart.symm ⟨x, hxT⟩
      have hp : (D.chart p : P2) = x := congrArg Subtype.val (D.chart.apply_symm_apply _)
      exact ⟨p, (D.middle p).mp (hp.symm ▸ hx), hp⟩
  have htrace : aac f J.space ∩ D.source = M.pieces i := by
    rw [inter_comm, D.eDq]
  exact abdw J hJ hf he hin cW biL mD
    (b := 1 / 16) D.depth_pos D.a7g (by norm_num) (by norm_num)
    D.iG D.iG_PL D.iG_fibers D.iG_interior D.dhe D.chart D.bwT
    D.cWb D.b3s M i agG htrace
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem anM.aa7j
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R)
    (hf : e5 e f D2) (he : j3 e R)
    (hin : MapsTo f D2 R) (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) :
    ∃ (g : V2 → X) (_model : anM e g R),
      e5 e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      aQS g D2 Q2 ≤ aQS f D2 Q2 ∧
      aTY g D2 Q2 = 0 := by
  classical
  generalize hn : aTY f D2 Q2 = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hzero : aTY f D2 Q2 = 0
    · exact ⟨f, old, hf, hin, fun _ _ ↦ rfl, cW, le_rfl, hzero⟩
    obtain ⟨i, m, P, hPi, hP, hPs, hiQ⟩ :=
      old.abks (Nat.pos_of_ne_zero hzero)
    have hstep : ∃ g : V2 → X, e5 e g D2 ∧
        MapsTo g D2 R ∧ EqOn g f Q2 ∧
        (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
        aQS g D2 Q2 ≤ aQS f D2 Q2 ∧
        aTY g D2 Q2 < aTY f D2 Q2 ∧
        Nonempty (anM e g R) := by
      by_cases hself : old.mate i = i
      · exact old.abkh hf he hin cW i hself hiQ
      · exact old.q9U hf he hin cW i hself P hP hPi hPs hiQ
    obtain ⟨g, hg, hgR, f81, gUf, iR6, abkt, ⟨model⟩⟩ := hstep
    obtain ⟨g', iR2, hg', iR0, abku, abkv, abkw, abkx⟩ :=
      ih (aTY g D2 Q2) (hn ▸ abkt) model hg hgR gUf rfl
    exact ⟨g', iR2, hg', iR0, abku.trans f81, abkv,
      abkw.trans iR6, abkx⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
theorem j3.qMc
    {X E ι κ ν : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite κ] [Finite ν]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X} {M : Set E}
    (hD : j3 e D) (hDc : IsConnected D) (hDR : D ⊆ R)
    (A r : κ → Set V4) (hA : ∀ i, c8 V3 (A i) (r i))
    (hAS : ∀ i, A i ⊆ Sphere)
    (aSX : Pairwise fun i j => Disjoint (A i) (A j))
    (hAo : ∀ i, IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (A i \ r i)))
    (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (G : R ≃ₜ M) (hG : ∀ x : R, (G x : E) = f x)
    (C : M ≃ₜ (Sphere \ ⋃ i, A i \ r i : Set V4)) (hC : C.f8)
    (hmark : ∀ x : R, (x : X) ∈ frontier R ↔ (C (G x) : V4) ∈ ⋃ i, r i)
    (S : ν → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier D = ⋃ i, S i) :
    let T := fun i => (fun x : R => (C (G x) : V4)) ''
      ((Subtype.val : R → X) ⁻¹' S i)
    ∃ B : ν → Set V4,
      (∀ i, c8 V3 (B i) (T i) ∧ B i ⊆ Sphere ∧
        IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (B i \ T i))) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∃ (u : D ≃ₜ (f '' D)) (H : (f '' D) ≃ₜ (Sphere \ ⋃ i, B i \ T i : Set V4)),
        H.f8 ∧ (∀ x : D, (u x : E) = f x) ∧
        (∀ x : D, (H (u x) : V4) = C (G ⟨x,hDR x.property⟩)) ∧
        (∀ i (x : D), (x : X) ∈ S i ↔ (H (u x) : V4) ∈ T i) ∧
        ∀ x : D, (x : X) ∈ frontier D ↔ (H (u x) : V4) ∈ ⋃ i, T i := by
  classical
  let T := fun i => (fun x : R => (C (G x) : V4)) ''
    ((Subtype.val : R → X) ⁻¹' S i)
  obtain ⟨B,hB,avM,_,hBP,_⟩ := hD.aaY8
    hDc hDR A r hA hAS aSX hAo f hf G hG C hC hmark S sS aP4 cW
  let P := Sphere \ ⋃ i, B i \ T i
  have mN9 : f '' D ⊆ M := by
    rintro _ ⟨x,hx,rfl⟩
    exact hG ⟨x,hDR hx⟩ ▸ (G ⟨x,hDR hx⟩).property
  have dWJ (x : R) : (x : X) ∈ D ↔ (G x : E) ∈ f '' D := by
    constructor
    · exact fun hx => ⟨x,hx,(hG x).symm⟩
    · rintro ⟨y,hy,hyx⟩
      have heq : (⟨y,hDR hy⟩ : R) = x :=
        G.injective (Subtype.ext ((hG ⟨y,hDR hy⟩).trans hyx))
      exact congrArg Subtype.val heq ▸ hy
  let u := G.aqz hDR mN9 dWJ
  have hu (x : D) : (u x : E) = f x := hG ⟨x,hDR x.property⟩
  have hPQ : P ⊆ Sphere \ ⋃ i, A i \ r i := by
    intro z hz
    obtain ⟨x,_,hxz⟩ := hBP.symm.subset hz
    exact hxz ▸ (C (G x)).property
  have hmem (x : M) : (x : E) ∈ f '' D ↔ (C x : V4) ∈ P := by
    constructor
    · rintro ⟨y,hy,hyx⟩
      apply hBP.subset
      refine ⟨⟨y,hDR hy⟩,hy,?_⟩
      exact congrArg (fun z : M => (C z : V4))
        (Subtype.ext ((hG ⟨y,hDR hy⟩).trans hyx))
    · intro hx
      obtain ⟨y,hy,hyx⟩ := hBP.symm.subset hx
      have heq : G y = x := C.injective (Subtype.ext hyx)
      exact ⟨y,hy,(hG y).symm.trans (congrArg Subtype.val heq)⟩
  obtain ⟨K,hK,hKs⟩ := Geometry.aSp.aaZo
    B T (fun i => (hB i).1) (fun i => (hB i).2.1) avM (fun i => (hB i).2.2)
  let H := C.aqz mN9 hPQ hmem
  have hH : H.f8 := hC.eBy mN9 hPQ hmem K hK hKs
  have hval (x : D) : (H (u x) : V4) = C (G ⟨x,hDR x.property⟩) := rfl
  have lW (i) (x : D) : (x : X) ∈ S i ↔ (H (u x) : V4) ∈ T i := by
    rw [hval]
    constructor
    · exact fun hx => ⟨⟨x,hDR x.property⟩,hx,rfl⟩
    · rintro ⟨y,hy,hyx⟩
      have heq : y = (⟨x,hDR x.property⟩ : R) :=
        G.injective (C.injective (Subtype.ext hyx))
      exact congrArg Subtype.val heq ▸ hy
  refine ⟨B,hB,avM,u,H,hH,hu,hval,lW,?_⟩
  intro x
  rw [cW]
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,(lW i x).mp hi⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,(lW i x).mpr hi⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem qLV
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X (Fin 3 → ℝ)}
    {d bd : Set P2} {region rE S F circle : Set X} (caps : Bool → Set X)
    (hd : c8 P2 d bd)
    (C : (d × unitInterval) ≃ₜ region) (p : P3 → X)
    (hp : e5 e p (d ×ˢ Icc (0 : ℝ) 1))
    (anH : ∀ z : (d ×ˢ Icc (0 : ℝ) 1 : Set P3),
      p z = (C ((Homeomorph.Set.prod _ _) z) : X))
    (adJ : ∀ b z, (C z : X) ∈ caps b ↔ z.2 = if b then 1 else 0)
    (cW : frontier region = rE ∪ (caps true ∪ caps false))
    (kS : region ∩ S = rE)
    (hF : IsClosed F) (cLz : ∀ b, Disjoint (caps b) F)
    (b4n : rE ∩ F = circle) :
    ∃ ρ : V2 × ℝ → X,
      e5 e ρ (closedBall (0 : V2) 1 ×ˢ I) ∧
      InjOn ρ (closedBall (0 : V2) 1 ×ˢ I) ∧
      MapsTo ρ (closedBall (0 : V2) 1 ×ˢ I) region ∧
      (∀ z ∈ closedBall (0 : V2) 1 ×ˢ I,
        ρ z ∈ S ↔ z.1 ∈ sphere (0 : V2) 1) ∧
      (∀ b : Bool,
        Disjoint (ρ '' (closedBall (0 : V2) 1 ×ˢ
          {if b then (1/2 : ℝ) else -(1/2)})) F) ∧
      (ρ '' (sphere (0 : V2) 1 ×ˢ J)) ∩ F = circle ∧
      region ∩ F ⊆ ρ '' (closedBall (0 : V2) 1 ×ˢ Ioo (-(1/2 : ℝ)) (1/2)) := by
  have hpi : InjOn p (d ×ˢ Icc (0 : ℝ) 1) := by
    intro z hz w hw hzw
    have hh : C ((Homeomorph.Set.prod _ _) ⟨z,hz⟩) =
        C ((Homeomorph.Set.prod _ _) ⟨w,hw⟩) := Subtype.ext
      ((anH ⟨z,hz⟩).symm.trans (hzw.trans (anH ⟨w,hw⟩)))
    exact congrArg Subtype.val ((Homeomorph.Set.prod _ _).injective (C.injective hh))
  have aSN : p '' (d ×ˢ Icc (0 : ℝ) 1) = region := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rw [anH ⟨z,hz⟩]
      exact (C _).property
    · intro x hx
      let z : (d ×ˢ Icc (0 : ℝ) 1 : Set P3) :=
        (Homeomorph.Set.prod _ _).symm (C.symm ⟨x,hx⟩)
      refine ⟨z,z.property,?_⟩
      rw [anH]
      change (C ((Homeomorph.Set.prod d (Icc (0 : ℝ) 1))
        ((Homeomorph.Set.prod d (Icc (0 : ℝ) 1)).symm (C.symm ⟨x,hx⟩))) : X) = x
      rw [Homeomorph.apply_symm_apply,C.apply_symm_apply]
  have kZ (z : P3) (hz : z ∈ d ×ˢ Ioo (0 : ℝ) 1) :
      p z ∈ S ↔ z.1 ∈ bd :=
    (qLW caps hd C p hp anH adJ cW kS
      hz.2.1 hz.2.2).2.2.2.1 z.1 hz.1
  have rP (z : P3) (hz : z ∈ d ×ˢ Icc (0 : ℝ) 1)
      (ht : z.2 = 0 ∨ z.2 = 1) : p z ∉ F := by
    rw [anH ⟨z,hz⟩]
    rcases ht with ht | ht
    · apply disjoint_left.mp (cLz false)
      apply (adJ false _).mpr
      exact Subtype.ext ht
    · apply disjoint_left.mp (cLz true)
      apply (adJ true _).mpr
      exact Subtype.ext ht
  obtain ⟨a,ρ,ha,has,hρ,hρi,oL,_,iMb,f5H,hall,sW⟩ :=
    aamo hd p hp hpi kZ hF rP
  refine ⟨ρ,hρ,hρi,?_,iMb,f5H,?_,?_⟩
  · intro z hz
    apply aSN.subset
    obtain ⟨w,hw,heq⟩ := oL.subset ⟨z,hz,rfl⟩
    exact ⟨w,⟨hw.1,by linarith [hw.2.1],by linarith [hw.2.2]⟩,heq⟩
  · simpa only [aSN,kS,b4n] using sW
  · simpa only [aSN] using hall
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry
namespace PoincareMT.aY.gSH
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set P2)
local notation "Cube" => (Square ×ˢ I : Set P3)
local notation "Extended" => (Set.prod Square (Icc (-2 : ℝ) 2) : Set P3)
local notation "OpenCube" => (Set.prod (Set.prod (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)) (Ioo (-1 : ℝ) 1))
local notation "OpenExtended" => (Set.prod (Set.prod (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)) (Ioo (-2 : ℝ) 2))
def stretch : P3 ≃ᴬ[ℝ] P3 :=
  ((ContinuousLinearEquiv.refl ℝ P2).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) (by norm_num)).toContinuousLinearEquiv).toContinuousAffineEquiv
theorem aaMS (z : P3) : stretch z = (z.1, 2 * z.2) := rfl
theorem qU6 : stretch '' Cube = Extended := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw.1, by change -2 ≤ 2 * w.2 ∧ 2 * w.2 ≤ 2; constructor <;> linarith [hw.2.1, hw.2.2]⟩
  · intro hz
    refine ⟨(z.1, z.2 / 2), ⟨hz.1, ?_⟩, ?_⟩
    · constructor <;> linarith [hz.2.1, hz.2.2]
    · rw [aaMS]
      apply Prod.ext
      · rfl
      · change 2 * (z.2 / 2) = z.2
        ring
def kfs : V3 ≃ᴬ[ℝ] P3 := bbq.trans stretch
theorem aaMT :
    kfs ⁻¹' OpenExtended = bbq ⁻¹' OpenCube := by
  ext z
  change (((-1 < z 0 ∧ z 0 < 1) ∧ (-1 < z 1 ∧ z 1 < 1)) ∧
    (-2 < 2 * z 2 ∧ 2 * z 2 < 2)) ↔
    (((-1 < z 0 ∧ z 0 < 1) ∧ (-1 < z 1 ∧ z 1 < 1)) ∧ (-1 < z 2 ∧ z 2 < 1))
  constructor <;> intro h <;> refine ⟨h.1, ?_, ?_⟩ <;> linarith [h.2.1, h.2.2]
theorem aaMU {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qc X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (q : P3 → X) (hq : e5 e q Extended) (hqi : InjOn q Extended) :
    ∃ Q : Qc X V3,
      Q.source = interior (q '' Extended) ∧
      Q.target = kfs ⁻¹' OpenExtended ∧
      (∀ y, Q.symm y = q (kfs y)) ∧
      ∀ i, (e i).symm.trans Q ∈ jz V3 := by
  let p := q ∘ stretch
  have hs : MapsTo stretch Cube Extended := fun z hz => qU6.subset ⟨z, hz, rfl⟩
  have hp : e5 e p Cube := by
    obtain ⟨K, _, hK, hKs, _, _⟩ :=
      (((aa2 (show (-1 : ℝ) < 1 by norm_num)).prod
        (aa2 (show (-1 : ℝ) < 1 by norm_num))).prod
          (aa2 (show (-1 : ℝ) < 1 by norm_num))).aN8
    rw [← hKs]
    exact hq.afH K hK
      ((K.wY stretch.toContinuousAffineMap).afb hK)
      (fun z hz => hs (hKs.subset hz))
  have hpi : InjOn p Cube := hqi.comp stretch.injective.injOn hs
  have himage : p '' Cube = q '' Extended := by
    rw [image_comp, qU6]
  have hcompact : Qj Cube := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let : CompactSpace Cube := isCompact_iff_compactSpace.mp hcompact
  have hemb : Topology.IsEmbedding (fun z : Cube => p z) :=
    (hp.continuousOn.domRestrict.isClosedEmbedding (fun x y h =>
      Subtype.ext (hpi x.property y.property h))).isEmbedding
  have hdim : Module.finrank ℝ P3 = Module.finrank ℝ V3 := by simp
  have hclosed : IsClosed (p '' Cube) := (hcompact.image_of_continuousOn hp.continuousOn).isClosed
  have fq (z : P3) (hz : z ∈ Cube) :
      p z ∈ frontier (p '' Cube) ↔ z ∈ frontier Cube := by
    rw [frontier, hclosed.closure_eq, frontier, hcompact.isClosed.closure_eq]
    simp only [mem_sdiff, mem_image_of_mem p hz, hz, true_and]
    exact not_congr (hp.f6y hdim hemb ⟨z, hz⟩)
  obtain ⟨Q, hsource, htarget, hval, adx⟩ :=
    mIz he p hp hpi rfl fq
  change Q.source = interior (p '' Cube) at hsource
  rw [himage] at hsource
  refine ⟨Q, hsource, htarget.trans aaMT.symm, ?_, adx⟩
  intro y
  exact hval y
end PoincareMT.aY.gSH
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "V3" => (Fin 3 → ℝ)
theorem aaOs :
    ¬ (a2h (ContinuousMap.id Ann) false).Nullhomotopic := by
  intro aag
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let radial : C(Ann, Circle) :=
    ⟨fun z => (dO.axd.symm z).2,
      continuous_snd.comp dO.axd.symm.continuous⟩
  have hcomp : radial.comp (a2h (ContinuousMap.id Ann) false) =
      ContinuousMap.id Circle := by
    ext z
    change (dO.axd.symm (dO.ab3 false z)).2 = z
    rw [← dO.dtM, dO.axd.symm_apply_apply]
  have hid : (ContinuousMap.id Circle).Nullhomotopic := hcomp ▸ aag.comp_right radial
  let : ContractibleSpace Circle := (contractible_iff_id_nullhomotopic Circle).mpr hid
  exact AddCircle.f55 (4 * (8 : ℝ))
    (SimplyConnectedSpace.paths_homotopic _ _)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1:ℝ) 1
local notation "B2" => closedBall (0:P2) 1
local notation "S2" => sphere (0:P2) 1
theorem aiV.aaNd
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let O := awr ι κ L ''
      (closedBall (0:ι→ℝ) 1 ×ˢ Metric.ball (0:κ→ℝ) 1)
    let T := frontier D \ (aCn ι κ L (3/2) \
      awr ι κ L ''
        (sphere (0:ι→ℝ) 1 ×ˢ sphere (0:κ→ℝ) (3/2)))
    ∃ r : C(↥(D \ O),T), ∀ x : ↥(D \ O),
      (x:lY ι κ L) ∈ T → (r x:lY ι κ L) = x := by
  classical
  dsimp only
  let X := lY ι κ L
  let O := awr ι κ L ''
    (closedBall (0:ι→ℝ) 1 ×ˢ Metric.ball (0:κ→ℝ) 1)
  let T := frontier D \ (aCn ι κ L (3/2) \
    awr ι κ L ''
      (sphere (0:ι→ℝ) 1 ×ˢ sphere (0:κ→ℝ) (3/2)))
  change ∃ r : C(↥(D \ O),T), ∀ x : ↥(D \ O), (x:X) ∈ T → (r x:X) = x
  obtain ⟨P,lift,angular,rP,ayS,hli,adi,f7u,aTm⟩ :=
    b.aaNe he hdim hi
  have hKT := b.qVi (by omega)
  let M := I × B2
  let K : Set M := {z | (P z:X) ∈ bD1 ι κ L 1}
  let V : Set M := {z | (P z:X) ∈ O}
  have aaNf : IsCompact (bD1 ι κ L 1) := by
    apply ((isCompact_closedBall (0:ι→ℝ) 1).prod
      (isCompact_closedBall (0:κ→ℝ) 1)).image
    unfold awr
    fun_prop
  have hK : IsCompact K :=
    (aaNf.isClosed.preimage (continuous_subtype_val.comp P.continuous)).isCompact
  have hVK : V ⊆ K := by
    rintro z ⟨w,hw,hwz⟩
    exact ⟨w,⟨hw.1,ball_subset_closedBall hw.2⟩,hwz⟩
  have hKr (z:M) (hz:z∈K) : ‖(z.2:P2)‖ < 1 := by
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.2.property)
    intro heq
    exact disjoint_left.mp hKT hz ((ayS z).mpr heq)
  let free : C((Vᶜ:Set M),κ→ℝ) :=
    ⟨fun z => (lift (P z.val)).2,by fun_prop⟩
  have hfree (z:(Vᶜ:Set M)) : 0 < ‖free z‖ := by
    apply norm_pos_iff.mpr
    intro hz
    apply z.property
    change (P z.val:X) ∈ O
    refine ⟨lift (P z.val),⟨?_,?_⟩,adi _⟩
    · have hR := b.a0c (P z.val).property
      have fO := congrArg Prod.fst (adi (P z.val))
      change (lift (P z.val)).1 = (P z.val).val.1 at fO
      rw [fO]
      exact hR.1
    · change free z ∈ Metric.ball (0:κ→ℝ) 1
      rw [hz]
      exact mem_ball_self (by norm_num)
  let normalized : C((Vᶜ:Set M),sphere (0:κ→ℝ) 1) :=
    ⟨fun z => ⟨‖free z‖⁻¹ • free z,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hfree z)),
        inv_mul_cancel₀ (ne_of_gt (hfree z))])⟩,
      Continuous.subtype_mk ((free.continuous.norm.inv₀ (fun z => ne_of_gt (hfree z))).smul
        free.continuous) _⟩
  let rho : C((Vᶜ:Set M),S2) := ⟨fun z => angular.symm (normalized z),by fun_prop⟩
  have aec (u:S2) (z:(Vᶜ:Set M))
      (hs : (z.val.1:ℝ) = -1) (hv : (z.val.2:P2) = (1:ℝ) • (u:P2)) :
      rho z = u := by
    have hz : z.val = (⟨-1,by norm_num⟩,⟨u,sphere_subset_closedBall u.property⟩) :=
      Prod.ext                 (Subtype.ext hs) (Subtype.ext (by simpa using hv))
    have ha : (angular u:κ→ℝ) = (2/3:ℝ) • free z := by
      dsimp [free]
      rw [hz]
      exact aTm u
    have hn : ‖free z‖ = (3/2:ℝ) := by
      have hh := mem_sphere_zero_iff_norm.mp (angular u).property
      rw [ha,norm_smul,Real.norm_eq_abs] at hh
      norm_num at hh
      linarith
    have hnu : normalized z = angular u := by
      apply Subtype.ext
      change ‖free z‖⁻¹ • free z = (angular u:κ→ℝ)
      rw [hn,ha]
      norm_num
    change angular.symm (normalized z) = u
    rw [hnu,angular.symm_apply_apply]
  obtain ⟨rp,hrp⟩ := afP.qVj
    (by norm_num : (0:ℝ)<1) K V hK hVK hKr rho aec
  let inc : C(I × S2,M) :=
    ⟨fun z => (z.1,⟨z.2,sphere_subset_closedBall z.2.property⟩),by fun_prop⟩
  let arn : C(I × S2,T) :=
    ⟨fun z => ⟨P (inc z),(ayS (inc z)).mpr
      (mem_sphere_zero_iff_norm.mp z.2.property)⟩,by fun_prop⟩
  let toD : C(↥(D \ O),D) := ⟨fun z => ⟨z,z.property.1⟩,by fun_prop⟩
  let pull : C(↥(D \ O),(Vᶜ:Set M)) :=
    ⟨fun z => ⟨P.symm (toD z),by
      change ¬ (P (P.symm (toD z)):X) ∈ O
      rw [P.apply_symm_apply]
      exact z.property.2⟩,by fun_prop⟩
  refine ⟨arn.comp (rp.comp pull),?_⟩
  intro x hx
  let m : M := P.symm (toD x)
  have hm : (P m:X) = x := congrArg Subtype.val (P.apply_symm_apply (toD x))
  have hn : ‖(m.2:P2)‖ = 1 := (ayS m).mp (hm.symm ▸ hx)
  let u : S2 := ⟨m.2,mem_sphere_zero_iff_norm.mpr hn⟩
  have hr : rp (pull x) = (m.1,u) := hrp m.1 u (pull x) rfl (by simp [u,pull,m])
  change (P (inc (rp (pull x))):X) = x
  rw [hr]
  exact hm
theorem aiV.qTE
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let R := p7 ι κ L
    let O := awr ι κ L ''
      (closedBall (0:ι→ℝ) 1 ×ˢ Metric.ball (0:κ→ℝ) 1)
    let E := closure (R \ D)
    E ⊆ R \ O ∧ ∃ r : C(↥(R \ O),E),
      (∀ x : ↥(R \ O), (x:lY ι κ L) ∈ E →
        (r x:lY ι κ L) = x) ∧
      ∀ x : ↥(R \ O), (x:lY ι κ L) ∈ D →
        (r x:lY ι κ L) ∈ frontier D \
          (aCn ι κ L (3/2) \
            awr ι κ L ''
              (sphere (0:ι→ℝ) 1 ×ˢ sphere (0:κ→ℝ) (3/2))) := by
  classical
  dsimp only
  let X := lY ι κ L
  let R := p7 ι κ L
  let O := awr ι κ L ''
    (closedBall (0:ι→ℝ) 1 ×ˢ Metric.ball (0:κ→ℝ) 1)
  let E := closure (R \ D)
  let T := frontier D \ (aCn ι κ L (3/2) \
    awr ι κ L ''
      (sphere (0:ι→ℝ) 1 ×ˢ sphere (0:κ→ℝ) (3/2)))
  change E ⊆ R \ O ∧ ∃ r : C(↥(R \ O),E),
    (∀ x : ↥(R \ O), (x:X) ∈ E → (r x:X) = x) ∧
    ∀ x : ↥(R \ O), (x:X) ∈ D → (r x:X) ∈ T
  obtain ⟨hEc,hER,aaNg,kS,_,_,_⟩ := b.bQQ he hdim hi
  obtain ⟨rD,hrD⟩ := b.aaNd he hdim hi
  have hKT := b.qVi (by omega)
  have hOK : O ⊆ bD1 ι κ L 1 := by
    rintro x ⟨z,hz,hzx⟩
    exact ⟨z,⟨hz.1,ball_subset_closedBall hz.2⟩,hzx⟩
  have hKD : bD1 ι κ L 1 ⊆ D := by
    rcases b.position with ⟨hzero,_⟩ | ⟨_,lP,_⟩
    · omega
    · exact lP
  have gSK : E ⊆ R \ O := by
    intro x hx
    refine ⟨hER hx,?_⟩
    intro xQ
    exact disjoint_left.mp hKT (hOK xQ) (kS.subset ⟨hx,hKD (hOK xQ)⟩)
  have hTE : T ⊆ E := fun _ hx => (kS.symm.subset hx).1
  let s : Set ↥(R \ O) := Subtype.val ⁻¹' E
  let t : Set ↥(R \ O) := Subtype.val ⁻¹' D
  let f : C(s,E) := ⟨fun x => ⟨x.val.val,x.property⟩,by fun_prop⟩
  let pull : C(t,↥(D \ O)) :=
    ⟨fun x => ⟨x.val.val,⟨x.property,x.val.property.2⟩⟩,by fun_prop⟩
  let inc : C(T,E) := ⟨fun x => ⟨x,hTE x.property⟩,by fun_prop⟩
  let g : C(t,E) := inc.comp (rD.comp pull)
  have hcover : s ∪ t = univ := by
    ext x
    apply iff_true_intro
    exact aaNg.symm.subset x.property.1
  obtain ⟨r,hr,hright⟩ := afP.e1k s t
    (isClosed_closure.preimage continuous_subtype_val)
    (b.ball.isCompact.isClosed.preimage continuous_subtype_val) hcover f g (by
      intro x hxs hxt
      apply Subtype.ext
      exact (hrD (pull ⟨x,hxt⟩) (kS.subset ⟨hxs,hxt⟩)).symm)
  refine ⟨gSK,r,?_,?_⟩
  · intro x hx
    exact congrArg Subtype.val (hr ⟨x,hx⟩)
  · intro x hx
    rw [hright ⟨x,hx⟩]
    exact (rD (pull ⟨x,hx⟩)).property
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "B2" => closedBall (0 : P2) 1
private theorem aaN6
    {X : Type*} [Qb X] [NormalSpace X]
    {A : Set X} (hA : IsClosed A) (f : C(A,B2)) :
    ∃ F : C(X,B2), ∀ x : A, F x = f x := by
  let f₁ : C(A,ℝ) := ⟨fun x => (f x : P2).1,by fun_prop⟩
  let f₂ : C(A,ℝ) := ⟨fun x => (f x : P2).2,by fun_prop⟩
  obtain ⟨g₁,h₁⟩ := f₁.exists_restrict_eq hA
  obtain ⟨g₂,h₂⟩ := f₂.exists_restrict_eq hA
  let clip : ℝ → ℝ := fun t => max (-1) (min 1 t)
  have hc : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hb (t : ℝ) : |clip t| ≤ 1 := abs_le.mpr
    ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  let F : C(X,B2) := ⟨fun x => ⟨(clip (g₁ x),clip (g₂ x)),by
    rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (hb _) (hb _)⟩,by fun_prop⟩
  refine ⟨F,?_⟩
  intro x
  apply Subtype.ext
  have hf := (f x).property
  rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_le,abs_le] at hf
  have hg₁ : g₁ x = (f x : P2).1 := congrArg (fun h : C(A,ℝ) => h x) h₁
  have hg₂ : g₂ x = (f x : P2).2 := congrArg (fun h : C(A,ℝ) => h x) h₂
  change (clip (g₁ x),clip (g₂ x)) = (f x : P2)
  rw [hg₁,hg₂]
  simp only [clip,min_eq_right hf.1.2,max_eq_right hf.1.1,
    min_eq_right hf.2.2,max_eq_right hf.2.1,Prod.mk.eta]
theorem aiV.aaN7
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qm L] [IsZLattice ℝ L]
    {e : α → Qc (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    ∃ F : C(↥(D ∪ frontier (p7 ι κ L)),(κ→ℝ) ⧸ L.toAddSubgroup),
      (∀ x, (x.val).1 = (fun _ => -1) → F x = (x.val).2) ∧
      ∀ x, (x.val ∈ D ∨ (x.val).1 = (fun _ => 1)) →
        F x ∈ (QuotientAddGroup.mk : (κ→ℝ) → (κ→ℝ) ⧸ L.toAddSubgroup) ''
          closedBall (0 : κ→ℝ) (3/2) := by
  classical
  obtain ⟨hι⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hi
  let : Unique ι := hι
  let X := lY ι κ L
  let R := p7 ι κ L
  let Z := D ∪ frontier R
  let T := (κ→ℝ) ⧸ L.toAddSubgroup
  let Am : Set X := {x | x.1 = (fun _ => -1)}
  let Ap : Set X := {x | x.1 = (fun _ => 1)}
  have hm : D ∩ frontier R = aCn ι κ L (3/2) := by
    rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  have cW : frontier R = Am ∪ Ap := by
    dsimp only [R,p7]
    rw [frontier_prod_univ_eq,frontier_closedBall _ (by norm_num : (1:ℝ) ≠ 0)]
    ext x
    have hconst : x.1 = (fun _ => x.1 default) :=
      funext (fun i => congrArg x.1 (Subsingleton.elim i default))
    simp only [mem_prod,mem_univ,and_true,mem_sphere_zero_iff_norm,mem_union,
      Am,Ap]
    have hn : ‖x.1‖ = |x.1 default| := by
      conv_lhs => rw [hconst]
      simp only [pi_norm_const,Real.norm_eq_abs]
    rw [hn,abs_eq (by norm_num : (0:ℝ) ≤ 1)]
    constructor
    · rintro (h|h)
      · exact Or.inr (hconst.trans (by rw [h]))
      · exact Or.inl (hconst.trans (by rw [h]))
    · rintro (h|h)
      · exact Or.inr (congrFun h default)
      · exact Or.inl (congrFun h default)
  have hAp : IsClosed Ap := isClosed_eq continuous_fst continuous_const
  have hAm : IsClosed Am := isClosed_eq continuous_fst continuous_const
  have hne : Disjoint Am Ap := by
    apply disjoint_left.mpr
    intro x hx hy
    have hh := congrFun (hx.symm.trans hy) default
    norm_num at hh
  obtain ⟨P,rP,ayS⟩ := b.qVB he hdim hi
  let k : C(D,B2) := ⟨fun x => (P.symm x).2,by fun_prop⟩
  let a : C(B2,T) := ⟨fun z => (P (⟨-1,by norm_num⟩,z)).val.2,by fun_prop⟩
  have ha (z : B2) : a z ∈ (QuotientAddGroup.mk : (κ→ℝ) → T) ''
      closedBall (0 : κ→ℝ) (3/2) := by
    have hh := (rP false (⟨-1,by norm_num⟩,z)).mpr (by simp)
    obtain ⟨w,hw,hwP⟩ := hh
    exact ⟨w.2,hw.2,congrArg Prod.snd hwP⟩
  have hak (x : D) (hx : x.val ∈ Am) : a (k x) = x.val.2 := by
    have hxF : x.val ∈ frontier R := cW.symm.subset (Or.inl hx)
    obtain ⟨w,hw,hwx⟩ := hm.subset ⟨x.property,hxF⟩
    have eUq : w.1 = (fun _ : ι => -1) := (congrArg Prod.fst hwx).trans hx
    have hxneg : x.val ∈ awr ι κ L ''
        ({fun _ : ι => -1} ×ˢ closedBall (0 : κ→ℝ) (3/2)) :=
      ⟨w,⟨eUq,hw.2⟩,hwx⟩
    have hz : ((P.symm x).1 : ℝ) = -1 :=
      (rP false (P.symm x)).mp (by simpa only [P.apply_symm_apply,Bool.false_eq_true,
        if_false] using hxneg)
    have hp : (⟨-1,by norm_num⟩,k x) = P.symm x :=
      Prod.ext         (Subtype.ext hz.symm) rfl
    change (P (⟨-1,by norm_num⟩,k x)).val.2 = x.val.2
    rw [hp,P.apply_symm_apply]
  let B : Set Ap := (Subtype.val : Ap → X) ⁻¹' D
  let f : C(B,B2) := ⟨fun x => k ⟨x.val.val,x.property⟩,by fun_prop⟩
  obtain ⟨g,hg⟩ := aaN6
    (b.ball.isCompact.isClosed.preimage continuous_subtype_val) f
  let F : Z → T := fun x => if hx : x.val ∈ D then a (k ⟨x.val,hx⟩)
    else if hp : x.val ∈ Ap then a (g ⟨x.val,hp⟩) else x.val.2
  have hFD (x : Z) (hx : x.val ∈ D) : F x = a (k ⟨x.val,hx⟩) := by simp [F,hx]
  have hFP (x : Z) (hx : x.val ∈ Ap) : F x = a (g ⟨x.val,hx⟩) := by
    by_cases hd : x.val ∈ D
    · rw [hFD x hd,hg ⟨⟨x.val,hx⟩,hd⟩]
      rfl
    · simp [F,hd,hx]
  have hFN (x : Z) (hx : x.val ∈ Am) : F x = x.val.2 := by
    by_cases hd : x.val ∈ D
    · rw [hFD x hd]
      exact hak _ hx
    · simp [F,hd,show x.val ∉ Ap from fun h => disjoint_left.mp hne hx h]
  have hhG : Ql F ((Subtype.val : Z → X) ⁻¹' D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : ((Subtype.val : Z → X) ⁻¹' D) → D := fun x => ⟨x.val.val,x.property⟩
    have hj : Continuous j := by fun_prop
    exact (a.continuous.comp (k.continuous.comp hj)).congr (fun x => (hFD x.val x.property).symm)
  have aaN8 : Ql F ((Subtype.val : Z → X) ⁻¹' Ap) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : ((Subtype.val : Z → X) ⁻¹' Ap) → Ap := fun x => ⟨x.val.val,x.property⟩
    have hj : Continuous j := by fun_prop
    exact (a.continuous.comp (g.continuous.comp hj)).congr (fun x => (hFP x.val x.property).symm)
  have aaN9 : Ql F ((Subtype.val : Z → X) ⁻¹' Am) :=
    (continuous_snd.comp continuous_subtype_val).continuousOn.congr (fun x hx => hFN x hx)
  have hcont : Continuous F := by
    have hc := (hhG.union_of_isClosed aaN9
      (b.ball.isCompact.isClosed.preimage continuous_subtype_val)
      (hAm.preimage continuous_subtype_val)).union_of_isClosed aaN8
      ((b.ball.isCompact.isClosed.preimage continuous_subtype_val).union
        (hAm.preimage continuous_subtype_val)) (hAp.preimage continuous_subtype_val)
    have hcover : (((Subtype.val : Z → X) ⁻¹' D) ∪
        ((Subtype.val : Z → X) ⁻¹' Am)) ∪ ((Subtype.val : Z → X) ⁻¹' Ap) = univ := by
      ext x
      simp only [mem_union,mem_preimage,mem_univ,iff_true]
      rcases x.property with h | h
      · exact Or.inl (Or.inl h)
      · rcases cW.subset h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    rw [hcover] at hc
    exact continuousOn_univ.mp hc
  refine ⟨⟨F,hcont⟩,hFN,?_⟩
  intro x hx
  rcases hx with hx | hx
  · change F x ∈ _
    rw [hFD x hx]
    exact ha _
  · change F x ∈ _
    rw [hFP x hx]
    exact ha _
theorem aiV.aaOa
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qm L] [IsZLattice ℝ L]
    {e : α → Qc (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    ∃ F : C(frontier (closure (p7 ι κ L \ D)),
        (κ→ℝ) ⧸ L.toAddSubgroup),
      (∀ x, (x.val).1 = (fun _ => -1) → F x = (x.val).2) ∧
      ∀ x, (x.val ∈ D ∨ (x.val).1 = (fun _ => 1)) →
        F x ∈ (QuotientAddGroup.mk : (κ→ℝ) → (κ→ℝ) ⧸ L.toAddSubgroup) ''
          closedBall (0 : κ→ℝ) (3/2) := by
  obtain ⟨F,hneg,cQ⟩ := b.aaN7 he hdim hi
  obtain ⟨_,_,_,_,_,_,cW⟩ := b.bQQ he hdim hi
  have hsub : frontier (closure (p7 ι κ L \ D)) ⊆
      D ∪ frontier (p7 ι κ L) := by
    intro x hx
    rcases cW.subset hx with ht | ho
    · exact Or.inl (b.ball.isCompact.isClosed.frontier_subset ht.1)
    · exact Or.inr ho.2
  let j : C(frontier (closure (p7 ι κ L \ D)),
      ↥(D ∪ frontier (p7 ι κ L))) :=
    ⟨fun x => ⟨x.val,hsub x.property⟩,by fun_prop⟩
  exact ⟨F.comp j,fun x hx => hneg (j x) hx,fun x hx => cQ (j x) hx⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aiV.qU8
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qm L] [IsZLattice ℝ L]
    {e : α → Qc (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    ∃ p : P2 → lY ι κ L,
      e5 e p Ann ∧ InjOn p Ann ∧
      p '' Ann = closure (p7 ι κ L \ D) ∩ D ∧
      ∀ z ∈ Ann, p z ∈ frontier (p7 ι κ L) ↔
        depth 8 z = -1 ∨ depth 8 z = 1 := by
  classical
  let R := p7 ι κ L
  let T := closure (R \ D) ∩ D
  obtain ⟨hι⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hi
  let : Unique ι := hι
  obtain ⟨s,F,K,J,B,H,g,d,r,ann,col,hFc,hF,hFi,hK,hKs,hH,hgc,hg,abw,
    hball,hJK,hBJ,hJ,hB,a5X,bBg,hd,hdis,hcover,cpn,aT9,hlo,hhi,_⟩ :=
    b.mK7 he (by omega)
  have hmark : D ∩ frontier R = aCn ι κ L (3/2) := by
    rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  have kft : J.space = F '' (D ∩ frontier R) := by rw [hmark]; exact a5X
  have qU9 (z : Ann) : (ann z : s → ℝ × V3) ∈ J.space ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1 := by
    constructor
    · intro hzJ
      have hzB : (ann z : s → ℝ × V3) ∈ B.space := by
        by_contra hn
        exact (ann z).property.2 ⟨hzJ,hn⟩
      exact (cpn.symm.subset hzB).elim
        (fun h => Or.inl ((hlo z).mpr h)) (fun h => Or.inr ((hhi z).mpr h))
    · intro hz
      exact SimplicialComplex.zV hBJ (cpn.subset
        (hz.elim (fun h => Or.inl ((hlo z).mp h)) (fun h => Or.inr ((hhi z).mp h))))
  have hTR : T ⊆ R := inter_subset_right.trans b.a0c
  have hT : T = frontier D \ (aCn ι κ L (3/2) \
      awr ι κ L ''
        (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3/2))) :=
    b.iOz he hdim hi
  have hFT : F '' frontier D \ (J.space \ B.space) = F '' T := by
    apply Subset.antisymm
    · rintro y ⟨⟨x,hx,rfl⟩,hn⟩
      refine ⟨x,hT.symm.subset ⟨hx,?_⟩,rfl⟩
      rintro ⟨hxa,hxr⟩
      apply hn
      refine ⟨a5X.symm.subset (mem_image_of_mem F hxa),?_⟩
      intro hxB
      obtain ⟨z,hz,hzx⟩ := bBg.subset hxB
      have hzR : z ∈ R := by
        have hzJ := SimplicialComplex.zV hBJ
          (bBg.symm.subset (mem_image_of_mem F hz))
        obtain ⟨w,hw,hwz⟩ := kft.subset hzJ
        have hzr : z ∈ D := by
          have h := image_mono (prod_mono subset_rfl sphere_subset_closedBall) hz
          exact (hmark.symm.subset h).1
        exact b.a0c hzr
      exact hxr (hFi hzR (b.a0c (b.ball.aoY hx)) hzx ▸ hz)
    · rintro _ ⟨x,hx,rfl⟩
      have hxT := hT.subset hx
      refine ⟨mem_image_of_mem F hxT.1,?_⟩
      rintro ⟨hxJ,hxB⟩
      obtain ⟨y,hy,hyx⟩ := kft.subset hxJ
      have hyx' := hFi (b.a0c hy.1) (hTR hx) hyx
      apply hxT.2
      refine ⟨hmark.subset (hyx' ▸ hy),?_⟩
      intro hxr
      exact hxB (bBg.symm.subset (mem_image_of_mem F hxr))
  have aar : Subtype.val '' (ann '' (Subtype.val ⁻¹' Ann : Set Ann)) = F '' T := by
    rw [show (Subtype.val ⁻¹' Ann : Set Ann) = univ by ext z; simp]
    rw [image_univ,ann.surjective.range_eq,image_univ,Subtype.range_coe_subtype]
    exact hFT
  obtain ⟨p,hp,hpi,ah0,aMk,aSN,hpF⟩ := qVa
    F hFi K hKs H hH g hg abw
    (b.ball.aoY.trans b.a0c) b.ball.aoY hTR
    kft ann aT9 qU9 (Subset.rfl : Ann ⊆ Ann) aar
  refine ⟨p,hp,hpi,aSN,?_⟩
  intro z hz
  have hzD : p z ∈ D := b.ball.aoY (ah0 ⟨z,hz,rfl⟩)
  have hpR : p z ∈ R := b.a0c hzD
  have hm : p z ∈ frontier R ↔ F (p z) ∈ J.space := by
    rw [kft]
    constructor
    · exact fun h => ⟨p z,⟨hzD,h⟩,rfl⟩
    · rintro ⟨y,hy,hyz⟩
      exact hFi (b.a0c hy.1) hpR hyz ▸ hy.2
  rw [hm,hpF ⟨z,hz⟩]
  exact qU9 ⟨z,hz⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.aaNz
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qm L] [IsZLattice ℝ L]
    {e : α → Qc (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    {x : lY ι κ L}
    (hx : x ∈ frontier (closure (p7 ι κ L \ D)))
    (aLw : x ∉ awr ι κ L ''
      (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3/2))) :
    ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3)
      (B : Qc (lY ι κ L) V3),
      ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      ∀ y ∈ B.source, y ∈ closure (p7 ι κ L \ D) ↔
        0 ≤ ell (B y) := by
  classical
  let R := p7 ι κ L
  let E := closure (R \ D)
  obtain ⟨hEc,hER,_,hED,hiE,hreg,cW⟩ := b.bQQ he hdim hi
  have hxE : x ∈ E := hEc.isClosed.frontier_subset hx
  have hDc := b.ball.isCompact.isClosed
  have hmark : D ∩ frontier R = aCn ι κ L (3/2) := by
    rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  have hlocal (y) (hy : y ∈ interior R) : y ∈ E ↔ y ∉ interior D := by
    constructor
    · intro hyE
      have hsub : R \ D ⊆ (interior D)ᶜ :=
        fun _ hz hzD => hz.2 (interior_subset hzD)
      exact (closure_minimal hsub isOpen_interior.isClosed_compl) hyE
    · intro hyD
      have hcl : y ∈ closure Dᶜ := by rwa [closure_compl]
      have hsub : interior R ∩ Dᶜ ⊆ R \ D :=
        fun _ hz => ⟨interior_subset hz.1,hz.2⟩
      exact closure_mono hsub (isOpen_interior.inter_closure ⟨hy,hcl⟩)
  by_cases aga : x ∈ interior R
  · have hxFD : x ∈ frontier D := by
      rcases cW.subset hx with h | h
      · exact h.1
      · exact (h.2.2 aga).elim
    obtain ⟨s⟩ := b.ball.dYb
    have qVt : j3 e D := ⟨he.cover,he.compatible,hDc,by
      intro y hy
      exact s.eBt (A := ∅) hDc
        b.ball.aJn isClosed_empty he.compatible he.cover
        (by simp) hy (notMem_empty y)⟩
    obtain ⟨ell,v,B,hv,hxB,hzero,hBe,kF⟩ := qVt.dHL.halfspace x
      (qVt.cLC.symm ▸ hxFD)
    refine ⟨ell,v,B.restrOpen (interior R) isOpen_interior,hv,⟨hxB,aga⟩,hzero,?_,?_⟩
    · intro i
      exact (e i).blG B (hBe i) isOpen_interior
    · intro y hy
      exact (hlocal y hy.2).trans (kF y hy.1)
  · have qVu : x ∈ frontier R := ⟨he.closed.closure_eq ▸ hER hxE,aga⟩
    have aaNG : x ∉ D := by
      intro hxD
      have ht := hED.subset ⟨hxE,hxD⟩
      exact ht.2 ⟨hmark.subset ⟨hxD,qVu⟩,aLw⟩
    obtain ⟨ell,v,B,hv,hxB,hzero,hBe,kF⟩ := he.halfspace x qVu
    refine ⟨ell,v,B.restrOpen Dᶜ hDc.isOpen_compl,hv,⟨hxB,aaNG⟩,hzero,?_,?_⟩
    · intro i
      exact (e i).blG B (hBe i) hDc.isOpen_compl
    · intro y hy
      apply Iff.trans _ (kF y hy.1)
      exact ⟨fun h => hER h,fun h => subset_closure ⟨h,hy.2⟩⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aiV.dX0
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qm L] [IsZLattice ℝ L]
    {e : α → Qc (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    {x : lY ι κ L} (hx : x ∈ interior (p7 ι κ L)) :
    x ∈ frontier (closure (p7 ι κ L \ D)) ↔ x ∈ frontier D := by
  obtain ⟨_,_,_,_,_,_,cW⟩ := b.bQQ he hdim hi
  have hmark : D ∩ frontier (p7 ι κ L) =
      aCn ι κ L (3/2) := by
    rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  rw [cW]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact (h.2.2 hx).elim
  · intro h
    left
    refine ⟨h,?_⟩
    intro hm
    exact (hmark.symm.subset hm.1).2.2 hx
theorem aiV.aaFC
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (s : oG e S) (hSR : S ⊆ interior (p7 ι κ L)) :
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∃ (Q : OpenPartialHomeomorph (lY ι κ L) V3)
      (dQ : lY ι κ L ≃ₜ lY ι κ L)
      (G : SimplicialComplex ℝ V3),
      D ⊆ Q.source ∧ (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
      EqOn dQ id (interior R)ᶜ ∧
      (∀ i j, (e i).symm.trans (dQ.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (dQ.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (oG e (dQ '' S)) ∧ dQ '' S ⊆ interior R ∧
      dQ '' S ∩ frontier E ⊆ Q.source ∧
      G.faces.Finite ∧ G.space = Q '' (dQ '' S ∩ frontier E) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      (∀ v : G.vertices, (G.lJ.pZ.neighborSet v).ncard = 2) ∧
      ∀ w ∈ G.space, ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ C : OpenPartialHomeomorph V3 C3,
          w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧
          (∀ z ∈ C.source, Q.symm z ∈ interior R) ∧ C w = 0 ∧
          k7 C C.source ∧
          k7 C.symm C.target ∧
          (∀ x ∈ C.source, Q.symm x ∈ dQ '' S ↔ (C x).2 = 0) ∧
          ∀ x ∈ C.source, Q.symm x ∈ frontier E ↔ (C x).1.1 = 0 := by
  classical
  dsimp only
  let R := p7 ι κ L
  let E := closure (R \ D)
  obtain ⟨Q,dQ,G,hDQ,hQ,hfix,aaV,bYB,hs,hSR',hG,hGs,hGc,hdegree,mD⟩ :=
    b.ball.aaFD
      (bDR ι κ L) he b.a0c s hSR
  have axW : dQ '' S ∩ frontier E = dQ '' S ∩ frontier D := by
    ext x
    constructor
    · rintro ⟨hx,hf⟩
      exact ⟨hx,(b.dX0 he hdim hi (hSR' hx)).mp hf⟩
    · rintro ⟨hx,hf⟩
      exact ⟨hx,(b.dX0 he hdim hi (hSR' hx)).mpr hf⟩
  have f6W : dQ '' S ∩ frontier E ⊆ Q.source := by
    intro x hx
    exact hDQ (b.ball.isCompact.isClosed.frontier_subset (axW.subset hx).2)
  refine ⟨Q,dQ,G,hDQ,hQ,hfix,aaV,bYB,hs,hSR',f6W,hG,
    hGs.trans (congrArg (fun T => Q '' T) axW.symm),hGc,hdegree,?_⟩
  intro w hw O hO hwO
  let U : Set V3 := O ∩ (Q.target ∩ Q.symm ⁻¹' interior R)
  have hU : IsOpen U := hO.inter (Q.symm.isOpen_inter_preimage isOpen_interior)
  obtain ⟨x,⟨hxS,hxD⟩,hxw⟩ := hGs.subset hw
  have hxQ := hDQ (b.ball.isCompact.isClosed.frontier_subset hxD)
  have hwU : w ∈ U := by
    refine ⟨hwO,?_,?_⟩
    · exact hxw ▸ Q.map_source hxQ
    · change Q.symm w ∈ interior R
      rw [← hxw,Q.left_inv hxQ]
      exact hSR' hxS
  obtain ⟨C,hwC,hCU,hCw,hC,hCi,hCS,hCD⟩ := mD w hw U hU hwU
  have hCR (z : V3) (hz : z ∈ C.source) : Q.symm z ∈ interior R :=
    (hCU hz).1.2.2
  refine ⟨C,hwC,fun z hz => ⟨(hCU hz).1.1,(hCU hz).2⟩,
    hCR,hCw,hC,hCi,hCS,?_⟩
  intro z hz
  exact (b.dX0 he hdim hi (hCR z hz)).trans (hCD z hz)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaQ5
    {E : Type*} {κ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite κ]
    {S Q T W q : Set E} (B R : κ → Set E)
    (hB : ∀ k, c8 V3 (B k) (R k))
    (hR : ∀ k, R k = B k ∩ (Q ∪ T))
    (hcover : (⋃ k, B k) = S)
    (hinter : Pairwise fun k l => B k ∩ B l ⊆ T)
    (hW : c8 (ℝ × ℝ) W q)
    (hWS : W ⊆ S) (egH : W ∩ Q = q) (hWT : Disjoint W T) :
    ∃ κ' : Type u, Finite κ' ∧ ∃ B' R' : κ' → Set E,
      Nat.card κ' = Nat.card κ + 1 ∧
      (∀ k, c8 V3 (B' k) (R' k)) ∧
      (∀ k, R' k = B' k ∩ (Q ∪ (T ∪ W))) ∧
      (⋃ k, B' k) = S ∧
      Pairwise (fun k l => B' k ∩ B' l ⊆ T ∪ W) := by
  classical
  let := Fintype.ofFinite κ
  obtain ⟨k,hWB,_⟩ := fuf B
    (fun l => (hB l).isCompact.isClosed) hcover hinter hW.isConnected hWS hWT
  have kZ : W ∩ R k = q := by
    rw [hR k,←egH]
    ext x
    constructor
    · rintro ⟨hxW,hxB,hxQ | hxT⟩
      · exact ⟨hxW,hxQ⟩
      · exact (disjoint_left.mp hWT hxW hxT).elim
    · intro hx
      exact ⟨hx.1,hWB hx.1,Or.inl hx.2⟩
  obtain ⟨C,hC,ctc,e1M⟩ := qWw (hB k) hW hWB kZ
  have hCB (b : Bool) : C b ⊆ B k := by
    intro x hx
    apply ctc.subset
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have hWC (b : Bool) : W ⊆ C b := by
    intro x hx
    have hh := e1M.symm.subset hx
    cases b
    · exact hh.1
    · exact hh.2
  have abZ (l : {l : κ // l ≠ k}) : Disjoint (B l) W := by
    apply disjoint_left.mpr
    intro x hxl hxW
    exact disjoint_left.mp hWT hxW (hinter l.property ⟨hxl,hWB hxW⟩)
  let κ' := {l : κ // l ≠ k} ⊕ Bool
  let B' : κ' → Set E := Sum.elim (fun l => B l) C
  let R' : κ' → Set E := fun z => B' z ∩ (Q ∪ (T ∪ W))
  have hnew (b : Bool) : R' (Sum.inr b) = (C b ∩ R k) ∪ W := by
    change C b ∩ (Q ∪ (T ∪ W)) = _
    rw [hR k]
    ext x
    have hc := @hCB b x
    have hw := @hWC b x
    simp only [mem_inter_iff,mem_union]
    tauto
  have hold (l : {l : κ // l ≠ k}) : R' (Sum.inl l) = R l := by
    change B l ∩ (Q ∪ (T ∪ W)) = _
    rw [hR l]
    ext x
    have aso : x ∈ B l → x ∉ W := fun hx => disjoint_left.mp (abZ l) hx
    simp only [mem_inter_iff,mem_union]
    tauto
  refine ⟨κ',inferInstance,B',R',?_,?_,fun _ => rfl,?_,?_⟩
  · have hc : Fintype.card {l : κ // l ≠ k} = Fintype.card κ - 1 := by
      simpa using Fintype.card_subtype_compl (fun l : κ => l = k)
    have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨k⟩
    simp only [κ',Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_bool,hc]
    omega
  · intro z
    cases z with
    | inl l => simpa only [hold,B',Sum.elim_inl] using hB l
    | inr b => simpa only [hnew,B',Sum.elim_inr] using hC b
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp hx
      apply hcover.subset
      cases z with
      | inl l => exact mem_iUnion.mpr ⟨l,hz⟩
      | inr b => exact mem_iUnion.mpr ⟨k,hCB b hz⟩
    · intro x hx
      obtain ⟨l,hl⟩ := mem_iUnion.mp (hcover.symm.subset hx)
      by_cases hlk : l = k
      · rcases ctc.symm.subset (hlk ▸ hl) with h0 | h1
        · exact mem_iUnion.mpr ⟨Sum.inr false,h0⟩
        · exact mem_iUnion.mpr ⟨Sum.inr true,h1⟩
      · exact mem_iUnion.mpr ⟨Sum.inl ⟨l,hlk⟩,hl⟩
  · intro z w hzw x hx
    cases z with
    | inl l =>
      cases w with
      | inl m =>
        have hlm : (l : κ) ≠ m := fun he => hzw (congrArg Sum.inl (Subtype.ext he))
        exact Or.inl (hinter hlm hx)
      | inr b => exact Or.inl (hinter l.property ⟨hx.1,hCB b hx.2⟩)
    | inr b =>
      cases w with
      | inl l => exact Or.inl (hinter l.property ⟨hx.2,hCB b hx.1⟩)
      | inr c =>
        apply Or.inr
        cases b <;> cases c
        · exact (hzw rfl).elim
        · exact e1M.subset hx
        · exact e1M.subset ⟨hx.2,hx.1⟩
        · exact (hzw rfl).elim
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aeQ
open bc0
theorem aaTY
    {E : Type*} (e : ℝ → E) {T : Set E} {a b : ℝ} {x : E}
    (ha : e a ∈ T) (hb : e b ∈ T) (hx : x ∈ e '' Icc a b) (hxT : x ∉ T) :
    x ∈ e '' Ioo a b := by
  obtain ⟨t,ht,rfl⟩ := hx
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,rfl⟩
  · intro he
    subst t
    exact hxT ha
  · intro he
    subst t
    exact hxT hb
end PoincareMT.aY.aeQ
end
section
universe u
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem aaTr
    {E : Type*} {ι : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Finite ι]
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (d r : ι → Set E) (hd : ∀ i, c8 ℝ (d i) (r i))
    (hsub : ∀ i, d i ⊆ convexHull ℝ (s : Set E))
    (lW : ∀ i, r i = d i ∩ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)))
    (hdis : Pairwise fun i j => Disjoint (d i) (d j))
    (agu : ∀ i, Disjoint (d i) (s : Set E))
    (hnr : ∀ i, ∀ t : Finset E, t ⊆ s → t.card = 2 → ¬ r i ⊆ convexHull ℝ (t : Set E)) :
    ∃ (κ : Type u) (_ : Finite κ) (M : κ → Set E) (arcs : κ → Bool → ι)
      (edge : κ → Bool → ℝ →ᴬ[ℝ] E) (lo hi : κ → Bool → ℝ)
      (exceptional : Set (ConnectedComponents (convexHull ℝ (s : Set E) \ ⋃ i, d i : Set E))),
      Function.Injective M ∧ exceptional.Finite ∧ exceptional.ncard ≤ 4 ∧
      (∀ x : (convexHull ℝ (s : Set E) \ ⋃ i, d i : Set E),
        ConnectedComponents.mk x ∉ exceptional ↔ ∃! k, (x : E) ∈ M k \ ⋃ i, d i) ∧
      ∀ k, arcs k false ≠ arcs k true ∧
        c8 (ℝ × ℝ) (M k)
          ((d (arcs k false) ∪ d (arcs k true)) ∪
            ((edge k false '' Icc (lo k false) (hi k false)) ∪
              (edge k true '' Icc (lo k true) (hi k true)))) ∧
        M k ∩ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) =
          ((edge k false '' Icc (lo k false) (hi k false)) ∪
            (edge k true '' Icc (lo k true) (hi k true))) ∧
        M k ∩ (⋃ i, d i) = d (arcs k false) ∪ d (arcs k true) ∧
        (∀ x ∈ M k \ ⋃ i, d i,
          x ∈ convexHull ℝ (s : Set E) \ ⋃ i, d i ∧
          closure (connectedComponentIn (convexHull ℝ (s : Set E) \ ⋃ i, d i) x) = M k) ∧
        (∀ side : Bool, Function.Injective (edge k side) ∧
          ({edge k side 0,edge k side 1} : Finset E) ∈ K.faces ∧
          ({edge k side 0,edge k side 1} : Finset E) ⊆ s ∧
          ({edge k side 0,edge k side 1} : Finset E).card = 2 ∧
          lo k side ∈ Ioo (0 : ℝ) 1 ∧ hi k side ∈ Ioo (0 : ℝ) 1 ∧ lo k side < hi k side ∧
          Disjoint (edge k side '' Ioo (lo k side) (hi k side)) (⋃ i, d i) ∧
          edge k side (lo k side) ∈ ⋃ i, d i ∧ edge k side (hi k side) ∈ ⋃ i, d i) ∧
        ∃ G : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ M k,
          G.f8 ∧
          (∀ x, (G x : E) ∈ d (arcs k false) ↔ (x : ℝ × ℝ).2 = 0) ∧
          (∀ x, (G x : E) ∈ d (arcs k true) ↔ (x : ℝ × ℝ).2 = 1) ∧
          (∀ x, (G x : E) ∈ edge k false '' Icc (lo k false) (hi k false) ↔ (x : ℝ × ℝ).1 = 0) ∧
          (∀ x, (G x : E) ∈ edge k true '' Icc (lo k true) (hi k true) ↔ (x : ℝ × ℝ).1 = 1) := by
  classical
  obtain ⟨F,c,a,b,hFi,am4,n8,ha,hb,hcard,hbound,n,M,hMi,z4⟩ :=
    aaTs K hs hs3 d r hd hsub lW hdis agu hnr
  let κ := {i : ι // ∃ j, c j = c i ∧ a i < a j}
  have j8 (k : κ) := (z4 k).2.2.2.2.2.1
  have hcomp (k : κ) := (z4 k).2.2.2.2.2.2.1
  have abp (k : κ) := (z4 k).2.2.2.2.2.2.2.2
  obtain ⟨exceptional,mMF,mMG,ae0,adD⟩ :=
    aaTt K hs hs3 d r hd hsub lW hdis M
      (fun k => d k) (fun k => d (n k)) hMi j8 hcomp
      (fun k => by obtain ⟨G,hG,hW,hZ,_⟩ := abp k; exact ⟨G,hW,hZ⟩) hcard hbound
  let arcs (k : κ) (side : Bool) := if side then n k else (k : ι)
  let edge (k : κ) (side : Bool) := cc2 F (c k) side
  let lo (k : κ) (side : Bool) := if side then a k else b k
  let hi (k : κ) (side : Bool) := if side then a (n k) else b (n k)
  refine ⟨κ,inferInstance,M,arcs,edge,lo,hi,exceptional,hMi,mMF,mMG,ae0,?_⟩
  intro k
  obtain ⟨hnc,hlt,hbv,hM,hMQ,hMT,hcomp',o8,G,hG,hW,hZ,hL,hR⟩ := z4 k
  have u6 : F '' (bc0.asg (c k) ''
      bc0.bKf (a k) (b k) (a (n k)) (b (n k))) =
      (edge k false '' Icc (lo k false) (hi k false)) ∪
        (edge k true '' Icc (lo k true) (hi k true)) := by
    simp only [edge,lo,hi,iPT,Bool.false_eq_true,if_false,if_true,
      bc0.bKf,image_union]
  have hne : arcs k false ≠ arcs k true := by
    change (k : ι) ≠ n k
    exact fun he => (he ▸ hlt).false
  refine ⟨hne,?_,hMQ.trans u6,hMT,adD k,?_,G,hG,hW,hZ,hL,hR⟩
  · change c8 (ℝ × ℝ) (M k) ((d k ∪ d (n k)) ∪ _)
    rw [←u6,union_assoc]
    exact hM
  · intro side
    obtain ⟨hei,heK,hes,he2,hlohi,kO,hloT,hhiT⟩ := o8 side
    refine ⟨hei,heK,hes,he2,?_,?_,hlohi,kO,hloT,hhiT⟩
    · cases side
      · exact hb k
      · exact ha k
    · cases side
      · exact hb (n k)
      · exact ha (n k)
end PoincareMT.aY.aeQ
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.cpf
open aef
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem qUi
    {X E : Type*} [Qb X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {c : P2 → E} (hc : fF c source) (hci : InjOn c source)
    {B D O S : Set E} (hS : Qj S) (hO : Qj O)
    (hBS : B ⊆ S)
    (hsource : S ⊆ O ∪ D) (hOD : O ∩ D = c '' arm 0)
    (aIF : B ∩ (c '' aow true) = c '' arm 1)
    (hcover : (c '' aow true) ∪ B = D)
    {f : E → X} (hf : Ql f S) (hfi : InjOn f S)
    {C Sigma : Set X} (hcap : C ∩ (f '' S) = f '' B)
    (hCS : f '' B ⊆ Sigma)
    {p : I × I → X}
    (aSN : range p = f '' (c '' (I ×ˢ Icc (1 / 2 : ℝ) 1))) :
    ∃ Z : Set X, IsClosed Z ∧ Disjoint C Z ∧
      f '' S ⊆ Sigma ∪ range p ∪ Z := by
  let low := I ×ˢ Icc (0 : ℝ) (1 / 2)
  have nW : low ⊆ source := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    constructor <;> linarith [hx.2.1, hx.2.2]
  have acv8 : Qj (c '' low) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hc.continuousOn.mono nW)
  let K := S ∩ (O ∪ c '' low)
  have hK : Qj K := hS.inter (hO.union acv8)
  have hBD : B ⊆ D := subset_union_right.trans hcover.subset
  have dbd : Disjoint B (c '' arm 0) := by
    apply Set.disjoint_left.mpr
    intro x hxB hx0
    have hx1 := aIF.subset ⟨hxB, (image_mono (cVX true)) hx0⟩
    exact Set.disjoint_left.mp (eC6 c hci true) hx0 hx1
  have hBO : Disjoint B O := by
    apply Set.disjoint_left.mpr
    intro x hxB xQ
    exact Set.disjoint_left.mp dbd hxB (hOD.subset ⟨xQ, hBD hxB⟩)
  have bp7 : Disjoint B (c '' low) := by
    apply Set.disjoint_left.mpr
    rintro x hxB ⟨r, hr, rfl⟩
    have hrH : r ∈ aow true := ⟨hr.1, hr.2.1, by linarith [hr.2.2]⟩
    obtain ⟨s, hs, hsr⟩ := aIF.subset ⟨hxB, ⟨r, hrH, rfl⟩⟩
    have hsS : s ∈ source := ⟨hs.1, by rw [show s.2 = 1 from hs.2]; norm_num⟩
    have heq := hci hsS (nW hr) hsr
    have ju : r.2 = 1 := (congrArg Prod.snd heq).symm.trans hs.2
    have hh := hr.2.2
    rw [ju] at hh
    norm_num at hh
  let Z := f '' K
  have hZ : IsClosed Z := (hK.image_of_continuousOn (hf.mono inter_subset_left)).isClosed
  have hCZ : Disjoint C Z := by
    apply Set.disjoint_left.mpr
    rintro z hzC ⟨x, hxK, rfl⟩
    obtain ⟨b, hb, hbx⟩ := hcap.subset ⟨hzC, ⟨x, hxK.1, rfl⟩⟩
    have hxB : x ∈ B := (hfi (hBS hb) hxK.1 hbx) ▸ hb
    rcases hxK.2 with xQ | acv9
    · exact Set.disjoint_left.mp hBO hxB xQ
    · exact Set.disjoint_left.mp bp7 hxB acv9
  refine ⟨Z, hZ, hCZ, ?_⟩
  rintro z ⟨x, hxS, rfl⟩
  rcases hsource hxS with xQ | hxD
  · exact Or.inr ⟨x, ⟨hxS, Or.inl xQ⟩, rfl⟩
  · rcases hcover.superset hxD with hxH | hxB
    · obtain ⟨r, hr, rfl⟩ := hxH
      by_cases rBh : r.2 ≤ 1 / 2
      · exact Or.inr ⟨c r, ⟨hxS, Or.inr ⟨r, ⟨hr.1, hr.2.1, rBh⟩, rfl⟩⟩, rfl⟩
      · exact Or.inl (Or.inr (aSN.superset
          ⟨c r, ⟨r, ⟨hr.1, (lt_of_not_ge rBh).le, hr.2.2⟩, rfl⟩, rfl⟩))
    · exact Or.inl (Or.inl (hCS ⟨x, hxB, rfl⟩))
end PoincareMT.aY.dO.Annuli.cpf
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acqB
    {X ι : Type*} [Qb X]
    {e : ι → Qc X V3} {f : P2 → X} {R : Set X}
    {S : Set P2} {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (avi : old.mate i ≠ i) (lP : D.core ⊆ interior R)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (K : Fin (n + 2) → SimplicialComplex ℝ (D.sample → ℝ × V3))
    (hK : ∀ k, (K k).faces.Finite) (hKK : ∀ k, (K k).space ⊆ D.complex.space)
    (x y : Fin (n + 2) → P2) (C : ∀ k, arZ e f S R (x k) (y k))
    (hLC : ∀ k, MapsTo (fun z ↦ (D.inverse z : X)) (K k).space (C k).chart.source)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (oO : ∀ k : Fin (n + 2), fF sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)))
    (himage : ∀ k, MapsTo sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)) (K k).space)
    (label : Fin (n + 2) → Equiv.Perm (Fin 2))
    (aae : ∀ k j z, z ∈ oN ×ˢ Icc (t k.castSucc) (t k.succ) →
      ((C k).chart (D.inverse (sigma z)) (label k j).castSucc = 0 ↔
        z.1 ∈ alP j))
    (closing : anl)
    (abD : ∀ z w : ↥(oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))),
      sigma z = sigma w ↔ z = w ∨
        ((z : P2 × ℝ).2 = t 0 ∧ (w : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (z : P2 × ℝ).1 = (w : P2 × ℝ).1) ∨
        ((w : P2 × ℝ).2 = t 0 ∧ (z : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (w : P2 × ℝ).1 = (z : P2 × ℝ).1))
    (mJ : ∀ z ∈ oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (cpJ : (fun s => sigma ((0, 0), s)) '' Icc (t 0) (t (Fin.last (n + 2))) = D.axis.space)
    (ne1 : ∀ x ∈ S, f x ∈ D.core → x ∈ interior S)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    ∃ T : cWa (e := e) (R := R) old i L d,
      T.iG '' aeU L d ⊆ D.core := by
  obtain ⟨bzc, labels, phi, hPL, hvalue, oL, aeG, hcover, f9w, htrace⟩ :=
    D.kjE avi lP t ht K hK hKK x y C hLC sigma oO himage
      label aae closing abD mJ cpJ
  have hab : t 0 < t (Fin.last (n + 2)) := ht (by change 0 < n + 2; omega)
  have hL : 0 < L := by linarith
  let physical : P2 × ℝ → X := fun z ↦ (D.inverse (sigma z) : X)
  let tau := physical ∘ b3z L d (t 0) (t (Fin.last (n + 2)))
  obtain ⟨c, hc, hdis, p8, agG, f9x⟩ :=
    q6d f (fun z ↦ (D.inverse z : X)) sigma hab hd oT
      phi hPL (fun j z hz ↦ (hvalue j z hz).2.1) f9w
      (fun j ↦ if labels j = 0 then old.pieces i else old.pieces (old.mate i)) aeG hcover
  have hmaps : MapsTo sigma (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))))
      D.complex.space := by
    intro z hz
    obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
    exact hKK k (himage k ⟨hz.1, hk⟩)
  have hsource : (⋃ k : Fin (n + 2), oN ×ˢ Icc (t k.castSucc) (t k.succ)) =
      oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))) := by
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact ⟨hk.1, (ht.monotone (Fin.zero_le _)).trans hk.2.1,
        hk.2.2.trans (ht.monotone (Fin.le_last _))⟩
    · intro hz
      obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
      exact mem_iUnion.mpr ⟨k, hz.1, hk⟩
  have f9y : fF sigma
      (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) :=
    hsource ▸ fF.iUnion oO
  have aar : e5 e physical
      (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) := by
    obtain ⟨J, hJ, hJs, n8⟩ := f9y
    have h := D.bbs.afH J hJ ⟨J, hJ, rfl, n8⟩
      (fun z hz => hmaps (hJs.subset hz))
    rwa [hJs] at h
  have f9z : ∀ z ∈ oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      ∀ w ∈ oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      physical z = physical w ↔ z.1 = w.1 ∧
        (z.2 = w.2 ∨ (z.2 = t 0 ∧ w.2 = t (Fin.last (n + 2))) ∨
          (z.2 = t (Fin.last (n + 2)) ∧ w.2 = t 0)) := by
    intro z hz w hw
    have heq : physical z = physical w ↔ sigma z = sigma w := by
      constructor
      · intro h
        exact (D.aTX _ (hmaps hz)).symm.trans
          ((congrArg D.graph h).trans (D.aTX _ (hmaps hw)))
      · exact congrArg (fun q ↦ (D.inverse q : X))
    rw [heq]
    have h := abD ⟨z, hz⟩ ⟨w, hw⟩
    simp only [Subtype.mk.injEq, bzc, anl.ddV,
      anl.refl, if_true, one_mul, Prod.mk.eta] at h
    rw [h]
    constructor
    · rintro (h | ⟨hz0, hwb, hzw⟩ | ⟨hw0, hzb, hwz⟩)
      · exact ⟨congrArg Prod.fst h, Or.inl (congrArg Prod.snd h)⟩
      · exact ⟨hzw, Or.inr (Or.inl ⟨hz0, hwb⟩)⟩
      · exact ⟨hwz.symm, Or.inr (Or.inr ⟨hzb, hw0⟩)⟩
    · rintro ⟨hzw, ht | ht | ht⟩
      · exact Or.inl (Prod.ext hzw ht)
      · exact Or.inr (Or.inl ⟨ht.1, ht.2, hzw⟩)
      · exact Or.inr (Or.inr ⟨ht.2, ht.1, hzw.symm⟩)
  refine ⟨{
    depth_pos := hd, a7g := oT, label := labels, iG := tau,
    source := fun j ↦ phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))),
    chart := c, iG_PL := ?_,
    iG_fibers := mUW hL hd hab physical f9z,
    iG_interior := ?_, dhe := ?_, disjoint := hdis,
    bwT := fun j ↦ (hc j).1, gUV := fun j ↦ (hc j).2,
    cWb := p8, b3s := ?_, eDq := htrace,
    middle := agG, fvJ := f9x },?_⟩
  · obtain ⟨J, hJ, hJs, n8⟩ :=
      mUX hL hd (t 0) (t (Fin.last (n + 2)))
    have h := aar.afH J hJ ⟨J, hJ, rfl, n8⟩
      (fun z hz ↦ e25 hL hd hab (hJs.subset hz))
    rwa [hJs] at h
  · rintro q ⟨z, _hz, rfl⟩
    exact lP (D.inverse _).property
  · intro j w hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hv := hvalue j z hz
    exact ne1 _ hv.1 (hv.2.1.symm ▸ (D.inverse _).property)
  · change S ∩ f ⁻¹' ((physical ∘ b3z L d (t 0)
      (t (Fin.last (n + 2)))) '' aeU L d) = _
    rw [image_comp, kjF hL hd hab]
    exact oL
  · rintro z ⟨w,hw,rfl⟩
    exact (D.inverse _).property
end PoincareMT.aY.dO.Annuli.aH2
end
