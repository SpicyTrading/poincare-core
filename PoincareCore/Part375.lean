/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part372
import PoincareCore.Part371
import PoincareCore.Part373
import PoincareCore.Part329
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => IsCompact
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => IsManifold
local notation:max "Qi" => NormedSpace
local notation:max "Qj" => ContMDiffOn
local notation:max "Ql" => TangentSpace
local notation:max "Qm" => Continuous
local notation:max "Qn" => ContinuousWithinAt
local notation:max "Qo" => PartialDiffeomorph
local notation:max "Qp" => ContDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.je
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem lXv
    {M : Type u} {X : Type v} [Qa M] [Qa X]
    [Qf E₃ M] [Qf E₃ X]
    [Qh (𝓡 3) ∞ M] [Qh (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
    (N : d9 g) (D : aO h)
    (phi : Qo (𝓡 3) (𝓡 3) M X ∞)
    (hsource : N.carrier ⊆ phi.source)
    (hR : 0 < D.aF (phi N.center))
    (lZ : acF N.epsilon 0 (fun z u u' =>
      D.aF (phi N.center) * oP h (phi ∘ N.cO) z u u')) :
    ∃ E : d9 h,
      E.epsilon = N.epsilon ∧ E.center = phi N.center ∧ E.connection = D ∧
      E.carrier = phi '' N.carrier ∧ E.lK = phi '' N.lK ∧
      E.cO = phi ∘ N.cO ∧
      E.dD = N.dD ∘ phi.symm ∧
      ∀ a b : ℝ, -N.epsilon⁻¹ ≤ a → b ≤ N.epsilon⁻¹ →
        E.region a b = phi '' N.region a b := by
  classical
  have hcenter := N.aay
  rw [N.amF] at hcenter
  obtain ⟨⟨q, z⟩, hz, hq⟩ := hcenter
  have hz0 : z = 0 := hz.2
  subst z
  let r := D.aF (phi N.center) ^ (-1 / 2 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hR _
  have jg : r⁻¹ ^ 2 = D.aF (phi N.center) := by
    dsimp only [r]
    rw [inv_pow, ← Real.rpow_mul_natCast hR.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  have hdom : Ioo (-N.epsilon⁻¹ + 0) (N.epsilon⁻¹ + 0) ⊆
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by simp only [add_zero]; exact Subset.rfl
  have aUu : N.region (-N.epsilon⁻¹ + 0) (N.epsilon⁻¹ + 0) ⊆ phi.source :=
    fun _ hx => hsource hx.1
  have hR' : 0 < D.aF (phi (N.cO (q, 0))) := by
    simpa only [hq] using hR
  have hr' : r = D.aF (phi (N.cO (q, 0))) ^ (-1 / 2 : ℝ) := by
    rw [hq]
  have cmT : acF N.epsilon 0 (fun z u u' => r⁻¹ ^ 2 *
      oP h (fun z => phi (N.cO (z.1, z.2 + 0))) z u u') := by
    simpa only [add_zero, jg, Function.comp_def, Prod.mk.eta] using lZ
  let E := N.flX phi.toOpenPartialHomeomorph phi.contMDiffOn_toFun
    phi.contMDiffOn_invFun N.epsilon_pos N.aiJ hdom aUu D q hr hR' hr' cmT
  have aKF := N.jPR phi.toOpenPartialHomeomorph phi.contMDiffOn_toFun
    phi.contMDiffOn_invFun N.epsilon_pos N.aiJ hdom aUu D q hr hR' hr'
    cmT rfl rfl
  refine ⟨E, rfl, ?_, rfl, aKF.1, aKF.2, ?_, ?_, ?_⟩
  · exact congrArg phi hq
  · funext z
    change phi (N.cO (z.1, z.2 + 0)) = phi (N.cO z)
    simp only [add_zero]
  · funext x
    change ((N.dD (phi.symm x)).1,
      (N.dD (phi.symm x)).2 - 0) = N.dD (phi.symm x)
    simp only [sub_zero]
  · intro a b ha hb
    convert N.jPJ phi.toOpenPartialHomeomorph
      phi.contMDiffOn_toFun phi.contMDiffOn_invFun N.epsilon_pos N.aiJ hdom
      aUu D q hr hR' hr' cmT a b ha hb using 1
    simp only [add_zero]
    rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
theorem lYu
    {g0 : k5} {G : anL g0}
    {atlas : a4w} {v gamma : ℝ} {z : cZ}
    (N : a6W atlas G v gamma z (Ioc (-(1 + gamma)) 0)) :
    0 < v - ((G.connection v).aF z)⁻¹ := by
  let q := (G.connection v).aF z
  have hq : 0 < q := N.ahx
  have hu : -(1 + gamma / 2) ∈ Ioc (-(1 + gamma)) 0 := by
    constructor <;> linarith only [N.epsilon_pos]
  have htime : 0 ≤ v + (-(1 + gamma / 2)) / q := (N.eTu _ hu).1
  have aby : 0 < (gamma / 2) / q := div_pos (half_pos N.epsilon_pos) hq
  have heq : v - q⁻¹ = (v + (-(1 + gamma / 2)) / q) + (gamma / 2) / q := by
    simp only [div_eq_mul_inv]
    ring
  change 0 < v - q⁻¹
  rw [heq]
  exact add_pos_of_nonneg_of_pos htime aby
theorem pKD
    {v q nu : ℝ} (hq : 0 < q) (o8 : 0 < v - q⁻¹) (hnu : 0 < nu) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s rho : ℝ,
      |s - v| < delta → |rho - q| < delta →
      0 < rho ∧ ∀ u ∈ Icc (-1 : ℝ) 0,
        s + u / rho ∈ Ioc 0 s ∧
          |s + u / rho - (v + u / q)| < nu := by
  have iJ := pH5
    (p0 := (v, q)) (T := fun p : ℝ × ℝ => p.1)
    (R := fun p : ℝ × ℝ => p.2) continuousAt_fst continuousAt_snd hq o8
    (show v < v + 1 by linarith) hnu
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp iJ
  refine ⟨delta, hdelta, ?_⟩
  intro s rho hs jD
  have hmem : (s, rho) ∈ Metric.ball (v, q) delta := by
    simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using ⟨hs, jD⟩
  obtain ⟨mo, avE⟩ := hball hmem
  refine ⟨mo, ?_⟩
  intro u hu
  obtain ⟨ko, lZ⟩ := avE u hu
  refine ⟨⟨ko.1, ?_⟩, lZ⟩
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hu.2 mo.le)
theorem xEl
    {g0 : k5} (standard : agj g0)
    {theta A v gamma nu : ℝ} (lX : theta < 1) (hA : 0 < A)
    (hv : v ∈ Icc 0 theta) {z : cZ}
    (N : a6W standard.atlas standard.flow v gamma z
      (Ioc (-(1 + gamma)) 0))
    (hz : z ∈ g0.metric.ball 0 A) (hnu : 0 < nu) :
    ∃ adu delta : ℝ, ∃ V : Set cZ,
      0 < adu ∧ 0 < delta ∧ IsOpen V ∧ z ∈ V ∧ V ⊆ g0.metric.ball 0 A ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5), HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      ∀ (_comparison : atT F S A eta e initial.chart)
        (_hh : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J),
      s ≤ theta → |s - v| < delta → ∀ z' ∈ V,
      let h := F.parameters.h t
      let b := t + s / (h⁻¹ ^ 2)
      let p := e.forward s hs (initial.chart z')
      let Q := (F.connection b).aF p
      let rho := h ^ 2 * Q
      let q := (standard.flow.connection v).aF z
      0 < Q ∧ |rho - q| < nu ∧
        0 < (standard.flow.connection v).aF z' ∧
        |(standard.flow.connection v).aF z' - q| < nu ∧
        ∀ u ∈ Icc (-1 : ℝ) 0,
          s + u / rho ∈ Ioc 0 s ∧
          |s + u / rho - (v + u / q)| < nu ∧
          b + u / Q = t + (s + u / rho) / (h⁻¹ ^ 2) := by
  let q := (standard.flow.connection v).aF z
  have hq : 0 < q := N.ahx
  obtain ⟨fX1, exk, lB⟩ := pKD
    hq (lYu N) hnu
  let xi := min (min fX1 nu) (q / 2)
  have hxi : 0 < xi := lt_min (lt_min exk hnu) (half_pos hq)
  have xEm : xi ≤ fX1 := (min_le_left _ _).trans (min_le_left _ _)
  have pKE : xi ≤ nu := (min_le_left _ _).trans (min_le_right _ _)
  have xEn : xi ≤ q / 2 := min_le_right _ _
  obtain ⟨adu, eVb, aqQ, b5b, aVy⟩ :=
    jTB standard lX hA (half_pos hxi)
  let V := g0.metric.ball 0 A ∩
    {x | |(standard.flow.connection v).aF x - q| < xi / 2}
  have hball : IsOpen (g0.metric.ball 0 A) := by
    rw [M36.bf2 g0 hA]
    exact Metric.isOpen_ball
  have hV : IsOpen V := hball.inter
    (isOpen_lt (((nD.atH
      (standard.flow.connection v)).continuous.sub continuous_const).abs) continuous_const)
  have hzV : z ∈ V := by
    refine ⟨hz, ?_⟩
    simpa only [mem_ofPred_eq, q, sub_self, abs_zero] using half_pos hxi
  refine ⟨adu, min eVb fX1, V, aqQ, lt_min b5b exk, hV, hzV,
    inter_subset_left, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh auU
    comparison hh s hs hst iJ z' hz'
  have ecy : |s - v| < eVb := iJ.trans_le (min_le_left _ _)
  have xEo : |s - v| < fX1 := iJ.trans_le (min_le_right _ _)
  have fnk : z' ∈ F.n5.metric.ball 0 A := z5.symm ▸ hz'.1
  have aWX := aVy F z5 S hS t hT hn i J U e initial eta jh auU
    comparison hh s hs hst v hv ecy z' fnk
  let h := F.parameters.h t
  let b := t + s / (h⁻¹ ^ 2)
  let p := e.forward s hs (initial.chart z')
  let Q := (F.connection b).aF p
  let rho := h ^ 2 * Q
  have aar : |rho - (standard.flow.connection v).aF z'| ≤ xi / 2 := by
    cases z5
    cases hS
    exact (show |rho - (standard.flow.connection v).aF z'| ≤
      ‖(h ^ 2 * Q,
          h ^ 3 * aje (F.metric b) (F.connection b) p,
          h ^ 4 * ((F.connection b).laplacian (F.connection b).aF p +
            2 * (F.connection b).z6 p)) -
        ((standard.flow.connection v).aF z',
          aje (standard.flow.metric v) (standard.flow.connection v) z',
          (standard.flow.connection v).laplacian
            (standard.flow.connection v).aF z' +
            2 * (standard.flow.connection v).z6 z')‖ by
        exact le_max_left _ _).trans aWX
  have oq : |(standard.flow.connection v).aF z' - q| < xi / 2 := hz'.2
  have jD : |rho - q| < xi :=
    (abs_sub_le rho ((standard.flow.connection v).aF z') q).trans_lt
      (by linarith only [aar, oq])
  obtain ⟨iwV, avE⟩ := lB s rho xEo (jD.trans_le xEm)
  have hQ : 0 < Q := (mul_pos_iff_of_pos_left (sq_pos_of_pos hh)).mp iwV
  have lZy : 0 < (standard.flow.connection v).aF z' := by
    have hleft := (abs_lt.mp oq).1
    linarith only [hleft, hq, xEn]
  refine ⟨hQ, jD.trans_le pKE, lZy,
    oq.trans_le (by linarith only [pKE, hxi.le]), ?_⟩
  intro u hu
  obtain ⟨ko, lZ⟩ := avE u hu
  refine ⟨ko, lZ, ?_⟩
  field_simp [hh.ne', hQ.ne']
  ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open aaI Proofs.wI
local notation "E" => cZ
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
noncomputable local instance afeD :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afeE : Qi ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
private theorem xBk
    {X : Type u} [Qa X] [Qf (Qb ℝ (Fin 3)) X]
    [Qh (𝓡 3) ∞ X] {g0 : RiemannianMetric 3 E} (N : d9 g0)
    (g : RiemannianMetric 3 E) (h : RiemannianMetric 3 X)
    {f : E → X} {U : Set E} (hU : IsOpen U)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ f U) (hNU : N.carrier ⊆ U)
    (A : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ x ∈ U, ∀ v w : E,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w) = A x v w)
    (q : aZ) {y : n6}
    (hy : y.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (i l : Fin 3) :
    vh (oP h (f ∘ N.cO))
        (chartAt E₂ q) y i l -
      vh (oP g N.cO)
        (chartAt E₂ q) y i l =
      vh
        (fun z v w => (A (N.cO z) - g.jd (N.cO z))
          (mfderiv Ic (𝓡 3) N.cO z v)
          (mfderiv Ic (𝓡 3) N.cO z w)) (chartAt E₂ q) y i l := by
  let z : e8 := ((chartAt E₂ q).symm y.1, y.2)
  have hx := hNU (N.a4z (z := z) hy)
  have jU := (N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from
        ⟨mem_univ _, hy⟩))).mdifferentiableAt (by simp)
  have htarget := (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdiff (v w : aiK z) :
      oP h (f ∘ N.cO) z v w -
        oP g N.cO z v w =
        (A (N.cO z) - g.jd (N.cO z))
          (mfderiv Ic (𝓡 3) N.cO z v)
          (mfderiv Ic (𝓡 3) N.cO z w) := by
    unfold oP
    rw [mfderiv_comp z htarget jU]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, sub_apply]
    rw [hA _ hx]
    rfl
  exact hdiff _ _
theorem pJH
    {g0 : k5} (standard : agj g0)
    {theta A v L : ℝ} (lX : theta < 1) (hA : 0 < A) (hL : 0 < L)
    (N : d9 (standard.flow.metric v))
    (hsource : N.carrier ⊆ g0.metric.ball 0 A)
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5), HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ 1 / ((m : ℝ) + 1) →
      ∀ (comparison : atT F S A eta e initial.chart)
        (hh : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ rho : ℝ, 0 < rho → rho ≤ L →
      let phi := aXu e initial comparison s hs
      let Q := (F.parameters.h t)⁻¹ ^ 2
      let g' := aEY (F.metric (t + s / Q)) Q
        (sq_pos_of_pos (inv_pos.mpr hh))
      ∀ (q : aZ) (z : ℝ), z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          rho * vh
            (oP g' (phi ∘ N.cO)) (chartAt E₂ q) y a b -
          rho * vh
            (oP (standard.flow.metric s) N.cO)
            (chartAt E₂ q) y a b) (0, z)‖ ≤ C * eta := by
  have hNK : N.carrier ⊆ {x : E | g0.metric.edist 0 x ≤ ENNReal.ofReal A} := by
    intro x hx
    exact (show g0.metric.edist 0 x < ENNReal.ofReal A from hsource hx).le
  obtain ⟨C0, hC0, baO⟩ := pHt N m hm
    (M36.byJ g0 hA.le) hNK
  obtain ⟨C1, hC1, aEL⟩ :=
    lXl standard lX hA m
  refine ⟨C0 * (L * C1), mul_pos hC0 (mul_pos hL hC1), ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh eVc comparison hh s hs hst
    rho jD lY0
  have fXs := aEL F z5 S hS t hT hn i J U e initial eta jh eVc
    comparison s hs hst
  cases z5
  cases hS
  let V := F.n5.metric.ball 0 A
  have hV : IsOpen V := (aVT initial).open_source
  have himage : initial.chart '' V = U := comparison.choose_spec.2.2.2.1
  have hU : IsOpen U := himage ▸ (aVT initial).open_target
  have hmap : MapsTo initial.chart V U := fun _ hx => himage ▸ mem_image_of_mem initial.chart hx
  let phi := aXu e initial comparison s hs
  let Q := (F.parameters.h t)⁻¹ ^ 2
  let g' := aEY (F.metric (t + s / Q)) Q (sq_pos_of_pos (inv_pos.mpr hh))
  let coeff := a6Z e initial.chart s hs
  let T : E → E →L[ℝ] E →L[ℝ] ℝ :=
    fun x => rho • (coeff x - (standard.flow.metric s).jd x)
  have hcoeff := ivP e hU hV initial.a4n hmap s hs
  have hT (x : E) (hx : x ∈ N.carrier) : ContDiffAt ℝ ∞ T x :=
    ((hcoeff.contDiffAt (hV.mem_nhds (hsource hx))).sub
      ((standard.flow.metric s).afL x)).const_smul rho
  have cnu (x : E) (hx : x ∈ N.carrier) (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j T x‖ ≤ (L * C1) * eta := by
    have hnew := hcoeff.contDiffAt (hV.mem_nhds (hsource hx))
    have hold := (standard.flow.metric s).afL x
    change ‖iteratedFDeriv ℝ j
      (fun x => rho • (coeff x - (standard.flow.metric s).jd x)) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((hnew.sub hold).of_le
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs,
      abs_of_pos jD, fun_iteratedFDeriv_sub_apply
        (hnew.of_le (by exact_mod_cast le_top)) (hold.of_le (by exact_mod_cast le_top))]
    exact (mul_le_mul lY0 (fXs x (hsource hx) j hj)
      (norm_nonneg _) hL.le).trans_eq (by ring)
  have lXu : ContMDiffOn (𝓡 3) (𝓡 3) ∞ phi V := by
    simpa only [phi, ddz] using
      (aXu e initial comparison s hs).contMDiffOn_toFun
  have d7 (x : E) (hx : x ∈ V) (w w' : E) :
      g'.inner (phi x) (mfderiv (𝓡 3) (𝓡 3) phi x w)
        (mfderiv (𝓡 3) (𝓡 3) phi x w') = coeff x w w' :=
    jTE e initial comparison s hs hh hx w w'
  dsimp only
  intro q z hz j hj a b
  let tensor : abl := fun w u u' => T (N.cO w)
    (mfderiv Ic (𝓡 3) N.cO w u) (mfderiv Ic (𝓡 3) N.cO w u')
  have hbound := baO T hT ((L * C1) * eta)
    (mul_nonneg (mul_nonneg hL.le hC1.le) jh.le) cnu q z hz j hj a b
  have heq : (fun y =>
      rho * vh (oP g'
        (phi ∘ N.cO)) (chartAt E₂ q) y a b -
      rho * vh (oP (standard.flow.metric s)
        N.cO) (chartAt E₂ q) y a b) =ᶠ[𝓝 (0, z)]
      (fun y => vh tensor (chartAt E₂ q) y a b) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (0, z) ∈ (univ : Set E₂) ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from
        ⟨mem_univ _, hz⟩)] with y hy
    rw [← mul_sub, xBk N
      (standard.flow.metric s) g' hV lXu hsource coeff d7 q hy.2 a b]
    rfl
  rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
  exact hbound.trans_eq (by ring)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal BigOperators
namespace PoincareMT.je
private theorem xyk {epsilon u : ℝ}
    {B : abl} (h : acF epsilon u B)
    (he : 0 < epsilon) (hlo : -2 ≤ u) (hu : u < 1)
    {z : e8} (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (a : Fin 2 → Fin 3) :
    |abt u (chartAt (Qb ℝ (Fin 2)) z.1)
      B 0 (chartAt (Qb ℝ (Fin 2)) z.1 z.1, z.2) a| < 6 * epsilon := by
  let T := abt u
    (chartAt (Qb ℝ (Fin 2)) z.1) B 0
      (chartAt (Qb ℝ (Fin 2)) z.1 z.1, z.2) a
  have aiL (i : Fin 3) :
      (1 / 6 : ℝ) ≤ ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] i := by
    have hinv : (1 / 6 : ℝ) ≤ (2 * (1 - u))⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le
        (a := 2 * (1 - u)) (b := 6) (by linarith) (by linarith)
    fin_cases i <;> first | exact hinv | norm_num
  have hw : (1 / 6 : ℝ) ^ 2 ≤
      ∏ i, ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] (a i) := by
    calc
      _ = ∏ _ : Fin 2, (1 / 6 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num)
        (fun i _ => aiL (a i))
  have hb : (1 / 6 : ℝ) ^ 2 * T ^ 2 < epsilon ^ 2 :=
    (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans_lt
      (h.lR3 hu hz (Nat.zero_le _) a)
  change |T| < 6 * epsilon
  apply abs_lt_of_sq_lt_sq _ (by positivity)
  nlinarith
section fXu
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem pIA {epsilon u : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) (g : RiemannianMetric 3 cZ)
    (he : 0 < epsilon) (hu : u ∈ Icc (-2) 0)
    (lZ : acF epsilon u (oP g N.coordinate))
    (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (v : Qb ℝ (Fin 3)) :
    |g.c7 (N.coordinate ∘ lN.ak1 q)
        (lN.wP.symm (0, s)) v v -
      lN.bJw u (lN.wP.symm (0, s)) v v| ≤
        18 * epsilon * ‖v‖ ^ 2 := by
  let p := lN.wP.symm (0, s)
  let B := g.c7 (N.coordinate ∘ lN.ak1 q) p
  let C := lN.bJw u p
  have hp : lN.wP p = (0, s) :=
    lN.wP.apply_symm_apply (0, s)
  have hdom : (lN.wP p).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    simpa only [hp] using hs
  have bL1 : u < 1 := hu.2.trans_lt (by norm_num)
  have hB (i j : Fin 3) :
      |(B - C) (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)| ≤ 6 * epsilon := by
    have hb := xyk lZ he hu.1 bL1 (z := (q, s)) hs ![i, j]
    rw [lN.aLa] at hb
    norm_num [abt] at hb
    have hC := lN.eUr u bL1 q p i j
    change C (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j) = _ at hC
    change |B (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j) -
      C (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)| ≤ _
    rw [hC, N.gGv g q hdom, hp]
    exact hb.le
  have zL := lN.itS (B - C) (by positivity) hB v
  change |B v v - C v v| ≤ 3 * (6 * epsilon) * ‖v‖ ^ 2 at zL
  simpa only [show (3 : ℝ) * (6 * epsilon) = 18 * epsilon by ring] using zL
theorem xyl {epsilon u : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) (g : RiemannianMetric 3 cZ)
    (he : 0 < epsilon) (cQ : epsilon ≤ 1 / 1200) (hu : u ∈ Icc (-2) 0)
    (lZ : acF epsilon u (oP g N.coordinate))
    (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (v : Qb ℝ (Fin 3)) :
    (197 / 200 : ℝ) * ‖v‖ ^ 2 ≤
      g.c7 (N.coordinate ∘ lN.ak1 q)
        (lN.wP.symm (0, s)) v v := by
  have zL := pIA N g he hu lZ q s hs v
  have oq := lN.gGu hu.2 s v
  have aed : 18 * epsilon * ‖v‖ ^ 2 ≤ (3 / 200 : ℝ) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hlo := (abs_le.mp zL).1
  linarith
end fXu
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xEc
    {g0 : k5} (standard : agj g0)
    {s : ℝ} (hs : s ∈ Ico 0 standard.flow.base.lifetime)
    (x : cZ) (v : Ql (𝓡 3) x) :
    (standard.flow.metric s).cV x v ≤ g0.metric.cV x v := by
  have hsub : Icc 0 s ⊆ Ico 0 standard.flow.base.lifetime :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hs.2⟩
  have hmono := standard.flow.base.flow.irG
    (convex_Icc (0 : ℝ) s) hsub x v (fun t ht =>
      M04.c0D (standard.flow.connection t) x
        (standard.bk5 t (hsub ht) x) v)
  have hinner := hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
  change (standard.flow.metric s).inner x v v ≤ (standard.flow.metric 0).inner x v v at hinner
  have z5 : standard.flow.metric 0 = g0.metric := standard.flow.base.aPW
  rw [z5] at hinner
  exact Real.sqrt_le_sqrt hinner
theorem xz4
    {F : kW.{u}} (standard : agj F.n5)
    {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6}
    {A eta : ℝ} {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F standard.flow A eta e initial.chart)
    (hh : 0 < F.parameters.h t) (jh : 0 < eta) (auU : eta ≤ 1 / 1000)
    (s : ℝ) (hs : s ∈ J) {x : cZ}
    (hx : x ∈ F.n5.metric.ball 0 A) (v : TangentSpace (𝓡 3) x) :
    let f := aXu e initial comparison s hs
    (F.metric (t + s / ((F.parameters.h t)⁻¹ ^ 2))).cV
      (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        (2 * F.parameters.h t) * F.n5.metric.cV x v := by
  let f := aXu e initial comparison s hs
  let g := F.metric (t + s / ((F.parameters.h t)⁻¹ ^ 2))
  have j4 : eta ≤ (2 : ℝ) ^ 2 - 1 := by linarith only [auU]
  have jG : eta ≤ 1 - (2 : ℝ)⁻¹ ^ 2 := by norm_num; linarith only [auU]
  have h := (pHr e initial comparison hh jh
    (by norm_num : (0 : ℝ) < 2) j4 jG s hs hx v).1
  change RiemannianMetric.cV
      (M13.ado g ((F.parameters.h t)⁻¹ ^ 2)
        (sq_pos_of_pos (inv_pos.mpr hh))) (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ _ at h
  rw [M13.dkM,
    Real.sqrt_sq (inv_pos.mpr hh).le] at h
  have oq := xEc standard
    (comparison.choose_spec.2.2.1 s hs) x v
  have hbound := h.trans (mul_le_mul_of_nonneg_left oq (by norm_num : (0 : ℝ) ≤ 2))
  dsimp only
  calc
    _ = F.parameters.h t * ((F.parameters.h t)⁻¹ *
        g.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
    _ ≤ F.parameters.h t * (2 * F.n5.metric.cV x v) :=
      mul_le_mul_of_nonneg_left hbound hh.le
    _ = _ := by ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open aaI Proofs.wI
noncomputable local instance afeK :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afeL :
    Qi ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afeM :
    Qe (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afeN :
    Qi ℝ (afh 3) := Prod.normedSpace
theorem xDR {g0 : k5}
    (P : bTO.{u} g0) {theta : ℝ} (lX : theta < 1) :
    ∃ mu : ℝ, 0 < mu ∧ ∀ A : ℝ, 0 < A →
      ∃ adu : ℝ, 0 < adu ∧ adu ≤ 1 / 2 ∧
        ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
          (S : anL F.n5), HEq S P.agW.flow →
          ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
            (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
            (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
            (initial : asT F t hT i A)
            (eta : ℝ), 0 < eta → eta ≤ adu →
          atT F S A eta e initial.chart →
          ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
          ∀ w : Ql (𝓡 3) (e.forward s hs ((F.event t hT).caps i).tip),
            (mu / (F.parameters.h t) ^ 2) *
                (F.metric (t + s / ((F.parameters.h t)⁻¹ ^ 2))).inner
                  (e.forward s hs ((F.event t hT).caps i).tip) w w ≤
              (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).e4
                (e.forward s hs ((F.event t hT).caps i).tip) w w := by
  obtain ⟨mu, hmu, delta, hdelta, oq⟩ :=
    xDS P lX
  refine ⟨mu, hmu, ?_⟩
  intro A hA
  obtain ⟨C, hC, qO⟩ := jUh P.agW lX hA
  let adu := min (1 / 2 : ℝ) (delta / C)
  have aqQ : 0 < adu := lt_min (by norm_num) (div_pos hdelta hC)
  refine ⟨adu, aqQ, min_le_left _ _, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh ir3 comparison s hs hst
  have a5R : eta ≤ 1 / 2 := ir3.trans (min_le_left _ _)
  have yJ : C * eta ≤ delta := by
    have h := (le_div_iff₀ hC).mp (ir3.trans (min_le_right _ _))
    nlinarith only [h]
  have hzero : (0 : cZ) ∈ F.n5.metric.ball 0 A := by
    change F.n5.metric.edist 0 0 < ENNReal.ofReal A
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hA
  have iJ := (qO F z5 S hS t hT hn i J U e initial eta
    jh a5R comparison s hs hst 0 hzero).trans yJ
  have htime : s ∈ Icc (0 : ℝ) theta :=
    ⟨(comparison.choose_spec.2.2.1 s hs).1, hst⟩
  have jG : ∀ v : cZ,
      mu * a6Z e initial.chart s hs 0 v v ≤
        rH.bGa
          (aax (a6Z e initial.chart s hs) 0) v v := by
    cases z5
    cases hS
    exact (oq s htime _ iJ).2
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have yA := xz0 e initial comparison hh s hs hzero jG
  have hpoint : e.forward s hs (initial.chart 0) =
      e.forward s hs ((F.event t hT).caps i).tip :=
    congrArg (e.forward s hs) initial.dEb
  exact hpoint ▸ yA
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xz6
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {base Q a A D : ℝ}
    (ht : base ∈ H.generalized.interval) (hQ : 0 < Q) (ha : a < 0)
    (x : (H.generalized.slice base).carrier)
    (jg : H.generalized.scalar ⟨base, x⟩ = Q)
    (e : rJ F (F.slice base) base Q (Icc a 0)
      ((F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q)))
    (agZ : ∀ hs y,
      y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) →
        HEq (e.forward 0 hs y) y)
    (aWf : esL H.generalized A D base x) :
    ∀ y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q),
      (F.connection base).aF y ≤ D * Q := by
  have hzero : (0 : ℝ) ∈ Icc a 0 := ⟨ha.le, le_rfl⟩
  have hreg := e.dds hzero ⟨a, ⟨le_rfl, ha.le⟩, ha⟩
  have hball : (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) ⊆
      range (H.history.forward base ht) := by
    rw [H.b2n]
    intro y hy
    have hp : (⟨base + 0 / Q, e.forward 0 hzero y⟩ : Σ s, (F.slice s).carrier) =
        ⟨base, y⟩ := Sigma.ext (by simp) (agZ hzero y hy)
    exact (congrArg (fun p : Σ s, (F.slice s).carrier =>
      p.2 ∈ aUP F p.1) hp).mp (hreg ⟨y, hy, rfl⟩)
  have himage := H.history.jTw base ht x (A / Real.sqrt Q) hball
  have aao : A / Real.sqrt Q = A * Q ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hQ.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := himage.symm ▸ hy
  rw [H.aBH]
  have h := aWf z (by simpa only [jg, aao] using hz)
  rw [jg] at h
  exact h
theorem xz7
    (S : afB.{u}) {epsilon C A : ℝ}
    (hepsilon : 0 < epsilon) (b50 : epsilon ≤ S.aiz.bwf)
    (hC : 0 < C) (hA : 0 ≤ A) :
    ∃ D0 D : ℝ, 0 < D0 ∧ 0 < D ∧
      ∀ (F : kW.{u}) (W : al9 F)
        (H : apc W) {base Q r a : ℝ}
        (ht : base ∈ H.generalized.interval), 0 < base → 0 < Q → a < 0 →
      F.parameters.epsilon = epsilon → F.parameters.C = C →
      ai7 F → apl F (Ico 0 base) r →
      r⁻¹ ^ 2 ≤ Q → ∀ x : (H.generalized.slice base).carrier,
      H.generalized.scalar ⟨base, x⟩ = Q → D0 ≤ Q →
      ∀ e : rJ F (F.slice base) base Q (Icc a 0)
        ((F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q)),
      (∀ hs y,
        y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) →
          HEq (e.forward 0 hs y) y) →
      ∀ y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q),
        (F.connection base).aF y ≤ D * Q := by
  obtain ⟨D0, D, hD0, hD, estimate⟩ :=
    lVv S epsilon hepsilon b50 C hC A hA
  refine ⟨D0, D, hD0, hD, ?_⟩
  intro F W H base Q r a ht htpos hQ ha he aLJ ab5 aya ap3 x jg
    abo e agZ
  apply xz6 H ht hQ ha x jg e agZ
  apply estimate F W H (fun s hs => ab5 s (W.afN hs)) base ht htpos x
    (by simpa only [jg] using abo)
  intro s hs hsb _hregular y hy
  have b1n : Q ≤ (F.connection s).aF y := by
    rw [jg] at hy
    linarith only [hy, hQ]
  have hc := aya s ⟨F.ao7 (W.afN hs), hsb⟩
    (W.afN hs) y (ap3.trans b1n)
  simpa only [he, aLJ] using hc
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xPe
    {F : kW.{u}} {Z : l5.{u}}
    {origin c : ℝ} {U : Set Z.carrier}
    (P : aqZ.{u}) (awX : ai7 F)
    (e : rJ F Z origin 1 (Icc c 0) U)
    {x : Z.carrier} (hx : x ∈ U) (hc : c ≤ 0) {A rho : ℝ}
    (hA : 0 < A) (jD : 0 < rho)
    (awR : aUQ e x c ≤ 2 * rho⁻¹ ^ 2)
    (ikj : ∀ s ∈ Ioo c 0, origin + s / 1 ∉ F.lG →
      rho⁻¹ ^ 2 ≤ aUQ e x s →
        |cvb e x s| ≤ A * aUQ e x s ^ 2)
    (bCI : 64 * A * rho⁻¹ ^ 2 * (-c) ≤ 1) :
    ∀ s ∈ Icc c 0, aUQ e x s ≤ 4 * rho⁻¹ ^ 2 := by
  let f : ℝ → ℝ := fun t => aUQ e x (c + t)
  let rate : ℝ → ℝ := fun t => cvb e x (c + t)
  let events : Set ℝ := (fun t : ℝ => origin + c + t) ⁻¹' F.lG
  have htime : Icc (origin + c) origin ⊆ F.vO := by
    apply F.aJc.out
    · simpa only [div_one] using
        e.afN (mem_image_of_mem _ (show c ∈ Icc c 0 from ⟨le_rfl, hc⟩))
    · simpa only [zero_div, add_zero] using
        e.afN (mem_image_of_mem _ (show 0 ∈ Icc c 0 from ⟨hc, le_rfl⟩))
  have hfinite : (events ∩ Ioc 0 (-c)).Finite := by
    have hf := F.chl isCompact_Icc htime
    have hinj : Function.Injective (fun t : ℝ => origin + c + t) :=
      fun _ _ h => by linarith
    apply (hf.preimage hinj.injOn).subset
    intro t ht
    exact ⟨ht.1, by dsimp only [mem_Icc]; constructor <;> linarith [ht.2.1, ht.2.2]⟩
  have hcont : Qg f (Icc 0 (-c)) :=
    (pOl P awX e hx).comp
      (continuous_const.add continuous_id).continuousOn
      (by intro t ht; constructor <;> linarith [ht.1, ht.2])
  have hderiv : ∀ t ∈ Ioo 0 (-c), t ∉ events → HasDerivAt f (rate t) t := by
    intro t ht hnot
    have hs : c + t ∈ Ioo c 0 := by constructor <;> linarith [ht.1, ht.2]
    have cF2 : origin + (c + t) / 1 ∉ F.lG := by
      simpa only [events, mem_preimage, div_one, add_assoc] using hnot
    have h := (pOm P e hx hs cF2).comp t
      ((hasDerivAt_const t c).add (hasDerivAt_id t))
    simpa only [f, rate, Function.comp_def, div_one, zero_add, mul_one] using h
  have apU : ∀ t ∈ Ioo 0 (-c), t ∉ events →
      rho⁻¹ ^ 2 ≤ f t → rate t ≤ A * f t ^ 2 := by
    intro t ht hnot tW
    have hs : c + t ∈ Ioo c 0 := by constructor <;> linarith [ht.1, ht.2]
    have cF2 : origin + (c + t) / 1 ∉ F.lG := by
      simpa only [events, mem_preimage, div_one, add_assoc] using hnot
    exact (le_abs_self _).trans (ikj (c + t) hs cF2 tW)
  have hbound := pOn hA jD hfinite hcont hderiv
    (by simpa only [f, add_zero] using awR) apU bCI
  intro s hs
  have lB : c + (s - c) = s := by ring
  simpa only [f, lB] using
    hbound (s - c) (by constructor <;> linarith [hs.1, hs.2])
private theorem xPf {F : kW.{u}} {s t : ℝ}
    {x : (F.slice s).carrier} {y : (F.slice t).carrier} (hst : s = t) (hxy : HEq x y) :
    (F.connection s).aF x = (F.connection t).aF y := by
  cases hst
  cases hxy
  rfl
variable (S : afB.{u})
  (B : aG5.{u} S.setup.C)
  (p : afC S.constants)
  {F : kW.{u}} (O : adG F)
  (awR : F.n5 = S.setup.n5)
  (aPY : F.aj5 = S.constants) (hC : F.parameters.C = S.setup.C)
  {base Q T r : ℝ} (hBase : base ∈ Ico (wO p.i) O.H)
  (hT : 0 ≤ T) (aN1 : 64 * (T + 1) ≤ Q)
  (aAE : B.bo6 ≤ Q) (aCi : r⁻¹ ^ 2 ≤ Q)
  (awX : ai7 F)
  (auz : apl F (abg O ∩ Iio base) r)
  (aGp : ∀ t ∈ abg O ∩
      Ico (wO (p.i - 1)) O.H,
    F.parameters.delta t ≤ B.delta S.setup.n5 S.constants)
include awR aPY hC hBase hT aN1 aAE aCi awX auz aGp
theorem xPg
    (P : aqZ.{u})
    {Z : l5.{u}} {U : Set Z.carrier} {shift a L : ℝ}
    (e : rJ F Z (base + shift / Q) Q (Icc a 0) U)
    (hshift : shift ≤ 0) (ha : a ≤ 0) (adr : -T ≤ shift + a)
    {x : Z.carrier} (hx : x ∈ U) (hL : 1 ≤ L)
    (iwM : (F.connection ((base + shift / Q) + a / Q)).aF
      (e.forward a ⟨le_rfl, ha⟩ x) ≤ L * Q)
    (bCI : 64 * aTJ S B * L * (-a) ≤ 1) :
    ∀ s (hs : s ∈ Icc a 0),
      (F.connection ((base + shift / Q) + s / Q)).aF
        (e.forward s hs x) ≤ 4 * L * Q := by
  have hQ := e.iO
  have alq : 0 < L := zero_lt_one.trans_le hL
  have hLQ : 0 < L * Q := mul_pos alq hQ
  have hmem : MapsTo (fun z : ℝ => Q * z) (Icc (a / Q) 0) (Icc a 0) := by
    intro z hz
    constructor
    · simpa only [mul_comm] using (div_le_iff₀ hQ).mp hz.1
    · exact mul_nonpos_of_nonneg_of_nonpos hQ.le hz.2
  have hmono : StrictMonoOn (fun z : ℝ => Q * z) (Icc (a / Q) 0) := by
    intro z _ w _ hzw
    exact mul_lt_mul_of_pos_left hzw hQ
  have lB (z : ℝ) (_hz : z ∈ Icc (a / Q) 0) :
      (base + shift / Q) + z / 1 = (base + shift / Q) + (Q * z) / Q := by
    rw [div_one, mul_div_cancel_left₀ z hQ.ne']
  let f : rJ F Z (base + shift / Q) 1 (Icc (a / Q) 0) U :=
    Proofs.je.bm9 e (by norm_num) ordConnected_Icc
      (fun z => Q * z) hmem hmono lB
  have yA (z : ℝ) (hz : z ∈ Icc (a / Q) 0) :
      aUQ f x z = aUQ e x (Q * z) := by
    rw [byR f x z hz, byR e x (Q * z) (hmem hz)]
    exact xPf (lB z hz)
      (Proofs.je.bo7 e
        (by norm_num) ordConnected_Icc (fun z => Q * z) hmem hmono lB z hz x)
  let rho := (Real.sqrt (L * Q))⁻¹
  have jD : 0 < rho := inv_pos.mpr (Real.sqrt_pos.mpr hLQ)
  have dqJ : rho⁻¹ ^ 2 = L * Q := by
    dsimp only [rho]
    rw [inv_inv, Real.sq_sqrt hLQ.le]
  have haQ : a / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hQ.le
  have hstart : aUQ f x (a / Q) ≤ 2 * rho⁻¹ ^ 2 := by
    have hcancel : Q * (a / Q) = a := by field_simp
    rw [yA (a / Q) ⟨le_rfl, haQ⟩, hcancel,
      byR e x a ⟨le_rfl, ha⟩, dqJ]
    exact iwM.trans (by linarith only [hLQ])
  have apU : ∀ z ∈ Ioo (a / Q) 0,
      (base + shift / Q) + z / 1 ∉ F.lG →
      rho⁻¹ ^ 2 ≤ aUQ f x z →
        |cvb f x z| ≤ aTJ S B * aUQ f x z ^ 2 := by
    intro z hz _hnot tW
    have hzI := Ioo_subset_Icc_self hz
    have b1n : Q ≤ (F.connection ((base + shift / Q) + z / 1)).aF
        (f.forward z hzI x) := by
      rw [dqJ, byR f x z hzI] at tW
      exact (by nlinarith only [hL, hQ] : Q ≤ L * Q).trans tW
    have htime : (base + shift / Q) + z / 1 ∈ Ico (base - T / Q) base := by
      have hleft := div_le_div_of_nonneg_right adr hQ.le
      rw [neg_div, add_div] at hleft
      have hright := div_nonpos_of_nonpos_of_nonneg hshift hQ.le
      simp only [mem_Ico, div_one]
      constructor <;> linarith only [hleft, hright, hz.1, hz.2]
    have h := iwN S B p O awR aPY hC
      hBase hT aN1 aAE aCi awX auz aGp htime
      (f.forward z hzI x) b1n
    classical
    simpa only [aUQ, cvb, dif_pos hzI] using h.2.2
  have tO : 64 * aTJ S B * rho⁻¹ ^ 2 * (-(a / Q)) ≤ 1 := by
    rw [dqJ]
    have heq : 64 * aTJ S B * (L * Q) * (-(a / Q)) =
        64 * aTJ S B * L * (-a) := by field_simp [hQ.ne']
    rw [heq]
    exact bCI
  have hbound := xPe P awX f hx haQ
    (dqy S B) jD hstart apU tO
  intro s hs
  have hs' : s / Q ∈ Icc (a / Q) 0 :=
    ⟨div_le_div_of_nonneg_right hs.1 hQ.le, div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le⟩
  have h := hbound (s / Q) hs'
  have hcancel : Q * (s / Q) = s := by field_simp
  rw [yA (s / Q) hs', hcancel, byR e x s hs, dqJ] at h
  simpa only [mul_assoc] using h
theorem xPh
    (P : aBn.{u})
    {Z : l5.{u}} {U : Set Z.carrier} {shift a L eta : ℝ}
    (e : rJ F Z (base + shift / Q) Q (Icc a 0) U)
    (hshift : shift ≤ 0) (ha : a ≤ 0) (adr : -T ≤ shift + a)
    {x : Z.carrier} (hx : x ∈ U) (hL : 1 ≤ L)
    (iwM : (F.connection ((base + shift / Q) + a / Q)).aF
      (e.forward a ⟨le_rfl, ha⟩ x) ≤ L * Q)
    (bCI : 64 * aTJ S B * L * (-a) ≤ 1)
    (jh : 0 < eta) (bT5 : bP8 (4 * L) eta ≤ Q) :
    ∀ s (hs : s ∈ Icc a 0),
      |(F.connection ((base + shift / Q) + s / Q)).iQ
        (e.forward s hs x)| ≤ (13 * max (4 * L) 1) * Q ∧
      (F.connection ((base + shift / Q) + s / Q)).agn
        (e.forward s hs x) ≤ eta * Q := by
  have hscalar := xPg S B p O awR aPY hC
    hBase hT aN1 aAE aCi awX auz aGp
    ⟨P.m04, P.m13.a4h⟩ e hshift ha adr hx hL iwM bCI
  intro s hs
  apply gHW P
    (awX _ (e.afN (mem_image_of_mem _ hs))) (by linarith only [hL])
    jh bT5 (mem_univ _)
  exact hscalar s hs
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xxJ (P : alX.{u})
    (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p)
    {H r B : ℝ} (oW : (p.r (Fin.last p.i))⁻¹ ^ 2 ≤ H)
    (hr : 0 < r) (hB : wI.bcJ S ≤ B)
    (ajU : 3 * r ≤ (Real.sqrt H)⁻¹ / (8 * B)) :
    ∃ k : ℝ, 0 < k ∧
      ∀ (F : kW.{u}) (O : adG F),
        apF p F O →
        ∀ T ∈ abg O ∩ cu7 p,
          ∀ (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier],
            ∀ i : Fin (F.event T hT).w6,
              ∀ q z : (F.slice T).carrier, z ∈ ((F.event T hT).caps i).carrier →
                ¬ auT F T q →
                (F.connection T).aF q ≤ H →
                (F.connection T).aF z ≤ H →
                (F.metric T).edist q z < ENNReal.ofReal (2 * r) →
                ∀ s : ℝ, 0 < s → s ≤ 3 * r →
                  ENNReal.ofReal (k * s ^ 3) ≤ m7 (F.metric T)
                    ((F.metric T).ball q s) := by
  have hH : 0 < H :=
    (pow_pos (inv_pos.mpr (p.r_pos (Fin.last p.i))) 2).trans_le oW
  let dxH := max H (r⁻¹ ^ 2)
  have dAW : 0 < dxH := hH.trans_le (le_max_left _ _)
  obtain ⟨d, k0, hd, hk0, dNM, kS⟩ := xxK
    P S p compatible dxH (oW.trans (le_max_left _ _))
  have hroot : r⁻¹ ≤ Real.sqrt dxH := by
    have aek : r⁻¹ ^ 2 ≤ dxH := le_max_right _ _
    have yQ := inv_pos.mpr hr
    have yT := Real.sqrt_pos.mpr dAW
    nlinarith [Real.sq_sqrt dAW.le]
  have hdr : d ≤ r := dNM.trans (by
    have h := (inv_le_inv₀ (Real.sqrt_pos.mpr dAW) (inv_pos.mpr hr)).mpr hroot
    simpa only [inv_inv] using h)
  let K := 13 * max (2 * H) (Real.exp 4)
  have hK : 0 < K := mul_pos (by norm_num)
    ((Real.exp_pos 4).trans_le (le_max_right _ _))
  let k := (Real.cosh (3 * r * Real.sqrt K))⁻¹ ^ 2 *
    (k0 * d ^ 3 / (3 * r) ^ 3)
  refine ⟨k, xxL hr hd hk0, ?_⟩
  intro F O old T ht hT _ i q z hz mo hq iuo lZ s hs hsr
  let : CompactSpace (F.slice T).carrier :=
    isCompact_univ_iff.mp (F.aLV T (O.adn ht.1))
  have k8i : ¬ auT F T z :=
    jTS mo
      (wI.ecu (F.metric T) q (2 * r) lZ)
  have z9 := kS F O old T ht hT i z hz k8i
    (iuo.trans (le_max_left _ _))
  have kq := pIt P S F T hH oW hB
    (iwc S p compatible old ht)
    (old.amQ T ht.1 (O.adn ht.1)) q mo hq
  exact xxM (F.metric T) (F.connection T) q z hr hd hdr
    hs hsr hk0 hK lZ (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))
    (fun y hy => kq y (hy.trans_le (ENNReal.ofReal_le_ofReal ajU))) z9
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aKp
theorem jSU (hC : kD.{u}) :
    jSX.{u} := by
  intro M _ _ _ _ _ _ _ T hT F hpos aBT L
  obtain ⟨B, _, huniform⟩ :=
    xnS hC hT F hpos
  obtain ⟨s, hs, p, hp⟩ := aBT (max B (2 * max L 0)) 0 hT
  have hs0 : 0 < s := by simpa only [max_self] using hs.1
  have hsI : s ∈ Ico 0 T := ⟨hs0.le, hs.2⟩
  have kq := xnH hC hT F hpos s hsI p
  have hcont :=
    (hC.acO 3 M (F.metric s) (F.connection s)).atH.continuous
  obtain ⟨q, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set M).Nonempty) hcont.continuousOn
  have abo : max B (2 * max L 0) < (F.connection s).aF q :=
    hp.trans_le (kq.trans (hmax (mem_univ p)))
  have hB : B ≤ (F.connection s).aF q :=
    (le_max_left _ _).trans abo.le
  have hL : L ≤ (F.connection s).aF q / 2 := by
    have h := (le_max_right _ _).trans abo.le
    have hL0 := le_max_left L 0
    linarith only [h, hL0]
  have oC : ∀ x ∈ (univ : Set M), L ≤ (F.connection s).aF x := by
    intro x _
    exact hL.trans (huniform s hsI q hB (fun y => hmax (mem_univ y)) x)
  let P : cnA.{u} :=
    { acO := fun M _ _ _ => hC.acO 3 M
      azp := fun M _ _ _ => hC.azp 3 M
      ay4 := fun M _ _ _ => hC.ay4 3 M }
  refine ⟨s, hs0.le, hs.2, ?_⟩
  intro t ht x
  have hJ : Icc s t ⊆ Ico 0 T := by
    intro r hr
    exact ⟨hs0.le.trans hr.1, hr.2.trans_lt ht.2⟩
  exact je.pEE P F isCompact_univ isOpen_univ ht.1.le hJ
    oC t ⟨ht.1.le, le_rfl⟩ x (mem_univ x)
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xLA {c K h H r R : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hh : 0 < h) (hr : 0 < r)
    (hfloor : c / (2 * h ^ 2) ≤ R) (aR9 : R ≤ 4 * H)
    (aed : H * r ^ 2 ≤ K) : r ≤ (1 + 8 * K / c) * h := by
  have mD : c ≤ 8 * H * h ^ 2 := by
    have hb := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2)
      (sq_pos_of_pos hh))).mp (hfloor.trans aR9)
    nlinarith only [hb]
  have hcr : c * r ^ 2 ≤ 8 * K * h ^ 2 := by
    calc
      _ ≤ (8 * H * h ^ 2) * r ^ 2 :=
        mul_le_mul_of_nonneg_right mD (sq_nonneg r)
      _ = (H * r ^ 2) * (8 * h ^ 2) := by ring
      _ ≤ K * (8 * h ^ 2) :=
        mul_le_mul_of_nonneg_right aed (by positivity)
      _ = _ := by ring
  have hr2 : r ^ 2 ≤ (8 * K / c) * h ^ 2 := by
    apply (mul_le_mul_iff_left₀ hc).mp
    calc
      r ^ 2 * c = c * r ^ 2 := mul_comm _ _
      _ ≤ 8 * K * h ^ 2 := hcr
      _ = ((8 * K / c) * h ^ 2) * c := by field_simp
  have hratio : 0 < 8 * K / c := by positivity
  have aek : 8 * K / c ≤ (1 + 8 * K / c) ^ 2 := by
    nlinarith [sq_nonneg (8 * K / c)]
  have hfinal : r ^ 2 ≤ ((1 + 8 * K / c) * h) ^ 2 := by
    rw [mul_pow]
    exact hr2.trans (mul_le_mul_of_nonneg_right aek (sq_nonneg h))
  nlinarith [mul_pos (show 0 < 1 + 8 * K / c by linarith) hh]
theorem pMz (g0 : k5)
    {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∃ A k : ℝ, g0.s9.radius + 5 < A ∧ 0 < k ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ (O : adG F) (t : ℝ) (hT : t ∈ F.lG)
        (_hn : Nonempty (F.slice t).carrier) (i : Fin (F.event t hT).w6)
        (eta theta : ℝ),
        0 < eta → eta ≤ 1 / 2 → 0 < theta → t < O.H →
        bJn F O t hT i A eta theta →
      ∀ (H r : ℝ), 0 < r → H * r ^ 2 ≤ K →
      ∀ z ∈ ((F.event t hT).caps i).carrier,
        c / (2 * (F.parameters.h t) ^ 2) ≤ (F.connection t).aF z →
        (F.connection t).aF z ≤ 4 * H →
      ∀ q : (F.slice t).carrier,
        (F.metric t).edist z q ≤ ENNReal.ofReal (2 * r) →
        ∀ s : ℝ, 0 < s → s ≤ r →
          ENNReal.ofReal (k * s ^ 3) ≤
            m7 (F.metric t) ((F.metric t).ball q s) := by
  let aZH := 1 + 8 * K / c
  let aNg := g0.s9.radius + 5
  let bhH := aNg + 2 * aZH + 1
  let A := 2 * bhH + aZH + 1
  have hmax : 0 < aZH := by dsimp only [aZH]; positivity
  have hcap : 0 < aNg := by
    dsimp only [aNg]
    linarith [g0.s9.radius_pos]
  have htip : 0 < bhH := by dsimp only [bhH]; positivity
  have hA : 2 * bhH + aZH ≤ A := by dsimp only [A]; linarith
  have aZD : aNg < A := by dsimp only [A, bhH]; linarith
  obtain ⟨k, hk, hdensity⟩ := xLB g0 htip hmax
  refine ⟨A, k, aZD, hk, ?_⟩
  intro F z5 O t hT hn i eta theta jh a5R lX htH aSc
    H r hr aed z hz hfloor aR9 q hdist s hs hsr
  let h := F.parameters.h t
  have hh : 0 < h :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have ck0 : r ≤ aZH * h := xLA hc hK hh hr hfloor aR9 aed
  let g := F.metric t
  let tip := ((F.event t hT).caps i).tip
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : (F.slice t).carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have o9 : g.edist tip z ≤ ENNReal.ofReal (aNg * h) := by
    have ho := ((F.event t hT).caps i).bTI hz
    change (F.metric t).edist ((F.event t hT).caps i).tip z ≤
      ENNReal.ofReal (F.parameters.h t * (F.n5.s9.radius + 5))
      at ho
    have aao : F.n5.s9.radius + 5 = aNg :=
      congrArg (fun g0 : k5 => g0.s9.radius + 5) z5
    rw [aao] at ho
    simpa only [g, tip, h, mul_comm] using ho
  have iJ : q ∈ g.ball tip (bhH * h) := by
    change g.edist tip q < ENNReal.ofReal (bhH * h)
    have hstrict : aNg * h + 2 * r < bhH * h := by
      dsimp only [bhH]
      nlinarith only [ck0, hh]
    calc
      _ ≤ g.edist tip z + g.edist z q := Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal (aNg * h) + ENNReal.ofReal (2 * r) :=
        add_le_add o9 hdist
      _ = ENNReal.ofReal (aNg * h + 2 * r) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (mul_pos htip hh)).mpr hstrict
  exact hdensity F z5 O t hT hn i A eta theta hA jh a5R lX htH
    aSc q iJ s hs (hsr.trans ck0)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xID
    (P : aBn.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {nO cutoff rho : ℝ} (akr : nO ≤ p.r (Fin.last p.i)) (jD : 0 < rho)
    (params : dqM S p rho)
    (aix : cutoff ≤ bwj p.setup.epsilon params.c (rho / 2))
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O)
    {T r : ℝ} {hT : 0 < T} {hTF : T ∈ F.vO} {x : (F.slice T).carrier}
    (H : cJ5 T hT hTF x r) (hTH : T ≤ O.H)
    (safe : fYb H rho params.bXV params.cvc)
    (caps : cCv p O inputs.old params.A params.eta params.theta) :
    ∀ t ∈ Ico (wO (p.i - 1)) T, t ∈ F.lG →
      ∃ K : Set H.e9.history.generalized.point, Qd K ∧
        (∀ v ∈ dFe H.e9.geometry.toacL T
          (wO (p.i - 1))
          ((H.e9.geometry.ag2 T).identification H.center).val
          (aPZ p), v.1 = t → v ∈ K) ∧
        ∃ N : Set H.e9.history.generalized.point, Qd N ∧
          ∃ delta : ℝ, 0 < delta ∧
            ∀ v ∈ dFe H.e9.geometry.toacL T
              (wO (p.i - 1))
              ((H.e9.geometry.ag2 T).identification H.center).val
              (aPZ p), v.1 ∈ Icc t (t + delta) → v ∈ N := by
  classical
  have aR9 : T ≤ wO (p.i + 1) := hTH.trans inputs.b62.2
  have ko : Icc 0 T ⊆ H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    exact fun _ hs => hs
  have z5 : F.n5 = S.n5 := by
    rw [inputs.old.alW, hp.ayk, S.brb]
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq : HEq (O.aUS inputs.old.alW).anT
      S.apM.agW.flow :=
    (b2q O inputs.old.alW).trans bjw
  have lX : 0 < params.theta := by linarith [params.fYa]
  have adr : F.n5.s9.radius + 5 < params.A / 2 := by
    rw [z5]
    exact params.gIf
  have scales := inputs.old.eTx inputs.b62.2 akr
    inputs.scales inputs.overlap
  intro t ht b2s
  have ht0 : 0 ≤ t := F.ao7 (F.aiI b2s)
  have htime : t ∈ H.e9.history.generalized.interval := ko ⟨ht0, ht.2.le⟩
  have cnO : t ∈ abg O := ⟨ht0, ht.2.trans_le hTH⟩
  have hn : Nonempty (F.slice t).carrier :=
    (F.fkU T hT hTF ⟨x⟩).cm9 t ⟨ht0, ht.2.le⟩
  let : CompactSpace (F.slice t).carrier :=
    isCompact_univ_iff.mp (F.aLV t (F.aiI b2s))
  have hh : 0 < F.parameters.h t := F.parameters.h_pos t ht0
  have bCO : 9 * rho⁻¹ ^ 2 < params.c / (2 * (F.parameters.h t) ^ 2) := by
    have hdelta : F.parameters.delta t ≤
        bwj F.parameters.epsilon params.c (rho / 2) := by
      rw [inputs.old.aaX]
      exact (scales.bcC t ⟨cnO, ht.1⟩).trans aix
    have hfloor := ixg F ht0 params.c_pos (half_pos jD) hdelta
    have hratio : 4 * (rho / 2)⁻¹ ^ 2 = 16 * rho⁻¹ ^ 2 := by
      field_simp [jD.ne']
      ring
    rw [hratio] at hfloor
    nlinarith [sq_pos_of_pos (inv_pos.mpr jD)]
  have ixh (i : Fin (F.event t b2s).w6) :
      ∃ Q : cvd H.e9.geometry (F.slice t) (F.metric t)
        ((F.event t b2s).caps i).tip t T params.A (F.parameters.h t)
        params.c params.mu params.theta,
          Nonempty (ddF H.e9.history Q) := by
    apply pLT H.e9.history H.e9.geometry
      P.m13 (O.aUS inputs.old.alW) b2s i ht.2 hTH
      lX ko
    · intro J U e initial comparison hzero s hs hst y hy v
      exact params.jUH F z5 _ oq t J U e initial.chart comparison
        hzero s hs hst y hy v
    · intro J U e initial comparison s hs hst y hy
      exact params.gIg F z5 _ oq t b2s hn i J U e initial comparison
        hh s hs hst y hy
    · exact caps t b2s cnO ht.1 i
  choose Q hQ using ixh
  let origin := fun i => Classical.choice (hQ i)
  let Z := dFe H.e9.geometry.toacL T
    (wO (p.i - 1))
    ((H.e9.geometry.ag2 T).identification H.center).val (aPZ p)
  have kO : ∀ v ∈ Z, ∀ i, v ∉ (Q i).gIj := by
    rintro v ⟨tau, kB, hbound, y, path, afT, b, hb, rfl⟩ i ⟨w, hi, aBW, heq⟩
    have aed := ixd P p H inputs.amQ aR9
      path hbound afT
    have hscalar := safe.iw8 P.m12 jD params.ixi path aed
    exact (Q i).l0s P.m12 params.cJD params.A_pos hh
      params.c_pos params.theta_one (exv p).le params.cvc
      params.fYg params.fYh bCO path hscalar aed hb
      w hi aBW heq.symm
  have ahL : ∀ y : (H.e9.history.generalized.slice t).carrier,
      (⟨t, y⟩ : H.e9.history.generalized.point) ∈ Z →
        H.e9.history.history.forward t htime y ∈
          fYi F t b2s (params.A / 2) := by
    intro y hy hbad
    obtain ⟨i, hi⟩ := mem_iUnion.mp hbad
    obtain ⟨tau, kB, hbound, z, path, afT, b, hb, heq⟩ := hy
    have aed := ixd P p H inputs.amQ aR9
      path hbound afT
    have hscalar := safe.iw8 P.m12 jD params.ixi path aed
    have lB : T - b = t := by
      have abf := path.ay6 b hb
      change (path.curve b).1 = T - b at abf
      exact abf.symm.trans (congrArg Sigma.fst heq)
    have hbpos : 0 < b := by linarith [ht.2]
    have hi' : H.e9.history.history.forward t htime y ∈
        (F.metric t).ball ((F.event t b2s).caps i).tip
          (params.A * F.parameters.h t / 2) := by
      have hrad : params.A / 2 * F.parameters.h t = params.A * F.parameters.h t / 2 := by
        ring
      simpa only [hrad] using hi
    exact (origin i).pLU H.e9.history (Q i) P.m12
      params.cJD params.A_pos hh params.c_pos params.theta_one
      (exv p).le params.cvc params.fYg
      params.fYh bCO path hscalar aed ⟨hbpos, hb.2⟩ lB htime y hi' heq
  obtain ⟨hK, l7⟩ := jUI F t b2s adr
  obtain ⟨hcompact, w7⟩ := l0t H.e9.history htime hK l7
  refine ⟨_, hcompact, ?_, ?_⟩
  · rintro ⟨s, y⟩ hv lB
    change s = t at lB
    subst s
    exact w7 y (ahL y hv)
  · exact l0u H.e9.history H.e9.geometry
      b2s ht.2 ko adr Q origin kO ahL
theorem xIA
    (P : aBn.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {nO cutoff rho : ℝ} (akr : nO ≤ p.r (Fin.last p.i)) (jD : 0 < rho)
    (params : dqM S p rho)
    (aix : cutoff ≤ bwj p.setup.epsilon params.c (rho / 2))
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O)
    {T r : ℝ} {hT : 0 < T} {hTF : T ∈ F.vO} {x : (F.slice T).carrier}
    (H : cJ5 T hT hTF x r)
    (hnew : wO p.i ≤ T) (hTH : T ≤ O.H)
    (safe : fYb H rho params.bXV params.cvc)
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
  apply l0v H.e9.history H.e9.geometry
    hstart aj4 ko (l0w p aR9)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (exv p).le)
  · intro tau _htau hbound y path afT
    exact pLO P p H inputs.amQ aR9 path hbound afT
  · exact xID P S p hp akr jD params aix inputs H hTH safe caps
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem xLp
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p) :
    ∃ A alpha B : ℝ, 1 ≤ A ∧ 0 < alpha ∧ alpha < 1 / 2 ∧ 1 ≤ B ∧
      ∀ (nO cutoff : ℝ), 0 < nO →
      ∀ (F : kW.{u}) (O : adG F),
        wI.a4C p nO cutoff F O →
        ∀ (b T : ℝ), b < T → T - b ≤ nO ^ 2 / (32 * A) →
          Icc b T ⊆ abg O →
          ∀ (U : TopologicalSpace.Opens (F.slice T).carrier),
            Qd (U : Set (F.slice T).carrier) →
            IsConnected (U : Set (F.slice T).carrier) →
            ∀ (e : rJ F (F.slice T) T 1 (Icc (b - T) 0) U)
              (G : bY 3 U (Icc b T)),
              (∀ s (hs : s ∈ Icc (b - T) 0) (y : U) (v w : Ql (𝓡 3) y),
                (F.metric (T + s / 1)).inner (e.forward s hs y.val)
                  (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
                  (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) =
                    (G.metric (T + s / 1)).inner y v w) →
              (∀ s (hs : s ∈ Icc (b - T) 0) (y : U),
                (G.connection (T + s / 1)).aF y =
                  (F.connection (T + s / 1)).aF (e.forward s hs y.val)) →
              (∀ t ∈ Icc b T, ∀ y : U, ∀ v w : Ql (𝓡 3) y,
                0 ≤ (G.connection t).jW y v w v w) →
              ∀ x : U, ∃ (v : ℝ) (q : U),
                v ∈ Icc (alpha * (T - b)) ((T - b) / 2) ∧
                (∀ z ∈ closure ((G.metric b).ball q (Real.sqrt (alpha * (T - b)) / (4 * A))),
                  (G.connection b).aF z ≤ 4 * B / (T - b)) ∧
                (∀ z ∈ closure ((G.metric b).ball q (Real.sqrt (alpha * (T - b)) / (4 * A))),
                  ∀ s ∈ Icc b (b + v), (G.connection s).aF z ≤ 8 * B / (T - b)) ∧
                (∀ y ∈ (G.metric (b + v / 2)).ball q
                    ((Real.sqrt (alpha * (T - b)) / (4 * A)) / 2),
                  aat G T x y (T - b - v / 2) ≤ 2) ∧
                3 * (T - b) / 4 ≤ T - b - v / 2 ∧ T - b - v / 2 < T - b := by
  obtain ⟨A, hA, _hCA, aVy⟩ := xJP P S p compatible
  let C := S.setup.C
  have hC : 1 ≤ C := S.setup.eca
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have agt : 0 < A := zero_lt_one.trans_le hA
  let c := 1 / (64 * A * C)
  let alpha := Real.exp (-5 / c) / 2
  let B := max 1 (C * c / alpha)
  have hc : 0 < c := by dsimp only [c]; positivity
  have aal : 0 < alpha := by dsimp only [alpha]; positivity
  have l1n : alpha < 1 / 2 := by
    have hexp : Real.exp (-5 / c) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hc)
    dsimp only [alpha]
    linarith only [hexp]
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨A, alpha, B, hA, aal, l1n, hB, ?_⟩
  intro nO cutoff aqL F O inputs b T hbT aRM auN U hcompact hconnected
    e G metric scalar hsec x
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hconnected
  let d := T - b
  let sigma := d / 2
  let a := alpha * d
  let eta := a / 2
  have hd : 0 < d := sub_pos.mpr hbT
  have oO : 0 < sigma := half_pos hd
  have ha : 0 < a := mul_pos aal hd
  have jh : 0 < eta := half_pos ha
  have c2P : eta < a := half_lt_self ha
  have hae : a = sigma * Real.exp (-5 / c) := by dsimp only [a, alpha, sigma]; ring
  have aKe : ∀ s ∈ Icc b T, ∀ y : U, 0 ≤ (G.connection s).aF y :=
    fun s hs y => M04.ffU (G.connection s) y (hsec s hs y)
  obtain ⟨hL, path, hstart, hmin, afT, v, hv, fnF, _hvBound, _hred⟩ :=
    je.l1o P.ordinary hbT hc oO le_rfl hae jh c2P G aKe x
  let q := path.curve (d - v)
  have alA : 0 < v := ha.trans_le hv.1
  have hvd : v ≤ d / 2 := hv.2
  have cbM : v ≤ nO ^ 2 / (64 * A) := by
    have kF := div_le_div_of_nonneg_right aRM (by norm_num : (0 : ℝ) ≤ 2)
    have hid : nO ^ 2 / (32 * A) / 2 = nO ^ 2 / (64 * A) := by ring
    rw [hid] at kF
    exact hvd.trans kF
  let L := max (nO⁻¹ ^ 2) (C * c / v)
  obtain ⟨alq, aed⟩ := je.l1p agt hCpos aqL alA
    (show c ≤ 1 / (64 * A * C) from le_rfl) cbM
  have ddh : d ≤ nO ^ 2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 32 * A)).mp aRM
    have hcoeff : 1 ≤ 32 * A := by linarith only [hA]
    exact (by nlinarith only [hcoeff, hd] : d ≤ d * (32 * A)).trans hmul
  have jg : nO⁻¹ ^ 2 ≤ 1 / d := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le hd ddh
  have hquot : C * c / v ≤ B / d := by
    calc
      C * c / v ≤ C * c / a := div_le_div_of_nonneg_left (by positivity) ha hv.1
      _ = (C * c / alpha) / d := by dsimp only [a]; ring
      _ ≤ B / d := div_le_div_of_nonneg_right (le_max_right _ _) hd.le
  have dFi : L ≤ B / d := max_le
    (jg.trans (div_le_div_of_nonneg_right hB hd.le)) hquot
  have hbv : b + v ∈ Icc b T := ⟨by linarith only [alA],
    by dsimp only [d] at hvd; linarith only [hvd, hbT]⟩
  have yP := je.l1q (rho := nO) hC alA
    (aKe _ hbv q) fnF
  have aBW : Icc b (b + v) ⊆ Icc b T := Icc_subset_Icc le_rfl hbv.2
  let PS : cnA.{u} := {
    acO := fun M _ _ _ => P.m04.acO 3 M
    azp := fun M _ _ _ => P.m04.azp 3 M
    ay4 := fun M _ _ _ => P.m04.ay4 3 M }
  have tW (s : ℝ) (hs : s ∈ Icc b (b + v)) (z : U)
      (hz : L < (G.connection s).aF z) :
      bhI (G.metric s) (G.connection s) z A := by
    have hp : s - T ∈ Icc (b - T) 0 := by
      have hsI := aBW hs
      constructor <;> linarith only [hsI.1, hsI.2]
    have lB : T + (s - T) / 1 = s := by simp
    have hJ : Icc (T + (s - T) / 1) (b + v) ⊆ Icc b T := by
      rw [lB]
      exact Icc_subset_Icc hs.1 hbv.2
    have h := aVy nO cutoff F O inputs (F.slice T) T 1 (Icc (b - T) 0) (Icc b T)
      U hcompact hconnected e (s - T) hp (by simpa only [lB] using auN (aBW hs))
      G (b + v) L (by simpa only [lB] using hs.2) hJ
      (metric (s - T) hp) (scalar (s - T) hp)
      ((congrArg (fun t => ∀ y : U, 0 ≤ (G.connection t).aF y)
        lB).mpr (aKe s (aBW hs)))
      q z yP.2 (le_max_left _ _)
      ((congrArg (fun t => L < (G.connection t).aF z) lB).mpr hz)
    exact (congrArg (fun t => bhI
      (G.metric t) (G.connection t) z A) lB).mp h
  have bMD := je.l1r PS G q hbv.1 aBW
    agt.le alq yP.1
    (fun s hs hz => (tW s (Ioo_subset_Icc_self hs) q hz).2.2)
    (by simpa only [add_sub_cancel_left] using
      aed.trans (by norm_num : (1 : ℝ) / 64 ≤ 1 / 4))
  have a2H := je.l1s hA (le_rfl (a := (1 : ℝ)))
    alq ha hv.1 aed
  have dqO := je.l1t (G.metric b)
    (G.connection b) agt alq q a2H.2
    (by linarith only [bMD b ⟨le_rfl, hbv.1⟩, alq])
    (fun z hz => (tW b ⟨le_rfl, hbv.1⟩ z (by linarith only [hz, alq])).2.1)
  have dqP := je.l1u PS G q alA.le aBW agt.le
    alq dqO (fun z _hz s hs hz =>
      (tW s (Ioo_subset_Icc_self hs) z (by linarith only [hz, alq])).2.2) aed
  have dqQ : T - d = b := by dsimp only [d]; ring
  have ko : Icc (T - d) T ⊆ Icc b T := by rw [dqQ]
  have cb4 := je.l1v P.m04 hd jh
    (c2P.trans_le hv.1) hvd hA (le_rfl (a := (1 : ℝ))) alq ha hv.1
    ko hL x path hstart hmin afT aKe
    (by simpa only [dqQ] using fun s hs => hsec s (aBW hs))
    (by simpa only [dqQ] using fun z hz s hs => (dqP z hz s hs).le) aed
  refine ⟨v, q, hv, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ closure ((G.metric b).ball q (Real.sqrt a / (4 * A * 1))) := by
      simpa only [mul_one] using hz
    calc
      (G.connection b).aF z ≤ 4 * L := dqO z hz'
      _ ≤ 4 * (B / d) := mul_le_mul_of_nonneg_left dFi (by norm_num)
      _ = 4 * B / (T - b) := by dsimp only [d]; ring
  · intro z hz s hs
    have hz' : z ∈ closure ((G.metric b).ball q (Real.sqrt a / (4 * A * 1))) := by
      simpa only [mul_one] using hz
    calc
      (G.connection s).aF z ≤ 8 * L := (dqP z hz' s hs).le
      _ ≤ 8 * (B / d) := mul_le_mul_of_nonneg_left dFi (by norm_num)
      _ = 8 * B / (T - b) := by dsimp only [d]; ring
  · simpa only [dqQ, mul_one] using cb4
  · change 3 * d / 4 ≤ d - v / 2
    linarith only [hvd]
  · change d - v / 2 < d
    linarith only [alA]
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xpK
    {ι : Type*}
    {M : ℕ → Type u} [∀ k, Qa (M k)] [∀ k, Qf E (M k)]
    [∀ k, Qh (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
    [∀ k, MeasurableSpace (M k)] [∀ k, BorelSpace (M k)]
    {X : Type v} [Qa X] [Qf E X]
    [Qh (𝓡 3) ∞ X] [T2Space X] [T3Space X]
    (g : ∀ k, RiemannianMetric 3 (M k)) (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
    (h : RiemannianMetric 3 X) (D : aO h)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (bjv : (⋃ k, U k) = univ) (hcompact : ∀ j, Qd (closure (U j)))
    (p : X) (hp : ∀ j, p ∈ U j)
    (phi : ∀ k, Qo (𝓡 3) (𝓡 3) X (M k) ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ι → Qo (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i j K, Qd K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ j ((ac3 (g k) (Q k) (hQ k)).c7
        (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ j (h.c7 (c i).symm)) atTop K)
    (x : X)
    (ahJ : ∀ R : ℝ, 0 < R → ∃ j, ∀ᶠ k in atTop,
      (ac3 (g k) (Q k) (hQ k)).ball (phi k x) R ⊆ phi k '' U j)
    {epsilon C H J : ℝ} (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2)
    (hC : 0 < C) (hH : 0 < H) :
    ∀ᶠ k in atTop, ∀ N : nJ (g k), N.epsilon = epsilon →
      N.aan ≤ C → phi k x ∈ N.core →
      H ≤ (asA (g k) N.connection (Q k) (hQ k)).aF
        (phi k x) →
      (asA (g k) N.connection (Q k) (hQ k)).aF
        (phi k x) ≤ J →
      ∃ W : d9 h,
        W.epsilon = 2 * epsilon ∧ W.connection = D ∧
        W.center = (phi k).symm N.j9.center ∧
        D.aF x ≤ (4 * max 1 C) * D.aF W.center ∧
        W.cO = (phi k).symm ∘ N.j9.cO := by
  classical
  have hR : 0 < C * H ^ (-1 / 2 : ℝ) := mul_pos hC (Real.rpow_pos_of_pos hH _)
  obtain ⟨j, hj⟩ := ahJ (C * H ^ (-1 / 2 : ℝ)) hR
  obtain ⟨s, hsne, index, K, hK, aWm, eHc⟩ :=
    iu8 c (hcompact j)
      ⟨p, subset_closure (hp j)⟩ (fun y _ => aJM y)
  obtain ⟨z, hzs⟩ := hsne
  let : Nonempty s := ⟨⟨z, hzs⟩⟩
  have dqt (i : s) : ∀ᶠ k in atTop,
      K i ⊆ ((phi k).symm.trans (c (index i))).target :=
    (gHk U hU hmono bjv phi hsource
      (c (index i)) (hK i) (aWm i)).2
  have lWi (i : s) (m : ℕ) : TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((ac3 (g k) (Q k) (hQ k)).c7
        ((phi k).symm.trans (c (index i))).symm))
      (iteratedFDeriv ℝ m (h.c7 (c (index i)).symm)) atTop (K i) :=
    nQ (index i) m (K i) (hK i) (aWm i)
  have hcap := xpL g Q hQ h D
    (fun k => (phi k).symm) (fun i : s => c (index i)) K hK aWm dqt lWi
      hepsilon cQ hC hH (J := J)
  obtain ⟨jx, hjx⟩ := (isCompact_singleton (x := x)).elim_directed_cover U hU
    (by rw [bjv]; exact subset_univ _) hmono.directed_le
  filter_upwards [hcap, hj, eventually_ge_atTop j, eventually_ge_atTop jx]
    with k b5e ddt hjk fW7 N hN hNC hx hlo hhi
  have hUj : U j ⊆ (phi k).source := by
    rw [hsource k]
    exact hmono hjk
  have bJy := pFI N (hQ k) hNC hH hx hlo
  have xpM : N.carrier ⊆ phi k '' U j := bJy.trans ddt
  obtain ⟨gHn, iu9, _⟩ := lWa
    (phi k) hUj (hcompact j) xpM
  have dqw (y : M k) (hy : y ∈ N.carrier) :
      ∃ i : s, (phi k).symm y ∈ (c (index i)).source ∧
        c (index i) ((phi k).symm y) ∈ K i :=
    eHc _ (subset_closure (iu9 (mem_image_of_mem (phi k).symm hy)))
  obtain ⟨W, dET, bkS, dEU, dB2, _, fW8⟩ :=
    b5e N hN hNC (phi k x) hx hlo hhi gHn dqw
  have ax7 : x ∈ (phi k).source := by
    rw [hsource k]
    exact hmono fW7 (hjx (mem_singleton x))
  have hleft : (phi k).symm (phi k x) = x := (phi k).left_inv ax7
  rw [hleft] at dB2
  exact ⟨W, dET, dEU, bkS, dB2, fW8⟩
theorem pFq
    {ι : Type*}
    {M : ℕ → Type u} [∀ k, Qa (M k)] [∀ k, Qf E (M k)]
    [∀ k, Qh (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
    [∀ k, MeasurableSpace (M k)] [∀ k, BorelSpace (M k)]
    {X : Type v} [Qa X] [Qf E X]
    [Qh (𝓡 3) ∞ X] [T2Space X] [T3Space X]
    (g : ∀ k, RiemannianMetric 3 (M k)) (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
    (h : RiemannianMetric 3 X) (D : aO h)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (bjv : (⋃ k, U k) = univ) (hcompact : ∀ j, Qd (closure (U j)))
    (p : X) (hp : ∀ j, p ∈ U j)
    (phi : ∀ k, Qo (𝓡 3) (𝓡 3) X (M k) ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ι → Qo (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i j K, Qd K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ j ((ac3 (g k) (Q k) (hQ k)).c7
        (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ j (h.c7 (c i).symm)) atTop K)
    (x : X) (bIW : 0 < D.aF x)
    (ahJ : ∀ R : ℝ, 0 < R → ∃ j, ∀ᶠ k in atTop,
      (ac3 (g k) (Q k) (hQ k)).ball (phi k x) R ⊆ phi k '' U j)
    {epsilon C : ℝ} (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2)
    (hC : 0 < C) :
    ∀ᶠ k in atTop, ∀ N : nJ (g k), N.epsilon = epsilon →
      N.aan ≤ C → phi k x ∈ N.core →
      ∃ W : d9 h,
        W.epsilon = 2 * epsilon ∧ W.connection = D ∧
        W.center = (phi k).symm N.j9.center ∧
        D.aF x ≤ (4 * max 1 C) * D.aF W.center ∧
        W.cO = (phi k).symm ∘ N.j9.cO := by
  have hcap := xpK
    g Q hQ h D U hU hmono bjv hcompact p hp phi hsource c aJM nQ x ahJ
      hepsilon cQ hC (half_pos bIW) (J := D.aF x + 1)
  have jh : 0 < min (D.aF x / 2) 1 :=
    lt_min (half_pos bIW) zero_lt_one
  have hscalar := gHl
    (fun k => ac3 (g k) (Q k) (hQ k)) h D
    U hU hmono bjv phi hsource c aJM nQ x jh
  filter_upwards [hcap, hscalar] with k b5e b2h N hN hNC hx
  have zL := abs_lt.mp (b2h
    (asA (g k) N.connection (Q k) (hQ k)))
  have kF := min_le_left (D.aF x / 2) (1 : ℝ)
  have hone := min_le_right (D.aF x / 2) (1 : ℝ)
  exact b5e N hN hNC hx (by linarith [zL.1]) (by linarith [zL.2])
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.amG
variable {g₀ g₁ : k5} {K₀ K₁ : agd}
  {P₀ P₁ : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
  (E : amG g₀ K₀ P₀ slice metric T)
  (hg : g₀ = g₁) (hK : K₀ = K₁) (hP : P₀ = P₁)
def fk2 : amG g₁ K₁ P₁ slice metric T where
  kQ := E.kQ
  ayz := E.ayz
  ag9 := E.ag9
  pnk_close := by subst P₁; exact E.pnk_close
  aiO := E.aiO
  abr := E.abr
  clU := E.clU
  bhk := E.bhk
  aBF := E.aBF
  aBF_eq := E.aBF_eq
  aBF_open := E.aBF_open
  terminal := E.terminal
  aaA := E.aaA
  ani := E.ani
  aZZ := E.aZZ
  cm7 := E.cm7
  acu := E.acu
  bq8 := E.bq8
  bjp := E.bjp
  eTa := by subst P₁; exact E.eTa
  at5 := E.at5
  eaR := E.eaR
  abT := E.abT
  bTJ := E.bTJ
  w6 := E.w6
  caps := by subst g₁; subst P₁; exact E.caps
  dTJ := by subst g₁; subst P₁; exact E.dTJ
  b13 := by subst g₁; subst P₁; exact E.b13
  bTK := by subst g₁; subst P₁; exact E.bTK
  vP i := {
    b9 := (E.vP i).b9
    time := (E.vP i).time
    bcC := by subst K₁; exact (E.vP i).bcC
    fgy := by subst K₁; exact (E.vP i).fgy
    amQ := (E.vP i).amQ }
  dD0 := by subst K₁; exact E.dD0
  eTb := by subst K₁; exact E.eTb
  bTL := by subst K₁; subst P₁; exact E.bTL
  chg := by subst K₁; subst P₁; exact E.chg
  bm0 := by subst K₁; exact E.bm0
  cJp := by
    subst g₁; subst K₁; subst P₁; exact E.cJp
  cSM := by subst K₁; exact E.cSM
  dD1 := by subst K₁; exact E.dD1
  ah7 := by subst g₁; subst K₁; exact E.ah7
  atJ := by subst g₁; subst K₁; exact E.atJ
  bJh := by subst g₁; subst K₁; exact E.bJh
  cJq := by subst g₁; subst K₁; exact E.cJq
  chj := by subst g₁; subst K₁; exact E.chj
  cSN := by subst g₁; subst K₁; subst P₁; exact E.cSN
  b6F := by subst g₁; subst K₁; subst P₁; exact E.b6F
  cJr := by subst g₁; subst K₁; exact E.cJr
  aRp := E.aRp
  bF7 := E.bF7
  cm8 := by subst P₁; exact E.cm8
  b14 := by subst P₁; exact E.b14
@[simp] theorem ae7X :
    (E.fk2 hg hK hP).kQ = E.kQ := by
  subst g₁
  subst K₁
  subst P₁
  rfl
@[simp] theorem ae7Y :
    (E.fk2 hg hK hP).terminal = E.terminal := by
  subst g₁
  subst K₁
  subst P₁
  rfl
@[simp] theorem ae7Z :
    (E.fk2 hg hK hP).w6 = E.w6 := by
  subst g₁
  subst K₁
  subst P₁
  rfl
@[simp] theorem ae70 :
    (E.fk2 hg hK hP).aRp = E.aRp := by
  subst g₁
  subst K₁
  subst P₁
  rfl
@[simp] theorem ae71 :
    (E.fk2 hg hK hP).at5 = E.at5 := by
  subst g₁
  subst K₁
  subst P₁
  rfl
@[simp] theorem ae72 (i : Fin E.w6) :
    ((E.fk2 hg hK hP).vP i).b9 = (E.vP i).b9 := rfl
theorem wC0 (hE : Nonempty (chc E)) :
    Nonempty (chc (E.fk2 hg hK hP)) := by
  subst g₁
  subst K₁
  subst P₁
  exact hE
end PoincareMT.amG
namespace PoincareMT.aTG
variable {P₀ P₁ : aEX}
  {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
  (E : aTG P₀ slice metric T) (hP : P₀ = P₁)
def ipU : aTG P₁ slice metric T where
  kQ := E.kQ
  ayz := E.ayz
  ag9 := E.ag9
  dTK := E.dTK
  aiO := E.aiO
  abr := E.abr
  clU := E.clU
  bhk := E.bhk
  bJi := E.bJi
  dcG := E.dcG
  aRp := E.aRp
  bF7 := E.bF7
  cm8 := by subst P₁; exact E.cm8
  b14 := by subst P₁; exact E.b14
@[simp] theorem ae73 :
    (E.ipU hP).kQ = E.kQ := by
  subst P₁
  rfl
@[simp] theorem ae74 :
    (E.ipU hP).aRp = E.aRp := by
  subst P₁
  rfl
@[simp] theorem ae75 :
    (E.ipU hP).bJi = E.bJi := by
  subst P₁
  rfl
theorem wDt
    (hE : cSL E) :
    cSL (E.ipU hP) := by
  subst P₁
  exact hE
end PoincareMT.aTG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.M51
open auj
theorem bq9.wDW
    {S : afB.{u}}
    {N : aKm S} {C : a0R S N}
    {n : ℕ} {F : kW.{u}} (X₀ : bq9 S N C n F)
    (aiz : bfZ S) (P : btn.{u})
    (delta : ℝ → ℝ)
    (hdelta : ∀ t, 0 ≤ t → F.parameters.delta t = delta t)
    (bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F.parameters.r t = (schedule S N C).r j ∧
      F.parameters.kappa t = (schedule S N C).kappa j ∧
      F.parameters.h t = S.setup.selector.h (delta t * F.parameters.r t) (delta t))
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (schedule S N C).Delta j)
    (bound : ℕ)
    (hbound : ∀ X : bq9 S N C n F, ∀ A : Finset ℝ,
      (↑A : Set ℝ) ⊆ X.extension.extended.lG ∩
        abg X.observation → A.card ≤ bound) :
    ∃ Y : bq9 S N C n F,
      Y.observation.H = wO ((aFf S N C n).i + 1) := by
  classical
  have wEc (k : ℕ) :
      ∃ X : bq9 S N C n F,
        X.observation.H = wO ((aFf S N C n).i + 1) ∨
        ∃ A : Finset ℝ, A.card = k ∧
          (↑A : Set ℝ) ⊆ X.extension.extended.lG ∩
            abg X.observation := by
    induction k with
    | zero => exact ⟨X₀, Or.inr ⟨∅, rfl, by simp⟩⟩
    | succ k ih =>
        obtain ⟨X, gEz | ⟨A, hcard, gEA⟩⟩ := ih
        · exact ⟨X, Or.inl gEz⟩
        · by_cases gEz : X.observation.H = wO ((aFf S N C n).i + 1)
          · exact ⟨X, Or.inl gEz⟩
          · obtain ⟨Y, dcL, hnew, hold⟩ := X.advance aiz P
              hdelta bk3 j8 (lt_of_le_of_ne X.evY gEz)
            have dRI : X.observation.H ∉ A := by
              intro hmem
              exact lt_irrefl _ (gEA hmem).2.2
            refine ⟨Y, Or.inr ⟨insert X.observation.H A, ?_, ?_⟩⟩
            · simp only [Finset.card_insert_of_notMem dRI, hcard]
            · intro t ht
              rcases Finset.mem_insert.mp ht with ae7U | b4o
              · subst t
                exact ⟨hnew, X.observation.bMv.le, dcL⟩
              · have aR4 := gEA b4o
                exact ⟨hold aR4.1, aR4.2.1, aR4.2.2.trans dcL⟩
  obtain ⟨Y, gEz | ⟨A, hcard, gEA⟩⟩ := wEc (bound + 1)
  · exact ⟨Y, gEz⟩
  · have hle := hbound Y A gEA
    rw [hcard] at hle
    exact (Nat.not_succ_le_self bound hle).elim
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
variable {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T tau : ℝ} {x y : G.Point}
theorem p0b (j5 : aaM.{u} 3)
    (p : zH G T 0 tau x y) :
    IntervalIntegrable (fun s => k6.cbn p s +
      (1 / 2 : ℝ) * k6.aFz p s) volume 0 (Real.sqrt tau) := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hp : Qg (k6.cbn p) (nU 0 tau) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul
      (H.bdO.continuous.comp_continuousOn (k6.cug p))
  have hk : IntervalIntegrable (k6.aFz p) volume
      (Real.sqrt 0) (Real.sqrt tau) := k6.d9k p j5
  have h := (hp.intervalIntegrable_of_Icc (Real.sqrt_le_sqrt p.ad4.le)).add
    (hk.const_mul (1 / 2 : ℝ))
  simpa only [Real.sqrt_zero] using h
theorem ynQ (j5 : aaM.{u} 3)
    (e : cvp G) (p : zH G T 0 tau x y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.sqrt tau) (hab : a ≤ b)
    (hsrc : ∀ s ∈ Icc a b, p.curve (s ^ 2) ∈ e.source)
    (v : M08.axc (Qb ℝ (Fin 3)) a b)
    (hv : (v : ℝ → Qb ℝ (Fin 3)) =ᵐ[volume.restrict (Icc a b)]
      deriv (fun s => (e.lift (p.curve (s ^ 2))).2.val)) :
    dFL e (fun s => p.curve (s ^ 2)) v =
      ∫ s in a..b, k6.cbn p s + (1 / 2 : ℝ) * k6.aFz p s := by
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hsub : Icc a b ⊆ nU 0 tau := by
    simpa only [nU, Real.sqrt_zero] using Icc_subset_Icc ha hb
  have hp : Qg (k6.cbn p) (Icc a b) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul
      (H.bdO.continuous.comp_continuousOn ((k6.cug p).mono hsub))
  have aMk : IntervalIntegrable (k6.cbn p) volume a b :=
    hp.intervalIntegrable_of_Icc hab
  have hint := (p0b j5 p).mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (Real.sqrt_nonneg tau)]
    exact Icc_subset_Icc ha hb)
  have aOh : (∫ s in a..b, (1 / 2 : ℝ) *
      edv e.index e.lift e.center (p.curve (s ^ 2)) (v s) (v s)) =
      ∫ s in a..b, (k6.cbn p s +
        (1 / 2 : ℝ) * k6.aFz p s) - k6.cbn p s := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    have hmem : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ Ioo a b := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hv, hmem] with s hs hsI
    rw [hs, p0a e.index e.lift e.center p e.smooth
      e.right_inv ha hb hsI hsrc]
    ring
  unfold dFL
  rw [aOh, intervalIntegral.integral_sub hint aMk]
  change (_ - ∫ s in a..b, k6.cbn p s) +
    (∫ s in a..b, k6.cbn p s) = _
  exact sub_add_cancel _ _
theorem ynR (j5 : aaM.{u} 3)
    (p : zH G T 0 tau x y) {m : ℕ} (t : Fin (m + 1) → ℝ)
    (ht : Monotone t) (hzero : t 0 = 0) (hlast : t (Fin.last m) = Real.sqrt tau)
    (e : Fin m → cvp G)
    (hsrc : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) → p.curve (s ^ 2) ∈ (e i).source)
    (v : ∀ i : Fin m, M08.axc (Qb ℝ (Fin 3)) (t i.castSucc) (t i.succ))
    (hv : ∀ i, (v i : ℝ → Qb ℝ (Fin 3))
      =ᵐ[volume.restrict (Icc (t i.castSucc) (t i.succ))]
        deriv (fun s => ((e i).lift (p.curve (s ^ 2))).2.val)) :
    (∑ i, dFL (e i) (fun s => p.curve (s ^ 2)) (v i)) = ag5 G p := by
  have ha (i : Fin m) : 0 ≤ t i.castSucc := hzero ▸ ht (Fin.zero_le _)
  have hb (i : Fin m) : t i.succ ≤ Real.sqrt tau := hlast ▸ ht (Fin.le_last _)
  have hab (i : Fin m) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hint := p0b j5 p
  have aiE (i : Fin m) : IntervalIntegrable (fun s => k6.cbn p s +
      (1 / 2 : ℝ) * k6.aFz p s) volume (t i.castSucc) (t i.succ) :=
    hint.mono_set (by
      rw [uIcc_of_le (hab i), uIcc_of_le (Real.sqrt_nonneg tau)]
      exact Icc_subset_Icc (ha i) (hb i))
  calc
    _ = ∑ i : Fin m, ∫ s in t i.castSucc..t i.succ,
        k6.cbn p s + (1 / 2 : ℝ) * k6.aFz p s :=
      Finset.sum_congr rfl (fun i _ =>
        ynQ j5 (e i) p (ha i) (hb i) (hab i) (hsrc i) (v i) (hv i))
    _ = ∫ s in t 0..t (Fin.last m),
        k6.cbn p s + (1 / 2 : ℝ) * k6.aFz p s :=
      (M08.dd7 t _ aiE).2
    _ = _ := by
      rw [hzero, hlast]
      simpa only [Real.sqrt_zero] using (k6.lxN p).symm
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
structure cTO (gamma : ℝ → G.Point) (a b : ℝ) where
  count : ℕ
  node : Fin (count + 1) → ℝ
  monotone : Monotone node
  first : node 0 = a
  last : node (Fin.last count) = b
  gauge : Fin count → cvp G
  left : Fin count → ℝ
  right : Fin count → ℝ
  eWj : ∀ i, Icc (left i) (right i) ⊆ Icc a b
  bem : ∀ i, Icc (node i.castSucc) (node i.succ) ⊆ Icc (left i) (right i)
  near : ∀ i s, s ∈ Icc (node i.castSucc) (node i.succ) →
    Icc (left i) (right i) ∈ 𝓝[Icc a b] s
  source : ∀ i, MapsTo gamma (Icc (left i) (right i)) (gauge i).source
  velocity : ∀ i : Fin count,
    M08.axc (Qb ℝ (Fin 3)) (node i.castSucc) (node i.succ)
  primitive : ∀ i s, s ∈ Icc (node i.castSucc) (node i.succ) →
    ((gauge i).lift (gamma s)).2.val = ((gauge i).lift (gamma (node i.castSucc))).2.val +
      ∫ r in node i.castSucc..s, velocity i r
noncomputable def cTO.action {gamma : ℝ → G.Point} {a b : ℝ}
    (R : cTO gamma a b) : ℝ :=
  ∑ i, dFL (R.gauge i) gamma (R.velocity i)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.M11
export Poincare.l9.Realization (bTp)
end PoincareMT.Proofs.M11
namespace PoincareMT.Proofs.M11
export Poincare.l9.Realization (dCs)
end PoincareMT.Proofs.M11
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (bJE)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (ben)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (eWl)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (dd8)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (c3n)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (iBg)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
noncomputable def b67 (j : G.jN.index) {a b : ℝ}
    (theta : ℝ → (G.oZ.interval (G.jN.interval j)).Point)
    (alpha : ℝ → G.jN.wA j)
    (v : M08.axc (Qb ℝ (Fin 3)) a b) : ℝ :=
  (∫ s in a..b, (1 / 2 : ℝ) *
    ((G.jN.metric j).metric (theta s).val).inner (alpha s) (v s) (v s)) +
  ∫ s in a..b, 2 * s ^ 2 * afA G.wC
    ((G.jN.cylinder j).tol9 (theta s, alpha s))
theorem l99 (e : cvp G) {a b : ℝ}
    (gamma : ℝ → G.Point) (hsrc : MapsTo gamma (Icc a b) e.source) (hab : a ≤ b)
    (w : M08.axc (Qb ℝ (Fin 3)) a b) :
    b67 e.index (fun s => (e.lift (gamma s)).1)
      (fun s => (e.lift (gamma s)).2) w = dFL e gamma w := by
  unfold b67 dFL
  congr 1
  · apply intervalIntegral.integral_congr
    intro s _
    exact congrArg (fun z : ℝ => (1 / 2 : ℝ) * z)
      (jYI e.index e.lift e.center (gamma s) (w s) (w s)).symm
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab] at hs
    change 2 * s ^ 2 * afA G.wC
      ((G.jN.cylinder e.index).tol9 (e.lift (gamma s))) = _
    rw [e.right_inv (gamma s) (hsrc hs)]
set_option synthInstance.maxHeartbeats 800000 in
theorem pZ4 (j5 : aaM.{u} 3)
    (j : G.jN.index) (x0 : G.jN.wA j) {a b : ℝ} (hab : a ≤ b)
    (theta : ℝ → (G.oZ.interval (G.jN.interval j)).Point)
    (lX : Qg theta (Icc a b))
    {K : Set (G.jN.wA j)} (hK : Qd K)
    (alpha : ℕ → ℝ → G.jN.wA j) (gamma : ℝ → G.jN.wA j)
    (aal : ∀ k, Qg (alpha k) (Icc a b))
    (kN : Qg gamma (Icc a b))
    (jYM : ∀ k, MapsTo (alpha k) (Icc a b) K) (ccd : MapsTo gamma (Icc a b) K)
    (hlim : TendstoUniformlyOn alpha gamma atTop (Icc a b))
    (v : ℕ → M08.axc (Qb ℝ (Fin 3)) a b)
    (w : M08.axc (Qb ℝ (Fin 3)) a b) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun k => b67 j theta (alpha k) (v k)) atTop
      (𝓝 (b67 j theta gamma w)) := by
  let A : ℝ × G.jN.wA j →
      Qb ℝ (Fin 3) →L[ℝ] Qb ℝ (Fin 3) →L[ℝ] ℝ := fun z =>
    (1 / 2 : ℝ) • Proofs.M11.bTp (G.jN.metric j).metric x0
      ((theta z.1).val, z.2.val)
  have hA : Qg A (Icc a b ×ˢ K) := by
    apply (continuousOn_const : Qg
      (fun _ : ℝ × G.jN.wA j => (1 / 2 : ℝ)) (Icc a b ×ˢ K)).smul
    apply (Proofs.M11.dCs (G.jN.metric j).metric
      (G.jN.interval j).domain (G.jN.metric j).smooth x0).continuousOn.comp
    · exact (continuous_subtype_val.comp_continuousOn
        (lX.comp continuousOn_fst (fun _ hz => hz.1))).prodMk
        (continuous_subtype_val.comp_continuousOn continuousOn_snd)
    · intro z _
      refine ⟨(theta z.1).property, ?_⟩
      change z.2.val ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x0).target
      rw [(G.jN.wA j).dov]
      exact z.2.property
  let B k s := A (s, alpha k s)
  let D s := A (s, gamma s)
  have hB (k : ℕ) : MemLp (B k) (⊤ : ENNReal) (volume.restrict (Icc a b)) :=
    M08.bJE (f := B k) (a := a) (b := b)
      (hA.comp (continuousOn_id.prodMk (aal k)) (fun _ hs => ⟨hs, jYM k hs⟩))
  have hD : MemLp D (⊤ : ENNReal) (volume.restrict (Icc a b)) :=
    M08.bJE (f := D) (a := a) (b := b)
      (hA.comp (continuousOn_id.prodMk kN) (fun _ hs => ⟨hs, ccd hs⟩))
  let Qk k := M08.ben _ ((hB k).toLp (B k))
  let Q := M08.ben _ (hD.toLp D)
  have hQ : Tendsto Qk atTop (𝓝 Q) := by
    apply (tendsto_iff_norm_sub_tendsto_zero (f := Qk) (b := Q)).mpr
    apply M08.eWl B D hB hD
    exact M08.dd8 hK A hA alpha gamma
      (Eventually.of_forall jYM) ccd hlim
  have aoW (z : M08.axc (Qb ℝ (Fin 3)) a b) :
      Q z z = ∫ s in a..b, D s (z s) (z s) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      M08.c3n]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp
      (E := Qb ℝ (Fin 3) →L[ℝ] Qb ℝ (Fin 3) →L[ℝ] ℝ)
      hD] with s hs
    rw [hs]
  have eWm (k : ℕ) : Qk k (v k) (v k) = ∫ s in a..b, B k s (v k s) (v k s) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      M08.c3n]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp
      (E := Qb ℝ (Fin 3) →L[ℝ] Qb ℝ (Fin 3) →L[ℝ] ℝ)
      (hB k)] with s hs
    rw [hs]
  have aOh := M08.iBg Qk Q v w hQ hv
  let V : ℝ × G.jN.wA j → ℝ := fun z =>
    2 * z.1 ^ 2 * afA G.wC
      ((G.jN.cylinder j).tol9 (theta z.1, z.2))
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hscalar := H.bdO.continuous.comp
    (G.jN.cylinder j).smooth.continuous
  have hV : Qg V (Icc a b ×ˢ K) :=
    (continuousOn_const.mul (continuousOn_fst.pow 2)).mul
      (hscalar.comp_continuousOn
        ((lX.comp continuousOn_fst (fun _ hz => hz.1)).prodMk
          continuousOn_snd))
  have aQh : Tendsto (fun k => ∫ s in a..b, V (s, alpha k s)) atTop
      (𝓝 (∫ s in a..b, V (s, gamma s))) := by
    apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    · apply Eventually.of_forall
      intro k
      rw [uIcc_of_le hab]
      exact hV.comp (continuousOn_id.prodMk (aal k)) (fun _ hs => ⟨hs, jYM k hs⟩)
    · rw [uIcc_of_le hab]
      exact M08.dd8 hK V hV alpha gamma
        (Eventually.of_forall jYM) ccd hlim
  simpa only [aoW, eWm, B, D, A, V, b67,
    smul_apply, smul_eq_mul, k6.dSa]
    using aOh.add aQh
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem ynD (e f : cvp G)
    (gamma : ℝ → G.Point) (kN : Qm gamma) {a b T c : ℝ}
    (lB : ∀ s ∈ Icc a b, G.e9.rW (gamma s) = T - s ^ 2)
    (hc : c ∈ Ioo a b) (he : gamma c ∈ e.source) (hf : gamma c ∈ f.source) :
    (fun s => (G.jN.cylinder e.index).tol9
      ((e.lift (gamma s)).1, (e.lift (gamma c)).2)) =ᶠ[𝓝 c]
    (fun s => (G.jN.cylinder f.index).tol9
      ((f.lift (gamma s)).1, (f.lift (gamma c)).2)) := by
  have iJ : ∀ᶠ s in 𝓝 c,
      s ∈ Ioo a b ∧ gamma s ∈ e.source ∧ gamma s ∈ f.source := by
    filter_upwards [isOpen_Ioo.mem_nhds hc,
      kN.continuousAt.preimage_mem_nhds (e.c3k.mem_nhds he),
      kN.continuousAt.preimage_mem_nhds (f.c3k.mem_nhds hf)] with s hs hse hsf
    exact ⟨hs, hse, hsf⟩
  obtain ⟨l, r, l98, hlr⟩ := iJ.exists_Ioo_subset
  have lX := iBe f gamma T
    (fun s hs => (hlr hs).2.2) (fun s hs => lB s (Ioo_subset_Icc_self (hlr hs).1))
  let beta := fun s => (G.jN.cylinder f.index).tol9
    ((f.lift (gamma s)).1, (f.lift (gamma c)).2)
  have aam : Qj (𝓘(ℝ, ℝ)) (gI 3) ∞ beta (Ioo l r) :=
    (G.jN.cylinder f.index).smooth.comp_contMDiffOn
      (lX.prodMk contMDiffOn_const)
  have jU8 : beta c = gamma c := f.right_inv (gamma c) hf
  have w7 : ∀ᶠ s in 𝓝 c, s ∈ Ioo l r ∧ beta s ∈ e.source := by
    have hcont := (aam.continuousOn c l98).continuousAt (isOpen_Ioo.mem_nhds l98)
    filter_upwards [isOpen_Ioo.mem_nhds l98,
      hcont.preimage_mem_nhds (e.c3k.mem_nhds (jU8.symm ▸ he))] with s hs hse
    exact ⟨hs, hse⟩
  obtain ⟨l', r', pZ9, gku⟩ := w7.exists_Ioo_subset
  have hsub : Ioo l' r' ⊆ Ioo l r := fun s hs => (gku hs).1
  have hsrc : MapsTo beta (Ioo l' r') e.source := fun s hs => (gku hs).2
  have hzero (s : ℝ) (hs : s ∈ Ioo l' r') :
      k6.aEb G beta s = 0 :=
    ynM f.index (fun s => (f.lift (gamma s)).1)
      (f.lift (gamma c)).2
      (((lX s (hsub hs)).contMDiffAt
        (isOpen_Ioo.mem_nhds (hsub hs))).mdifferentiableAt (by simp))
  filter_upwards [isOpen_Ioo.mem_nhds pZ9] with s hs
  have oD := ynN e isOpen_Ioo (convex_Ioo l' r').isPreconnected
    beta ((aam.mono hsub).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) hsrc hzero hs pZ9
  rw [jU8] at oD
  have htime : (e.lift (beta s)).1 = (e.lift (gamma s)).1 := by
    apply Subtype.ext
    rw [e.clock (beta s) (hsrc hs), e.clock (gamma s) (hlr (hsub hs)).2.1]
    change G.e9.rW
      ((G.jN.cylinder f.index).tol9
        ((f.lift (gamma s)).1, (f.lift (gamma c)).2)) = _
    rw [(G.jN.cylinder f.index).asE]
    exact f.clock (gamma s) (hlr (hsub hs)).2.2
  have heq : e.lift (beta s) = ((e.lift (gamma s)).1, (e.lift (gamma c)).2) :=
    Prod.ext htime oD
  exact (congrArg (G.jN.cylinder e.index).tol9 heq).symm.trans
    (e.right_inv (beta s) (hsrc hs))
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Metric
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT.M08
export PoincareMT.acL (aGl)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem yib
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {T s : ℝ} (hT : T ∈ I.domain) (hs : 0 < s)
    (z₀ : TotalSpace (Qb ℝ (Fin n)) G.Horizontal)
    (lB : G.e9.rW z₀.proj = T - s ^ 2) :
    ∃ l r : ℝ, 0 < l ∧ l < s ∧ s ≤ r ∧
      Icc l r ∈ 𝓝[{w | 0 ≤ w ∧ T - w ^ 2 ∈ I.domain}] s ∧
      ∀ᶠ z in 𝓝[{w | 0 ≤ w ∧ T - w ^ 2 ∈ I.domain}] s ×ˢ 𝓝 z₀,
        z.1 ∈ Icc l r ∧
        (G.e9.rW z.2.proj = T - z.1 ^ 2 →
          ∃ q₀ q₁ : G.Point, ∃ p : zH G T (l ^ 2) (r ^ 2) q₀ q₁,
            ∃ R : agU G p,
            ∃ E : ahK G R.curve
              (nU (l ^ 2) (r ^ 2)) R.zP,
              (∀ w ∈ nU (l ^ 2) (r ^ 2), ∀ V,
                aCy G R E w V = 0) ∧
              R.curve z.1 = z.2.proj ∧ HEq (R.zP z.1) z.2.2) := by
  obtain ⟨b, U, lift, hU, hzU, hlift, hrec, pYu⟩ :=
    k6.cbj G z₀.proj
  let S : Set (TotalSpace (Qb ℝ (Fin n)) G.Horizontal) := {z | z.proj ∈ U}
  have hS : IsOpen S := hU.preimage (FiberBundle.continuous_proj _ _)
  have hzS : z₀ ∈ S := hzU
  obtain ⟨v, hv, aev⟩ := yih b lift hlift hrec
  let t₀ := (lift z₀.proj).1
  let x₀ := (lift z₀.proj).2
  let V₀ := (G.jN.metric b).abS t₀ x₀ (v z₀)
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  obtain ⟨W⟩ := k6.cmy b v8
  have iua : T - s ^ 2 = t₀.val := lB.symm.trans (pYu z₀.proj hzU).symm
  obtain ⟨a, c, ha, has, hsc, htime, ko⟩ :=
    k6.oYX b t₀ x₀ hT hs iua
  obtain ⟨l, r, hal, _, _, iJ, rho, jD, bql⟩ :=
    yij jo j5 b W t₀ x₀ V₀
      ha.le (has.trans_le hsc) ⟨s, has.le, hsc⟩ htime
  have hls : l < s := k6.lu5 has hsc iJ
  have hsr : s ≤ r :=
    (mem_of_mem_nhdsWithin (show s ∈ Icc a c from ⟨has.le, hsc⟩) iJ).2
  let f := fun z : ℝ × TotalSpace (Qb ℝ (Fin n)) G.Horizontal =>
    ((lift z.2.proj).2.val,
      M08.aGl W.flow T x₀ (z.1, (lift z.2.proj).2.val) (v z.2))
  have hf : Qg f (Icc a c ×ˢ S) :=
    yii b W lift hlift v hv T x₀ htime
  have enh : {z | f z ∈ ball (f (s, z₀)) rho} ∈ 𝓝[Icc a c ×ˢ S] (s, z₀) :=
    (hf (s, z₀) ⟨⟨has.le, hsc⟩, hzS⟩).preimage_mem_nhdsWithin
      (ball_mem_nhds _ jD)
  rw [nhdsWithin_prod_eq, nhdsWithin_eq_nhds.mpr (hS.mem_nhds hzS)] at enh
  have hfilter : 𝓝[{w | 0 ≤ w ∧ T - w ^ 2 ∈ I.domain}] s ≤ 𝓝[Icc a c] s :=
    nhdsWithin_le_of_mem ko
  have yik := (Filter.prod_mono hfilter (le_refl (𝓝 z₀))) enh
  have yil := bql.filter_mono hfilter
  have yim : ∀ᶠ z in 𝓝 z₀, z ∈ S := hS.mem_nhds hzS
  refine ⟨l, r, ha.trans_le hal, hls, hsr, nhdsWithin_le_of_mem ko iJ, ?_⟩
  filter_upwards [yil.prod_inl (𝓝 z₀), yik,
    yim.prod_inr (𝓝[{w | 0 ≤ w ∧ T - w ^ 2 ∈ I.domain}] s)]
    with z pYv yin l89
  refine ⟨pYv.1, ?_⟩
  intro yio
  let t := (lift z.2.proj).1
  let x := (lift z.2.proj).2
  let V := (G.jN.metric b).abS t x (v z.2)
  have yip : T - z.1 ^ 2 = t.val :=
    yio.symm.trans (pYu z.2.proj l89).symm
  have hg5 : (x.val, M08.aGl W.flow T x₀ (z.1, x.val)
      (((G.jN.metric b).abS t x).symm V)) ∈
      ball (x₀.val, M08.aGl W.flow T x₀ (s, x₀.val)
        (((G.jN.metric b).abS t₀ x₀).symm V₀)) rho := by
    simpa only [V, V₀, ContinuousLinearEquiv.symm_apply_apply] using yin
  obtain ⟨q₀, q₁, p, R, E, aCz, hpoint, abx⟩ :=
    pYv.2 t x V yip hg5
  exact ⟨q₀, q₁, p, R, E, aCz, hpoint.trans (hrec z.2.proj l89),
    abx.trans (aev z.2 l89).symm⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem yig
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {T l r d : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hrd : r < d)
    {x y z₀ z₁ : G.Point} {Z : G.Horizontal x}
    (P : aIj G T (r ^ 2) x y Z)
    {p : zH G T (l ^ 2) (d ^ 2) z₀ z₁}
    (R : agU G p)
    (E : ahK G R.curve
      (nU (l ^ 2) (d ^ 2)) R.zP)
    (aCz : ∀ s ∈ nU (l ^ 2) (d ^ 2), ∀ W,
      aCy G R E s W = 0)
    (hpoint : R.curve r = P.adZ.curve r)
    (abx : HEq (R.zP r) (P.adZ.zP r)) :
    ∃ z : G.Point, ∃ Q : aIj G T (d ^ 2) x z Z,
      EqOn Q.adZ.curve P.adZ.curve (Icc 0 r) := by
  have hr : 0 < r := hl.trans_lt hlr
  have hd : 0 < d := hr.trans hrd
  have hCP : nU 0 (r ^ 2) = Icc 0 r := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hr.le]
  have hCR : nU (l ^ 2) (d ^ 2) = Icc l d := by
    rw [nU, Real.sqrt_sq hl, Real.sqrt_sq hd.le]
  have bPB : Icc l r ⊆ nU 0 (r ^ 2) := by
    rw [hCP]
    exact Icc_subset_Icc hl le_rfl
  have bZt : Icc l r ⊆ nU (l ^ 2) (d ^ 2) := by
    rw [hCR]
    exact Icc_subset_Icc le_rfl hrd.le
  have heq : EqOn P.adZ.curve R.curve (Icc l r) := by
    have hh := k6.iiK jo j5 R P.adZ hlr bZt bPB
      E P.extension (fun s hs => aCz s (bZt hs))
      (fun s hs => P.euler s (bPB hs)) ⟨hlr.le, le_rfl⟩ hpoint abx
    exact fun s hs => (hh s hs).1.symm
  let c := (l + r) / 2
  have hlc : l < c := by dsimp only [c]; linarith
  have hcr : c < r := by dsimp only [c]; linarith
  have hc : 0 < c := hl.trans_lt hlc
  have yir : c ^ 2 < r ^ 2 := (sq_lt_sq₀ hc.le hr.le).mpr hcr
  let P₀ := k6.ijj P (sq_pos_of_pos hc) yir.le
  have adq : EqOn P₀.adZ.curve R.curve
      (nU (l ^ 2) (c ^ 2)) := by
    rw [nU, Real.sqrt_sq hl, Real.sqrt_sq hc.le]
    exact fun s hs => heq ⟨hs.1, hs.2.trans hcr.le⟩
  obtain ⟨z, Q, _, _⟩ := k6.lwG j5 P₀ R E aCz
    ((sq_lt_sq₀ hl hc.le).mpr hlc) ((sq_lt_sq₀ hc.le hd.le).mpr (hcr.trans hrd))
    adq
  have aap := k6.lwL jo j5 Q P
  rw [min_eq_right ((sq_le_sq₀ hr.le hd.le).mpr hrd.le), hCP] at aap
  exact ⟨z, Q, aap⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem yj9
    (j5 : aaM.{u} n)
    {T tau b B : ℝ} {x y : G.Point}
    (p : zH G T 0 tau x y) (hp : ag5 G p < B)
    (gamma : ℝ → G.Point) (hs : Real.sqrt tau ≤ b)
    (kN : Qj (𝓘(ℝ, ℝ)) (gI n) ∞ gamma (Icc 0 b))
    (lB : ∀ s ∈ Icc 0 b, G.e9.rW (gamma s) = T - s ^ 2)
    (hx : gamma 0 = x)
    (htrace : EqOn p.curve (fun t => gamma (Real.sqrt t)) (Icc 0 tau)) :
    ∃ V : Set G.Point, IsOpen V ∧ y ∈ V ∧
      ∀ z ∈ V, 0 < T - G.e9.rW z →
        Real.sqrt (T - G.e9.rW z) ≤ b →
        ∃ q : zH G T 0 (T - G.e9.rW z) x z,
          ag5 G q < B := by
  let ch4 := fun z : G.Point => Real.sqrt (T - G.e9.rW z)
  have hsy : ch4 y = Real.sqrt tau := by
    dsimp only [ch4]
    rw [p.bhl]
    congr 1
    ring
  have hc : Real.sqrt tau ∈ Ioc 0 b := ⟨Real.sqrt_pos.mpr p.ad4, hs⟩
  have hb : 0 < b := hc.1.trans_le hc.2
  have hgy : gamma (ch4 y) = y := by
    rw [hsy]
    exact (htrace ⟨p.ad4.le, le_rfl⟩).symm.trans p.aQy
  obtain ⟨j, U, lift, hU, hyU, hlift, hright, jYz⟩ := k6.cbj G y
  obtain ⟨D⟩ := ykd gamma hc kN lB
    j lift hU hlift hright jYz (by rw [← hsy, hgy]; exact hyU)
  let K : Set G.Point := {z | ch4 z ∈ Icc 0 b}
  have hyK : y ∈ K := by
    change ch4 y ∈ Icc 0 b
    rw [hsy]
    exact ⟨hc.1.le, hc.2⟩
  have htime : Qm G.e9.rW :=
    (show ContMDiff (gI n) (𝓘(ℝ, ℝ)) ∞ G.e9.rW from
      G.e9.bdJ).continuous
  have l9o : Qm ch4 := Real.continuous_sqrt.comp (continuous_const.sub htime)
  have hg : Qn (fun z => gamma (ch4 z)) K y :=
    (kN _ hyK).continuousWithinAt.comp l9o.continuousAt.continuousWithinAt
      (fun _ hz => hz)
  have hgU : gamma (ch4 y) ∈ U := hgy.symm ▸ hyU
  have hL : ContinuousAt lift y := (hlift y hyU).continuousWithinAt.continuousAt (hU.mem_nhds hyU)
  have hLg : Qn (fun z => lift (gamma (ch4 z))) K y :=
    ((hlift _ hgU).continuousWithinAt.continuousAt (hU.mem_nhds hgU)).comp_continuousWithinAt
      (f := fun z : G.Point => gamma (ch4 z)) hg
  have alb : Qm (fun z : G.Point => D.cutoff (ch4 z)) :=
    D.pYY.continuous.comp l9o
  have pYZ : D.cutoff (ch4 y) ≠ 0 := by
    rw [hsy, D.pY0]
    exact one_ne_zero
  let par := fun z : G.Point => (D.cutoff (ch4 z))⁻¹ •
    ((lift z).2.val - (lift (gamma (ch4 z))).2.val)
  have hpar : Qn par K y :=
    (alb.continuousAt.inv₀ pYZ).continuousWithinAt.smul
      ((continuous_subtype_val.continuousAt.comp hL.snd).continuousWithinAt.sub
        (continuous_subtype_val.continuousAt.comp_continuousWithinAt hLg.snd))
  have pY1 : par y = 0 := by simp only [par, hgy, sub_self, smul_zero]
  have pY2 : ∀ᶠ z in 𝓝[K] y, par z ∈ D.parameters :=
    hpar.preimage_mem_nhdsWithin (D.cgK.mem_nhds (pY1.symm ▸ D.zero_mem))
  have hpair : Tendsto (fun z => (par z, ch4 z)) (𝓝[K] y)
      (𝓝[D.parameters ×ˢ Icc 0 b] (0, Real.sqrt tau)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [pY1, hsy] using hpar.tendsto.prodMk_nhds
        l9o.continuousAt.continuousWithinAt.tendsto
    · filter_upwards [pY2, self_mem_nhdsWithin] with z hzN hzK
      exact ⟨hzN, hzK⟩
  have aUe : Tendsto (fun z => D.cost (par z, ch4 z)) (𝓝[K] y)
      (𝓝 (ag5 G p)) := by
    have hc0 := ((D.yke j5 hb).continuousOn
      (0, Real.sqrt tau) ⟨D.zero_mem, hc.1.le, hc.2⟩).tendsto
    rw [D.ykf j5 p hs hx htrace] at hc0
    exact hc0.comp hpair
  have adX : {z : G.Point | z ∈ U ∧ gamma (ch4 z) ∈ U ∧
      D.cutoff (ch4 z) ≠ 0 ∧ par z ∈ D.parameters ∧ D.cost (par z, ch4 z) < B}
      ∈ 𝓝[K] y := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hyU),
      hg.preimage_mem_nhdsWithin (hU.mem_nhds hgU),
      mem_nhdsWithin_of_mem_nhds (alb.continuousAt.eventually_ne pYZ),
      pY2, aUe.eventually (Iio_mem_nhds hp)] with z hz hgZ hne hN hB
    exact ⟨hz, hgZ, hne, hN, hB⟩
  obtain ⟨V, hV, hyV, hVK⟩ := mem_nhdsWithin.mp adX
  refine ⟨V, hV, hyV, ?_⟩
  intro z hz ht cuF
  have hzK : z ∈ K := ⟨Real.sqrt_nonneg _, cuF⟩
  obtain ⟨hzU, l9p, ykg, hzN, hzB⟩ := hVK ⟨hz, hzK⟩
  have j6 : D.family (ch4 z, par z) = z :=
    D.target (ch4 z) hzK l9p ykg z hzU (by
      dsimp only [ch4]
      rw [Real.sq_sqrt ht.le]
      ring)
  obtain ⟨q, _, hq⟩ := D.pY3 j5 ht cuF hzN hx j6
  exact ⟨q, hq.trans_lt hzB⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T tau : ℝ} {x : G.Point}
theorem ymV
    (j5 : aaM.{u} n)
    (LG : bmH G)
    (E : acB G T x) (kB : 0 < tau)
    (q0 : (G.slices (T - tau)).Point)
    {Zs : ℕ → G.Horizontal x} {Z : G.Horizontal x}
    (hlim : Tendsto Zs atTop (𝓝 Z))
    (hZs : ∀ k, (Zs k, Real.sqrt tau) ∈ E.domain)
    (jYJ : ∀ k, ajV
      (E.path (Zs k) (Real.sqrt tau) (hZs k) (Real.sqrt_pos.mpr kB)))
    (hZ : (Z, Real.sqrt tau) ∈ E.domain)
    (htime : T - tau ∈ interior I.domain)
    (cek : ∃ p : zH G T 0 tau x
      (aL4 E tau kB.le q0 Z).val, ajV p) :
    ajV (E.path Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB)) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : Qe (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let f := aL4 E tau kB.le q0
  obtain ⟨p, hp⟩ := cek
  obtain ⟨W, hW, htrace, _⟩ := gKe LG E p hp
  obtain ⟨V, hV, hqV, cost, aUe, hcenter, arf⟩ :=
    ymW j5 E p hW htrace htime
  have hf : ContinuousAt f Z := (eyp E kB.le q0 hZ).continuousAt
  have j6 : Tendsto (fun k => f (Zs k)) atTop (𝓝 (f Z)) := hf.tendsto.comp hlim
  have afT : Tendsto (fun k => E.action (Zs k) (Real.sqrt tau)) atTop
      (𝓝 (E.action Z (Real.sqrt tau))) :=
    ((LG.exponential.dRW T x E).2 Z (Real.sqrt tau) hZ
      (Real.sqrt_pos.mpr kB)).1.continuousAt.tendsto.comp hlim
  have ymX : Tendsto (fun k => cost (f (Zs k))) atTop (𝓝 (cost (f Z))) :=
    ((aUe _ hqV).continuousWithinAt.continuousAt (hV.mem_nhds hqV)).tendsto.comp j6
  have hle : ∀ᶠ k in atTop, E.action (Zs k) (Real.sqrt tau) ≤ cost (f (Zs k)) := by
    filter_upwards [j6.eventually (hV.mem_nhds hqV)] with k hk
    obtain ⟨r, hr⟩ := arf (f (Zs k)) hk
    have hfinite : btD G T 0 tau x (f (Zs k)).val := by
      have h := k6.gzB
        (E.path (Zs k) (Real.sqrt tau) (hZs k) (Real.sqrt_pos.mpr kB)) (jYJ k)
      rwa [Real.sq_sqrt kB.le, ← c3l E kB.le q0 (hZs k)] at h
    calc
      E.action (Zs k) (Real.sqrt tau) = aMx G T 0 tau x (f (Zs k)).val :=
        l9V E kB q0 (hZs k) (jYJ k)
      _ ≤ ag5 G r := k6.fP0 hfinite r
      _ = cost (f (Zs k)) := hr
  have abE := le_of_tendsto_of_tendsto afT ymX hle
  have hfinite := k6.gzB p hp
  have heq : E.action Z (Real.sqrt tau) = aMx G T 0 tau x (f Z).val := by
    apply le_antisymm
    · exact abE.trans_eq (hcenter.trans (k6.dol p hp))
    · exact l9W E kB q0 hZ hfinite
  have cyb : btD G T 0 ((Real.sqrt tau) ^ 2) x
      (E.gamma Z (Real.sqrt tau)) := by
    rw [Real.sq_sqrt kB.le, ← c3l E kB.le q0 hZ]
    exact hfinite
  apply (k6.o1E cyb _).mpr
  rw [← E.bPp Z (Real.sqrt tau) hZ (Real.sqrt_pos.mpr kB),
    Real.sq_sqrt kB.le, ← c3l E kB.le q0 hZ]
  exact heq
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aaI
theorem pSP
    (n d : ℕ) (K Z : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {M : Type*} [Qa M] [T2Space M]
        [Qf (Qb ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
        {s T : ℝ} (F : bY n M (Ioc s T))
        {U : Set (Qb ℝ (Fin n))}, IsOpen U →
        ∀ {e : Qb ℝ (Fin n) → M}, Qj (𝓡 n) (𝓡 n) ∞ e U →
        (∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible) →
        ∀ {t : ℝ}, s < t → t < T → T - t ≤ 1 →
        ∀ {x : Qb ℝ (Fin n)}, x ∈ U →
        (∀ r ∈ Ico t T, ∀ v,
          a * ‖v‖ ^ 2 ≤ (F.metric r).c7 e x v v ∧
          (F.metric r).c7 e x v v ≤ b * ‖v‖ ^ 2) →
        (∀ j ≤ d, ∀ r ∈ Ico t T,
          (F.connection r).aah j (e x) ≤ K j) →
        (∀ j ≤ d, ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ Z j) →
        ∀ j ≤ d,
          ‖iteratedFDeriv ℝ j ((F.metric T).c7 e) x -
            iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ B * (T - t) := by
  obtain ⟨B, hB, htime⟩ := jL0 n d K Z hK ha hb
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ _ s T F U hU e he hi t hst htT hlen x hx hell kq oC j hj
  let Fint := Poincare.Geometry.bY.ad8.asr F
    (show Ioo s T ⊆ Ioc s T from fun r hr => ⟨hr.1, hr.2.le⟩) ordConnected_Ioo
    (show (Ioo s T).Nontrivial from
      ⟨(2 * s + T) / 3, ⟨by linarith, by linarith⟩,
        (s + 2 * T) / 3, ⟨by linarith, by linarith⟩, by linarith⟩)
  let f := fun r : ℝ => iteratedFDeriv ℝ j ((F.metric r).c7 e) x
  have aox := cSA
    (F.bdY hU he) (uniqueDiffOn_Ioc s T) hU j
  have hcont : Qg f (Icc t T) := by
    exact aox.continuousOn.comp (f := fun r : ℝ => (r, x))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨⟨hst.trans_le hr.1, hr.2⟩, hx⟩)
  have hbound (r : ℝ) (hr : r ∈ Ico t T) : ‖f r - f t‖ ≤ B * (r - t) := by
    have hsub : Icc t r ⊆ Ioo s T := fun q hq =>
      ⟨hst.trans_le hq.1, hq.2.trans_lt hr.2⟩
    have hsub' : Icc t r ⊆ Ico t T := fun q hq => ⟨hq.1, hq.2.trans_lt hr.2⟩
    have h := (htime Fint isOpen_Ioo hU he hi hsub
      (by linarith [hr.2] : r - t ≤ 1) (show t ∈ Icc t r from ⟨le_rfl, hr.1⟩)
      hx (fun q hq => hell q (hsub' hq))
      (fun k hk q hq => kq k hk q (hsub' hq)) oC j hj).2
      t ⟨le_rfl, hr.1⟩ r ⟨hr.1, le_rfl⟩
    change ‖f r - f t‖ ≤ B * |r - t| at h
    simpa only [abs_of_nonneg (sub_nonneg.mpr hr.1)] using h
  have yP : T ∈ closure (Ico t T) := by
    rw [closure_Ico htT.ne]
    exact ⟨htT.le, le_rfl⟩
  have hleft : Qn (fun r => ‖f r - f t‖) (Ico t T) T :=
    (((hcont T ⟨htT.le, le_rfl⟩).sub continuousWithinAt_const).norm).mono
      Ico_subset_Icc_self
  have hright : Qn (fun r : ℝ => B * (r - t)) (Ico t T) T :=
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousWithinAt
  exact ContinuousWithinAt.closure_le yP hleft hright hbound
end PoincareMT.aaI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.ah5
theorem w7H {epsilon u : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) (g : RiemannianMetric 3 cZ)
    (he : 0 < epsilon) (aZV : epsilon ≤ 1 / 24) (hu : u ∈ Icc (-1) 0)
    (lZ : acF epsilon u (oP g N.coordinate)) :
    g.ball x (1 / 2) ⊆ N.carrier := by
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : cZ → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have abo : (1 : ℝ) < epsilon⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ he]
    linarith
  have hcenter : (N.inverse x).2 = 0 := by
    obtain ⟨q, hq⟩ := N.brd
    have hdom : (q, (0 : ℝ)) ∈ univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
      ⟨mem_univ _, ⟨neg_neg_of_pos N.length_pos, N.length_pos⟩⟩
    have hi := N.aZ1 hdom
    rw [hq] at hi
    exact congrArg Prod.snd hi
  intro y hy
  by_contra hout
  obtain ⟨gamma, hzero, hone, hsmooth, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hy
  obtain ⟨t, ht, abC, bqV⟩ := N.lSu (by norm_num) abo
    gamma hsmooth.continuousOn hzero (hone ▸ hout)
  let clock : ℝ → ℝ := fun s => t * s
  let eta := gamma ∘ clock
  have lB : ContDiff ℝ 1 clock := contDiff_const.mul contDiff_id
  have cuX : MapsTo clock (Icc (0 : ℝ) 1) (Icc 0 t) := by
    intro s hs
    exact ⟨mul_nonneg ht.1.le hs.1,
      (mul_le_mul_of_nonneg_left hs.2 ht.1.le).trans_eq (mul_one t)⟩
  have cQ : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2
  have jh : Qj 𝓘(ℝ, ℝ) (𝓡 3) 1 eta (Icc 0 1) :=
    (hsmooth.mono cQ).comp lB.contMDiff.contMDiffOn cuX
  have himage : MapsTo eta (Icc (0 : ℝ) 1) N.carrier :=
    fun s hs => N.fWq abo (abC _ (cuX hs))
  have hmon : MonotoneOn clock (Icc (0 : ℝ) 1) := by
    intro a _ b _ hab
    exact mul_le_mul_of_nonneg_left hab ht.1.le
  have hd : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 3) gamma (Icc (clock 0) (clock 1)) := by
    simpa only [clock, mul_zero, mul_one] using
      (hsmooth.mono cQ).mdifferentiableOn one_ne_zero
  have u7 : g.pathELength eta 0 1 = g.pathELength gamma 0 t := by
    have h := Manifold.pathELength_comp_of_monotoneOn (I := 𝓡 3) zero_le_one
      hmon (lB.differentiable one_ne_zero).differentiableOn hd
    convert! h using 1
    simp only [clock, mul_zero, mul_one]
    rfl
  have ebY : g.pathELength eta 0 1 ≤ g.pathELength gamma 0 1 :=
    u7.le.trans (Manifold.pathELength_mono le_rfl ht.2)
  have hax := N.lSr g he aZV hu lZ eta jh himage
  have dAU : eta 0 = x := by simpa only [eta, Function.comp_apply, clock, mul_zero] using hzero
  have d7k : eta 1 = gamma t := by simp only [eta, Function.comp_apply, clock, mul_one]
  rw [dAU, d7k, hcenter, edist_dist, Real.dist_eq, zero_sub, abs_neg, bqV] at hax
  have hstrict : 2 * g.pathELength eta 0 1 < (1 : ℝ≥0∞) := by
    calc
      2 * g.pathELength eta 0 1 ≤ 2 * g.pathELength gamma 0 1 := mul_le_mul_right ebY 2
      _ < 2 * ENNReal.ofReal (1 / 2 : ℝ) :=
        ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) uj
      _ = ENNReal.ofReal (2 * (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ = 1 := by norm_num
  norm_num at hax
  exact (not_lt_of_ge hax) hstrict
end PoincareMT.ah5
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem pzC (P : aov)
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
      (U : Set e8) (_hU : IsOpen U)
      (_hc : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate U)
      (l : ℝ) (_hdom : univ ×ˢ Icc (-l) l ⊆ U)
      (j : ℕ) (_hspace : ∀ q : aZ, ∀ s ∈ Icc (-l) l,
        coordinate (q, s) ∈ L.exhaustion.space j)
      (I : Set ℝ) (_hI : IsCompact I) (_hIt : I ⊆ Iic 0)
      (r : ℕ) (a b : Fin 3) (eta : ℝ) (_heta : 0 < eta),
      let F (k : ℕ) (z : L.limit.rS.carrier) :=
        ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence k)
      ∃ N : ℕ, ∀ k ≥ N, ∀ u ∈ I, ∀ q : aZ, ∀ s ∈ Icc (-l) l,
        ‖iteratedFDeriv ℝ r (fun y : n6 =>
          vh (fun z v w => Q k *
            oP (E.flow.metric (t (L.subsequence k) + u / Q k))
              (F k ∘ coordinate) z v w) (chartAt E2 q) y a b -
          vh
            (oP (L.limit.flow.metric u) coordinate)
            (chartAt E2 q) y a b) (0, s)‖ < eta := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro coordinate U hU jU l hdom j oD I hI hIt r a b eta jh
  classical
  dsimp only
  by_contra hnot
  push Not at hnot
  choose sigma oO u hu q s hs hbad using hnot
  have hsig : Tendsto sigma atTop atTop := tendsto_atTop_mono oO tendsto_id
  obtain ⟨s₀, hs₀, alpha, aal, btU⟩ := isCompact_Icc.tendsto_subseq hs
  obtain ⟨q₀, frame, rho, jD, kLK, hframe, _horth, _hjets⟩ :=
    w5B (q ∘ alpha)
  let pick (k : ℕ) := alpha (rho k)
  have bmn : Tendsto pick atTop atTop := aal.tendsto_atTop.comp jD.tendsto_atTop
  have hq : Tendsto (fun k => q (pick k)) atTop (𝓝 q₀) := kLK
  have hsl : Tendsto (fun k => s (pick k)) atTop (𝓝 s₀) :=
    btU.comp jD.tendsto_atTop
  have hp₀ : (q₀, s₀) ∈ U := hdom ⟨mem_univ _, hs₀⟩
  let z₀ : L.limit.rS.carrier := coordinate (q₀, s₀)
  let c := extChartAt (𝓡 3) (show L.limit.carrier.carrier from z₀)
  let V := c.target ∩ c.symm ⁻¹' L.exhaustion.space j
  have hV : IsOpen V := (continuousOn_extChartAt_symm
    (show L.limit.carrier.carrier from z₀)).isOpen_inter_preimage
      (isOpen_extChartAt_target (show L.limit.carrier.carrier from z₀))
      (L.exhaustion.ak0 j)
  have hzV : c z₀ ∈ V := ⟨mem_extChartAt_target (show L.limit.carrier.carrier from z₀),
    (congrArg (fun z : L.limit.rS.carrier => z ∈ L.exhaustion.space j)
      (c.left_inv (mem_extChartAt_source (show L.limit.carrier.carrier from z₀)))).mpr
        (oD q₀ s₀ hs₀)⟩
  obtain ⟨C, hC, hzC, hCV⟩ := exists_compact_between isCompact_singleton hV
    (singleton_subset_iff.mpr hzV)
  have himage : Tendsto (fun k => coordinate (q (pick k), s (pick k))) atTop (𝓝 z₀) :=
    (jU.contMDiffAt (hU.mem_nhds hp₀)).continuousAt.tendsto.comp (hq.prodMk_nhds hsl)
  have lC : ContinuousAt c z₀ :=
    (contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞) (x := z₀)).continuousAt
  have iJ : ∀ᶠ k in atTop, coordinate (q (pick k), s (pick k)) ∈ c.source ∧
      c (coordinate (q (pick k), s (pick k))) ∈ interior C :=
    (himage.eventually ((isOpen_extChartAt_source
      (show L.limit.carrier.carrier from z₀)).mem_nhds
        (mem_extChartAt_source (show L.limit.carrier.carrier from z₀)))).and
      ((lC.tendsto.comp himage).eventually
        (isOpen_interior.mem_nhds (hzC (mem_singleton _))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp iJ
  let tail (k : ℕ) := pick (k + N)
  have htail : Tendsto tail atTop atTop := bmn.comp (tendsto_add_atTop_nat N)
  have hret (k : ℕ) : coordinate (q (tail k), s (tail k)) ∈ c.source ∧
      c (coordinate (q (tail k), s (tail k))) ∈ C :=
    ⟨(hN (k + N) (Nat.le_add_left _ _)).1,
      interior_subset (hN (k + N) (Nat.le_add_left _ _)).2⟩
  have hKU : I ×ˢ C ⊆ {p | p ∈ aXr L.limit z₀ ∧
      c.symm p.2 ∈ L.exhaustion.space j} := by
    intro p hp
    refine ⟨⟨?_, (hCV hp.2).1⟩, (hCV hp.2).2⟩
    simpa [acV] using hIt hp.1
  have hlim := w7X P E t x ht hR L
    coordinate U hU jU (q ∘ tail) q₀ frame
    (hq.comp (tendsto_add_atTop_nat N)) (hframe.comp (tendsto_add_atTop_nat N))
    (s ∘ tail) s₀ (hsl.comp (tendsto_add_atTop_nat N)) hp₀
    (fun k => hdom ⟨mem_univ _, hs (tail k)⟩) z₀
    (mem_extChartAt_source (show L.limit.carrier.carrier from z₀))
    (fun k => (hret k).1) j (I ×ˢ C) (hI.prod hC) hKU
    (sigma ∘ tail) (hsig.comp htail) (u ∘ tail)
    (fun k => ⟨hu (tail k), (hret k).2⟩) r a b
  have hnorm := hlim.norm
  rw [norm_zero] at hnorm
  exact (not_le.mpr jh) (ge_of_tendsto hnorm
    (Eventually.of_forall (fun k => hbad (tail k))))
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem lR9
    {M : Type*} [Qa M] [Qf V M] [Qh (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hR : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D.aF) :
    Qm (aje g D) := by
  have h := (D.bsj hR hR).sqrt
  convert h using 1
  ext x
  exact fWj D x
theorem lSa
    {M : Type} [Qa M] [Qf V M] [Qh (𝓡 3) ∞ M]
    [T2Space M] (P : aov) {J : Set ℝ}
    (F : bY 3 M J) {t : ℝ} (ht : t ∈ J) :
    Qm (fun y => (F.connection t).laplacian (F.connection t).aF y +
      2 * (F.connection t).z6 y) := by
  have awc : Qm (fun y => (F.connection t).z6 y) := by
    have lSb : Qg
        (fun p : ℝ × M => (F.connection p.1).z6 p.2) (J ×ˢ univ) :=
      M04.dMY (n := 3) (M := M) (J := J) F
    have hmap : MapsTo (fun y : M => (t, y)) univ (J ×ˢ univ) :=
      fun _ _ => ⟨ht, mem_univ _⟩
    have hcont : Qg (fun y : M => (t, y)) univ :=
      (continuous_const.prodMk continuous_id).continuousOn
    apply continuousOn_univ.mp
    exact ContinuousOn.comp
      (g := fun p : ℝ × M => (F.connection p.1).z6 p.2)
      (f := fun y : M => (t, y)) lSb hcont hmap
  exact ((F.connection t).bir
    (Proofs.M09.b1D P.curvature (F.connection t))).add
      (continuous_const.mul awc)
namespace aiF
theorem w6w (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (q : L.limit.rS.carrier) (j : ℕ)
    (K : Set V) (hK : IsCompact K)
    (hKU : K ⊆ {p | p ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm p ∈ L.exhaustion.space j})
    (eta : ℝ) (jh : 0 < eta) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
    let phi k z := ((L.embedding k).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ p ∈ K,
      let z := (extChartAt (𝓡 3) q).symm p
      |aje (E.flow.metric (t (L.subsequence k)))
        (E.flow.connection (t (L.subsequence k))) (phi k z) / (Q k * Real.sqrt (Q k)) -
          aje (L.limit.flow.metric 0) (L.limit.flow.connection 0) z| < eta ∧
      |((E.flow.connection (t (L.subsequence k))).laplacian
          (E.flow.connection (t (L.subsequence k))).aF (phi k z) +
            2 * (E.flow.connection (t (L.subsequence k))).z6 (phi k z)) / Q k ^ 2 -
        ((L.limit.flow.connection 0).laplacian (L.limit.flow.connection 0).aF z +
          2 * (L.limit.flow.connection 0).z6 z)| < eta := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  let c := extChartAt (𝓡 3) (show L.limit.carrier.carrier from q)
  let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
  let phi k z := ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  have hc : ContinuousOn c.symm K :=
    (continuousOn_extChartAt_symm (show L.limit.carrier.carrier from q)).mono
      (fun _ hp => (hKU hp).1)
  have w6x := lR9 (L.limit.flow.connection 0)
    (Proofs.M09.b1D P.curvature (L.limit.flow.connection 0))
  have hgr := w6x.comp_continuousOn hc
  have w6y := lSa P L.limit.flow L.limit.zero_mem
  have hev := w6y.comp_continuousOn hc
  obtain ⟨Ng, hNg⟩ := gGw
    (F := fun k p => aje (E.flow.metric (t (L.subsequence k)))
      (E.flow.connection (t (L.subsequence k))) (phi k (c.symm p)) /
        (Q k * Real.sqrt (Q k))) hK hgr
    (fun sigma hs adQ hps p hp hpl =>
      (py5 P E t x ht hR L q j K hK hKU
        sigma hs adQ hps p hp hpl).1) jh
  obtain ⟨Ne, hNe⟩ := gGw
    (F := fun k p => ((E.flow.connection (t (L.subsequence k))).laplacian
      (E.flow.connection (t (L.subsequence k))).aF (phi k (c.symm p)) +
        2 * (E.flow.connection (t (L.subsequence k))).z6 (phi k (c.symm p))) /
          Q k ^ 2) hK hev
    (fun sigma hs adQ hps p hp hpl =>
      (py5 P E t x ht hR L q j K hK hKU
        sigma hs adQ hps p hp hpl).2) jh
  refine ⟨max j (max Ng Ne), le_max_left _ _, ?_⟩
  intro k hk p hp
  have w6A : Ng ≤ k := (le_max_left Ng Ne).trans ((le_max_right _ _).trans hk)
  have w6B : Ne ≤ k := (le_max_right Ng Ne).trans ((le_max_right _ _).trans hk)
  exact ⟨hNg k w6A p hp, hNe k w6B p hp⟩
theorem py6 (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (j : ℕ) (K : Set L.limit.rS.carrier) (hK : IsCompact K)
    (hKU : K ⊆ L.exhaustion.space j) (eta : ℝ) (jh : 0 < eta) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
    let phi k z := ((L.embedding k).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ z ∈ K,
      |aje (E.flow.metric (t (L.subsequence k)))
        (E.flow.connection (t (L.subsequence k))) (phi k z) / (Q k * Real.sqrt (Q k)) -
          aje (L.limit.flow.metric 0) (L.limit.flow.connection 0) z| < eta ∧
      |((E.flow.connection (t (L.subsequence k))).laplacian
          (E.flow.connection (t (L.subsequence k))).aF (phi k z) +
            2 * (E.flow.connection (t (L.subsequence k))).z6 (phi k z)) / Q k ^ 2 -
        ((L.limit.flow.connection 0).laplacian (L.limit.flow.connection 0).aF z +
          2 * (L.limit.flow.connection 0).z6 z)| < eta := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  let Q k := (afJ P E t x ht hR).scale (L.subsequence k)
  let phi k z := ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  let Good (k : ℕ) (z : L.limit.rS.carrier) :=
    |aje (E.flow.metric (t (L.subsequence k)))
      (E.flow.connection (t (L.subsequence k))) (phi k z) / (Q k * Real.sqrt (Q k)) -
        aje (L.limit.flow.metric 0) (L.limit.flow.connection 0) z| < eta ∧
    |((E.flow.connection (t (L.subsequence k))).laplacian
        (E.flow.connection (t (L.subsequence k))).aF (phi k z) +
          2 * (E.flow.connection (t (L.subsequence k))).z6 (phi k z)) / Q k ^ 2 -
      ((L.limit.flow.connection 0).laplacian (L.limit.flow.connection 0).aF z +
        2 * (L.limit.flow.connection 0).z6 z)| < eta
  have hlocal : ∀ q ∈ K, ∃ W ∈ 𝓝 q, ∀ᶠ k in atTop, ∀ y ∈ W, Good k y := by
    intro q hq
    let c := extChartAt (𝓡 3) (show L.limit.carrier.carrier from q)
    let U := c.target ∩ c.symm ⁻¹' L.exhaustion.space j
    have hU : IsOpen U := (continuousOn_extChartAt_symm
      (show L.limit.carrier.carrier from q)).isOpen_inter_preimage
        (isOpen_extChartAt_target (show L.limit.carrier.carrier from q))
        (L.exhaustion.ak0 j)
    have hqU : c q ∈ U := ⟨mem_extChartAt_target (show L.limit.carrier.carrier from q),
      (congrArg (fun z : L.limit.rS.carrier => z ∈ L.exhaustion.space j)
        (c.left_inv (mem_extChartAt_source (show L.limit.carrier.carrier from q)))).mpr
          (hKU hq)⟩
    obtain ⟨C, hC, hqC, hCU⟩ := exists_compact_between isCompact_singleton hU
      (singleton_subset_iff.mpr hqU)
    let W := c.source ∩ c ⁻¹' interior C
    have hsource : c.source =
        (chartAt V (show L.limit.carrier.carrier from q)).source :=
      extChartAt_source (𝓡 3) (show L.limit.carrier.carrier from q)
    have bH6 : ContinuousOn c c.source := hsource.symm ▸
      (contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞)
        (x := (show L.limit.carrier.carrier from q))).continuousOn
    have hW : IsOpen W := bH6.isOpen_inter_preimage
      (isOpen_extChartAt_source (show L.limit.carrier.carrier from q)) isOpen_interior
    have hqW : q ∈ W :=
      ⟨mem_extChartAt_source (show L.limit.carrier.carrier from q), hqC (mem_singleton _)⟩
    obtain ⟨N, _, hN⟩ := w6w
      P E t x ht hR L q j C hC (fun z hz => hCU hz) eta jh
    refine ⟨W, hW.mem_nhds hqW, ?_⟩
    filter_upwards [eventually_ge_atTop N] with k hk y hy
    have acM := hN k hk (c y) (interior_subset hy.2)
    exact (congrArg (Good k) (c.left_inv hy.1)).mp acM
  have ae3 : ∀ᶠ k in atTop, ∀ y ∈ K, Good k y := by
    apply hK.induction_on (p := fun S => ∀ᶠ k in atTop, ∀ y ∈ S, Good k y)
    · exact Eventually.of_forall (fun _ _ hy => hy.elim)
    · intro S T hST hT
      exact hT.mono (fun _ hk y hy => hk y (hST hy))
    · intro S T hS hT
      filter_upwards [hS, hT] with k hkS hkT y hy
      exact hy.elim (hkS y) (hkT y)
    · intro y hy
      obtain ⟨W, hWy, hW⟩ := hlocal y hy
      exact ⟨W, mem_nhdsWithin_of_mem_nhds hWy, hW⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ae3
  exact ⟨max j N, le_max_left _ _, fun k hk => hN k ((le_max_right _ _).trans hk)⟩
end aiF
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN
variable {M N : Type*} [Qa M] [Qa N]
  [Qf (Qb ℝ (Fin 3)) M]
  [Qf (Qb ℝ (Fin 3)) N]
  [Qh (𝓡 3) ∞ M] [Qh (𝓡 3) ∞ N]
theorem gGB
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N) (f : M → N)
    (x : M) (v : Ql (𝓡 3) x) {Q A : ℝ} (hQ : 0 < Q) (hA : 0 ≤ A)
    (hbound : Q * h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
      (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ A * g.inner x v v) :
    h.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
      Real.sqrt (A / Q) * g.cV x v := by
  have hdiv : h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
      (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ A / Q * g.inner x v v := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hQ).mpr
    simpa only [mul_comm Q] using hbound
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_mul (div_nonneg hA hQ.le) _)
theorem eS1
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N) (f : M → N)
    {U : Set M} (hU : IsOpen U) (hf : Qj (𝓡 3) (𝓡 3) ∞ f U)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ U, ∀ v : Ql (𝓡 3) x,
      h.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ C * g.cV x v)
    (gamma : ℝ → M) (a b : ℝ)
    (kN : Qj 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc a b))
    (himage : MapsTo gamma (Icc a b) U) :
    h.pathELength (f ∘ gamma) a b ≤ ENNReal.ofReal C * g.pathELength gamma a b := by
  rw [M13.aUb, M13.aUb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro s hs
  have hsI : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
  have dmM := ((kN.mdifferentiableOn one_ne_zero) s hsI).mdifferentiableAt
    (Icc_mem_nhds hs.1 hs.2)
  have cmI := (hf.contMDiffAt (hU.mem_nhds (himage hsI))).mdifferentiableAt (by simp)
  have hd := congrArg (fun A : ℝ →L[ℝ] Qb ℝ (Fin 3) => A 1)
    (mfderiv_comp s cmI dmM)
  have hnorm := congrArg (fun v : Qb ℝ (Fin 3) =>
    h.cV (f (gamma s)) v) hd
  exact (ENNReal.ofReal_le_ofReal
    (hnorm.trans_le (hbound (gamma s) (himage hsI) _))).trans_eq (ENNReal.ofReal_mul hC)
theorem w7k
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N) (f : M → N)
    {U : Set M} (hU : IsOpen U) (hf : Qj (𝓡 3) (𝓡 3) ∞ f U)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ U, ∀ v : Ql (𝓡 3) x,
      h.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ C * g.cV x v)
    (x y : M) :
    adk h (f '' U) (f x) (f y) ≤ ENNReal.ofReal C * adk g U x y := by
  have hc0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  apply (ENNReal.inv_mul_le_iff hc0 ENNReal.ofReal_ne_top).mp
  apply le_sInf
  rintro L ⟨gamma, kN, hstart, j6, himage, rfl⟩
  have hmaps : MapsTo gamma (Icc (0 : ℝ) 1) U := fun s hs => himage ⟨s, hs, rfl⟩
  have uj := eS1 g h f hU hf hC.le
    hbound gamma 0 1 kN hmaps
  have hd : adk h (f '' U) (f x) (f y) ≤ h.pathELength (f ∘ gamma) 0 1 := by
    apply sInf_le
    refine ⟨f ∘ gamma, (hf.of_le (by simp)).comp kN hmaps,
      congrArg f hstart, congrArg f j6, ?_, rfl⟩
    rintro z ⟨s, hs, rfl⟩
    exact ⟨gamma s, hmaps hs, rfl⟩
  exact (mul_le_mul' le_rfl (hd.trans uj)).trans_eq
    (ENNReal.inv_mul_cancel_left hc0 ENNReal.ofReal_ne_top)
theorem pzu
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N) (f : M → N)
    {U : Set M} (hU : IsOpen U) (hf : Qj (𝓡 3) (𝓡 3) ∞ f U)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ U, ∀ v : Ql (𝓡 3) x,
      h.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ C * g.cV x v) :
    aog h (f '' U) ≤ ENNReal.ofReal C * aog g U := by
  apply sSup_le
  rintro d ⟨⟨⟨_, hx⟩, ⟨_, hy⟩⟩, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  exact (w7k g h f hU hf hC hbound x y).trans
    (mul_le_mul' le_rfl (le_sSup ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩))
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
private theorem w7i {a B C delta u v U V : ℝ}
    (hB : 0 ≤ B) (hBC : B ≤ C) (hdelta : delta ≤ a / 2)
    (o8 : 2 * (B + 1) * delta ≤ (C - B) * a)
    (hfloor : a ≤ U) (hratio : V ≤ B * U)
    (hu : |u - U| < delta) (hv : |v - V| < delta) : v ≤ C * u := by
  obtain ⟨hu₁, hu₂⟩ := abs_lt.mp hu
  obtain ⟨hv₁, hv₂⟩ := abs_lt.mp hv
  have nW : a / 2 ≤ u := by linarith
  have apz : U ≤ u + delta := by linarith
  have hmul := mul_le_mul_of_nonneg_left apz hB
  have aby := mul_le_mul_of_nonneg_left nW (sub_nonneg.mpr hBC)
  nlinarith
theorem pzt (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (j : ℕ) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    ∀ N : nJ (L.limit.flow.metric 0), N.connection = L.limit.flow.connection 0 →
      IsCompact (closure N.carrier) → closure N.carrier ⊆ L.exhaustion.space j →
      ∃ a b B : ℝ, 0 < a ∧ 0 < b ∧ 0 < B ∧ B < N.aan ∧
        ∃ k₀ : ℕ, j ≤ k₀ ∧ ∀ k ≥ k₀,
          let R : L.limit.rS.carrier → ℝ := fun y =>
            (E.flow.connection (t (L.subsequence k))).aF
              (((L.embedding k).forward 0
                ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val)
          let Q := (afJ P E t x ht hR).scale (L.subsequence k)
          (∀ y ∈ closure N.carrier, a * Q ≤ R y ∧ R y ≤ b * Q) ∧
          ∀ y ∈ closure N.carrier, ∀ z ∈ closure N.carrier, R z ≤ B * R y := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  intro N aeS hcompact hU
  have hcont : Continuous N.connection.aF :=
    (Proofs.M09.b1D P.curvature N.connection).continuous
  obtain ⟨a, b, ha, hb, hbounds⟩ := N.lSn hcont
  obtain ⟨B, hB, hBC, hratio⟩ := N.pzq hcont
  obtain ⟨B', hBB', lSo⟩ := exists_between hBC
  have hden : 0 < 2 * (B + 1) := by positivity
  let delta := min (a / 2) ((B' - B) * a / (2 * (B + 1)))
  have hdelta : 0 < delta := lt_min (by positivity)
    (div_pos (mul_pos (sub_pos.mpr hBB') ha) hden)
  have b0s : delta ≤ a / 2 := min_le_left _ _
  have fLv : 2 * (B + 1) * delta ≤ (B' - B) * a := by
    have h := (le_div_iff₀ hden).mp (min_le_right (a / 2) ((B' - B) * a / (2 * (B + 1))))
    exact (mul_comm _ _).trans_le h
  obtain ⟨k₀, dp2, acM⟩ := itU
    P E t x ht hR L j (closure N.carrier) hcompact hU delta hdelta
  refine ⟨a / 2, b + delta, B', by positivity, by positivity, hB.trans hBB', lSo,
    k₀, dp2, ?_⟩
  intro k hk
  let R : L.limit.rS.carrier → ℝ := fun y =>
    (E.flow.connection (t (L.subsequence k))).aF
      (((L.embedding k).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val)
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (L.embedding k).iO
  have zL (y : L.limit.rS.carrier) (hy : y ∈ closure N.carrier) :
      |R y / Q - N.connection.aF y| < delta := by
    have h := acM k hk y hy
    have heq := congrArg (fun D : aO (L.limit.flow.metric 0) =>
      D.aF y) aeS
    exact (congrArg (fun z : ℝ => |R y / Q - z| < delta) heq).mpr h
  constructor
  · intro y hy
    obtain ⟨cN2, cN3⟩ := hbounds y hy
    obtain ⟨he₁, he₂⟩ := abs_lt.mp (zL y hy)
    have hlo : a / 2 ≤ R y / Q := by linarith
    have hhi : R y / Q ≤ b + delta := by linarith
    exact ⟨(le_div_iff₀ hQ).mp hlo, (div_le_iff₀ hQ).mp hhi⟩
  · intro y hy z hz
    have hnorm := w7i hB.le hBB'.le b0s fLv
      (hbounds y hy).1 (hratio y hy z hz) (zL y hy) (zL z hz)
    apply (div_le_div_iff_of_pos_right hQ).mp
    simpa only [mul_div_assoc] using hnorm
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
private theorem w7l {X Y : Type*} {U : Set X} (hU : U.Nonempty)
    (R : X → ℝ) (S : Y → ℝ) (f : X → Y) (hR : BddAbove (R '' U))
    {Q delta : ℝ} (hQ : 0 < Q) (zL : ∀ y ∈ U, |S (f y) / Q - R y| ≤ delta) :
    |sSup (S '' (f '' U)) / Q - sSup (R '' U)| ≤ delta := by
  have hpoint (y : X) (hy : y ∈ U) : R y ≤ sSup (R '' U) :=
    le_csSup hR (mem_image_of_mem R hy)
  have j4 : ∀ z ∈ S '' (f '' U), z ≤ (sSup (R '' U) + delta) * Q := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    apply (div_le_iff₀ hQ).mp
    have h := (abs_le.mp (zL y hy)).2
    linarith [hpoint y hy]
  have hS : BddAbove (S '' (f '' U)) := ⟨_, j4⟩
  have hu : sSup (S '' (f '' U)) / Q ≤ sSup (R '' U) + delta :=
    (div_le_iff₀ hQ).mpr (csSup_le ((hU.image f).image S) j4)
  have hl : sSup (R '' U) ≤ sSup (S '' (f '' U)) / Q + delta := by
    apply csSup_le (hU.image R)
    rintro _ ⟨y, hy, rfl⟩
    have hvalue : S (f y) / Q ≤ sSup (S '' (f '' U)) / Q :=
      div_le_div_of_nonneg_right
        (le_csSup hS (mem_image_of_mem S (mem_image_of_mem f hy))) hQ.le
    have h := (abs_le.mp (zL y hy)).1
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem w7m (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (j : ℕ)
    (U : Set L.limit.rS.carrier) (hU : U.Nonempty)
    (hcompact : IsCompact (closure U)) (hUj : closure U ⊆ L.exhaustion.space j) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    Tendsto (fun k =>
      let f : L.limit.rS.carrier → cZ :=
        fun z => ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      aem (E.flow.metric (t (L.subsequence k)))
        (E.flow.connection (t (L.subsequence k))) (f '' U) /
          (afJ P E t x ht hR).scale (L.subsequence k)) atTop
      (𝓝 (aem (L.limit.flow.metric 0) (L.limit.flow.connection 0) U)) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have hcont : Continuous (L.limit.flow.connection 0).aF :=
    (Proofs.M09.b1D P.curvature (L.limit.flow.connection 0)).continuous
  have hbounded : BddAbove ((L.limit.flow.connection 0).aF '' U) :=
    (hcompact.bddAbove_image hcont.continuousOn).mono (image_mono subset_closure)
  apply Metric.tendsto_atTop.mpr
  intro delta hdelta
  obtain ⟨k₀, _, zL⟩ := itU
    P E t x ht hR L j (closure U) hcompact hUj (delta / 2) (by positivity)
  refine ⟨k₀, ?_⟩
  intro k hk
  let f : L.limit.rS.carrier → cZ :=
    fun z => ((L.embedding k).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  have hsup := w7l hU (L.limit.flow.connection 0).aF
    (E.flow.connection (t (L.subsequence k))).aF f hbounded
    (L.embedding k).iO (fun y hy => (zL k hk y (subset_closure hy)).le)
  have cQ := hsup.trans_lt (half_lt_self hdelta)
  have hsource : aem (L.limit.flow.metric 0)
      (L.limit.flow.connection 0) U =
        sSup ((L.limit.flow.connection 0).aF '' U) :=
    congrArg sSup (image_eq_range (L.limit.flow.connection 0).aF U).symm
  have htarget : aem (E.flow.metric (t (L.subsequence k)))
      (E.flow.connection (t (L.subsequence k))) (f '' U) =
        sSup ((E.flow.connection (t (L.subsequence k))).aF '' (f '' U)) :=
    congrArg sSup (image_eq_range
      (E.flow.connection (t (L.subsequence k))).aF (f '' U)).symm
  rw [Real.dist_eq]
  change |aem (E.flow.metric (t (L.subsequence k)))
      (E.flow.connection (t (L.subsequence k))) (f '' U) /
        (afJ P E t x ht hR).scale (L.subsequence k) -
          aem (L.limit.flow.metric 0) (L.limit.flow.connection 0) U| < delta
  rw [hsource, htarget]
  exact cQ
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => cZ
def xc7 {g₀ : k5}
    (E : agj g₀) (t epsilon : ℝ) (he : 0 < epsilon)
    {d : ℝ} {x : V} (N : ah5 d⁻¹ x) : Prop :=
  let Q := (E.flow.connection t).aF x
  let c := (Real.sqrt Q)⁻¹
  ∃ hc : 0 < c, c < 2 ∧ ∃ hcl : c * epsilon⁻¹ ≤ d⁻¹,
    ev1 E.atlas E.flow.metric epsilon t Q (Icc (-t * Q) 0)
      (N.dqm c epsilon⁻¹ hc (inv_pos.mpr he) hcl)
theorem xa2 {g₀ : k5}
    (E : agj g₀) {theta epsilon : ℝ}
    (lX : theta ∈ Ico 0 E.flow.base.lifetime) (he : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ d : ℝ, 0 < d → d ≤ delta →
      ∀ (x : V) (N : ah5 d⁻¹ x),
        ev1 E.atlas E.flow.metric d 0 1 (Icc 0 theta) N →
          ∀ t ∈ Icc 0 theta, xc7 E t epsilon he N := by
  classical
  have htone : theta < 1 := E.aNY ▸ lX.2
  obtain ⟨xc8, ddh, jg⟩ := xb7 htone he
  by_contra hnone
  push Not at hnone
  choose d hd jnk x N acg t ht hbad using fun k : ℕ =>
    hnone (min xc8 (1 / ((k : ℝ) + 1))) (lt_min ddh (by positivity))
  let Q (k : ℕ) := (E.flow.connection (t k)).aF (x k)
  let c (k : ℕ) := (Real.sqrt (Q k))⁻¹
  have cej (k : ℕ) : aiP (d k) (Icc 0 theta)
      (fun v => oP (E.flow.metric v) (N k).coordinate) := by
    simpa only [ev1, div_one, zero_add, one_mul] using acg k
  have b6x (k : ℕ) {v : ℝ} (hv : v ∈ Icc 0 theta) :
      acF (d k) v (oP (E.flow.metric v) (N k).coordinate) :=
    ⟨(cej k).1 v hv, (cej k).2.choose, (cej k).2.choose_spec.1,
      (cej k).2.choose_spec.2 v hv⟩
  have bXG (k : ℕ) := jg (d k) (hd k)
    ((jnk k).trans (min_le_left _ _)) (t k) (ht k)
    (E.flow.metric (t k)) (E.flow.connection (t k)) (x k) (N k) (b6x k (ht k))
  have dCO (k : ℕ) : 1 / 2 < Q k := (bXG k).1
  have gAP (k : ℕ) : Q k < 3 / (2 * (1 - theta)) := (bXG k).2.1
  have hQ (k : ℕ) : 0 < Q k := (by norm_num : (0 : ℝ) < 1 / 2).trans (dCO k)
  have hc (k : ℕ) : 0 < c k := (bXG k).2.2.1
  have bAO (k : ℕ) : c k < 2 := (bXG k).2.2.2.1
  have hcl (k : ℕ) : c k * epsilon⁻¹ ≤ (d k)⁻¹ := (bXG k).2.2.2.2.1
  have hdegree (k : ℕ) : ⌊epsilon⁻¹⌋₊ ≤ ⌊(d k)⁻¹⌋₊ := (bXG k).2.2.2.2.2
  let M k := (N k).dqm (c k) epsilon⁻¹ (hc k) (inv_pos.mpr he) (hcl k)
  let B (k : ℕ) (u : ℝ) : abl := fun z a b => Q k *
    oP (E.flow.metric (t k + u / Q k)) (M k).coordinate z a b
  have hH8 (k : ℕ) : ∃ u ∈ Icc (-t k * Q k) 0,
      ∃ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ ∧
        epsilon ^ 2 / 2 < ah1 u (B k u) ⌊epsilon⁻¹⌋₊ z := by
    by_contra hn
    push Not at hn
    apply hbad k
    refine ⟨hc k, bAO k, hcl k, ?_, epsilon ^ 2 / 2,
      by nlinarith only [sq_pos_of_pos he], ?_⟩
    · intro u _hu
      exact ewM _ (M k).coordinate epsilon
        (Q k) (M k).av5
    · exact hn
  choose u hu z hz yJ using hH8
  let H := 3 / (2 * (1 - theta))
  have xc9 (k : ℕ) : u k ∈ Icc (-theta * H) 0 := by
    have hprod : t k * Q k ≤ theta * H :=
      mul_le_mul (ht k).2 (gAP k).le (hQ k).le lX.1
    exact ⟨by linarith only [hprod, (hu k).1], (hu k).2⟩
  have xdb (k : ℕ) : (z k).2 ∈ Icc (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨(hz k).1.le, (hz k).2.le⟩
  obtain ⟨p₀, hp₀, phi, jw, hlim⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq
      (fun k => show (t k, u k, (z k).2) ∈
        Icc 0 theta ×ˢ (Icc (-theta * H) 0 ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹) from
          ⟨ht k, xc9 k, xdb k⟩)
  have bOp : Tendsto (t ∘ phi) atTop (𝓝 p₀.1) :=
    (continuous_fst.tendsto p₀).comp hlim
  have itT : Tendsto (u ∘ phi) atTop (𝓝 p₀.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto p₀).comp hlim
  have btU : Tendsto (fun k => (z (phi k)).2) atTop (𝓝 p₀.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto p₀).comp hlim
  have a6o : Tendsto d atTop (𝓝 0) :=
    squeeze_zero (fun k => (hd k).le)
      (fun k => (jnk k).trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hnormal := pz1 htone d t
    (fun k => E.flow.metric (t k)) (fun k => E.flow.connection (t k)) x N hd ht
    (fun k => b6x k (ht k)) a6o
  have dAl : Tendsto (Q ∘ phi) atTop (𝓝 (1 / (1 - p₀.1))) :=
    w9t htone (d ∘ phi) (t ∘ phi)
      (fun k => E.flow.metric (t (phi k))) (fun k => E.flow.connection (t (phi k)))
      (x ∘ phi) (fun k => N (phi k)) (fun k => hd (phi k)) (fun k => ht (phi k))
      (fun k => b6x (phi k) (ht (phi k))) (a6o.comp jw.tendsto_atTop)
      (hp₀.1.2.trans_lt htone) bOp
  have csA : Tendsto (c ∘ phi) atTop
      (𝓝 ((Real.sqrt (1 / (1 - p₀.1)))⁻¹)) :=
    ((Real.continuous_sqrt.tendsto _).comp dAl).inv₀
      (Real.sqrt_pos.mpr (one_div_pos.mpr (sub_pos.mpr (hp₀.1.2.trans_lt htone)))).ne'
  let v (k : ℕ) := t k + u k / Q k
  have hv (k : ℕ) : v k ∈ Icc 0 theta := (jRD (ht k) (hQ k) (hu k)).1
  have hunit (k : ℕ) : Q k * c k ^ 2 = 1 := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt (hQ k).le, mul_inv_cancel₀ (hQ k).ne']
  have xdc : Tendsto (fun k => Q (phi k) * (1 - v (phi k)) -
      (1 - u (phi k))) atTop (𝓝 0) := by
    have hh := (hnormal.comp jw.tendsto_atTop).sub_const 1
    simp only [sub_self] at hh
    apply hh.congr'
    exact Eventually.of_forall fun k =>
      (jRD (ht (phi k)) (hQ (phi k)) (hu (phi k))).2.symm
  have nQ := w9e (d ∘ phi) (u ∘ phi) (v ∘ phi)
    (Q ∘ phi) (c ∘ phi) (fun k => (z (phi k)).2)
    (fun k => E.flow.metric (v (phi k))) (x ∘ phi) (fun k => N (phi k)) epsilon he
    (fun k => hc (phi k)) (fun k => hcl (phi k)) (fun k => (z (phi k)).1)
    ⌊epsilon⁻¹⌋₊ (fun k => hd (phi k))
    (fun k => (by norm_num : (-1 : ℝ) ≤ 0).trans (hv (phi k)).1)
    (fun k => (hv (phi k)).2.trans_lt htone) (fun k => hz (phi k))
    (fun k => b6x (phi k) (hv (phi k))) (fun k => hdegree (phi k))
    (fun k => hunit (phi k)) (fun k => (hu (phi k)).2.trans_lt zero_lt_one)
    (hp₀.2.1.2.trans_lt zero_lt_one) (a6o.comp jw.tendsto_atTop) itT dAl csA
    btU xdc
  obtain ⟨k, hk⟩ := (nQ.eventually
    (eventually_lt_nhds (by positivity : (0 : ℝ) < epsilon ^ 2 / 2))).exists
  exact (not_lt_of_ge (yJ (phi k)).le) hk
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ah5
theorem w9J {length : ℝ} {center : cZ}
    (N : ah5 length center) {a : ℝ} (hal : a < length)
    (gamma : ℝ → cZ) (kN : Qg gamma (Icc 0 1))
    (hstart : gamma 0 ∈ N.coordinate '' (univ ×ˢ Ioo (-a) a))
    (j6 : gamma 1 ∉ N.carrier) :
    ∃ t ∈ Ioc (0 : ℝ) 1,
      (∀ s ∈ Icc 0 t, gamma s ∈ N.coordinate '' (univ ×ˢ Icc (-a) a)) ∧
      |(N.inverse (gamma t)).2| = a := by
  let U := N.coordinate '' (univ ×ˢ Ioo (-a) a)
  let K := N.coordinate '' (univ ×ˢ Icc (-a) a)
  have hU : IsOpen U := N.gGE hal.le
  have hK : IsClosed K := (N.lSv hal).isClosed
  have hUK : U ⊆ K := image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hKC : K ⊆ N.carrier := N.fWq hal
  have hzero : gamma 0 ∈ U := hstart
  let T := Icc (0 : ℝ) 1 ∩ gamma ⁻¹' Uᶜ
  have hT : Qd T := isCompact_Icc.of_isClosed_subset
    (kN.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl) inter_subset_left
  have hone : (1 : ℝ) ∈ T := ⟨⟨by norm_num, le_rfl⟩,
    fun h => j6 (hKC (hUK h))⟩
  obtain ⟨t, ht, hmin⟩ := hT.exists_isMinOn ⟨1, hone⟩ continuousOn_id
  have htpos : 0 < t := by
    by_contra h
    have heq : t = 0 := le_antisymm (le_of_not_gt h) ht.1.1
    exact ht.2 (heq ▸ hzero)
  have aeP : ∀ s ∈ Ico 0 t, gamma s ∈ U := by
    intro s hs
    by_contra h
    have cQ : t ≤ s := hmin ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, h⟩
    exact (not_lt_of_ge cQ) hs.2
  have ebX : gamma t ∈ K := by
    have hc : Qn gamma (Ico 0 t) t :=
      (kN t ht.1).mono (fun s hs => ⟨hs.1, hs.2.le.trans ht.1.2⟩)
    have hcl : t ∈ closure (Ico 0 t) := by
      rw [closure_Ico htpos.ne]
      exact ⟨htpos.le, le_rfl⟩
    exact hK.closure_eq ▸ hc.mem_closure hcl (fun s hs => hUK (aeP s hs))
  refine ⟨t, ⟨htpos, ht.1.2⟩, ?_, N.lSw hal ebX ht.2⟩
  intro s hs
  rcases hs.2.eq_or_lt with rfl | hst
  · exact ebX
  · exact hUK (aeP s ⟨hs.1, hst⟩)
end PoincareMT.ah5
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
private theorem pAV
    {M N : Type*} [Qa M] [Qf V M] [Qh (𝓡 3) ∞ M]
    [Qa N] [Qf V N] [Qh (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 N) (F : M → N) (f : V → M) (q : M) (p v w : V)
    (hp : f p ∈ (extChartAt (𝓡 3) q).source)
    (hF : ContMDiffAt (𝓡 3) (𝓡 3) ∞ F (f p))
    (hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f p) :
    g.c7 (F ∘ f) p v w =
      ∑ a : Fin 3, ∑ b : Fin 3,
        g.c7 (F ∘ (extChartAt (𝓡 3) q).symm) (extChartAt (𝓡 3) q (f p))
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) *
        (fderiv ℝ (extChartAt (𝓡 3) q ∘ f) p v) a *
        (fderiv ℝ (extChartAt (𝓡 3) q ∘ f) p w) b := by
  have hFd := mfderiv_comp p (hF.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have hFv (z : V) : mfderiv (𝓡 3) (𝓡 3) (F ∘ f) p z =
      mfderiv (𝓡 3) (𝓡 3) F (f p) (mfderiv (𝓡 3) (𝓡 3) f p z) :=
    congrArg (fun A : V →L[ℝ] V => A z) hFd
  let c := extChartAt (𝓡 3) q
  have hsource : f p ∈ (chartAt V q).source := by
    rwa [← extChartAt_source (I := 𝓡 3)]
  have hc := contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) hsource
  have hd := mfderiv_comp p (hc.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have d7 := g.jRn F q hp hF
    (mfderiv (𝓡 3) (𝓡 3) f p v) (mfderiv (𝓡 3) (𝓡 3) f p w)
  let A := g.c7 (F ∘ c.symm) (c (f p))
  let u := fderiv ℝ (c ∘ f) p v
  let z := fderiv ℝ (c ∘ f) p w
  have hv : mfderiv (𝓡 3) (𝓡 3) c (f p)
      (mfderiv (𝓡 3) (𝓡 3) f p v) = u :=
    (congrArg (fun B : V →L[ℝ] V => B v) hd).symm
  have hw : mfderiv (𝓡 3) (𝓡 3) c (f p)
      (mfderiv (𝓡 3) (𝓡 3) f p w) = z :=
    (congrArg (fun B : V →L[ℝ] V => B w) hd).symm
  rw [hv, hw] at d7
  refine (congrArg₂ (fun a b : V => g.inner (F (f p)) a b) (hFv v) (hFv w)).trans
    (d7.symm.trans ?_)
  have he (y : V) : ∑ a : Fin 3, y a • EuclideanSpace.basisFun (Fin 3) ℝ a = y := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
  change A u z = ∑ a : Fin 3, ∑ b : Fin 3,
    A (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) * u a * z b
  calc
    A u z = A (∑ a : Fin 3, u a • EuclideanSpace.basisFun (Fin 3) ℝ a)
      (∑ b : Fin 3, z b • EuclideanSpace.basisFun (Fin 3) ℝ b) := by rw [he, he]
    _ = _ := by
      simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
private theorem xdr
    (psi : V → V) (adQ : ℕ → V) (p v w : V)
    (A : ℕ → V → Fin 3 → Fin 3 → ℝ) (r : ℕ)
    (hp : Tendsto adQ atTop (𝓝 p))
    (hs : Qp ℝ ∞ psi p) (hseq : ∀ k, Qp ℝ ∞ psi (adQ k))
    (hA : ∀ a b : Fin 3, ∀ᶠ k in atTop,
      Qp ℝ ∞ (fun y => A k y a b) (psi (adQ k)))
    (nQ : ∀ m ≤ r, ∀ a b : Fin 3,
      Tendsto (fun k => iteratedFDeriv ℝ m (fun y => A k y a b) (psi (adQ k)))
        atTop (𝓝 0)) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y : V =>
      ∑ a : Fin 3, ∑ b : Fin 3,
        A k (psi y) a b * (fderiv ℝ psi y v) a * (fderiv ℝ psi y w) b) (adQ k))
      atTop (𝓝 0) := by
  let W (u : V) (a : Fin 3) (y : V) := (fderiv ℝ psi y u) a
  have hW {y : V} (hy : Qp ℝ ∞ psi y) (u : V) (a : Fin 3) :
      Qp ℝ ∞ (W u a) y := by
    have hd : Qp ℝ ∞ (fun z => fderiv ℝ psi z u) y :=
      (hy.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact (EuclideanSpace.proj a).contDiff.contDiffAt.comp y hd
  have eLn (m : ℕ) (u : V) (a : Fin 3) :
      Tendsto (fun k => iteratedFDeriv ℝ m (W u a) (adQ k)) atTop
        (𝓝 (iteratedFDeriv ℝ m (W u a) p)) :=
    ((hW hs u a).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top (a := (m : ℕ∞)))).tendsto.comp hp
  have aad (m : ℕ) : Tendsto (fun k => iteratedFDeriv ℝ m psi (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m psi p)) :=
    (hs.continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top (a := (m : ℕ∞)))).tendsto.comp hp
  let H (k : ℕ) (a b : Fin 3) (y : V) := A k (psi y) a b * W v a y * W w b y
  have hH (a b : Fin 3) : ∀ᶠ k in atTop, Qp ℝ ∞ (H k a b) (adQ k) :=
    (hA a b).mono fun k hk => ((hk.comp (adQ k) (hseq k)).mul
      (hW (hseq k) v a)).mul (hW (hseq k) w b)
  have hlim (a b : Fin 3) :
      Tendsto (fun k => iteratedFDeriv ℝ r (H k a b) (adQ k)) atTop (𝓝 0) := by
    have hcomp (m : ℕ) (hm : m ≤ r) :
        Tendsto (fun k => iteratedFDeriv ℝ m (fun y => A k (psi y) a b) (adQ k))
          atTop (𝓝 0) := by
      have h := itu m hs
        (contDiffAt_const (c := (0 : ℝ))) (Eventually.of_forall hseq) (hA a b)
        (fun n _ => aad n) (fun n hn => by
          simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using nQ n (hn.trans hm) a b)
      simpa only [Function.comp_def, iteratedFDeriv_fun_zero, Pi.zero_apply] using h
    have fO (m : ℕ) (hm : m ≤ r) :
        Tendsto (fun k => iteratedFDeriv ℝ m
          (fun y => A k (psi y) a b * W v a y) (adQ k)) atTop (𝓝 0) := by
      have h := fmc
        (f₀ := fun _ => (0 : ℝ)) (g₀ := W v a) m contDiffAt_const (hW hs v a)
        ((hA a b).mono fun k hk => hk.comp (adQ k) (hseq k))
        (Eventually.of_forall fun k => hW (hseq k) v a)
        (fun n hn => by
          simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, Function.comp_def] using
            hcomp n (hn.trans hm))
        (fun n _ => eLn n v a)
      simpa only [zero_mul, iteratedFDeriv_fun_zero, Pi.zero_apply, Function.comp_def] using h
    have h := fmc
      (f₀ := fun _ => (0 : ℝ)) (g₀ := W w b) r contDiffAt_const (hW hs w b)
      ((hA a b).mono fun k hk => (hk.comp (adQ k) (hseq k)).mul (hW (hseq k) v a))
      (Eventually.of_forall fun k => hW (hseq k) w b)
      (fun m hm => by
        simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, Function.comp_def] using fO m hm)
      (fun m _ => eLn m w b)
    simpa only [H, zero_mul, iteratedFDeriv_fun_zero, Pi.zero_apply, Function.comp_def] using h
  have hsum := tendsto_finsetSum Finset.univ (fun a _ =>
    tendsto_finsetSum Finset.univ (fun b _ => hlim a b))
  simp only [Finset.sum_const_zero] at hsum
  apply hsum.congr'
  have bFk : ∀ᶠ k in atTop, ∀ a b : Fin 3, Qp ℝ ∞ (H k a b) (adQ k) :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => hH a b
  filter_upwards [bFk] with k hk
  symm
  change iteratedFDeriv ℝ r (fun y => ∑ a : Fin 3, ∑ b : Fin 3, H k a b y) (adQ k) = _
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
  rw [iteratedFDeriv_fun_sum_apply (fun a _ =>
    (ContDiffAt.sum (fun b _ => hk a b)).of_le hr)]
  exact Finset.sum_congr rfl (fun a _ =>
    iteratedFDeriv_fun_sum_apply (fun b _ => (hk a b).of_le hr))
namespace aiF
theorem xds
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (coordinate : V → L.limit.rS.carrier)
      (_hc : ContMDiff (𝓡 3) (𝓡 3) ∞ coordinate)
      (adQ : ℕ → V) (p : V) (_hp : Tendsto adQ atTop (𝓝 p))
      (c : L.limit.rS.carrier)
      (_hc₀ : coordinate p ∈ (extChartAt (𝓡 3) c).source)
      (_hcseq : ∀ k, coordinate (adQ k) ∈ (extChartAt (𝓡 3) c).source)
      (j : ℕ) (K : Set (ℝ × V)) (_hK : IsCompact K)
      (_hKU : K ⊆ {p | p ∈ aXr L.limit c ∧
        (extChartAt (𝓡 3) c).symm p.2 ∈ L.exhaustion.space j})
      (sigma : ℕ → ℕ) (_hsigma : Tendsto sigma atTop atTop)
      (_hpoints : ∀ k, (0, extChartAt (𝓡 3) c (coordinate (adQ k))) ∈ K)
      (r : ℕ) (v w : V),
      let F (k : ℕ) (z : L.limit.rS.carrier) :=
        ((L.embedding (sigma k)).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩ z).val
      let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence (sigma k))
      Tendsto (fun k => iteratedFDeriv ℝ r (fun y : V =>
        Q k * (E.flow.metric (t (L.subsequence (sigma k)))).c7
          (F k ∘ coordinate) y v w -
        (L.limit.flow.metric 0).c7 coordinate y v w) (adQ k))
          atTop (𝓝 0) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro coordinate jU adQ p hp c hc₀ dUn j K hK hKU sigma oO aAW r v w
  let F (k : ℕ) (z : L.limit.rS.carrier) :=
    ((L.embedding (sigma k)).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩ z).val
  let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence (sigma k))
  let psi : V → V := extChartAt (𝓡 3) c ∘ coordinate
  let A (k : ℕ) (y : V) (i j : Fin 3) :=
    bGk E.flow.base.flow L.limit.rS
      (t (L.subsequence (sigma k))) (Q k) (F k) c i j (0, y) -
    d5.ahT L.limit.carrier c
      (fun s z v w => (L.limit.flow.metric s).inner z v w) i j (0, y)
  have aad {y : V} (hy : coordinate y ∈ (extChartAt (𝓡 3) c).source) :
      ContDiffAt ℝ ∞ psi y := by
    have lC : coordinate y ∈ (chartAt V c).source := by
      rwa [← extChartAt_source (I := 𝓡 3)]
    exact ((contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) lC).comp y (jU y)).contDiffAt
  have adh (i j' : Fin 3) :
      (∀ᶠ k in atTop, ContDiffAt ℝ ∞ (fun y => A k y i j') (psi (adQ k))) ∧
      ∀ m : ℕ, Tendsto
        (fun k => iteratedFDeriv ℝ m (fun y => A k y i j') (psi (adQ k))) atTop (𝓝 0) :=
    lSg P E t x ht hR L c j i j' K hK hKU sigma oO
      (fun k => (0, psi (adQ k))) aAW
  have hlim := xdr psi adQ p v w A r hp (aad hc₀)
    (fun k => aad (dUn k)) (fun i j' => (adh i j').1)
    (fun m _ i j' => (adh i j').2 m)
  apply hlim.congr'
  filter_upwards [oO.eventually (eventually_ge_atTop j)] with k hk
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time (sigma k)) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩
  have htime : t (L.subsequence (sigma k)) + 0 / Q k ∈ Ico 0 E.flow.base.lifetime :=
    ((L.embedding (sigma k)).forward 0 hzero L.limit.base).property
  have hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (F k) (L.exhaustion.space (sigma k)) :=
    (ase htime).contMDiff.comp_contMDiffOn
      ((L.embedding (sigma k)).aa6 0 hzero)
  have hyj : coordinate (adQ k) ∈ L.exhaustion.space j := by
    have hy := (hKU (aAW k)).2
    rwa [(extChartAt (𝓡 3) c).left_inv (dUn k)] at hy
  have it3 := (jU (adQ k)).continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓡 3) c).mem_nhds (dUn k))
  have fWs := (jU (adQ k)).continuousAt.preimage_mem_nhds
    ((L.exhaustion.ak0 (sigma k)).mem_nhds
      (L.exhaustion.avu hk hyj))
  have acP : (fun y : V =>
      Q k * (E.flow.metric (t (L.subsequence (sigma k)))).c7
        (F k ∘ coordinate) y v w -
      (L.limit.flow.metric 0).c7 coordinate y v w) =ᶠ[𝓝 (adQ k)]
      (fun y => ∑ i : Fin 3, ∑ j' : Fin 3, A k (psi y) i j' *
        (fderiv ℝ psi y v) i * (fderiv ℝ psi y w) j') := by
    filter_upwards [it3, fWs] with y hyC hyF
    have hfo := hF.contMDiffAt ((L.exhaustion.ak0 (sigma k)).mem_nhds hyF)
    have fO := pAV
      (E.flow.metric (t (L.subsequence (sigma k)))) (F k) coordinate c y v w hyC hfo (jU y)
    have kJ := pAV
      (L.limit.flow.metric 0) id coordinate c y v w hyC contMDiffAt_id (jU y)
    have hcoef (i j' : Fin 3) : A k (psi y) i j' =
        Q k * (E.flow.metric (t (L.subsequence (sigma k)))).c7
          (F k ∘ (extChartAt (𝓡 3) c).symm) (psi y)
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j') -
        (L.limit.flow.metric 0).c7 (extChartAt (𝓡 3) c).symm (psi y)
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j') := by
      have hinv : (extChartAt (𝓡 3) c).symm (psi y) = coordinate y :=
        (extChartAt (𝓡 3) c).left_inv hyC
      have nT := ewH E.flow.base.flow
        L.limit.rS (t (L.subsequence (sigma k))) (Q k) (F k) c i j'
        (0, psi y) ((extChartAt (𝓡 3) c).map_source hyC) (hinv.symm ▸ hfo)
      simp only [zero_div, add_zero] at nT
      exact congrArg (fun z : ℝ => z -
        (L.limit.flow.metric 0).c7 (extChartAt (𝓡 3) c).symm (psi y)
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j')) nT
    refine (congrArg₂ (fun a b : ℝ => Q k * a - b) fO kJ).trans ?_
    simp_rw [hcoef]
    simp only [Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      psi, Function.comp_def, id_eq]
  exact ((acP.iteratedFDeriv ℝ r).self_of_nhds).symm
end aiF
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.lN.aiF
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem w8v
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
    ∀ (coordinate : e8 → L.limit.rS.carrier)
      (U : Set e8) (_hU : IsOpen U)
      (_hc : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate U)
      (q : ℕ → aZ) (s : ℕ → ℝ) (_hp : ∀ k, (q k, s k) ∈ U)
      (c : L.limit.rS.carrier)
      (_hcseq : ∀ k, coordinate (q k, s k) ∈ (extChartAt (𝓡 3) c).source)
      (j : ℕ) (K : Set (ℝ × E3)) (_hK : IsCompact K)
      (_hKU : K ⊆ {p | p ∈ aXr L.limit c ∧
        (extChartAt (𝓡 3) c).symm p.2 ∈ L.exhaustion.space j})
      (sigma : ℕ → ℕ) (_hsigma : Tendsto sigma atTop atTop) (u : ℕ → ℝ)
      (_hpoints : ∀ k, (u k, extChartAt (𝓡 3) c (coordinate (q k, s k))) ∈ K)
      (r : ℕ) (a b : Fin 3)
      (_hjets : akd (r + 1)
        (fun (k : ℕ) (y : n6) =>
          extChartAt (𝓡 3) c (coordinate ((chartAt E2 (q k)).symm y.1, y.2)))
        (fun k => (0, s k))),
      let F (k : ℕ) (z : L.limit.rS.carrier) :=
        ((L.embedding (sigma k)).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩ z).val
      let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence (sigma k))
      Tendsto (fun k => iteratedFDeriv ℝ r (fun y : n6 =>
        vh (fun z v w => Q k *
          oP (E.flow.metric (t (L.subsequence (sigma k)) + u k / Q k))
            (F k ∘ coordinate) z v w) (chartAt E2 (q k)) y a b -
        vh
          (oP (L.limit.flow.metric (u k)) coordinate)
          (chartAt E2 (q k)) y a b) (0, s k)) atTop (𝓝 0) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro coordinate U hU jU q s hp c dUn j K hK hKU sigma oO u aAW r a b qO
  let F (k : ℕ) (z : L.limit.rS.carrier) :=
    ((L.embedding (sigma k)).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩ z).val
  let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence (sigma k))
  let H : e8 → E3 := extChartAt (𝓡 3) c ∘ coordinate
  let psi (k : ℕ) (y : n6) := H ((chartAt E2 (q k)).symm y.1, y.2)
  let A (k : ℕ) (y : E3) (i j : Fin 3) :=
    bGk E.flow.base.flow L.limit.rS
      (t (L.subsequence (sigma k))) (Q k) (F k) c i j (u k, y) -
    d5.ahT L.limit.carrier c
      (fun s z v w => (L.limit.flow.metric s).inner z v w) i j (u k, y)
  have hcenter (k : ℕ) : (chartAt E2 (q k)).symm 0 = q k := by
    have h := (chartAt E2 (q k)).left_inv (mem_chart_source E2 (q k))
    rwa [aLa] at h
  have it1 (k : ℕ) : psi k (0, s k) = H (q k, s k) := by
    simp only [psi, hcenter]
  have aad (k : ℕ) : ContDiffAt ℝ ∞ (psi k) (0, s k) := by
    have lC : coordinate (q k, s k) ∈ (chartAt E3 c).source := by
      rw [← extChartAt_source (I := 𝓡 3)]
      exact dUn k
    have hh := (contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) lC).comp (q k, s k)
      (jU.contMDiffAt (hU.mem_nhds (hp k)))
    have hh' : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ H
        ((chartAt E2 (q k)).symm 0, s k) := by
      rw [hcenter]
      exact hh
    exact (hh'.comp (0, s k) (fWf (q k) (0, s k))).contDiffAt
  have adh (i j' : Fin 3) :
      (∀ᶠ k in atTop, ContDiffAt ℝ ∞ (fun y => A k y i j') (H (q k, s k))) ∧
      ∀ m : ℕ, Tendsto (fun k => iteratedFDeriv ℝ m (fun y => A k y i j') (H (q k, s k)))
        atTop (𝓝 0) :=
    lSg P E t x ht hR L c j i j' K hK hKU sigma oO
      (fun k => (u k, H (q k, s k))) aAW
  have hlim := w8w psi
    (fun k => (0, s k)) (oK a) (oK b)
    A r aad qO
    (fun i j' => by simpa only [it1] using (adh i j').1)
    (fun m _ i j' => by simpa only [it1] using (adh i j').2 m)
  apply hlim.congr'
  filter_upwards [oO.eventually (eventually_ge_atTop j)] with k hk
  have fWr : (0 : ℝ) ∈ Icc (-L.exhaustion.time (sigma k)) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩
  have htime : t (L.subsequence (sigma k)) + 0 / Q k ∈ Ico 0 E.flow.base.lifetime :=
    ((L.embedding (sigma k)).forward 0 fWr L.limit.base).property
  have hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (F k) (L.exhaustion.space (sigma k)) :=
    (ase htime).contMDiff.comp_contMDiffOn
      ((L.embedding (sigma k)).aa6 0 fWr)
  let pref (y : n6) := ((chartAt E2 (q k)).symm y.1, y.2)
  let phi : n6 → L.limit.rS.carrier := coordinate ∘ pref
  have hpref : pref (0, s k) = (q k, s k) := by simp only [pref, hcenter]
  have it2 : phi (0, s k) = coordinate (q k, s k) := congrArg coordinate hpref
  have lSA : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate (pref (0, s k)) :=
    hpref.symm ▸ jU.contMDiffAt (hU.mem_nhds (hp k))
  have jw : ContMDiffAt 𝓘(ℝ, n6) (𝓡 3) ∞ phi (0, s k) :=
    lSA.comp (0, s k) (fWf (q k) (0, s k))
  have hyj : coordinate (q k, s k) ∈ L.exhaustion.space j := by
    have hy := (hKU (aAW k)).2
    rwa [(extChartAt (𝓡 3) c).left_inv (dUn k)] at hy
  have b0m := (fWf (q k) (0, s k)).continuousAt.preimage_mem_nhds
    (hU.mem_nhds (by
      change pref (0, s k) ∈ U
      rw [hpref]
      exact hp k))
  have it3 := jw.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓡 3) c).mem_nhds (it2.symm ▸ dUn k))
  have fWs := jw.continuousAt.preimage_mem_nhds
    ((L.exhaustion.ak0 (sigma k)).mem_nhds
      (it2.symm ▸ L.exhaustion.avu hk hyj))
  have acP : (fun y : n6 =>
      vh (fun z v w => Q k *
        oP (E.flow.metric (t (L.subsequence (sigma k)) + u k / Q k))
          (F k ∘ coordinate) z v w) (chartAt E2 (q k)) y a b -
      vh (oP (L.limit.flow.metric (u k)) coordinate)
        (chartAt E2 (q k)) y a b) =ᶠ[𝓝 (0, s k)]
      (fun y => ∑ i : Fin 3, ∑ j' : Fin 3, A k (psi k y) i j' *
        (fderiv ℝ (psi k) y (oK a)) i *
        (fderiv ℝ (psi k) y (oK b)) j') := by
    filter_upwards [b0m, it3, fWs] with y hyU hyC hyF
    have hco := jU.contMDiffAt (hU.mem_nhds hyU)
    have hfo := hF.contMDiffAt ((L.exhaustion.ak0 (sigma k)).mem_nhds hyF)
    have fO := jRs
      (E.flow.metric (t (L.subsequence (sigma k)) + u k / Q k)) (F k) coordinate
      (q k) c y a b hyC hfo hco
    have kJ := jRs
      (L.limit.flow.metric (u k)) id coordinate (q k) c y a b hyC contMDiffAt_id hco
    have hcoef (i j' : Fin 3) : A k (psi k y) i j' =
        Q k * (E.flow.metric (t (L.subsequence (sigma k)) + u k / Q k)).c7
          (F k ∘ (extChartAt (𝓡 3) c).symm) (psi k y)
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j') -
        (L.limit.flow.metric (u k)).c7 (extChartAt (𝓡 3) c).symm (psi k y)
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j') := by
      have hinv : (extChartAt (𝓡 3) c).symm (psi k y) = phi y :=
        (extChartAt (𝓡 3) c).left_inv hyC
      have nT := ewH
        E.flow.base.flow L.limit.rS
        (t (L.subsequence (sigma k))) (Q k) (F k) c i j' (u k, psi k y)
        ((extChartAt (𝓡 3) c).map_source hyC) (hinv.symm ▸ hfo)
      exact congrArg (fun z : ℝ => z -
        (L.limit.flow.metric (u k)).c7 (extChartAt (𝓡 3) c).symm (psi k y)
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j')) nT
    change Q k * vh
      (oP (E.flow.metric (t (L.subsequence (sigma k)) + u k / Q k))
        (F k ∘ coordinate)) (chartAt E2 (q k)) y a b -
        vh
          (oP (L.limit.flow.metric (u k)) coordinate)
          (chartAt E2 (q k)) y a b = _
    refine (congrArg₂ (fun v w : ℝ => Q k * v - w) fO kJ).trans ?_
    simp_rw [hcoef]
    simp only [Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      psi, H, Function.comp_def, id_eq]
    rfl
  exact ((acP.iteratedFDeriv ℝ r).eq_of_nhds).symm
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
open abq ah8
variable {n : ℕ} {M : Type u} [Qa M]
  [Qf (Qb ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
theorem sNm
    (g : RiemannianMetric n M) (f : ℕ → aZ → M)
    (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j)) {B : ℝ}
    (hbound : ∀ j p, 2 * aPv g (f j) p ≤ B) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ j p,
      let v := fun z => f j ((chartAt aW p).symm (s • z))
      (∀ z, 2 * agl g v z / alG (s • z) ∈ Icc 0 1) ∧
        ∀ z, agl g v z ≤ 1 / 2 := by
  let A := max B 1
  let s := (Real.sqrt A)⁻¹
  have hA : 1 ≤ A := le_max_right _ _
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hA0)
  have hs1 : s ≤ 1 := (inv_le_one₀ (Real.sqrt_pos.mpr hA0)).mpr (by
    simpa using Real.sqrt_le_sqrt hA)
  have hnorm : s ^ 2 * A = 1 := by
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt hA0.le, inv_mul_cancel₀ hA0.ne']
  refine ⟨s, hs, hs1, ?_⟩
  intro j p v
  have hq (z : aW) : 2 * agl g v z / alG (s • z) =
      s ^ 2 * (2 * aPv g (f j) ((chartAt aW p).symm (s • z))) := by
    rw [nTA g ((hf j).of_le (by simp)) p s z]
    field_simp [(buW.2 (s • z)).ne']
  have j4 (z : aW) :
      2 * agl g v z / alG (s • z) ≤ 1 := by
    rw [hq]
    exact (mul_le_mul_of_nonneg_left ((hbound j _).trans (le_max_left _ _))
      (sq_nonneg s)).trans_eq hnorm
  refine ⟨fun z => ⟨?_, j4 z⟩, fun z => ?_⟩
  · exact div_nonneg (mul_nonneg (by norm_num) (ckr g v z))
      (buW.2 _).le
  · have aaY : alG (s • z) ≤ 1 := by
      unfold alG
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg ‖s • z‖]
    have hh := (div_le_iff₀ (buW.2 (s • z))).mp (j4 z)
    nlinarith
theorem sNn [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M)
    (regular : fDZ g)
    (equation : ∀ (p : M) (u : aW → E) (V : Fin 2 → aW → E)
      (center : aW) (radius : ℝ),
      aRJ g p 1 u V center radius → ContDiffAt ℝ ∞ u center →
      ∑ i : Fin 2, aco
        (aaZ (g.c7 (extChartAt (𝓡 n) p).symm)) u
        (fun y => fderiv ℝ u y (e i)) (e i) center = 0)
    {d : ℕ} (obs : M → EuclideanSpace ℝ (Fin d))
    (auN : ContMDiff (𝓡 n) (𝓡 d) ∞ obs) (hemb : IsClosedEmbedding obs)
    (yA : aKE (n := n) obs)
    (alpha : ℕ → ℝ) (f : ℕ → aZ → M)
    (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (ha : Tendsto alpha atTop (𝓝 1)) (har : ∀ j, 1 ≤ alpha j ∧ alpha j ≤ 2)
    (heq : ∀ j, dxD g (alpha j) (f j))
    (f0 : C(aZ, M))
    (hlim : Tendsto (fun j => (⟨f j, (hf j).continuous⟩ : C(aZ, M))) atTop (𝓝 f0))
    {I s : ℝ} (ajC : Tendsto (fun j => aOV g (f j)) atTop (𝓝 I))
    (hs : 0 < s) (hs1 : s ≤ 1) (p : aZ)
    (hq : ∀ j z, 2 * agl g
      (fun y => f j ((chartAt aW p).symm (s • y))) z / alG (s • z) ∈ Icc 0 1)
    (zQ : ∀ j z, agl g
      (fun y => f j ((chartAt aW p).symm (s • y))) z ≤ 1 / 2) :
    let v := fun z => f0 ((chartAt aW p).symm (s • z))
    ContMDiff (𝓡 2) (𝓡 n) ∞ v ∧ enL g v ∧
      Integrable (agl g v) ∧ (∫ z, agl g v z) ≤ I := by
  intro v
  let fj := fun j z => f j ((chartAt aW p).symm (s • z))
  have hfj (j : ℕ) : ContMDiff (𝓡 2) (𝓡 n) ∞ (fj j) :=
    (hf j).comp ((aTh p).comp (contDiff_id.const_smul s).contMDiff)
  obtain ⟨v0, k, hv0, hk, bOj, ae5, hderiv⟩ :=
    nUn g obs auN hemb yA alpha f hf ha har heq
      (fun _ => p) (fun _ => s) (fun _ => ⟨hs, hs1⟩) zQ
  have aap : (v0 : aW → M) = v := by
    funext z
    have h1 := (continuous_eval_const z).tendsto v0 |>.comp bOj
    have hev := (continuous_eval_const ((chartAt aW p).symm (s • z))).tendsto f0
    have h2 := hev.comp (hlim.comp hk.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  have aaj (a : aW) := nTE g obs auN yA
    (alpha ∘ k) (f ∘ k) (fun j => hf (k j)) (ha.comp hk.tendsto_atTop)
    (fun j => har (k j)) (fun j => heq (k j)) (fun _ => p) (fun _ => s)
    (fun _ => ⟨hs, hs1⟩) tendsto_const_nhds v0 hv0 bOj ae5 hderiv
    (fun j z => zQ (k j) z) (fun j z => hq (k j) z) a
  obtain ⟨hvs, hvh⟩ := nTI g regular equation obs v0 aaj
  have fEc : Tendsto (fun j => ∫ z, agl g (fj (k j)) z) atTop (𝓝 I) := by
    have ht := ajC.comp hk.tendsto_atTop
    have he (j : ℕ) := (jhv g ((hf (k j)).of_le (by simp)) p hs).2
    simpa only [Function.comp_def, fj, he] using ht
  obtain ⟨hfin, hb⟩ := nTK g obs (auN.of_le (by simp)) hemb yA
    (fun j => fj (k j)) v0 (fun j => (hfj (k j)).of_le (by simp)) hv0
    ae5 hderiv (fun j => (jhv g ((hf (k j)).of_le (by simp)) p hs).1) fEc
  rw [aap] at hvs hvh hfin hb
  exact ⟨hvs, hvh, hfin, hb⟩
end PoincareMT.q6
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
section zrT
variable {E : Type*} [Qe E] [Qi ℝ E] [CompleteSpace E]
end zrT
theorem u4D
    (bvI : ao8.{u} n)
    (v8 : ao8.{0} n)
    (D : arj F S)
    (T : a83)
    (cover : b08 F T) :
    dnn D := by
  have hR := zrU bvI v8 D cover
  have m5 := zrV D hR
  exact zrQ bvI v8 D cover
    hR m5 (zrW D m5)
    (zrX D hR)
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Function Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp adw Poincare.Geometry.Manifold
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "IP" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qc E2 S2}
private theorem zOT
    (data : ayn M P p e) (i : Fin 3)
    (j8 : ∀ x ∈ sphere (0 : E2) 1,
      inner Real (M.v : E3) (data.toalJ.aa7 (data.am9 i x)) =
        data.ends.adT) :
    ∃ ε : Real, 0 < ε ∧ ∃ T : Qc (S1 × Real) S2,
      Qj IP (𝓡 2) ∞ T T.source ∧
      Qj (𝓡 2) IP ∞ T.symm T.target ∧
      univ ×ˢ Icc (data.ends.adT - ε) (data.ends.adT + ε) ⊆ T.source ∧
      (∀ q z, z ∈ Icc (data.ends.adT - ε) (data.ends.adT + ε) →
        inner Real (M.v : E3) (data.toalJ.aa7 (T (q, z))) = z) ∧
      range (fun q : S1 => T (q, data.ends.adT)) = data.am9 i '' sphere (0 : E2) 1 ∧
      ∀ q z, z ∈ Ioo (data.ends.adT - ε) data.ends.adT →
        T (q, z) ∈ data.am9 i '' ball (0 : E2) 1 := by
  obtain ⟨h, b, q, C, aAg, _, _, _, fq, _, _, _, _, _, _, _, _,
      ρ, hρ, hρb, _, acg⟩ := qxt data i
  have aRQ : h = (fun q : S2 => inner Real (M.v : E3)
      (data.toalJ.aa7 q)) ∧ b = data.ends.adT :=
    aAg.resolve_right (by
      rintro ⟨hh, hb⟩
      let x : E2 := EuclideanSpace.single 0 1
      have hx : x ∈ sphere (0 : E2) 1 := by simp [x]
      have hu := fq x hx
      rw [hh, hb] at hu
      change -inner Real (M.v : E3)
        (data.toalJ.aa7 (data.am9 i x)) = -data.ends.adM at hu
      exact data.ends.bwz.ne ((j8 x hx).symm.trans (neg_injective hu)))
  rcases aRQ with ⟨rfl, rfl⟩
  obtain ⟨δ, hδ, T, hTs, hT, hTi, hTh, _, _, _, hTc, bwA⟩ := acg ρ ⟨hρ, le_rfl⟩
  let c := inner Real (M.v : E3) (data.toalJ.aa7 q) + ρ ^ 2
  let ε := min (δ / 2) ((data.ends.adT - c) / 2)
  have hε : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hρb))
  have heδ : ε ≤ δ / 2 := min_le_left _ _
  have hec : ε ≤ (data.ends.adT - c) / 2 := min_le_right _ _
  have hsub : Icc (data.ends.adT - ε) (data.ends.adT + ε) ⊆
      Ioo (c - δ) (data.ends.adT + δ) := by
    intro z hz
    constructor <;> linarith [hz.1, hz.2]
  refine ⟨ε, hε, T, hT, hTi, ?_, fun q z hz => hTh q z (hsub hz), hTc, ?_⟩
  · intro z hz
    rw [hTs]
    exact ⟨hz.1, hsub hz.2⟩
  · intro q z hz
    exact bwA q z ⟨by linarith [hz.1], hz.2⟩
theorem zOU
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real)
    (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (E F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (aRv : ∀ y, inner Real (M.v : E3) (E y) = inner Real (M.v : E3) y)
    (cUB : ∀ D ∈ data.ends.caps, EqOn (E ∘ g) g (D.chart '' closedBall (0 : E2) 1))
    (brA : EqOn F id data.toalJ.aqh)
    (bkx : ∀ q : S2, F (H (data.toalJ.flatten (g q))) =
      data.toalJ.flatten (E (g q)))
    (btA : ∀ i, ∃ U : Set E3, IsOpen U ∧
      (fun x => data.toalJ.aa7 (data.am9 i x)) ''
        sphere (0 : E2) 1 ⊆ U ∧
      (E '' range g) ∩ U =
        (data.toalJ.aa7 '' sphere (0 : E3) 1) ∩ U) :
    ∃ r δ : Real, 0 < r ∧ 0 < δ ∧ δ < r ∧
    ∃ Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
    ∃ C : data.ends.aE1 → Qc (S1 × Real) S2,
      (∀ y, inner Real (M.v : E3) (Q y) = inner Real (M.v : E3) y) ∧
      (∃ S : Set E3, Qd S ∧ ∀ y ∉ S, Q y = y) ∧
      EqOn Q id {y | inner Real (M.v : E3) y = data.ends.adT} ∧
      (∀ D ∈ data.ends.caps, EqOn (Q ∘ E ∘ g) g (D.chart '' closedBall (0 : E2) 1)) ∧
      (∀ j, (C j).source = univ ×ˢ Ioo (-r) r) ∧
      (∀ j q z, z ∈ Ioo (-r) r →
        Q (data.toalJ.aa7 (C j (q, z))) =
          (data.ends.adT + z) • (M.v : E3) +
            ((Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
              (data.toalJ.aa7 (C j (q, 0))) : E3)) ∧
      (∀ j, range (fun q : S1 => C j (q, 0)) =
        data.am9 (data.labels.symm (.inl j)) '' sphere (0 : E2) 1) ∧
      (∀ j q z, z ∈ Ioo (-r) 0 → C j (q, z) ∈
        data.am9 (data.labels.symm (.inl j)) '' ball (0 : E2) 1) ∧
      ∀ j z, z ∈ Icc (data.ends.adT - δ) (data.ends.adT + δ) →
        range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
          (Q (E (g ((data.ends.lower j.1.1 j.1.2 j.2).chart (q, z)))))) =
        range (fun q : S1 => (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
          (E (g (data.ends.bhT j q)))) := by
  classical
  let I := data.ends.aE1
  let idx : I → Fin 3 := fun j => data.labels.symm (.inl j)
  let m : S2 → E3 := fun q => data.toalJ.aa7 q
  have agN (j : I) : data.labels (idx j) = .inl j := data.labels.apply_symm_apply _
  have hidx : Injective idx := data.labels.symm.injective.comp Sum.inl_injective
  have hm : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ m := by
    let D := data.toalJ.aa7
    have hcoe : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun q : S2 => (q : E3)) := contMDiff_coe_sphere
    apply bj0 (D.contMDiff.comp hcoe)
      (D.injective.comp Subtype.val_injective)
    intro q
    change Injective (mfderiv (𝓡 2) (𝓡 3) (D ∘ (fun q : S2 => (q : E3))) q)
    rw [mfderiv_comp q (D.contMDiff.mdifferentiable (by simp) _)
      (hcoe.mdifferentiable (by simp) q)]
    exact (D.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (by convert! injective_mvfderiv_subtypeVal_sphere q)
  have hs : Topology.IsEmbedding (E ∘ g) := E.toHomeomorph.isEmbedding.comp
    (M.tree.bhS hg).isEmbedding
  choose εm hεm T hT hTi hTs hTh hTc bwA using fun j : I =>
    zOT data (idx j)
      (j70 data Φ χ H hH hχ apm ae0
        (idx j) j (agN j)).2
  choose εa hεa hAs hAh using fun j : I =>
    data.ends.qwR j.1.1 j.1.2 j.2
  let ε (j : I) := min (εa j) (εm j)
  have hε (j : I) : 0 < ε j := lt_min (hεa j) (hεm j)
  have iI8 (j : I) : ε j ≤ εa j := min_le_left _ _
  have f3Y (j : I) : ε j ≤ εm j := min_le_right _ _
  have iI9 (j : I) : Icc (data.ends.adT - ε j) (data.ends.adT + ε j) ⊆
      Icc (data.ends.adT - εa j) (data.ends.adT + εa j) := by
    intro z hz
    exact ⟨by linarith [hz.1, iI8 j], by linarith [hz.2, iI8 j]⟩
  have fNF (j : I) : Icc (data.ends.adT - ε j) (data.ends.adT + ε j) ⊆
      Icc (data.ends.adT - εm j) (data.ends.adT + εm j) := by
    intro z hz
    exact ⟨by linarith [hz.1, f3Y j], by linarith [hz.2, f3Y j]⟩
  have iJa (j : I) : range (fun q : S1 => m (T j (q, data.ends.adT))) =
      range (fun q : S1 => m (data.am9 (idx j) q)) := by
    change range (m ∘ (fun q : S1 => T j (q, data.ends.adT))) = _
    rw [range_comp, hTc j]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨data.am9 (idx j) x, mem_image_of_mem _ x.property, rfl⟩
  have lW (j : I) : range (fun q : S1 => E (g
      ((data.ends.lower j.1.1 j.1.2 j.2).chart (q, data.ends.adT)))) =
        range (fun q : S1 => m (T j (q, data.ends.adT))) := by
    rw [iJa j]
    simpa only [a01, agN j, axt.bhT, m] using
      j78 data Φ χ H hH hχ apm ae0
        E F brA bkx (idx j)
  have hinj : Injective (fun z : I × S1 => T z.1 (z.2, data.ends.adT)) := by
    rintro ⟨i, q⟩ ⟨j, q'⟩ heq
    have hmem (i : I) (q : S1) : data.toalJ.flatten
        (m (T i (q, data.ends.adT))) ∈ data.toalJ.awq (idx i) := by
      have htmem : T i (q, data.ends.adT) ∈ data.am9 (idx i) '' sphere (0 : E2) 1 :=
        hTc i ▸ mem_range_self q
      obtain ⟨x, hx, hxeq⟩ := htmem
      rw [← hxeq]
      have hh : data.toalJ.flatten (m (data.am9 (idx i) x)) ∈
          data.toalJ.awq (idx i) ∩ data.toalJ.aqh := by
        rw [data.cUq]
        exact mem_image_of_mem _ hx
      exact hh.1
    have hij : i = j := by
      apply hidx
      by_contra hne
      exact disjoint_left.mp (data.de4 hne) (hmem i q)
        (by simpa only [heq] using hmem j q')
    subst j
    have hbase (z : S1) : (z, data.ends.adT) ∈ (T i).source :=
      hTs i ⟨mem_univ _, by linarith [hεm i], by linarith [hεm i]⟩
    exact Prod.ext rfl (congrArg Prod.fst ((T i).injOn (hbase q) (hbase q') heq))
  choose U hU efb awY using fun j : I => btA (idx j)
  have cou : range m = data.toalJ.aa7 '' sphere (0 : E3) 1 := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact mem_image_of_mem _ q.property
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  obtain ⟨R, hR, chT⟩ := qxD data hg
  obtain ⟨r, δ, hr, _, hδ, hδr, _, Q, C, a4m,
      ⟨S, hS, eRI, a16⟩, agO, hCs, hC, aAA, bwB, coi, hconstant⟩ :=
    qxG
      (norm_eq_of_mem_sphere M.v) hs hm (fun j => data.am9 (idx j))
      (fun j : I => (data.ends.lower j.1.1 j.1.2 j.2).chart) T hT hTi
      data.ends.adT ε hε hR
      (fun j z hz => hAs j ⟨hz.1, iI9 j hz.2⟩)
      (fun j z hz => hTs j ⟨hz.1, fNF j hz.2⟩)
      (fun j q z hz => (aRv _).trans (hAh j q z (iI9 j hz)))
      (fun j q z hz => hTh j q z (fNF j hz)) hTc
      (fun j q z hz => bwA j q z ⟨by linarith [hz.1, f3Y j], hz.2⟩)
      hinj lW U hU
      (by
        intro j
        simp only [Function.comp_apply]
        rw [lW j, iJa j]
        rintro y ⟨q, rfl⟩
        exact efb j (mem_image_of_mem _ q.property))
      (by intro j; rw [range_comp, cou]; exact awY j)
  refine ⟨r, δ, hr, hδ, hδr, Q, C, a4m, ⟨S, hS, a16⟩, agO, ?_, hCs, ?_, bwB,
    coi, ?_⟩
  · intro D hD q hq
    change Q (E (g q)) = g q
    rw [show E (g q) = g q from cUB D hD hq]
    apply a16
    intro hmem
    exact (not_le_of_gt (chT data.ends.adT (Or.inl rfl) D hD q hq)) (eRI hmem)
  · intro j q z hz
    have hh := aAA j q z hz
    simpa only [hC, add_zero, m] using hh
  · intro j z hz
    exact hconstant j z hz
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp.a8d.Planar
open akl.Terminal akl.Terminal.Reflection
open adw Poincare.Geometry.Euclidean
private abbrev E2 := Qb Real (Fin 2)
private abbrev E3 := Qb Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def j7K {f : S2 → E3} {p : S2} (s : cvT f p) : Prop :=
  ∃ data : _root_.Poincare.Manifold.kG.ahp.ayn s.reduction s.path p s.chart,
    let d := data.toalJ
    ∃ (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
      (K : Set E2) (χ : Real → Real),
      (∀ z x, Φ 0 z x = x) ∧
      ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2) ∧
      ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2) ∧
      Qd K ∧ (∀ u z x, x ∉ K → Φ u z x = x) ∧
      ContDiff Real ∞ χ ∧ (∀ z ∈ d.I, χ z = 1) ∧
      (∀ z ∈ d.I, Φ 1 z '' d.A z = d.B z) ∧
      (∀ i, _root_.Poincare.Manifold.kG.ahp.ayP Φ 1 '' (d.C i ∩ d.aKX) =
        d.awq i ∩ d.aqh) ∧
      ∃ ρ > 0, ∃ U : Set E3, IsOpen U ∧ agC ρ ⊆ s.chart.source ∧
        (∀ x ∈ agC ρ,
          (Real.sqrt d.scale)⁻¹ • x ∈ closedBall (0 : E2) d.aPi) ∧
        (d.flatten ∘ s.leaf ∘ s.chart) '' agC ρ ⊆ U ∧
        ∀ u, EqOn (_root_.Poincare.Manifold.kG.ahp.ayP Φ u) id U
private theorem zMV
    {v : E3} {g : S2 → E3} {C : Set S2} {p : S2} {B B' : Set Real}
    (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ (fun q => inner Real v (g q)))
    (hunique : ∀ q ∈ C,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) q = 0 → q = p)
    (A : axt v g B C) (A' : axt v g B' C)
    (nW : A.adT < inner Real v (g p))
    (apz : inner Real v (g p) < A.adM)
    (bRW : A'.adT < inner Real v (g p))
    (jLv : inner Real v (g p) < A'.adM)
    (hcount : Nat.card A.aE1 = 1) : Nat.card A'.aE1 = 1 := by
  let h : S2 → Real := fun q => inner Real v (g q)
  have l7 {B'' : Set Real} (A'' : axt v g B'' C)
      (j4 : h p < A''.adM) {b : Real} (hb : b < h p)
      (q : S2) (hq : h q ∈ Icc A''.adT b) :
      mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0 := by
    intro hc
    have dq9 : q ∈ C := A''.j6l
      ⟨hq.1, by change h q ≤ A''.adM; linarith [hq.2]⟩
    have hqp := hunique q dq9 hc
    subst q
    exact hb.not_ge hq.2
  apply A'.qwf
  have acR := zDL A hcount
  rcases le_total A.adT A'.adT with hle | hle
  · exact qpZ hh hle (l7 A apz bRW) acR
  · have muV (q : S2) (hq : -h q ∈ Icc (-A.adT) (-A'.adT)) :
        mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => -h q) q ≠ 0 := by
      change mfderiv (𝓡 2) 𝓘(Real, Real) (-h) q ≠ 0
      rw [mfderiv_neg]
      exact neg_ne_zero.mpr (l7 A' jLv nW q
        ⟨by linarith [hq.2], by linarith [hq.1]⟩)
    have hn := qpZ hh.neg (neg_le_neg hle) muV
      (show IsConnected ((fun q => -h q) ⁻¹' {-A.adT}) by
        simpa only [preimage, mem_singleton_iff, neg_inj] using acR)
    simpa only [preimage, mem_singleton_iff, neg_inj] using hn
theorem zMW
    {f : S2 → E3} {p : S2} (s : cvT f p) :
    j7K s ∨
      ∃ s' : cvT s.reduction.bjG p,
        s'.reduction.v = s.reduction.v ∧ s'.reduction.D = s.reduction.D ∧
        s'.leaf = arS (mem_sphere_zero_iff_norm.mp s.reduction.v.property) ∘ s.leaf ∧
        s'.path.core = s.path.core ∧ s'.chart = bGL s.chart ∧
        (∀ q, s'.reduction.D (s.reduction.bjG q) =
          arS (mem_sphere_zero_iff_norm.mp s.reduction.v.property)
            (s.reduction.D (f q))) ∧ j7K s' := by
  have alternative {f' : S2 → E3} (t : cvT f' p) :
      (∃ d : _root_.Poincare.Manifold.kG.ahp.alJ t.reduction t.path p t.chart,
        Nat.card d.ends.aE1 = 1) ∨ j7K t :=
    zzv
      t.reduction t.iH7 t.path t.protects t.eYG t.j6G
      t.critical t.unique t.chart t.cvM t.gOg t.a4n
      t.j6H t.form
  rcases alternative s with ⟨d, hd⟩ | acg
  · obtain ⟨s', hv', hD', hg', cte, he', oC⟩ := s.j6I
    rcases alternative s' with ⟨d', hd'⟩ | cej
    · exfalso
      let hv : ‖(s.reduction.v : E3)‖ = 1 :=
        mem_sphere_zero_iff_norm.mp s.reduction.v.property
      obtain ⟨R, _, _, _, hRl, hRu, _, _, _, gOQ, _⟩ :=
        d.ends.zDR hv
      have zMX : R.adT <
          inner Real (s.reduction.v : E3) ((arS hv ∘ s.leaf) p) := by
        rw [hRl, d.bYj]
        simp only [comp_apply, aWU]
        linarith [d.aIP]
      have zMY : inner Real (s.reduction.v : E3)
          ((arS hv ∘ s.leaf) p) < R.adM := by
        rw [hRu, d.bYi]
        simp only [comp_apply, aWU]
        linarith [d.aIP]
      have k5n : ∃ (B : Set Real)
          (R' : axt (s'.reduction.v : E3) s'.leaf B s'.path.core),
          R'.adT < inner Real (s'.reduction.v : E3) (s'.leaf p) ∧
          inner Real (s'.reduction.v : E3) (s'.leaf p) < R'.adM ∧
          Nat.card R'.aE1 = Nat.card d.ends.aLu := by
        rw [cte, hg', hv']
        exact ⟨_, R, zMX, zMY, gOQ⟩
      obtain ⟨B, R', zMZ, zM0, zM1⟩ := k5n
      have cOb : d'.ends.adT < inner Real (s'.reduction.v : E3) (s'.leaf p) := by
        rw [d'.bYi]
        linarith [d'.aIP]
      have emN : inner Real (s'.reduction.v : E3) (s'.leaf p) < d'.ends.adM := by
        rw [d'.bYj]
        linarith [d'.aIP]
      have d5f := zMV
        ((innerSL Real (s'.reduction.v : E3)).contMDiff.comp
          (s'.reduction.tree.bhS s'.iH7).contMDiff)
        s'.unique d'.ends R' cOb emN zMZ zM0 hd'
      have j4 : Nat.card d.ends.aLu = 1 := zM1.symm.trans d5f
      have aGy : Nat.card d.ends.a67 = 3 := by
        rw [← Nat.card_congr d.labels]
        simp
      rw [d.ends.muW, hd, j4] at aGy
      norm_num at aGy
    · exact Or.inr ⟨s', hv', hD', hg', cte, he', oC, cej⟩
  · exact Or.inl acg
end Poincare.Manifold.kG.ahp.a8d.Planar
end
end
section
open Set Metric Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
open Classical in
set_option maxHeartbeats 800000 in
theorem j3.abuT
    {aJl X ι : Type*}
    [Qe aJl] [Qi ℝ aJl] [FiniteDimensional ℝ aJl]
    [DecidableEq aJl]
    [Qa X] [T2Space X]
    {e : ι → Qc X V3} {R K C F : Set X} {j : V2 → X}
    (he : j3 e K) (hK : Qd K) (hR : IsClosed R) (hKR : K ⊆ R)
    (beF : IsConnected R) (j6 : bKn R)
    (hC : IsClosed C) (bgj : IsConnected C) (hCR : C ⊆ R)
    (hBC : frontier R ⊆ C) (hF : Qd F) (hFR : F ⊆ R)
    (aHb : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' K))
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' K) = (Subtype.val : R → X) ⁻¹' F)
    (cW : frontier K = frontier R ∪ F)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x), ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C)
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hjY : MapsTo j D (R \ C))
    (kZ : ∀ z : D, j z ∈ F ↔ (z : V2) ∈ Q)
    (rim : C(Q, F)) (lW : ∀ u : Q, (rim u : X) = j u)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1)
    (aEh : SimplicialComplex ℝ aJl) (duX : aEh.faces.Finite)
    (duY : ∀ s ∈ aEh.faces, s.card ≤ 3)
    {cjj : ℕ}
    (beH : Fin cjj ↪ aEh.lJ.pZ.ConnectedComponent)
    (gold : aJl → X)
    (bMI : e5 e gold aEh.space) (duZ : InjOn gold aEh.space)
    (Old : Fin cjj → Set X)
    (dZR : ∀ i, Old i = gold '' (aEh.abX (beH i)).space)
    (e34 : ∀ i, Qd (Old i)) (fw6 : ∀ i, IsConnected (Old i))
    (dhE : (⋃ i, Old i) = F)
    (fw7 : ∀ i, ∀ y ∈ Old i, _root_.connectedComponentIn F y = Old i)
    (fw8 : Pairwise fun i k => Disjoint (Old i) (Old k))
    (beG : Fin cjj → ℕ)
    (fw9 : ∀ i, Nat.card (aEh.abX (beH i)).vertices +
      Nat.card (Triangle
        (aEh.abX (beH i)).lJ.toPreAbstractSimplicialComplex) +
      2 * beG i = Nat.card (Edge
        (aEh.abX (beH i)).lJ.toPreAbstractSimplicialComplex) + 2) :
    ∃ M bHd : Set X,
      Qd M ∧ IsConnected M ∧ j3 e M ∧ C ⊆ M ∧ M ⊆ R ∧
      bHd.Nonempty ∧ Qd bHd ∧ bHd ⊆ interior R ∧
      Disjoint (frontier R) bHd ∧ frontier M = frontier R ∪ bHd ∧
      frontier ((Subtype.val : R → X) ⁻¹' M) = (Subtype.val : R → X) ⁻¹' bHd ∧
      ((Subtype.val : R → X) ⁻¹' C ⊆ interior ((Subtype.val : R → X) ⁻¹' M)) ∧
      (∀ (y : R) (p : Path y y),
        (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' bHd) →
        ∃ H : p.Homotopy (Path.refl y), ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) ∧
      ∃ (Z : Set X) (s : Finset Z) (A : SimplicialComplex ℝ (s → ℝ × V3))
        (g : (s → ℝ × V3) → X)
        (n : ℕ) (pick : Fin n ↪ A.lJ.pZ.ConnectedComponent)
        (S : Fin n → Set X) (aAI : Fin n → ℕ),
        A.faces.Finite ∧ (∀ t ∈ A.faces, t.card ≤ 3) ∧
        e5 e g A.space ∧ InjOn g A.space ∧
        (∀ i, S i = g '' (A.abX (pick i)).space) ∧
        (∀ i, Qd (S i)) ∧ (∀ i, IsConnected (S i)) ∧
        (⋃ i, S i) = bHd ∧
        (∀ i, ∀ y ∈ S i, _root_.connectedComponentIn bHd y = S i) ∧
        (Pairwise fun i k => Disjoint (S i) (S k)) ∧
        (∀ i, Nat.card (A.abX (pick i)).vertices +
          Nat.card (Triangle
            (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) +
          2 * aAI i = Nat.card (Edge
            (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) + 2) ∧
        (∀ i, aAI i = 0 → Nonempty (oG e (S i))) ∧
        Wall.bwV ((List.finRange n).map aAI) <
          Wall.bwV ((List.finRange cjj).map beG) := by
  classical
  obtain ⟨_, _, j8⟩ :=
    Set.eiM hC hBC hFR aHb hrel cW
  have hjR : MapsTo j D R := fun z hz => (hjY hz).1
  have hjC : Disjoint (j '' D) C := by
    apply disjoint_left.mpr
    rintro y ⟨z, hz, rfl⟩ hy
    exact (hjY hz).2 hy
  rcases he.m0X j8 hj.continuousOn hjY kZ with
    ⟨hjK, _⟩ | ⟨e4a, _⟩
  · exact he.aby3 hK hR hKR beF j6
      hC bgj hCR hBC hF hFR aHb hrel cW hloops hj hemb hjK hjC kZ
      rim lW anv aEh duX duY beH gold bMI duZ
      Old dZR e34 fw6 dhE fw7 fw8
      beG fw9
  · exact he.abzG hK hR hKR beF j6
      hC bgj hCR hBC hF hFR aHb hrel cW hloops hj hemb e4a hjR hjC kZ
      rim lW anv aEh duX duY beH gold bMI duZ
      Old dZR e34 fw6 dhE fw7 fw8
      beG fw9
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
variable {E X ι : Type*} [Qe E] [Qi ℝ E]
  [FiniteDimensional ℝ E] [Qa X]
  {S : Set E} {e : ι → Qc X V3} {f : E → X} {R : Set X}
  {old : asJ f S} {i : old.Index}
open Classical in
theorem anD.mUq
    (D : anD (e := e) (R := R) old i) (lP : D.core ⊆ interior R)
    {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3)
    (hpi : Function.Injective p) (hpv : range p = D.axis.vertices)
    (hpf : ∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔
      s.Nonempty ∧ ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    Nonempty (dI7 D p) := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  obtain ⟨x, y, C, hC, n8, mJ, aer, caP⟩ := D.mUr lP
  let Edge := {s : Finset (D.sample → ℝ × V3) // s ∈ D.axis.faces ∧ s.card = 2}
  have mUs (s : Edge) := caP s s.property.1 s.property.2
  choose G hG hcenter aCa mUt using mUs
  have hnext (j : Fin (n + 3)) : j ≠ finRotate (n + 3) j := by
    intro h
    have h' : (1 : Fin (n + 3)) = 0 := add_left_cancel
      (show j + 1 = j + 0 by simpa only [finRotate_apply, add_zero] using h.symm)
    have := congrArg Fin.val h'
    norm_num at this
  let vertex (j : Fin (n + 3)) : D.axis.vertices := ⟨p j, hpv ▸ mem_range_self j⟩
  let edge (j : Fin (n + 3)) : Edge :=
    ⟨{p j, p (finRotate (n + 3) j)},
      (hpf _).mpr ⟨Finset.insert_nonempty _ _, j, subset_rfl⟩,
      Finset.card_pair (hpi.ne (hnext j))⟩
  let incident (j : Fin (n + 3)) (b : Bool) :=
    if b then j else (finRotate (n + 3)).symm j
  have a2U (j : Fin (n + 3)) (b : Bool) :
      (vertex j : D.sample → ℝ × V3) ∈ (edge (incident j b) : Finset _) := by
    cases b <;> simp [vertex, edge, incident]
  have hframe (j : Fin (n + 3)) (b : Bool) :=
    mUt (edge (incident j b)) (vertex j) (a2U j b)
  choose a ha kH using hframe
  have f5V := (D.complex.iMF D.axis D.aKw
    D.f9j p hpi hpv hpf).2.2.2.1
  have aPN (j : Fin (n + 3)) :
      ∃ map : ↥(oN ×ˢ Icc (0 : ℝ) 1) ≃ₜ
        (D.complex.m6 {p j}).space,
        map.f8 ∧
        (∀ b (z : oN),
          (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) =
            G (edge (incident j b)) ((a j b).symm.diamond z)) ∧
        (∀ k (z : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
          (z : P2 × ℝ).1 ∈ alP k ↔ (C (vertex j)).chart (D.inverse (map z)) k.castSucc = 0) ∧
        ∀ z : ↥(oN ×ˢ Icc (0 : ℝ) 1),
          (z : P2 × ℝ).1 = (0, 0) ↔ (map z : D.sample → ℝ × V3) ∈ D.axis.space := by
    have hne : (finRotate (n + 3)).symm j ≠ j := by
      intro h
      exact hnext j (by simpa only [Equiv.apply_symm_apply] using congrArg (finRotate (n + 3)) h)
    have hdisj := f5V ((finRotate (n + 3)).symm j) j hne
    let s : Bool → Finset (D.sample → ℝ × V3) := fun b => edge (incident j b)
    let Gj : ∀ b, oN ≃ₜ (D.complex.m6 (s b)).space :=
      fun b => (a j b).symm.diamond.trans (G (edge (incident j b)))
    have hGj (b : Bool) : (Gj b).f8 := ha j b
    have hGq (b : Bool) := q52 (Gj b)
      (fun k z => (C (vertex j)).chart (D.inverse z) k.castSucc) (kH j b)
    have hGc (b : Bool) : (Gj b ⟨(0, 0),
        axu 0 false (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
          (s b).centroid ℝ id := by
      change (G (edge (incident j b)) ((a j b).symm.diamond _) : D.sample → ℝ × V3) = _
      have hz : (a j b).symm.diamond ⟨(0, 0),
          axu 0 false (left_mem_segment ℝ _ _)⟩ =
          ⟨(0, 0), mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false, dJa⟩⟩⟩ :=
        Subtype.ext (a j b).symm.q53
      rw [hz]
      exact hcenter (edge (incident j b))
    obtain ⟨_, map, _, hm, j6, _, _, hms, hma, _⟩ :=
      D.mUu lP (vertex j) (vertex j).property (C (vertex j))
        (hC (vertex j)) (n8 (vertex j)) (mJ (vertex j)) (aer (vertex j)) s
        (fun b => (edge (incident j b)).property.1)
        (fun b => (edge (incident j b)).property.2) (a2U j)
        (by simpa only [s, edge, incident, Bool.false_eq_true, ↓reduceIte] using hdisj)
        Gj hGj hGq hGc
    exact ⟨map, hm, j6, hms, hma⟩
  choose map hmap j6 hmaps mUv using aPN
  exact ⟨{
    x := fun j => x (vertex j)
    y := fun j => y (vertex j)
    chart := fun j => C (vertex j)
    source := fun j => hC (vertex j)
    affine := fun j => n8 (vertex j)
    mUw := fun j => mJ (vertex j)
    mUx := fun j => aer (vertex j)
    joint := fun j => G (edge j)
    dIY := fun j => hG (edge j)
    left := fun j => (a j false).symm
    right := fun j => (a j true).symm
    map := map
    dIX := hmap
    lower := fun j z => j6 j false z
    upper := fun j z => j6 j true z
    cwv := hmaps
    axis := mUv }⟩
theorem anD.mUy
    (D : anD (e := e) (R := R) old i) (lP : D.core ⊆ interior R) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (n : ℕ) (p : Polygon (D.sample → ℝ × V3) (n + 3)),
      Function.Injective p ∧ p.vH ∧ range p = D.axis.vertices ∧
      p.boundary ℝ = D.axis.space ∧
      (∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔ s.Nonempty ∧
        ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) ∧
      Nonempty (dI7 D p) := by
  obtain ⟨n, p, hpi, hP, hpv, mUz, hpf, _⟩ := D.q5Y
  exact ⟨n, p, hpi, hP, hpv, mUz, hpf,
    D.mUq lP p hpi hpv hpf⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
variable {E X ι : Type*} [Qe E] [Qi ℝ E]
  [FiniteDimensional ℝ E] [Qa X] {S : Set E}
  {e : ι → Qc X V3} {f : E → X} {R : Set X}
  {old : asJ f S} {i : old.Index}
theorem dI7.iS9
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3)
    (hpv : range p = D.axis.vertices) (C : dI7 D p) :
    ∀ k, (D.complex.m6 {p k}).faces.Finite ∧
      (D.complex.m6 {p k}).space ⊆ D.complex.space ∧
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.m6 {p k}).space
        (C.chart k).chart.source := by
  intro k
  have hv : p k ∈ D.axis.vertices := hpv ▸ mem_range_self k
  have hs := D.cV5 (p k) hv
  exact ⟨D.complex.cwl _, hs.trans
    (zV (show D.complex.jZ (p k) ≤ D.complex from fun _ ht ↦ ht.1)),
    fun z hz ↦ C.source k (hs hz)⟩
theorem dI7.f9h
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3)
    (hpi : Function.Injective p) (hpv : range p = D.axis.vertices)
    (hpf : ∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔
      s.Nonempty ∧ ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)})
    (C : dI7 D p) :
    ∃ (frame : Fin (n + 3) → anl) (closing : anl)
      (sigma : C3 → D.sample → ℝ × V3),
      frame 0 = anl.refl ∧
      closing = f9i (C.left 0) (C.right (Fin.last (n + 2)))
        (frame 0) (frame (Fin.last (n + 2))) ∧
      fF sigma (oN ×ˢ Icc (0 : ℝ) (n + 3)) ∧
      sigma '' (oN ×ˢ Icc (0 : ℝ) (n + 3)) =
        (D.complex.ai9 D.axis).space ∧
      (∀ k : Fin (n + 3), fF sigma
        (oN ×ˢ Icc (k.val : ℝ) (k.val + 1))) ∧
      (∀ k, MapsTo sigma (oN ×ˢ Icc (k.val : ℝ) (k.val + 1))
        (D.complex.m6 {p k}).space) ∧
      (∀ k (x : ↥(oN ×ˢ Icc (k.val : ℝ) (k.val + 1))),
        sigma x = C.map k ⟨((frame k).linear (x : C3).1, (x : C3).2 - k.val),
          ((frame k).e2W _).mp x.property.1,
          by constructor <;> linarith [x.property.2.1, x.property.2.2]⟩) ∧
      (∀ k j z, z ∈ oN ×ˢ Icc (k.val : ℝ) (k.val + 1) →
        ((C.chart k).chart (D.inverse (sigma z)) ((frame k).eDl j).castSucc = 0 ↔
          z.1 ∈ alP j)) ∧
      (∀ z ∈ oN ×ˢ Icc (0 : ℝ) (n + 3),
        sigma z ∈ D.dY7.space ↔ z.1 ∈ alP 0 ∪ alP 1) ∧
      (∀ z ∈ oN ×ˢ Icc (0 : ℝ) (n + 3),
        sigma z ∈ D.axis.space ↔ z.1 = (0, 0)) ∧
      (fun t : ℝ ↦ sigma ((0, 0), t)) '' Icc (0 : ℝ) (n + 3) = D.axis.space ∧
      ∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x = sigma y ↔ x = y ∨
          ((x : C3).2 = 0 ∧ (y : C3).2 = n + 3 ∧
            closing.linear (x : C3).1 = (y : C3).1) ∨
          ((y : C3).2 = 0 ∧ (x : C3).2 = n + 3 ∧
            closing.linear (y : C3).1 = (x : C3).1) := by
  classical
  let t : Fin (n + 4) → ℝ := fun j ↦ j.val
  have ht : StrictMono t := fun _ _ h ↦ Nat.cast_lt.mpr h
  have hsucc (j : Fin (n + 2)) : finRotate (n + 3) j.castSucc = j.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    · rfl
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
  have aeH (j : Fin (n + 2)) : (finRotate (n + 3)).symm j.succ = j.castSucc :=
    (Equiv.symm_apply_eq _).mpr (hsucc j).symm
  have hlast : finRotate (n + 3) (Fin.last (n + 2)) = 0 := finRotate_last
  have fO : (finRotate (n + 3)).symm 0 = Fin.last (n + 2) :=
    (Equiv.symm_apply_eq _).mpr hlast.symm
  let B := fun j ↦ (D.complex.m6 {p j}).space
  let J := fun j : Fin (n + 2) ↦
    (D.complex.m6 {p j.castSucc, p (finRotate (n + 3) j.castSucc)}).space
  let bJ5 := (D.complex.m6
    {p (Fin.last (n + 2)), p (finRotate (n + 3) (Fin.last (n + 2)))}).space
  obtain ⟨kS, lZ, _, _, acH, _, _, hcover⟩ :=
    D.complex.gQ2 D.axis
      D.aKw D.f9j p hpi hpv hpf
  have hmaps (j : Fin (n + 3)) :
      ∃ map : ↥(oN ×ˢ Icc (t j.castSucc) (t j.succ)) ≃ₜ B j,
        map.f8 ∧ ∀ x,
          (map x : D.sample → ℝ × V3) = C.map j
            ⟨((x : C3).1, (x : C3).2 - (j.val : ℝ)), x.property.1,
              by
                have h0 := x.property.2.1
                have h1 := x.property.2.2
                simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h0 h1
                constructor <;> linarith⟩ := by
    obtain ⟨map, hm, hv⟩ :=
      kcu (C.map j) (C.dIX j) (j.val : ℝ)
    have hsource : oN ×ˢ Icc (j.val : ℝ) (j.val + 1) =
        oN ×ˢ Icc (t j.castSucc) (t j.succ) := by simp [t]
    let map' := (Homeomorph.setCongr hsource.symm).trans (map.trans (Homeomorph.setCongr rfl))
    refine ⟨map', hm.setCongr hsource rfl, ?_⟩
    intro x
    exact hv ⟨x, hsource.symm ▸ x.property⟩
  choose maps e0h b3a using hmaps
  have j4 (j : Fin (n + 2)) (x : oN) :
      (maps j.castSucc ⟨(x, t j.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : D.sample → ℝ × V3) =
          C.joint j.castSucc ((C.right j.castSucc).diamond x) := by
    rw [b3a]
    convert C.upper j.castSucc x using 1
    norm_num [t, Nat.cast_add]
  have jG (j : Fin (n + 2)) (x : oN) :
      (maps j.succ ⟨(x, t j.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : D.sample → ℝ × V3) =
          C.joint j.castSucc ((C.left j.succ).diamond x) := by
    rw [b3a]
    have h := C.lower j.succ x
    rw [aeH] at h
    simpa only [t, Fin.val_castSucc, sub_self] using h
  have a1l (x : oN) :
      (maps 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by
          change (0 : ℕ) < 1; omega)).le⟩ : D.sample → ℝ × V3) =
        C.joint (Fin.last (n + 2)) ((C.left 0).diamond x) := by
    rw [b3a]
    have h := C.lower 0 x
    rw [fO] at h
    simpa only [t, Fin.val_zero, Nat.cast_zero, sub_self] using h
  have hlast' (x : oN) :
      (maps (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : D.sample → ℝ × V3) =
        C.joint (Fin.last (n + 2))
          ((C.right (Fin.last (n + 2))).diamond x) := by
    rw [b3a]
    convert C.upper (Fin.last (n + 2)) x using 1
    norm_num [t, Nat.cast_add]
  obtain ⟨frame, closing, sigma, hf0, hc, hPL, hval, himage, abD⟩ :=
    q5U t ht B J
      (fun j ↦ C.joint j.castSucc) (fun j ↦ C.dIY j.castSucc) maps e0h
      (fun j ↦ C.right j.castSucc) (fun j ↦ C.left j.succ)
      (C.left 0) (C.right (Fin.last (n + 2))) anl.refl
      (by intro j; simpa only [J, B, hsucc] using kS j)
      j4 jG bJ5 (C.joint (Fin.last (n + 2)))
      (by simpa only [bJ5, B, hlast] using lZ) a1l hlast' acH
  have htime : t 0 = 0 ∧ t (Fin.last (n + 3)) = (n : ℝ) + 3 := by
    simp [t]
  have aqP (x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3))) :
      ∃ j : Fin (n + 3), (x : C3).2 ∈ Icc (t j.castSucc) (t j.succ) := by
    apply ht.monotone.bpv
    simpa only [htime.1, htime.2] using x.property.2
  have e2X (k : Fin (n + 3))
      (x : ↥(oN ×ˢ Icc (k.val : ℝ) (k.val + 1))) :
      sigma x = C.map k ⟨((frame k).linear (x : C3).1, (x : C3).2 - k.val),
        ((frame k).e2W _).mp x.property.1,
        by constructor <;> linarith [x.property.2.1, x.property.2.2]⟩ := by
    let y : ↥(oN ×ˢ Icc (t k.castSucc) (t k.succ)) :=
      ⟨x, by
        simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        exact x.property⟩
    exact (hval k y).trans (b3a k _)
  have dI8 (k : Fin (n + 3)) :
      MapsTo sigma (oN ×ˢ Icc (k.val : ℝ) (k.val + 1)) (B k) := by
    intro x hx
    rw [e2X k ⟨x, hx⟩]
    exact (C.map k _).property
  have cV6 (k : Fin (n + 3)) : fF sigma
      (oN ×ˢ Icc (k.val : ℝ) (k.val + 1)) := by
    have hm := (gUT
      (anl.iTa (C.dIY 0) (frame k))
      (ht Fin.castSucc_lt_succ)).trans (e0h k)
    obtain ⟨g, hg, ag6⟩ := hm
    have hh := hg.congr (fun x hx ↦
      (ag6 ⟨x, hx⟩).symm.trans (hval k ⟨x, hx⟩).symm)
    simpa [t] using hh
  have aae (k : Fin (n + 3)) (j : Fin 2) (z : C3)
      (hz : z ∈ oN ×ˢ Icc (k.val : ℝ) (k.val + 1)) :
      (C.chart k).chart (D.inverse (sigma z)) ((frame k).eDl j).castSucc = 0 ↔
        z.1 ∈ alP j := by
    rw [e2X k ⟨z, hz⟩, ← C.cwv]
    exact (frame k).q5V ⟨z.1, hz.1⟩ j
  have mJ (z : C3) (hz : z ∈ oN ×ˢ Icc (0 : ℝ) (n + 3)) :
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0) := by
    obtain ⟨k, hk⟩ := aqP ⟨z, hz⟩
    have hz' : z ∈ oN ×ˢ Icc (k.val : ℝ) (k.val + 1) := by
      simpa [t] using (show z ∈ oN ×ˢ Icc (t k.castSucc) (t k.succ) from
        ⟨hz.1, hk⟩)
    rw [e2X k ⟨z, hz'⟩, ← C.axis]
    exact (frame k).linear.map_eq_zero_iff
  have bgY : sigma '' (oN ×ˢ Icc (0 : ℝ) (n + 3)) =
      (D.complex.ai9 D.axis).space := by
    apply Eq.trans _ hcover
    simpa only [htime.1, htime.2] using himage
  have bQM : (fun t : ℝ ↦ sigma ((0, 0), t)) '' Icc (0 : ℝ) (n + 3) =
      D.axis.space := by
    let : Fintype D.axis.faces := (D.aJU.subset D.aKw).fintype
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (mJ _ ⟨axu 0 false
        (left_mem_segment ℝ _ _), ht⟩).mpr rfl
    · intro hz
      have hzN := D.complex.c4t D.aKw hz
      obtain ⟨x, hx, rfl⟩ := bgY.symm.subset hzN
      have hx0 := (mJ x hx).mp hz
      exact ⟨x.2, hx.2, congrArg sigma (Prod.ext hx0.symm rfl)⟩
  have aj9 (z : C3) (hz : z ∈ oN ×ˢ Icc (0 : ℝ) (n + 3)) :
      sigma z ∈ D.dY7.space ↔ z.1 ∈ alP 0 ∪ alP 1 := by
    obtain ⟨k, hk⟩ := aqP ⟨z, hz⟩
    have hz' : z ∈ oN ×ˢ Icc (k.val : ℝ) (k.val + 1) := by
      simpa [t] using (show z ∈ oN ×ˢ Icc (t k.castSucc) (t k.succ) from
        ⟨hz.1, hk⟩)
    have hv : p k ∈ D.axis.vertices := hpv ▸ mem_range_self k
    have ab8 := D.cV5 (p k) hv (dI8 k hz')
    have bKX := zV
      (show D.complex.jZ (p k) ≤ D.complex from fun _ ht ↦ ht.1) ab8
    rw [D.q5W _ bKX, (C.chart k).q5X _ (C.source k ab8)]
    have wD : (D.inverse (sigma z) : X) ∈ R :=
      interior_subset (lP (D.inverse (sigma z)).property)
    have h0 := aae k 0 z hz'
    have h1 := aae k 1 z hz'
    cases hs : (frame k).swap <;>
      simpa [anl.eDl, anl.index,
        aGw, hs, Fin.rev, wD, or_comm] using (or_congr h0 h1)
  refine ⟨frame, closing, sigma, hf0, hc, ?_, bgY, cV6, dI8,
    e2X, aae, aj9, mJ, bQM, ?_⟩
  · simpa only [htime.1, htime.2] using hPL
  · rw [htime.1, htime.2] at abD
    exact abD
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem anD.mUY
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qc X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) (lP : D.core ⊆ interior R)
    (hf : e5 e f (closedBall (0 : V2) 1))
    (hin : MapsTo f (closedBall (0 : V2) 1) R)
    (cW : ∀ x ∈ closedBall (0 : V2) 1, f x ∈ frontier R ↔ x ∈ sphere (0 : V2) 1)
    (hself : old.mate i = i) {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    Nonempty (gUW old i L d) := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  obtain ⟨m, P, hPi, hP, hPs, _⟩ : ∃ (m : ℕ) (P : Polygon V2 (m + 3)),
      Function.Injective P ∧ P.vH ∧ P.boundary ℝ = old.pieces i ∧
      Disjoint (old.pieces i) (sphere (0 : V2) 1) := by
    rcases old.models i with hball | agL
    · exact ((old.kkH hf hin cW i hball).1 hself).elim
    · exact agL
  obtain ⟨n, p, hpi, _hP, hpv, _hpbd, hpf, ⟨C⟩⟩ :=
    D.abj1 lP hf hin cW hself
  obtain ⟨frame, closing, sigma, _hframe, _hclosing, _hPL, _himage,
      cV6, dI8, _hblock, aae, _hdisk, mJ, bQM, abD⟩ :=
    C.f9h D lP p hpi hpv hpf
  let t : Fin (n + 4) → ℝ := fun k => k.val
  have ht : StrictMono t := fun _ _ h => Nat.cast_lt.mpr h
  let K := fun k : Fin (n + 3) => D.complex.m6 {p k}
  have apj := C.iS9 D p hpv
  refine D.mUZ hself lP cW t ht K
    (fun k => (apj k).1) (fun k => (apj k).2.1) C.x C.y C.chart
    (fun k => (apj k).2.2) sigma
    (fun k => by
      simpa only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using cV6 k)
    (fun k => by
      simpa only [t, K, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using dI8 k)
    (fun k => (frame k).eDl)
    (fun k j z hz => by
      apply aae k j z
      simpa only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hz)
    closing ?_ ?_ ?_ P hP hPi hPs hd oT
  · simpa [t, Nat.add_assoc, add_assoc] using abD
  · simpa [t, Nat.add_assoc, add_assoc] using mJ
  · simpa [t, Nat.add_assoc, add_assoc] using bQM
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace Geometry.aSp
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
theorem qZC {κ : Type*} [Finite κ]
    (A r : κ → Set V4) (hA : ∀ i, c8 V3 (A i) (r i))
    (hAS : ∀ i, A i ⊆ sphere)
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hopen : ∀ i, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (A i \ r i))) :
    let Q := (Subtype.val : sphere → V4) ⁻¹' (sphere \ ⋃ i, A i \ r i)
    IsClosed Q ∧
      interior Q = (Subtype.val : sphere → V4) ⁻¹' (sphere \ ⋃ i, A i) ∧
      frontier Q = (Subtype.val : sphere → V4) ⁻¹' (⋃ i, r i) := by
  dsimp only
  let U : Set sphere := ⋃ i, (Subtype.val : sphere → V4) ⁻¹' (A i \ r i)
  have hQ : (Subtype.val : sphere → V4) ⁻¹' (sphere \ ⋃ i, A i \ r i) = Uᶜ := by
    ext x
    simp only [mem_preimage, mem_sdiff, mem_iUnion, Subtype.coe_prop, true_and,
      mem_compl_iff, U]
  have hcl : closure U = ⋃ i, (Subtype.val : sphere → V4) ⁻¹' A i := by
    rw [show U = ⋃ i, (Subtype.val : sphere → V4) ⁻¹' (A i \ r i) from rfl,
      closure_iUnion_of_finite]
    congr 1
    funext i
    exact (hA i).qZD (hAS i)
  have hi : interior Uᶜ = (Subtype.val : sphere → V4) ⁻¹' (sphere \ ⋃ i, A i) := by
    rw [interior_compl, hcl]
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_preimage, mem_sdiff, Subtype.coe_prop,
      true_and]
  rw [hQ]
  have hclosed : IsClosed Uᶜ := (isOpen_iUnion hopen).isClosed_compl
  refine ⟨hclosed, hi, ?_⟩
  rw [hclosed.frontier_eq, hi]
  ext x
  constructor
  · intro hx
    have hxA : (x : V4) ∈ ⋃ i, A i := by
      by_contra hn
      exact hx.2 ⟨x.property, hn⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxA
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    by_contra hxr
    exact hx.1 (mem_iUnion.mpr ⟨i, hxi, hxr⟩)
  · intro hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    refine ⟨?_, fun hh => hh.2 (mem_iUnion.mpr ⟨i, (hA i).1 hxi⟩)⟩
    intro hu
    obtain ⟨j, hxj, hxr⟩ := mem_iUnion.mp hu
    by_cases hji : j = i
    · exact hxr (hji.symm ▸ hxi)
    · exact disjoint_left.mp (hdis hji) hxj ((hA i).1 hxi)
end Geometry.aSp
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem oG.aan7
    {X E ι : Type*} [MetricSpace X]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qc X V3} {R S U V : Set X} {d q : Set E}
    (s : oG e S) (hR : Qd R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hU : IsOpen U) (hSU : S ⊆ U)
    (hd : c8 (ℝ × ℝ) d q) (j : E → X)
    (hj : e5 e j d) (hji : InjOn j d)
    (hjR : MapsTo j d (interior R))
    (kZ : ∀ z ∈ d, j z ∈ S ↔ z ∈ q)
    (hV : IsOpen V) (hjV : j '' d ⊆ V) :
    ∃ (t : Finset R) (N : SimplicialComplex ℝ (t → ℝ × V3))
      (C : (t → ℝ × V3) × ℝ → X) (K B : Set X)
      (H : Disk ≃ₜ d) (k : V2 → X)
      (P : uY e (R ∩ (interior K)ᶜ) k),
      N.faces.Finite ∧ e5 e C (N.space ×ˢ I) ∧
      InjOn C (N.space ×ˢ I) ∧
      K = C '' (N.space ×ˢ J) ∧
      S = C '' (N.space ×ˢ ({1 / 2} : Set ℝ)) ∧
      B = C '' (N.space ×ˢ ({-(1 / 2)} : Set ℝ)) ∧
      Qd K ∧ IsConnected K ∧ j3 e K ∧ K ⊆ U ∩ interior R ∧
      Nonempty (oG e B) ∧ Disjoint B S ∧ frontier K = B ∪ S ∧
      H.f8 ∧ (∀ z : Disk, k z = j (H z)) ∧
      k '' Disk = j '' d ∧ k '' Rim = j '' q ∧
      MapsTo P.map (Disk ×ˢ I) (V ∩ interior R ∩ Bᶜ) ∧
      (∀ z ∈ Disk ×ˢ I, P.map z ∈ S ↔ z.1 ∈ Rim) ∧
      IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹' P.acw) ∧
      Qd P.vY ∧ j3 e P.vY ∧
      P.wR ∩ K = P.map '' (Rim ×ˢ J) ∧
      Qd (K ∪ P.wR) ∧ j3 e (K ∪ P.wR) ∧
      frontier (K ∪ P.wR) = (frontier K \ P.acw) ∪ P.agy ∧
      (∀ η : ℝ, 0 < η → η ≤ 1 →
        IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹'
          (P.map '' (Disk ×ˢ Ioo (-η) η))) ∧
        IsOpen ((Subtype.val : S → X) ⁻¹'
          (P.map '' (Rim ×ˢ Ioo (-η) η)))) ∧
      ∃ (c : (t → ℝ × V3) × ℝ → X) (ε : ℝ) (positive : Bool),
        e5 e c (N.space ×ˢ I) ∧ InjOn c (N.space ×ˢ I) ∧
        0 < ε ∧ ε ≤ 1 / 4 ∧ IsConnected N.space ∧
        S = c '' (N.space ×ˢ ({0} : Set ℝ)) ∧
        MapsTo c (N.space ×ˢ Icc (-ε) ε) (U ∩ interior R) ∧
        IsOpen (c '' (N.space ×ˢ Ioo (-ε) ε)) ∧
        K = c '' (N.space ×ˢ (if positive then Icc (-ε) 0 else Icc 0 ε)) ∧
        interior K = c '' (N.space ×ˢ (if positive then Ioo (-ε) 0 else Ioo 0 ε)) ∧
        ∃ F : X → (t → ℝ × V3),
          (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
          InjOn F S ∧ N.space = F '' S := by
  obtain ⟨H,k,hH,hk,hki,aCY,brK,hkd,hkq⟩ :=
    aan8 hd j hj hji
  obtain ⟨t,N,C,K,B,hN,hC,hCi,hCK,hCS,hCB,hK,aRw,hKU,hB,hBS,cW,kS,z8⟩ :=
    s.aalv hR he hSR hU hSU hd j hj.continuousOn kZ
  have hkR : MapsTo k Disk (interior R) := by
    intro z hz
    rw [aCY ⟨z,hz⟩]
    exact hjR (H ⟨z,hz⟩).property
  have aRx (z : V2) (hz : z ∈ Disk) : k z ∈ S ↔ z ∈ Rim := by
    rw [aCY ⟨z,hz⟩,kZ _ (H ⟨z,hz⟩).property]
    exact (brK ⟨z,hz⟩).symm
  have gQT : K ∩ (k '' Disk) = k '' Rim := by rwa [hkd,hkq]
  obtain ⟨sB⟩ := hB
  obtain ⟨P,ck9,eZ9,hopen,j8,b25,aa9,hD,bjI,bbm,iMk⟩ :=
    aame hR he hK aRw
      (fun x hx => (hKU hx).2) sB hBS cW gQT hk hki hkR aRx
      hV (hkd ▸ hjV)
  have hKc : IsConnected K := by
    obtain ⟨c,ε,positive,hc,_,hε,au7,hNc,_,_,_,bQc,_⟩ := z8
    rw [bQc]
    have hI : IsConnected (if positive then Icc (-ε) 0 else Icc 0 ε) := by
      cases positive <;> simp only [Bool.false_eq_true,reduceIte] <;>
        exact isConnected_Icc (by linarith)
    apply (hNc.prod hI).image _
    apply hc.continuousOn.mono (prod_mono subset_rfl ?_)
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] <;>
      exact Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨t,N,C,K,B,H,k,P,hN,hC,hCi,hCK,hCS,hCB,hK,hKc,aRw,hKU,⟨sB⟩,
    hBS,cW,hH,aCY,hkd,hkq,ck9,eZ9,hopen,j8,b25,aa9,
    hD,bjI,bbm,iMk,z8⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem aamu
    {X E ι : Type*} [Qa X] [T2Space X]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qc X V3} {D r : Set E} {S F : Set X}
    (hD : c8 (ℝ × ℝ) D r)
    (p : E × ℝ → X) (hp : e5 e p (D ×ˢ Icc (0 : ℝ) 1))
    (hpi : InjOn p (D ×ˢ Icc (0 : ℝ) 1))
    (kZ : ∀ z ∈ D ×ˢ Icc (0 : ℝ) 1, p z ∈ S ↔ z.1 ∈ r)
    (hF : IsClosed F)
    (rP : ∀ z ∈ D ×ˢ Icc (0 : ℝ) 1, z.2 = 0 ∨ z.2 = 1 → p z ∉ F) :
    ∃ (δ : ℝ) (ρ : V2 × ℝ → X),
      0 < δ ∧ δ ≤ 1/4 ∧
      e5 e ρ (Disk ×ˢ I) ∧ InjOn ρ (Disk ×ˢ I) ∧
      ρ '' (Disk ×ˢ I) = p '' (D ×ˢ Icc (0 : ℝ) 1) ∧
      ρ '' (Rim ×ˢ I) = p '' (r ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Disk ×ˢ I, ρ z ∈ S ↔ z.1 ∈ Rim) ∧
      ρ '' (Disk ×ˢ J) = p '' (D ×ˢ Icc δ (1-δ)) ∧
      ρ '' (Rim ×ˢ J) = p '' (r ×ˢ Icc δ (1-δ)) ∧
      (∀ b : Bool, ρ '' (Disk ×ˢ {if b then (1/2 : ℝ) else -(1/2)}) =
        p '' (D ×ˢ {if b then 1-δ else δ})) ∧
      (∀ z ∈ Disk ×ˢ I, ρ z ∈ F → -(1/2 : ℝ) < z.2 ∧ z.2 < 1/2) ∧
      (∀ b : Bool, Disjoint (ρ '' (Disk ×ˢ {if b then (1/2 : ℝ) else -(1/2)})) F) ∧
      (p '' (D ×ˢ Icc (0 : ℝ) 1)) ∩ F ⊆ ρ '' (Disk ×ˢ Ioo (-(1/2 : ℝ)) (1/2)) := by
  classical
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  let p₀ : D × unitInterval → X := fun z => p (z.1,z.2)
  have hp₀ : Qm p₀ := hp.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun z => ⟨z.1.property,z.2.property⟩)
  obtain ⟨δ,hδ,aqC,hinner,kO⟩ := qLX p₀ hp₀ hF
    (fun z hz => rP _ ⟨z.1.property,z.2.property⟩ (by
      rcases hz with hz | hz
      · exact Or.inl (congrArg Subtype.val hz)
      · exact Or.inr (congrArg Subtype.val hz)))
  obtain ⟨φ,Ht,hφ,hHt,qL6,hmono,hleft,hright,hlo,hhi,hφJ,hφJo⟩ :=
    aamU hδ (by linarith)
  obtain ⟨H₀,hH₀,aRy⟩ := hD.aXz (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let H := H₀.symm
  obtain ⟨u,hu,aw6⟩ := hH₀.symm
  have huD : MapsTo u Disk D := fun z hz => (aw6 ⟨z,hz⟩) ▸ (H ⟨z,hz⟩).property
  have hur (z : V2) (hz : z ∈ Disk) : u z ∈ r ↔ z ∈ Rim := by
    have hh := aRy (H ⟨z,hz⟩)
    rw [H₀.apply_symm_apply,frontier_closedBall _ one_ne_zero] at hh
    rwa [aw6] at hh
  have hui : InjOn u Disk := by
    intro z hz w hw hzw
    have hh : H ⟨z,hz⟩ = H ⟨w,hw⟩ := Subtype.ext
      ((aw6 ⟨z,hz⟩).trans (hzw.trans (aw6 ⟨w,hw⟩).symm))
    exact congrArg Subtype.val (H.injective hh)
  have iMe : u '' Disk = D := by
    apply Subset.antisymm (image_subset_iff.mpr huD)
    intro z hz
    refine ⟨H.symm ⟨z,hz⟩,(H.symm ⟨z,hz⟩).property,?_⟩
    rw [←aw6,H.apply_symm_apply]
  have qL8 : u '' Rim = r := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact (hur z (sphere_subset_closedBall hz)).mpr hz
    · intro z hz
      obtain ⟨w,hw,hwz⟩ := iMe.symm.subset (hD.1 hz)
      exact ⟨w,(hur w hw).mp (hwz.symm ▸ hz),hwz⟩
  have kbZ : φ '' I = Icc (0 : ℝ) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact (qL6 ⟨t,ht⟩) ▸ (Ht ⟨t,ht⟩).property
    · intro t ht
      refine ⟨Ht.symm ⟨t,ht⟩,(Ht.symm ⟨t,ht⟩).property,?_⟩
      rw [←qL6,Ht.apply_symm_apply]
  let m := Prod.map u φ
  let ρ := p ∘ m
  have hm : MapsTo m (Disk ×ˢ I) (D ×ˢ Icc (0 : ℝ) 1) := by
    intro z hz
    exact ⟨huD hz.1,kbZ.subset (mem_image_of_mem φ hz.2)⟩
  have hρ : e5 e ρ (Disk ×ˢ I) := by
    have h := hu.prodMap hφ
    obtain ⟨K,hK,hKs,_⟩ := h
    exact hKs ▸ hp.afH K hK (hKs.symm ▸ hu.prodMap hφ)
      (fun z hz => hm (hKs.subset hz))
  have hρi : InjOn ρ (Disk ×ˢ I) := by
    intro z hz w hw hzw
    have hh := hpi (hm hz) (hm hw) hzw
    exact Prod.ext (hui hz.1 hw.1 (congrArg Prod.fst hh))
      (hmono.injective (congrArg Prod.snd hh))
  have himage (A : Set V2) (J' : Set ℝ) : ρ '' (A ×ˢ J') = p '' ((u '' A) ×ˢ (φ '' J')) := by
    change (p ∘ Prod.map u φ) '' (A ×ˢ J') = _
    rw [image_comp,prodMap_image_prod]
  have n8 (z : V2 × ℝ) (hz : z ∈ Disk ×ˢ I) (hzF : ρ z ∈ F) :
      -(1/2 : ℝ) < z.2 ∧ z.2 < 1/2 := by
    have hh := hinner (⟨u z.1,huD hz.1⟩,⟨φ z.2,(hm hz).2⟩) hzF
    constructor
    · apply hmono.lt_iff_lt.mp
      simpa only [hlo] using hh.1
    · apply hmono.lt_iff_lt.mp
      simpa only [hhi] using hh.2
  refine ⟨δ,ρ,hδ,aqC,hρ,hρi,?_,?_,?_,?_,?_,?_,n8,?_,?_⟩
  · rw [himage,iMe,kbZ]
  · rw [himage,qL8,kbZ]
  · intro z hz
    exact (kZ _ (hm hz)).trans (hur z.1 hz.1)
  · rw [himage,iMe,hφJ]
  · rw [himage,qL8,hφJ]
  · intro b
    rw [himage,iMe,image_singleton]
    cases b <;> simp only [Bool.false_eq_true,reduceIte,hlo,hhi]
  · intro b
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hxF
    have hzt : z.2 = if b then (1/2 : ℝ) else -(1/2) := hz.2
    have hzI : z.2 ∈ I := by rw [hzt]; cases b <;> norm_num
    have hh := n8 z ⟨hz.1,hzI⟩ hxF
    cases b <;> simp only [Bool.false_eq_true,reduceIte] at hzt <;> linarith [hh.1,hh.2]
  · rintro x ⟨hx,hxF⟩
    obtain ⟨z,hz,rfl⟩ := (show ρ '' (Disk ×ˢ I) = p '' (D ×ˢ Icc (0 : ℝ) 1) by
      rw [himage,iMe,kbZ]).symm.subset hx
    exact ⟨z,⟨hz.1,n8 z hz hxF⟩,rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem qLR
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qc X V3} {R K S B : Set X}
    (hR : Qd R) (he : j3 e R) (hK : Qd K) (aRw : j3 e K)
    (hKR : K ⊆ interior R) (hBS : Disjoint B S) (cW : frontier K = B ∪ S)
    (p : V2 × ℝ → X) (hp : e5 e p (Disk ×ˢ I))
    (hpi : InjOn p (Disk ×ˢ I)) (hpR : MapsTo p (Disk ×ˢ I) (interior R))
    (hpS : ∀ z ∈ Disk ×ˢ I, p z ∈ S ↔ z.1 ∈ Rim)
    (kS : K ∩ (p '' (Disk ×ˢ I)) = p '' (Rim ×ˢ I)) :
    ∃ P : uY e (R ∩ (interior K)ᶜ) (fun z => p (z,0)),
      P.map = p ∧ MapsTo P.map (Disk ×ˢ I) (interior R ∩ Bᶜ) ∧
      IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹' P.acw) ∧
      Qd P.vY ∧ j3 e P.vY ∧
      P.wR ∩ K = P.map '' (Rim ×ˢ J) ∧
      Qd (K ∪ P.wR) ∧ j3 e (K ∪ P.wR) ∧
      frontier (K ∪ P.wR) = (frontier K \ P.acw) ∪ P.agy ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹'
          (P.map '' (Disk ×ˢ Ioo (-η) η))) ∧
        IsOpen ((Subtype.val : S → X) ⁻¹'
          (P.map '' (Rim ×ˢ Ioo (-η) η))) := by
  obtain ⟨hL,ccQ,_,nZ,brD⟩ := he.ds0 hR aRw hKR
  have hpK (z : V2 × ℝ) (hz : z ∈ Disk ×ˢ I) : p z ∉ interior K := by
    intro hzK
    obtain ⟨w,hw,heq⟩ := kS.subset ⟨interior_subset hzK,⟨z,hz,rfl⟩⟩
    have hzS : p z ∈ S := heq ▸ (hpS w ⟨sphere_subset_closedBall hw.1,hw.2⟩).mpr hw.1
    exact (cW.symm.subset (Or.inr hzS)).2 hzK
  have hpB : Disjoint (p '' (Disk ×ˢ I)) B := by
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hxB
    have hxK := aRw.closed.frontier_subset (cW.symm.subset (Or.inl hxB))
    obtain ⟨w,hw,heq⟩ := kS.subset ⟨hxK,⟨z,hz,rfl⟩⟩
    exact disjoint_left.mp hBS hxB
      (heq ▸ (hpS w ⟨sphere_subset_closedBall hw.1,hw.2⟩).mpr hw.1)
  have hpL : MapsTo p (Disk ×ˢ I) (R ∩ (interior K)ᶜ) :=
    fun z hz => ⟨interior_subset (hpR hz),hpK z hz⟩
  have kZ (z : V2 × ℝ) (hz : z ∈ Disk ×ˢ I) :
      p z ∈ frontier (R ∩ (interior K)ᶜ) ↔ z.1 ∈ Rim := by
    rw [brD,cW]
    constructor
    · rintro ((hzB | hzS) | hzR)
      · exact False.elim (disjoint_left.mp hpB ⟨z,hz,rfl⟩ hzB)
      · exact (hpS z hz).mp hzS
      · exact False.elim (hzR.2 (hpR hz))
    · intro hzr
      exact Or.inl (Or.inr ((hpS z hz).mpr hzr))
  letI : CompactSpace (Disk ×ˢ I : Set (V2 × ℝ)) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall _ _).prod isCompact_Icc)
  let P : uY e (R ∩ (interior K)ᶜ) (fun z => p (z,0)) := {
    map := p
    polyhedral := hp
    injective := hpi
    embedding := hp.continuousOn.domRestrict.isClosedEmbedding
      (fun z w hzw => Subtype.ext (hpi z.property w.property hzw))
    inside := hpL
    central := fun _ _ => rfl
    proper := kZ }
  have kL := ccQ.aamd zero_lt_one p hp hpi hpL kZ
  have aMH (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
      IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹'
        (P.map '' (Disk ×ˢ Ioo (-η) η))) ∧
      IsOpen ((Subtype.val : frontier (R ∩ (interior K)ᶜ) → X) ⁻¹'
        (P.map '' (Rim ×ˢ Ioo (-η) η))) := by
    have hopen : IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹'
        (P.map '' (Disk ×ˢ Ioo (-η) η))) := by
      apply P.qLS kL
      · intro z hz
        exact ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
      · convert isOpen_Ioo.preimage
          (continuous_snd.comp (continuous_subtype_val :
            Continuous (Subtype.val : (Disk ×ˢ I : Set (V2 × ℝ)) → V2 × ℝ))) using 1
        ext z
        exact and_iff_right z.property.1
    exact ⟨hopen,P.f5G hL.isClosed hη1 hopen⟩
  have hopen := (aMH (1/2) (by norm_num) (by norm_num)).1
  obtain ⟨j8,hint,bUH,adq,_,_⟩ := P.a9y hL hopen
  have b25 := P.efY hL ccQ hopen
  have aa9 : P.wR ∩ K = P.map '' (Rim ×ˢ J) := by
    apply Subset.antisymm
    · rintro x ⟨⟨z,hz,rfl⟩,hzK⟩
      have aP5 : z ∈ Disk ×ˢ I :=
        ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
      have avH : P.map z ∈ frontier K := nZ.subset ⟨P.inside aP5,hzK⟩
      exact ⟨z,⟨(P.proper z aP5).mp (brD.symm.subset (Or.inl avH)),hz.2⟩,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      have aP5 : z ∈ Disk ×ˢ I := ⟨sphere_subset_closedBall hz.1,
        by constructor <;> linarith [hz.2.1,hz.2.2]⟩
      exact ⟨⟨z,⟨sphere_subset_closedBall hz.1,hz.2⟩,rfl⟩,
        aRw.closed.frontier_subset (cW.symm.subset (Or.inr ((hpS z aP5).mpr hz.1)))⟩
  have bBl : frontier R ∩ (interior K)ᶜ = frontier R := by
    apply inter_eq_left.mpr
    intro x hx hxK
    exact hx.2 (hKR (interior_subset hxK))
  have mDm :
      frontier (R ∩ (interior K)ᶜ) = frontier K ∪ (frontier R ∩ (interior K)ᶜ) := by
    rwa [bBl]
  have c4q : P.wR ⊆ interior R := by
    rintro x ⟨z,hz,rfl⟩
    exact hpR ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  obtain ⟨bjI,hDc,_,_,bbm,_⟩ := P.mDn
    aRw hK hKR rfl mDm c4q b25 hint bUH adq aMH
  refine ⟨P,rfl,(fun z hz => ⟨hpR hz,fun hb => disjoint_left.mp hpB ⟨z,hz,rfl⟩ hb⟩),
    hopen,j8,b25,aa9,hDc,bjI,bbm,?_⟩
  intro η hη hη1
  refine ⟨(aMH η hη hη1).1,?_⟩
  have b24 : S ⊆ frontier (R ∩ (interior K)ᶜ) := fun x hx =>
    brD.symm.subset (Or.inl (cW.symm.subset (Or.inr hx)))
  exact ((aMH η hη hη1).2).preimage (continuous_inclusion b24)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem aal1
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qc X V3} {R K B : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e B)
    (F : V3 × ℝ → X) (hF : e5 e F (Sphere ×ˢ I))
    (hFi : InjOn F (Sphere ×ˢ I)) (hFK : F '' (Sphere ×ˢ I) = K)
    (htop : ∀ z ∈ Sphere, F (z, 1) = s.map z)
    (a0V : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (sW : P.map '' (Rim ×ˢ J) ⊆ B)
    (k q : Bool → Set V3) (hk : ∀ b, c8 P2 (k b) (q b))
    (hkS : ∀ b, k b ⊆ Sphere)
    (kS : ∀ b, (s.map '' k b) ∩ (P.map '' (Rim ×ˢ J)) = s.map '' q b)
    (lW : ∀ b, s.map '' q b = P.aw0 b)
    (dXt : Disjoint (s.map '' k false) (s.map '' k true)) (b : Bool) :
    Disjoint (F '' (k b ×ˢ I)) ((s.map '' k (!b)) ∪ P.adB (!b)) := by
  have hret : Disjoint (s.map '' k b) (s.map '' k (!b)) := by
    cases b
    · exact dXt
    · exact dXt.symm
  obtain ⟨_, fsJ, _, _, _⟩ := P.kb0
    s F hF hFi hFK htop a0V sW (hk b) (hkS b) (kS b) b (lW b)
  apply disjoint_left.mpr
  intro x hxH bcD
  rcases bcD with cv3 | aLX
  · obtain ⟨z, hz, hzx⟩ := hxH
    obtain ⟨w, hw, hwx⟩ := cv3
    have heq : z = (w, 1) := hFi ⟨hkS b hz.1, hz.2⟩
      ⟨hkS (!b) hw, by norm_num⟩ (hzx.trans (hwx.symm.trans (htop w (hkS (!b) hw)).symm))
    have hzw : z.1 = w := congrArg Prod.fst heq
    exact disjoint_left.mp hret ⟨w, hzw ▸ hz.1, hwx⟩ ⟨w, hw, hwx⟩
  · have biw : x ∈ P.wR := by
      apply P.b7y
      rw [P.aZb]
      cases b
      · exact Or.inr aLX
      · exact Or.inl aLX
    obtain ⟨z, hz, hzx⟩ := fsJ.subset ⟨hxH, biw⟩
    have ht : z.2 = 1 := hz.2
    have efo : z = (z.1, 1) := Prod.ext rfl ht
    have hxq : x ∈ s.map '' q b :=
      ⟨z.1, hz.1, (htop z.1 (hkS b ((hk b).1 hz.1))).symm.trans
        ((congrArg F efo).symm.trans hzx)⟩
    have aam1 := P.cwi b ((lW b).subset hxq)
    exact disjoint_left.mp (P.dXq b) aam1 aLX
theorem aal5
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qc X V3} {R K B N Other : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e B)
    (F : V3 × ℝ → X) (hF : e5 e F (Sphere ×ˢ I))
    (hFi : InjOn F (Sphere ×ˢ I)) (hFK : F '' (Sphere ×ˢ I) = K)
    (htop : ∀ z ∈ Sphere, F (z, 1) = s.map z)
    (a0V : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (sW : P.map '' (Rim ×ˢ J) ⊆ B)
    {k q : Set V3} (hk : c8 P2 k q) (hkS : k ⊆ Sphere)
    (kS : (s.map '' k) ∩ (P.map '' (Rim ×ˢ J)) = s.map '' q)
    (b : Bool) (lW : s.map '' q = P.aw0 b)
    (cDT : Disjoint (F '' (k ×ˢ I)) Other)
    (hWclosed : IsClosed ((F '' ((Sphere \ (k \ q)) ×ˢ I)) ∪ P.wR))
    (cvq : frontier ((F '' ((Sphere \ (k \ q)) ×ˢ I)) ∪ P.wR) = N ∪ Other) :
    (N ∩ (F '' (k ×ˢ I))).Nonempty := by
  obtain ⟨_, _, _, _, nZ⟩ := P.kb0
    s F hF hFi hFK htop a0V sW hk hkS kS b lW
  obtain ⟨_, hdis, _⟩ := P.mDi
    s F hF hFi hFK htop a0V sW hk hkS kS b lW K subset_rfl
  have hk2 := hk.blH
    (ContinuousLinearEquiv.ofFinrankEq (by simp) : P2 ≃L[ℝ] V2)
  obtain ⟨z, hz⟩ := hk2.mDt.nonempty
  have hx : F (z, 0) ∈
      ((F '' ((Sphere \ (k \ q)) ×ˢ I)) ∪ P.wR) ∩ (F '' (k ×ˢ I)) :=
    nZ.symm.subset ⟨(z, 0), ⟨hz, by norm_num⟩, rfl⟩
  have hxf : F (z, 0) ∈ frontier ((F '' ((Sphere \ (k \ q)) ×ˢ I)) ∪ P.wR) := by
    rw [hWclosed.frontier_eq]
    exact ⟨hx.1, fun hi => disjoint_left.mp hdis hx.2 hi⟩
  have hxN : F (z, 0) ∈ N := (cvq.subset hxf).resolve_right
    (fun ho => disjoint_left.mp cDT hx.2 ho)
  exact ⟨_, hxN, hx.2⟩
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem mDg
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qc X V3} {R K B B₀ : Set X} {j : V2 → X}
    (P : uY e (R ∩ (interior K)ᶜ) j)
    (hK : IsClosed K) (hKR : K ⊆ R) (aHS : frontier K = B₀ ∪ B)
    (s : oG e B) (F : V3 × ℝ → X)
    (hF : e5 e F (Sphere ×ˢ I))
    (hFi : InjOn F (Sphere ×ˢ I)) (hFK : F '' (Sphere ×ˢ I) = K)
    (htop : ∀ z ∈ Sphere, F (z, 1) = s.map z)
    (acR : F '' (Sphere ×ˢ {(0 : ℝ)}) = B₀)
    (a0V : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (sW : P.map '' (Rim ×ˢ J) ⊆ B)
    {k q : Set V3} (hk : c8 P2 k q) (hkS : k ⊆ Sphere)
    (kS : (s.map '' k) ∩ (P.map '' (Rim ×ˢ J)) = s.map '' q)
    (b : Bool) (lW : s.map '' q = P.aw0 b) :
    ∃ H : (k × unitInterval) ≃ₜ (F '' (k ×ˢ I)),
      (∀ z : k × unitInterval, (H z : X) = F ((z.1 : V3), (z.2 : ℝ))) ∧
      (∀ z : k × unitInterval, (H z : X) ∈ P.vY ↔ z.2 = 0 ∨ z.2 = 1) ∧
      (∀ (d : Bool) (z : k × unitInterval),
        (H z : X) ∈ F '' (k ×ˢ {if d then (1 : ℝ) else 0}) ↔
          z.2 = if d then 1 else 0) ∧
      P.vY ∩ (F '' (k ×ˢ I)) =
        (F '' (k ×ˢ {(0 : ℝ)})) ∪ (F '' (k ×ˢ {(1 : ℝ)})) := by
  classical
  have hsub : k ×ˢ I ⊆ Sphere ×ˢ I := prod_mono hkS subset_rfl
  let : CompactSpace (k ×ˢ I : Set (V3 × ℝ)) :=
    isCompact_iff_compactSpace.mp (hk.isCompact.prod isCompact_Icc)
  let G : (k ×ˢ I : Set (V3 × ℝ)) ≃ₜ (F '' (k ×ˢ I)) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn F (k ×ˢ I) (hFi.mono hsub))
      ((hF.continuousOn.mono hsub).domRestrict.subtype_mk _)
  let H : (k × unitInterval) ≃ₜ (F '' (k ×ˢ I)) :=
    (Homeomorph.Set.prod k I).symm.trans G
  have hval (z : k × unitInterval) : (H z : X) = F ((z.1 : V3), (z.2 : ℝ)) := rfl
  have iMi : F '' (Sphere ×ˢ {(1 : ℝ)}) = B := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      have ht1 : t = 1 := ht
      subst t
      rw [htop z hz,s.map_eq ⟨z,hz⟩]
      exact (s.parametrization ⟨z,hz⟩).property
    · intro x hx
      let z := s.parametrization.symm ⟨x,hx⟩
      exact ⟨(z,1),⟨z.property,rfl⟩,(htop z z.property).trans
        ((s.map_eq z).trans (congrArg Subtype.val (s.parametrization.apply_symm_apply _)))⟩
  have mDB : frontier K = F '' (Sphere ×ˢ ({0,1} : Set ℝ)) := by
    rw [show ({0,1} : Set ℝ) = {0} ∪ {1} by rfl,prod_union,image_union,acR,iMi]
    exact aHS
  obtain ⟨_, _, kO, _, _⟩ := P.kb0
    s F hF hFi hFK htop a0V sW hk hkS kS b lW
  have fq (z : k × unitInterval) : (H z : X) ∈ frontier K ↔
      z.2 = 0 ∨ z.2 = 1 := by
    rw [mDB,hval]
    constructor
    · rintro ⟨w,hw,heq⟩
      have bYA : w ∈ Sphere ×ˢ I := by
        refine ⟨hw.1, ?_⟩
        rcases hw.2 with h0 | h1
        · rw [h0]; norm_num
        · rw [show w.2 = 1 from h1]; norm_num
      have heq' := hFi bYA ⟨hkS z.1.property,z.2.property⟩ heq
      have hzmem : (z.2 : ℝ) ∈ ({0,1} : Set ℝ) := by
        have hweq : w.2 = (z.2 : ℝ) := congrArg Prod.snd heq'
        simpa only [hweq] using hw.2
      rcases hzmem with h0 | h1
      · exact Or.inl (Subtype.ext h0)
      · exact Or.inr (Subtype.ext h1)
    · intro hz
      refine ⟨((z.1 : V3),(z.2 : ℝ)),⟨hkS z.1.property,?_⟩,rfl⟩
      rcases hz with hz | hz <;> rw [hz] <;> norm_num
  have aph (z : k × unitInterval) : (H z : X) ∈ P.vY ↔
      z.2 = 0 ∨ z.2 = 1 := by
    have hzK : (H z : X) ∈ K := hFK.subset ⟨_,⟨hkS z.1.property,z.2.property⟩,rfl⟩
    have gQP : (H z : X) ∉ P.acw :=
      fun h => disjoint_left.mp kO (H z).property h
    rw [← fq z,hK.frontier_eq]
    change (((H z : X) ∈ R ∧ (H z : X) ∉ interior K) ∧
      (H z : X) ∉ P.acw) ↔ (H z : X) ∈ K ∧ (H z : X) ∉ interior K
    exact ⟨fun h => ⟨hzK,h.1.2⟩, fun h => ⟨⟨hKR hzK,h.2⟩,gQP⟩⟩
  have rP (d : Bool) (z : k × unitInterval) :
      (H z : X) ∈ F '' (k ×ˢ {if d then (1 : ℝ) else 0}) ↔
        z.2 = if d then 1 else 0 := by
    rw [hval]
    constructor
    · rintro ⟨w,hw,heq⟩
      have bYA : w ∈ Sphere ×ˢ I := by
        refine ⟨hkS hw.1, ?_⟩
        rw [show w.2 = (if d then (1 : ℝ) else 0) from hw.2]
        cases d <;> norm_num
      have heq' := hFi bYA ⟨hkS z.1.property,z.2.property⟩ heq
      apply Subtype.ext
      have hh : (z.2 : ℝ) = (if d then (1 : ℝ) else 0) :=
        (congrArg Prod.snd heq').symm.trans (show w.2 = _ from hw.2)
      cases d <;> simpa using hh
    · intro hz
      refine ⟨((z.1 : V3),(z.2 : ℝ)),⟨z.1.property,?_⟩,rfl⟩
      cases d <;> simpa using congrArg Subtype.val hz
  refine ⟨H,hval,aph,rP,?_⟩
  apply Subset.antisymm
  · intro x hx
    let z := H.symm ⟨x,hx.2⟩
    have aB0 : (H z : X) = x := congrArg Subtype.val (H.apply_symm_apply _)
    rcases (aph z).mp (aB0.symm ▸ hx.1) with hz | hz
    · exact Or.inl (aB0 ▸ (rP false z).mpr hz)
    · exact Or.inr (aB0 ▸ (rP true z).mpr hz)
  · rintro x (hx | hx)
    · have hxH : x ∈ F '' (k ×ˢ I) := image_mono
        (prod_mono subset_rfl (by intro t ht; rw [show t=0 from ht]; norm_num)) hx
      let z := H.symm ⟨x,hxH⟩
      have aB0 : (H z : X) = x := congrArg Subtype.val (H.apply_symm_apply _)
      exact ⟨aB0 ▸ (aph z).mpr (Or.inl ((rP false z).mp (aB0.symm ▸ hx))),hxH⟩
    · have hxH : x ∈ F '' (k ×ˢ I) := image_mono
        (prod_mono subset_rfl (by intro t ht; rw [show t=1 from ht]; norm_num)) hx
      let z := H.symm ⟨x,hxH⟩
      have aB0 : (H z : X) = x := congrArg Subtype.val (H.apply_symm_apply _)
      exact ⟨aB0 ▸ (aph z).mpr (Or.inr ((rP true z).mp (aB0.symm ▸ hx))),hxH⟩
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Cube" => ((I ×ˢ I) ×ˢ I : Set P3)
theorem aaOH
    {E : Type*} [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {Q S J B : Set E} (hball : c8 V3 Q S)
    (d r : Bool → Set E) (hd : ∀ i, c8 P2 (d i) (r i))
    (hdS : ∀ i, d i ⊆ S) (hdis : Disjoint (d false) (d true))
    (hcover : d false ∪ d true = J) (cpn : r false ∪ r true = B)
    (ann : m9 8 1 ≃ₜ (S \ (J \ B) : Set E)) (aT9 : ann.f8)
    (hlo : ∀ z : m9 8 1, depth 8 (z : P2) = -1 ↔ (ann z : E) ∈ r false)
    (hhi : ∀ z : m9 8 1, depth 8 (z : P2) = 1 ↔ (ann z : E) ∈ r true) :
    ∃ G : Cube ≃ₜ Q, G.f8 ∧
      (∀ i (z : Cube), (G z : E) ∈ d i ↔ z.val.2 = if i then 1 else -1) ∧
      (∀ z : Cube, (G z : E) ∈ S ↔ z.val ∈ frontier Cube) ∧
      (∀ z : Cube, (G z : E) ∈ S \ (J \ B) ↔ |z.val.1.1| = 1 ∨ |z.val.1.2| = 1) ∧
      ∀ z : m9 8 1,
        (G.symm ⟨ann z, hball.1 (ann z).property.1⟩).val.2 = depth 8 z := by
  classical
  let A := S \ (J \ B)
  have nZ (i : Bool) : d i ∩ A = r i := by
    ext x
    constructor
    · rintro ⟨hxd, hxS, hx⟩
      have hxJ : x ∈ J := hcover.subset (by
        cases i
        · exact Or.inl hxd
        · exact Or.inr hxd)
      have hxB : x ∈ B := by by_contra hn; exact hx ⟨hxJ, hn⟩
      rcases cpn.symm.subset hxB with h | h
      · cases i
        · exact h
        · exact False.elim (disjoint_left.mp hdis ((hd false).1 h) hxd)
      · cases i
        · exact False.elim (disjoint_left.mp hdis hxd ((hd true).1 h))
        · exact h
    · intro hx
      refine ⟨(hd i).1 hx, hdS i ((hd i).1 hx), ?_⟩
      rintro ⟨_, hnot⟩
      apply hnot
      apply cpn.subset
      cases i
      · exact Or.inl hx
      · exact Or.inr hx
  have mLv (i : Bool) : r i = (fun z : m9 8 1 => (ann z : E)) ''
      {z | depth 8 z = if i then 1 else -1} := by
    have hm (z : m9 8 1) : depth 8 (z : P2) = (if i then 1 else -1) ↔
        (ann z : E) ∈ r i := by
      cases i
      · exact hlo z
      · exact hhi z
    apply Subset.antisymm
    · intro x hx
      have hxA : x ∈ A := (nZ i).symm.subset hx |>.2
      let z := ann.symm ⟨x, hxA⟩
      have hz : (ann z : E) = x := congrArg Subtype.val (ann.apply_symm_apply _)
      exact ⟨z, (hm z).mpr (hz.symm ▸ hx), hz⟩
    · rintro x ⟨z, hz, rfl⟩
      exact (hm z).mp hz
  have hS : A ∪ (d false ∪ d true) = S := by
    apply Subset.antisymm
    · exact union_subset sdiff_subset (union_subset (hdS false) (hdS true))
    · intro x hx
      by_cases hxJ : x ∈ J
      · exact Or.inr (hcover.symm.subset hxJ)
      · exact Or.inl ⟨hx, fun h => hxJ h.1⟩
  obtain ⟨a, ha, iPz, mLw⟩ := qVF ann aT9 r mLv
  have hb : c8 V3 Q (A ∪ (d false ∪ d true)) := hS.symm ▸ hball
  obtain ⟨P, hP, aas, hPc, hPa⟩ := hb.mLp d r hd nZ hdis.symm a ha iPz
  have hS' : (d true ∪ d false) ∪ A = S := by rw [← hS]; ac_rfl
  obtain ⟨G, hG, ayS, rP, cW, ju⟩ := qU5
    d r P hP (hd false) hS' hPc hPa
  refine ⟨G, hG, rP, fun z => (cW z).trans (iPx z).symm, ayS, ?_⟩
  intro z
  let x : Q := ⟨ann z, hball.1 (ann z).property.1⟩
  have hv := congrArg Prod.snd (aas (ann z))
  have hh := ju (G.symm x)
  rw [G.apply_symm_apply] at hh
  have haH := mLw (ann z)
  rw [ann.symm_apply_apply] at haH
  change (P x : E × ℝ).2 = (a (ann z) : E × ℝ).2 at hv
  change (G.symm x).val.2 = depth 8 z
  linarith
theorem aaOI
    {X α E : Type*} [Qa X] [T2Space X]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : α → Qc X V3} {R D : Set X} (hDR : D ⊆ R)
    (K : SimplicialComplex ℝ E) (F : X → E) (H : R ≃ₜ K.space) (g : E → R)
    (hKs : K.space = F '' R) (hH : ∀ x, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (Q : Cube ≃ₜ (F '' D)) (hQ : Q.f8) :
    ∃ (p : P3 → X) (G : Cube ≃ₜ D),
      e5 e p Cube ∧ (∀ z : Cube, p z = (G z : X)) ∧
      InjOn p Cube ∧ p '' Cube = D ∧
      ∀ U : Set X, U ⊆ R → ∀ z : Cube, p z ∈ U ↔ (Q z : E) ∈ F '' U := by
  classical
  obtain ⟨q, hq, abR⟩ := hQ
  have hqK : MapsTo q Cube K.space := by
    intro z hz
    rw [← abR ⟨z, hz⟩, hKs]
    exact image_mono hDR (Q ⟨z, hz⟩).property
  let p : P3 → X := fun z => g (q z)
  have bG1 : e5 e p Cube := by
    obtain ⟨T, hT, hTs, q7⟩ := hq
    rw [← hTs]
    exact abw.afH T hT ⟨T, hT, rfl, q7⟩
      (fun z hz => hqK (hTs.subset hz))
  have hmem (U : Set X) (hU : U ⊆ R) (z : Cube) : p z ∈ U ↔ (Q z : E) ∈ F '' U := by
    have hm := bUK H F g hH hg hU ⟨q z, hqK z.property⟩
    change (g (q z) : X) ∈ U ↔ _
    rw [hm]
    change q z ∈ F '' U ↔ _
    rw [← abR z]
  have hpD (z : P3) (hz : z ∈ Cube) : p z ∈ D :=
    (hmem D hDR ⟨z, hz⟩).mpr (Q ⟨z, hz⟩).property
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    rw [hg ⟨z, hz⟩, ← hH (H.symm ⟨z, hz⟩), H.apply_symm_apply]
  have hpi : InjOn p Cube := by
    intro z hz w hw h
    have hh : q z = q w := by
      rw [← hFg (q z) (hqK hz), ← hFg (q w) (hqK hw)]
      exact congrArg F h
    exact congrArg Subtype.val (Q.injective (Subtype.ext
      ((abR ⟨z, hz⟩).trans (hh.trans (abR ⟨w, hw⟩).symm))))
  have aSN : p '' Cube = D := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hpD z hz
    · intro x hx
      have hFx : F x ∈ F '' D := ⟨x, hx, rfl⟩
      let z := Q.symm ⟨F x, hFx⟩
      have hqz : q z = F x := (abR z).symm.trans
        (congrArg Subtype.val (Q.apply_symm_apply _))
      refine ⟨z, z.property, ?_⟩
      change (g (q z) : X) = x
      rw [hg ⟨q z, hqK z.property⟩]
      have hh : (⟨q z, hqK z.property⟩ : K.space) = H ⟨x, hDR hx⟩ :=
        Subtype.ext (hqz.trans (hH ⟨x, hDR hx⟩).symm)
      rw [hh, H.symm_apply_apply]
  let f : Cube → D := fun z => ⟨p z, hpD z z.property⟩
  have hfc : Qm f := bG1.continuousOn.domRestrict.subtype_mk _
  have hfb : Function.Bijective f := by
    constructor
    · intro z w h
      exact Subtype.ext (hpi z.property w.property (congrArg (fun x : D => (x : X)) h))
    · intro x
      obtain ⟨z, hz, hzx⟩ := aSN.symm.subset x.property
      exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  let : CompactSpace Cube := isCompact_iff_compactSpace.mp
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  let G : Cube ≃ₜ D := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f hfb) hfc
  exact ⟨p, G, bG1, fun _ => rfl, hpi, aSN, hmem⟩
theorem aiV.mLl
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qc (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    ∃ (p : P3 → lY ι κ L) (G : Cube ≃ₜ D),
      e5 e p Cube ∧
      (∀ z : Cube, p z = (G z : lY ι κ L)) ∧
      InjOn p Cube ∧ p '' Cube = D ∧
      (∀ z ∈ Cube, p z ∈ frontier D ↔ z ∈ frontier Cube) ∧
      (∀ z ∈ Cube, p z ∈ frontier (p7 ι κ L) ↔ |z.2| = 1) ∧
      (∀ z ∈ Cube, p z ∈ aCn ι κ L (3 / 2) ↔ |z.2| = 1) ∧
      (∀ i : Bool, ∀ z ∈ Cube,
        p z ∈ awr ι κ L ''
          ({fun _ : ι => if i then (1 : ℝ) else -1} ×ˢ closedBall (0 : κ → ℝ) (3 / 2)) ↔
            z.2 = if i then 1 else -1) ∧
      ∀ z ∈ Cube, p z ∈ frontier D \ (aCn ι κ L (3 / 2) \
          awr ι κ L ''
            (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2))) ↔
        |z.1.1| = 1 ∨ |z.1.2| = 1 := by
  classical
  obtain ⟨hι⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hi
  let : Unique ι := hι
  obtain ⟨s, F, K, J, B, H, g, d, r, ann, C, hFc, hF, hfi, hK, hKs, hH, hgc, hg,
      abw, hball, hJK, hBJ, hJ, hB, a5X, bBg, hd, hdis, hcover, cpn,
      aT9, hlo, hhi, _⟩ := b.mK7 he (by omega)
  have hmark : D ∩ frontier (p7 ι κ L) =
      aCn ι κ L (3 / 2) := by
    rcases b.position with ⟨hzero, _⟩ | ⟨_, _, _, _, _, hm⟩
    · omega
    · exact hm
  have ft6 : aCn ι κ L (3 / 2) ⊆ p7 ι κ L := by
    rw [← hmark]
    exact inter_subset_left.trans b.a0c
  have mLo : aCn ι κ L (3 / 2) ⊆ frontier D := by
    rw [← hmark]
    intro x hx
    exact ((b.ball.ftK b.a0c).symm.subset hx).1
  have hdS (i : Bool) : d i ⊆ F '' frontier D := by
    intro x hx
    apply image_mono mLo
    apply hcover.subset
    cases i
    · exact Or.inl hx
    · exact Or.inr hx
  obtain ⟨Q, hQ, rP, cW, ayS, _⟩ := aaOH
    hball d r (fun i => (hd i).1) hdS hdis (hcover.trans a5X.symm) cpn ann aT9 hlo hhi
  obtain ⟨p, G, hp, hval, hpi, himage, hmem⟩ := aaOI
    b.a0c K F H g hKs hH hg abw Q hQ
  have hpA (z : P3) (hz : z ∈ Cube) : p z ∈ aCn ι κ L (3 / 2) ↔
      |z.2| = 1 := by
    rw [hmem _ ft6 ⟨z, hz⟩, ← hcover, mem_union, rP, rP]
    simp only [Bool.false_eq_true, if_false, if_true, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    exact or_comm
  refine ⟨p, G, hp, hval, hpi, himage, ?_, ?_, hpA, ?_, ?_⟩
  · intro z hz
    exact (hmem _ (b.ball.aoY.trans b.a0c) ⟨z, hz⟩).trans (cW ⟨z, hz⟩)
  · intro z hz
    have hpD : p z ∈ D := himage.subset ⟨z, hz, rfl⟩
    have hm : p z ∈ frontier (p7 ι κ L) ↔
        p z ∈ aCn ι κ L (3 / 2) := by
      rw [← hmark]
      exact ⟨fun hx => ⟨hpD, hx⟩, fun hx => hx.2⟩
    exact hm.trans (hpA z hz)
  · intro i z hz
    have hsub : awr ι κ L ''
        ({fun _ : ι => if i then (1 : ℝ) else -1} ×ˢ closedBall (0 : κ → ℝ) (3 / 2)) ⊆
          p7 ι κ L := by
      apply Subset.trans _ ft6
      apply image_mono
      apply prod_mono _ subset_rfl
      apply singleton_subset_iff.mpr
      rw [mem_sphere_zero_iff_norm, pi_norm_const, Real.norm_eq_abs]
      cases i <;> norm_num
    rw [hmem _ hsub ⟨z, hz⟩, ← (hd i).2.1]
    exact rP i ⟨z, hz⟩
  · intro z hz
    have iPA : awr ι κ L ''
        (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2)) ⊆
        p7 ι κ L := by
      apply Subset.trans _ ft6
      exact image_mono (prod_mono subset_rfl sphere_subset_closedBall)
    change p z ∈ frontier D \ (aCn ι κ L (3 / 2) \ _) ↔ _
    simp only [mem_sdiff]
    rw [hmem _ (b.ball.aoY.trans b.a0c) ⟨z,hz⟩,
      hmem _ ft6 ⟨z,hz⟩,hmem _ iPA ⟨z,hz⟩,←a5X,←bBg]
    exact ayS ⟨z,hz⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Unit" => Icc (0 : ℝ) 1
local notation "Cube" => ((I ×ˢ I) ×ˢ I : Set P3)
def cL7 {X : Type*} (p : P3 → X) (side : Bool) (z : V2) : X :=
  p ((z 0, z 1), if side then 1 else -1)
private theorem mLB {z : V2} (hz : z ∈ Disk) :
    (z 0, z 1) ∈ (I ×ˢ I : Set (ℝ × ℝ)) := by
  have hb (i : Fin 2) : |z i| ≤ 1 :=
    (norm_le_pi_norm z i).trans (mem_closedBall_zero_iff.mp hz)
  exact ⟨abs_le.mp (hb 0), abs_le.mp (hb 1)⟩
private theorem aaO8 {z : V2} (hz : z ∈ Disk) :
    z ∈ Rim ↔ |z 0| = 1 ∨ |z 1| = 1 := by
  have hn := mem_closedBall_zero_iff.mp hz
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    by_contra! he
    have hlt : ‖z‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr (by
      rw [Fin.forall_fin_two]
      constructor
      · exact lt_of_le_of_ne ((norm_le_pi_norm z 0).trans hn)
          (by simpa only [Real.norm_eq_abs] using he.1)
      · exact lt_of_le_of_ne ((norm_le_pi_norm z 1).trans hn)
          (by simpa only [Real.norm_eq_abs] using he.2))
    linarith
  · rintro (h | h)
    · exact le_antisymm hn (by simpa only [Real.norm_eq_abs, h] using norm_le_pi_norm z 0)
    · exact le_antisymm hn (by simpa only [Real.norm_eq_abs, h] using norm_le_pi_norm z 1)
theorem qVV
    {X α : Type*} [Qa X] [T2Space X]
    {e : α → Qc X V3} {R D O : Set X}
    (hR : Qd R) (he : j3 e R) (hDR : D ⊆ R)
    (p : P3 → X) (hp : e5 e p Cube) (hpi : InjOn p Cube)
    (aSN : p '' Cube = D)
    (kZ : ∀ z ∈ Cube, p z ∈ frontier R ↔ |z.1.1| = 1 ∨ |z.1.2| = 1)
    (side : Bool) (hO : IsOpen O) (ms8 : cL7 p side '' Disk ⊆ O) :
    ∃ (P : uY e R (cL7 p side))
      (δ : ℝ) (positive : Bool),
      MapsTo P.map (Disk ×ˢ I) O ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (q : Disk) (t : I),
        (if positive then (t : ℝ) ∈ Ico (-δ) 0 else (t : ℝ) ∈ Ioc 0 δ) →
          P.map ((q : V2), (t : ℝ)) ∉ D := by
  classical
  let sign : ℝ := if side then 1 else -1
  have hsign : sign = 1 ∨ sign = -1 := by cases side <;> simp [sign]
  let a : V2 →ᴬ[ℝ] P3 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)).toContinuousAffineMap.prod
        (ContinuousAffineMap.const ℝ V2 sign)
  have gSQ : MapsTo a Disk Cube := by
    intro z hz
    exact ⟨mLB hz, by rcases hsign with h | h <;> simp [a, h]⟩
  have haj : ∀ z, p (a z) = cL7 p side z := fun _ => rfl
  have bJ1 : e5 e (cL7 p side) Disk := by
    obtain ⟨K, _, hK, hKs, _, _⟩ :=
      (arl (ι := Fin 2)).aN8
    rw [← hKs]
    exact hp.afH K hK
      ((K.wY a).afb hK)
      (fun z hz => gSQ (hKs.subset hz))
  have hji : InjOn (cL7 p side) Disk := by
    intro z hz w hw h
    have hh := hpi (gSQ hz) (gSQ hw) h
    have h0 := congrArg (fun x : P3 => x.1.1) hh
    have h1 := congrArg (fun x : P3 => x.1.2) hh
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hjR : MapsTo (cL7 p side) Disk R :=
    fun z hz => hDR (aSN.subset ⟨a z, gSQ hz, rfl⟩)
  have brJ (z : V2) (hz : z ∈ Disk) : cL7 p side z ∈ frontier R ↔ z ∈ Rim :=
    (kZ (a z) (gSQ hz)).trans (aaO8 hz).symm
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : PreconnectedSpace Disk := isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall (0 : V2) 1).isPreconnected
  let incoming : Disk × Unit → X := fun z =>
    p (((z.1 : V2) 0, (z.1 : V2) 1), sign * (1 - 2 * (z.2 : ℝ)))
  have mLC (z : Disk × Unit) :
      (((z.1 : V2) 0, (z.1 : V2) 1), sign * (1 - 2 * (z.2 : ℝ))) ∈ Cube := by
    refine ⟨mLB z.1.property, ?_⟩
    rcases hsign with h | h <;> rw [h] <;> constructor <;>
      linarith [z.2.property.1, z.2.property.2]
  have fgJ : Qm incoming := by
    have hc (i : Fin 2) : Qm (fun z : Disk × Unit => (z.1 : V2) i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    exact hp.continuousOn.comp_continuous ((hc 0 |>.prodMk (hc 1)).prodMk
      (continuous_const.mul (continuous_const.sub
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))) mLC
  have aaO9 (z : Disk × Unit) : incoming z ∈ R :=
    hDR (aSN.subset ⟨_, mLC z, rfl⟩)
  have hbase (z : Disk) : incoming (z, ⟨0, by norm_num⟩) ∈ cL7 p side '' Disk := by
    refine ⟨z, z.property, ?_⟩
    simp [incoming, cL7, sign]
  have hzero (z : Disk × Unit) : incoming z ∈ cL7 p side '' Disk ↔
      (z.2 : ℝ) = 0 := by
    constructor
    · rintro ⟨w, hw, hwz⟩
      have hh := congrArg Prod.snd (hpi (gSQ hw) (mLC z) hwz)
      change sign = sign * (1 - 2 * (z.2 : ℝ)) at hh
      rcases hsign with h | h <;> rw [h] at hh <;> linarith
    · intro h
      refine ⟨z.1, z.1.property, ?_⟩
      simp [incoming, cL7, h, sign]
  have hcover : D ⊆ (cL7 p side '' Disk) ∪ range incoming ∪ (∅ : Set X) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := aSN.symm.subset hx
    let w : V2 := ![z.1.1, z.1.2]
    have hw : w ∈ Disk := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i
      · exact abs_le.mpr hz.1.1
      · exact abs_le.mpr hz.1.2
    let t : Unit := ⟨(1 - sign * z.2) / 2, by
      rcases hsign with h | h <;> rw [h] <;> constructor <;> linarith [hz.2.1, hz.2.2]⟩
    refine Or.inl (Or.inr ⟨(⟨w, hw⟩, t), ?_⟩)
    apply congrArg p
    apply Prod.ext
    · rfl
    · change sign * (1 - 2 * ((1 - sign * z.2) / 2)) = z.2
      rcases hsign with h | h <;> rw [h] <;> ring
  obtain ⟨P, δ, positive, hPO, hδ, aqE, kO⟩ :=
    dO.Annuli.mJa hR he bJ1 hji hjR brJ
      hO ms8 incoming fgJ aaO9 hbase hzero
      (Q := univ) isCompact_univ isClosed_empty (fun _ _ => by simp) hcover
  exact ⟨P, δ, positive, hPO, hδ, aqE, fun q t => kO q (mem_univ _) t⟩
theorem aaOA
    {X α : Type*} [Qa X] [T2Space X]
    {e : α → Qc X V3} {R D : Set X}
    (hR : Qd R) (he : j3 e R) (hDR : D ⊆ R)
    (p : P3 → X) (hp : e5 e p Cube) (hpi : InjOn p Cube)
    (aSN : p '' Cube = D)
    (kZ : ∀ z ∈ Cube, p z ∈ frontier R ↔ |z.1.1| = 1 ∨ |z.1.2| = 1) :
    ∃ (P : (i : Bool) → uY e R (cL7 p i))
      (δ : Bool → ℝ) (positive : Bool → Bool),
      Disjoint ((P false).map '' (Disk ×ˢ I)) ((P true).map '' (Disk ×ˢ I)) ∧
      ∀ i, 0 < δ i ∧ δ i ≤ 1 / 2 ∧ ∀ (q : Disk) (t : I),
        (if positive i then (t : ℝ) ∈ Ico (-(δ i)) 0 else (t : ℝ) ∈ Ioc 0 (δ i)) →
          (P i).map ((q : V2), (t : ℝ)) ∉ D := by
  classical
  have egX (i : Bool) (z : V2) (hz : z ∈ Disk) :
      ((z 0, z 1), if i then (1 : ℝ) else -1) ∈ Cube := by
    refine ⟨mLB hz, ?_⟩
    cases i <;> norm_num
  have hc (i : Bool) : Qd (cL7 p i '' Disk) := by
    apply (isCompact_closedBall _ _).image_of_continuousOn
    exact hp.continuousOn.comp (by fun_prop) (fun z hz => egX i z hz)
  have hdis : Disjoint (cL7 p false '' Disk) (cL7 p true '' Disk) := by
    apply disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have hh := congrArg Prod.snd (hpi (egX true w hw) (egX false z hz) hwz)
    norm_num at hh
  obtain ⟨P0, δ0, pos0, hP0, hδ0, aaPb, ctg⟩ :=
    qVV hR he hDR p hp hpi aSN kZ false
      (hc true).isClosed.isOpen_compl (fun _ hx hy => disjoint_left.mp hdis hx hy)
  have aaPc : Qd (P0.map '' (Disk ×ˢ I)) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn P0.polyhedral.continuousOn
  have aaPd : cL7 p true '' Disk ⊆ (P0.map '' (Disk ×ˢ I))ᶜ := by
    rintro _ hx ⟨z, hz, rfl⟩
    exact hP0 hz hx
  obtain ⟨P1, δ1, pos1, hP1, hδ1, aaPe, c0o⟩ :=
    qVV hR he hDR p hp hpi aSN kZ true
      aaPc.isClosed.isOpen_compl aaPd
  let P : (i : Bool) → uY e R (cL7 p i) := Bool.rec P0 P1
  let δ : Bool → ℝ := Bool.rec δ0 δ1
  let positive : Bool → Bool := Bool.rec pos0 pos1
  refine ⟨P, δ, positive, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro _ hx ⟨z, hz, rfl⟩
    exact hP1 hz hx
  · intro i
    cases i
    · exact ⟨hδ0, aaPb, ctg⟩
    · exact ⟨hδ1, aaPe, c0o⟩
end PoincareMT.aY
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Cube" => Set.prod (Set.prod (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1)
local notation "OpenCube" => Set.prod (Set.prod (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)) (Ioo (-1 : ℝ) 1)
theorem aiV.aaB2
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qc (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 2)
    (hS : IsClosed S) (hSR : S ⊆ interior (p7 ι κ L)) :
    ∃ (p : P3 → lY ι κ L)
      (Q : Qc (lY ι κ L) V3)
      (J : SimplicialComplex ℝ V3),
      e5 e p Cube ∧ InjOn p Cube ∧ p '' Cube = D ∧
      Q.source = interior D ∧ Q.target = bbq ⁻¹' OpenCube ∧
      (∀ y, Q.symm y = p (bbq y)) ∧
      (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
      J.faces.Finite ∧ J.space ⊆ Q.target ∧ Convex ℝ J.space ∧
      MapsTo Q.symm J.space (interior (p7 ι κ L)) ∧
      (∀ x ∈ Q '' (S ∩ Q.source) ∩ J.space,
        (bbq x).2 ∈ Ioo (-(1/2 : ℝ)) (1/2) →
          x ∈ interior J.space) ∧
      (∀ z ∈ Cube, z.2 ∈ Ioo (-(1/2 : ℝ)) (1/2) → p z ∈ S →
        bbq.symm z ∈ interior J.space) ∧
      (∀ z ∈ Cube, (|z.1.1| = 1 ∨ |z.1.2| = 1) →
        p z ∈ frontier (p7 ι κ L)) ∧
      MapsTo p OpenCube (interior (p7 ι κ L)) ∧
      (∀ z ∈ Cube, p z ∈ frontier (p7 ι κ L) ↔
        |z.1.1| = 1 ∨ |z.1.2| = 1) := by
  obtain ⟨p,G,hp,_,hpi,himage,ahi,fq,_⟩ :=
    b.aaB3 he hdim hi
  obtain ⟨Q,hQs,hQt,bs3,hQ⟩ := mIz
    he.compatible p hp hpi himage fq
  have hmark : D ∩ frontier (p7 ι κ L) =
      aCn ι κ L (3 / 2) := by
    rcases b.position with ⟨hzero,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  have ayS (z : P3) (hz : z ∈ Cube) (hl : |z.1.1| = 1 ∨ |z.1.2| = 1) :
      p z ∈ frontier (p7 ι κ L) :=
    (hmark.symm.subset ((ahi z hz).mpr hl)).2
  have ae5 (z : P3) (_hz : z ∈ OpenCube) :
      Q.symm (bbq.symm z) = p z := by
    rw [bs3,bbq.apply_symm_apply]
  have hinner : MapsTo p OpenCube (interior (p7 ι κ L)) := by
    intro z hz
    have ht : bbq.symm z ∈ Q.target := by
      rw [hQt]
      change bbq (bbq.symm z) ∈ OpenCube
      simpa only [bbq.apply_symm_apply] using hz
    have hd : p z ∈ interior D := by
      rw [← ae5 z hz,← hQs]
      exact Q.map_target ht
    exact interior_mono b.a0c hd
  obtain ⟨J,hJ,hJQ,bze,hJR,sW,hall⟩ := aaB4
    hS hSR p hp.continuousOn ayS hinner Q bbq hQt ae5
  refine ⟨p,Q,J,hp,hpi,himage,hQs,hQt,bs3,hQ,hJ,hJQ,bze,hJR,sW,hall,ayS,hinner,?_⟩
  intro z hz
  constructor
  · intro cW
    exact (ahi z hz).mp (hmark.subset ⟨himage.subset ⟨z,hz,rfl⟩,cW⟩)
  · exact ayS z hz
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Cube" => closedBall (0 : V3) 1
local notation "atlas" => (fun _ : Unit => OpenPartialHomeomorph.refl V3)
theorem aaQr
    {j : V2 → V3} (P : uY atlas Cube j)
    (hopen : IsOpen ((Subtype.val : Cube → V3) ⁻¹' P.acw))
    (hPL : j3 atlas P.vY) :
    ∃ B r : Bool → Set V3,
      (∀ b, c8 ((ℝ × ℝ) × ℝ) (B b) (r b)) ∧
      B false ∪ B true = Cube ∧ B false ∩ B true = j '' Disk ∧
      (∀ b, j '' Disk ⊆ r b) ∧
      ∀ b, r b = (B b ∩ sphere (0 : V3) 1) ∪ j '' Disk := by
  classical
  obtain ⟨C,k,_,_,hC,hcover,hdis,hk,oL⟩ := P.aaQO hopen hPL
  let H := fun b => P.map '' (Disk ×ˢ bhA b)
  let T := fun b => P.map '' e1K b
  have fsJ (b : Bool) : H b ⊆ P.wR :=
    image_mono (prod_mono subset_rfl (f7I b))
  have aaQP (b : Bool) : P.adB b ⊆ H b := image_mono (aaQE b)
  have hCH (b : Bool) : C b ∩ H b = P.adB b := by
    apply Subset.antisymm
    · exact fun x hx => (hk b).2.2.2.2.2.2.2.1.subset ⟨hx.1,fsJ b hx.2⟩
    · exact fun x hx => ⟨(hk b).2.2.2.2.2.1 hx,aaQP b hx⟩
  have qWK (b : Bool) : Disjoint (C b) (H (!b)) := by
    apply disjoint_left.mpr
    intro x hxC hxH
    have aLX := (hk b).2.2.2.2.2.2.2.1.subset ⟨hxC,fsJ (!b) hxH⟩
    exact disjoint_left.mp (P.mLW b) aLX hxH
  let B := fun b => C b ∪ H b
  let r := fun b => (frontier (C b) \ (P.adB b \ P.aw0 b)) ∪
    (T b \ (P.adB b \ P.aw0 b))
  have hball (b : Bool) : c8 ((ℝ × ℝ) × ℝ) (B b) (r b) := by
    have cQ4 : P.adB b ⊆ frontier (C b) := by
      rw [(hk b).2.2.2.1]
      exact subset_union_right
    have iPH : (frontier (C b) \ P.adB b).Nonempty := by
      obtain ⟨x,hx,hxr⟩ := (hk b).1.sdiff_nonempty
      refine ⟨x, ?_, ?_⟩
      · rw [(hk b).2.2.2.1]
        exact Or.inl hx
      · intro hcap
        exact hxr ((hk b).2.2.2.2.1.subset ⟨hx,hcap⟩)
    exact (hC b).1.f7j (P.aaQH b)
      (P.aaQG b) cQ4 (P.qWH b)
      iPH (P.aaQJ b) (hCH b)
  have hHH : H false ∩ H true = j '' Disk := P.mLV
  have aaQQ (b : Bool) : Disjoint (j '' Disk) (P.adB b) := by
    apply disjoint_left.mpr
    intro x hx hc
    have hH := hHH.symm.subset hx
    apply disjoint_left.mp (P.mLW b) hc
    cases b
    · exact hH.2
    · exact hH.1
  have hCS (b : Bool) : C b ∩ sphere (0 : V3) 1 = k b := by
    apply Subset.antisymm
    · rintro x ⟨hxC,hxS⟩
      have ag8 : x ∈ frontier (C b) := by
        refine ⟨subset_closure hxC, ?_⟩
        intro aga
        have aaQR : x ∈ frontier Cube := by
          rwa [frontier_closedBall _ one_ne_zero]
        exact aaQR.2 (interior_mono (hk b).2.2.2.2.2.2.2.2 aga)
      rcases (hk b).2.2.2.1.subset ag8 with hxk | aLX
      · exact hxk
      · apply (hk b).1.1
        apply (P.qWI b).subset
        exact ⟨aLX,by rwa [frontier_closedBall _ one_ne_zero]⟩
    · intro x hx
      exact ⟨(hk b).2.2.1 hx,(hk b).2.1 hx⟩
  have mLv (b : Bool) : r b = (B b ∩ sphere (0 : V3) 1) ∪ j '' Disk := by
    change (frontier (C b) \ (P.adB b \ P.aw0 b)) ∪
      ((P.map '' e1K b) \ (P.adB b \ P.aw0 b)) = _
    rw [(hk b).2.2.2.1,P.aaQK,frontier_closedBall _ one_ne_zero]
    change _ = ((C b ∪ H b) ∩ sphere (0 : V3) 1) ∪ j '' Disk
    rw [union_inter_distrib_right,hCS b]
    ext x
    have hkr : x ∈ k b ∩ P.adB b ↔ x ∈ P.aw0 b :=
      (hk b).2.2.2.2.1 ▸ Iff.rfl
    have hHr : x ∈ H b ∩ sphere (0 : V3) 1 → x ∈ P.adB b → x ∈ P.aw0 b := by
      intro hx hc
      apply (P.qWI b).subset
      exact ⟨hc,by simpa only [frontier_closedBall _ one_ne_zero] using hx.2⟩
    have hJr : x ∈ j '' Disk → x ∉ P.adB b :=
      fun hx => disjoint_left.mp (aaQQ b) hx
    simp only [mem_union,mem_sdiff,mem_inter_iff] at hkr hHr ⊢
    tauto
  refine ⟨B,r,hball,?_,?_,?_,mLv⟩
  · change (C false ∪ H false) ∪ (C true ∪ H true) = Cube
    calc
      _ = (H false ∪ H true) ∪ (C false ∪ C true) := by ac_rfl
      _ = Cube := by rw [P.aaQI]; exact oL
  · ext x
    change (x ∈ C false ∪ H false ∧ x ∈ C true ∪ H true) ↔ x ∈ j '' Disk
    rw [← hHH]
    constructor
    · rintro ⟨h0,h1⟩
      rcases h0 with hC0 | hH0
      · rcases h1 with hC1 | hH1
        · exact (disjoint_left.mp hdis hC0 hC1).elim
        · exact (disjoint_left.mp (qWK false) hC0 hH1).elim
      · rcases h1 with hC1 | hH1
        · exact (disjoint_left.mp (qWK true) hC1 hH0).elim
        · exact ⟨hH0,hH1⟩
    · intro h
      exact ⟨Or.inr h.1,Or.inr h.2⟩
  · intro b x hx
    have hxH : x ∈ H (!b) := by
      have hh := hHH.symm.subset hx
      cases b
      · exact hh.2
      · exact hh.1
    have aLX : x ∉ P.adB b := fun h =>
      disjoint_left.mp (P.mLW b) h hxH
    apply Or.inr
    refine ⟨?_, fun h => aLX h.1⟩
    obtain ⟨z,hz,rfl⟩ := hx
    refine ⟨(z,0),Or.inr ⟨hz,?_⟩,P.central z hz⟩
    cases b <;> simp
end PoincareMT.aY.uY
end
section
open Set Geometry aoI
namespace PoincareMT.aY.aeQ
open bc0
theorem aaTs
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] [Finite ι]
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (d r : ι → Set E) (hd : ∀ i, c8 ℝ (d i) (r i))
    (hsub : ∀ i, d i ⊆ convexHull ℝ (s : Set E))
    (lW : ∀ i, r i = d i ∩ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)))
    (hdis : Pairwise fun i j => Disjoint (d i) (d j))
    (agu : ∀ i, Disjoint (d i) (s : Set E))
    (hnr : ∀ i, ∀ t : Finset E, t ⊆ s → t.card = 2 → ¬ r i ⊆ convexHull ℝ (t : Set E)) :
    ∃ (F : (ℝ × ℝ) →ᴬ[ℝ] E) (c : ι → Fin 3) (a b : ι → ℝ),
      Function.Injective F ∧ F '' vertices = (s : Set E) ∧
      F '' base = convexHull ℝ (s : Set E) ∧
      (∀ i, a i ∈ Ioo (0 : ℝ) 1) ∧ (∀ i, b i ∈ Ioo (0 : ℝ) 1) ∧
      Nat.card {i : ι // ∃ j, c j = c i ∧ a i < a j} + Nat.card (range c) = Nat.card ι ∧
      Nat.card (range c) ≤ 3 ∧
      ∃ (n : {i : ι // ∃ j, c j = c i ∧ a i < a j} → ι)
        (M : {i : ι // ∃ j, c j = c i ∧ a i < a j} → Set E),
        Function.Injective M ∧
        ∀ i, c (n i) = c i ∧ a i < a (n i) ∧ b i < b (n i) ∧
          c8 (ℝ × ℝ) (M i)
            (d i ∪ (d (n i) ∪ F '' (asg (c i) '' bKf (a i) (b i) (a (n i)) (b (n i))))) ∧
          M i ∩ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) =
            F '' (asg (c i) '' bKf (a i) (b i) (a (n i)) (b (n i))) ∧
          M i ∩ (⋃ k, d k) = d i ∪ d (n i) ∧
          (∀ x ∈ M i \ (d i ∪ d (n i)),
            connectedComponentIn (convexHull ℝ (s : Set E) \ ⋃ k, d k) x = M i \ (d i ∪ d (n i)) ∧
            closure (connectedComponentIn (convexHull ℝ (s : Set E) \ ⋃ k, d k) x) = M i) ∧
          (∀ side : Bool,
            let e := cc2 F (c i) side
            let lo := if side then a i else b i
            let hi := if side then a (n i) else b (n i)
            Function.Injective e ∧ ({e 0,e 1} : Finset E) ∈ K.faces ∧
              ({e 0,e 1} : Finset E) ⊆ s ∧ ({e 0,e 1} : Finset E).card = 2 ∧
              lo < hi ∧ Disjoint (e '' Ioo lo hi) (⋃ k, d k) ∧
              e lo ∈ ⋃ k, d k ∧ e hi ∈ ⋃ k, d k) ∧
          ∃ G : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ M i,
            G.f8 ∧
            (∀ x, (G x : E) ∈ d i ↔ (x : ℝ × ℝ).2 = 0) ∧
            (∀ x, (G x : E) ∈ d (n i) ↔ (x : ℝ × ℝ).2 = 1) ∧
            (∀ x, (G x : E) ∈ cc2 F (c i) false '' Icc (b i) (b (n i)) ↔
              (x : ℝ × ℝ).1 = 0) ∧
            (∀ x, (G x : E) ∈ cc2 F (c i) true '' Icc (a i) (a (n i)) ↔
              (x : ℝ × ℝ).1 = 1) := by
  obtain ⟨F,R,c,a,b,hRF,hFR,n8,am4,cW,ha,hb,kgf,hcard,hbound,n,M,mMJ,z4⟩ :=
    aaTz K hs hs3 d r hd hsub lW hdis agu hnr
  refine ⟨F,c,a,b,hRF.injective,am4,n8,ha,hb,hcard,hbound,n,M,mMJ,?_⟩
  intro i
  obtain ⟨hnc,hlt,hM,hMQ,abZ,hMT,hcomp,G,hG,hGW,hGZ,hGL,hGR⟩ := z4 i
  have hDQ := (lW i).symm.trans (kgf i)
  have hZQ := (lW (n i)).symm.trans (kgf (n i))
  rw [hnc] at hZQ
  have hne : (i : ι) ≠ n i := fun he => (he ▸ hlt).false
  obtain ⟨hau,hbv,hleft,hright,hp,hq,hu,hv⟩ :=
    aaT6 F hRF.injective (c i) (ha i).1 (hb i).1
      (ha (n i)).1 (hb (n i)).1 (hdis hne) hMQ hMT hDQ hZQ
  refine ⟨hnc,hlt,hbv,hM,hMQ,hMT,hcomp,?_,G,hG,hGW,hGZ,?_,?_⟩
  · intro side
    obtain ⟨heK,hes,he2⟩ := aaT7 K hs F hRF.injective am4 (c i) side
    refine ⟨qXT F hRF.injective (c i) side,heK,hes,he2,?_⟩
    cases side
    · exact ⟨hbv,hleft,hp,hu⟩
    · exact ⟨hau,hright,hq,hv⟩
  · simpa only [iPT,Bool.false_eq_true,if_false] using hGL
  · simpa only [iPT,if_true] using hGR
end PoincareMT.aY.aeQ
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "B" => agD (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
theorem ab0o
    {α β : Type*} {e : α → Qc X V3}
    {d : β → Qc X V3}
    (hI : alo e R) (hd : aex (Fin 2) (Fin 1) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 2) (Fin 1) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (j : V2 → X) (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z)) (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z = dKc L z) :
    ∃ g : H ≃ₜ H,
      bbz e d (bjS (Fin 2) (Fin 1) L g) ∧
      Nonempty (phi.HomotopyRel ⟨g, g.continuous⟩ B) ∧
      Nonempty ((ContinuousMap.id H).HomotopyRel ⟨g, g.continuous⟩ B) := by
  obtain ⟨a, ha, a8q, P, _hPU, hmark, _hopen, _heK, _hK, _hb,
    _hint, _hfront, _hoverlap, hcover, HP, u, hu, hvalue, _hboundary, _hmem,
    jG, j4, ahi⟩ :=
    ab0p hI hd phi jw F
      j hj hemb hDR kZ lW isOpen_univ (subset_univ _)
  have o8 : a / 2 < p - a / 2 := by linarith
  exact P.ab0q hd hI.1 ha o8 HP u hu hvalue jG j4
    hmark ahi hcover phi F
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.cpf
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem qUg
    {X ι E : Type*} [Qa X] [T2Space X]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qc X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {D U W : Set E} {a b : E}
    (hD : c8 P2 D (U ∪ W))
    (hU : c8 ℝ U {a, b}) (hW : c8 ℝ W {a, b})
    (hUW : U ∩ W = {a, b}) (hab : a ≠ b)
    {v f : E → X} (hv : e5 e v D) (hf : e5 e f D)
    (hvi : InjOn v D) (hfi : InjOn f D) (aas : EqOn v f W)
    (kS : (v '' D) ∩ (f '' D) = f '' W)
    {R : Set X} (hvR : MapsTo v D R) (hfR : MapsTo f D R)
    (dIl : ∀ x ∈ D, v x ∈ frontier R ↔ x ∈ U)
    (aBq : ∀ x ∈ D, f x ∈ frontier R ↔ x ∈ U) :
    ∃ g : P2 → X, e5 e g ccZ.whole ∧
      InjOn g ccZ.whole ∧ MapsTo g ccZ.whole R ∧
      (∀ x ∈ ccZ.whole, g x ∈ frontier R ↔ x ∈ frontier ccZ.whole) ∧
      g '' ccZ.whole = v '' D ∪ f '' D := by
  let maps : Bool → E → X := fun i ↦ if i then f else v
  have hmaps : ∀ i, e5 e (maps i) D := by intro i; cases i <;> assumption
  have acwa : ∀ i, InjOn (maps i) D := by intro i; cases i <;> assumption
  have acwb : ∀ i, MapsTo (maps i) D R := by intro i; cases i <;> assumption
  have acwc : ∀ i x, x ∈ D → (maps i x ∈ frontier R ↔ x ∈ U) := by
    intro i; cases i <;> assumption
  have himage : v '' W = f '' W := image_congr aas
  have bcj : (v '' D) ∩ (f '' D) = v '' W := kS.trans himage.symm
  obtain ⟨g, hg, hgi, _, hgR, aQQ, rBi, _⟩ :=
    ccZ.acu2 he (fun _ ↦ D) (fun _ ↦ U)
      (fun _ ↦ W) (fun _ ↦ a) (fun _ ↦ b) maps R (fun _ ↦ hD) (fun _ ↦ hU)
      (fun _ ↦ hW) (fun _ ↦ hUW) (fun _ ↦ hab) hmaps acwa himage
      (aas (hW.1 (by simp))) (aas (hW.1 (by simp))) bcj acwb acwc
  refine ⟨g, hg, hgi, hgR, aQQ, ?_⟩
  rw [← ccZ.egN, image_union, rBi false, rBi true]
  rfl
end PoincareMT.aY.dO.Annuli.cpf
end
