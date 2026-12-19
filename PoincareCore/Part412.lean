/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import PoincareCore.Part408
import PoincareCore.Part406
import PoincareCore.Part409
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => EuclideanSpace
local notation:max "Qg" => IsManifold
local notation:max "Qh" => MeasurableSpace
local notation:max "Qi" => NormedSpace
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => BorelSpace
local notation:max "Ql" => TangentSpace
local notation:max "Qm" => ContMDiffOn
local notation:max "Qn" => ConnectedSpace
local notation:max "Qo" => DecidableEq
local notation:max "Qp" => PartialDiffeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open nD Proofs.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qd E₃ G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qg (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQ8
    (P : alX.{u}) (hJI : Icc (-1 : ℝ) 0 ⊆ J)
    (N : d9 (G.limit.flow.metric 0))
    {K : Set G.limit.rS.carrier} (hK : Qe K) (hNK : N.carrier ⊆ K)
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun s => oP (G.limit.flow.metric s) N.cO)) :
    ∀ᶠ k in atTop, Icc (-1 : ℝ) 0 ⊆ Icc (-G.exhaustion.time k) 0 ∧
      K ⊆ G.exhaustion.space k ∧
      aiP N.epsilon (Ioc (-1 : ℝ) 0)
        (avJ (G.embedding k) N.cO) := by
  let D := fun s => oP (G.limit.flow.metric s) N.cO
  obtain ⟨eta, jh, cmi⟩ := lXF
    N.epsilon_pos (fun _ hs => hs.2) D acg
  let K0 : Set n6 :=
    ({0} : Set E₂) ×ˢ Icc (-N.epsilon⁻¹) N.epsilon⁻¹
  obtain ⟨A, hA, hcov⟩ := flJ
    (isCompact_Icc : Qe (Icc (-1 : ℝ) 0))
    (fun _ hs => hs.2.trans_lt zero_lt_one)
    (isCompact_singleton.prod isCompact_Icc : Qe K0) (Nat.floor N.epsilon⁻¹)
  let rho := eta / (A + 1)
  have jD : 0 < rho := div_pos jh (by positivity)
  have cQ : A * rho ≤ eta := by
    have heq : (A + 1) * rho = eta := by dsimp only [rho]; field_simp
    nlinarith only [heq, jD]
  filter_upwards [xQM G P N
    (Nat.floor N.epsilon⁻¹) le_rfl isCompact_Icc hJI hK hNK jD] with k hk
  let B := avJ (G.embedding k) N.cO
  have hB (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) :
      akJ N.epsilon (B s) :=
    pr3 (G.embedding k)
      (G.exhaustion.ak0 k) N.acz
      (fun z hz => hk.2.1 (hNK (N.a4z hz.2)))
      (hk.1 (Ioc_subset_Icc_self hs))
  refine ⟨hk.1, hk.2.1, cmi B hB ?_⟩
  intro s hs z hz j hj v
  have hcenter : (0, z.2) ∈ (chartAt E₂ z.1).target ×ˢ
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    simpa only [aVm] using
      (chartAt E₂ z.1).map_source (mem_chart_source E₂ z.1)
  have h := hcov s (Ioc_subset_Icc_self hs) z.1 (B s) (D s) N.epsilon (hB s hs)
    (acg.1 s hs) (0, z.2) ⟨mem_singleton 0, hz.1.le, hz.2.le⟩ hcenter rho jD.le
    (fun r hr i l => (hk.2.2 s (Ioc_subset_Icc_self hs) z.1 z.2 hz r hr i l).le) j hj v
  simpa only [aVm] using h.trans cQ
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xRj
    (P : aqZ.{u}) {g0 : k5}
    (standard : agj g0)
    {T K D c : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ azj aIQ aI8 : ℝ,
      1 / 2 < azj ∧ azj < aIQ ∧ aIQ < 1 ∧
      g0.s9.radius + 5 < aI8 ∧
      ∀ cnJ : ℝ, ∃ A adu aeY : ℝ,
        cnJ < A ∧ aI8 < A ∧
        g0.s9.radius + 5 < A ∧ 0 < adu ∧ adu ≤ 1 / 2 ∧
        0 < aeY ∧
        ∀ (F : kW.{u}), F.n5 = g0 →
        ∀ (O dqC : adG F), HEq O.anT standard.flow →
          ai7 F →
        ∀ {constants : agd} (setup : a76 constants)
          {start nO aKn : ℝ},
          cbR setup F dqC start nO aKn → aKn ≤ aeY →
          O.H ∈ abg dqC ∩ Ici start →
        ∀ (C : l5.{u}) {U : Set C.carrier} (_hU : IsOpen U)
          {Q a : ℝ} (ha : a ∈ Ico (-T) 0),
        ∀ E : rJ F C O.H Q (Icc a 0) U,
          (∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U,
            (F.connection (O.H + s / Q)).aF (E.forward s hs x) ≤ K * Q) →
          let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
          let t := O.H + a / Q
          let d := (O.H - t) / (F.parameters.h t) ^ 2
          ∀ (aAm : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
          ∀ (i : Fin (F.event t aAm).w6) (contact : C.carrier),
            contact ∈ U → E.forward a bottom contact ∈ ((F.event t aAm).caps i).carrier →
            (∀ x ∈ U, (F.metric t).edist (E.forward a bottom contact)
              (E.forward a bottom x) ≤ ENNReal.ofReal (D / Real.sqrt Q)) →
            (F.parameters.h t) ^ 2 ≤ 1 →
          ∀ eta : ℝ, 0 < eta → eta ≤ adu →
            (∀ (J : Set ℝ) (V : Set (F.slice t).carrier)
              (f : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J V)
              (initial : asT F t aAm i A),
              atT F O.anT A eta f initial.chart →
              ∀ (s : ℝ) (hs : s ∈ J), s ≤ aIQ →
              ∀ z ∈ F.n5.metric.ball 0 A,
                c / (2 * (1 - s) * (F.parameters.h t) ^ 2) ≤
                  (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
                    (f.forward s hs (initial.chart z))) →
            bJn F O t aAm i A eta aIQ →
            0 < d ∧ d < azj ∧
              ∃ closed : rJ F (F.slice t) t
                  ((F.parameters.h t)⁻¹ ^ 2) (Icc 0 d)
                  ((F.metric t).ball ((F.event t aAm).caps i).tip
                    (A * F.parameters.h t)),
                ∃ initial : asT F t aAm i A,
                  atT F O.anT A eta closed initial.chart ∧
                  (∀ hs z, z ∈ (F.metric t).ball ((F.event t aAm).caps i).tip
                    (A * F.parameters.h t) → HEq (closed.forward 0 hs z) z) ∧
                  (∀ x ∈ U, E.forward a bottom x ∈
                    (F.metric t).ball ((F.event t aAm).caps i).tip
                      (aI8 * F.parameters.h t)) ∧
                  (∀ x ∈ U, E.forward a bottom x ∈
                    (F.metric t).ball ((F.event t aAm).caps i).tip
                      (A * F.parameters.h t)) ∧
                  ∀ htop hzero x, x ∈ U →
                    HEq (closed.forward d htop (E.forward a bottom x))
                      (E.forward 0 hzero x) := by
  obtain ⟨azj, aIQ, ht1, bA2, ht2, _hsigma, _hsigma1, apU⟩ :=
    lX1 hc hT hK.le
  obtain ⟨aI8, b0t, w7⟩ := xRk g0 hD hK hc
  refine ⟨azj, aIQ, aI8, ht1, bA2, ht2, b0t, ?_⟩
  intro cnJ
  obtain ⟨A, adu, aeY, _hApos, d55, aqQ, a5R, aPB, iv1⟩ :=
    lXT P standard
      (by linarith only [ht1]) (bA2.trans ht2) (max aI8 cnJ)
  have eVh : aI8 < A := (le_max_left _ _).trans_lt d55
  have hRA : cnJ < A := (le_max_right _ _).trans_lt d55
  have hA := b0t.trans eVh
  refine ⟨A, adu, aeY, hRA, eVh, hA, aqQ, a5R, aPB, ?_⟩
  intro F z5 O dqC oq ab5 constants setup start nO aKn
    aSb hdelta htime C U hU Q a ha E hscalar
  dsimp only
  intro aAm hn i contact kS hcap azo ju eta jh auU hbound aSc
  let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2.le⟩
  let t := O.H + a / Q
  let h := F.parameters.h t
  let d := (O.H - t) / h ^ 2
  let V := E.forward a bottom '' U
  let W := (F.metric t).ball ((F.event t aAm).caps i).tip (A * h)
  have hQ := E.iO
  have hh : 0 < h :=
    F.parameters.h_pos t (F.ao7 (F.aiI aAm))
  have htH : t < O.H := add_lt_of_neg_right _ (div_neg_of_neg_of_pos ha.2 hQ)
  have czu : F.n5.s9.radius + 5 < A := z5.symm ▸ hA
  have hfloor := fm5 O aAm i
    (by linarith only [ht1, bA2]) czu htH hbound aSc
    (E.forward a bottom contact) hcap
  have nT (x : C.carrier) (hx : x ∈ U) :
      E.forward a bottom x ∈ (F.metric t).ball ((F.event t aAm).caps i).tip (aI8 * h) :=
    w7 F z5 C ha.2 E aAm i contact hcap hfloor
      (hscalar a bottom contact kS) azo x hx
  have dE3 (x : C.carrier) (hx : x ∈ U) : E.forward a bottom x ∈ W := by
    have cTx := nT x hx
    change (F.metric t).edist _ _ < ENNReal.ofReal (aI8 * h) at cTx
    change (F.metric t).edist _ _ < ENNReal.ofReal (A * h)
    exact cTx.trans_le
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right eVh.le hh.le))
  have aoM := lX2 O E hU ha.2 aAm i czu hK.le
    ht1 bA2 ht2 apU (by linarith only [ha.1]) contact kS hcap
      (fun s hs => hscalar s hs contact kS) hbound aSc
  have cyy : d < azj := by
    apply (div_lt_iff₀ (sq_pos_of_pos hh)).mpr
    apply (mul_lt_mul_iff_right₀ hQ).mp
    calc
      Q * (O.H - t) = -a := by dsimp only [t]; field_simp [hQ.ne']; ring
      _ < azj * (Q * h ^ 2) := aoM
      _ = Q * (azj * h ^ 2) := by ring
  obtain ⟨hd, f, cJV, iv2⟩ :=
    xRl E hU ha.2 h hh
  have hyV : E.forward a bottom contact ∈ V := mem_image_of_mem _ kS
  obtain ⟨e, initial, comparison, fm6⟩ :=
    Proofs.je.lXN O aAm i czu V f cJV
      (E.forward a bottom contact) hyV hcap (cyy.trans bA2) aSc
  have lB : t + d / (h⁻¹ ^ 2) = O.H := by
    rw [dTP]
    dsimp only [d]
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hh).ne']
    ring
  obtain ⟨closed, hclosed, fm7, _old, _contact⟩ := iv1
    F z5 O.anT oq ab5 dqC setup aSb hdelta t aAm hn i d
      hd cyy.le W V e f initial eta jh auU comparison ju
      (lB.symm ▸ htime) fm6 cJV (E.forward a bottom contact)
      (dE3 contact kS) hyV
  refine ⟨hd, cyy, closed, initial, hclosed, fm7, nT, dE3, ?_⟩
  intro htop hzero x hx
  have heq : closed.forward d htop (E.forward a bottom x) =
      f.forward d htop (E.forward a bottom x) := by
    apply rH.ebb closed f hd.le Subset.rfl Subset.rfl
      (E.forward a bottom x) (dE3 x hx) (mem_image_of_mem _ hx)
    exact eq_of_heq ((fm7 _ _ (dE3 x hx)).trans
      (cJV _ _ (mem_image_of_mem _ hx)).symm)
  exact (heq_of_eq heq).trans (iv2 htop hzero x hx)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance affU : Qc (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance affV : Qi ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance affW :
    Qc V := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance affX :
    Qi ℝ V := ContinuousLinearMap.toNormedSpace
variable {S : aew.{u}} {J : Set ℝ}
  (G : ab9 S J)
private local instance affY : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance affZ : Qd E G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance aff0 : Qg (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
theorem xNW (P : alX.{u})
    (c : ℝ) (hc : c ∈ J) (j : ℕ)
    (q : G.limit.rS.carrier) (hq : q ∈ G.exhaustion.space j) :
    let U : TopologicalSpace.Opens G.limit.rS.carrier :=
      ⟨G.exhaustion.space j, G.exhaustion.ak0 j⟩
    ∃ R ρ : ℝ, 0 < ρ ∧ 2 * ρ < R ∧
      ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E U ∞,
        Φ.source = Metric.ball 0 R ∧ Φ 0 = ⟨q, hq⟩ ∧
        (∀ z ∈ Metric.ball 0 R,
          (Φ z).val = (extChartAt (𝓡 3) q).symm ((extChartAt (𝓡 3) q) q + z)) ∧
        ∃ a0 b0 : ℝ, 0 < a0 ∧ 0 ≤ b0 ∧
          ∀ m : ℕ, ∃ Z : ℝ, 1 ≤ Z ∧ ∀ᶠ k : ℕ in atTop,
            ∃ ht : c ∈ Icc (-G.exhaustion.time k) 0,
              G.exhaustion.space j ⊆ G.exhaustion.space k ∧
              ∀ g : RiemannianMetric 3 U,
                (∀ (x : U) (v w : TangentSpace (𝓡 3) x),
                  g.inner x v w = (G.embedding k).abL c ht x.val
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) x w)) →
                (∀ z ∈ Metric.closedBall 0 (2 * ρ), ∀ v : E,
                  a0 * ‖v‖ ^ 2 ≤ g.c7 Φ z v v ∧
                    g.c7 Φ z v v ≤ b0 * ‖v‖ ^ 2) ∧
                (∀ z ∈ Metric.closedBall 0 ρ, ∀ n ≤ m,
                  ‖iteratedFDeriv ℝ n (g.c7 Φ) z‖ ≤ Z) := by
  let U : TopologicalSpace.Opens G.limit.rS.carrier :=
    ⟨G.exhaustion.space j, G.exhaustion.ak0 j⟩
  let qU : U := ⟨q, hq⟩
  obtain ⟨R, hR, Φ, hsource, hzero, hmap, adr⟩ :=
    xNX U qU
  let ρ := R / 4
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρR : 2 * ρ < R := by dsimp only [ρ]; linarith
  let native := extChartAt (𝓡 3) q
  let z0 : E := native q
  let K : Set E := (fun z : E => z0 + z) '' Metric.closedBall 0 (2 * ρ)
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : E) (2 * ρ)).image (continuous_const.add continuous_id)
  have hKt : K ⊆ native.target := by
    rintro y ⟨z, hz, rfl⟩
    exact (adr z (Metric.closedBall_subset_closedBall hρR.le hz)).1
  have htarget (z : E) (hz : z ∈ Metric.ball 0 R) : z0 + z ∈ native.target :=
    (adr z (Metric.ball_subset_closedBall hz)).1
  have hconv := ix5 P G q c hc
  let B := fun k y => ContinuousLinearMap.a77
    (p := 2) (q := 2) (𝕜 := ℝ)
    (fun a b : Fin 3 => azQ (G.embedding k) q a b (c, y))
  have hpos : ∀ y ∈ K, ∀ v : E, v ≠ 0 →
      0 < (G.limit.flow.metric c).c7 native.symm y v v := by
    intro y hy v hv
    have hi : (mfderiv (𝓡 3) (𝓡 3) native.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) (x := q) (hKt hy))
    have hv' : mfderiv (𝓡 3) (𝓡 3) native.symm y v ≠ 0 := by
      intro h
      apply hv
      apply hi.injective
      simpa only [map_zero] using h
    exact (G.limit.flow.metric c).pos _ _ hv'
  obtain ⟨a0, ha0, b0, hb0, afR⟩ :=
    lV4
      (isOpen_extChartAt_target q) hK hKt hconv.smooth hpos 0
      (fun n _ => hconv.aX1 n K hK hKt)
  refine ⟨R, ρ, hρ, hρR, Φ, hsource, hzero, hmap, a0, b0, ha0,
    zero_le_one.trans hb0, ?_⟩
  intro m
  obtain ⟨_a, _ha, Z, hZ, qO⟩ :=
    lV4
      (isOpen_extChartAt_target q) hK hKt hconv.smooth hpos m
      (fun n _ => hconv.aX1 n K hK hKt)
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [afR, qO, eventually_ge_atTop j,
    G.exhaustion.bJr {c} isCompact_singleton (singleton_subset_iff.mpr hc)]
    with k hqk hjk hjk' htime
  have ht := htime (mem_singleton c)
  have oD : G.exhaustion.space j ⊆ G.exhaustion.space k :=
    G.exhaustion.avu hjk'
  refine ⟨ht, oD, ?_⟩
  intro g d7
  have hcoeff (z : E) (hz : z ∈ Metric.ball 0 R) :
      g.c7 Φ z = B k (z0 + z) :=
    pN3 (L := G.limit) (G.embedding k)
      (G.exhaustion.ak0 k) U qU oD c ht g d7 Φ hsource hmap hz (htarget z hz)
  constructor
  · intro z hz v
    have hzR : z ∈ Metric.ball 0 R := Metric.closedBall_subset_ball hρR hz
    have hzK : z0 + z ∈ K := mem_image_of_mem _ hz
    rw [hcoeff z hzR]
    refine ⟨(hqk _ hzK).2.2 v, ?_⟩
    have hnorm : ‖B k (z0 + z)‖ ≤ b0 := by
      have h := (hqk _ hzK).2.1 0 le_rfl
      rw [norm_iteratedFDeriv_zero] at h
      exact h
    calc
      B k (z0 + z) v v ≤ ‖B k (z0 + z) v v‖ := le_abs_self _
      _ ≤ ‖B k (z0 + z) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖B k (z0 + z)‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (b0 * ‖v‖) * ‖v‖ := by gcongr
      _ = b0 * ‖v‖ ^ 2 := by ring
  · intro z hz n hn
    have hz2 : z ∈ Metric.closedBall 0 (2 * ρ) :=
      Metric.closedBall_subset_closedBall (by linarith) hz
    have hzR : z ∈ Metric.ball 0 R := Metric.closedBall_subset_ball hρR hz2
    rw [xNY (L := G.limit) (G.embedding k)
      (G.exhaustion.ak0 k) U qU oD c ht g d7 Φ hsource hmap htarget n hzR]
    exact (hjk _ (mem_image_of_mem _ hz2)).2.1 n hn
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xPK
    {ι : Type*} (a5S : afB.{u})
    (F : ℕ → kW.{u}) (base t Q r : ℕ → ℝ)
    (hQ : ∀ k, 0 < Q k) (hfloor : ∀ k, (r k)⁻¹ ^ 2 ≤ Q k)
    (bm6 : ∀ k, (F k).parameters.epsilon = a5S.setup.epsilon)
    (hC : ∀ k, (F k).parameters.C = a5S.setup.C)
    (axr : ∀ k, apl (F k) (Ico 0 (base k)) (r k))
    (ivb : ∀ k, t k ∈ Ico 0 (base k))
    (ivc : ∀ k, t k ∈ (F k).vO)
    {X : Type v} [Qb X] [Qd E X]
    [Qg (𝓡 3) ∞ X] [T2Space X] [T3Space X] [Qn X]
    (g : RiemannianMetric 3 X) (D : aO g) (hcomplete : mC g)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (hcover : (⋃ k, U k) = univ) (hcompact : ∀ k, Qe (closure (U k)))
    (p : X) (hp : ∀ k, p ∈ U k)
    (psi : ∀ k, Qp (𝓡 3) (𝓡 3) X ((F k).slice (t k)).carrier ∞)
    (hsource : ∀ k, (psi k).source = U k)
    (c : ι → Qp (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i m K, Qe K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        ((ac3 ((F k).metric (t k)) (Q k) (hQ k)).c7
          (psi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop K) :
    ∀ x, 2 ≤ D.aF x →
      (∃ N : d9 g, N.connection = D ∧ N.epsilon = 2 * a5S.setup.epsilon ∧
        D.aF x ≤ (4 * max 1 a5S.setup.C) * D.aF N.center) ∨
          Qe (univ : Set X) := by
  have cQ : 2 * a5S.setup.epsilon < 1 / 2 :=
    (a5S.aiz.fmR.trans
      a5S.aiz.fXa).trans_lt (by norm_num)
  have aeV : a5S.setup.epsilon ≤ 1 / 200 :=
    a5S.aiz.fXb.trans (min_le_left _ _)
  intro x hx
  have bTG : 1 < D.aF x := lt_of_lt_of_le (by norm_num) hx
  have hxpos : 0 < D.aF x := lt_trans zero_lt_one bTG
  have ae8 := pFB
    F base t Q r hQ hfloor g D U hU hmono hcover psi hsource c aJM nQ x bTG
      bm6 hC axr ivb ivc
  have ahJ (R : ℝ) (hR : 0 < R) : ∃ j, ∀ᶠ k in atTop,
      (ac3 ((F k).metric (t k)) (Q k) (hQ k)).ball (psi k x) R ⊆
        psi k '' U j :=
    lWj
      (fun k => ac3 ((F k).metric (t k)) (Q k) (hQ k))
      g hcomplete U hU hmono hcover psi hsource c aJM (fun i => nQ i 0) x hR
  exact pFo F t Q hQ g D
    U hU hmono hcover hcompact p hp psi hsource c aJM nQ x hxpos ahJ
    a5S.setup.epsilon_pos cQ aeV a5S.setup.C_pos
    (ae8.mono fun _ hk => hk.2)
theorem xOB
    {ι : Type*} (a5S : afB.{u})
    (F : ℕ → kW.{u}) (base t Q r : ℕ → ℝ)
    (hQ : ∀ k, 0 < Q k) (hfloor : ∀ k, (r k)⁻¹ ^ 2 ≤ Q k)
    (bm6 : ∀ k, (F k).parameters.epsilon = a5S.setup.epsilon)
    (hC : ∀ k, (F k).parameters.C = a5S.setup.C)
    (axr : ∀ k, apl (F k) (Ico 0 (base k)) (r k))
    (ivb : ∀ k, t k ∈ Ico 0 (base k))
    (ivc : ∀ k, t k ∈ (F k).vO)
    {X : Type u} [Qb X] [Qd E X] [Qg (𝓡 3) ∞ X]
    [Qh X] [Qk X] [T2Space X] [T3Space X]
    [SecondCountableTopology X] [Qn X]
    (g : RiemannianMetric 3 X) (D : aO g)
    (h04 : kD.{u}) (hcomplete : mC g)
    (yZ : ∀ x, D.aaO x)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (hcover : (⋃ k, U k) = univ) (hcompact : ∀ k, Qe (closure (U k)))
    (p : X) (hp : ∀ k, p ∈ U k)
    (psi : ∀ k, Qp (𝓡 3) (𝓡 3) X ((F k).slice (t k)).carrier ∞)
    (hsource : ∀ k, (psi k).source = U k)
    (c : ι → Qp (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i m K, Qe K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        ((ac3 ((F k).metric (t k)) (Q k) (hQ k)).c7
          (psi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop K)
    {κ : Type*} (V : κ → TopologicalSpace.Opens X) [∀ i, Qn (V i)]
    (tau : κ → ℝ) (kB : ∀ i, 0 < tau i)
    (L : ∀ i, bY 3 (V i) (Icc (-tau i) 0))
    (d7 : ∀ i (x : V i) (v w : Ql (𝓡 3) x),
      ((L i).metric 0).inner x v w = g.inner x.val v w)
    (dUH : ∀ i t, t ∈ Icc (-tau i) 0 → ∀ x,
      ((L i).connection t).aaO x)
    (a4A : ∀ x y z : X, ∃ i, x ∈ V i ∧ y ∈ V i ∧ z ∈ V i) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, D.iQ x ≤ B := by
  classical
  by_cases hzero : ∀ x, D.aF x = 0
  · refine ⟨1, zero_lt_one, fun x => ?_⟩
    have hbound := D.cq0
      (h04.acO 3 X g D) x (yZ x)
    rw [hzero x] at hbound
    exact hbound.trans zero_le_one
  · push Not at hzero
    obtain ⟨q, hq⟩ := hzero
    have a0E := xPK a5S F base t Q r hQ hfloor
      bm6 hC axr ivb ivc g D hcomplete U hU hmono hcover hcompact p hp
      psi hsource c aJM nQ
    have kF : a5S.setup.epsilon ≤ a5S.aiz.aLZ / 2 :=
      a5S.aiz.fXb.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have cQ : 2 * a5S.setup.epsilon ≤ a5S.aiz.aLZ := by linarith
    have eHM : 2 * a5S.setup.epsilon ≤ 1 / 200 :=
      a5S.aiz.fmR.trans a5S.aiz.fXa
    have hA : 0 < 4 * max 1 a5S.setup.C := by positivity
    exact pFM (H := 2)
      a5S.aiz.lWt
      (mul_pos (by norm_num) a5S.setup.epsilon_pos) cQ eHM hA
      D h04 hcomplete yZ q hq V tau kB L d7 dUH a4A a0E
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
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
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance afhy : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afhz : Qd E G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance afhA : Qg (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
theorem xOp
    (P : alX.{u}) (hfinite : H ≠ ⊤) {epsilon C : ℝ}
    (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2)
    (eUN : epsilon ≤ 1 / 200) (hC : 0 < C)
    (bli : ∀ k, (F k).parameters.epsilon = epsilon ∧ (F k).parameters.C = C)
    (nO : ℕ → ℝ) (aCi : ∀ k, (nO k)⁻¹ ^ 2 ≤ (V).scale k)
    (auz : ∀ k, apl (F k) (Ico 0 (zG k)) (nO k))
    (t : ℝ) (ht : t ∈ acV H) (aOw : t < 0)
    (x : G.limit.rS.carrier)
    (hx : 1 < (G.limit.flow.connection t).aF x) :
    (∃ N : d9 (G.limit.flow.metric t),
      N.connection = G.limit.flow.connection t ∧ N.epsilon = 2 * epsilon ∧
      (G.limit.flow.connection t).aF x ≤
        (4 * max 1 C) * (G.limit.flow.connection t).aF N.center ∧
      (G.limit.flow.metric t).edist x N.center < ENNReal.ofReal
        (4 * C * (G.limit.flow.connection t).aF x ^ (-1 / 2 : ℝ))) ∨
      Qe (univ : Set G.limit.carrier.carrier) := by
  let : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
  let : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
  let : Qn G.limit.carrier.carrier := G.limit.connectedSpace
  let R := fun i => (history i).history
  let phi := exD G F R t
  let c := fun q : G.limit.rS.carrier => jVm q
  have hsource : ∀ k, (phi k).source = G.exhaustion.space k :=
    xOV G F R t
  have aJM : ∀ q : G.limit.rS.carrier, ∃ i, q ∈ (c i).source :=
    fun q => ⟨q, mem_extChartAt_source q⟩
  have nQ : ∀ i m K, Qe K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        ((ac3 ((F (G.subsequence k)).metric (cTw G t k))
          ((V).scale (G.subsequence k))
          ((V).aez (G.subsequence k))).c7
            (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m ((G.limit.flow.metric t).c7 (c i).symm)) atTop K :=
    fun i m _ hK hKc => xOW G P F R t ht i m hK hKc
  have ahJ (a : ℝ) (ha : 0 < a) : ∃ j, ∀ᶠ k in atTop,
      (ac3 ((F (G.subsequence k)).metric (cTw G t k))
        ((V).scale (G.subsequence k)) ((V).aez (G.subsequence k))).ball
        (phi k x) a ⊆ phi k '' G.exhaustion.space j :=
    lWj
      (fun k => ac3 ((F (G.subsequence k)).metric (cTw G t k))
        ((V).scale (G.subsequence k)) ((V).aez (G.subsequence k)))
      (G.limit.flow.metric t) (G.limit.complete t ht) G.exhaustion.space
      G.exhaustion.ak0 G.exhaustion.avu G.exhaustion.bDj
      phi hsource c aJM (fun i K hK hKc => nQ i 0 K hK hKc) x ha
  have ae8 := xOX F W history
    zG ajo ajD al4 alf G P hfinite bli
    nO aCi auz t ht aOw x hx
  exact xOY
    (fun k => F (G.subsequence k)) (cTw G t)
    (fun k => (V).scale (G.subsequence k)) (fun k => (V).aez (G.subsequence k))
    (G.limit.flow.metric t) (G.limit.flow.connection t) G.exhaustion.space
    G.exhaustion.ak0 G.exhaustion.avu G.exhaustion.bDj
    G.exhaustion.fYF G.limit.base G.exhaustion.aKG
    phi hsource c aJM nQ x (lt_trans zero_lt_one hx) ahJ
    hepsilon cQ eUN hC ae8
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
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
  {H : ℝ≥0∞} (G : ab9
    (aDa F W history zG ajo ajD al4 alf)
    (acV H))
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qd (Qf ℝ (Fin 3)) G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance : Qg (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xNf
    (P : alX.{u}) (eaT : afB.{u})
    (hH : 0 < H) (hfinite : H ≠ ⊤) {epsilon C : ℝ}
    (hepsilon : 0 < epsilon) (aIk : epsilon ≤ eaT.aiz.bwf)
    (hC : 0 < C)
    (bli : ∀ k, (F k).parameters.epsilon = epsilon ∧ (F k).parameters.C = C)
    (awX : ∀ k, ∀ s ∈ (W k).interval, aUJ ((F k).connection s) s)
    (nO : ℕ → ℝ)
    (aCi : ∀ k, (nO k)⁻¹ ^ 2 ≤
      (aDa F W history zG ajo
        ajD al4 alf).scale k)
    (auz : ∀ k, apl (F k) (Ico 0 (zG k)) (nO k))
    {B0 : ℝ} (yP : ∀ x : G.limit.carrier.carrier,
      (G.limit.flow.connection 0).iQ x ≤ B0)
    (hcompact : Qe (univ : Set G.limit.carrier.carrier)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ acV H, ∀ x : G.limit.carrier.carrier,
      (G.limit.flow.connection t).aF x ≤ K ∧
        (G.limit.flow.connection t).iQ x ≤ 9 * K := by
  let : Qn G.limit.carrier.carrier := G.limit.connectedSpace
  let : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
  have nW : ∀ t ∈ acV H, ∃ y ∈ (univ : Set G.limit.carrier.carrier),
      (G.limit.flow.connection t).aF y ≤ 1 := by
    intro t ht
    obtain ⟨y, hy⟩ := xNg P.m04 G.limit hcompact t ht
    exact ⟨y, mem_univ y, hy⟩
  obtain ⟨K, hK, hbound⟩ := pNQ F W history zG ajo
    ajD al4 alf G P eaT hH hfinite hepsilon aIk hC bli
    awX nO aCi auz yP hcompact isPreconnected_univ nW
  refine ⟨K, hK, ?_⟩
  intro t ht x
  have hx := hbound t ht x (mem_univ x)
  refine ⟨hx, ?_⟩
  have hnorm := (G.limit.flow.connection t).b1X
    (P.m04.acO 3 G.limit.carrier.carrier
      (G.limit.flow.metric t) (G.limit.flow.connection t)) x
    (G.limit.au2 t ht x)
  norm_num only [Nat.cast_ofNat, OfNat.ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je
theorem xx1
    (P : alX.{u})
    (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
    (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
    (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
    (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
    (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
      ((history k).history.forward (zG k) (ajo k) (ajD k)))
    (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
      ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
    {H : ℝ≥0∞} (G : ab9
      (aDa F W history zG ajo ajD al4 alf)
      (acV H))
    {a w epsilon kappa : ℝ} (hw : 0 < w) (hepsilon : 0 < epsilon) (aaS : 0 < kappa)
    (hbase : ∀ k, a ≤ zG k)
    (aix : ∀ k, epsilon ≤ (F k).parameters.epsilon)
    (z9 : ∀ᶠ k in atTop,
      cu2 (F k) (Icc (a - w) (zG k)) kappa (fun _ _ => True)) :
    cCy G.limit kappa := by
  classical
  dsimp only [cCy]
  let : Qb G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
  let : Qh G.limit.carrier.carrier := G.limit.carrier.measurableSpace
  let : Qk G.limit.carrier.carrier := G.limit.carrier.borelSpace
  let : Qd (Qf ℝ (Fin 3)) G.limit.carrier.carrier :=
    G.limit.carrier.chartedSpace
  let : Qg (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
  let : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
  intro t ht p r hr htime kq
  apply xLS
  intro theta lX
  let rho := theta ^ 2 * r
  let sigma := theta * r
  let lambda := (1 + theta) / 2
  have jD : 0 < rho := mul_pos (sq_pos_of_pos lX.1) hr
  have oO : 0 < sigma := mul_pos lX.1 hr
  have aaY : 0 < lambda := by dsimp [lambda]; linarith [lX.1]
  have gIu : lambda < 1 := by dsimp [lambda]; linarith [lX.2]
  have pNr : theta < lambda := by dsimp [lambda]; linarith [lX.2]
  have xLT : rho < sigma := by
    apply mul_lt_mul_of_pos_right _ hr
    nlinarith [lX.1, lX.2]
  have pNs : sigma < r := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right lX.2 hr
  have o8 : rho / lambda < sigma := by
    apply (div_lt_iff₀ aaY).mpr
    have h := mul_lt_mul_of_pos_right pNr oO
    dsimp [rho, sigma] at h ⊢
    nlinarith
  obtain ⟨R, adr, xLU⟩ := exists_between o8
  have hR : 0 < R := (div_pos jD aaY).trans adr
  have hv := xLV F W history zG ajo
    ajD al4 alf G P hw hepsilon hbase aix z9 t ht p
    hr jD (xLT.trans pNs) hR (xLU.trans pNs)
    aaY gIu adr htime kq
  have aoK : theta ^ 3 ≤ lambda ^ 3 :=
    pow_le_pow_left₀ lX.1.le pNr.le 3
  have hdensity : kappa * theta ^ 9 * r ^ 3 ≤ kappa * lambda ^ 3 * rho ^ 3 := by
    calc
      _ = kappa * theta ^ 3 * rho ^ 3 := by dsimp [rho]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left aoK aaS.le) (pow_nonneg jD.le 3)
  exact (ENNReal.ofReal_le_ofReal hdensity).trans hv
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped ENNReal
universe u
namespace PoincareMT.Proofs.je
open wI
theorem xJT
    (P : alX.{u}) (S : afB.{u})
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k sigma lambda : ℝ, 0 < k ∧ 0 < sigma ∧ 0 < lambda ∧ lambda ≤ 1 / 8 ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
          ∀ H : ℝ, 0 < H → nO⁻¹ ^ 2 ≤ H →
            let d := sigma / H
            let r := lambda / Real.sqrt H
            0 < d ∧ 0 < r ∧ r ≤ nO ∧ d ≤ nO ^ 2 / 624 ∧
            ∀ (F : kW.{u}) (O : adG F),
              a4C p nO cutoff F O →
              ∀ origin : ℝ,
                Icc (origin - d) origin ⊆
                  abg O ∩ Ici (wO (p.i - 1)) →
              ∀ q : (F.slice origin).carrier,
                (∀ y ∈ (F.metric origin).ball q r,
                  (F.connection origin).aF y ≤ 2 * H) →
                (¬ auT F origin q ∨
                  ∃ hT : origin ∈ F.lG,
                    ∀ [Nonempty (F.slice origin).carrier],
                      ∃ i : Fin (F.event origin hT).w6,
                        (connectedComponent q ∩
                          ((F.event origin hT).caps i).carrier).Nonempty) →
                ENNReal.ofReal (k * (r / 2) ^ 3) ≤
                  m7 (F.metric origin)
                    ((F.metric origin).ball q (r / 2)) := by
  obtain ⟨k, hk, z9⟩ := xJR P S N p hp
  obtain ⟨B, sigma, lambda, hB, _, oO, aaY, cQ, aSb⟩ :=
    l02 S p
  refine ⟨k, sigma, lambda, hk, oO, aaY, cQ, ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, bT6, ecA⟩ := z9 nO aqL akr
  refine ⟨cutoff, aix, bT6, ?_⟩
  intro H hH oW
  obtain ⟨hd, hr, hroot, ecG, dEY, b61, aed, hrd,
      af3, aqL, ixA⟩ := aSb nO aqL akr H hH oW
  refine ⟨hd, hr, aqL, ixA, ?_⟩
  exact ecA H B (sigma / H) (lambda / Real.sqrt H) hH hB hd hr oW
    hroot ecG dEY b61 aed hrd af3
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xKX
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p)
    {H R : ℝ} (hH : 0 < H)
    (oW : (p.r (Fin.last p.i))⁻¹ ^ 2 ≤ H) (hR : 0 < R) :
    ∃ V : ℝ, 0 < V ∧ ∀ (F : kW.{u}) (O : adG F),
      apF p F O → ai7 F →
      aIo F (abg O) →
      ∀ (C : l5.{u}) (origin scale : ℝ) (I : Set ℝ)
        (U : TopologicalSpace.Opens C.carrier)
        (_hcompact : Qe (U : Set C.carrier)),
        IsConnected (U : Set C.carrier) →
        ∀ (e : rJ F C origin scale I U) (s : ℝ) (hs : s ∈ I),
          origin + s / scale ∈ abg O ∩ cu7 p →
          ∀ (g : RiemannianMetric 3 U) (D : aO g),
            (∀ y : U, ∀ v w : Ql (𝓡 3) y,
              g.inner y v w = (F.metric (origin + s / scale)).inner (e.forward s hs y.val)
                (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
                (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w)) →
            (∀ y : U, D.aF y =
              (F.connection (origin + s / scale)).aF (e.forward s hs y.val)) →
            (∀ y : U, ∀ v w : Ql (𝓡 3) y,
              0 ≤ D.jW y v w v w) →
            ∀ q : U, (∀ y ∈ g.ball q R, D.aF y ≤ 2 * H) →
              (origin + s / scale = 0 ∨
                ¬ auT F (origin + s / scale) (e.forward s hs q.val) ∨
                ∃ hT : origin + s / scale ∈ F.lG,
                  ∀ [Nonempty (F.slice (origin + s / scale)).carrier],
                    ∃ i : Fin (F.event (origin + s / scale) hT).w6,
                      (connectedComponent (e.forward s hs q.val) ∩
                        ((F.event (origin + s / scale) hT).caps i).carrier).Nonempty) →
              ENNReal.ofReal V ≤ m7 g (g.ball q (R / 2)) := by
  obtain ⟨V0, hV0, z9⟩ := xKr P S p compatible hH oW
    (show 0 < R / 4 by positivity)
  let r0 := min (R / 8) 1
  let V := min V0 ((a3R.toReal / 2) * r0 ^ 3)
  have hr0 : 0 < r0 := by dsimp only [r0]; positivity
  have hV : 0 < V := lt_min hV0 (mul_pos pMN (pow_pos hr0 3))
  refine ⟨V / 8, by positivity, ?_⟩
  intro F O old ab5 a5O C origin scale I U hcompact hconnected e s hs htime
    g D d7 yA hsec q hscalar ahL
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  have aar : ENNReal.ofReal V ≤ m7 (F.metric (origin + s / scale))
      ((F.metric (origin + s / scale)).ball (e.forward s hs q.val) (R / 8)) := by
    rcases ahL with hzero | ahL
    · have initial (t : ℝ) (ht : t = 0) (x : (F.slice t).carrier) :
          ENNReal.ofReal V ≤ m7 (F.metric t)
            ((F.metric t).ball x (R / 8)) := by
        subst t
        apply (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
        apply (l1b F x hr0 (min_le_right _ _)).trans (measure_mono ?_)
        intro y hy
        exact hy.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
      exact initial _ hzero _
    · have hbound := jU1 U e s hs g D d7 yA q hR hscalar
      have m5 := xLk U hcompact hconnected
        e s hs g D d7 hsec q
      have hv := z9 F O old ab5 a5O _ htime (e.forward s hs q.val)
        (by simpa only [show 2 * (R / 4) = R / 2 by ring] using hbound) m5 ahL
      apply (ENNReal.ofReal_le_ofReal (show V ≤ V0 from min_le_left _ _)).trans
      simpa only [div_div, show (4 : ℝ) * 2 = 8 by norm_num] using hv
  apply jU2 U e s hs g d7 q (by positivity : 0 < R / 2)
  apply aar.trans (measure_mono ?_)
  intro y hy
  exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith : R / 8 ≤ (R / 2) / 2))
theorem xK1
    {M : Type u} [Qb M] [T3Space M]
    [Qd (Qf ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    [Qh M] [Qk M] [SecondCountableTopology M]
    {J : Set ℝ} (G : bY 3 M J)
    {b v A L R V : ℝ} (q : M) (hR : 0 < R) (hA : 1 ≤ A) (hL : 0 < L)
    (hv : 0 ≤ v) (hJ : Icc b (b + v) ⊆ J)
    (hsec : ∀ s ∈ Icc b (b + v), ∀ x : M, ∀ w z : Ql (𝓡 3) x,
      0 ≤ (G.connection s).jW x w z w z)
    (hscalar : ∀ x ∈ closure ((G.metric b).ball q R), ∀ s ∈ Icc b (b + v),
      (G.connection s).aF x ≤ 8 * L)
    (aed : A * L * v ≤ 1 / 64)
    (z9 : ENNReal.ofReal V ≤
      m7 (G.metric b) ((G.metric b).ball q (R / 2))) :
    ENNReal.ofReal (V / 8) ≤ m7 (G.metric (b + v / 2))
      ((G.metric (b + v / 2)).ball q (R / 2)) := by
  have hpow : (R / 2) ^ 3 ≠ 0 := ne_of_gt (pow_pos (by positivity : 0 < R / 2) 3)
  have h := xKu G q hR hA hL hv hJ hsec hscalar aed
    (k := V / (R / 2) ^ 3) (by simpa only [div_mul_cancel₀ _ hpow] using z9)
  convert h using 1
  field_simp
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT.je
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (H : ∀ k, apc (W k)) (t : ℕ → ℝ)
  (ht : ∀ k, t k ∈ (H k).generalized.interval)
  (x : ∀ k, ((H k).generalized.slice (t k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (t k)).aF
    ((H k).history.forward (t k) (ht k) (x k)))
  (alf : Tendsto (fun k => ((F k).connection (t k)).aF
    ((H k).history.forward (t k) (ht k) (x k))) atTop atTop)
local notation "V" => aDa F W H t ht x al4 alf
theorem xqQ
    (k : ℕ) {A a tau B eta : ℝ} (hA : 0 < A) (kB : 0 < tau) (ha : a < -tau)
    (e : rJ (F k) ((F k).slice (t k)) (t k) ((V).scale k) (Icc a 0)
      (((F k).metric (t k)).ball ((H k).history.forward (t k) (ht k) (x k))
        (A / Real.sqrt ((V).scale k))))
    (agZ : ∀ hs y, y ∈ ((F k).metric (t k)).ball
      ((H k).history.forward (t k) (ht k) (x k)) (A / Real.sqrt ((V).scale k)) →
        HEq (e.forward 0 hs y) y)
    (kq : ∀ s (hs : s ∈ Icc a 0), ∀ y ∈ ((F k).metric (t k)).ball
        ((H k).history.forward (t k) (ht k) (x k)) (A / Real.sqrt ((V).scale k)),
      |((F k).connection (t k + s / (V).scale k)).iQ (e.forward s hs y)| ≤
        B * (V).scale k)
    (hneg : ∀ s (hs : s ∈ Icc a 0), ∀ y ∈ ((F k).metric (t k)).ball
        ((H k).history.forward (t k) (ht k) (x k)) (A / Real.sqrt ((V).scale k)),
      ((F k).connection (t k + s / (V).scale k)).agn (e.forward s hs y) ≤
        eta * (V).scale k) :
    Nonempty (aJN V k A tau B eta) := by
  let U : TopologicalSpace.Opens ((F k).slice (t k)).carrier :=
    ⟨((F k).metric (t k)).ball ((H k).history.forward (t k) (ht k) (x k))
      (A / Real.sqrt ((V).scale k)), M04.bcl _ _ _⟩
  have hx : (H k).history.forward (t k) (ht k) (x k) ∈ U := by
    let : Bundle.RiemannianBundle (Ql (𝓡 3) : ((F k).slice (t k)).carrier → Type _) :=
      ⟨((F k).metric (t k)).toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3)
      ((H k).history.forward (t k) (ht k) (x k))
      ((H k).history.forward (t k) (ht k) (x k)) <
        ENNReal.ofReal (A / Real.sqrt ((V).scale k))
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr (div_pos hA (Real.sqrt_pos.mpr ((V).aez k)))
  obtain ⟨_htime, d, hzero, _hmap, _hmetric, hbound⟩ := xtz
    (H k) (ht k) kB ha U ⟨_, hx⟩ e agZ kq hneg
  have hpre : (H k).history.forward (t k) (ht k) ⁻¹' U = (V).aj2 k A :=
    xtA (H k) (ht k) (by linarith only [ha, kB])
      (x k) e agZ
  have z8 : ∃ d : abI ((V).flow k) (((V).flow k).slice ((V).base k).1)
      ((V).base k).1 ((V).scale k) (Icc (-tau) 0)
        ((H k).history.forward (t k) (ht k) ⁻¹' U),
      (∀ hs y, y ∈ (H k).history.forward (t k) (ht k) ⁻¹' U →
        d.aaF 0 hs y = (⟨((V).base k).1, y⟩ : ((V).flow k).point)) ∧
      (∀ s hs y, y ∈ (H k).history.forward (t k) (ht k) ⁻¹' U →
        |((V).flow k).aPX (d.aaF s hs y)| ≤ B * (V).scale k ∧
        (((V).flow k).connection (((V).base k).1 + s / (V).scale k)).agn
          (d.forward s hs y) ≤ eta * (V).scale k) := ⟨d, hzero, hbound⟩
  rw [hpre] at z8
  obtain ⟨d, hd0, hdb⟩ := z8
  exact ⟨{ embedding := d
           aL2 := hd0
           apC := fun s hs y hy => (hdb s hs y hy).1
           bA1 := fun s hs y hy => (hdb s hs y hy).2 }⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
theorem xpX
    {cQE epsilon A H : ℝ} (ive : fW9.{u} cQE)
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ cQE)
    (eHM : epsilon ≤ 1 / 200) (hA : 0 < A)
    {M : Type u} [Qb M]
    [Qd (Qf ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    [Qh M] [Qk M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qn M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hC : kD.{u}) (hcomplete : mC g)
    (yZ : ∀ x, D.aaO x)
    (p : M) (hscalar : D.aF p ≠ 0)
    {ι : Type*} (U : ι → Opens M) [∀ i, Qn (U i)]
    (tau : ι → ℝ) (kB : ∀ i, 0 < tau i)
    (F : ∀ i, bY 3 (U i) (Icc (-tau i) 0))
    (d7 : ∀ i (y : U i) (v w : Ql (𝓡 3) y),
      ((F i).metric 0).inner y v w = g.inner y.val v w)
    (dUH : ∀ i t, t ∈ Icc (-tau i) 0 → ∀ y,
      ((F i).connection t).aaO y)
    (a4A : ∀ x y z : M, ∃ i, x ∈ U i ∧ y ∈ U i ∧ z ∈ U i)
    (a0E : ∀ x, H ≤ D.aF x →
      (∃ N : d9 g, N.connection = D ∧ N.epsilon = epsilon ∧
        D.aF x ≤ A * D.aF N.center) ∨
        Qe (univ : Set M)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x, D.iQ x ≤ K := by
  obtain ⟨B, hB, hbound⟩ := pFM
    ive hepsilon cQ eHM hA D hC hcomplete yZ p hscalar U tau kB F
      d7 dUH a4A a0E
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro x
  exact hbound x |>.trans (le_max_right _ _)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xrb
    {F : kW.{u}} {base Q tau A : ℝ}
    (center : (F.slice base).carrier) :
    let U : TopologicalSpace.Opens (F.slice base).carrier :=
      ⟨(F.metric base).ball center (A / Real.sqrt Q), M04.bcl _ _ _⟩
    ∀ (p0 : U), p0.val = center →
    ∀ (e : rJ F (F.slice base) base Q (Icc (-tau) 0) U)
      (h0 : (0 : ℝ) ∈ Icc (-tau) 0) (g : RiemannianMetric 3 U),
    let j := bXS U p0 e h0
    (∀ z : U, j z = z.val) →
    (∀ z (v w : TangentSpace (𝓡 3) z), g.inner z v w = Q * (F.metric base).inner (j z)
      (mfderiv (𝓡 3) (𝓡 3) j z v) (mfderiv (𝓡 3) (𝓡 3) j z w)) →
    let h : RiemannianMetric 3 (F.slice base).carrier :=
      M13.ado (F.metric base) Q e.iO
    let C := Poincare.atD E center
    let p : C := ⟨center, mem_connectedComponent⟩
    letI := bT2 h center
    ∃ jC : PartialDiffeomorph (𝓡 3) (𝓡 3) U C ∞,
      jC.source = univ ∧ jC.target = Metric.ball p A ∧
      (∀ z : U, (jC z).val = z.val) ∧ jC p0 = p ∧
      ∀ z (v w : TangentSpace (𝓡 3) z),
        g.inner z v w = (h.aFF center).inner (jC z)
          (mfderiv (𝓡 3) (𝓡 3) jC z v) (mfderiv (𝓡 3) (𝓡 3) jC z w) := by
  let U : TopologicalSpace.Opens (F.slice base).carrier :=
    ⟨(F.metric base).ball center (A / Real.sqrt Q), M04.bcl _ _ _⟩
  dsimp only
  intro p0 hp0 e h0 g hmap d7
  let j := bXS U p0 e h0
  let h : RiemannianMetric 3 (F.slice base).carrier :=
    M13.ado (F.metric base) Q e.iO
  let C := Poincare.atD E center
  let p : C := ⟨center, mem_connectedComponent⟩
  let : MetricSpace C := bT2 h center
  let : Nonempty U := ⟨p0⟩
  have xrc : (j : U → (F.slice base).carrier) = Subtype.val := funext hmap
  have hball (z : U) : z.val ∈ h.ball center A := by
    rw [eUQ]
    exact z.property
  let f := ew1 h center (Subtype.val : U → (F.slice base).carrier) hball
  have hs : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (Subtype.val : U → (F.slice base).carrier) :=
    Poincare.auM (𝓡 3) U
  have hf := pF0 h center
    (Subtype.val : U → (F.slice base).carrier) hball U.isOpen.isOpenEmbedding_subtypeVal hs
  obtain ⟨jC, hjC, hsource, htarget⟩ := jTb
    (f := f) isOpen_univ (hf.1.comp isOpen_univ.isOpenEmbedding_subtypeVal)
      (hf.2.isLocalDiffeomorphOn univ)
  have himage : f '' univ = Metric.ball p A := by
    ext y
    constructor
    · rintro ⟨z, _, rfl⟩
      have hz : (f z).val ∈ (Subtype.val : C → (F.slice base).carrier) '' Metric.ball p A := by
        rw [(fXc h center p A).2.1]
        exact hball z
      obtain ⟨w, hw, heq⟩ := hz
      exact (Subtype.ext heq : w = f z) ▸ hw
    · intro hy
      have hyh : y.val ∈ h.ball center A := by
        rw [← (fXc h center p A).2.1]
        exact ⟨y, hy, rfl⟩
      have hyU : y.val ∈ U := by
        rwa [eUQ] at hyh
      exact ⟨⟨y.val, hyU⟩, mem_univ _, Subtype.ext rfl⟩
  refine ⟨jC, hsource, htarget.trans himage, ?_, ?_, ?_⟩
  · intro z
    rw [hjC]
    rfl
  · apply Subtype.ext
    rw [hjC]
    exact hp0
  · intro z v w
    rw [hjC, pF1 h center
      (Subtype.val : U → (F.slice base).carrier) hball hs]
    have hm := d7 z v w
    change g.inner z v w = Q * (F.metric base).inner (j z)
      (mfderiv (𝓡 3) (𝓡 3) j z v) (mfderiv (𝓡 3) (𝓡 3) j z w) at hm
    rw [xrc] at hm
    exact hm
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
private def xrl
    {M N : Type u} [Qb M] [Qb N]
    [Qd E M] [Qd E N]
    [Qg (𝓡 3) ∞ M] [Qg (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 M) (p0 : M) (h : RiemannianMetric 3 N) (Q : ℝ)
    (j : Qp (𝓡 3) (𝓡 3) M N ∞) (a cnB rho aZz R : ℝ) : Prop :=
  ∃ cover : ewZ g p0 a cnB rho
      (⌈RiemannianMetric.akE 3 aZz (3 * a) /
        RiemannianMetric.akE 3 aZz (min (a / 2) (rho / 4) / 2)⌉₊ + 1),
    (∀ i, ∀ z ∈ Metric.closedBall (0 : E) (2 * rho), ∀ w : E,
      (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ g.c7 (cover.chart i).chart z w w ∧
        g.c7 (cover.chart i).chart z w w ≤ (9 / 4 : ℝ) * ‖w‖ ^ 2) ∧
    (∀ (z : M) (w w' : Ql (𝓡 3) z),
      g.inner z w w' = Q * h.inner (j z)
        (mfderiv (𝓡 3) (𝓡 3) j z w) (mfderiv (𝓡 3) (𝓡 3) j z w')) ∧
    h.ball (j p0) (6 * R / Real.sqrt Q) ⊆ j.target
theorem xrm
    {a R r K v A : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hr : 0 < r) (hv : 0 < v)
    (haR : a ≤ R) (har : a + r ≤ R) (abo : 6 * R ≤ A) :
    let L : ℝ := max 1 (9 * K)
    let aZz : ℝ := 13 * max (4 * L / 3) 1
    let cnB : ℝ := RiemannianMetric.bz2 3 aZz R v
    ∃ rho : ℝ, 0 < rho ∧ 2 * rho < cnB ∧
      (∀ s : ℝ, |s| ≤ 2 * rho →
        (aZz * s ^ 2) * Real.exp (max 1 (aZz * s ^ 2)) ≤ 3) ∧
      ∀ {F : kW.{u}} {W : al9 F}
        (H : apc W) (base aGF tau : ℝ)
        (hbase : base ∈ H.generalized.interval) (_htau0 : 0 < aGF) (kB : 0 < tau)
        (x : (H.generalized.slice base).carrier),
      let Q : ℝ := H.generalized.scalar ⟨base, x⟩
      let U : TopologicalSpace.Opens (F.slice base).carrier :=
        ⟨(F.metric base).ball (H.history.forward base hbase x) (A / Real.sqrt Q),
          M04.bcl _ _ _⟩
      ∀ e : rJ F (F.slice base) base Q (Icc (-aGF) 0) U,
      (∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y) →
      ENNReal.ofReal (v / Real.sqrt Q ^ 3) ≤ m7
        (H.generalized.metric base) ((H.generalized.metric base).ball x (r / Real.sqrt Q)) →
      ∀ (p0 : U), p0.val = H.history.forward base hbase x →
      ∀ (htime : ∀ s ∈ Icc (-tau) 0, base + s / Q ∈ H.generalized.interval)
        (d : abI H.generalized (F.slice base) base Q (Icc (-tau) 0) U)
        (G : bY 3 U (Icc (-tau) 0)),
      let h0 : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨neg_nonpos.mpr kB.le, le_rfl⟩
      (∀ (z : U) (w w' : TangentSpace (𝓡 3) z),
        (G.metric 0).inner z w w' = d.abL 0 h0 z.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice base).carrier) z w)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice base).carrier) z w')) →
      (∀ z : U, (G.connection 0).iQ z =
        (H.generalized.connection (base + 0 / Q)).iQ
          (d.forward 0 h0 z.val) / Q) →
      (∀ z : U, (G.connection 0).iQ z ≤ K) →
      let j : PartialDiffeomorph (𝓡 3) (𝓡 3) U (F.slice base).carrier ∞ :=
        bXS U p0
        (cu4 H U htime d) h0
      (∀ z : U, j z = z.val) →
      xrl (G.metric 0) p0 (F.metric base) Q j a cnB rho aZz R := by
  let L := max 1 (9 * K)
  let aZz := 13 * max (4 * L / 3) 1
  have hH : 0 ≤ aZz := mul_nonneg (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1).trans
    (le_max_right _ _))
  have hKH : K ≤ aZz := by
    have hKL : 9 * K ≤ L := le_max_right _ _
    have hmax : 4 * L / 3 ≤ max (4 * L / 3) 1 := le_max_left _ _
    dsimp only [aZz]
    nlinarith only [hK, hKL, hmax]
  obtain ⟨rho, jD, atx, cQ, factory⟩ :=
    xrn hH ha hr hv haR har
  refine ⟨rho, jD, atx, cQ, ?_⟩
  intro F W H base aGF tau hbase bSO kB x
  let Q := H.generalized.scalar ⟨base, x⟩
  let U : TopologicalSpace.Opens (F.slice base).carrier :=
    ⟨(F.metric base).ball (H.history.forward base hbase x) (A / Real.sqrt Q),
      M04.bcl _ _ _⟩
  dsimp only
  intro e agZ z9 p0 hp0 htime d G d7 hnorm hbound hmap
  let h0 : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨neg_nonpos.mpr kB.le, le_rfl⟩
  let ereal := cu4 H U htime d
  let j := bXS U p0 ereal h0
  have bXT (z : U) : j z = z.val := hmap z
  have eaw := gHt H U htime d
  have hm (z : U) (w w' : TangentSpace (𝓡 3) z) :
      (G.metric 0).inner z w w' = ereal.abL 0 h0 z.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice base).carrier) z w)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice base).carrier) z w') :=
    (d7 z w w').trans (eaw.2 0 h0 z.val z.property _ _).symm
  have hn (z : U) : (G.connection 0).iQ z =
      (F.connection (base + 0 / Q)).iQ (ereal.forward 0 h0 z.val) / Q := by
    rw [congrFun (eaw.1 0 h0) z, H.dqx]
    exact hnorm z
  have yA := jTg U p0 ereal h0 G hm hn
  have hj := fmT U p0 ereal h0
  have htarget : j.target = U := by
    rw [hj.2.1]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      change j z ∈ U
      rw [bXT z]
      exact z.property
    · intro hy
      exact ⟨⟨y, hy⟩, hmap ⟨y, hy⟩⟩
  have hcenter : j p0 = H.history.forward base hbase x := (hmap p0).trans hp0
  have hroot : 0 < Real.sqrt Q := Real.sqrt_pos.mpr e.iO
  have hcover : (F.metric base).ball (j p0) (6 * R / Real.sqrt Q) ⊆ j.target := by
    rw [hcenter, htarget]
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right abo hroot.le))
  have kq : ∀ z ∈ (F.metric base).ball (j p0) (5 * R / Real.sqrt Q),
      (F.connection base).iQ z ≤ aZz * Q := by
    intro z hz
    have hR : 0 < R := ha.trans_le haR
    have hzU : z ∈ U := by
      change z ∈ (U : Set (F.slice base).carrier)
      rw [← htarget]
      exact hcover (hz.trans_le (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (by linarith) hroot.le)))
    have h := (hbound ⟨z, hzU⟩).trans hKH
    rw [yA.2, hmap] at h
    exact (div_le_iff₀ e.iO).mp h
  have hrA : r / Real.sqrt Q < A / Real.sqrt Q :=
    div_lt_div_of_pos_right (by linarith [ha.trans_le haR]) hroot
  have xro := (pF6 H hbase bSO x
    (div_pos hr hroot).le hrA e agZ).2.2
  have hvol : ENNReal.ofReal (v / Real.sqrt Q ^ 3) ≤ m7 (F.metric base)
      ((F.metric base).ball (j p0) (r / Real.sqrt Q)) := by
    rw [hcenter, ← xro]
    exact z9
  obtain ⟨cover, baf⟩ := factory F (F.slice base) base Q tau U p0 ereal h0 G
    hm hn (hj.2.1 ▸ hcover) kq hvol
  exact ⟨cover, baf, yA.1, hcover⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
theorem xrq
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    {α : Type v} (l : Filter α)
    (F : α → kW.{u}) (O : ∀ k, adG (F k))
    (W : ∀ k, al9 (F k)) (H : ∀ k, apc (W k))
    (base r delta : α → ℝ) (ht : ∀ k, base k ∈ (H k).generalized.interval)
    (x : ∀ k, ((H k).generalized.slice (base k)).carrier)
    (old : ∀ k, apF p (F k) (O k))
    (hBase : ∀ k, base k ∈ Ico (wO p.i) (O k).H)
    (awX : ∀ k, ai7 (F k))
    (auz : ∀ k, apl (F k) (Ico 0 (base k)) (r k))
    (ecj : ∀ k, (r k)⁻¹ ^ 2 ≤ ((F k).connection (base k)).aF
      ((H k).history.forward (base k) (ht k) (x k)))
    (aGp : ∀ k t, t ∈ abg (O k) ∩
      Ico (wO (p.i - 1)) (O k).H → (F k).parameters.delta t ≤ delta k)
    (hdelta : Tendsto delta l (𝓝 0))
    (alf : Tendsto (fun k => ((F k).connection (base k)).aF
      ((H k).history.forward (base k) (ht k) (x k))) l atTop)
    {A aGF K : ℝ} (hA : 0 < A) (bSO : 0 < aGF) :
    let Q : α → ℝ := fun k => (H k).generalized.scalar ⟨base k, x k⟩
    let U : ∀ k, TopologicalSpace.Opens ((F k).slice (base k)).carrier := fun k =>
      ⟨((F k).metric (base k)).ball ((H k).history.forward (base k) (ht k) (x k))
        (A / Real.sqrt (Q k)), M04.bcl _ _ _⟩
    let L : ℝ := max 1 (9 * K)
    let tau : ℝ := min (aGF / 2) (1 / (4 * aTJ S B * L))
    0 < tau ∧ tau < aGF ∧ 1 ≤ L ∧
    ∀ e : ∀ k, rJ (F k) ((F k).slice (base k)) (base k) (Q k)
      (Icc (-aGF) 0) (U k),
    (∀ k hs y, y ∈ U k → HEq ((e k).forward 0 hs y) y) →
    (∀ k s hs y, y ∈ U k → ((F k).connection (base k + s / Q k)).iQ
      ((e k).forward s hs y) ≤ K * Q k) →
    ∃ p0 : ∀ k, U k,
    ∃ htime : ∀ k s, s ∈ Icc (-tau) 0 → base k + s / Q k ∈ (H k).generalized.interval,
    ∃ d : ∀ k, abI (H k).generalized ((F k).slice (base k))
      (base k) (Q k) (Icc (-tau) 0) (U k),
    ∃ G : ∀ k, bY 3 (U k) (Icc (-tau) 0),
      (∀ k, (p0 k).val = (H k).history.forward (base k) (ht k) (x k) ∧
        (∀ s hs y, y ∈ U k → (H k).history.forward (base k + s / Q k) (htime k s hs)
          ((d k).forward s hs y) = (e k).forward s
            ⟨(neg_le_neg (show tau ≤ aGF from
              (min_le_left _ _).trans (by linarith))).trans hs.1, hs.2⟩ y) ∧
        (∀ (s : ℝ) (hs : s ∈ Icc (-tau) 0) (z : U k),
          (∀ v w : TangentSpace (𝓡 3) z,
            ((G k).metric s).inner z v w = (d k).abL s hs z.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U k → ((F k).slice (base k)).carrier) z v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U k → ((F k).slice (base k)).carrier) z w)) ∧
          ((G k).connection s).aF z =
            ((H k).generalized.connection (base k + s / Q k)).aF
              ((d k).forward s hs z.val) / Q k ∧
          ((G k).connection s).iQ z =
            ((H k).generalized.connection (base k + s / Q k)).iQ
              ((d k).forward s hs z.val) / Q k) ∧
        (∀ s ∈ Icc (-tau) 0, ∀ z : U k, ((G k).connection s).iQ z ≤ K) ∧
        (∀ z : U k, ((G k).connection 0).aF z =
          ((F k).connection (base k)).aF z.val / Q k) ∧
        ((G k).connection 0).aF (p0 k) = 1 ∧
        (∀ y, y ∈ U k → bee (d k) y 0 ≤ L) ∧
        let h0 : (0 : ℝ) ∈ Icc (-tau) 0 :=
          ⟨neg_nonpos.mpr (by dsimp only [tau, L, aTJ]; positivity), le_rfl⟩
        let j := bXS (U k) (p0 k)
          (cu4 (H k) (U k) (htime k) (d k)) h0
        j.source = univ ∧ j.target = U k ∧ (∀ z : U k, j z = z.val)) ∧
      ∀ᶠ k in l, ∀ R : ℝ, ∀ C : bm7 ((G k).metric 0) R,
        cCj S B p (O k) (H k) (U k) (d k) (G k)
          (nO := r k) (L := L) (eta := 1) C := by
  classical
  let Q : α → ℝ := fun k => (H k).generalized.scalar ⟨base k, x k⟩
  let U : ∀ k, TopologicalSpace.Opens ((F k).slice (base k)).carrier := fun k =>
    ⟨((F k).metric (base k)).ball ((H k).history.forward (base k) (ht k) (x k))
      (A / Real.sqrt (Q k)), M04.bcl _ _ _⟩
  let L : ℝ := max 1 (9 * K)
  let tau : ℝ := min (aGF / 2) (1 / (4 * aTJ S B * L))
  have hL : 1 ≤ L := le_max_left _ _
  have alq : 0 < L := zero_lt_one.trans_le hL
  have hden : 0 < 4 * aTJ S B * L :=
    mul_pos (mul_pos (by norm_num) (dqy S B)) alq
  have kB : 0 < tau := lt_min (half_pos bSO) (one_div_pos.mpr hden)
  have htt : tau < aGF := (min_le_left _ _).trans_lt (half_lt_self bSO)
  have tO : aTJ S B * L * tau ≤ 1 / 4 := by
    have h := (le_div_iff₀ hden).mp (min_le_right (aGF / 2)
      (1 / (4 * aTJ S B * L)))
    dsimp only [tau]
    nlinarith
  refine ⟨kB, htt, hL, ?_⟩
  intro e agZ hbound
  choose p0 hp0 htime d G hmaps _hmetric hG _hphysical hnorm hscalar hone yP hmap
    using fun k => xrr (H k) (ht k) (x k)
      P hA kB htt (e k) (agZ k) (hbound k)
  have pF8 (k : α) (y : ((F k).slice (base k)).carrier) (hy : y ∈ U k) :
      bee (d k) y 0 ≤ L :=
    (yP k y hy).trans (le_max_right _ _)
  refine ⟨p0, htime, d, G, ?_, ?_⟩
  · intro k
    exact ⟨hp0 k, hmaps k, hG k, hnorm k, hscalar k, hone k, pF8 k, hmap k⟩
  · have jg (k : α) : ((F k).connection (base k)).aF
        ((H k).history.forward (base k) (ht k) (x k)) = Q k :=
      (H k).aBH (base k) (ht k) (x k)
    have hQ : Tendsto Q l atTop := by
      simpa only [jg] using alf
    have aGb : ∀ᶠ k in l, delta k ≤ B.delta S.setup.n5 S.constants :=
      hdelta.eventually (eventually_le_nhds (B.avI _ _))
    filter_upwards [hQ.eventually (eventually_ge_atTop (64 * (tau + 1))),
      hQ.eventually (eventually_ge_atTop B.bo6),
      hQ.eventually (eventually_ge_atTop (bP8 (4 * L / 3) 1)),
      aGb] with k xrs abo xrt lTn
    intro R C
    exact {
      awR := by rw [(old k).alW, hp.ayk]
      aPY := (old k).aZ0
      hC := by rw [(old k).C_eq, hp.ayk]
      hBase := hBase k
      lWo := kB.le
      aN1 := xrs
      aAE := abo
      aCi := by simpa only [jg] using ecj k
      awX := awX k
      auz := fun s hs hsF y hy => auz k s ⟨hs.1.1, hs.2⟩ hsF y hy
      aGp := fun s hs => (aGp k s hs).trans lTn
      hne := ⟨p0 k, (p0 k).property⟩
      htime := htime k
      hnorm := fun s hs z => (hG k s hs z).2.2
      hL := hL
      bGm := pF8 k
      bCI := tO
      jh := zero_lt_one
      bT5 := xrt }
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
variable (j : ℕ) (M : {k : ℕ // j ≤ k} → Type u)
  [∀ a, Qb (M a)] [∀ a, Qd E (M a)]
  [∀ a, Qg (𝓡 3) ∞ (M a)]
  {tau R : ℝ}
  (F : ∀ a, bY 3 (M a) (Icc (-tau) 0))
  (C : ∀ a, bm7 ((F a).metric 0) R)
noncomputable def brn
    (f0 : ℕ → E → V) (k : ℕ) : ℝ × E → V :=
  if hjk : j ≤ k then fun p =>
    ((F ⟨k, hjk⟩).metric p.1).c7 (C ⟨k, hjk⟩).chart p.2
  else fun p => f0 k p.2
theorem ew3 (f0 : ℕ → E → V)
    {k : ℕ} (hjk : j ≤ k) :
    brn j M F C f0 k =
      fun p : ℝ × E =>
        ((F ⟨k, hjk⟩).metric p.1).c7 (C ⟨k, hjk⟩).chart p.2 := by
  simp only [brn, dif_pos hjk]
theorem xta
    (U : Opens E) (hUR : (U : Set E) ⊆ Metric.ball 0 R)
    (f0 : ℕ → E → V) (hf0 : ∀ k, ContDiffOn ℝ ∞ (f0 k) U) :
    ∀ k, ContDiffOn ℝ ∞ (brn j M F C f0 k)
      (Icc (-tau) 0 ×ˢ (U : Set E)) := by
  intro k
  by_cases hjk : j ≤ k
  · rw [ew3 j M F C f0 hjk]
    exact (rH.bdY (F ⟨k, hjk⟩)
      Metric.isOpen_ball (C ⟨k, hjk⟩).smooth).mono
        (prod_mono (Subset.refl _) hUR)
  · simp only [brn, dif_neg hjk]
    exact (hf0 k).comp contDiffOn_snd (fun _ hp => hp.2)
theorem jTn
    (U : Opens E) (f0 : ℕ → E → V)
    (yA : ∀ a, EqOn (f0 a.val)
      (((F a).metric 0).c7 (C a).chart) U) :
    ∀ k, EqOn (fun x => brn j M F C f0 k (0, x))
      (f0 k) U := by
  intro k x hx
  by_cases hjk : j ≤ k
  · rw [ew3 j M F C f0 hjk]
    exact (yA ⟨k, hjk⟩ hx).symm
  · simp only [brn, dif_neg hjk]
theorem xsK (f0 : ℕ → E → V)
    {k : ℕ} (hjk : j ≤ k) (m : ℕ) (p : ℝ × E) :
    iteratedFDeriv ℝ m (brn j M F C f0 k) p =
      iteratedFDeriv ℝ m
        (fun q : ℝ × E => ((F ⟨k, hjk⟩).metric q.1).c7
          (C ⟨k, hjk⟩).chart q.2) p := by
  rw [ew3 j M F C f0 hjk]
end PoincareMT.je
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.amn
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qb M]
  [Qd (Qf ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
theorem bPk (D : aO g) (hepsilon : epsilon ≤ 1 / 200)
    (x : M) (hx : x ∈ N.carrier) (v w : Ql (𝓡 3) x)
    (hpair : aO.afl g x v w) :
    0 < D.oH x v w := by
  have hx' : x ∈ range N.forward := N.bPm.symm ▸ hx
  obtain ⟨p, rfl⟩ := hx'
  obtain ⟨e, g₀, h, D₀, Dh, U, hU, h0, iAK, hep, he, _hei, _hinv,
    _hg₀, hh, hzero, hΓ, nQ, kq⟩ := N.yeH hepsilon p
  subst p
  apply N.yeS D e Dh hU h0
    (he.mono iAK) hh ?_ v w hpair
  intro a b hlin
  exact D₀.yeU Dh 0 N.epsilon_pos.le
    hepsilon hzero hΓ nQ (fun u z hu hz huz => kq u z ⟨hu, hz, huz⟩) a b hlin
end PoincareMT.amn
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F0 : kW.{u}} {k : Nat}
  (Q : a0S S N C F0 k)
  (m13 : avd.{u} 3)
noncomputable def fUk (n : Nat) : aC8 (Q.flow n) where
  extended := Q.c2s m13
  bhC := (Q.flow n).ao7
  alW := (Q.alW n).symm
  aZ0 := (Q.aZ0 n).symm
  a1T := (Q.a1T n).symm
  identify := Q.a3h n
  amg := Q.gEq n
  bXF := Q.ipP n
  eaU := by
    intro a b hab hJ hfree hJ' aGM s t x
    exact Q.pnB a b hab hJ' aGM n a b hab hJ hfree
      s.1 t.1 s.2 t.2 s.2 t.2 x
  dcH := by
    intro T hT _ hne hT'
    let : Nonempty (Q.aMG T).carrier := hne
    exact Q.wDu n T hT hT'
  evS := by
    intro T hT hT' _ hne
    let : Nonempty (Q.aMG T).carrier := hne
    exact Q.wDv n T hT hT'
  eaV := by
    intro T hT hT' _ hne t ht ht'
    let : Nonempty (Q.aMG T).carrier := hne
    exact Q.wDw n T hT hT' t ht ht'
  eaW := by
    intro T hT hT' _ hne t ht ht' x hx
    let : Nonempty (Q.aMG T).carrier := hne
    exact Q.wDx n T hT hT' t ht ht' x hx
  eTh := by
    intro T hT _ he hT'
    let : IsEmpty (Q.aMG T).carrier := he
    exact Q.wDy m13 n T hT hT'
theorem wDz (n : Nat) :
    (Q.fUk m13 n).extended = Q.c2s m13 := rfl
noncomputable def pnC : aC8 F0 :=
  bk2.append Q.initial Q.cGZ (Q.fUk m13 0)
theorem wDA : (Q.pnC m13).extended = Q.c2s m13 :=
  bk2.jNv Q.initial Q.cGZ (Q.fUk m13 0)
end PoincareMT.M51.a0S
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T start : ℝ} {x : G.Point}
theorem l9r (C : blj G T start x)
    (E : acB G T x) {b : ℝ} (hb : 0 < b)
    (bwl : b ^ 2 ≤ T - start) {Z : G.Horizontal x}
    (hZ : (Z, b) ∈ E.domain) (gIi : E.action Z b < C.barrier) :
    MapsTo (E.gamma Z) (Icc 0 b) C.cage := by
  have htrace := C.fYd (b ^ 2) (sq_pos_of_pos hb) bwl
    (E.gamma Z b) (E.path Z b hZ hb) (by rwa [← E.bPp Z b hZ hb])
  intro s hs
  have hsq : s ^ 2 ∈ Icc 0 (b ^ 2) :=
    ⟨sq_nonneg s, (sq_le_sq₀ hs.1 hb.le).mpr hs.2⟩
  have heq := E.cH8 Z b hZ hb (s ^ 2) hsq
  rw [Real.sqrt_sq hs.1] at heq
  rw [← heq]
  exact htrace hsq
theorem yox
    (jo : kD.{0})
    (j5 : aaM.{u} 3)
    (LG : bmH G)
    (E : acB G T x) (C : blj G T start x)
    {b : ℝ} (hb : 0 < b) (bwl : b ^ 2 ≤ T - start)
    {y0 : G.Point} (p0 : zH G T 0 (b ^ 2) x y0)
    (hp0 : ag5 G p0 < C.barrier) :
    ∃ y : G.Point, ∃ p : zH G T 0 (b ^ 2) x y,
      ajV p ∧ ag5 G p ≤ ag5 G p0 ∧
      ∀ z : G.Point, ∀ q : zH G T 0 (b ^ 2) x z,
        ag5 G p ≤ ag5 G q := by
  classical
  let metric := G.e9.q8.toRiemannianMetric
  let : Qc (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let D := max 0 (ag5 G p0)
  have hD : 0 ≤ D := le_max_left _ _
  have p0g : D < C.barrier := max_lt
    (lt_of_le_of_lt (by positivity) C.gKc) hp0
  let B : Set (G.Horizontal x) := {Z | (Z, b) ∈ E.domain ∧ E.action Z b ≤ D}
  have hcompact : Qe B := yos jo j5 LG E hb hD
    C.fny (fun Z hZ hZD =>
      l9r C E hb bwl hZ (hZD.trans_lt p0g))
  have d5Q {z : G.Point} (q : zH G T 0 (b ^ 2) x z)
      (hq : ag5 G q ≤ D) :
      ∃ Z ∈ B, E.action Z b ≤ ag5 G q := by
    obtain ⟨p, hp⟩ := iA6 j5 C (sq_pos_of_pos hb) bwl q
      (hq.trans_lt p0g)
    obtain ⟨Z, dVo, htrace, _⟩ := gKe LG E p hp
    have hZ : (Z, b) ∈ E.domain := by simpa only [Real.sqrt_sq hb.le] using dVo
    have afT := (jYA E hb p hZ htrace).1
    exact ⟨Z, ⟨hZ, afT.le.trans ((hp q).trans hq)⟩, afT.le.trans (hp q)⟩
  obtain ⟨Z0, hZ0, _⟩ := d5Q p0 (le_max_right _ _)
  have afe : Qj (fun Z => E.action Z b) B := by
    intro Z hZ
    have hcont := ((LG.exponential.dRW T x E).2 Z b hZ.1 hb).1.continuousAt
    exact hcont.continuousWithinAt
  obtain ⟨Z, hZ, hmin⟩ := hcompact.exists_isMinOn ⟨Z0, hZ0⟩ afe
  let p := E.path Z b hZ.1 hb
  have hall (z : G.Point) (q : zH G T 0 (b ^ 2) x z) :
      ag5 G p ≤ ag5 G q := by
    rw [← E.bPp Z b hZ.1 hb]
    by_cases hq : D ≤ ag5 G q
    · exact hZ.2.trans hq
    · obtain ⟨W, hW, hWq⟩ := d5Q q (le_of_not_ge hq)
      exact (hmin hW).trans hWq
  exact ⟨E.gamma Z b, p, hall _, hall _ p0, hall⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T start : ℝ} {x : G.Point}
def dd6 (C : blj G T start x) : Set G.Point :=
  {y | G.e9.rW y ∈ Ico start T ∧
    ∃ p : zH G T 0 (T - G.e9.rW y) x y,
      ag5 G p < C.barrier}
theorem yj7
    (j5 : aaM.{u} 3)
    (LG : bmH G) (E : acB G T x)
    (C : blj G T start x) (aa9 : Icc start T ⊆ I.domain)
    {y : G.Point} (hy : y ∈ dd6 C) :
    ∃ V : Set G.Point, IsOpen V ∧ y ∈ V ∧
      V ∩ G.e9.rW ⁻¹' Ico start T ⊆ dd6 C := by
  obtain ⟨hyt, p0, hp0⟩ := hy
  have kB : 0 < T - G.e9.rW y := sub_pos.mpr hyt.2
  obtain ⟨p, hp⟩ := iA6 j5 C kB
    (sub_le_sub_left hyt.1 T) p0 hp0
  have hpB : ag5 G p < C.barrier := (hp p0).trans_lt hp0
  obtain ⟨Z, hZ, htrace, _⟩ := gKe LG E p hp
  have hs : 0 < Real.sqrt (T - G.e9.rW y) := Real.sqrt_pos.mpr kB
  obtain ⟨b, hsb, hZb, yj8⟩ : ∃ b : ℝ,
      Real.sqrt (T - G.e9.rW y) ≤ b ∧ (Z, b) ∈ E.domain ∧
      (G.e9.rW y = start ∨ Real.sqrt (T - G.e9.rW y) < b) := by
    by_cases ht : G.e9.rW y = start
    · exact ⟨_, le_rfl, hZ, Or.inl ht⟩
    · have hstart : start < G.e9.rW y := lt_of_le_of_ne hyt.1 (Ne.symm ht)
      have hinterior : G.e9.rW y ∈ interior I.domain := by
        apply mem_interior_iff_mem_nhds.mpr
        apply mem_of_superset (Ioo_mem_nhds hstart hyt.2)
        exact fun _ hz => aa9 (Ioo_subset_Icc_self hz)
      obtain ⟨b, hsb, hZb⟩ := l9n E hs hZ
        (by simpa only [Real.sq_sqrt kB.le, sub_sub_cancel] using hinterior)
      exact ⟨b, hsb.le, hZb, Or.inr hsb⟩
  let metric := G.e9.q8.toRiemannianMetric
  let : Qc (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  have kN : Qm (𝓘(ℝ, ℝ)) (gI 3) ∞ (E.gamma Z) (Icc 0 b) :=
    E.dCi.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun s hs' => (E.bIZ Z).out (E.bkW Z) hZb hs')
  have lB (s : ℝ) (hs' : s ∈ Icc 0 b) :
      G.e9.rW (E.gamma Z s) = T - s ^ 2 :=
    E.clock Z s ((E.bIZ Z).out (E.bkW Z) hZb hs')
  obtain ⟨V, hV, hyV, aMW⟩ := yj9 j5 p hpB (E.gamma Z)
    hsb kN lB (E.bfQ Z) htrace
  rcases yj8 with fq | hstrict
  · refine ⟨V, hV, hyV, ?_⟩
    intro z hz
    refine ⟨hz.2, aMW z hz.1 (sub_pos.mpr hz.2.2) ?_⟩
    apply (Real.sqrt_le_sqrt ?_).trans hsb
    exact sub_le_sub_left (fq.symm ▸ hz.2.1) T
  · let W : Set G.Point := {z | Real.sqrt (T - G.e9.rW z) < b}
    have hW : IsOpen W := isOpen_Iio.preimage
      (Real.continuous_sqrt.comp (continuous_const.sub
        (show ContMDiff (gI 3) (𝓘(ℝ, ℝ)) ∞
          (fun z : G.Point => G.e9.rW z) from
            G.e9.bdJ).continuous))
    refine ⟨V ∩ W, hV.inter hW, ⟨hyV, hstrict⟩, ?_⟩
    intro z hz
    exact ⟨hz.2, aMW z hz.1.1 (sub_pos.mpr hz.2.2) hz.1.2.le⟩
theorem yka
    (j5 : aaM.{u} 3)
    (LG : bmH G) (E : acB G T x)
    (C : blj G T start x) (aa9 : Icc start T ⊆ I.domain) :
    ∃ U : Set G.Point, IsOpen U ∧
      dd6 C = U ∩ G.e9.rW ⁻¹' Ico start T := by
  classical
  choose V hV hyV hsub using fun y : dd6 C =>
    yj7 j5 LG E C aa9 y.property
  refine ⟨⋃ y : dd6 C, V y, isOpen_iUnion hV, ?_⟩
  ext z
  constructor
  · intro hz
    exact ⟨mem_iUnion.mpr ⟨⟨z, hz⟩, hyV ⟨z, hz⟩⟩, hz.1⟩
  · rintro ⟨hzU, hzt⟩
    obtain ⟨y, hy⟩ := mem_iUnion.mp hzU
    exact hsub y ⟨hy, hzt⟩
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qd (Qf ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qh M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x3h
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : IsCompact A)
    (x₀ : H.aej g9)
    (hx₀ : 0 < (H.agV g9).aF x₀) :
    ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
      ∀ N : nJ (F.metric t), N.aan ≤ H.constant →
      N.connection = F.connection t →
      H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
      H.reference.forward t ht x₀ ∈ N.core →
      let S := H.aWF g9 t ht N.carrier
      (∀ x ∈ S, 0 < (H.agV g9).aF x) ∧
      ∃ b : ℝ, b < 2 * H.constant ∧ ∀ x ∈ S, ∀ y ∈ S,
        (H.agV g9).aF y ≤
          b * (H.agV g9).aF x := by
  let m := (H.agV g9).aF x₀ / 2
  have hm : 0 < m := half_pos hx₀
  let δ := m / (8 * (H.constant + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity [H.an2]
  have c0C : (H.constant + 1) * δ = m / 8 := by
    dsimp [δ]
    field_simp [ne_of_gt (add_pos H.an2 zero_lt_one)]
  have hbase : ∀ᶠ t in 𝓝[<] T, m < H.reference.scalar t x₀ :=
    (H.cTE g9 x₀).eventually (Ioi_mem_nhds (half_lt_self hx₀))
  have lZ := Metric.tendstoUniformlyOn_iff.mp
    (H.eau g9 hA) δ hδ
  filter_upwards [hbase, lZ] with t hbase lZ
  intro ht N hconstant aeS w7 cb8
  dsimp only
  let S := H.aWF g9 t ht N.carrier
  have hSA : S ⊆ A := H.dq0 g9 t ht N.carrier w7
  have hold (x : H.aej g9) :
      N.connection.aF (H.reference.forward t ht x) = H.reference.scalar t x := by
    rw [aeS, H.reference.aBH]
    rfl
  have yJ (x : H.aej g9) (hx : x ∈ S) :
      |H.reference.scalar t x - (H.agV g9).aF x| < δ := by
    simpa only [Real.dist_eq, abs_sub_comm] using lZ x (hSA hx)
  have jG (x : H.aej g9) (hx : x ∈ S) :
      m ≤ H.constant * H.reference.scalar t x := by
    have hp := N.ahx _ hx
    have hh := N.cSp hx (N.aWy cb8)
    rw [hold, hold] at hh
    rw [hold] at hp
    exact hbase.le.trans (hh.le.trans (mul_le_mul_of_nonneg_right hconstant hp.le))
  have ew4 (x : H.aej g9) (hx : x ∈ S) :
      7 * m / 8 ≤ H.constant * (H.agV g9).aF x := by
    have hh := (abs_sub_lt_iff.mp (yJ x hx)).1
    have hmul := mul_lt_mul_of_pos_left hh H.an2
    have hlo := jG x hx
    nlinarith
  constructor
  · intro x hx
    have hh : 0 < H.constant * (H.agV g9).aF x :=
      (by positivity : 0 < 7 * m / 8).trans_le (ew4 x hx)
    exact pos_of_mul_pos_right hh H.an2.le
  · refine ⟨3 * H.constant / 2, by nlinarith [H.an2], ?_⟩
    intro x hx y hy
    have hxpos := N.ahx _ hx
    have hratio := N.cSp hx hy
    rw [hold, hold] at hratio
    rw [hold] at hxpos
    have fnI := hratio.le.trans (mul_le_mul_of_nonneg_right hconstant hxpos.le)
    have hex := (abs_sub_lt_iff.mp (yJ x hx)).1
    have hey := (abs_sub_lt_iff.mp (yJ y hy)).2
    have hmul := mul_lt_mul_of_pos_left hex H.an2
    have hlo := ew4 x hx
    nlinarith
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nJ
variable {M : Type*} [Qb M]
  [Qd (Qf ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qh M] [Qk M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem x4W (N : nJ g)
    {B : ℝ} (hB : 0 ≤ B) (hscalar : ∀ z ∈ N.carrier, N.connection.aF z ≤ B)
    {y : M} (hy : y ∈ N.core) :
    (B + 1)⁻¹ ≤ N.ajj y := by
  have hr := N.aOC y hy
  have azk : y ∈ g.ball y (N.ajj y) := by
    change g.edist y y < ENNReal.ofReal (N.ajj y)
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr hr
  let : Nonempty (g.ball y (N.ajj y)) := ⟨⟨y, azk⟩⟩
  have aek : (N.ajj y)⁻¹ ^ 2 ≤ B := by
    rw [← N.a28 y hy]
    apply csSup_le (range_nonempty (fun z : g.ball y (N.ajj y) =>
      N.connection.aF z))
    rintro _ ⟨z, rfl⟩
    exact hscalar z (N.aZP y hy (subset_closure z.property))
  have hinv : (N.ajj y)⁻¹ ≤ B + 1 := by
    nlinarith [sq_nonneg ((N.ajj y)⁻¹ - 1)]
  have h := (inv_le_inv₀ (by positivity : 0 < B + 1) (inv_pos.mpr hr)).mpr hinv
  simpa only [inv_inv] using h
end PoincareMT.nJ
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qd (Qf ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qh M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pTp
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qe A) :
    ∃ B : ℝ, 0 < B ∧
      ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
        ∀ N : nJ (F.metric t), N.connection = F.connection t →
          H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
          (∀ z ∈ N.carrier, N.connection.aF z ≤ B) ∧
          (∀ z ∈ N.carrier,
            (F.connection t).iQ z ≤ 13 * max B (Real.exp 4)) ∧
          ∀ y ∈ N.core, (B + 1)⁻¹ ≤ N.ajj y := by
  obtain ⟨b, hb⟩ := (hA.image
    (H.agV g9).ayr).bddAbove
  let B := max b 1 + 1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right b 1]
  refine ⟨B, hB, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (H.eau g9 hA) 1 zero_lt_one] with t lZ
  intro ht N aeS w7
  have hscalar : ∀ z ∈ N.carrier, N.connection.aF z ≤ B := by
    intro z hz
    obtain ⟨x, hx, hxeq⟩ := w7 (mem_image_of_mem _ hz)
    have hf : H.reference.forward t ht x = z := by
      rw [hxeq]
      exact H.reference.z7 t ht z
    have hh := lZ x hx
    rw [Real.dist_eq, abs_sub_lt_iff] at hh
    have hbound := hb (mem_image_of_mem _ hx)
    have heq : N.connection.aF z = H.reference.scalar t x := by
      rw [aeS, ← hf]
      exact H.reference.aBH t ht x
    rw [heq]
    dsimp [B]
    linarith [le_max_left b 1]
  exact ⟨hscalar, fun z hz => H.pRP g9
    (H.reference.bwm ht) z (by simpa only [aeS] using hscalar z hz),
    fun y hy => N.x4W hB.le hscalar hy⟩
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.aho
theorem x2P {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : b ≤ c ^ 2 * a) :
    a ^ (-3 / 2 : ℝ) ≤ c ^ 3 * b ^ (-3 / 2 : ℝ) := by
  have hpow := Real.rpow_le_rpow_of_nonpos hb hab (by norm_num : (-3 / 2 : ℝ) ≤ 0)
  rw [Real.mul_rpow (sq_nonneg c) ha.le] at hpow
  have l5j : (c ^ 2) ^ (-3 / 2 : ℝ) = (c ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast_mul hc.le]
    norm_num
  rw [l5j] at hpow
  have h := mul_le_mul_of_nonneg_left hpow (pow_pos hc 3).le
  simpa only [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), one_mul] using h
end PoincareMT.aho
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qd (Qf ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qh M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x2Q
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : IsCompact A)
    (x₀ : H.aej g9)
    (hx₀ : 0 < (H.agV g9).aF x₀) :
    ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
      ∀ N : nJ (F.metric t), N.aan ≤ H.constant →
      N.connection = F.connection t →
      H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
      H.reference.forward t ht x₀ ∈ N.core →
      let S := H.aWF g9 t ht N.carrier
      m7 (H.awp g9) S <
        ENNReal.ofReal (2 * H.constant) * ENNReal.ofReal
          (aem (H.awp g9) (H.agV g9) S ^
            (-3 / 2 : ℝ)) := by
  let Q := (H.agV g9).aF x₀
  let c : ℝ := 11 / 10
  have hc : 1 < c := by norm_num [c]
  have hcpos := zero_lt_one.trans hc
  have hbase : ∀ᶠ t in 𝓝[<] T, Q / 2 < H.reference.scalar t x₀ :=
    (H.cTE g9 x₀).eventually_const_lt (half_lt_self hx₀)
  have hδ : 0 < Q / 20 := by dsimp [Q]; positivity
  filter_upwards [hbase, H.l5k g9 hA hδ,
    H.pSy g9 hA hc] with t l5l hsup z9
  intro ht N hconstant aeS w7 aj8
  dsimp only
  let S := H.aWF g9 t ht N.carrier
  have hxS : x₀ ∈ S := N.aWy aj8
  have hSA : S ⊆ A := H.dq0 g9 t ht N.carrier w7
  have l7 : H.reference.inverse t ht '' N.carrier ⊆ H.reference.anV := by
    rintro y hy
    obtain ⟨x, _, rfl⟩ := w7 hy
    exact x.property
  have hSopen : IsOpen S := N.rO.preimage
    ((H.reference.aa6 t ht).continuous.comp continuous_subtype_val)
  let old := aem (F.metric t) N.connection N.carrier
  let new := aem (H.awp g9) (H.agV g9) S
  have jWF : 0 < old := N.c1T
  have x2R : Q / 2 < old := by
    have hpoint := N.fke (N.aWy aj8)
    have hscalar : N.connection.aF (H.reference.forward t ht x₀) =
        H.reference.scalar t x₀ := by
      rw [aeS]
      exact H.reference.aBH t ht x₀
    rw [hscalar] at hpoint
    exact l5l.trans_le hpoint
  have cCE : 0 < new := by
    apply hx₀.trans_le
    apply le_csSup
    · apply (hA.bddAbove_image
        (H.agV g9).ayr.continuousOn).mono
      rintro _ ⟨x, rfl⟩
      exact ⟨x, hSA x.property, rfl⟩
    · exact ⟨⟨x₀, hxS⟩, rfl⟩
  have yJ := hsup S ⟨x₀, hxS⟩ hSA
  rw [H.l5m g9 t ht N.carrier l7,
    ← aeS] at yJ
  have acM : new ≤ c ^ 2 * old := by
    have hh := (abs_sub_lt_iff.mp yJ).2
    change new - old < Q / 20 at hh
    norm_num [c] at ⊢
    linarith
  have aoK := aho.x2P
    jWF cCE hcpos acM
  have himage : (fun x : H.aej g9 => H.reference.forward t ht x) '' S =
      N.carrier := by
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro y hy
      let x : H.aej g9 :=
        ⟨H.reference.inverse t ht y, l7 ⟨y, hy, rfl⟩⟩
      have hxy : H.reference.forward t ht x = y := H.reference.z7 t ht y
      refine ⟨x, ?_, hxy⟩
      change H.reference.forward t ht x ∈ N.carrier
      rw [hxy]
      exact hy
  have aE4 := H.pSz g9 ht hSopen.measurableSet
  rw [himage] at aE4
  have pS6 := (z9 S hSopen.measurableSet hSA).1
  rw [← aE4] at pS6
  have x2S : m7 (F.metric t) N.carrier ≤
      ENNReal.ofReal H.constant * ENNReal.ofReal (old ^ (-3 / 2 : ℝ)) :=
    N.aUB.le.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hconstant) _)
  have hreal : c ^ 3 * H.constant * old ^ (-3 / 2 : ℝ) <
      2 * H.constant * new ^ (-3 / 2 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left aoK (mul_pos (pow_pos hcpos 3) H.an2).le
    have hp : 0 < H.constant * new ^ (-3 / 2 : ℝ) :=
      mul_pos H.an2 (Real.rpow_pos_of_pos cCE _)
    dsimp [c] at hm ⊢
    nlinarith
  calc
    m7 (H.awp g9) S ≤
        ENNReal.ofReal c ^ 3 * m7 (F.metric t) N.carrier := pS6
    _ ≤ ENNReal.ofReal c ^ 3 *
        (ENNReal.ofReal H.constant * ENNReal.ofReal (old ^ (-3 / 2 : ℝ))) :=
      mul_le_mul_right x2S _
    _ = ENNReal.ofReal (c ^ 3 * H.constant * old ^ (-3 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_pow hcpos.le, ← ENNReal.ofReal_mul H.an2.le,
        ← ENNReal.ofReal_mul (pow_pos hcpos 3).le]
      congr 1
      ring
    _ < ENNReal.ofReal (2 * H.constant * new ^ (-3 / 2 : ℝ)) :=
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos (mul_pos (by norm_num) H.an2)
        (Real.rpow_pos_of_pos cCE _))).mpr hreal
    _ = ENNReal.ofReal (2 * H.constant) * ENNReal.ofReal (new ^ (-3 / 2 : ℝ)) :=
      ENNReal.ofReal_mul (mul_pos (by norm_num) H.an2).le
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
open adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qd E M]
  [Qg (𝓡 3) ∞ M] [Qh M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
  {t ε : ℝ} (ht : t ∈ Ico H.reference.kQ T)
theorem eVW :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (H.cnV g9 ht) :=
  (H.reference.aa6 t ht).comp contMDiff_subtype_val
theorem pTU
    (x : H.aej g9) (v w : Ql (𝓡 3) x) :
    (F.metric t).inner (H.cnV g9 ht x)
        (mfderiv (𝓡 3) (𝓡 3) (H.cnV g9 ht) x v)
        (mfderiv (𝓡 3) (𝓡 3) (H.cnV g9 ht) x w) =
      ((H.am8 g9).metric t).inner x v w := by
  change (F.metric t).inner (H.cnV g9 ht x)
      (mfderiv (𝓡 3) (𝓡 3) (H.reference.forward t ht ∘ Subtype.val) x v)
      (mfderiv (𝓡 3) (𝓡 3) (H.reference.forward t ht ∘ Subtype.val) x w) = _
  rw [mfderiv_comp x ((H.reference.aa6 t ht x).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x),
    Poincare.Geometry.Manifold.ahV.a6g]
  change (F.metric t).inner (H.reference.forward t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (H.reference.forward t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (H.reference.forward t ht) x w) = _
  rw [H.reference.amg]
  exact (H.dqZ g9 ht.2.ne x v w).symm
variable (N : zS F t ε) (hε : ε < 1 / 2)
  (x₀ : H.aej g9)
def cKd (z : e8) : E → H.aej g9 :=
  aho.chX (H.aej g9) x₀ ∘
    (H.reference.inverse t ht ∘ aku (N.atU hε) z.1 z.2)
variable (w7 : MapsTo (H.reference.inverse t ht) N.carrier H.reference.anV)
include w7
theorem pTz (z : e8) {p : E}
    (hp : p ∈ aL0 (N.atU hε) z.2) :
    (H.cKd g9 ht N hε x₀ z p : M) =
      H.reference.inverse t ht (aku (N.atU hε) z.1 z.2 p) :=
  aho.exY _ _
    (w7 (chI (N.atU hε) z.1 z.2 hp))
theorem l5X (z : e8) {p : E}
    (hp : p ∈ aL0 (N.atU hε) z.2) :
    H.cnV g9 ht (H.cKd g9 ht N hε x₀ z p) =
      aku (N.atU hε) z.1 z.2 p := by
  change H.reference.forward t ht (H.cKd g9 ht N hε x₀ z p : M) = _
  rw [H.pTz g9 ht N hε x₀ w7 z hp,
    H.reference.z7]
theorem jWO (z : e8) :
    Qm (𝓡 3) (𝓡 3) ∞ (H.cKd g9 ht N hε x₀ z)
      (aL0 (N.atU hε) z.2) := by
  apply aho.fZl
  · apply (H.reference.yF t ht).comp_contMDiffOn
    intro p hp
    exact (a9g (N.atU hε) z.1 z.2 hp).contMDiffWithinAt
  · intro p hp
    exact w7 (chI (N.atU hε) z.1 z.2 hp)
theorem x5v (z : e8) {p : E}
    (hp : p ∈ aL0 (N.atU hε) z.2) :
    (mfderiv (𝓡 3) (𝓡 3) (H.cKd g9 ht N hε x₀ z) p).IsInvertible := by
  let f := H.cKd g9 ht N hε x₀ z
  let k := cTk (N.atU hε) z.1 z.2 ∘ H.cnV g9 ht
  have hU := bjo (N.atU hε) z.2
  have hf := ((H.jWO g9 ht N hε x₀ w7 z).contMDiffAt
    (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have gs5 := fWQ (N.atU hε) z.1 z.2 hp
  rw [← H.l5X g9 ht N hε x₀ w7 z hp] at gs5
  have hk : MDifferentiableAt (𝓡 3) (𝓡 3) k (f p) :=
    (gs5.comp _ (H.eVW g9 ht _)).mdifferentiableAt (by simp)
  have hlocal : k ∘ f =ᶠ[𝓝 p] id := by
    filter_upwards [hU.mem_nhds hp] with y hy
    change cTk (N.atU hε) z.1 z.2
      (H.cnV g9 ht (H.cKd g9 ht N hε x₀ z y)) = y
    rw [H.l5X g9 ht N hε x₀ w7 z hy]
    exact fmM (N.atU hε) z.1 z.2 hy
  have hi := fUF hf hk hlocal
  let L : E →L[ℝ] E := mfderiv (𝓡 3) (𝓡 3) f p
  have hs : Function.Surjective L := LinearMap.surjective_of_injective (f := L.toLinearMap) hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), rfl⟩
theorem l5O (z : e8) {p : E}
    (hp : p ∈ aL0 (N.atU hε) z.2) :
    ((H.am8 g9).metric t).c7
        (H.cKd g9 ht N hε x₀ z) p =
      (F.metric t).c7 (aku (N.atU hε) z.1 z.2) p := by
  let f := H.cKd g9 ht N hε x₀ z
  let g := H.cnV g9 ht
  let e := aku (N.atU hε) z.1 z.2
  have heq : g ∘ f =ᶠ[𝓝 p] e := by
    filter_upwards [(bjo (N.atU hε) z.2).mem_nhds hp] with y hy
    exact H.l5X g9 ht N hε x₀ w7 z hy
  have hf := ((H.jWO g9 ht N hε x₀ w7 z).contMDiffAt
    ((bjo (N.atU hε) z.2).mem_nhds hp)).mdifferentiableAt (by simp)
  have hg := (H.eVW g9 ht (f p)).mdifferentiableAt (by simp)
  have hd := (mfderiv_comp p hg hf).symm.trans heq.mfderiv_eq
  ext v w
  change ((H.am8 g9).metric t).inner (f p)
      (mfderiv (𝓡 3) (𝓡 3) f p v) (mfderiv (𝓡 3) (𝓡 3) f p w) = _
  rw [← H.pTU g9 ht]
  have hv : mfderiv (𝓡 3) (𝓡 3) g (f p) (mfderiv (𝓡 3) (𝓡 3) f p v) =
      mfderiv (𝓡 3) (𝓡 3) e p v := congrArg (fun A : E →L[ℝ] E => A v) hd
  have hw : mfderiv (𝓡 3) (𝓡 3) g (f p) (mfderiv (𝓡 3) (𝓡 3) f p w) =
      mfderiv (𝓡 3) (𝓡 3) e p w := congrArg (fun A : E →L[ℝ] E => A w) hd
  erw [hv, hw]
  exact congrArg (fun y : (F.slice t).carrier => (F.metric t).inner y
    (mfderiv (𝓡 3) (𝓡 3) e p v) (mfderiv (𝓡 3) (𝓡 3) e p w)) heq.self_of_nhds
theorem x5t (z : e8)
    (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹) (j : ℕ) :
    iteratedFDeriv ℝ j (((H.am8 g9).metric t).c7
      (H.cKd g9 ht N hε x₀ z)) 0 =
      iteratedFDeriv ℝ j ((F.metric t).c7
        (aku (N.atU hε) z.1 z.2)) 0 := by
  apply Filter.EventuallyEq.eq_of_nhds
  apply Filter.EventuallyEq.iteratedFDeriv
  filter_upwards [(bjo (N.atU hε) z.2).mem_nhds
    (bmU (N.atU hε) hz)] with p hp
  exact H.l5O g9 ht N hε x₀ w7 z hp
end PoincareMT.zX
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qd (Qf ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qh M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
  {t : ℝ} (ht : t ∈ Ico H.reference.kQ T)
def dq3 : (H.aYf g9 T).slice.carrier → (F.slice t).carrier :=
  H.cnV g9 ht ∘ H.aQH g9
def dq2 (x₀ : H.aej g9) :
    (F.slice t).carrier → (H.aYf g9 T).slice.carrier :=
  (H.aQH g9).symm ∘
    (aho.chX (H.aej g9) x₀ ∘ H.reference.inverse t ht)
theorem l5Z : Topology.IsOpenEmbedding (H.dq3 g9 ht) :=
  ((H.reference.az5 t ht).comp
    (H.aej g9).isOpen.isOpenEmbedding_subtypeVal).comp
      (H.aQH g9).isOpenEmbedding
theorem x6t : ContMDiff (𝓡 3) (𝓡 3) ∞ (H.dq3 g9 ht) :=
  ((H.reference.aa6 t ht).comp contMDiff_subtype_val).comp
    (H.izN g9)
theorem x6u (x₀ : H.aej g9)
    (x : (H.aYf g9 T).slice.carrier) :
    H.dq2 g9 ht x₀ (H.dq3 g9 ht x) = x := by
  simp only [dq2, dq3, cnV, Function.comp_apply]
  rw [H.reference.tA, aho.gJj,
    Homeomorph.symm_apply_apply]
theorem izS (x₀ : H.aej g9) (y : (F.slice t).carrier)
    (hy : H.reference.inverse t ht y ∈ H.reference.anV) :
    H.dq3 g9 ht (H.dq2 g9 ht x₀ y) = y := by
  simp only [dq2, dq3, cnV, Function.comp_apply,
    Homeomorph.apply_symm_apply]
  rw [aho.exY _ _ hy, H.reference.z7]
theorem x6v (x₀ : H.aej g9) {A : Set (F.slice t).carrier}
    (hA : MapsTo (H.reference.inverse t ht) A H.reference.anV) :
    Qm (𝓡 3) (𝓡 3) ∞ (H.dq2 g9 ht x₀) A :=
  (H.l5S g9).comp_contMDiffOn
    (aho.fZl _ x₀
      (H.reference.yF t ht).contMDiffOn hA)
variable {ε : ℝ} (N : zS F t ε)
  (x₀ : H.aej g9)
  (w7 : MapsTo (H.reference.inverse t ht) N.carrier H.reference.anV)
def ec9 : Set (H.aYf g9 T).slice.carrier :=
  H.dq3 g9 ht ⁻¹' N.carrier
theorem l5P : IsOpen (H.ec9 g9 ht N) :=
  N.rO.preimage (H.l5Z g9 ht).continuous
def izT (x₀ : H.aej g9)
    (w7 : MapsTo (H.reference.inverse t ht) N.carrier H.reference.anV) :
    H.ec9 g9 ht N ≃ₜ N.carrier := by
  apply (H.l5Z g9 ht).isEmbedding.homeomorphOfSubsetRange
  intro y hy
  exact ⟨H.dq2 g9 ht x₀ y,
    H.izS g9 ht x₀ y (w7 hy)⟩
theorem pTV (y : N.carrier) :
    ((H.izT g9 ht N x₀ w7).symm y :
      (H.aYf g9 T).slice.carrier) = H.dq2 g9 ht x₀ y := by
  apply (H.l5Z g9 ht).injective
  rw [H.izS g9 ht x₀ y (w7 y.property)]
  exact congrArg Subtype.val ((H.izT g9 ht N x₀ w7).apply_symm_apply y)
def jWP : axX ε ≃ₜ H.ec9 g9 ht N :=
  N.coordinate.trans (H.izT g9 ht N x₀ w7).symm
def ddX : e8 → (H.aYf g9 T).slice.carrier :=
  H.dq2 g9 ht x₀ ∘ N.cO
def izQ : (H.aYf g9 T).slice.carrier → e8 :=
  N.dD ∘ H.dq3 g9 ht
theorem pTD (z : axX ε) :
    (H.jWP g9 ht N x₀ w7 z : (H.aYf g9 T).slice.carrier) =
      H.ddX g9 ht N x₀ (z.1, (z.2 : ℝ)) := by
  change ((H.izT g9 ht N x₀ w7).symm (N.coordinate z) :
    (H.aYf g9 T).slice.carrier) = _
  rw [H.pTV g9 ht N x₀ w7]
  exact congrArg (H.dq2 g9 ht x₀) (N.cO_eq z)
include w7 in
theorem l5Q :
    Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (H.ddX g9 ht N x₀)
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) := by
  apply (H.x6v g9 ht x₀ w7).comp N.acz
  intro z hz
  change N.cO z ∈ N.carrier
  exact N.cO_eq (z.1, ⟨z.2, hz.2⟩) ▸ (N.coordinate (z.1, ⟨z.2, hz.2⟩)).property
theorem x6l (x : (H.aYf g9 T).slice.carrier)
    (hx : x ∈ H.ec9 g9 ht N) :
    (H.izQ g9 ht N x).2 ∈ Ioo (-ε⁻¹) ε⁻¹ :=
  N.aa3 _ hx
theorem x6m (z : axX ε) :
    H.izQ g9 ht N (H.jWP g9 ht N x₀ w7 z) =
      (z.1, (z.2 : ℝ)) := by
  change N.dD (H.dq3 g9 ht
    ((H.izT g9 ht N x₀ w7).symm (N.coordinate z))) = _
  rw [H.pTV g9 ht N x₀ w7]
  rw [H.izS g9 ht x₀ _ (w7 (N.coordinate z).property)]
  exact N.dD_left z
theorem x6n (x : (H.aYf g9 T).slice.carrier)
    (hx : x ∈ H.ec9 g9 ht N) :
    H.ddX g9 ht N x₀ (H.izQ g9 ht N x) = x := by
  change H.dq2 g9 ht x₀ (N.cO
    (N.dD (H.dq3 g9 ht x))) = x
  rw [N.dD_right _ hx, H.x6u]
theorem x6o :
    Qm (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (H.izQ g9 ht N)
      (H.ec9 g9 ht N) :=
  N.afX.comp (H.x6t g9 ht).contMDiffOn (fun _ hx => hx)
end PoincareMT.zX
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.adY
theorem pTW
    {M : Type u} [Qb M]
    [Qd (Qf ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    (z : e8) (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (j : ℕ) :
    iteratedFDeriv ℝ j ((aZW N).c7
        (aku N z.1 z.2)) 0 =
      N.connection.aF N.center •
        iteratedFDeriv ℝ j (g.c7 (aku N z.1 z.2)) 0 := by
  have heq : (aZW N).c7 (aku N z.1 z.2) =
      fun y => N.connection.aF N.center •
        g.c7 (aku N z.1 z.2) y := by
    funext y
    ext v w
    rfl
  rw [heq]
  apply iteratedFDeriv_const_smul_apply'
  exact (g.aii
    (a9g N z.1 z.2 (bmU N hz))).of_le
    (by exact_mod_cast le_top)
end PoincareMT.adY
namespace PoincareMT.zX
open adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qd E M]
  [Qg (𝓡 3) ∞ M] [Qh M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x6y
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qe A)
    {ε l u : ℝ} (hε : ε ≤ 1 / 200) (hl : 0 < l) (hu : 0 < u)
    (m : ℕ) (hm : m ≤ ⌊ε⁻¹⌋₊) :
    ∃ s B : ℝ, H.reference.kQ < s ∧ s < T ∧ 0 ≤ B ∧
      ∀ t ∈ Ico s T, ∀ N : d9 ((H.am8 g9).metric t),
        N.epsilon = ε → N.carrier ⊆ A →
        l ≤ N.connection.aF N.center →
        N.connection.aF N.center ≤ u →
        ∀ z : e8, z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        ∀ r ∈ Icc t T, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (((H.am8 g9).metric r).c7
              (aku N z.1 z.2)) 0 -
            iteratedFDeriv ℝ j (((H.am8 g9).metric t).c7
              (aku N z.1 z.2)) 0‖ ≤ B * (r - t) := by
  obtain ⟨sK, hsK, izx, kq⟩ := H.l45 g9 hA
  choose K hK kq using kq
  obtain ⟨sG, hsG, izy, d7⟩ := H.l46 g9 hA
  obtain ⟨Z, hZ, oC⟩ := l5N.{u} m
  obtain ⟨B, hB, htime⟩ := aaI.pTy
    3 m K (fun _ => Z / l) (fun j => (hK j).le)
    (a := 1 / (8 * u)) (b := 12 / l) (by positivity) (by positivity)
  obtain ⟨s, hs, hsT⟩ := exists_between
    (max_lt izx (max_lt izy (by linarith : T - 1 < T)))
  have ec7 : sK < s := (le_max_left _ _).trans_lt hs
  have izz : sG < s := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hs)
  have hsone : T - 1 < s := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hs)
  refine ⟨s, B, hsK.trans ec7, hsT, hB, ?_⟩
  intro t ht N hNε hNA hql hqu z hz r hr j hj
  let f := aku N z.1 z.2
  let U := aL0 N z.2
  have hU : IsOpen U := bjo N z.2
  have hzero : (0 : E) ∈ U := bmU N hz
  have hf : Qm (𝓡 3) (𝓡 3) ∞ f U :=
    fun p hp => (a9g N z.1 z.2 hp).contMDiffWithinAt
  have hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible :=
    fun _ hy => chv N z.1 z.2 hy
  have dSD : f 0 ∈ A := hNA (chI N z.1 z.2 hzero)
  let q := N.connection.aF N.center
  have hq : 0 < q := N.aiy
  have htG : t ∈ Ico sG T := ⟨izz.le.trans ht.1, ht.2⟩
  have hell : ∀ cnW ∈ Ico t T, ∀ v : E,
      (1 / (8 * u)) * ‖v‖ ^ 2 ≤
          ((H.am8 g9).metric cnW).c7 f 0 v v ∧
        ((H.am8 g9).metric cnW).c7 f 0 v v ≤
          (12 / l) * ‖v‖ ^ 2 := by
    intro cnW chM v
    have afR := pTA N (hNε ▸ hε) z hz v
    change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ q * ((H.am8 g9).metric t).c7
        f 0 v v ∧ q * ((H.am8 g9).metric t).c7 f 0 v v ≤ 3 * ‖v‖ ^ 2 at afR
    have hnonneg : 0 ≤ ((H.am8 g9).metric t).c7 f 0 v v := by
      nlinarith [sq_nonneg ‖v‖]
    have j4 := mul_le_mul_of_nonneg_right hqu hnonneg
    have jG := mul_le_mul_of_nonneg_right hql hnonneg
    have hvG : cnW ∈ Ico sG T := ⟨htG.1.trans chM.1, chM.2⟩
    have htr := d7 t htG cnW hvG _ dSD (mfderiv (𝓡 3) (𝓡 3) f 0 v)
    have hrt := d7 cnW hvG t htG _ dSD (mfderiv (𝓡 3) (𝓡 3) f 0 v)
    change ((H.am8 g9).metric t).c7 f 0 v v ≤
      4 * ((H.am8 g9).metric cnW).c7 f 0 v v at htr
    change ((H.am8 g9).metric cnW).c7 f 0 v v ≤
      4 * ((H.am8 g9).metric t).c7 f 0 v v at hrt
    constructor
    · rw [one_div_mul_eq_div]
      apply (div_le_iff₀ (by positivity : 0 < 8 * u)).mpr
      nlinarith [mul_le_mul_of_nonneg_left htr hu.le]
    · rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hl).mpr
      nlinarith [mul_le_mul_of_nonneg_left hrt hl.le]
  have cRi : ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (((H.am8 g9).metric t).c7 f) 0‖ ≤ Z / l := by
    intro k hk
    have h := oC N (by rw [hNε]; linarith) (hNε ▸ hm) z hz k hk
    rw [pTW N z hz, norm_smul,
      Real.norm_eq_abs, abs_of_pos N.aiy] at h
    apply (le_div_iff₀ hl).mpr
    have jg := mul_le_mul_of_nonneg_right hql
      (norm_nonneg (iteratedFDeriv ℝ k (((H.am8 g9).metric t).c7 f) 0))
    nlinarith
  exact htime (H.am8 g9) hU hf hinv
    ((hsK.trans ec7).trans_le ht.1) ht.2 (by linarith [ht.1]) hzero hell
    (fun k _ cnW chM => kq k cnW
      ⟨ec7.le.trans (ht.1.trans chM.1), chM.2⟩ _ dSD) cRi r hr j hj
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
open aho.byV
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qd E M]
  [Qg (𝓡 3) ∞ M] [Qh M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x1K
    (H : zX F T M) (g9 : kD.{u})
    (hepsilon : H.epsilon ≤ c28)
    (x : H.aej g9) (hpos : 0 < (H.agV g9).aF x)
    {A : Set (H.aej g9)} (hA : Qe A)
    (m : ℕ) (hm : m ≤ ⌊H.epsilon⁻¹⌋₊) :
    ∃ s B : ℝ, H.reference.kQ < s ∧ s < T ∧ 0 ≤ B ∧
      ∀ t ∈ Ico s T,
        ∀ N : amn ((H.am8 g9).metric t) H.epsilon,
          x ∈ N.carrier → N.carrier ⊆ A → ∀ y : N.model.carrier,
          ∃ (U : Set E) (f : E → N.model.carrier), IsOpen U ∧ (0 : E) ∈ U ∧ f 0 = y ∧
            Qm (𝓡 3) (𝓡 3) ∞ f U ∧
            (∀ z ∈ U, (mfderiv (𝓡 3) (𝓡 3) f z).IsInvertible) ∧
            (∀ z ∈ U, ∀ v w : E, b65.inner z v w =
              N.afY.inner (f z) (mfderiv (𝓡 3) (𝓡 3) f z v)
                (mfderiv (𝓡 3) (𝓡 3) f z w)) ∧
            ∀ j ≤ m,
              ‖iteratedFDeriv ℝ j ((H.awp g9).c7 (N.forward ∘ f)) 0 -
                iteratedFDeriv ℝ j (((H.am8 g9).metric t).c7
                  (N.forward ∘ f)) 0‖ ≤ B * (T - t) := by
  classical
  let l := (H.agV g9).aF x / 14
  let u := 2 * (H.agV g9).aF x / 5
  have hl : 0 < l := by dsimp [l]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨a, haT, jg⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (H.pSO g9 hepsilon x hpos)
  obtain ⟨sK, hsK, izx, kq⟩ := H.l45 g9 hA
  choose K hK kq using kq
  obtain ⟨sG, hsG, izy, d7⟩ := H.l46 g9 hA
  obtain ⟨Z, hZ, oC⟩ := x1R.{u} m
  obtain ⟨B, hB, htime⟩ := aaI.pSP
    3 m K (fun _ => Z / l) (fun j => (hK j).le)
    (a := 1 / (8 * u)) (b := 8 / l) (by positivity) (by positivity)
  obtain ⟨s, hs, hsT⟩ := exists_between
    (max_lt izx (max_lt izy (max_lt haT (by linarith : T - 1 < T))))
  have ec7 : sK < s := (le_max_left _ _).trans_lt hs
  have izz : sG < s := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hs)
  have hsa : a < s := (le_max_left _ _).trans_lt
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hs))
  have hsone : T - 1 < s := (le_max_right _ _).trans_lt
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hs))
  refine ⟨s, B, hsK.trans ec7, hsT, hB, ?_⟩
  intro t ht N hxN hNA y
  have hsc : l < N.scale ∧ N.scale < u := jg ⟨hsa.trans_le ht.1, ht.2⟩ N hxN
  obtain ⟨U, f, hU, hzero, hfzero, hf, hinv, oq, qO⟩ := oC N
    (le_trans hepsilon (le_trans l47 (by norm_num))) hm y
  refine ⟨U, f, hU, hzero, hfzero, hf, hinv, oq, ?_⟩
  have he : Qm (𝓡 3) (𝓡 3) ∞ (N.forward ∘ f) U :=
    N.aa6.comp_contMDiffOn hf
  have bdi : ∀ z ∈ U, (mfderiv (𝓡 3) (𝓡 3) (N.forward ∘ f) z).IsInvertible :=
    fun z hz => N.x1S hU hf hinv hz
  have hyA : N.forward (f 0) ∈ A := hNA (N.bPm ▸ mem_range_self (f 0))
  have htG : t ∈ Ico sG T := ⟨izz.le.trans ht.1, ht.2⟩
  have hell : ∀ r ∈ Ico t T, ∀ v : E,
      (1 / (8 * u)) * ‖v‖ ^ 2 ≤ ((H.am8 g9).metric r).c7
        (N.forward ∘ f) 0 v v ∧
      ((H.am8 g9).metric r).c7 (N.forward ∘ f) 0 v v ≤
        (8 / l) * ‖v‖ ^ 2 := by
    intro r hr v
    have hrG : r ∈ Ico sG T := ⟨htG.1.trans hr.1, hr.2⟩
    have afR := N.x1T hepsilon (oq 0 hzero) v
    rw [N.pSQ hU hf hzero] at afR
    change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ N.scale *
      ((H.am8 g9).metric t).c7 (N.forward ∘ f) 0 v v ∧
      N.scale * ((H.am8 g9).metric t).c7 (N.forward ∘ f) 0 v v ≤
        2 * ‖v‖ ^ 2 at afR
    have hnonneg : 0 ≤ ((H.am8 g9).metric t).c7
        (N.forward ∘ f) 0 v v := by nlinarith [N.iO, sq_nonneg ‖v‖]
    have j4 := mul_le_mul_of_nonneg_right hsc.2.le hnonneg
    have jG := mul_le_mul_of_nonneg_right hsc.1.le hnonneg
    have htr := d7 t htG r hrG _ hyA (mfderiv (𝓡 3) (𝓡 3) (N.forward ∘ f) 0 v)
    have hrt := d7 r hrG t htG _ hyA (mfderiv (𝓡 3) (𝓡 3) (N.forward ∘ f) 0 v)
    change ((H.am8 g9).metric t).c7 (N.forward ∘ f) 0 v v ≤
      4 * ((H.am8 g9).metric r).c7 (N.forward ∘ f) 0 v v at htr
    change ((H.am8 g9).metric r).c7 (N.forward ∘ f) 0 v v ≤
      4 * ((H.am8 g9).metric t).c7 (N.forward ∘ f) 0 v v at hrt
    constructor
    · rw [one_div_mul_eq_div]
      apply (div_le_iff₀ (by positivity : 0 < 8 * u)).mpr
      nlinarith [mul_le_mul_of_nonneg_left htr hu.le]
    · rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hl).mpr
      nlinarith [mul_le_mul_of_nonneg_left hrt hl.le]
  have cRi : ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (((H.am8 g9).metric t).c7
        (N.forward ∘ f)) 0‖ ≤ Z / l := by
    intro j hj
    have h := qO j hj
    rw [N.x1U hU hf hzero j, norm_smul,
      Real.norm_eq_abs, abs_of_pos N.iO] at h
    apply (le_div_iff₀ hl).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsc.1.le
      (norm_nonneg (iteratedFDeriv ℝ j (((H.am8 g9).metric t).c7
        (N.forward ∘ f)) 0))]
  intro j hj
  have h := htime (H.am8 g9) hU he bdi
    ((hsK.trans ec7).trans_le ht.1) ht.2 (by linarith [ht.1]) hzero hell
    (fun k _ r hr => kq k r ⟨ec7.le.trans (ht.1.trans hr.1), hr.2⟩ _ hyA)
    cRi j hj
  rwa [H.jWv g9] at h
end PoincareMT.zX
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E}
theorem jWq (e : av6 K) (n : ℕ) : IsConnected (e.tail n) := by
  obtain ⟨x, hx, heq⟩ := e.gIO n
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr hx
theorem ec2 (e : av6 K) (n : ℕ) :
    IsConnected (Subtype.val '' e.tail n : Set (E.extended.slice T).carrier) :=
  (e.jWq n).image _ continuous_subtype_val.continuousOn
theorem ec3 (e : av6 K) (n : ℕ)
    {L : Set (E.extended.slice T).carrier} (hL : Qe L) :
    ¬ Subtype.val '' e.tail n ⊆ L := by
  have hK : IsClosed K.component := by
    rw [K.arX]
    exact isClosed_connectedComponent
  intro hsub
  exact e.chb n (Subtype.val ⁻¹' L)
    (hK.isClosedEmbedding_subtypeVal.isCompact_preimage hL)
    (fun x hx => hsub ⟨x, hx, rfl⟩)
theorem x0k (e : av6 K) : ¬ Qe K.component := by
  intro hK
  exact e.ec3 0 hK (by rintro _ ⟨x, _, rfl⟩; exact x.property)
theorem pR3 (e : av6 K)
    {x y : (E.extended.slice T).carrier} (hx : x ∈ K.component)
    (hy : x ∈ connectedComponent y) : ¬ Qe (connectedComponent y) := by
  have hxy : connectedComponent y = K.component := by
    rw [K.arX] at hx ⊢
    exact (connectedComponent_eq hy).trans (connectedComponent_eq hx).symm
  simpa only [hxy] using e.x0k
theorem pRZ (e : av6 K) {C : ℝ}
    (N : aBD (E.extended.metric T) (E.extended.connection T) C)
    {x : (E.extended.slice T).carrier} (hx : x ∈ K.component) : x ∉ N.carrier := by
  intro hxN
  exact e.pR3 hx (N.arX ▸ hxN)
    (N.arX ▸ N.compact)
theorem pR0 (e : av6 K) {epsilon : ℝ}
    (N : amn (E.extended.metric T) epsilon)
    {x : (E.extended.slice T).carrier} (hx : x ∈ K.component) : x ∉ N.carrier := by
  intro hxN
  exact e.pR3 hx (N.arX ▸ hxN)
    (N.arX ▸ N.compact)
end PoincareMT.av6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem rOW :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qd (Qf ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qh M] [Qk M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) (a : ℤ),
      C.shape = ae6.forward a → epsilon ≤ oB →
      (closure ((C.b9 a).region (epsilon⁻¹ / 2) epsilon⁻¹) ⊆
          (C.b9 (a + 1)).carrier ∧
        closure ((C.b9 (a + 1)).region
            (-epsilon⁻¹) (-epsilon⁻¹ / 2)) ⊆ (C.b9 a).carrier) →
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
        ((C.b9 (i + 1)).center ∈
              closure ((C.b9 i).region 0 epsilon⁻¹) ∧
            (C.b9 (i + 1)).center ∉ (C.b9 i).carrier) ∨
          ((C.b9 i).center ∈
              closure ((C.b9 (i + 1)).region (-epsilon⁻¹) 0) ∧
            (C.b9 i).center ∉ (C.b9 (i + 1)).carrier)) →
      (C.b9 a).IsSeparating := by
  obtain ⟨dbc, hMpos, gxS, afW⟩ :=
    jBT.{u}
  refine ⟨dbc, hMpos, gxS, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a hshape oQ aG2 bcq
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := epsilon⁻¹
  let N := C.b9 a
  let N1 := C.b9 (a + 1)
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let V : Set M := ⋃ i ∈ Ici (a + 1), (C.b9 i).carrier
  let G : M → ℝ := fun x =>
    if x ∈ N.carrier then (N.dD x).2 else L
  have heM : epsilon ≤ dbc := oQ
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ a ≤ i := by
    rw [hshape]
    rfl
  have ha : a ∈ C.shape.active := (aaD a).mpr le_rfl
  have ha1 : a + 1 ∈ C.shape.active := (aaD (a + 1)).mpr (by omega)
  have hNe : N.epsilon = epsilon := C.aaX a ha
  have hN1e : N1.epsilon = epsilon := C.aaX (a + 1) ha1
  have aqp : 0 < epsilon := hNe ▸ N.epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have ggB (i : ℤ) (hi : i ∈ C.shape.active) : (C.b9 i).carrier ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
  have hNU : N.carrier ⊆ U := ggB a ha
  have rTA : N1.carrier ⊆ U := ggB (a + 1) ha1
  have aWl (x : M) (hx : x ∈ N.carrier) :
      G x = (N.dD x).2 := by
    simp only [G, if_pos hx]
  have anQ (x : M) (hx : x ∉ N.carrier) : G x = L := by
    simp only [G, if_neg hx]
  change closure (N.region (L / 2) L) ⊆ N1.carrier ∧
    closure (N1.region (-L) (-L / 2)) ⊆ N.carrier at aG2
  let restrict (s : ae6) (hs : s.active.Nonempty)
      (hsub : s.active ⊆ C.shape.active) : aaz g epsilon := {
    shape := s
    b9 := C.b9
    axq := C.axq
    selected := fun i hi => C.selected i (hsub hi)
    aBj := hs
    aaX := fun i hi => C.aaX i (hsub hi)
    boJ := by
      intro i hi j hj hij
      exact C.boJ (hsub hi) (hsub hj) hij
    aX5 := fun i hi hn => C.aX5 i (hsub hi) (hsub hn)
    aBY := fun i hi hn =>
      C.aBY i (hsub hi) (hsub hn)
    aGi := fun i hi hn =>
      C.aGi i (hsub hi) (hsub hn)
    bcp := fun i hi j hj hij =>
      C.bcp i (hsub hi) j (hsub hj) hij
    bkI := fun i hi hn =>
      C.bkI i (hsub hi) (hsub hn) }
  have hfinite (j : ℤ) (haj : a ≤ j) :
      Qj G (⋃ i ∈ Icc a j, (C.b9 i).carrier) := by
    let Cj := restrict (.finite a j) ⟨a, le_rfl, haj⟩
      (fun i hi => (aaD i).mpr hi.1)
    exact (Cj.eFl rfl).1
  have hUopen : IsOpen U :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (C.b9 i).rO
  have hGc : Qj G U := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    have haj : a ≤ j := (aaD j).mp hj
    have nqJ : IsOpen (⋃ i ∈ Icc a j, (C.b9 i).carrier) :=
      isOpen_iUnion fun i => isOpen_iUnion fun _ => (C.b9 i).rO
    exact (hfinite j haj).continuousAt
      (nqJ.mem_nhds (mem_iUnion₂.mpr ⟨j, ⟨haj, le_rfl⟩, hxj⟩))
  have hzero (x : M) : G x = 0 ↔ x ∈ N.lK := by
    constructor
    · intro hx
      by_cases hxN : x ∈ N.carrier
      · apply (N.aDr x).mpr
        exact ⟨hxN, (aWl x hxN).symm.trans hx⟩
      · rw [anQ x hxN] at hx
        linarith only [hL, hx]
    · intro hx
      obtain ⟨hxN, hh⟩ := (N.aDr x).mp hx
      exact (aWl x hxN).trans hh
  let adix := restrict (.forward (a + 1))
      ⟨a + 1, by change a + 1 ≤ a + 1; exact le_rfl⟩ (by
    intro i hi
    change a + 1 ≤ i at hi
    exact (aaD i).mpr (by omega))
  have a80 : frontier V ⊆ closure (N1.region (-L) 0) := by
    have hf := afW adix heM (by
      intro i hi hn
      change a + 1 ≤ i at hi
      change a + 1 ≤ i + 1 at hn
      exact bcq i ((aaD i).mpr (by omega))
        ((aaD (i + 1)).mpr (by omega)))
    change frontier (⋃ i ∈ Ici (a + 1), (C.b9 i).carrier) ⊆
      closure ((C.b9 (a + 1)).region (-L) 0) at hf
    exact hf
  have hVU : V ⊆ U := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    change a + 1 ≤ i at hi
    exact ggB i ((aaD i).mpr (by omega)) hxi
  have abC (A : d9 g) (heA : A.epsilon = epsilon)
      {c d : ℝ} (hc : -L < c) (hd : d < L) :
      IsClosed (A.cO '' (univ ×ˢ Icc c d)) ∧
        A.cO '' (univ ×ˢ Icc c d) ⊆ A.carrier := by
    constructor
    · exact (A.aOz (by rw [heA]; exact hc)
        (by rw [heA]; exact hd)).isClosed
    · rintro x ⟨z, hz, rfl⟩
      apply A.acj
      refine ⟨mem_univ _, ?_, ?_⟩ <;> rw [heA]
      · exact hc.trans_le hz.2.1
      · exact hz.2.2.trans_lt hd
  let Kp := N.cO '' (univ ×ˢ Icc (0 : ℝ) (L / 2))
  have hKp := abC N hNe (c := 0) (d := L / 2)
    (by linarith only [hL]) (by linarith only [hL])
  have nqK : N.region 0 L ⊆ Kp ∪ N.region (L / 2) L := by
    intro x hx
    by_cases hh : (N.dD x).2 ≤ L / 2
    · exact Or.inl ⟨N.dD x,
        ⟨mem_univ _, hx.2.1.le, hh⟩, N.an7 hx.1⟩
    · exact Or.inr ⟨hx.1, lt_of_not_ge hh, hx.2.2⟩
  have nqL : closure (N.region 0 L) ⊆ U := by
    intro x hx
    have hh := closure_mono nqK hx
    rw [closure_union, hKp.1.closure_eq] at hh
    exact hh.elim (fun h => hNU (hKp.2 h)) (fun h => rTA (aG2.1 h))
  let Km := N1.cO '' (univ ×ˢ Icc (-L / 2) (0 : ℝ))
  have hKm := abC N1 hN1e (c := -L / 2) (d := 0)
    (by linarith only [hL]) (by linarith only [hL])
  have nqM : N1.region (-L) 0 ⊆ N1.region (-L) (-L / 2) ∪ Km := by
    intro x hx
    by_cases hh : (N1.dD x).2 < -L / 2
    · exact Or.inl ⟨hx.1, hx.2.1, hh⟩
    · exact Or.inr ⟨N1.dD x,
        ⟨mem_univ _, le_of_not_gt hh, hx.2.2.le⟩, N1.an7 hx.1⟩
  have nqN : closure (N1.region (-L) 0) ⊆ U := by
    intro x hx
    have hh := closure_mono nqM hx
    rw [closure_union, hKm.1.closure_eq] at hh
    exact hh.elim (fun h => hNU (aG2.2 h)) (fun h => rTA (hKm.2 h))
  have gf4 : closure V ⊆ U := by
    intro x hx
    rw [closure_eq_self_union_frontier] at hx
    exact hx.elim (fun h => hVU h) (fun h => nqN (a80 h))
  have nqO : IsConnected U := by
    apply IsConnected.biUnion_of_chain C.aBj
    · rw [hshape]
      exact ordConnected_Ici
    · intro i _
      exact (C.b9 i).aNT
    · intro i hi hn
      change i + 1 ∈ C.shape.active at hn
      change ((C.b9 i).carrier ∩ (C.b9 (i + 1)).carrier).Nonempty
      exact C.aX5 i hi hn
  have i6L : U ⊆ connectedComponent N.center :=
    nqO.subset_connectedComponent (hNU (N.abQ
      N.aay))
  let D := connectedComponent N.center \ N.lK
  let A : Set M := U ∩ G ⁻¹' Ioi 0
  have hAopen : IsOpen A := hGc.isOpen_inter_preimage hUopen isOpen_Ioi
  have hAD : A ⊆ D := by
    intro x hx
    refine ⟨i6L hx.1, ?_⟩
    intro hxS
    exact (ne_of_gt hx.2) ((hzero x).mpr hxS)
  have egD : A ⊆ N.region 0 L ∪ V := by
    intro x hx
    by_cases hxN : x ∈ N.carrier
    · left
      have hh : (N.dD x).2 ∈ Ioo (-L) L := by
        simpa only [hNe] using (N.aa3 x hxN).2
      refine ⟨hxN, ?_, hh.2⟩
      rw [← aWl x hxN]
      exact hx.2
    · right
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx.1
      have hia : a ≤ i := (aaD i).mp hi
      have hine : i ≠ a := by
        intro h
        exact hxN (by simpa only [h] using hxi)
      exact mem_iUnion₂.mpr ⟨i, show i ∈ Ici (a + 1) from by
        change a + 1 ≤ i
        omega, hxi⟩
  have d7n : closure A ⊆ U := by
    intro x hx
    have hh := closure_mono egD hx
    rw [closure_union] at hh
    exact hh.elim (fun h => nqL h) (fun h => gf4 h)
  have nqP : closure A ∩ D ⊆ A := by
    intro x hx
    have hxU := d7n hx.1
    have hge : 0 ≤ G x := by
      by_contra h
      have hneg : G x < 0 := lt_of_not_ge h
      obtain ⟨y, hypos, hyA⟩ := (mem_closure_iff.mp hx.1)
        (U ∩ G ⁻¹' Iio 0) (hGc.isOpen_inter_preimage hUopen isOpen_Iio) ⟨hxU, hneg⟩
      exact lt_asymm (show G y < 0 from hypos.2) (show 0 < G y from hyA.2)
    refine ⟨hxU, ?_⟩
    rcases lt_or_eq_of_le hge with hgt | heq
    · simpa only [mem_preimage, mem_Ioi] using hgt
    · exact False.elim (hx.2.2 ((hzero x).mp heq.symm))
  let q := (N.dD N.center).1
  have hpoint (t : ℝ) (ht : t ∈ Ioo (-L) L) :
      N.cO (q, t) ∈ U ∧ G (N.cO (q, t)) = t := by
    have htN : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [hNe]
      exact ht
    have hxN := N.acj
      (show (q, t) ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from ⟨mem_univ _, htN⟩)
    refine ⟨hNU hxN, ?_⟩
    rw [aWl _ hxN, N.aon (q, t) htN]
  let m := N.cO (q, -L / 2)
  let p := N.cO (q, L / 2)
  obtain ⟨hmU, hmG⟩ := hpoint (-L / 2)
    ⟨by linarith only [hL], by linarith only [hL]⟩
  obtain ⟨hpU, hpG⟩ := hpoint (L / 2)
    ⟨by linarith only [hL], by linarith only [hL]⟩
  have hpA : p ∈ A := by
    refine ⟨hpU, ?_⟩
    simpa only [mem_preimage, mem_Ioi] using (show 0 < G p by
      rw [hpG]
      linarith only [hL])
  have hpD : p ∈ D := hAD hpA
  have hmD : m ∈ D := by
    refine ⟨i6L hmU, ?_⟩
    intro hmS
    have hz := (hzero m).mpr hmS
    rw [hmG] at hz
    linarith only [hL, hz]
  have adiy : m ∉ A := by
    intro hmA
    have hh : 0 < G m := by
      simpa only [mem_preimage, mem_Ioi] using hmA.2
    rw [hmG] at hh
    linarith only [hL, hh]
  change D.Nonempty ∧ ¬ IsConnected D
  refine ⟨⟨p, hpD⟩, ?_⟩
  intro hD
  exact adiy (hD.isPreconnected.subset_of_closure_inter_subset
    hAopen ⟨p, hpD, hpA⟩ nqP hmD)
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem ae2.adav
    {M : Type u} [Qb M]
    [Qd (Qf ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    {U : Set M} (T : ae2 U) (H : M → ℝ) {c t : ℝ}
    (hct : c < t) (hH : Qj H U)
    (jG : ∀ x ∈ U, c < H x)
    (bt7 : ∀ d ∈ Set.Ioo c t, ∃ x ∈ U, H x < d)
    (oW : Qe (U ∩ H ⁻¹' ({t} : Set ℝ))) :
    ∃ side : Bool, ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      T.tail side a ⊆ U ∩ H ⁻¹' Set.Iio t := by
  let : Qn aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let h : M → ℝ := fun x => (T.inverse x).2
  have hcont : Qj h U := T.yF.continuousOn.snd
  have hmap {z : e8} (hz : z ∈ univ ×ˢ Ioo (0 : ℝ) 1) :
      T.coordinate z ∈ U := by
    have hm := (T.homeomorph (z.1, ⟨z.2, hz.2⟩)).property
    rwa [T.aLn] at hm
  have htail (side : Bool) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (x : M) :
      x ∈ T.tail side r ↔ x ∈ U ∧ (if side then r < h x else h x < r) := by
    cases side
    · simp only [ae2.tail, Bool.false_eq_true, if_false]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzs : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
          ⟨mem_univ _, hz.2.1, hz.2.2.trans hr.2⟩
        refine ⟨hmap hzs, ?_⟩
        change (T.inverse (T.coordinate z)).2 < r
        rw [T.tA hzs]
        exact hz.2.2
      · rintro ⟨hx, hxr⟩
        exact ⟨T.inverse x, ⟨mem_univ _, (T.auh x hx).2.1, hxr⟩,
          T.z7 hx⟩
    · simp only [ae2.tail, if_true]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzs : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
          ⟨mem_univ _, hr.1.trans hz.2.1, hz.2.2⟩
        refine ⟨hmap hzs, ?_⟩
        change r < (T.inverse (T.coordinate z)).2
        rw [T.tA hzs]
        exact hz.2.1
      · rintro ⟨hx, hrx⟩
        exact ⟨T.inverse x, ⟨mem_univ _, hrx, (T.auh x hx).2.2⟩,
          T.z7 hx⟩
  have i5f {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p < q) :
      IsConnected (T.coordinate '' (univ ×ˢ Ioo p q)) := by
    apply (isConnected_univ.prod (isConnected_Ioo hpq)).image
    exact T.av5.continuousOn.mono
      (fun _ hz => ⟨mem_univ _, hp.trans_lt hz.2.1, hz.2.2.trans_le hq⟩)
  have nm0 (side : Bool) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
      IsConnected (T.tail side r) := by
    cases side
    · exact i5f le_rfl hr.2.le hr.1
    · exact i5f hr.1.le le_rfl hr.2
  have rP5 : Qj h (U ∩ H ⁻¹' ({t} : Set ℝ)) :=
    hcont.mono inter_subset_left
  obtain ⟨l, hl, adaw⟩ := oW.exists_forall_le' rP5
    (a := (0 : ℝ)) (fun x hx => (T.auh x hx.1).2.1)
  obtain ⟨v, hv, adax⟩ := oW.exists_forall_le' rP5.neg
    (a := (-1 : ℝ)) (fun x hx => by
      have hx1 := (T.auh x hx.1).2.2
      change -1 < -h x
      dsimp only [h]
      linarith)
  obtain ⟨a, ha, i5g⟩ :=
    exists_between (lt_min hl (by norm_num : (0 : ℝ) < 1 / 3))
  have hal : a < l := i5g.trans_le (min_le_left _ _)
  have ac62 : a < (1 / 3 : ℝ) := i5g.trans_le (min_le_right _ _)
  have hv1 : -v < (1 : ℝ) := by linarith
  obtain ⟨b, f0c, hb⟩ :=
    exists_between (max_lt hv1 (by norm_num : (2 / 3 : ℝ) < 1))
  have hvb : -v < b := (le_max_left _ _).trans_lt f0c
  have ac63 : (2 / 3 : ℝ) < b := (le_max_right _ _).trans_lt f0c
  have hab : a < b := by linarith
  have ha01 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have rP6 (y : M) (hy : y ∈ U ∩ H ⁻¹' ({t} : Set ℝ)) :
      a < h y ∧ h y < b := by
    refine ⟨hal.trans_le (adaw y hy), ?_⟩
    have iyy : v ≤ -(h y) := adax y hy
    have jVc : h y ≤ -v := by linarith
    exact jVc.trans_lt hvb
  let K := T.coordinate '' (univ ×ˢ Icc a b)
  have hdom : (univ : Set aZ) ×ˢ Icc a b ⊆
      univ ×ˢ Ioo (0 : ℝ) 1 :=
    fun _ hz => ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
  have hK : Qe K :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      (T.av5.continuousOn.mono hdom)
  have hKU : K ⊆ U := by
    rintro y ⟨z, hz, rfl⟩
    exact hmap (hdom hz)
  obtain ⟨d0, hd0, hd0K⟩ := hK.exists_forall_le' (hH.mono hKU)
    (a := c) (fun y hy => jG y (hKU hy))
  obtain ⟨d, hcd, hd⟩ := exists_between (lt_min hd0 hct)
  have hdt : d < t := hd.trans_le (min_le_right _ _)
  have dzM : d < d0 := hd.trans_le (min_le_left _ _)
  obtain ⟨x, hxU, hxd⟩ := bt7 d ⟨hcd, hdt⟩
  have hxt : H x < t := hxd.trans hdt
  have hxK : x ∉ K := by
    intro hx
    exact (not_lt_of_ge (hd0K x hx)) (hxd.trans dzM)
  have ax8 (side : Bool) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
      (bL9 : x ∈ T.tail side r)
      (hne : ∀ y ∈ T.tail side r, H y ≠ t) :
      ∃ side : Bool, ∃ a ∈ Ioo (0 : ℝ) 1,
        T.tail side a ⊆ U ∩ H ⁻¹' Iio t := by
    have eDX : T.tail side r ⊆ U :=
      fun y hy => ((htail side hr y).mp hy).1
    refine ⟨side, r, hr, ?_⟩
    intro y hy
    refine ⟨eDX hy, ?_⟩
    exact (nm0 side hr).isPreconnected.gt_of_ne
      (hH.mono eDX) hne ⟨x, bL9, hxt⟩ hy
  by_cases hxa : h x < a
  · apply ax8 false ha01 ((htail false ha01 x).mpr ⟨hxU, hxa⟩)
    intro y hy hyt
    obtain ⟨hyU, hya⟩ := (htail false ha01 y).mp hy
    have hay := (rP6 y ⟨hyU, hyt⟩).1
    exact lt_asymm hay hya
  · have hbx : b < h x := by
      by_contra hnot
      apply hxK
      exact ⟨T.inverse x,
        ⟨mem_univ _, le_of_not_gt hxa, le_of_not_gt hnot⟩,
        T.z7 hxU⟩
    apply ax8 true hb01 ((htail true hb01 x).mpr ⟨hxU, hbx⟩)
    intro y hy hyt
    obtain ⟨hyU, hby⟩ := (htail true hb01 y).mp hy
    have hyb := (rP6 y ⟨hyU, hyt⟩).2
    exact lt_asymm hby hyb
variable {M : Type u} [Qb M]
  [Qd (Qf ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qh M] [Qk M] [T3Space M]
  {g : RiemannianMetric 3 M}
open Classical in
theorem nJ.rPS (C : nJ g) :
    let L := C.epsilon⁻¹
    let H : M → ℝ := fun x =>
      if x ∈ C.j9.carrier then (C.j9.dD x).2
      else if x ∈ C.carrier then -L else L
    Continuous H := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let N := C.j9
  let L := C.epsilon⁻¹
  let H : M → ℝ := fun x => if x ∈ N.carrier then (N.dD x).2
    else if x ∈ C.carrier then -L else L
  change Continuous H
  have hL : 0 < L := inv_pos.mpr C.epsilon_pos
  have jU {x : M} (hx : x ∈ N.carrier) : (N.dD x).2 ∈ Ioo (-L) L := by
    simpa only [N, L, C.afa] using (N.aa3 x hx).2
  have hins {x : M} (hx : x ∈ N.carrier) : H x = (N.dD x).2 := by
    simp only [H, if_pos hx]
  have lP {x : M} (hxN : x ∉ N.carrier) (hxC : x ∈ C.carrier) : H x = -L := by
    simp only [H, if_neg hxN, if_pos hxC]
  have hout {x : M} (hxC : x ∉ C.carrier) : H x = L := by
    have hxN : x ∉ N.carrier := fun hx => hxC (C.aoh hx)
    simp only [H, if_neg hxN, if_neg hxC]
  have g0W (x : M) : x ∈ C.vQ ↔ x ∈ C.carrier ∧ x ∉ N.carrier := by
    rw [C.al8]
    rfl
  have hbounds (x : M) : H x ∈ Icc (-L) L := by
    by_cases hxN : x ∈ N.carrier
    · rw [hins hxN]
      exact Ioo_subset_Icc_self (jU hxN)
    · by_cases hxC : x ∈ C.carrier
      · rw [lP hxN hxC]
        exact ⟨le_rfl, by linarith⟩
      · rw [hout hxC]
        exact ⟨by linarith, le_rfl⟩
  have adaz {r : ℝ} (hr : r ∈ Ioo (-L) L) :
      H ⁻¹' Iio r = C.vQ ∪ N.region (-L) r := by
    ext x
    change H x < r ↔ x ∈ C.vQ ∪ N.region (-L) r
    by_cases hxN : x ∈ N.carrier
    · rw [hins hxN]
      constructor
      · intro hx
        exact Or.inr ⟨hxN, (jU hxN).1, hx⟩
      · rintro (hx | hx)
        · exact False.elim (((g0W x).mp hx).2 hxN)
        · exact hx.2.2
    · by_cases hxC : x ∈ C.carrier
      · rw [lP hxN hxC]
        exact ⟨fun _ => Or.inl ((g0W x).mpr ⟨hxC, hxN⟩), fun _ => hr.1⟩
      · rw [hout hxC]
        constructor
        · intro hx
          exact False.elim ((not_lt_of_ge hr.2.le) hx)
        · rintro (hx | hx)
          · exact False.elim (hxC ((g0W x).mp hx).1)
          · exact False.elim (hxN hx.1)
  have adaA {r : ℝ} (hr : r ∈ Ioo (-L) L) :
      H ⁻¹' Ioi r = (C.carrier \ N.region r L)ᶜ := by
    ext x
    change r < H x ↔ ¬ (x ∈ C.carrier ∧ x ∉ N.region r L)
    by_cases hxN : x ∈ N.carrier
    · rw [hins hxN]
      constructor
      · intro hx hK
        exact hK.2 ⟨hxN, hx, (jU hxN).2⟩
      · intro hx
        by_contra hnot
        exact hx ⟨C.aoh hxN, fun hrx => hnot hrx.2.1⟩
    · by_cases hxC : x ∈ C.carrier
      · rw [lP hxN hxC]
        constructor
        · intro hx
          exact False.elim ((not_lt_of_ge hr.1.le) hx)
        · intro hx
          exact False.elim (hx ⟨hxC, fun hrx => hxN hrx.1⟩)
      · rw [hout hxC]
        exact ⟨fun _ hx => hxC hx.1, fun _ => hr.2⟩
  have acR : H ⁻¹' Ioi (-L) = C.vQᶜ := by
    ext x
    change -L < H x ↔ x ∉ C.vQ
    by_cases hxN : x ∈ N.carrier
    · rw [hins hxN]
      exact ⟨fun _ hx => ((g0W x).mp hx).2 hxN, fun _ => (jU hxN).1⟩
    · by_cases hxC : x ∈ C.carrier
      · rw [lP hxN hxC]
        exact ⟨fun hx => False.elim (lt_irrefl _ hx),
          fun hx => False.elim (hx ((g0W x).mpr ⟨hxC, hxN⟩))⟩
      · rw [hout hxC]
        exact ⟨fun _ hx => hxC ((g0W x).mp hx).1, fun _ => by linarith⟩
  have htop : H ⁻¹' Iio L = C.carrier := by
    ext x
    change H x < L ↔ x ∈ C.carrier
    by_cases hxN : x ∈ N.carrier
    · rw [hins hxN]
      exact ⟨fun _ => C.aoh hxN, fun _ => (jU hxN).2⟩
    · by_cases hxC : x ∈ C.carrier
      · rw [lP hxN hxC]
        exact ⟨fun _ => hxC, fun _ => by linarith⟩
      · rw [hout hxC]
        exact ⟨fun hx => False.elim (lt_irrefl _ hx), fun hx => False.elim (hxC hx)⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_order.mpr
  constructor
  · intro r hr
    by_cases hlo : r < -L
    · exact Filter.Eventually.of_forall fun y => hlo.trans_le (hbounds y).1
    · have hrL : r < L := hr.trans_le (hbounds x).2
      have hge : -L ≤ r := le_of_not_gt hlo
      have hopen : IsOpen (H ⁻¹' Ioi r) := by
        rcases eq_or_lt_of_le hge with heq | hlt
        · rw [← heq, acR]
          exact C.aCB.isClosed.isOpen_compl
        · rw [adaA ⟨hlt, hrL⟩]
          exact (C.cFu ⟨hlt, hrL⟩).isClosed.isOpen_compl
      exact hopen.mem_nhds hr
  · intro r hr
    by_cases hhi : L < r
    · exact Filter.Eventually.of_forall fun y => (hbounds y).2.trans_lt hhi
    · have hLr : -L < r := (hbounds x).1.trans_lt hr
      have hle : r ≤ L := le_of_not_gt hhi
      have hopen : IsOpen (H ⁻¹' Iio r) := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, htop]
          exact C.rO
        · rw [adaz ⟨hLr, hlt⟩]
          exact (C.bNQ ⟨hLr, hlt⟩).2.1
      exact hopen.mem_nhds hr
theorem nJ.ac7r
    (C : nJ g) {X : Set M} (T : auu g X)
    (hinter : C.carrier ∩ T.carrier = C.j9.carrier) :
    ∃ side : Bool, Nonempty (baL C T side) := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let N := C.j9
  let L := C.epsilon⁻¹
  let H : M → ℝ := fun x => if x ∈ N.carrier then (N.dD x).2
    else if x ∈ C.carrier then -L else L
  have hL : 0 < L := inv_pos.mpr C.epsilon_pos
  have hN : N.epsilon = C.epsilon := C.afa
  have hH : Continuous H := C.rPS
  have hNU : N.carrier ⊆ T.carrier := by
    intro x hx
    have c9Z : x ∈ C.carrier ∩ T.carrier := by
      rw [hinter]
      exact hx
    exact c9Z.2
  have hins {x : M} (hx : x ∈ N.carrier) : H x = (N.dD x).2 := by
    simp only [H, if_pos hx]
  have hout {x : M} (hxC : x ∉ C.carrier) : H x = L := by
    have hxN : x ∉ N.carrier := fun hx => hxC (C.aoh hx)
    simp only [H, if_neg hxN, if_neg hxC]
  have jG : ∀ x ∈ T.carrier, -L < H x := by
    intro x hxU
    by_cases hxN : x ∈ N.carrier
    · rw [hins hxN]
      simpa only [hN] using (N.aa3 x hxN).2.1
    · have hxC : x ∉ C.carrier := by
        intro hx
        apply hxN
        have hh : x ∈ C.carrier ∩ T.carrier := ⟨hx, hxU⟩
        rwa [hinter] at hh
      rw [hout hxC]
      linarith
  have bt7 : ∀ d ∈ Ioo (-L) 0, ∃ x ∈ T.carrier, H x < d := by
    intro d hd
    obtain ⟨s, dL9, hsd⟩ := exists_between hd.1
    let q := (N.dD N.center).1
    have hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [hN]
      exact ⟨dL9, (hsd.trans hd.2).trans hL⟩
    have hxN := N.acj (show (q, s) ∈ N.acG from ⟨mem_univ _, hs⟩)
    refine ⟨N.cO (q, s), hNU hxN, ?_⟩
    rw [hins hxN, N.aon (q, s) hs]
    exact hsd
  have oW : Qe (T.carrier ∩ H ⁻¹' ({0} : Set ℝ)) := by
    have heq : T.carrier ∩ H ⁻¹' ({0} : Set ℝ) = N.lK := by
      ext x
      constructor
      · rintro ⟨hxU, hxH⟩
        have hzero : H x = 0 := hxH
        have hxN : x ∈ N.carrier := by
          by_contra hx
          by_cases hxC : x ∈ C.carrier
          · have hh : x ∈ C.carrier ∩ T.carrier := ⟨hxC, hxU⟩
            rw [hinter] at hh
            exact hx hh
          · rw [hout hxC] at hzero
            exact hL.ne' hzero
        apply (N.aDr x).mpr
        exact ⟨hxN, by rw [← hins hxN]; exact hzero⟩
      · intro hx
        have hc := (N.aDr x).mp hx
        refine ⟨hNU hc.1, ?_⟩
        change H x = 0
        rw [hins hc.1]
        exact hc.2
    rw [heq]
    exact N.ctY
  obtain ⟨side, a, ha, htail⟩ :=
    T.cylinder.adav H (neg_lt_zero.mpr hL)
      hH.continuousOn jG bt7 oW
  refine ⟨side, ⟨{
    b1q := by rw [hinter]; exact N.adaB
    iG_tail := ⟨a, ha, ?_⟩
    cl8 := ⟨L / 2, ⟨half_pos hL, by linarith⟩, fun _ hx => hNU hx.1⟩
  }⟩⟩
  intro x hx
  have hh : H x < 0 := (htail hx).2
  by_contra hxC
  rw [hout hxC] at hh
  exact (not_lt_of_ge hL.le) hh
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qf ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qh M] [Qk M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem nJ.adai
    (C : nJ g) {t : ℝ}
    (ht : t ∈ Set.Ioo (-C.epsilon⁻¹) C.epsilon⁻¹)
    {Y : Set M} (hY : IsPreconnected Y)
    (kO : Disjoint Y
      (C.j9.cO '' (Set.univ ×ˢ ({t} : Set ℝ))))
    (hout : (Y \ C.carrier).Nonempty) :
    C.carrier ∩ Y ⊆ C.j9.region t C.epsilon⁻¹ := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let K := C.carrier \ C.j9.region t C.epsilon⁻¹
  have hK : IsClosed K := (C.cFu ht).isClosed
  have cW : frontier K =
      C.j9.cO '' (univ ×ˢ ({t} : Set ℝ)) :=
    (C.bNQ ht).2.2.2.2.2.1
  have hcover : Y ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hxi : x ∈ interior K
    · exact Or.inl hxi
    · refine Or.inr fun hxK => ?_
      apply disjoint_left.mp kO hx
      rw [← cW]
      exact ⟨subset_closure hxK, hxi⟩
  have abY : Y ⊆ Kᶜ := by
    rcases hY.subset_or_subset isOpen_interior hK.isOpen_compl
        (disjoint_left.mpr (fun _ hx hy => hy (interior_subset hx))) hcover with h | h
    · obtain ⟨x, hxY, hxC⟩ := hout
      exact False.elim (hxC (interior_subset (h hxY)).1)
    · exact h
  intro x hx
  by_contra hnot
  exact abY hx.2 ⟨hx.1, hnot⟩
theorem nJ.i5i
    (C : nJ g) (D : aaz g C.epsilon)
    {a : ℤ} (ha : a ∈ D.shape.active)
    (fO : ∀ i ∈ D.shape.active, a ≤ i)
    (hstart : D.b9 a = C.j9)
    (hout : ∀ i ∈ D.shape.active, a < i →
      (D.b9 i).center ∉ C.carrier) :
    C.carrier ∩ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) =
      C.j9.carrier := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  have hL : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  apply Subset.antisymm
  · rintro x ⟨hxC, hxU⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU
    by_cases hia : i = a
    · simpa only [hia, hstart] using hxi
    · have hai : a < i := lt_of_le_of_ne (fO i hi) (Ne.symm hia)
      obtain ⟨s, hs, hdisj⟩ := D.bcp a ha i hi hai
      rw [hstart] at hdisj
      let t := (-C.epsilon⁻¹ + s) / 2
      have ht : t ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ := by
        dsimp only [t]
        constructor <;> linarith [hs.1, hs.2]
      have hts : t < s := by dsimp only [t]; linarith [hs.1]
      have htN : t ∈ Ioo (-C.j9.epsilon⁻¹) C.j9.epsilon⁻¹ := by
        rw [C.afa]
        exact ht
      have sO : C.j9.cO '' (univ ×ˢ ({t} : Set ℝ)) ⊆
          C.j9.region (-C.epsilon⁻¹) s := by
        rintro y ⟨⟨q, r⟩, ⟨_, hr⟩, rfl⟩
        have hrt : r = t := hr
        subst r
        refine ⟨C.j9.acj ⟨mem_univ _, htN⟩, ?_⟩
        rw [C.j9.aon (q, t) htN]
        exact ⟨ht.1, hts⟩
      have avZ := C.adai ht
        (D.b9 i).aNT.isPreconnected (hdisj.mono_right sO)
        ⟨(D.b9 i).center,
          (D.b9 i).abQ (D.b9 i).aay,
          hout i hi hai⟩
      exact (avZ ⟨hxC, hxi⟩).1
  · intro x hx
    refine ⟨C.aoh hx, mem_iUnion₂.mpr ⟨a, ha, ?_⟩⟩
    simpa only [hstart] using hx
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.kwn
    {M : Type u} [Qb M]
    [Qd (Qf ℝ (Fin 3)) M]
    [Qg (𝓡 3) ∞ M] [Qh M] [Qk M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : nJ g) : C.j9.IsSeparating := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let N := C.j9
  let L := C.epsilon⁻¹
  let K := C.carrier \ N.region 0 L
  let B := connectedComponent N.center \ N.lK
  have hN : N.epsilon = C.epsilon := C.afa
  have hL : 0 < L := inv_pos.mpr C.epsilon_pos
  have h0 : (0 : ℝ) ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ :=
    ⟨neg_lt_zero.mpr hL, hL⟩
  have hK : IsClosed K := (C.cFu h0).isClosed
  have cW : frontier K = N.lK := by
    rw [N.amF]
    exact (C.bNQ h0).2.2.2.2.2.1
  refine ⟨N.lnt, ?_⟩
  intro hcon
  have hcover : B ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hxK : x ∈ K
    · apply Or.inl
      by_contra hxi
      have hxf : x ∈ frontier K := by
        rw [hK.frontier_eq]
        exact ⟨hxK, hxi⟩
      exact hx.2 (cW ▸ hxf)
    · exact Or.inr hxK
  have hdisj : Disjoint (interior K) Kᶜ := by
    apply disjoint_left.mpr
    intro x hx hxK
    exact hxK (interior_subset hx)
  have hsplit := hcon.isPreconnected.subset_or_subset
    isOpen_interior hK.isOpen_compl hdisj hcover
  let q := (N.dD N.center).1
  have hpoint (s : ℝ) (hs : s ∈ Ioo (-L) L) (hs0 : s ≠ 0) :
      N.cO (q, s) ∈ B := by
    have hsN : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      simpa only [hN] using hs
    refine ⟨N.a86
      (N.acj ⟨mem_univ _, hsN⟩), ?_⟩
    intro hx
    have hzero := ((N.aDr _).mp hx).2
    rw [N.aon (q, s) hsN] at hzero
    exact hs0 hzero
  have hm : -L / 2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    rw [hN]
    change -L / 2 ∈ Ioo (-L) L
    constructor <;> linarith
  have hp : L / 2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    rw [hN]
    change L / 2 ∈ Ioo (-L) L
    constructor <;> linarith
  have hmB : N.cO (q, -L / 2) ∈ B :=
    hpoint _ (by constructor <;> linarith) (by linarith)
  have hpB : N.cO (q, L / 2) ∈ B :=
    hpoint _ (by constructor <;> linarith) (by linarith)
  have hmK : N.cO (q, -L / 2) ∈ K := by
    refine ⟨C.aoh (N.acj ⟨mem_univ _, hm⟩), ?_⟩
    intro hx
    have hsign := hx.2.1
    rw [N.aon (q, -L / 2) hm] at hsign
    dsimp at hsign
    linarith
  have ecU : N.cO (q, L / 2) ∈ N.region 0 L := by
    refine ⟨N.acj ⟨mem_univ _, hp⟩, ?_, ?_⟩ <;>
      rw [N.aon (q, L / 2) hp] <;> dsimp <;> linarith
  rcases hsplit with hin | hout
  · exact (interior_subset (hin hpB)).2 ecU
  · exact hout hmB hmK
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qf ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qh M] [Qk M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem d9.ac9F
    (N : d9 g) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qm 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (o7 : MapsTo γ (Icc a b) N.carrier) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) *
      |(N.dD (γ b)).2 - (N.dD (γ a)).2|) ≤
      g.pathELength γ a b := by
  let k := N.scale * Real.sqrt (1 - N.epsilon)
  let F : ℝ → ℝ := fun t => k * (N.dD (γ t)).2
  have hk : 0 ≤ k := mul_nonneg N.iO.le (Real.sqrt_nonneg _)
  have hi := (N.afX.of_le
    (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).comp hγ o7
  have ju : Qm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (fun t => (N.dD (γ t)).2) (Icc a b) :=
    fun t ht => (hi t ht).snd
  have hF : ContDiffOn ℝ 1 F (Icc a b) :=
    contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp ju)
  have hleft : ‖F b - F a‖ₑ = ENNReal.ofReal
      (k * |(N.dD (γ b)).2 - (N.dD (γ a)).2|) := by
    rw [Real.enorm_eq_ofReal_abs]
    dsimp only [F]
    rw [← mul_sub, abs_mul, abs_of_nonneg hk]
  change ENNReal.ofReal
    (k * |(N.dD (γ b)).2 - (N.dD (γ a)).2|) ≤ _
  rw [← hleft, g.aUb]
  apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hF hab).trans
  apply lintegral_mono_ae
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have o9 := (N.afX.contMDiffAt
    (N.rO.mem_nhds (o7 ht'))).snd.mdifferentiableAt (by simp)
  have hinner := (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  have hd : HasDerivAt (fun s => (N.dD (γ s)).2)
      (mvfderiv (𝓡 3) (fun x => (N.dD x).2) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)) t := by
    set_option backward.isDefEq.respectTransparency false in
      exact (o9.hasMFDerivAt.comp t hinner.hasMFDerivAt).hasFDerivAt.hasDerivAt
  rw [(hd.const_mul k).deriv, Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hk]
  exact ENNReal.ofReal_le_ofReal (N.es4 (o7 ht') _)
theorem nJ.ac9G
    (C : nJ g) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qm 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hstart : γ a ∈ C.vQ) (hout : γ b ∉ C.carrier) :
    ENNReal.ofReal (2 * C.epsilon⁻¹ * C.j9.scale *
      Real.sqrt (1 - C.epsilon)) ≤ g.pathELength γ a b := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let N := C.j9
  let L := C.epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr C.epsilon_pos
  have hN : N.epsilon = C.epsilon := C.afa
  have hKU : C.vQ ⊆ C.carrier := by
    rw [C.al8]
    exact sdiff_subset
  have hKN : Disjoint C.vQ N.carrier := by
    apply disjoint_left.mpr
    intro x hx hxN
    rw [C.al8] at hx
    exact hx.2 hxN
  have sO (t : ℝ) (ht : t ∈ Ioo (-L) L) {x : M}
      (hx : x ∈ N.cO '' (univ ×ˢ ({t} : Set ℝ))) :
      x ∈ N.carrier ∧ (N.dD x).2 = t := by
    rcases hx with ⟨z, hz, rfl⟩
    have hzt : z.2 = t := mem_singleton_iff.mp hz.2
    have hzN : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [hN, hzt]
      exact ht
    refine ⟨N.acj ⟨mem_univ _, hzN⟩, ?_⟩
    rw [N.aon z hzN]
    exact hzt
  have oT (r : ℝ) (hr : r ∈ Ioo 0 L) :
      ENNReal.ofReal (2 * r * N.scale * Real.sqrt (1 - C.epsilon)) ≤
        g.pathELength γ a b := by
    have hrp : r ∈ Ioo (-L) L := ⟨by linarith [hr.1], hr.2⟩
    have hrm : -r ∈ Ioo (-L) L := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    let Kp := C.carrier \ N.region r L
    let Up := C.vQ ∪ N.region (-L) r
    let Sp := N.cO '' (univ ×ˢ ({r} : Set ℝ))
    let Km := C.carrier \ N.region (-r) L
    let Sm := N.cO '' (univ ×ˢ ({-r} : Set ℝ))
    have htop := C.bNQ hrp
    change Kp ⊆ C.carrier ∧ IsOpen Up ∧ closure Up = Kp ∧ interior Kp = Up ∧
      frontier Up = Sp ∧ frontier Kp = Sp ∧ _ at htop
    obtain ⟨rPJ, hUp, ac9H, ac9I, _, ac9J, _⟩ := htop
    have ac9K : frontier Km = Sm :=
      (C.bNQ hrm).2.2.2.2.2.1
    have ac9L : IsClosed Kp := (C.cFu hrp).isClosed
    have ac9M : IsClosed Km := (C.cFu hrm).isClosed
    have gsO : Up ⊆ Kp := by
      rw [← ac9H]
      exact subset_closure
    have ac9N : γ a ∈ Up := Or.inl hstart
    have ac9O : γ a ∈ Km :=
      ⟨hKU hstart, fun hx => disjoint_left.mp hKN hstart hx.1⟩
    let S := Icc a b ∩ γ ⁻¹' Upᶜ
    have aNE : IsClosed S :=
      hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hUp.isClosed_compl
    have hSne : S.Nonempty :=
      ⟨b, ⟨⟨hab, le_rfl⟩, fun hbU => hout (rPJ (gsO hbU))⟩⟩
    have bqa : BddBelow S := ⟨a, fun _ ht => ht.1.1⟩
    let β := sInf S
    have hβS : β ∈ S := aNE.csInf_mem hSne bqa
    have haβ : a < β := lt_of_le_of_ne hβS.1.1 (by
      intro heq
      exact hβS.2 (heq ▸ ac9N))
    have aeP : MapsTo γ (Ico a β) Up := by
      intro t ht
      by_contra hnot
      have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hβS.1.2⟩, hnot⟩
      exact (not_le_of_gt ht.2) (csInf_le bqa htS)
    have hβKp : γ β ∈ Kp := by
      have hpre : IsClosed (Icc a b ∩ γ ⁻¹' Kp) :=
        hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc ac9L
      have hsub : Ico a β ⊆ Icc a b ∩ γ ⁻¹' Kp :=
        fun t ht => ⟨⟨ht.1, ht.2.le.trans hβS.1.2⟩, gsO (aeP ht)⟩
      have hmem : β ∈ Icc a b ∩ γ ⁻¹' Kp := by
        apply hpre.closure_subset_iff.mpr hsub
        rw [closure_Ico (ne_of_lt haβ)]
        exact ⟨haβ.le, le_rfl⟩
      exact hmem.2
    have fQA : γ β ∈ Sp := by
      rw [← ac9J]
      refine ⟨subset_closure hβKp, ?_⟩
      rw [ac9I]
      exact hβS.2
    have c1r := sO r hrp fQA
    have hβKm : γ β ∉ Km := by
      intro hx
      apply hx.2
      refine ⟨c1r.1, ?_, ?_⟩ <;> rw [c1r.2] <;> linarith [hr.1, hr.2]
    let A := Icc a β ∩ γ ⁻¹' Km
    have hγβ : Qj γ (Icc a β) :=
      hγ.continuousOn.mono (Icc_subset_Icc le_rfl hβS.1.2)
    have cy4 : IsClosed A :=
      hγβ.preimage_isClosed_of_isClosed isClosed_Icc ac9M
    have bz7 : A.Nonempty := ⟨a, ⟨⟨le_rfl, haβ.le⟩, ac9O⟩⟩
    have hL9 : BddAbove A := ⟨β, fun _ ht => ht.1.2⟩
    let α := sSup A
    have hαA : α ∈ A := cy4.csSup_mem bz7 hL9
    have hαβ : α < β := lt_of_le_of_ne hαA.1.2 (by
      intro heq
      exact hβKm (heq ▸ hαA.2))
    have aw7 : MapsTo γ (Ioc α β) Kmᶜ := by
      intro t ht hmem
      have htA : t ∈ A := ⟨⟨hαA.1.1.trans ht.1.le, ht.2⟩, hmem⟩
      exact (not_le_of_gt ht.1) (le_csSup hL9 htA)
    have ac9R : γ α ∈ frontier Km := by
      refine ⟨subset_closure hαA.2, ?_⟩
      have hpre : IsClosed (Icc a β ∩ γ ⁻¹' (interior Km)ᶜ) :=
        hγβ.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl
      have hsub : Ioc α β ⊆ Icc a β ∩ γ ⁻¹' (interior Km)ᶜ := by
        intro t ht
        exact ⟨⟨hαA.1.1.trans ht.1.le, ht.2⟩,
          fun hi => aw7 ht (interior_subset hi)⟩
      have hmem : α ∈ Icc a β ∩ γ ⁻¹' (interior Km)ᶜ := by
        apply hpre.closure_subset_iff.mpr hsub
        rw [closure_Ioc (ne_of_lt hαβ)]
        exact ⟨le_rfl, hαβ.le⟩
      exact hmem.2
    have rPK := sO (-r) hrm (ac9K ▸ ac9R)
    have o7 : MapsTo γ (Icc α β) N.carrier := by
      intro t ht
      by_cases htα : t = α
      · simpa only [htα] using rPK.1
      by_cases htβ : t = β
      · simpa only [htβ] using c1r.1
      have hαt : α < t := lt_of_le_of_ne ht.1 (Ne.symm htα)
      have htβ' : t < β := lt_of_le_of_ne ht.2 htβ
      have htU := rPJ (gsO (aeP ⟨hαA.1.1.trans ht.1, htβ'⟩))
      by_contra htN
      exact aw7 ⟨hαt, ht.2⟩ ⟨htU, fun h => htN h.1⟩
    have hbound := N.ac9F hαβ.le
      (hγ.mono (Icc_subset_Icc hαA.1.1 hβS.1.2)) o7
    rw [c1r.2, rPK.2, hN] at hbound
    have heq : N.scale * Real.sqrt (1 - C.epsilon) * |r - -r| =
        2 * r * N.scale * Real.sqrt (1 - C.epsilon) := by
      rw [abs_of_pos (by linarith [hr.1] : 0 < r - -r)]
      ring
    rw [heq] at hbound
    exact hbound.trans (Manifold.pathELength_mono hαA.1.1 hβS.1.2)
  have hclosed : IsClosed {r : ℝ |
      ENNReal.ofReal (2 * r * N.scale * Real.sqrt (1 - C.epsilon)) ≤
        g.pathELength γ a b} :=
    isClosed_le (ENNReal.continuous_ofReal.comp (by fun_prop)) continuous_const
  have hLmem : L ∈ closure (Ioo (0 : ℝ) L) := by
    rw [closure_Ioo (ne_of_lt hL)]
    exact ⟨hL.le, le_rfl⟩
  exact closure_minimal oT hclosed hLmem
theorem nJ.rPL
    (C : nJ g) {D : Set M} {x : M} (hx : x ∈ interior D)
    (hD : closure D ⊆ C.vQ) :
    (⨅ y ∈ Dᶜ, g.edist x y) +
      ENNReal.ofReal (2 * C.epsilon⁻¹ * C.j9.scale *
        Real.sqrt (1 - C.epsilon)) ≤ C.bBD x := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Bundle.RiemannianBundle (Ql (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qf ℝ (Fin 3))
      (Ql (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  have hKU : C.vQ ⊆ C.carrier := by
    rw [C.al8]
    exact sdiff_subset
  change Metric.infEDist x Dᶜ + ENNReal.ofReal
    (2 * C.epsilon⁻¹ * C.j9.scale * Real.sqrt (1 - C.epsilon)) ≤
      Metric.infEDist x C.carrierᶜ
  apply Metric.le_infEDist.mpr
  intro y hy
  by_contra hnot
  have hlt : g.edist x y < Metric.infEDist x Dᶜ + ENNReal.ofReal
      (2 * C.epsilon⁻¹ * C.j9.scale * Real.sqrt (1 - C.epsilon)) :=
    lt_of_not_ge hnot
  obtain ⟨γ, h0, h1, hγ, uj⟩ := Manifold.exists_lt_of_riemannianEDist_lt hlt
  have hstart : γ 0 ∈ interior D := by simpa only [h0] using hx
  have hout : γ 1 ∉ closure D := by
    intro hz
    exact hy (h1 ▸ hKU (hD hz))
  let S := Icc (0 : ℝ) 1 ∩ γ ⁻¹' (interior D)ᶜ
  have aNE : IsClosed S :=
    hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl
  have hSne : S.Nonempty :=
    ⟨1, ⟨⟨zero_le_one, le_rfl⟩, fun hz => hout (subset_closure (interior_subset hz))⟩⟩
  have bqa : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
  let σ := sInf S
  have hσS : σ ∈ S := aNE.csInf_mem hSne bqa
  have a6u : 0 < σ := lt_of_le_of_ne hσS.1.1 (by
    intro heq
    exact hσS.2 (heq ▸ hstart))
  have aeP : MapsTo γ (Ico 0 σ) (interior D) := by
    intro t ht
    by_contra hnot
    have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hσS.1.2⟩, hnot⟩
    exact (not_le_of_gt ht.2) (csInf_le bqa htS)
  have ac9T : γ σ ∈ closure D := by
    have hpre : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' closure D) :=
      hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
    have hsub : Ico 0 σ ⊆ Icc (0 : ℝ) 1 ∩ γ ⁻¹' closure D := by
      intro t ht
      exact ⟨⟨ht.1, ht.2.le.trans hσS.1.2⟩, subset_closure (interior_subset (aeP ht))⟩
    have hmem : σ ∈ Icc (0 : ℝ) 1 ∩ γ ⁻¹' closure D := by
      apply hpre.closure_subset_iff.mpr hsub
      rw [closure_Ico (ne_of_lt a6u)]
      exact ⟨a6u.le, le_rfl⟩
    exact hmem.2
  have ac9U : γ σ ∈ closure Dᶜ := by
    rw [closure_compl]
    exact hσS.2
  have hprefix : Metric.infEDist x Dᶜ ≤ g.pathELength γ 0 σ := by
    rw [← Metric.infEDist_closure]
    apply (Metric.infEDist_le_edist_of_mem ac9U).trans
    exact Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc le_rfl hσS.1.2)) h0 rfl a6u.le
  have dbs := C.ac9G hσS.1.2
    (hγ.mono (Icc_subset_Icc a6u.le le_rfl)) (hD ac9T) (fun hz => hy (h1 ▸ hz))
  have hsum := add_le_add hprefix dbs
  have hadd : g.pathELength γ 0 σ + g.pathELength γ σ 1 = g.pathELength γ 0 1 :=
    Manifold.pathELength_add a6u.le hσS.1.2
  rw [hadd] at hsum
  exact (not_le_of_gt uj) hsum
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.ac9l
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : nJ g) (R : d9 g)
    (hR : R = C.tZ ∨ R = C.tZ.reverse)
    (lP : R.carrier ∩ C.core = R.region (-C.epsilon⁻¹) 0)
    {t : ℝ} (ht : t ∈ Ioo (-C.epsilon⁻¹) 0) :
    let L := C.epsilon⁻¹
    let q := (R.dD R.center).1
    let S := range (fun v : aZ => R.cO (v, t))
    let a := R.cO (q, (t - L) / 2)
    let b := R.cO (q, t / 2)
    let A := connectedComponentIn Sᶜ a
    let B := connectedComponentIn Sᶜ b
    C.vQ \ R.region t L = closure A ∧
      IsCompact (closure A) ∧ closure A ⊆ C.core ∧
      a ∉ S ∧ b ∉ S ∧ A ≠ B ∧
      frontier A = S ∧ frontier B = S ∧
      R.region (-L) t ⊆ A ∧ R.region t L ⊆ B ∧
      A ∪ S ∪ B = connectedComponent R.center := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L := C.epsilon⁻¹
  let q := (R.dD R.center).1
  let S := range (fun v : aZ => R.cO (v, t))
  let a := R.cO (q, (t - L) / 2)
  let b := R.cO (q, t / 2)
  let A := connectedComponentIn Sᶜ a
  let B := connectedComponentIn Sᶜ b
  let K := C.vQ \ R.region t L
  change K = closure A ∧ IsCompact (closure A) ∧ closure A ⊆ C.core ∧
    a ∉ S ∧ b ∉ S ∧ A ≠ B ∧ frontier A = S ∧ frontier B = S ∧
    R.region (-L) t ⊆ A ∧ R.region t L ⊆ B ∧
    A ∪ S ∪ B = connectedComponent R.center
  change -L < t ∧ t < 0 at ht
  change R.carrier ∩ C.core = R.region (-L) 0 at lP
  have hL : 0 < L := inv_pos.mpr C.epsilon_pos
  have hepsilon : R.epsilon = C.epsilon := by
    rcases hR with rfl | rfl <;> exact C.aA0
  have aJ4 : R.carrier ⊆ C.carrier := by
    rcases hR with rfl | rfl <;> exact C.aEz
  have ddB : R.lK = C.aa4 := by
    rcases hR with rfl | rfl <;> exact C.ar5.symm
  have htR : t ∈ Ioo (-R.epsilon⁻¹) R.epsilon⁻¹ := by
    rw [hepsilon]
    exact ⟨ht.1, ht.2.trans hL⟩
  have exj : IsOpen C.core := by
    rw [C.ar6]
    exact isOpen_interior
  have cg1 : C.core ⊆ C.vQ := by
    rw [C.ar6]
    exact interior_subset
  have hKcompact : IsCompact K :=
    C.aCB.diff (R.a5F t L)
  have aB9 : IsClosed K := hKcompact.isClosed
  have ebZ : K ⊆ C.core := by
    intro x hx
    by_contra aj8
    have ag8 : x ∈ frontier C.vQ := by
      refine ⟨subset_closure hx.1, ?_⟩
      intro aga
      exact aj8 (C.ar6.symm ▸ aga)
    rw [C.aFw, ← ddB] at ag8
    obtain ⟨hxR, amE⟩ := (R.aDr x).mp ag8
    apply hx.2
    refine ⟨hxR, ?_⟩
    rw [amE]
    exact ⟨ht.2, hL⟩
  have bRJ (x : M) : x ∈ S ↔
      x ∈ R.carrier ∧ (R.dD x).2 = t := by
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨R.acj ⟨mem_univ _, htR⟩, ?_⟩
      rw [R.aon (v, t) htR]
    · rintro ⟨hxR, hxt⟩
      refine ⟨(R.dD x).1, ?_⟩
      have hz : ((R.dD x).1, t) = R.dD x :=
        Prod.ext rfl hxt.symm
      change R.cO ((R.dD x).1, t) = x
      rw [hz]
      exact R.an7 hxR
  let E := R.cO '' (univ ×ˢ Icc t (0 : ℝ))
  have dQq : IsCompact E := R.aOz
    (by rw [hepsilon]; exact ht.1) (by rw [hepsilon]; exact hL)
  have ada5 : C.core ∩ R.region t L ⊆ E := by
    intro x hx
    have eVU : x ∈ R.region (-L) 0 := lP ▸ ⟨hx.2.1, hx.1⟩
    exact ⟨R.dD x,
      ⟨mem_univ _, hx.2.2.1.le, eVU.2.2.le⟩,
      R.an7 hx.2.1⟩
  have abY : C.core ∩ Eᶜ ⊆ K := by
    intro x hx
    exact ⟨cg1 hx.1, fun f8l => hx.2 (ada5 ⟨hx.1, f8l⟩)⟩
  have ada6 : IsOpen (C.core ∩ Eᶜ) :=
    exj.inter dQq.isClosed.isOpen_compl
  have aUt : frontier K ⊆ S := by
    intro x hx
    have hxK : x ∈ K := aB9.frontier_subset hx
    have hxE : x ∈ E := by
      by_contra atQ
      exact hx.2 (interior_maximal abY ada6 ⟨ebZ hxK, atQ⟩)
    rcases hxE with ⟨z, hz, rfl⟩
    have aVF : z.2 ∈ Ioo (-R.epsilon⁻¹) R.epsilon⁻¹ := by
      rw [hepsilon]
      exact ⟨ht.1.trans_le hz.2.1, hz.2.2.trans_lt hL⟩
    have hzt : z.2 = t := by
      apply le_antisymm ?_ hz.2.1
      apply le_of_not_gt
      intro htz
      apply hxK.2
      refine ⟨R.acj ⟨mem_univ _, aVF⟩, ?_⟩
      rw [R.aon z aVF]
      exact ⟨htz, hz.2.2.trans_lt hL⟩
    exact ⟨z.1, congrArg R.cO (Prod.ext rfl hzt.symm)⟩
  have hconnected {c d : ℝ} (hc : -L ≤ c) (hd : d ≤ L) (hcd : c < d) :
      IsConnected (R.region c d) := by
    have hdom (z : e8) (hz : z ∈ univ ×ˢ Ioo c d) :
        z ∈ R.acG := by
      refine ⟨mem_univ _, ?_⟩
      rw [hepsilon]
      exact ⟨hc.trans_lt hz.2.1, hz.2.2.trans_le hd⟩
    have heq : R.region c d = R.cO '' (univ ×ˢ Ioo c d) := by
      apply Subset.antisymm
      · intro x hx
        exact ⟨R.dD x, ⟨mem_univ _, hx.2⟩,
          R.an7 hx.1⟩
      · rintro x ⟨z, hz, rfl⟩
        refine ⟨R.acj (hdom z hz), ?_⟩
        rw [R.aib (hdom z hz)]
        exact hz.2
    rw [heq]
    apply (isConnected_univ.prod (isConnected_Ioo hcd)).image
    exact R.acz.continuousOn.mono (fun z hz => hdom z hz)
  have nnZ : IsConnected (R.region (-L) t) :=
    hconnected le_rfl (ht.2.trans hL).le ht.1
  have nn0 : IsConnected (R.region t L) :=
    hconnected ht.1.le le_rfl (ht.2.trans hL)
  have kwD : R.region (-L) t ⊆ Sᶜ := by
    intro x hx hxS
    exact hx.2.2.ne ((bRJ x).mp hxS).2
  have eFe : R.region t L ⊆ Sᶜ := by
    intro x hx hxS
    exact hx.2.1.ne' ((bRJ x).mp hxS).2
  have rQf : (t - L) / 2 ∈ Ioo (-R.epsilon⁻¹) R.epsilon⁻¹ := by
    rw [hepsilon]
    change -L < (t - L) / 2 ∧ (t - L) / 2 < L
    constructor <;> linarith only [ht.1, ht.2, hL]
  have rQg : t / 2 ∈ Ioo (-R.epsilon⁻¹) R.epsilon⁻¹ := by
    rw [hepsilon]
    change -L < t / 2 ∧ t / 2 < L
    constructor <;> linarith only [ht.1, ht.2, hL]
  have fPo : a ∈ R.region (-L) t := by
    change R.cO (q, (t - L) / 2) ∈ R.region (-L) t
    refine ⟨R.acj ⟨mem_univ _, rQf⟩, ?_⟩
    rw [R.aon (q, (t - L) / 2) rQf]
    change -L < (t - L) / 2 ∧ (t - L) / 2 < t
    constructor <;> linarith only [ht.1, ht.2, hL]
  have dby : b ∈ R.region t L := by
    change R.cO (q, t / 2) ∈ R.region t L
    refine ⟨R.acj ⟨mem_univ _, rQg⟩, ?_⟩
    rw [R.aon (q, t / 2) rQg]
    change t < t / 2 ∧ t / 2 < L
    constructor <;> linarith only [ht.1, ht.2, hL]
  have haS : a ∉ S := kwD fPo
  have hbS : b ∉ S := eFe dby
  have gRK : R.region (-L) t ⊆ A :=
    nnZ.isPreconnected.subset_connectedComponentIn fPo kwD
  have i5J : R.region t L ⊆ B :=
    nn0.isPreconnected.subset_connectedComponentIn dby eFe
  have ada7 : R.region (-L) t ⊆ K := by
    intro x hx
    have eVU : x ∈ R.region (-L) 0 :=
      ⟨hx.1, hx.2.1, hx.2.2.trans ht.2⟩
    have aj8 : x ∈ C.core := (lP.symm ▸ eVU).2
    exact ⟨cg1 aj8, fun f8l => lt_asymm hx.2.2 f8l.2.1⟩
  have bj6 : A ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hBsub : B ⊆ Sᶜ := connectedComponentIn_subset _ _
  have i5G : IsPreconnected A := isPreconnected_connectedComponentIn
  have h5N : IsPreconnected B := isPreconnected_connectedComponentIn
  have rQh : A ⊆ interior K := by
    apply i5G.subset_of_closure_inter_subset isOpen_interior
      ⟨a, gRK fPo, interior_maximal ada7 (R.a5F (-L) t) fPo⟩
    intro x hx
    by_contra aga
    have hxK : x ∈ K := (closure_minimal interior_subset aB9) hx.1
    exact bj6 hx.2 (aUt ⟨subset_closure hxK, aga⟩)
  have rQi : B ⊆ Kᶜ := by
    apply h5N.subset_of_closure_inter_subset aB9.isOpen_compl
      ⟨b, i5J dby, fun hbK => hbK.2 dby⟩
    intro x hx hxK
    have ada8 : x ∉ interior K := by
      intro aga
      obtain ⟨y, aB5, aoF⟩ := mem_closure_iff.mp hx.1
        (interior K) isOpen_interior aga
      exact aoF (interior_subset aB5)
    exact hBsub hx.2 (aUt ⟨subset_closure hxK, ada8⟩)
  have hne : A ≠ B := by
    intro hAB
    have hbA : b ∈ A := hAB.symm ▸ i5J dby
    exact rQi (i5J dby) (interior_subset (rQh hbA))
  have i5E {c d : ℝ} (hc : -L ≤ c) (hd : d ≤ L)
      (hcd : c < d) (dNq : t ∈ Icc c d) : S ⊆ closure (R.region c d) := by
    rintro x ⟨v, rfl⟩
    have w8 : ContinuousAt (fun s : ℝ => R.cO (v, s)) t :=
      (R.acz.continuousOn.continuousAt
        (R.aJf.mem_nhds ⟨mem_univ _, htR⟩)).comp
        (continuous_const.prodMk continuous_id).continuousAt
    have ars : ContinuousWithinAt (fun s : ℝ => R.cO (v, s))
        (Ioo c d) t := w8.continuousWithinAt
    apply ars.mem_closure
    · rw [closure_Ioo hcd.ne]
      exact dNq
    · intro s hs
      have g0Z : s ∈ Ioo (-R.epsilon⁻¹) R.epsilon⁻¹ := by
        rw [hepsilon]
        exact ⟨hc.trans_lt hs.1, hs.2.trans_le hd⟩
      refine ⟨R.acj ⟨mem_univ _, g0Z⟩, ?_⟩
      rw [R.aon (v, s) g0Z]
      exact hs
  have rQj : S ⊆ closure (R.region (-L) t) :=
    i5E le_rfl (ht.2.trans hL).le ht.1 ⟨ht.1.le, le_rfl⟩
  have ada9 : S ⊆ closure (R.region t L) :=
    i5E ht.1.le le_rfl (ht.2.trans hL) ⟨le_rfl, (ht.2.trans hL).le⟩
  have b24 : S ⊆ frontier A ∩ frontier B := by
    intro x hxS
    exact ⟨⟨closure_mono gRK (rQj hxS),
      fun aga => bj6 (interior_subset aga) hxS⟩,
      ⟨closure_mono i5J (ada9 hxS),
        fun aga => hBsub (interior_subset aga) hxS⟩⟩
  obtain ⟨bkB, a6D, _, _, frt⟩ :=
    R.rPl htR a b haS hbS hne b24
  have xO : connectedComponent a = connectedComponent R.center := by
    apply (connectedComponent_eq ?_).symm
    exact R.aNT.subset_connectedComponent
      (R.abQ R.aay) fPo.1
  have hcover : A ∪ S ∪ B = connectedComponent R.center := frt.trans xO
  have adba : C.carrier ⊆ connectedComponent R.center :=
    C.ekD.subset_connectedComponent
      (aJ4 (R.abQ R.aay))
  have adbb : closure A ⊆ K :=
    closure_minimal (rQh.trans interior_subset) aB9
  have adbc : K ⊆ closure A := by
    intro x hx
    have bci := adba (C.cdJ (ebZ hx))
    rw [← hcover] at bci
    rcases bci with (hxA | hxS) | hxB
    · exact subset_closure hxA
    · exact closure_mono gRK (rQj hxS)
    · exact (rQi hxB hx).elim
  have heq : K = closure A := Subset.antisymm adbc adbb
  refine ⟨heq, ?_, ?_, haS, hbS, hne, bkB, a6D, gRK, i5J, hcover⟩
  · rw [← heq]
    exact hKcompact
  · rw [← heq]
    exact ebZ
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qf ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qh M] [Qk M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem nJ.rQe
    (C : nJ g) {K : Set M}
    (hK : Qe K) (hKC : K ⊆ C.carrier)
    {d : ℝ} (hd : d ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹) :
    ∃ t ∈ Ioo d C.epsilon⁻¹,
      K ⊆ interior (C.carrier \ C.j9.region t C.epsilon⁻¹) := by
  let L := C.epsilon⁻¹
  let N := C.j9
  have hN : N.epsilon = C.epsilon := C.afa
  change d ∈ Ioo (-L) L at hd
  let W : Ioo d L → Set M := fun t => C.vQ ∪ N.region (-L) t
  let : Nonempty (Ioo d L) := ⟨⟨(d + L) / 2, by constructor <;> linarith [hd.2]⟩⟩
  have hret (t : Ioo d L) : (t : ℝ) ∈ Ioo (-L) L :=
    ⟨hd.1.trans t.property.1, t.property.2⟩
  have amu (t : Ioo d L) : IsOpen (W t) :=
    (C.bNQ (hret t)).2.1
  have hcover : C.carrier ⊆ ⋃ t, W t := by
    intro x hx
    by_cases hxN : x ∈ N.carrier
    · have hs := (N.aa3 x hxN).2
      rw [hN] at hs
      have hm : max d (N.dD x).2 < L := max_lt hd.2 hs.2
      let t : Ioo d L := ⟨(max d (N.dD x).2 + L) / 2,
        by constructor <;> linarith [le_max_left d (N.dD x).2]⟩
      refine mem_iUnion.mpr ⟨t, Or.inr ?_⟩
      refine ⟨hxN, hs.1, ?_⟩
      dsimp only [t]
      linarith [le_max_right d (N.dD x).2]
    · obtain ⟨t⟩ := (inferInstance : Nonempty (Ioo d L))
      refine mem_iUnion.mpr ⟨t, Or.inl ?_⟩
      rw [C.al8]
      exact ⟨hx, hxN⟩
  have hdir : Directed (· ⊆ ·) W := by
    intro a b
    let t : Ioo d L := ⟨max (a : ℝ) b,
      lt_max_iff.mpr (Or.inl a.property.1), max_lt a.property.2 b.property.2⟩
    refine ⟨t, ?_, ?_⟩
    · rintro x (hx | hx)
      · exact Or.inl hx
      · exact Or.inr ⟨hx.1, hx.2.1, hx.2.2.trans_le (le_max_left _ _)⟩
    · rintro x (hx | hx)
      · exact Or.inl hx
      · exact Or.inr ⟨hx.1, hx.2.1, hx.2.2.trans_le (le_max_right _ _)⟩
  obtain ⟨t, ht⟩ := hK.elim_directed_cover W amu (hKC.trans hcover) hdir
  refine ⟨t, t.property, ?_⟩
  rw [(C.bNQ (hret t)).2.2.2.1]
  exact ht
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd (Qf ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qh M] [Qk M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem nJ.rOY
    (C : nJ g) (D : aaz g C.epsilon)
    {a b : ℤ} (hshape : D.shape = ae6.finite a b)
    (hstart : D.b9 a = C.j9)
    (aG2 : ∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
      closure ((D.b9 i).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) ⊆
          (D.b9 (i + 1)).carrier ∧
        closure ((D.b9 (i + 1)).region
            (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier) :
    frontier (C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier)) ⊆
      closure ((D.b9 b).region 0 C.epsilon⁻¹) := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let U : Set M := ⋃ i ∈ D.shape.active, (D.b9 i).carrier
  have aaD (i : ℤ) : i ∈ D.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := D.aBj
    have dsC := (aaD i).mp hi
    exact dsC.1.trans dsC.2
  have ha : a ∈ D.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have hNU : C.j9.carrier ⊆ U := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨a, ha, ?_⟩
    simpa only [hstart] using hx
  have hL : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have hzero : (0 : ℝ) ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ :=
    ⟨neg_lt_zero.mpr hL, hL⟩
  let K := C.carrier \ C.j9.region 0 C.epsilon⁻¹
  have aB9 : IsClosed K := (C.cFu hzero).isClosed
  have eYW : C.j9.region (-C.epsilon⁻¹) 0 ⊆ K := by
    intro x hx
    refine ⟨C.aoh hx.1, ?_⟩
    intro hxpos
    exact lt_asymm hx.2.2 hxpos.2.1
  have hneg : closure (C.j9.region (-C.epsilon⁻¹) 0) ⊆ C.carrier :=
    (closure_minimal eYW aB9).trans (show K ⊆ C.carrier from sdiff_subset)
  have cQ4 : frontier C.carrier ⊆
      closure (C.j9.region 0 C.epsilon⁻¹) :=
    (C.bNQ hzero).2.2.2.2.2.2
  have nm9 : C.j9.region 0 C.epsilon⁻¹ ⊆ U :=
    fun _ hx => hNU hx.1
  have cFv : IsOpen U :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO
  have eUR : IsOpen (C.carrier ∪ U) := C.rO.union cFv
  change frontier (C.carrier ∪ U) ⊆ closure ((D.b9 b).region 0 C.epsilon⁻¹)
  intro x hx
  rw [eUR.frontier_eq] at hx
  have hxC : x ∉ C.carrier := fun hxC => hx.2 (Or.inl hxC)
  have hxU : x ∉ U := fun hxU => hx.2 (Or.inr hxU)
  have nnb : x ∈ closure U := by
    have eBw : x ∈ closure C.carrier ∪ closure U := by
      simpa only [closure_union] using hx.1
    rcases eBw with aLX | if5
    · have nnc : x ∈ frontier C.carrier := by
        rw [C.rO.frontier_eq]
        exact ⟨aLX, hxC⟩
      exact closure_mono nm9 (cQ4 nnc)
    · exact if5
  have nnd : x ∈ frontier U := by
    rw [cFv.frontier_eq]
    exact ⟨nnb, hxU⟩
  rcases D.rOZ hshape aG2 nnd with
      hxneg | hxpos
  · exact False.elim (hxC (hneg (by simpa only [hstart] using hxneg)))
  · exact hxpos
theorem nJ.ac7o
    (C : nJ g) (D : aaz g C.epsilon)
    {a b : ℤ} (hshape : D.shape = ae6.finite a b)
    (hstart : D.b9 a = C.j9)
    (aG2 : ∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
      closure ((D.b9 i).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) ⊆
          (D.b9 (i + 1)).carrier ∧
        closure ((D.b9 (i + 1)).region
            (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier)
    {X : Set M} (hX : IsPreconnected X)
    (nZ : (X ∩ (C.carrier ∪
      (⋃ i ∈ D.shape.active, (D.b9 i).carrier))).Nonempty)
    (hnot : ¬ X ⊆ C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier)) :
    ∃ y ∈ X,
      y ∉ C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∧
      y ∈ closure ((D.b9 b).region 0 C.epsilon⁻¹) := by
  classical
  let V : Set M := C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier)
  have hopen : IsOpen V := C.rO.union
    (isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO)
  have alQ : ¬ closure V ∩ X ⊆ V := by
    intro hsub
    exact hnot (hX.subset_of_closure_inter_subset hopen nZ hsub)
  obtain ⟨y, hy, aoF⟩ := Set.not_subset.mp alQ
  have auv : y ∈ frontier V := by
    rw [hopen.frontier_eq]
    exact ⟨hy.1, aoF⟩
  exact ⟨y, hy.2, aoF,
    C.rOY D hshape hstart aG2 auv⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem rQ7
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    {kind : bkU} {p : akp}
    (U : TopologicalSpace.Opens M)
    (R : aRl kind p (U : Set M)) :
    letI : TopologicalSpace R.model := R.az6
    letI : ChartedSpace E3 R.model := R.aEV
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) U R.model ∞,
      (∀ x : U, F x = R.forward x.val) ∧
      (∀ y : R.model, (F.symm y).val = R.inverse y) := by
  let : TopologicalSpace R.model := R.az6
  let : ChartedSpace E3 R.model := R.aEV
  let F : Diffeomorph (𝓡 3) (𝓡 3) U R.model ∞ :=
    { toFun := fun x => R.forward x.val
      invFun := fun y => ⟨R.inverse y, R.auh y⟩
      left_inv := fun x => Subtype.ext (R.tA x.val x.property)
      right_inv := R.z7
      contMDiff_toFun :=
        R.aa6.comp_contMDiff contMDiff_subtype_val (fun x => x.property)
      contMDiff_invFun :=
        (ContMDiff.subtypeVal_comp_iff U
          (fun y => ⟨R.inverse y, R.auh y⟩)).mp
          (contMDiffOn_univ.mp R.yF) }
  exact ⟨F, fun _ => rfl, fun _ => rfl⟩
end PoincareMT.M25.abJ
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d.af4
open Poincare.Geometry.Euclidean akl.Terminal.Reflection
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zNe
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3}
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    {p : S2} {e : Qa E2 S2}
    (data : a8d.ayn M P p e)
    (hk : data.toalJ.model = Saddle.shear.trans Rz ∨
      data.toalJ.model = (Saddle.Nested.shear (3 / 10)).trans Rz)
    (R : ama M.bjG) (hv : R.v = M.v)
    (Q : amr (R.v : E3)
      (fun q => R.D (M.bjG q))
      (arS (mem_sphere_zero_iff_norm.mp M.v.property) ∘ g))
    (lP : Q.core = P.core)
    (oC : ∀ q, R.D (M.bjG q) =
      arS (mem_sphere_zero_iff_norm.mp M.v.property) (M.D (f q))) :
    ∃ cK6 : ahp.ayn R Q p (bGL e),
      (∀ z, z ∈ cK6.toalJ.I ↔
        -z ∈ data.toalJ.I) ∧
      (∀ z, cK6.toalJ.A z = data.toalJ.A (-z)) ∧
      (∀ z, cK6.toalJ.B z = data.toalJ.B (-z)) ∧
      (∀ i, cK6.toalJ.C i = Rz '' data.toalJ.C i) ∧
      (∀ i, cK6.toalJ.awq i =
        Rz '' data.toalJ.awq i) ∧
      cK6.toalJ.aKX = Rz '' data.toalJ.aKX ∧
      cK6.toalJ.aqh = Rz '' data.toalJ.aqh := by
  let d := data.toalJ
  let J := arS (mem_sphere_zero_iff_norm.mp M.v.property)
  have ae5 : (fun q => inner Real (R.v : E3) (R.D (M.bjG q))) =
      (fun q => inner Real (M.v : E3) (J (M.D (f q)))) := by
    funext q
    rw [oC, hv]
  have hB : Neg.neg '' ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}) =
      (fun q => inner Real (R.v : E3) (R.D (M.bjG q))) ''
        {q | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (R.v : E3) (R.D (M.bjG y))) q = 0} := by
    rw [ae5]
    exact (Planar.qwh _ _).symm
  obtain ⟨A, hl, hu, L, adJ⟩ := Planar.muX.qwg data.ends
    (mem_sphere_zero_iff_norm.mp M.v.property) (congrArg Subtype.val hv.symm)
    (rfl : J ∘ g = J ∘ g) hB lP.symm
  let G := j7R M P p e d R hv Q A hl hu L
  have hC := zNf M P p e d R hv Q A hl hu L adJ
  have dHb := zNg M P p e d R hv Q A hl hu L
  have frr := zNh M P p e d R hv Q A hl hu L
  have eY0 := zNi M P p e d R hv Q A hl hu L
  have hRz : Injective (Rz : E3 → E3) := Rz.injective
  let zNj : a8d.ayn R Q p (bGL e) := {
    toalJ := G
    aUY := data.aUY
    dGS := data.dGS
    dWk := data.dWk
    ezU := data.ezU
    ezV := by
      intro i
      exact (data.ezV i).trans (adJ (d.labels i)).symm
    am9 := data.am9
    cvS := data.cvS
    dWl := data.dWl
    eeU := data.eeU
    cir := by
      intro i
      rw [qwE]
      exact data.cir i
    dGT := by
      change G.flatten '' range (J ∘ g) = G.aKX ∪ ⋃ i, G.C i
      rw [qwF, data.dGT,
        image_union, image_iUnion, frr]
      congr 1
      exact iUnion_congr (fun i => (hC i).symm)
    dGU := by
      change G.flatten '' (G.aa7 '' sphere (0 : E3) 1) =
        G.aqh ∪ ⋃ i, G.awq i
      rw [qwG, data.dGU,
        image_union, image_iUnion, eY0]
      congr 1
      exact iUnion_congr (fun i => (dHb i).symm)
    ezW := by
      intro i
      change G.C i ∩ G.aKX =
        (G.flatten ∘ (J ∘ g) ∘ data.aUY i) '' sphere (0 : E2) 1
      rw [hC, frr, ← image_inter hRz, data.ezW, image_image]
      apply image_congr
      intro x _
      exact (muZ M P p e d R hv Q A hl hu L
        (data.aUY i x)).symm
    cUq := by
      intro i
      change G.awq i ∩ G.aqh =
        (fun x => G.flatten (G.aa7 (data.am9 i x))) '' sphere (0 : E2) 1
      rw [dHb, eY0, ← image_inter hRz, data.cUq, image_image]
      apply image_congr
      intro x _
      exact (mu0 M P p e d R hv Q A hl hu L
        (data.am9 i x)).symm
    dWm := by
      intro i j hij
      rw [hC, hC]
      exact disjoint_image_of_injective Rz.injective (data.dWm hij)
    de4 := by
      intro i j hij
      rw [dHb, dHb]
      exact disjoint_image_of_injective Rz.injective (data.de4 hij) }
  have hkR : G.model = Saddle.shear ∨ G.model = Saddle.Nested.shear (3 / 10) := by
    change d.model.trans Rz = Saddle.shear ∨ d.model.trans Rz = Saddle.Nested.shear (3 / 10)
    rcases hk with hk | hk
    · left
      change data.model.trans Rz = _
      rw [hk]
      ext x i
      exact congrArg (fun y : E3 => y i) (cvY _)
    · right
      change data.model.trans Rz = _
      rw [hk]
      ext x i
      exact congrArg (fun y : E3 => y i) (cvY _)
  refine ⟨zNj.toAccepted hkR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact j7S M P p e d R hv Q A hl hu L
  · exact qwH M P p e d R hv Q A hl hu L
  · exact qwI M P p e d R hv Q A hl hu L
  · exact hC
  · exact dHb
  · exact frr
  · exact eY0
end Poincare.Manifold.kG.ahp.a8d.af4
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.ehe
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem aaZ2
    (L : Submodule ℤ V1) [DiscreteTopology L] {α : Type*}
    (e : α → Qa (lY (Fin 2) (Fin 1) L) V3)
    (he : j3 e (p7 (Fin 2) (Fin 1) L))
    (h : Qa (V2 × V1) V3)
    (hsource : D2 ×ˢ (univ : Set V1) ⊆ h.source)
    {N : Set (V2 × V1)} (fq : frontier (D2 ×ˢ (univ : Set V1)) ⊆ N)
    (hPL : k7 h (h.source ∩ N))
    (retained : aQR (Fin 2) (Fin 1) L e h) :
    ∃ T : dYE L e,
      (∀ b, Qe (T.surface b)) ∧ ∀ b, T.surface b ⊆ fuD L b := by
  classical
  have hex (b : Bool) := aaZ3 he retained.index
    (ehf L retained b) (aaZ4 L retained b)
    (aaZ5 L retained b) (rim h hsource b)
    (aaZ6 h hsource fq hPL b) (q0g L retained hsource b)
    (aaZ7 L retained hsource b) (aaZ8 L retained hsource b)
  choose D p j hcompact hsub hj hmap lW kZ using hex
  have abC (b : Bool) : D b ⊆ fuD L b := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := (hsub b hy).2
    exact hzy ▸ hz.2
  have auI (b : Bool) (y : lY (Fin 2) (Fin 1) L) (hy : y ∈ D b) :
      y ∈ bD1 (Fin 2) (Fin 1) L 2 \
          bD1 (Fin 2) (Fin 1) L 1 ∧
        y ∈ awr (Fin 2) (Fin 1) L '' (D2 ×ˢ ball (0 : V1) 2) := by
    obtain ⟨z, hz, hzy⟩ := (hsub b hy).2
    have hzR : (e retained.index).symm z ∈ p7 (Fin 2) (Fin 1) L :=
      hzy.symm ▸ (hsub b hy).1
    exact hzy ▸ aaZ9 L retained b ⟨⟨z, hz⟩, hzR⟩
  refine ⟨{
    surface := D
    parametrization := p
    map := j
    map_eq := hmap
    afd := hj
    inside := fun b y hy => (auI b y hy).1
    iQw := fun b y hy => (auI b y hy).2
    disjoint := (aa0a L retained).mono (abC false) (abC true)
    brW := ?_
    e16 := kZ
  }, hcompact, abC⟩
  intro b x hx
  rw [hmap b ⟨x, sphere_subset_closedBall hx⟩, lW b ⟨x, hx⟩]
  exact gTv L retained ⟨sphere_subset_closedBall hx, iQx b⟩
end PoincareMT.aY.dO.ehe
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.aaKP
    {X E F α κ : Type*} [Qb X] [T2Space X] [Finite κ]
    [Qc E] [Qi ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qi ℝ F] [FiniteDimensional ℝ F]
    {e : α → Qa X V3} {R C : Set X} {f : X → E}
    (c : aA6 e R κ) (d : aA6 e R (Option κ))
    (bwI : ∀ j : κ × Bool, d.ports (some j.1, j.2) = c.ports j)
    (hdc : d.carrier ⊆ c.carrier) (hC : IsClosed C) (hCd : C ⊆ d.carrier)
    (hm : aE2 e f C)
    (cW : frontier C = ⋃ j : {j : Option κ × Bool // d.ports j ⊆ C}, d.ports j)
    (side : Bool) (aOl : d.ports (none, side) ⊆ C)
    (atY : Disjoint (d.ports (none, !side)) C)
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (phi : X → F) (jw : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (bfy : InjOn phi c.carrier) (caps : κ × Bool → Set F)
    (adJ : ∀ j, c8 V3 (caps j) (phi '' c.ports j))
    (kS : ∀ j, caps j ∩ phi '' c.carrier = phi '' c.ports j)
    (cU8 : Pairwise fun j k => Disjoint (caps j) (caps k)) :
    c8 V3
      (phi '' C ∪ ⋃ j : {j : κ × Bool // c.ports j ⊆ C}, caps j)
      (phi '' d.ports (none, side)) ∧
    (phi '' C ∪ ⋃ j : {j : κ × Bool // c.ports j ⊆ C}, caps j) ⊆
      phi '' c.carrier ∪ ⋃ j, caps j := by
  classical
  let J := {j : κ × Bool // c.ports j ⊆ C}
  let P : Option J → Set X := fun z => z.elim (d.ports (none, side)) (fun j => c.ports j)
  let q : Option J → Option κ × Bool :=
    fun z => z.elim (none, side) (fun j => (some j.val.1, j.val.2))
  have hqP (j : Option J) : d.ports (q j) = P j := by
    cases j with
    | none => rfl
    | some j => exact bwI j
  have hqi : Function.Injective q := by
    intro j k h
    cases j with
    | none => cases k <;> simp_all [q]
    | some j =>
      cases k with
      | none => simp [q] at h
      | some k =>
        apply congrArg some
        apply Subtype.ext
        simpa only [q, Option.elim_some, Prod.mk.injEq, Option.some.injEq,
          ← Prod.ext_iff] using h
  have aFO (j : Option J) : P j ⊆ C := by
    cases j with
    | none => exact aOl
    | some j => exact j.property
  have bpA : frontier C = ⋃ j, P j := by
    rw [cW]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨⟨⟨i, b⟩, hj⟩, hxj⟩ := mem_iUnion.mp hx
      cases i with
      | none =>
        have hb : b = side := by
          by_contra hne
          have hb : b = !side := by cases b <;> cases side <;> simp_all
          obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (E := V3) (x := 0) (r := 1)).mpr zero_le_one
          let z := (d.bDP (none, b)).parametrization ⟨y, hy⟩
          exact disjoint_left.mp atY (hb ▸ z.property) (hj z.property)
        exact mem_iUnion.mpr ⟨none, by simpa only [P, Option.elim_none, hb] using hxj⟩
      | some i =>
        have hj' : c.ports (i, b) ⊆ C := by simpa only [bwI (i, b)] using hj
        exact mem_iUnion.mpr ⟨some ⟨(i, b), hj'⟩, by
          simpa only [P, Option.elim_some, bwI (i, b)] using hxj⟩
    · intro x hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨q j, by rw [hqP]; exact aFO j⟩, by rwa [hqP]⟩
  have aLv : Pairwise fun j k => Disjoint (P j) (P k) := by
    intro j k hjk
    rw [← hqP, ← hqP]
    exact d.cU3 (hqi.ne hjk)
  let old : {j : Option J // j ≠ none} → J :=
    fun j => j.val.get (Option.ne_none_iff_isSome.mp j.property)
  have hold (j : {j : Option J // j ≠ none}) : some (old j) = j.val :=
    Option.some_get (Option.ne_none_iff_isSome.mp j.property)
  have aaKQ : Function.Injective old := by
    intro j k h
    apply Subtype.ext
    rw [← hold j, ← hold k, h]
  let D : {j : Option J // j ≠ none} → Set F := fun j => caps (old j)
  have hD (j : {j : Option J // j ≠ none}) :
      c8 V3 (D j) (phi '' P j) := by
    change c8 V3 (caps (old j)) (phi '' P j.val)
    rw [← hold j]
    exact adJ (old j)
  have c0j (j : {j : Option J // j ≠ none}) : D j ∩ phi '' C = phi '' P j := by
    change caps (old j) ∩ phi '' C = phi '' P j.val
    rw [← hold j]
    change caps (old j) ∩ phi '' C = phi '' c.ports (old j)
    apply Subset.antisymm
    · exact fun _ hx => (kS (old j)).subset
        ⟨hx.1, image_mono (hCd.trans hdc) hx.2⟩
    · intro x hx
      exact ⟨(adJ (old j)).1 hx, image_mono (old j).property hx⟩
  have bbj : Pairwise fun j k => Disjoint (D j) (D k) := by
    intro j k hjk
    apply cU8
    intro h
    exact hjk (aaKQ (Subtype.ext h))
  have hball := hm.aaKR hC K g hg hgi
    (fun x hx => hreal x ((hCd.trans hdc hx).1)) P
    (fun j => hqP j ▸ d.bDP (q j)) aLv bpA phi jw
    (bfy.mono (hCd.trans hdc)) none D hD c0j bbj
  have iPg : (⋃ j, D j) = ⋃ j : J, caps j := by
    apply Subset.antisymm
    · exact iUnion_subset (fun j => subset_iUnion (fun k : J => caps k) (old j))
    · intro x hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨some j, Option.some_ne_none j⟩, hxj⟩
  rw [iPg] at hball
  refine ⟨hball, union_subset (image_mono (hCd.trans hdc) |>.trans subset_union_left) ?_⟩
  exact iUnion_subset (fun j => (subset_iUnion caps j.val).trans subset_union_right)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem aamP
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R K : Set X} {j : V2 → X}
    (P : uY e (R ∩ (interior K)ᶜ) j)
    (hR : Qe R) (he : j3 e R) (hK : j3 e K)
    (hKR : K ⊆ interior R) (B : Bool → Set X)
    (sB : ∀ b, oG e (B b))
    (avM : Disjoint (B false) (B true)) (aHS : frontier K = B false ∪ B true)
    (cQ : MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) (interior R))
    (a0V : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (owner : Bool) (k q : Bool → Set V3)
    (ayR : ∀ d, P.map '' (Rim ×ˢ J) ⊆ B d ↔ d = owner)
    (hk : ∀ b, c8 P2 (k b) (q b) ∧ k b ⊆ Sphere ∧
      (sB owner).map '' q b = P.aw0 b ∧
      ((sB owner).map '' k b) ∩ (P.map '' (Rim ×ˢ J)) = (sB owner).map '' q b)
    (hcomp : ∀ b, c8 P2 (Sphere \ (k b \ q b)) (q b))
    (hkdis : Disjoint ((sB owner).map '' k true) ((sB owner).map '' k false))
    (hcover : (((sB owner).map '' k true) ∪ ((sB owner).map '' k false)) ∪
      (P.map '' (Rim ×ˢ J)) = B owner)
    (hopen : IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY) (a : Bool → X) (ha : ∀ b, a b ∈ P.adB b)
    (f : X → E) (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ connectedComponentIn (R ∩ (interior K)ᶜ) (a false),
      f x ∈ L.space ∧ g (f x) = x) :
    aE2 e f (connectedComponentIn (R ∩ (interior K)ᶜ) (a false)) ↔
      Disjoint (connectedComponentIn P.vY (a false))
        (connectedComponentIn P.vY (a true)) ∧
      ∀ b, aE2 e f (connectedComponentIn P.vY (a b)) := by
  have sW : P.map '' (Rim ×ˢ J) ⊆ B owner := (ayR owner).mpr rfl
  let ret := fun b => (sB owner).map '' k b
  obtain ⟨_, _, alI, _, _, cDl, _, _⟩ :=
    P.kbJ hR he hK hKR B sB avM aHS
      cQ a0V owner k q ayR hk hcomp hkdis hcover
  obtain ⟨sN, _⟩ := P.mDe B sB he.compatible
    hK.closed aHS a0V owner sW k q
    (fun b => ⟨(hk b).1, (hk b).2.1, hcomp b, (hk b).2.2.1⟩)
  have hsN (b : Bool) : oG e (ret b ∪ P.adB b) := sN b
  constructor
  · intro hm
    exact P.aamQ hR he hK hKR B sB avM aHS
      owner sW ret alI hsN cDl hopen hPL a ha f L g hg hgi hreal hm
  · rintro ⟨hdis, hm⟩
    obtain ⟨gQD, fsD, coN, cLw, hTc, hNT, hDf⟩ :=
      P.aaln hR he hK hKR B sB avM aHS
        cQ a0V owner k q ayR hk hcomp hkdis hcover hopen hPL a ha hdis
    obtain ⟨hLc, ccQ, _, _, _⟩ := he.ds0 hR hK hKR
    exact P.aamz hLc ccQ hopen hPL a ha hdis ret
      (fun b => connectedComponentIn P.vY (a b) ∩ (B (!owner) ∪ frontier R))
      gQD fsD coN cLw hTc hNT hDf f L g hg hgi hreal hm
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
set_option maxHeartbeats 1000000 in
theorem aalY
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E}
    {R K : Set X} {j : V2 → X}
    (P : uY e (R ∩ (interior K)ᶜ) j)
    (hR : Qe R) (he : j3 e R) (hK : j3 e K)
    (hKR : K ⊆ interior R) (B : Bool → Set X)
    (sB : ∀ b, oG e (B b))
    (avM : Disjoint (B false) (B true)) (aHS : frontier K = B false ∪ B true)
    (cQ : MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) (interior R))
    (a0V : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (owner : Bool) (k q : Bool → Set V3)
    (ayR : ∀ d, P.map '' (Rim ×ˢ J) ⊆ B d ↔ d = owner)
    (hk : ∀ b, c8 P2 (k b) (q b) ∧ k b ⊆ Sphere ∧
      (sB owner).map '' q b = P.aw0 b ∧
      ((sB owner).map '' k b) ∩ (P.map '' (Rim ×ˢ J)) = (sB owner).map '' q b)
    (hcomp : ∀ b, c8 P2 (Sphere \ (k b \ q b)) (q b))
    (hkdis : Disjoint ((sB owner).map '' k true) ((sB owner).map '' k false))
    (hcover : (((sB owner).map '' k true) ∪ ((sB owner).map '' k false)) ∪
      (P.map '' (Rim ×ˢ J)) = B owner)
    (hopen : IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹' P.acw))
    (akn : j3 e P.vY)
    (aoW : P.vY = R ∩ (interior (K ∪ P.wR))ᶜ)
    (F : V3 × ℝ → X) (hF : e5 e F (Sphere ×ˢ I))
    (hFi : InjOn F (Sphere ×ˢ I)) (hFK : F '' (Sphere ×ˢ I) = K)
    (htop : ∀ z ∈ Sphere, F (z, 1) = (sB owner).map z)
    (acR : F '' (Sphere ×ˢ {(0 : ℝ)}) = B (!owner))
    (b : Bool) (N : Set X)
    (W : ((F '' ((Sphere \ (k b \ q b)) ×ˢ I)) ∪ P.wR : Set X) ≃ₜ
      (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)))
    (σ : P3 × ℝ → X)
    (hσ : e5 e σ (frontier (aqr 1) ×ˢ I))
    (aBp : ∀ z : (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)), σ z = (W.symm z : X))
    (hmark : ∀ x : ((F '' ((Sphere \ (k b \ q b)) ×ˢ I)) ∪ P.wR : Set X),
      (x : X) ∈ N ↔ (W x : P3 × ℝ).2 = if b then (1 : ℝ) else 0)
    (f5D : ∀ x : ((F '' ((Sphere \ (k b \ q b)) ×ˢ I)) ∪ P.wR : Set X),
      (x : X) ∈ ((sB owner).map '' k (!b)) ∪ P.adB (!b) ↔
        (W x : P3 × ℝ).2 = if !b then (1 : ℝ) else 0)
    (cvq : frontier ((F '' ((Sphere \ (k b \ q b)) ×ˢ I)) ∪ P.wR) =
      N ∪ (((sB owner).map '' k (!b)) ∪ P.adB (!b)))
    (a : Bool → X) (ha : ∀ d, a d ∈ F '' (k b ×ˢ {if d then (1 : ℝ) else 0}))
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ connectedComponentIn (P.vY ∪ F '' (k b ×ˢ I)) (a false),
      f x ∈ L.space ∧ g (f x) = x)
    (hm : aE2 e f
      (connectedComponentIn (P.vY ∪ F '' (k b ×ˢ I)) (a false))) :
    ∀ d, aE2 e f (connectedComponentIn P.vY (a d)) := by
  classical
  let H := F '' (k b ×ˢ I)
  let U := (F '' ((Sphere \ (k b \ q b)) ×ˢ I)) ∪ P.wR
  let ret := fun d => (sB owner).map '' k d
  let port := fun d => ret d ∪ P.adB d
  let Z := frontier R ∪ port (!b)
  let p : Bool → Set X := fun d => if d then port b else B (!owner)
  let cap : Bool → Set X := fun d => F '' (k b ×ˢ {if d then (1 : ℝ) else 0})
  have sW := (ayR owner).mpr rfl
  obtain ⟨hmarks, dXt, _, _, _, qLH, qLI, b64⟩ :=
    P.kbJ hR he hK hKR B sB avM aHS
      cQ a0V owner k q ayR hk hcomp hkdis hcover
  obtain ⟨qLJ, _⟩ := P.mDe B sB he.compatible
    hK.closed aHS a0V owner sW k q
    (fun d => ⟨(hk d).1, (hk d).2.1, hcomp d, (hk d).2.2.1⟩)
  let sp : ∀ d, oG e (p d) := fun d => by
    cases d
    · exact sB (!owner)
    · exact qLJ b
  have cLx : Disjoint (p false) (p true) := qLI b
  have hBK (d : Bool) : B d ⊆ K := by
    apply subset_trans _ hK.closed.frontier_subset
    rw [aHS]
    cases d
    · exact subset_union_left
    · exact subset_union_right
  have mDf : P.wR ⊆ interior R := by
    rintro x ⟨z, hz, rfl⟩
    apply cQ
    exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have eBp (d : Bool) : ret d ⊆ K := by
    rintro x ⟨z, hz, rfl⟩
    apply hBK owner
    rw [(sB owner).map_eq ⟨z, (hk d).2.1 hz⟩]
    exact ((sB owner).parametrization ⟨z, (hk d).2.1 hz⟩).property
  have iL4 (d : Bool) : P.adB d ⊆ P.wR := by
    apply subset_trans _ P.b7y
    rw [P.aZb]
    cases d
    · exact subset_union_left
    · exact subset_union_right
  have aalZ (d : Bool) : port d ⊆ interior R :=
    union_subset ((eBp d).trans hKR) ((iL4 d).trans mDf)
  have aal0 (d : Bool) : p d ⊆ interior R := by
    cases d
    · exact (hBK (!owner)).trans hKR
    · exact aalZ b
  have hHK : H ⊆ K := by
    rw [← hFK]
    exact image_mono (prod_mono (hk b).2.1 subset_rfl)
  have hH := ((hk b).1.isCompact.prod isCompact_Icc).image_of_continuousOn
    (hF.continuousOn.mono (prod_mono (hk b).2.1 subset_rfl))
  have eZ7 : IsConnected H := ((hk b).1.isConnected.prod
    (isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num))).image _
    (hF.continuousOn.mono (prod_mono (hk b).2.1 subset_rfl))
  have f5E (d : Bool) : IsConnected (cap d) := by
    apply ((hk b).1.isConnected.prod
      (isConnected_singleton (x := if d then (1 : ℝ) else 0))).image
    apply hF.continuousOn.mono
    apply prod_mono (hk b).2.1
    intro t ht
    rw [show t = (if d then (1 : ℝ) else 0) from ht]
    cases d <;> norm_num
  have dXu : frontier K = B (!owner) ∪ B owner := by
    cases owner
    · exact aHS.trans (union_comm _ _)
    · exact aHS
  obtain ⟨_, _, _, _, kS⟩ := P.mDg
    hK.closed (hKR.trans interior_subset) dXu (sB owner) F hF hFi hFK htop acR
    a0V sW (hk b).1 (hk b).2.1 (hk b).2.2.2 b (hk b).2.2.1
  have cLb (d : Bool) : cap d ⊆ p d := by
    cases d
    · exact (image_mono (prod_mono (hk b).2.1 subset_rfl)).trans acR.subset
    · rintro x ⟨⟨z,t⟩, ⟨hz,ht⟩, rfl⟩
      have ht1 : t = 1 := ht
      subst t
      exact Or.inl ⟨z, hz, (htop z ((hk b).2.1 hz)).symm⟩
  have cDT : Disjoint H (port (!b)) :=
    P.aal1 (sB owner) F hF hFi hFK htop
      a0V sW k q (fun d => (hk d).1) (fun d => (hk d).2.1)
      (fun d => (hk d).2.2.2) (fun d => (hk d).2.2.1) dXt b
  have hHZ : Disjoint H Z := disjoint_union_right.mpr ⟨
    disjoint_left.mpr (fun _ hx hf => hf.2 (hKR (hHK hx))), cDT⟩
  have hZ : IsClosed Z := isClosed_frontier.union (qLJ (!b)).isCompact.isClosed
  have hpZ (d : Bool) : Disjoint (p d) Z := by
    apply disjoint_union_right.mpr
    refine ⟨disjoint_left.mpr (fun _ hx hf => hf.2 (aal0 d hx)), ?_⟩
    cases d
    · exact qLI (!b)
    · cases b
      · exact qLH
      · exact qLH.symm
  obtain ⟨hL, _, _, _, hLf⟩ := he.ds0 hR hK hKR
  obtain ⟨hQ, _, hQf, _, _, _⟩ := P.a9y hL hopen
  have hRf : frontier R \ P.acw = frontier R := sdiff_eq_left.mpr
    (disjoint_left.mpr (fun _ hf ho => hf.2 (mDf
      (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) ho))))
  have bd0 : frontier P.vY = Z ∪ (p false ∪ p true) := by
    rw [hQf, hLf, union_sdiff_distrib, hRf]
    have h1Q : ((frontier K \ P.acw) ∪ frontier R) ∪ P.agy =
        (((B (!owner) ∪ port false) ∪ port true) ∪ frontier R) := by
      rw [show ((frontier K \ P.acw) ∪ frontier R) ∪ P.agy =
        ((frontier K \ P.acw) ∪ P.agy) ∪ frontier R by
          ext x; simp only [mem_union]; tauto]
      exact congrArg (· ∪ frontier R) b64
    rw [h1Q]
    cases b <;> ext x <;> simp only [Z, p, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, reduceIte, mem_union] <;> tauto
  have cU5 := mDh W σ hσ aBp he.compatible he.cover
  have hUK : U ⊆ K ∪ P.wR := union_subset_union
    ((image_mono (prod_mono sdiff_subset subset_rfl)).trans hFK.subset) subset_rfl
  have dPL : U ⊆ interior R := hUK.trans (union_subset hKR mDf)
  obtain ⟨_, aal2, _, _, hAf⟩ := he.ds0 hR cU5 dPL
  obtain ⟨_, _, aH8⟩ := P.mDi
    (sB owner) F hF hFi hFK htop a0V sW (hk b).1 (hk b).2.1
      (hk b).2.2.2 b (hk b).2.2.1 R (hKR.trans interior_subset)
  rw [← aoW] at aH8
  have b23 : j3 e (P.vY ∪ H) := aH8 ▸ aal2
  have bej : frontier (P.vY ∪ H) = Z ∪ N := by
    rw [← aH8, hAf, cvq]
    ext x
    simp only [Z, port, ret, mem_union]
    tauto
  have hNU : N ⊆ U := subset_union_left.trans
    (cvq.symm.subset.trans cU5.closed.frontier_subset)
  obtain ⟨sN⟩ := aal3 W σ hσ aBp
    (show (if b then (1 : ℝ) else 0) ∈ I by cases b <;> norm_num) hNU hmark
  have aal4 : Disjoint N (port (!b)) := by
    apply disjoint_left.mpr
    intro x hxN iL5
    have h0 := (hmark ⟨x, hNU hxN⟩).mp hxN
    have h1 := (f5D ⟨x, hNU hxN⟩).mp iL5
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, reduceIte] at h0 h1 <;>
      linarith
  have hNZ : Disjoint N Z := disjoint_union_right.mpr ⟨
    disjoint_left.mpr (fun _ hx hf => hf.2 (dPL (hNU hx))), aal4⟩
  have hNH := P.aal5
    (sB owner) F hF hFi hFK htop a0V sW (hk b).1 (hk b).2.1
      (hk b).2.2.2 b (hk b).2.2.1 cDT cU5.closed cvq
  exact aal6 hQ akn hH eZ7 b23 cap f5E
    kS a ha p sp cLx cLb hZ hHZ hpZ sN.isConnected sN.isCompact.isClosed
    hNZ hNH bd0 bej L g hg hgi hreal hm
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 1200000
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem oG.qSy
    {X α V : Type*} [MetricSpace X]
    [Qc V] [Qi ℝ V] [FiniteDimensional ℝ V]
    {e : α → Qa X V3} {R S E D : Set X}
    (s : oG e S) (he : j3 e R) (hR : Qe R)
    (hSR : S ⊆ interior R)
    (hn : ¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B S))
    (hE : IsClosed E) (hER : E ⊆ R)
    (Q : Qa X V3) (G : SimplicialComplex ℝ V3)
    (hDQ : D ⊆ Q.source)
    (hQ : ∀ a, (e a).symm.trans Q ∈ jz V3)
    (hCQ : S ∩ frontier E ⊆ Q.source)
    (hG : G.faces.Finite) (hGs : G.space = Q '' (S ∩ frontier E))
    (hpres : asa G.space)
    (hGc : ∀ a ∈ G.faces, a.card ≤ 2)
    (hdegree : ∀ v : G.vertices,
      (G.lJ.pZ.neighborSet v).ncard = 2)
    (mD : ∀ w ∈ G.space, ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ C : Qa V3 C3,
        w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧
        (∀ z ∈ C.source, Q.symm z ∈ interior R) ∧ C w = 0 ∧
        k7 C C.source ∧
        k7 C.symm C.target ∧
        (∀ x ∈ C.source, Q.symm x ∈ S ↔ (C x).2 = 0) ∧
        ∀ x ∈ C.source, Q.symm x ∈ frontier E ↔ (C x).1.1 = 0)
    (hmin : ∀ d : Set X × Qa X V3 × SimplicialComplex ℝ V3,
      (Nonempty (oG e d.1) ∧ d.1 ⊆ interior R ∧
        (¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B d.1)) ∧
        D ⊆ d.2.1.source ∧
        (∀ a, (e a).symm.trans d.2.1 ∈ jz V3) ∧
        d.1 ∩ frontier E ⊆ d.2.1.source ∧
        d.2.2.faces.Finite ∧ d.2.2.space = d.2.1 '' (d.1 ∩ frontier E) ∧
        asa d.2.2.space ∧
        (∀ a ∈ d.2.2.faces, a.card ≤ 2) ∧
        (∀ v : d.2.2.vertices,
          (d.2.2.lJ.pZ.neighborSet v).ncard = 2) ∧
        ∀ w ∈ d.2.2.space, ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ C : Qa V3 C3,
            w ∈ C.source ∧ C.source ⊆ O ∩ d.2.1.target ∧
            (∀ z ∈ C.source, d.2.1.symm z ∈ interior R) ∧ C w = 0 ∧
            k7 C C.source ∧
            k7 C.symm C.target ∧
            (∀ x ∈ C.source, d.2.1.symm x ∈ d.1 ↔ (C x).2 = 0) ∧
            ∀ x ∈ C.source, d.2.1.symm x ∈ frontier E ↔ (C x).1.1 = 0) →
      Nat.card (ConnectedComponents G.space) ≤
        Nat.card (ConnectedComponents d.2.2.space))
    {A B : Set P2} (hA : Qe A) (p : P2 → X)
    (hp : Qj p A) (hpi : InjOn p A) (hps : p '' A = S ∩ E)
    (dH9 : ∀ z ∈ A, p z ∈ frontier E ↔ z ∈ B)
    {n : ℕ} (L : Polygon P2 (n+3)) (hL : L.vH)
    (hLi : Function.Injective L) (hLA : L.boundary ℝ ⊆ interior A)
    {d q : Set V} (hd : c8 P2 d q) (j : V → X)
    (hj : e5 e j d) (hji : InjOn j d)
    (hjE : MapsTo j d (interior E))
    (kZ : ∀ z ∈ d, j z ∈ S ↔ z ∈ q)
    (agL : p '' L.boundary ℝ = j '' q) :
    closure L.inside ⊆ interior A \ B := by
  classical
  by_contra mJx
  have hjR : MapsTo j d (interior R) := fun z hz => interior_mono hER (hjE hz)
  obtain ⟨K,_,_,k,_,_,_,_,_,_,_,_,_,_,_,hkQ,_,_,P,hP,hPS,_,_,_,_⟩ :=
    s.aamv hR he hSR isOpen_univ (subset_univ S)
      hd j hj hji hjR kZ isOpen_interior (fun _ hx => by
        obtain ⟨z,hz,rfl⟩ := hx
        exact hjE hz)
  have cQ : Disk ×ˢ J ⊆ Disk ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    exact ⟨hz,by constructor <;> linarith [ht.1,ht.2]⟩
  have hUE : P.wR ⊆ interior E := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hP (cQ hz)).1.1
  have hUR : P.wR ⊆ interior R := hUE.trans (interior_mono hER)
  have hUF : Disjoint P.wR (frontier E) :=
    disjoint_left.mpr (fun x hx hf => hf.2 (hUE hx))
  have sW : P.map '' (Rim ×ˢ J) ⊆ S ∩ interior E := by
    rintro _ ⟨z,hz,rfl⟩
    have aP5 := cQ ⟨sphere_subset_closedBall hz.1,hz.2⟩
    exact ⟨(hPS z aP5).mpr hz.1,(hP aP5).1.1⟩
  have hcenter : p '' L.boundary ℝ = P.map '' (Rim ×ˢ {(0 : ℝ)}) := by
    rw [agL,←hkQ]
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨(z,0),⟨hz,rfl⟩,P.central z (sphere_subset_closedBall hz)⟩
    · rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨z,hz,(P.central z (sphere_subset_closedBall hz)).symm⟩
  obtain ⟨a,r,har,_,hcover,t,_,hdis,abY⟩ :=
    P.qSd s he.compatible hPS
  have cv1 (b : Bool) : P.adB b ⊆ P.wR := by
    apply subset_trans _ P.b7y
    rw [P.aZb]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have bDT (b : Bool) : s.map '' a b ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    rw [s.map_eq ⟨z,(har b).2.1 hz⟩]
    exact (s.parametrization ⟨z,(har b).2.1 hz⟩).property
  have coN (b : Bool) : (s.map '' a b) ∩ P.wR = P.aw0 b :=
    (har b).2.2.2.2.trans (har b).2.2.2.1
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have cLw (b : Bool) : ((s.map '' a b) \ P.adB b).Nonempty := by
    obtain ⟨z,hza,hzr⟩ := (har b).1.sdiff_nonempty
    refine ⟨s.map z,⟨z,hza,rfl⟩,?_⟩
    intro hc
    obtain ⟨w,hwr,hwz⟩ := (har b).2.2.2.2.subset ⟨⟨z,hza,rfl⟩,cv1 b hc⟩
    exact hzr (hsi ((har b).2.1 ((har b).1.1 hwr)) ((har b).2.1 hza) hwz ▸ hwr)
  have hboth (b : Bool) : (((s.map '' a b) ∪ P.adB b) ∩ frontier E).Nonempty := by
    obtain ⟨x,hxa,hxf⟩ := P.aaGv s hE
      (har b).1 (har b).2.1 b (har b).2.2.2.1 sW hA p hp hpi hps dH9
      L hL hLi hLA hcenter mJx
    exact ⟨x,Or.inl hxa,hxf⟩
  apply P.aaDx he hR s hSR hn hUR hUF
    (fun b => s.map '' a b) bDT coN cLw _ t hdis.symm _
    Q G hCQ hG hGs hpres hGc hdegree mD hDQ hQ hmin hboth
  · simpa only [union_comm (s.map '' a true) (s.map '' a false)] using hcover
  · simpa only [union_comm ((s.map '' a true) ∪ P.adB true)
      ((s.map '' a false) ∪ P.adB false)] using abY
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
theorem oG.aaHJ
    {X E ι : Type*} [MetricSpace X]
    [Qc E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R S T : Set X}
    (s : oG e S) (t : oG e T)
    (hR : Qe R) (he : j3 e R) (hSR : S ⊆ interior R) (hTR : T ⊆ R)
    (hn : ¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B S))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3) (hTQ : T ⊆ Q.source)
    (hpres : asa (Q '' (S ∩ T)))
    (mD : ∀ w ∈ Q '' (S ∩ T), ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ C : Qa V3 C3,
        w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧ C w = 0 ∧
        k7 C C.source ∧ k7 C.symm C.target ∧
        (∀ x ∈ C.source, Q.symm x ∈ S ↔ (C x).2 = 0) ∧
        ∀ x ∈ C.source, Q.symm x ∈ T ↔ (C x).1.1 = 0)
    {d r : Set E} (hd : c8 P2 d r) (p : E → X)
    (hp : e5 e p d) (hpi : InjOn p d)
    (hpT : p '' d ⊆ T) (hpR : p '' d ⊆ interior R)
    (kS : p '' d ∩ S = p '' r)
    (awd : Qe ((S ∩ T) \ p '' r))
    (pole : X) (egA : pole ∈ T) (bdt : pole ∉ p '' d) :
    ∃ (N : Set X) (_sN : oG e N),
      N ⊆ interior R ∧
      (¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B N)) ∧
      asa (Q '' (N ∩ T)) ∧
      N ∩ T ⊆ S ∩ T ∧
      Nat.card (ConnectedComponents ↥(Q '' (N ∩ T))) <
        Nat.card (ConnectedComponents ↥(Q '' (S ∩ T))) ∧
      ∃ V : Set X, IsOpen V ∧ N ∩ T ⊆ V ∧
        (∀ x ∈ V, x ∈ N ↔ x ∈ S) ∧
        ∀ w ∈ Q '' (N ∩ T), ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ C : Qa V3 C3,
            w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧ C w = 0 ∧
            k7 C C.source ∧ k7 C.symm C.target ∧
            (∀ x ∈ C.source, Q.symm x ∈ N ↔ (C x).2 = 0) ∧
            ∀ x ∈ C.source, Q.symm x ∈ T ↔ (C x).1.1 = 0 := by
  classical
  have f7i : p '' r ⊆ S ∩ T := by
    intro x hx
    exact ⟨(kS.symm.subset hx).2,hpT ((image_mono hd.1) hx)⟩
  have dXX : IsOpen ((Subtype.val : (S ∩ T : Set X) → X) ⁻¹' (p '' r)) := by
    have heq : (Subtype.val : (S ∩ T : Set X) → X) ⁻¹' (p '' r) =
        (Subtype.val ⁻¹' ((S ∩ T) \ p '' r))ᶜ := by
      ext x
      simp only [mem_preimage,mem_compl_iff,mem_sdiff,x.property,true_and,not_not]
    rw [heq]
    exact (awd.isClosed.preimage continuous_subtype_val).isOpen_compl
  obtain ⟨rho,hρ,hρi,hρR,hρS,e0A,e0B⟩ :=
    t.aaCd s hR he hTR hd p hp hpi hpT kS
      pole egA bdt isOpen_interior hpR dXX Q hQ hTQ
      (fun w hw => mD w ((image_mono f7i) hw))
  obtain ⟨K,P,a,q,hm,har,had,hcover,caps,hdis,abY,hNR,b,hnB⟩ :=
    s.aaEa hR he hSR hn rho hρ hρi hρR hρS
  let N : Bool → Set X := fun c => s.map '' a c ∪ P.adB c
  have coU (c : Bool) : Disjoint (P.adB c) T := by
    simpa only [uY.adB,hm] using e0A c
  have hret (c : Bool) : (s.map '' a c) ∩ P.wR = P.aw0 c :=
    (har c).2.2.2.2.trans (har c).2.2.2.1
  have hPS : ∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, P.map z ∈ S ↔ z.1 ∈ Rim := by
    simpa only [hm] using hρS
  have sW : (P.map '' (Rim ×ˢ Icc (-(1/2 : ℝ)) (1/2))) ∩ T = p '' r := by
    simpa only [hm] using e0B
  obtain ⟨_,_,blA,_,aa9⟩ := P.mES
    (fun c => s.map '' a c) had hret hcover hPS coU sW
  obtain ⟨n₀,L₀,hL₀i,hL₀,qTU⟩ := hd.bIv
  have iO5 : IsConnected r := by
    obtain ⟨H⟩ := L₀.blL hL₀ hL₀i
    exact qTU ▸ isConnected_iff_connectedSpace.mpr (H.connectedSpace_iff.mpr inferInstance)
  have aaIC := iO5.image p (hp.continuousOn.mono hd.1)
  have hprc : Qe (p '' r) := (qTU ▸ L₀.bJ6).image_of_continuousOn
    (hp.continuousOn.mono hd.1)
  have aaIE := aaIC.image Q (Q.continuousOn.mono (f7i.trans (inter_subset_right.trans hTQ)))
  have aaIF := hprc.image_of_continuousOn
    (Q.continuousOn.mono (f7i.trans (inter_subset_right.trans hTQ)))
  have qTV : Qe ((Q '' (S ∩ T)) \ Q '' (p '' r)) := by
    have heq := (Q.injOn.mono (inter_subset_right.trans hTQ) : InjOn Q (S ∩ T)).image_sdiff
      (t := p '' r)
    rw [inter_eq_right.mpr f7i] at heq
    rw [←heq]
    exact awd.image_of_continuousOn (Q.continuousOn.mono
      (sdiff_subset.trans (inter_subset_right.trans hTQ)))
  obtain ⟨n,L,hLi,hL,mKf⟩ :=
    asa.aaCT hpres
      (image_mono f7i) aaIE aaIF.isClosed qTV.isClosed
  have aaIG : Q.symm '' L.boundary ℝ = p '' r := by
    rw [mKf]
    exact Q.symm_image_image_of_subset_source (f7i.trans (inter_subset_right.trans hTQ))
  have af9 (A : Set X) : (⋃ _ : Unit, A) = A := iUnion_const A
  have ke6 (c : Bool) : Function.update (fun _ : Unit => S) () (N c) = fun _ => N c := by
    funext i
    cases i
    exact Function.update_self _ _ _
  have acg := aaBK (fun _ : Unit => S) (fun _ => s)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) () Q t.isCompact.isClosed hTQ
    (by rw [af9]; exact hpres) L hLi hL (mKf ▸ image_mono f7i)
    (by rw [af9,mKf]; exact qTV) N caps hdis
    (fun _ i hi => (hi (Subsingleton.elim i ())).elim) (by simpa only [aaIG] using blA) b
  have hcount : asa (Q '' (N b ∩ T)) ∧
      Nat.card (ConnectedComponents ↥(Q '' (N b ∩ T))) <
        Nat.card (ConnectedComponents ↥(Q '' (S ∩ T))) ∧ N b ∩ T ⊆ S ∩ T := by
    obtain ⟨hp',hlt,hs'⟩ := acg
    rw [ke6,af9,af9] at hlt
    exact ⟨by simpa only [ke6,af9] using hp',hlt,
      by simpa only [ke6,af9] using hs'⟩
  have bqs (c : Bool) : N c ⊆ S ∪ P.wR := by
    rintro x (hx | hx)
    · apply Or.inl
      apply hcover.subset
      cases c
      · exact Or.inl (Or.inr hx)
      · exact Or.inl (Or.inl hx)
    · right
      apply P.b7y
      rw [P.aZb]
      cases c
      · exact Or.inl hx
      · exact Or.inr hx
  have jXx (c : Bool) : Disjoint (N c ∩ T) P.wR := by
    apply disjoint_left.mpr
    rintro x ⟨hx,hxT⟩ hxP
    rcases hx with hx | hx
    · exact disjoint_left.mp (coU c) (P.cwi c ((hret c).subset ⟨hx,hxP⟩)) hxT
    · exact disjoint_left.mp (coU c) hx hxT
  obtain ⟨V,hV,hNV,hagree⟩ := qRk
    (fun _ : Unit => S) () (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    N (fun c => (caps c).isCompact.isClosed) hdis P.wR T aa9.isClosed
    (fun i hi => (hi (Subsingleton.elim i ())).elim) abY bqs jXx b
  simp only [ke6,af9] at hNV hagree
  exact ⟨N b,caps b,hNR b,hnB,hcount.1,hcount.2.2,hcount.2.1,V,hV,hNV,hagree,
    aaC1 Q hTQ hV hNV hagree mD⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "CY" => sphere (0 : Fin 2 → ℝ) 1
theorem aiV.aaIa
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ (W : (CY × J) ≃ₜ ↥(E ∩ D))
      (_hends : ∀ z, (W z : X) ∈ frontier R ↔ (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1)
      (a : Bool → sphere (0 : ι → ℝ) 1)
      (_hlabel : ∀ (s : Bool) (y : CY),
        (W (y,⟨if s then 1 else -1,by cases s <;> norm_num⟩) : X).1 = a s)
      (side : Bool),
    let B := (fun z => (W z : X)) ''
      {z : CY × J | if side then 0 ≤ (z.2 : ℝ) else (z.2 : ℝ) ≤ 0}
    let A := {x : X | x ∈ E ∩ frontier R ∧ x.1 = a side}
    ∃ F : C(↥(A ∪ B),(κ → ℝ) ⧸ L.toAddSubgroup), Function.Injective F ∧
      (∀ x : A, F ⟨x,Or.inl x.property⟩ = x.val.2) ∧
      F.Homotopic ⟨fun x => x.val.2,continuous_snd.comp continuous_subtype_val⟩ ∧
      ∃ H : (CY × I) ≃ₜ B,
        (∀ z : CY × I, ∃ w : CY × J, w.1 = z.1 ∧
          (w.2 : ℝ) = (if side then 1 - (z.2 : ℝ) else (z.2 : ℝ) - 1) ∧
          (H z : X) = W w) ∧
        ∃ v : C(CY,κ → ℝ), Function.Injective v ∧ (∀ y, ‖v y‖ = (3/2 : ℝ)) ∧
          (∀ y, (QuotientAddGroup.mk (v y) : (κ → ℝ) ⧸ L.toAddSubgroup) = (H (y,0) : X).2) ∧
          (∀ z : CY × I, F ⟨H z,Or.inr (H z).property⟩ =
            QuotientAddGroup.mk ((1 - (z.2 : ℝ)/2) • v z.1)) ∧
          range F = ((QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
            Metric.ball 0 (3/4))ᶜ := by
  classical
  intro X R E W rP a agN side B A
  obtain ⟨B',hB',hBT,H,hHr,_,aae⟩ := aaFF W rP side
  have mKc : B' = B := aaIb W H side aae
  let HB : (CY × I) ≃ₜ B := H.trans (Homeomorph.setCongr mKc)
  have hBc : IsClosed B := mKc ▸ hB'
  have hBsub : B ⊆ E ∩ D := mKc ▸ hBT
  have hHB : ∀ z, (HB z : X) ∈ frontier R ↔ (z.2 : ℝ) = 0 := hHr
  have qTH : ∀ z : CY × I, ∃ w : CY × J, w.1 = z.1 ∧
      (w.2 : ℝ) = (if side then 1 - (z.2 : ℝ) else (z.2 : ℝ) - 1) ∧
      (HB z : X) = W w := aae
  obtain ⟨a',F,hFi,hFA,_,dgv,ha',v,hvi,hvn,hv,hFv,dbD⟩ :=
    b.aaF7 he hdim hi hBc hBsub HB hHB
  have haa : a' = a side := by
    apply Subtype.ext
    obtain ⟨y,hy⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one :
      (sphere (0 : Fin 2 → ℝ) 1).Nonempty)
    have hh := aaIc W HB side qTH ⟨y,hy⟩
    exact (ha' ⟨y,hy⟩).symm.trans ((congrArg Prod.fst hh).trans (agN side ⟨y,hy⟩))
  let A' := {x : X | x ∈ E ∩ frontier R ∧ x.1 = a'.val}
  have hset : A' ∪ B = A ∪ B := by simp only [A',haa,A]
  let K : ↥(A ∪ B) ≃ₜ ↥(A' ∪ B) := Homeomorph.setCongr hset.symm
  let G : C(↥(A ∪ B),(κ → ℝ) ⧸ L.toAddSubgroup) := F.comp ⟨K,K.continuous⟩
  refine ⟨G,hFi.comp K.injective,?_,?_,HB,qTH,v,hvi,hvn,hv,?_,?_⟩
  · intro x
    have hx : (x : X) ∈ A' := by simpa only [A',haa,A] using x.property
    exact hFA ⟨x,hx⟩
  · exact dgv.comp (ContinuousMap.Homotopic.refl ⟨K,K.continuous⟩)
  · intro z
    exact hFv z
  · change range ((F : ↥(A' ∪ B) → _) ∘ K) = _
    rw [range_comp,K.surjective.range_eq,image_univ]
    exact dbD
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "T3" => (V2 × ℝ)
theorem uY.aaJS
    {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qa X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1))))
    (Q : Qa X V3)
    (hQ : ∀ i,(e i).symm.trans Q ∈ jz V3)
    {z : T3} (hz : z ∈ D2 ×ˢ Ioo (-1 : ℝ) 1) (hzQ : P.map z ∈ Q.source) :
    ∃ (q : V3 → T3) (U : Set V3) (O : Set X),
      IsOpen U ∧ k7 q U ∧
      IsOpen O ∧ P.map z ∈ O ∧ O ⊆ Q.source ∧ Q '' O ⊆ U ∧
      (∀ x ∈ O ∩ R,q (Q x) ∈ D2 ×ˢ I ∧ P.map (q (Q x)) = x) ∧
      ∀ w ∈ D2 ×ˢ I,P.map w ∈ O → q (Q (P.map w)) = w := by
  classical
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ :=
    (arl (ι := Fin 2)).prod
      (aa2 (by norm_num : (-1 : ℝ) < 1))
  have hzK : z ∈ K.space := hKs.symm.subset ⟨hz.1,Ioo_subset_Icc_self hz.2⟩
  have hPK : e5 e P.map K.space := hKs.symm ▸ P.polyhedral
  obtain ⟨N,W,hN,hNK,hW,hzW,hWN,hNQ,aae⟩ :=
    hPK.eBY K hK Q hQ ⟨z,hzK⟩ hzQ
  have hzi : z ∈ N.space := hWN ⟨⟨z,hzK⟩,hzW,rfl⟩
  have hci : InjOn (Q ∘ P.map) N.space := by
    intro x hx y hy hxy
    exact P.injective (hKs.subset (hNK hx)) (hKs.subset (hNK hy))
      (Q.injOn (hNQ hx) (hNQ hy) hxy)
  obtain ⟨H,hH,anh⟩ := aae.akI hci
  obtain ⟨r,hr,aDn⟩ := hH.symm
  have cAE (x : T3) (hx : x ∈ N.space) : r (Q (P.map x)) = x := by
    have hh := aDn (H ⟨x,hx⟩)
    rw [H.symm_apply_apply] at hh
    simpa only [anh,Function.comp_apply] using hh.symm
  obtain ⟨q,U,hU,hQU,hq,hqr⟩ := hr.dYf
  have cph (x : T3) (hx : x ∈ N.space) : q (Q (P.map x)) = x :=
    (hqr ⟨x,hx,rfl⟩).trans (cAE x hx)
  let f : K.space → R := fun x => ⟨P.map x,P.inside (hKs.subset x.property)⟩
  have hfi : IsEmbedding f := by
    apply IsEmbedding.codRestrict
    rw [hKs]
    exact P.embedding.isEmbedding
  let V : Set K.space := W ∩ {x | (x : T3).2 ∈ Ioo (-1 : ℝ) 1}
  have hV : IsOpen V := hW.inter (isOpen_Ioo.preimage
    (continuous_snd.comp continuous_subtype_val))
  have cpi : f '' V ⊆ (Subtype.val : R → X) ⁻¹' (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,⟨(hKs.subset x.property).1,hx.2⟩,rfl⟩
  have hrange : (Subtype.val : R → X) ⁻¹' (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1)) ⊆ range f := by
    rintro x ⟨w,hw,hwx⟩
    exact ⟨⟨w,hKs.symm.subset ⟨hw.1,Ioo_subset_Icc_self hw.2⟩⟩,Subtype.ext hwx⟩
  have hFV : IsOpen (f '' V) := hfi.isInducing.df1 hV hopen cpi hrange
  obtain ⟨O₀,hO₀,bnl⟩ := isOpen_induced_iff.mp hFV
  have hzO₀ : P.map z ∈ O₀ := by
    change (f ⟨z,hzK⟩) ∈ (Subtype.val : R → X) ⁻¹' O₀
    rw [bnl]
    exact ⟨⟨z,hzK⟩,⟨hzW,hz.2⟩,rfl⟩
  let O := O₀ ∩ (Q.source ∩ Q ⁻¹' U)
  have hO : IsOpen O := hO₀.inter (Q.isOpen_inter_preimage hU)
  have hzO : P.map z ∈ O := ⟨hzO₀,hzQ,hQU ⟨z,hzi,rfl⟩⟩
  have hOR (x : X) (hx : x ∈ O ∩ R) :
      q (Q x) ∈ D2 ×ˢ I ∧ P.map (q (Q x)) = x := by
    have hxV : (⟨x,hx.2⟩ : R) ∈ f '' V := by
      rw [←bnl]
      exact hx.1.1
    obtain ⟨y,hy,hyx⟩ := hxV
    have hyv : P.map y = x := congrArg Subtype.val hyx
    rw [←hyv,cph y (hWN ⟨y,hy.1,rfl⟩)]
    exact ⟨hKs.subset y.property,rfl⟩
  refine ⟨q,U,O,hU,hq,hO,hzO,fun x hx => hx.2.1,?_,hOR,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.2.2
  · intro w hw hwO
    have hh := hOR (P.map w) ⟨hwO,P.inside hw⟩
    exact P.injective hh.1 hw hh.2
theorem uY.qR9
    {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qa X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1))))
    (Q : Qa X V3)
    (hQ : ∀ i,(e i).symm.trans Q ∈ jz V3)
    {z : T3} (hz : z ∈ D2 ×ˢ Ioo (-1 : ℝ) 1) (hzQ : P.map z ∈ Q.source) :
    ∃ (f : V3 → ℝ) (U : Set V3) (O : Set X),
      IsOpen U ∧ k7 f U ∧
      IsOpen O ∧ P.map z ∈ O ∧ O ⊆ Q.source ∧ Q '' O ⊆ U ∧
      (∀ t ∈ I, ∀ x ∈ O,
        x ∈ (fun u : V2 => P.map (u,t)) '' D2 ↔ x ∈ R ∧ f (Q x) = t) ∧
      ∀ w ∈ D2 ×ˢ I,P.map w ∈ O → f (Q (P.map w)) = w.2 := by
  obtain ⟨q,U,O,hU,hq,hO,hzO,hOQ,hQU,hleft,hright⟩ :=
    P.aaJS hopen Q hQ hz hzQ
  let f : V3 → ℝ := fun y => (q y).2
  have hf : k7 f U := by
    have hh := (adV
      (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap isOpen_univ).comp hq
    simpa [f,Function.comp_def] using hh
  refine ⟨f,U,O,hU,hf,hO,hzO,hOQ,hQU,?_,?_⟩
  · intro t ht x hx
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨P.inside ⟨hu,ht⟩,congrArg Prod.snd (hright (u,t) ⟨hu,ht⟩ hx)⟩
    · rintro ⟨hxR,hxt⟩
      obtain ⟨bkF,hqx⟩ := hleft x ⟨hx,hxR⟩
      refine ⟨(q (Q x)).1,bkF.1,?_⟩
      change (q (Q x)).2 = t at hxt
      simpa only [←hxt,Prod.eta] using hqx
  · intro w hw hwO
    exact congrArg Prod.snd (hright w hw hwO)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.mKr
    {X F ι : Type*} [Qb X]
    [Qc F] [Qi ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S)
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {d q : Set F} (hd : c8 P2 d q)
    (p : F → X) (hp : e5 e p d) (hpi : InjOn p d)
    (hpS : p '' d ⊆ S) (hout : (S \ p '' d).Nonempty) :
    ∃ k r : Set V3, c8 P2 k r ∧ k ⊆ Sphere ∧
      e5 e s.map k ∧ InjOn s.map k ∧
      s.map '' k = S \ (p '' d \ p '' q) ∧ s.map '' r = p '' q := by
  classical
  let g : F → V3 := fun z => if hz : z ∈ d then
    s.parametrization.symm ⟨p z,hpS ⟨z,hz,rfl⟩⟩ else 0
  have ag6 (z : d) : g z = (s.parametrization.symm ⟨p z,hpS ⟨z,z.property,rfl⟩⟩ : V3) := by
    simp only [g,dif_pos z.property]
  have hgc : Qj g d := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (s.parametrization.symm.continuous.comp
      (hp.continuousOn.domRestrict.subtype_mk (fun z => hpS ⟨z,z.property,rfl⟩)))
    convert h using 1
    funext z
    exact ag6 z
  have hgS : MapsTo g d Sphere := by
    intro z hz
    rw [ag6 ⟨z,hz⟩]
    exact (s.parametrization.symm ⟨p z,hpS ⟨z,hz,rfl⟩⟩).property
  have hvalue (z : F) (hz : z ∈ d) : s.map (g z) = p z := by
    rw [ag6 ⟨z,hz⟩,s.map_eq,s.parametrization.apply_symm_apply]
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have hsd : s.map '' Sphere = S := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rw [s.map_eq ⟨z,hz⟩]
      exact (s.parametrization ⟨z,hz⟩).property
    · intro x hx
      exact ⟨s.parametrization.symm ⟨x,hx⟩,(s.parametrization.symm ⟨x,hx⟩).property,
        by rw [s.map_eq,s.parametrization.apply_symm_apply]⟩
  have hcomp : e5 e (s.map ∘ g) d := hp.congr (fun z hz => (hvalue z hz).symm)
  have hg : fF g d := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hd
    rw [←hKs]
    exact s.afd.a4T he hsi K hK
      (hgc.mono hKs.subset) (fun z hz => hgS (hKs.subset hz)) (hKs.symm ▸ hcomp)
  have hgi : InjOn g d := by
    intro x hx y hy hxy
    exact hpi hx hy ((hvalue x hx).symm.trans ((congrArg s.map hxy).trans (hvalue y hy)))
  have himage (Z : Set F) (hZ : Z ⊆ d) : s.map '' (g '' Z) = p '' Z := by
    rw [image_image]
    exact image_congr (fun z hz => hvalue z (hZ hz))
  have hgd : g '' d ⊆ Sphere := image_subset_iff.mpr hgS
  have hgr : g '' q ⊆ g '' d := image_mono hd.1
  have bOA : (Sphere \ g '' d).Nonempty := by
    obtain ⟨x,hx,hxn⟩ := hout
    obtain ⟨z,hz,rfl⟩ := hsd.symm.subset hx
    exact ⟨z,hz,fun h => hxn ((himage d subset_rfl).subset ⟨z,h,rfl⟩)⟩
  have hk := (arl (ι := Fin 3)).cc1
    (by simp) (hd.image hg hgi) hgd bOA
  let k := Sphere \ (g '' d \ g '' q)
  have hkS : k ⊆ Sphere := sdiff_subset
  have hsk : e5 e s.map k := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hk
    change e5 e s.map (Sphere \ (g '' d \ g '' q))
    rw [←hKs]
    exact s.afd.restrict_finite K hK (hKs.subset.trans hkS)
  refine ⟨k,g '' q,hk,hkS,hsk,hsi.mono hkS,?_,himage q hd.1⟩
  change s.map '' (Sphere \ (g '' d \ g '' q)) = S \ (p '' d \ p '' q)
  rw [hsi.image_sdiff_subset (sdiff_subset.trans hgd),hsd,
    (hsi.mono hgd).image_sdiff_subset hgr,himage d subset_rfl,himage q hd.1]
theorem qUo
    {X : Type*} {S Q T A r : Set X}
    (hrA : r ⊆ A) (hAT : A ⊆ T) (hTQ : T ⊆ Q) (kS : Q ∩ S = A) :
    (S \ (A \ r)) ∩ (T \ (A \ r)) = r ∧
    Q ∩ ((S \ (A \ r)) ∪ (T \ (A \ r))) = T \ (A \ r) ∧
    S = (((S \ (A \ r)) ∪ (T \ (A \ r))) \ ((T \ (A \ r)) \ r)) ∪
      (T \ ((T \ (A \ r)) \ r)) := by
  have hAS : A ⊆ S := kS.symm.subset.trans inter_subset_right
  have hST : S ∩ T = A := by
    ext x
    constructor
    · intro hx
      exact kS.subset ⟨hTQ hx.2,hx.1⟩
    · intro hx
      exact ⟨hAS hx,hAT hx⟩
  refine ⟨?_,?_,?_⟩
  · ext x
    have hst : x ∈ S ∧ x ∈ T ↔ x ∈ A := Set.ext_iff.mp hST x
    have hr := @hrA x
    have haS := @hAS x
    have haT := @hAT x
    simp only [mem_inter_iff,mem_sdiff]
    tauto
  · ext x
    have hqs : x ∈ Q ∧ x ∈ S ↔ x ∈ A := Set.ext_iff.mp kS x
    have htq := @hTQ x
    have hat := @hAT x
    simp only [mem_inter_iff,mem_union,mem_sdiff]
    tauto
  · ext x
    have hst : x ∈ S ∧ x ∈ T ↔ x ∈ A := Set.ext_iff.mp hST x
    have hr := @hrA x
    have haS := @hAS x
    have haT := @hAT x
    simp only [mem_union,mem_sdiff]
    tauto
theorem oG.qSq
    {X F ι : Type*} [Qb X] [T2Space X]
    [Qc F] [Qi ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3} {S Q T : Set X}
    (s : oG e S) (u : adW e Q T)
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {d q : Set F} (hd : c8 P2 d q)
    (p : F → X) (hp : e5 e p d) (hpi : InjOn p d)
    (kS : Q ∩ S = p '' d) (hdT : p '' d ⊆ T)
    (bYQ : (S \ p '' d).Nonempty) (bpp : (T \ p '' d).Nonempty) :
    ∃ (f g : V3 → X) (k r c b : Set V3),
      c8 P2 k r ∧ c8 P2 c b ∧
      e5 e f k ∧ e5 e g c ∧
      InjOn f k ∧ InjOn g c ∧
      f '' k = S \ (p '' d \ p '' q) ∧ g '' c = T \ (p '' d \ p '' q) ∧
      f '' r = p '' q ∧ g '' b = p '' q ∧
      Nonempty (oG e ((S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q)))) ∧
      Q ∩ ((S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q))) = T \ (p '' d \ p '' q) := by
  obtain ⟨t⟩ := u.dYb
  obtain ⟨k,r,hk,_,hfk,hfi,aNM,e1e⟩ := s.mKr
    he hd p hp hpi (kS.symm.subset.trans inter_subset_right) bYQ
  obtain ⟨c,b,hc,_,hgc,hgi,ax9,dtx⟩ := t.mKr
    he hd p hp hpi hdT bpp
  obtain ⟨nZ,gR9,_⟩ := qUo (image_mono hd.1) hdT u.aoY kS
  have hsg : (s.map '' k) ∩ (t.map '' c) = s.map '' r := by
    rw [aNM,ax9,e1e]
    exact nZ
  have hnew := dO.Annuli.mKE he hk hc hfk hgc hfi hgi
    (e1e.trans dtx.symm) hsg
  rw [aNM,ax9] at hnew
  exact ⟨s.map,t.map,k,r,c,b,hk,hc,hfk,hgc,hfi,hgi,aNM,ax9,e1e,dtx,hnew,gR9⟩
theorem oG.aaEK
    {X F ι : Type*} [MetricSpace X]
    [Qc F] [Qi ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3} {R S Q T : Set X}
    (s : oG e S) (he : j3 e R) (hR : Qe R)
    (u : adW e Q T) (hQR : Q ⊆ interior R) (hSR : S ⊆ interior R)
    {d q : Set F} (hd : c8 P2 d q)
    (p : F → X) (hp : e5 e p d) (hpi : InjOn p d)
    (kS : Q ∩ S = p '' d) (hdT : p '' d ⊆ T)
    (bYQ : (S \ p '' d).Nonempty) (bpp : (T \ p '' d).Nonempty)
    (gR2 : ¬∃ B, B ⊆ R ∧ Nonempty (adW e B S)) :
    Nonempty (oG e ((S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q)))) ∧
      Q ∩ ((S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q))) = T \ (p '' d \ p '' q) ∧
      ¬∃ B, B ⊆ R ∧ Nonempty (adW e B
        ((S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q)))) := by
  obtain ⟨f,g,k,r,c,b,_,hc,_,hgc,_,hgi,_,ax9,_,dtx,hnew,gR9⟩ :=
    s.qSq u he.compatible hd p hp hpi kS hdT bYQ bpp
  have df0 : (S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q)) ⊆ interior R :=
    union_subset (sdiff_subset.trans hSR) (sdiff_subset.trans (u.aoY.trans hQR))
  have aaJO : (((S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q))) \ g '' c).Nonempty := by
    rw [ax9]
    obtain ⟨x,hxS,hxn⟩ := bYQ
    refine ⟨x,Or.inl ⟨hxS,fun h => hxn h.1⟩,?_⟩
    intro hx
    exact hxn (kS.subset ⟨u.aoY hx.1,hxS⟩)
  have gR8 : (T \ g '' c).Nonempty := by
    rw [ax9]
    obtain ⟨z,hzd,hzq⟩ := hd.sdiff_nonempty
    have hpz : p z ∈ p '' d := ⟨z,hzd,rfl⟩
    have hpzq : p z ∉ p '' q := by
      rintro ⟨w,hw,hwz⟩
      exact hzq (hpi (hd.1 hw) hzd hwz ▸ hw)
    exact ⟨p z,hdT hpz,fun h => h.2 ⟨hpz,hpzq⟩⟩
  obtain ⟨_,_,wL⟩ := qUo (image_mono hd.1) hdT u.aoY kS
  refine ⟨hnew,gR9,?_⟩
  exact s.aaDo he hR u (hQR.trans interior_subset) df0
    hc g hgc hgi (by rw [ax9]; exact gR9) (by rw [ax9]; exact sdiff_subset)
    aaJO gR8 (by rw [ax9,dtx]; exact wL) gR2
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
theorem aiV.aaJF
    {ι κ α Y : Type*} [Fintype ι] [Fintype κ]
    [TopologicalSpace Y] [ConnectedSpace Y] [Nonempty Y] [CompactSpace Y]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ (W : (Y × J) ≃ₜ ↥(E ∩ D))
      (_hends : ∀ z, (W z : X) ∈ frontier R ↔ (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1)
      {S : Set X} {A U C : Set P2} {f : P2 → X},
      (fun z => (W z : X)) '' {z | (z.2 : ℝ) = 0} ⊆ S →
      c8 P2 A (U ∪ C) →
      c8 ℝ U (U ∩ C) →
      ContinuousOn f A → InjOn f A →
      f '' A ∩ S = f '' C → f '' A ∩ frontier E = f '' U →
      ∃ a : Bool → sphere (0 : ι → ℝ) 1, Function.Bijective a ∧
        (∀ side y, (W (y,⟨if side then 1 else -1,by cases side <;> norm_num⟩) : X).1 = a side) ∧
        ∃ side : Bool, f '' U ⊆
          {x : X | x ∈ E ∩ frontier R ∧ x.1 = a side} ∪
          (fun z => (W z : X)) ''
            {z : Y × J | if side then 0 ≤ (z.2 : ℝ) else (z.2 : ℝ) ≤ 0} := by
  intro X R E W rP S A U C f lP hA hU hf hfi hS cW
  have hUA : U ⊆ A := fun x hx => hA.1 (Or.inl hx)
  have hCA : C ⊆ A := fun x hx => hA.1 (Or.inr hx)
  have hfU : MapsTo f U (frontier E) := fun x hx =>
    (cW.symm.subset ⟨x,hx,rfl⟩).2
  have hfree : Disjoint (f '' (U \ (U ∩ C)))
      ((fun z => (W z : X)) '' {z | (z.2 : ℝ) = 0}) := by
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hx
    obtain ⟨w,hw,hwz⟩ := hS.subset ⟨⟨z,hUA hz.1,rfl⟩,lP hx⟩
    have heq : w = z := hfi (hCA hw) (hUA hz.1) hwz
    exact hz.2 ⟨hz.1,heq ▸ hw⟩
  obtain ⟨a,ha,hl,_,_,_,ao6⟩ := b.aaHe
    he hdim hi W rP
  obtain ⟨side,kH⟩ := ao6 U (U ∩ C) hU f (hf.mono hUA) hfU hfree
  exact ⟨a,ha,hl,side,kH⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aaFJ
    {X : Type*} [Qb X] {I M O C₀ C₁ : Set X}
    (hI : IsClosed I) (hM : IsClosed M) (hO : IsClosed O)
    (hIM : I ∩ M = C₀) (hMO : M ∩ O = C₁) (hIO : Disjoint I O)
    {U q : Set P2} (hU : c8 ℝ U q)
    {f : P2 → X} (hf : Qj f U)
    (hcover : MapsTo f U ((I ∪ M) ∪ O))
    (hfree : Disjoint (f '' (U \ q)) (C₀ ∪ C₁))
    (mJe : (f '' U ∩ I).Nonempty) (mJf : (f '' U ∩ O).Nonempty) :
    f '' U ⊆ M := by
  have fZP : I ∩ (M ∪ O) = C₀ := by
    rw [inter_union_distrib_left, hIM, disjoint_iff_inter_eq_empty.mp hIO, union_empty]
  have aaFK : (I ∪ M) ∩ O = C₁ := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hIO, empty_union, hMO]
  have hright : f '' U ⊆ M ∪ O := by
    rcases mJg hI (hM.union hO) fZP hU hf
      (fun x hx => by simpa only [union_assoc] using hcover hx)
      (hfree.mono_right subset_union_left) with h | h
    · obtain ⟨x, hx, xQ⟩ := mJf
      exact (disjoint_left.mp hIO (h hx) xQ).elim
    · exact h
  have hleft : f '' U ⊆ I ∪ M := by
    rcases mJg (hI.union hM) hO aaFK hU hf
      hcover (hfree.mono_right subset_union_right) with h | h
    · exact h
    · obtain ⟨x, hx, hxI⟩ := mJe
      exact (disjoint_left.mp hIO hxI (h hx)).elim
  intro x hx
  rcases hleft hx with hxI | hxM
  · rcases hright hx with hxM | xQ
    · exact hxM
    · exact (disjoint_left.mp hIO hxI xQ).elim
  · exact hxM
theorem aiV.qSO
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) (Fin 3 → ℝ)}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (p : P2 → lY ι κ L)
    (hp : Qj p Ann) (hpi : InjOn p Ann)
    (cW : p '' Ann ⊆ frontier D)
    (kL : frontier D ∩ interior (p7 ι κ L) ⊆ p '' Ann)
    (hint : p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
      interior (p7 ι κ L))
    (rP : ∀ z : Ann, p z ∈ frontier (p7 ι κ L) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    {m n : ℕ} (P : Polygon P2 (m+3)) (Q : Polygon P2 (n+3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hQ : Q.vH) (hQi : Function.Injective Q)
    (hPd : ∀ z ∈ P.boundary ℝ, -1 < depth 8 z ∧ depth 8 z < 1)
    (hQd : ∀ z ∈ Q.boundary ℝ, -1 < depth 8 z ∧ depth 8 z < 1)
    (beB : dO.aeD 8 1 ⊆ P.inside)
    (ake : closure P.inside ⊆ Q.inside)
    {U q : Set P2} (hU : c8 ℝ U q)
    {f : P2 → lY ι κ L} (hf : Qj f U)
    (hfE : MapsTo f U (frontier (closure (p7 ι κ L \ D))))
    (hfree : Disjoint (f '' (U \ q)) (p '' P.boundary ℝ ∪ p '' Q.boundary ℝ))
    (kez : (f '' U ∩ p '' P.boundary ℝ).Nonempty)
    (keA : (f '' U ∩ p '' Q.boundary ℝ).Nonempty) :
    f '' U ⊆ p '' (closure Q.inside \ P.inside) ∧
      f '' U ⊆ interior (p7 ι κ L) := by
  classical
  let X := lY ι κ L
  let R := p7 ι κ L
  let E := closure (R \ D)
  let I := Ann ∩ closure P.inside
  let M := closure Q.inside \ P.inside
  let O := Ann \ Q.inside
  obtain ⟨hIc,hMc,hOc,hcov,hIM,hMO,hIO,hId,hMd,hOd⟩ :=
    mI1 P Q hP hPi hQ hQi hPd hQd beB ake
  change IsCompact I at hIc
  change IsCompact M at hMc
  change IsCompact O at hOc
  have hIA : I ⊆ Ann := inter_subset_left
  have hOA : O ⊆ Ann := sdiff_subset
  have hMA : M ⊆ Ann := fun z hz => arO.mpr
    ⟨(hMd z hz).1.le,(hMd z hz).2.le⟩
  have hT : p '' Ann = E ∩ D :=
    (f67 p hp cW kL hint rP).trans
      (he.e1l b.ball.isCompact.isClosed b.a0c
        b.ball.aJn).symm
  have hcover : (E ∩ frontier R) ∪ (p '' Ann) = frontier E := by
    obtain ⟨_,_,_,kS,_,_,hfr⟩ := b.bQQ he hdim hi
    rw [hT,hfr,←kS]
    exact union_comm _ _
  obtain ⟨a,ha,hl⟩ := b.aaFL he hdim hi p hp hpi
    cW kL hint rP
  let A : Bool → Set X := fun side => {x | x ∈ E ∩ frontier R ∧ x.1 = a side}
  have hAc : ∀ side, IsClosed (A side) := fun side =>
    (isClosed_closure.inter isClosed_frontier).inter
      (isClosed_eq continuous_fst continuous_const)
  have aSX : Disjoint (A true) (A false) := by
    apply disjoint_left.mpr
    intro x ht hf
    have hh : a true = a false := Subtype.ext (ht.2.symm.trans hf.2)
    exact Bool.noConfusion (ha.1 hh)
  have aaFM : A true ∪ A false = E ∩ frontier R := by
    apply Subset.antisymm (union_subset (fun _ h => h.1) (fun _ h => h.1))
    intro x hx
    have hx1 : x.1 ∈ sphere (0 : ι → ℝ) 1 := by
      have hh := hx.2
      change x ∈ frontier (closedBall (0 : ι → ℝ) 1 ×ˢ univ) at hh
      rw [frontier_prod_univ_eq,frontier_closedBall _ one_ne_zero] at hh
      exact hh.1
    obtain ⟨side,hs⟩ := ha.2 ⟨x.1,hx1⟩
    have hs' : x.1 = a side := (congrArg Subtype.val hs).symm
    cases side
    · exact Or.inr ⟨hx,hs'⟩
    · exact Or.inl ⟨hx,hs'⟩
  have j6 : ∀ side z, z ∈ Ann → p z ∈ A side →
      depth 8 z = (if side then 1 else -1) := by
    intro side z hz hx
    rcases (rP ⟨z,hz⟩).mp hx.1.2 with hm | hpz
    · have hh : a false = a side := Subtype.ext ((hl false ⟨z,hz⟩ hm).symm.trans hx.2)
      have hs := ha.1 hh
      subst side
      exact hm
    · have hh : a true = a side := Subtype.ext ((hl true ⟨z,hz⟩ hpz).symm.trans hx.2)
      have hs := ha.1 hh
      subst side
      exact hpz
  have hMI : Disjoint (p '' M) (A true ∪ A false) := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ (hx | hx)
    · have hh := j6 true z (hMA hz) hx
      exact (ne_of_lt (hMd z hz).2) hh
    · have hh := j6 false z (hMA hz) hx
      exact (ne_of_gt (hMd z hz).1) hh
  have hIF : Disjoint (p '' I) (A false) := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hx
    exact (ne_of_gt (hId z hz)) (j6 false z (hIA hz) hx)
  have hOT : Disjoint (p '' O) (A true) := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hx
    exact (ne_of_lt (hOd z hz)) (j6 true z (hOA hz) hx)
  have ftL : ∀ {s t : Set P2}, s ⊆ Ann → t ⊆ Ann →
      p '' s ∩ p '' t = p '' (s ∩ t) := by
    intro s t hs ht
    apply Subset.antisymm
    · rintro x ⟨⟨z,hz,rfl⟩,w,hw,hwz⟩
      have hh := hpi (ht hw) (hs hz) hwz
      exact ⟨z,⟨hz,hh ▸ hw⟩,rfl⟩
    · rintro x ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz.1,rfl⟩,z,hz.2,rfl⟩
  have hleft : (A true ∪ p '' I) ∩ (p '' M) = p '' P.boundary ℝ := by
    rw [union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp (hMI.mono_right subset_union_left).symm,
      empty_union,ftL hIA hMA,hIM]
  have hright : (p '' M) ∩ (A false ∪ p '' O) = p '' Q.boundary ℝ := by
    rw [inter_union_distrib_left,
      disjoint_iff_inter_eq_empty.mp (hMI.mono_right subset_union_right),
      empty_union,ftL hMA hOA,hMO]
  have hdis : Disjoint (A true ∪ p '' I) (A false ∪ p '' O) := by
    refine disjoint_left.mpr ?_
    rintro x (hx | hx) (hy | hy)
    · exact disjoint_left.mp aSX hx hy
    · exact disjoint_left.mp hOT hy hx
    · exact disjoint_left.mp hIF hx hy
    · have hh : x ∈ p '' (I ∩ O) := (ftL hIA hOA).subset ⟨hx,hy⟩
      rcases hh with ⟨z,hz,_⟩
      exact disjoint_left.mp hIO hz.1 hz.2
  have hcov' : ((A true ∪ p '' I) ∪ p '' M) ∪ (A false ∪ p '' O) = frontier E := by
    calc
      _ = (A true ∪ A false) ∪ p '' ((I ∪ M) ∪ O) := by
        simp only [image_union]
        ext x
        simp only [mem_union]
        tauto
      _ = frontier E := by rw [hcov,aaFM,hcover]
  have hsub : f '' U ⊆ p '' M := aaFJ
    ((hAc true).union (hIc.image_of_continuousOn (hp.mono hIA)).isClosed)
    (hMc.image_of_continuousOn (hp.mono hMA)).isClosed
    ((hAc false).union (hOc.image_of_continuousOn (hp.mono hOA)).isClosed)
    hleft hright hdis hU hf (fun z hz => hcov'.symm.subset (hfE hz)) hfree
    (by obtain ⟨x,hx,hxp⟩ := kez
        exact ⟨x,hx,(hleft.symm.subset hxp).1⟩)
    (by obtain ⟨x,hx,hxq⟩ := keA
        exact ⟨x,hx,(hright.symm.subset hxq).2⟩)
  exact ⟨hsub,fun x hx => by
    obtain ⟨z,hz,rfl⟩ := hsub hx
    exact hint ⟨z,hMd z hz,rfl⟩⟩
theorem aiV.aaFN
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) (Fin 3 → ℝ)}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (p : P2 → lY ι κ L)
    (hp : Qj p Ann) (hpi : InjOn p Ann)
    (cW : p '' Ann ⊆ frontier D)
    (kL : frontier D ∩ interior (p7 ι κ L) ⊆ p '' Ann)
    (hint : p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
      interior (p7 ι κ L))
    (rP : ∀ z : Ann, p z ∈ frontier (p7 ι κ L) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    {m n : ℕ} (P : Polygon P2 (m+3)) (Q : Polygon P2 (n+3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hQ : Q.vH) (hQi : Function.Injective Q)
    (hPd : ∀ z ∈ P.boundary ℝ, -1 < depth 8 z ∧ depth 8 z < 1)
    (hQd : ∀ z ∈ Q.boundary ℝ, -1 < depth 8 z ∧ depth 8 z < 1)
    (mJh : dO.aeD 8 1 ⊆ P.inside)
    (mJi : dO.aeD 8 1 ⊆ Q.inside)
    (hdis : Disjoint (P.boundary ℝ) (Q.boundary ℝ))
    {S : Set (lY ι κ L)} {A U C : Set P2}
    {f : P2 → lY ι κ L}
    (kS : p '' P.boundary ℝ ∪ p '' Q.boundary ℝ ⊆ S)
    (hA : c8 P2 A (U ∪ C))
    (hU : c8 ℝ U (U ∩ C))
    (hf : Qj f A) (hfi : InjOn f A)
    (hS : f '' A ∩ S = f '' C)
    (hfE : f '' A ∩ frontier (closure (p7 ι κ L \ D)) = f '' U)
    (kez : (f '' U ∩ p '' P.boundary ℝ).Nonempty)
    (keA : (f '' U ∩ p '' Q.boundary ℝ).Nonempty) :
    f '' U ⊆ interior (p7 ι κ L) ∧
      f '' U ⊆ closure (p7 ι κ L \ D) ∩ D := by
  have hUA : U ⊆ A := fun x hx => hA.1 (Or.inl hx)
  have hCA : C ⊆ A := fun x hx => hA.1 (Or.inr hx)
  have hfU : MapsTo f U (frontier (closure (p7 ι κ L \ D))) :=
    fun x hx => (hfE.symm.subset ⟨x,hx,rfl⟩).2
  have hfree : Disjoint (f '' (U \ (U ∩ C)))
      (p '' P.boundary ℝ ∪ p '' Q.boundary ℝ) := by
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hx
    obtain ⟨w,hw,hwz⟩ := hS.subset ⟨⟨z,hUA hz.1,rfl⟩,kS hx⟩
    have heq := hfi (hCA hw) (hUA hz.1) hwz
    exact hz.2 ⟨hz.1,heq ▸ hw⟩
  have hT : p '' Ann = closure (p7 ι κ L \ D) ∩ D :=
    (f67 p hp cW kL hint rP).trans
      (he.e1l b.ball.isCompact.isClosed b.a0c
        b.ball.aJn).symm
  have ax8 : ∀ {s : Set P2}, s ⊆ Ann → f '' U ⊆ p '' s →
      f '' U ⊆ interior (p7 ι κ L) →
      f '' U ⊆ interior (p7 ι κ L) ∧
        f '' U ⊆ closure (p7 ι κ L \ D) ∩ D := by
    intro s hs hfs hfr
    exact ⟨hfr,fun x hx => hT.subset ((image_mono hs) (hfs hx))⟩
  rcases dO.Annuli.qSP P Q hP hPi hQ hQi hdis
    (show 2 * (1 : ℝ) < 8 by norm_num) mJh mJi with ake | ake
  · obtain ⟨hs,hr⟩ := b.qSO he hdim hi p hp hpi
      cW kL hint rP P Q hP hPi hQ hQi hPd hQd mJh ake
      hU (hf.mono hUA) hfU hfree kez keA
    obtain ⟨_,_,_,hcover,_,_,_,_,_,_⟩ :=
      mI1 P Q hP hPi hQ hQi hPd hQd mJh ake
    exact ax8 (fun z hz => hcover.subset (Or.inl (Or.inr hz))) hs hr
  · obtain ⟨hs,hr⟩ := b.qSO he hdim hi p hp hpi
      cW kL hint rP Q P hQ hQi hP hPi hQd hPd mJi ake
      hU (hf.mono hUA) hfU (by simpa only [union_comm] using hfree) keA kez
    obtain ⟨_,_,_,hcover,_,_,_,_,_,_⟩ :=
      mI1 Q P hQ hQi hP hPi hQd hPd mJi ake
    exact ax8 (fun z hz => hcover.subset (Or.inl (Or.inr hz))) hs hr
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem uY.aaDP
    {X α F : Type*} [Qb X] [T2Space X] [Qb F]
    {e : α → Qa X V3} {N : Set X} {j : V2 → X}
    (P : uY e N j) {d U C : Set F} (hUd : U ⊆ d)
    (H : Disk ≃ₜ d)
    (aRy : ∀ z : Disk,(z : V2) ∈ Rim ↔ (H z : F) ∈ U ∪ C)
    {k : F × ℝ → X}
    (hkP : ∀ z (hz : z ∈ d ×ˢ I),
      k z = P.map (H.symm ⟨z.1,hz.1⟩,z.2 / 2))
    {r : P2 → X}
    (dIa : r '' (Icc (0 : ℝ) 1 ×ˢ ({-1,1} : Set ℝ)) =
      k '' (U ×ˢ ({-1,1} : Set ℝ)))
    {x : X} (hx : x ∈ r '' (Icc (0 : ℝ) 1 ×ˢ ({-1,1} : Set ℝ))) :
    ∃ z : Disk,(z : V2) ∈ Rim ∧ (H z : F) ∈ U ∧
      ∃ positive : Bool,x = P.map (z,if positive then (1 : ℝ)/2 else -1/2) := by
  obtain ⟨⟨y,t⟩,⟨hy,ht⟩,hvalue⟩ := dIa.subset hx
  let z : Disk := H.symm ⟨y,hUd hy⟩
  have hz : (H z : F) = y := congrArg Subtype.val (H.apply_symm_apply ⟨y,hUd hy⟩)
  have hzU : (H z : F) ∈ U := hz.symm ▸ hy
  refine ⟨z,(aRy z).mpr (Or.inl hzU),hzU,?_⟩
  have htI : t ∈ I := by rcases ht with ht | ht <;> simp_all
  have heq : x = P.map (z,t/2) := hvalue.symm.trans (hkP (y,t) ⟨hUd hy,htI⟩)
  rcases ht with ht | ht
  · refine ⟨false,?_⟩
    have ht' : t = -1 := ht
    simpa only [ht',Bool.false_eq_true,reduceIte] using heq
  · refine ⟨true,?_⟩
    have ht' : t = 1 := ht
    simpa only [ht',reduceIte] using heq
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
theorem aaDy
    {X : Type*} [Qb X] (E : Bool → Set X) (C : Set X)
    (hclosed : ∀ b, IsClosed (E b)) (hcover : E false ∪ E true = univ)
    (hinter : E false ∩ E true = C)
    (htwo : ∀ b, C ⊆ closure (E b \ C)) :
    ∀ b, interior (E b) = E b \ C ∧ frontier (E b) = C ∧
      closure (interior (E b)) = E b := by
  have one (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
      (hAB : A ∪ B = univ) (hAC : A ∩ B = C)
      (hCA : C ⊆ closure (A \ C)) (hCB : C ⊆ closure (B \ C)) :
      interior A = A \ C ∧ frontier A = C ∧ closure (interior A) = A := by
    have hdiff : A \ C = Bᶜ := by
      ext x
      have hc : x ∈ C ↔ x ∈ A ∧ x ∈ B := by rw [←hAC]; rfl
      have hu : x ∈ A ∨ x ∈ B := hAB.symm.subset (mem_univ x)
      simp only [mem_sdiff, mem_compl_iff, hc]
      tauto
    have hBC : B \ C ⊆ Aᶜ := by
      intro x hx ha
      exact hx.2 (hAC.subset ⟨ha,hx.1⟩)
    have l8b : C ⊆ (interior A)ᶜ := by
      intro x hx
      have hh := closure_mono hBC (hCB hx)
      simpa only [closure_compl] using hh
    have hint : interior A = A \ C := by
      apply Subset.antisymm
      · intro x hx
        exact ⟨interior_subset hx, fun hc => l8b hc hx⟩
      · apply interior_maximal sdiff_subset
        rw [hdiff]
        exact hB.isOpen_compl
    refine ⟨hint, ?_, ?_⟩
    · rw [frontier, hA.closure_eq, hint]
      ext x
      have hCA' : C ⊆ A := hAC.symm.subset.trans inter_subset_left
      simp only [mem_sdiff]
      constructor
      · tauto
      · intro hx
        exact ⟨hCA' hx, fun h => h.2 hx⟩
    · rw [hint]
      apply Subset.antisymm (closure_minimal sdiff_subset hA)
      intro x hx
      by_cases hc : x ∈ C
      · exact hCA hc
      · exact subset_closure ⟨hx,hc⟩
  intro b
  cases b
  · exact one _ _ (hclosed false) (hclosed true) hcover hinter (htwo false) (htwo true)
  · exact one _ _ (hclosed true) (hclosed false) (union_comm _ _ ▸ hcover)
      (inter_comm _ _ ▸ hinter) (htwo true) (htwo false)
theorem aaDA
    {X Y Z : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace Z] [T2Space Z]
    {A T F : Set X} (hA : IsClosed A) (W : (Y × Icc (-1 : ℝ) 1) ≃ₜ T)
    (hcover : A ∪ T = F)
    (rP : ∀ z, (W z : X) ∈ A ↔ (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1)
    (p : C(X,Z)) (a : Bool → Z) (hai : Function.Injective a)
    (hpa : ∀ x ∈ A, p x = a false ∨ p x = a true)
    (agN : ∀ side y,
      p (W (y,⟨if side then 1 else -1,by cases side <;> norm_num⟩)) = a side) :
    let B := fun side : Bool => (fun z => (W z : X)) ''
      {z | if side then 0 ≤ (z.2 : ℝ) else (z.2 : ℝ) ≤ 0}
    let End := fun side : Bool => (A ∩ p ⁻¹' {a side}) ∪ B side
    let Core := (fun z => (W z : X)) '' {z | (z.2 : ℝ) = 0}
    ∀ side,
      interior ((Subtype.val : F → X) ⁻¹' End side) =
        (Subtype.val : F → X) ⁻¹' (End side \ Core) ∧
      frontier ((Subtype.val : F → X) ⁻¹' End side) =
        (Subtype.val : F → X) ⁻¹' Core ∧
      closure (interior ((Subtype.val : F → X) ⁻¹' End side)) =
        (Subtype.val : F → X) ⁻¹' End side := by
  intro B End Core
  obtain ⟨hclosed, kL, agh⟩ := qRZ hA W hcover rP
    p a hai hpa agN
  let Es : Bool → Set F := fun side => Subtype.val ⁻¹' End side
  let Cs : Set F := Subtype.val ⁻¹' Core
  have cHu : ∀ side, IsClosed (Es side) :=
    fun side => (hclosed side).preimage continuous_subtype_val
  have h9x : Es false ∪ Es true = univ := by
    ext x
    simp only [Es, mem_union, mem_preimage, mem_univ, iff_true]
    exact kL.symm.subset x.property
  have maM : Es false ∩ Es true = Cs := by
    change Subtype.val ⁻¹' (End false ∩ End true) = Subtype.val ⁻¹' Core
    exact congrArg (fun D => (Subtype.val : F → X) ⁻¹' D) agh
  have hTF : T ⊆ F := fun x hx => hcover.subset (Or.inr hx)
  have htwo : ∀ side, Cs ⊆ closure (Es side \ Cs) := by
    intro side x hx
    obtain ⟨z, hz, hzx⟩ := hx
    let zero : Icc (-1 : ℝ) 1 := ⟨0,by norm_num⟩
    let g : Icc (-1 : ℝ) 1 → F := fun t => ⟨W (z.1,t),hTF (W (z.1,t)).property⟩
    have hg : Continuous g :=
      (continuous_subtype_val.comp (W.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _
    have hg0 : g zero = x := by
      apply Subtype.ext
      have hzt : z.2 = zero := Subtype.ext hz
      change (W (z.1,zero) : X) = x
      rw [←hzt]
      exact hzx
    let V : Set (Icc (-1 : ℝ) 1) := if side then Ioi zero else Iio zero
    have hzV : zero ∈ closure V := by
      cases side
      · change zero ∈ closure (Iio zero)
        rw [closure_Iio' (show (Iio zero).Nonempty from ⟨⟨-1,by norm_num⟩,by
          change (-1 : ℝ) < 0; norm_num⟩)]
        change zero ≤ zero
        exact le_rfl
      · change zero ∈ closure (Ioi zero)
        rw [closure_Ioi' (show (Ioi zero).Nonempty from ⟨⟨1,by norm_num⟩,by
          change (0 : ℝ) < 1; norm_num⟩)]
        change zero ≤ zero
        exact le_rfl
    rw [←hg0]
    apply hg.continuousWithinAt.mem_closure hzV
    intro t ht
    refine ⟨?_, ?_⟩
    · change (W (z.1,t) : X) ∈ End side
      apply Or.inr
      refine ⟨(z.1,t), ?_, rfl⟩
      cases side
      · exact (show (t : ℝ) < 0 from ht).le
      · exact (show (0 : ℝ) < t from ht).le
    · rintro ⟨w, hw, heq⟩
      have hwt := congrArg Prod.snd (W.injective (Subtype.ext heq))
      have ht0 : (t : ℝ) = 0 := (congrArg Subtype.val hwt).symm.trans hw
      cases side
      · exact (ne_of_lt (show (t : ℝ) < 0 from ht)) ht0
      · exact (ne_of_gt (show (0 : ℝ) < t from ht)) ht0
  exact aaDy Es Cs cHu h9x maM htwo
theorem aiV.aaDB
    {ι κ α Y : Type*} [Fintype ι] [Fintype κ]
    [TopologicalSpace Y] [CompactSpace Y]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) (Fin 3 → ℝ)}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ (W : (Y × Icc (-1 : ℝ) 1) ≃ₜ ↥(E ∩ D))
      (_hends : ∀ z, (W z : X) ∈ frontier R ↔ (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1)
      (a : Bool → sphere (0 : ι → ℝ) 1) (_ha : Function.Bijective a)
      (_hlabel : ∀ side y,
        (W (y,⟨if side then 1 else -1,by cases side <;> norm_num⟩) : X).1 = a side),
    let Core := (fun z => (W z : X)) '' {z | (z.2 : ℝ) = 0}
    let B := fun side : Bool => (fun z => (W z : X)) ''
      {z | if side then 0 ≤ (z.2 : ℝ) else (z.2 : ℝ) ≤ 0}
    let End := fun side : Bool =>
      {x : X | x ∈ E ∩ frontier R ∧ x.1 = a side} ∪ B side
    ∀ side,
      interior ((Subtype.val : frontier E → X) ⁻¹' End side) =
        (Subtype.val : frontier E → X) ⁻¹' (End side \ Core) ∧
      frontier ((Subtype.val : frontier E → X) ⁻¹' End side) =
        (Subtype.val : frontier E → X) ⁻¹' Core ∧
      closure (interior ((Subtype.val : frontier E → X) ⁻¹' End side)) =
        (Subtype.val : frontier E → X) ⁻¹' End side := by
  intro X R E W rP a ha agN Core B End
  let A := E ∩ frontier R
  have hA : IsClosed A := isClosed_closure.inter isClosed_frontier
  have eZ6 : ∀ z, (W z : X) ∈ A ↔ (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1 :=
    fun z => (and_iff_right (W z).property.1).trans (rP z)
  have hcover : A ∪ (E ∩ D) = frontier E := by
    obtain ⟨_, _, _, kS, _, _, cW⟩ := b.bQQ he hdim hi
    rw [cW, ←kS]
    exact union_comm _ _
  let p : C(X,ι → ℝ) := ⟨Prod.fst, continuous_fst⟩
  let av : Bool → (ι → ℝ) := fun side => a side
  have hav : Function.Injective av := fun i j h => ha.1 (Subtype.ext h)
  have hpa : ∀ x ∈ A, p x = av false ∨ p x = av true := by
    intro x hx
    have hxS : x.1 ∈ sphere (0 : ι → ℝ) 1 := by
      have hh := hx.2
      change x ∈ frontier (closedBall (0 : ι → ℝ) 1 ×ˢ
        (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup))) at hh
      rw [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero] at hh
      exact hh.1
    obtain ⟨side, kH⟩ := ha.2 ⟨x.1,hxS⟩
    have hv := (congrArg Subtype.val kH).symm
    cases side
    · exact Or.inl hv
    · exact Or.inr hv
  exact aaDA hA W hcover eZ6 p av hav hpa agN
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "Rim" => sphere (0 : Fin 2 → ℝ) 1
local notation "V3" => (Fin 3 → ℝ)
theorem aaE4
    {C Z q : Set P2} (hC : c8 ℝ C q)
    (hZ : c8 ℝ Z q) (hCZ : C ∩ Z = q) :
    ∃ n, ∃ P : Polygon P2 (n+3), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = C ∪ Z := by
  obtain ⟨H,hH⟩ := hC.aaE5 hZ hCZ
  obtain ⟨n,P,hPi,hP,hPb⟩ := aoI.bNf.bIv
  obtain ⟨f,hf,hfv⟩ := hH.symm
  have hfi : InjOn f (frontier aoI.base) := by
    intro x hx y hy hxy
    apply congrArg Subtype.val (H.symm.injective (show H.symm ⟨x,hx⟩ = H.symm ⟨y,hy⟩ from ?_))
    apply Subtype.ext
    simpa only [hfv] using hxy
  have himage : f '' frontier aoI.base = C ∪ Z := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [←hfv ⟨y,hy⟩]
      exact (H.symm ⟨y,hy⟩).property
    · intro hx
      refine ⟨H ⟨x,hx⟩,(H ⟨x,hx⟩).property,?_⟩
      rw [←hfv (H ⟨x,hx⟩),H.symm_apply_apply]
  obtain ⟨m,Q,hQi,hQ,hQb⟩ := P.brO hP hPi hf
    hPb.subset (hfi.mono hPb.subset)
  exact ⟨m,Q,hQi,hQ,hQb.trans (by rw [hPb,himage])⟩
theorem aaE6
    {K B C Z q : Set P2} (hC : c8 ℝ C q)
    (hZ : c8 ℝ Z q) (hCZ : C ∩ Z = q)
    (hCB : C ∩ B = q) (hZB : Z ⊆ B) (hKB : K ∩ B = frontier K)
    (gamma : C(Rim,K)) (kN : Function.Injective gamma)
    (himage : range (fun z => (gamma z : P2)) = C ∪ Z)
    (aag : gamma.Nullhomotopic) :
    ∃ D : Set P2, c8 P2 D (Z ∪ C) ∧ D ⊆ K ∧ D ∩ B = Z := by
  obtain ⟨n,P,hPi,hP,hPb⟩ := aaE4 hC hZ hCZ
  have hDK := qSA P hP hPi gamma
    kN (himage.trans hPb.symm) aag
  refine ⟨closure P.inside,?_,hDK,?_⟩
  · simpa [hPb,union_comm] using P.aK1 hP hPi
  have hinK : P.inside ⊆ interior K :=
    interior_maximal (subset_closure.trans hDK) (P.aP6 hP hPi)
  rw [closure_eq_self_union_frontier,P.aDc hP hPi,hPb]
  apply Subset.antisymm
  · rintro x ⟨hx | hx,hxB⟩
    · exact (disjoint_interior_frontier.notMem_of_mem_left (hinK hx)
        (hKB.subset ⟨hDK (subset_closure hx),hxB⟩)).elim
    · rcases hx with hxC | hxZ
      · exact hZ.1 (hCB.subset ⟨hxC,hxB⟩)
      · exact hxZ
  · intro x hx
    exact ⟨Or.inr (Or.inr hx),hZB hx⟩
theorem oG.aaE8
    {X α : Type*} [MetricSpace X]
    {e : α → Qa X V3} {S E : Set X}
    (s : oG e S) (he : j3 e E) (hE : IsClosed E)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    {B C Z q : Set P2}
    (p : P2 → X) (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : p '' K.space = S ∩ E)
    (kZ : ∀ z ∈ K.space,p z ∈ frontier E ↔ z ∈ B)
    (mD : ∀ x ∈ S ∩ frontier E, ∃ H : Qa X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source,y ∈ frontier E ↔ H y 0 = 0)
    (hC : c8 ℝ C (C ∩ B)) (hCK : C ⊆ K.space)
    (g : P2 → X) (hg : e5 e g Z) (hgi : InjOn g Z)
    (hZ : c8 ℝ Z q) (hgZ : g '' Z ⊆ S ∩ frontier E)
    (hgq : g '' q = p '' (C ∩ B))
    (hinter : p '' C ∩ g '' Z = p '' (C ∩ B))
    (gamma : C(Rim,↥(S ∩ E))) (kN : Function.Injective gamma)
    (himage : range (fun z => (gamma z : X)) = p '' C ∪ g '' Z)
    (aag : gamma.Nullhomotopic) :
    ∃ D U : Set P2, c8 P2 D (U ∪ C) ∧
      c8 ℝ U (U ∩ C) ∧ D ⊆ K.space ∧ D ∩ B = U ∧
      p '' U = g '' Z := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  have hpe := (hp.continuousOn.domRestrict.isClosedEmbedding
    (fun x y hh => Subtype.ext (hpi x.property y.property hh))).isEmbedding
  obtain ⟨k,hkc,hleft,hright,hkK⟩ := hpe.dth
  have hgK : g '' Z ⊆ p '' K.space := by
    rw [hps]
    exact fun x hx => ⟨(hgZ hx).1,hE.frontier_subset (hgZ hx).2⟩
  have hkg : fF (k ∘ g) Z := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLZ,_⟩,_⟩,_⟩ := hZ
    rw [←hLZ]
    apply hp.a4T he.compatible hpi L hL
      ((hkc.comp hg.continuousOn (fun x hx => hgK ⟨x,hx,rfl⟩)).mono hLZ.subset)
      (fun x hx => hkK (hgK ⟨x,hLZ.subset hx,rfl⟩))
    exact (hg.restrict_finite L hL hLZ.subset).congr
      (fun x hx => (hright _ (hgK ⟨x,hLZ.subset hx,rfl⟩)).symm)
  have hkgi : InjOn (k ∘ g) Z := by
    intro x hx y hy hh
    exact hgi hx hy ((hright _ (hgK ⟨x,hx,rfl⟩)).symm.trans
      ((congrArg p hh).trans (hright _ (hgK ⟨y,hy,rfl⟩))))
  let U := (k ∘ g) '' Z
  have hUK : U ⊆ K.space := by
    rintro _ ⟨x,hx,rfl⟩
    exact hkK (hgK ⟨x,hx,rfl⟩)
  have hpU : p '' U = g '' Z := by
    rw [←image_comp]
    exact image_congr (fun x hx => hright _ (hgK ⟨x,hx,rfl⟩))
  have hUq : (k ∘ g) '' q = C ∩ B := by
    rw [image_comp,hgq]
    rw [←image_comp]
    simpa only [Function.comp_def,image_id'] using
      image_congr (fun x (hx : x ∈ C ∩ B) => hleft x (hCK hx.1))
  have hU : c8 ℝ U (C ∩ B) := by
    simpa only [hUq] using hZ.image hkg hkgi
  have hCU : C ∩ U = C ∩ B := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨y,hy,hyp⟩ := hinter.subset
        ⟨mem_image_of_mem p hx.1,hpU.subset (mem_image_of_mem p hx.2)⟩
      exact hpi (hCK hy.1) (hCK hx.1) hyp ▸ hy
    · intro x hx
      exact ⟨hx.1,hU.1 hx⟩
  have hUB : U ⊆ B := by
    intro x hx
    exact (kZ x (hUK hx)).mp (hgZ (hpU.subset ⟨x,hx,rfl⟩)).2
  have a3J : ∀ z ∈ K.space,p z ∈ frontier E ↔ z ∈ K.space ∩ B :=
    fun z hz => (kZ z hz).trans ⟨fun h => ⟨hz,h⟩,fun h => h.2⟩
  have cW := s.mI9 he K hK inter_subset_left
    p hp hpi hps a3J mD
  let back : C(↥(S ∩ E),K.space) :=
    ⟨fun x => ⟨k x,hkK (hps.symm.subset x.property)⟩,
      (hkc.comp_continuous continuous_subtype_val
        (fun x => hps.symm.subset x.property)).subtype_mk _⟩
  have wL (x : ↥(S ∩ E)) : p (back x) = (x : X) :=
    hright _ (hps.symm.subset x.property)
  let delta := back.comp gamma
  have hdi : Function.Injective delta := by
    intro x y hh
    apply kN
    apply Subtype.ext
    exact (wL (gamma x)).symm.trans
      ((congrArg (fun z : K.space => p z) hh).trans (wL (gamma y)))
  have hds : range (fun z => (delta z : P2)) = C ∪ U := by
    apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      have hx := himage.subset (mem_range_self z)
      rw [←hpU,←image_union] at hx
      obtain ⟨x,hx,hxp⟩ := hx
      have hxK := hx.elim (fun h => hCK h) (fun h => hUK h)
      change (delta z : P2) ∈ C ∪ U
      rw [←hpi hxK (delta z).property (hxp.trans (wL (gamma z)).symm)]
      exact hx
    · intro x hx
      have hpx : p x ∈ p '' C ∪ g '' Z := by
        rw [←hpU,←image_union]
        exact mem_image_of_mem p hx
      obtain ⟨z,hz⟩ := himage.symm.subset hpx
      exact ⟨z,hpi (delta z).property (hx.elim (fun h => hCK h) (fun h => hUK h))
        ((wL (gamma z)).trans hz)⟩
  obtain ⟨D,hD,hDK,hDB⟩ := aaE6
    hC hU hCU rfl hUB cW.symm delta hdi hds (aag.comp_right back)
  exact ⟨D,U,hD,by rwa [inter_comm,hCU],hDK,hDB,hpU⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem ank.aaug
    {X E F ι κ : Type*} [MetricSpace X] [Finite κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : ι → OpenPartialHomeomorph X V3} {f : X → E}
    {R Q₀ : Set X} (O₀ S : κ → Set X)
    (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : IsCompact Q₀) (aVX : j3 e Q₀)
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : κ × Bool → Set X) (sB₀ : ∀ i, oG e (B₀ i))
    (a3r : Pairwise fun i j => Disjoint (B₀ i) (B₀ j))
    (a7b : ∀ i, B₀ i ⊆ closure (O₀ i.1))
    (aJg : frontier Q₀ = frontier R ∪ ⋃ i, B₀ i)
    (hno : ank e f Q₀)
    (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : IsCompact R) (he : j3 e R) (hSR : ∀ i, S i ⊆ interior R)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x)
    (i : κ) {d r : Set F} (hd : c8 (ℝ × ℝ) d r)
    (j : F → X) (hj : ContinuousOn j d) (hdR : j '' d ⊆ interior R)
    (kZ : (j '' d) ∩ (⋃ k, S k) = j '' r) (fsZ : j '' r ⊆ S i) :
    ∃ (Q : Set X) (B : κ × Bool → Set X) (sB : ∀ b, oG e (B b))
      (O : κ → Set X) (W : ∀ k, (S k × unitInterval) ≃ₜ closure (O k)) (a : X),
      let A := R \ ⋃ k : {k : κ // k ≠ i}, O k.val
      let C := connectedComponentIn A a
      Q = R \ ⋃ k, O k ∧ IsCompact Q ∧ j3 e Q ∧
      ank e f Q ∧
      (∀ k, IsOpen (O k) ∧ IsCompact (closure (O k)) ∧
        IsConnected (closure (O k)) ∧ closure (O k) ⊆ interior R) ∧
      Pairwise (fun k l => Disjoint (closure (O k)) (closure (O l))) ∧
      (∀ k z, (W k z : X) ∈ O k ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ k z, (W k z : X) ∈ S k ↔ (z.2 : ℝ) = 1/2) ∧
      (∀ k, S k ⊆ closure (O k)) ∧
      frontier Q = frontier R ∪ ⋃ b, B b ∧
      Pairwise (fun b c => Disjoint (B b) (B c)) ∧
      (∀ b, B b ⊆ closure (O b.1)) ∧
      a ∈ S i ∪ j '' d ∧ IsCompact C ∧ IsConnected C ∧ j3 e C ∧
      S i ∪ j '' d ⊆ interior C ∧ closure (O i) ⊆ interior C ∧
      IsCompact (C \ O i) ∧ j3 e (C \ O i) ∧
      ank e f (C \ O i) ∧
      frontier (C \ O i) = frontier C ∪ (B (i,false) ∪ B (i,true)) ∧
      frontier (O i) = B (i,false) ∪ B (i,true) ∧
      ∀ x ∈ C \ O i, connectedComponentIn (C \ O i) x = connectedComponentIn Q x := by
  classical
  have hdc : IsCompact (j '' d) := hd.isCompact.image_of_continuousOn hj
  have aauh (k) (hki : k ≠ i) : Disjoint (j '' d) (S k) := by
    apply disjoint_left.mpr
    intro x hx hk
    have hxi := fsZ (kZ.subset ⟨hx,mem_iUnion.mpr ⟨k,hk⟩⟩)
    exact disjoint_left.mp (hdis hki) hk hxi
  obtain ⟨Q,B,H,sB,O,W,hQQ,cVd,aoW,hQ,akn,hO,blM,hinc,avM,hBsub,cW,
      hW,hcenter,hopen,hS,hSC,ake,kO⟩ :=
    hno.qO7 O₀ S W₀ a7a hQ₀ aVX hO₀ aYm a2c
      aEU aKi aQz B₀ sB₀ a3r a7b aJg sS hdis hR he hSR
      L g hg hgi hreal i hdc aauh
  have hsconn := (sS i).isConnected
  have hd2 := hd.blH
    (ContinuousLinearEquiv.ofFinrankEq (by simp) : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ))
  obtain ⟨z,hz⟩ := hd2.mDt.nonempty
  have eyj : IsConnected (S i ∪ j '' d) := IsConnected.union
    ⟨j z,fsZ ⟨z,hz,rfl⟩,⟨z,hd.1 hz,rfl⟩⟩ hsconn (hd.isConnected.image j hj)
  have iL0 (k) (hki : k ≠ i) : Disjoint (S i ∪ j '' d) (closure (O k)) := by
    apply disjoint_union_left.mpr
    exact ⟨(blM (Ne.symm hki)).mono_left (hSC i),kO k hki⟩
  obtain ⟨a,ha,hCc,bgj,aXy,hZC,bhY,bjI,bbm,mFO,mFP⟩ :=
    (aoW ▸ cVd).qLx O hR (fun k => (hO k).1)
      (fun k => (hO k).2.2.2) blM (aoW ▸ akn) i eyj
      (union_subset (hSR i) hdR) iL0
  let A := R \ ⋃ k : {k : κ // k ≠ i}, O k.val
  let C := connectedComponentIn A a
  have hAa : a ∈ A := connectedComponentIn_subset A a (interior_subset (hZC ha))
  have iNt : closure (O i) ⊆ interior A := by
    rw [(cU4 hR (fun k : {k : κ // k ≠ i} => (hO k.val).1)
      (fun k : {k : κ // k ≠ i} => (hO k.val).2.2.2)
      (fun k l hkl => blM (Subtype.val_injective.ne hkl))).2.1]
    intro x hx
    refine ⟨(hO i).2.2.2 hx,?_⟩
    intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (blM (Ne.symm k.property)) hx hk
  obtain ⟨x,hx⟩ := hsconn.nonempty
  have hxC : x ∈ C := interior_subset (hZC (Or.inl hx))
  have mFQ : closure (O i) ⊆ C := by
    have hh := (hO i).2.2.1.isPreconnected.subset_connectedComponentIn (hSC i hx)
      (iNt.trans interior_subset)
    rwa [←connectedComponentIn_eq hxC] at hh
  have b23 := (aoW ▸ akn).kbO O hR
    (fun k => (hO k).1) (fun k => (hO k).2.2.2) blM i
  let : LocallyPathConnectedSpace A := b23.locallyPathConnectedSpace
  obtain ⟨U,hU,hCU⟩ := b2Z (connectedComponentIn_subset A a)
    (bNc hAa)
  have iNu : closure (O i) ⊆ interior C := by
    rw [iL1 hU hCU]
    exact fun x hx => ⟨mFQ hx,iNt hx⟩
  have hOf : frontier (O i) = B (i,false) ∪ B (i,true) := by
    have hh := (cU4 hR (fun k => (hO k).1)
      (fun k => (hO k).2.2.2) blM).2.2.2.1 i
    rw [←aoW] at hh
    exact hh.symm.trans (hinc i)
  have hDf : frontier (C \ O i) = frontier C ∪ (B (i,false) ∪ B (i,true)) := by
    rw [(eBq hCc (hO i).1 iNu).2.2.1,hOf]
  refine ⟨Q,B,sB,O,W,a,aoW,hQ,akn,cVd,hO,blM,hopen,hS,hSC,cW,avM,hBsub,
    ha,hCc,bgj,aXy,hZC,iNu,bhY,bjI,mFO,hDf,hOf,?_⟩
  intro x hx
  rw [aoW]
  exact mFP x hx
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open scoped Pointwise
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.aatG
    {X E ι : Type*} [MetricSpace X]
    [Qc E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E} {R U S T V : Set X}
    (s : oG e S) (sT : oG e T)
    (hR : Qe R) (he : j3 e R)
    (hU : j3 e U) (hUc : IsConnected U) (hUR : U ⊆ interior R)
    (a6F : frontier U = S ∪ T) (hST : Disjoint S T)
    (hV : IsOpen V) (hSV : S ⊆ V)
    (hno : ank e f (R \ interior U))
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x) :
    ∃ (c : V3 × ℝ → X) (ε : ℝ),
      e5 e c (Sphere ×ˢ Icc (-1 : ℝ) 1) ∧
      InjOn c (Sphere ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Sphere, c (x,0) = s.map x) ∧
      0 < ε ∧ ε ≤ 1 / 24 ∧
      MapsTo c (Sphere ×ˢ Icc (-ε) ε) (V ∩ interior R) ∧
      (∀ η : ℝ, 0 < η → η ≤ ε → IsOpen (c '' (Sphere ×ˢ Ioo (-η) η))) ∧
      ank e f (R \ c '' (Sphere ×ˢ Ioo (-ε) ε)) ∧
      ∃ (D : Bool → Set X) (_sD : ∀ i, oG e (D i))
        (W : (Sphere × unitInterval) ≃ₜ closure (c '' (Sphere ×ˢ Ioo (-ε) ε))),
        Qe (R \ c '' (Sphere ×ˢ Ioo (-ε) ε)) ∧
        j3 e (R \ c '' (Sphere ×ˢ Ioo (-ε) ε)) ∧
        Pairwise (fun i j => Disjoint (D i) (D j)) ∧
        (∀ i, D i ⊆ closure (c '' (Sphere ×ˢ Ioo (-ε) ε))) ∧
        frontier (c '' (Sphere ×ˢ Ioo (-ε) ε)) = D false ∪ D true ∧
        frontier (R \ c '' (Sphere ×ˢ Ioo (-ε) ε)) = frontier R ∪ ⋃ i, D i ∧
        closure (c '' (Sphere ×ˢ Ioo (-ε) ε)) ⊆ interior R ∧
        (∀ z, (W z : X) ∈ c '' (Sphere ×ˢ Ioo (-ε) ε) ↔
          (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
        (∀ z, (W z : X) ∈ S ↔ (z.2 : ℝ) = 1 / 2) ∧
        S ⊆ closure (c '' (Sphere ×ˢ Ioo (-ε) ε)) := by
  classical
  have hSR : S ⊆ interior R :=
    (subset_union_left.trans a6F.symm.subset).trans (hU.closed.frontier_subset.trans hUR)
  obtain ⟨t,F,N,HB,c0,δ,positive,hFc,hF,hFi,hNF,hN,hc0,e0I,hzero,_,hδ,aqC,
    cQ,hopen,hout,hin,_⟩ := s.aatH
      hR he hSR hU a6F sT.isCompact.isClosed hST hV hSV
  have dXK : c0 '' (N.space ×ˢ {(0 : ℝ)}) = S := by
    apply Subset.antisymm
    · rintro _ ⟨z,⟨hz,hz0⟩,rfl⟩
      have hz0' : z.2 = 0 := hz0
      rw [show z = (z.1,0) from Prod.ext rfl hz0',hzero ⟨z.1,hz⟩]
      exact (HB ⟨z.1,hz⟩).property
    · intro x hx
      refine ⟨((HB.symm ⟨x,hx⟩ : t → ℝ × V3),0),⟨(HB.symm ⟨x,hx⟩).property,rfl⟩,?_⟩
      exact (hzero _).trans (congrArg Subtype.val (HB.apply_symm_apply ⟨x,hx⟩))
  have hi0 : InjOn c0 (N.space ×ˢ Icc (-1 : ℝ) 1) := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (e0I.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) hzw)
  obtain ⟨c,hc,hci,hcz,himage⟩ := s.aatI
    he.compatible N hN c0 hc0 hi0 dXK positive
  have hclosed : ∀ a : ℝ, c '' (Sphere ×ˢ Icc (-a) a) = c0 '' (N.space ×ˢ Icc (-a) a) := by
    intro a
    rw [himage]
    cases positive <;> simp [image_neg_eq_neg]
  have iNr : ∀ a : ℝ, c '' (Sphere ×ˢ Ioo (-a) a) = c0 '' (N.space ×ˢ Ioo (-a) a) := by
    intro a
    rw [himage]
    cases positive <;> simp [image_neg_eq_neg]
  have bOA : Disjoint (c '' (Sphere ×ˢ Ioc 0 δ)) U := by
    rw [himage]
    cases positive <;> simpa [image_neg_eq_neg] using hout
  have hin' : c '' (Sphere ×ˢ Ico (-δ) 0) ⊆ interior U := by
    rw [himage]
    cases positive <;> simpa [image_neg_eq_neg] using hin
  have aEn : MapsTo c (Sphere ×ˢ Icc (-δ) δ) (V ∩ Tᶜ ∩ interior R) := by
    intro z hz
    obtain ⟨w,hw,hval⟩ := (hclosed δ).subset (mem_image_of_mem c hz)
    exact hval ▸ cQ hw
  have aatJ : MapsTo c (Sphere ×ˢ Icc (-δ) 0) U := by
    intro z hz
    rcases lt_or_eq_of_le hz.2.2 with ht | ht
    · exact interior_subset (hin' ⟨z,⟨hz.1,hz.2.1,ht⟩,rfl⟩)
    · rw [show z = (z.1,0) from Prod.ext rfl ht,hcz _ hz.1,s.map_eq ⟨z.1,hz.1⟩]
      exact hU.closed.frontier_subset (a6F.symm.subset
        (Or.inl (s.parametrization ⟨z.1,hz.1⟩).property))
  have hp : ∃ p ∈ U, p ∉ interior U ∧ p ∉ c '' (Sphere ×ˢ Icc (-δ) δ) := by
    obtain ⟨p,hpT⟩ := sT.isConnected.nonempty
    have ah0 : p ∈ frontier U := a6F.symm.subset (Or.inr hpT)
    refine ⟨p,hU.closed.frontier_subset ah0,ah0.2,?_⟩
    rintro ⟨z,hz,rfl⟩
    exact (aEn hz).1.2 hpT
  have hopen' (a : ℝ) (ha : 0 < a) (haδ : a ≤ δ) :
      IsOpen (c '' (Sphere ×ˢ Ioo (-a) a)) := by
    rw [iNr]
    exact hopen a ha haδ
  have hNc : Qe N.space := hNF.symm ▸ s.isCompact.image hFc
  obtain ⟨D,sD,W,hcompact,c4s,hdis,aBz,hOf,arA,hclosure,hWO,hWS,hSC⟩ :=
    s.qOQ hR he F hF (hFi.mono (hSR.trans interior_subset))
      hNF hNc c0 hc0 hi0 (by positivity : 0 < δ/12) (by linarith : δ/12 < 1)
      (fun z hz => (cQ ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩).2)
      (hopen (δ/12) (by positivity) (by linarith)) dXK.symm
  obtain ⟨hQ,hPL,_,_,bQI⟩ := he.ds0 hR hU hUR
  let B : Bool → Set X := fun b => if b then T else S
  let sB : ∀ b, oG e (B b) := fun b => by
    cases b
    · exact s
    · exact sT
  have avM : Pairwise fun a b => Disjoint (B a) (B b) := by
    intro a b hab
    cases a <;> cases b <;> first | contradiction | exact hST | exact hST.symm
  have aCk : frontier (R \ interior U) = frontier R ∪ ⋃ i, B i := by
    rw [show R \ interior U = R ∩ (interior U)ᶜ from rfl,bQI,a6F]
    ext x
    simp only [B,mem_union,mem_iUnion,Bool.exists_bool,ite_true,ite_false,Bool.false_eq_true]
    tauto
  have dH1 (b) : B b ⊆ interior R := by
    apply Subset.trans _ (hU.closed.frontier_subset.trans hUR)
    rw [a6F]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  refine ⟨c,δ/12,hc,hci,hcz,by positivity,by linarith,?_,?_,?_,?_⟩
  · intro z hz
    have hm := aEn ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
    exact ⟨hm.1.1,hm.2⟩
  · intro a ha haδ
    exact hopen' a ha (by linarith)
  · rw [←neg_div]
    exact hno.aatK hQ hPL B sB avM aCk dH1
      hUc (hUR.trans interior_subset) c hc hci hδ (by linarith)
      (fun _ hz => (aEn hz).2) aatJ
      (fun z hz => hin' (mem_image_of_mem c hz)) bOA
      (by simpa only [neg_div] using hopen' (δ/12) (by positivity) (by linarith)) hp
      (by simpa only [←iNr (δ/12),neg_div] using hcompact)
      (by simpa only [←iNr (δ/12),neg_div] using c4s)
      D sD (fun i => (aBz i).trans hclosure)
      (by simpa only [←iNr (δ/12),neg_div] using arA)
      L g hf hg hgi hreal
  · rw [iNr (δ/12)]
    let H := s.parametrization.trans HB.symm
    let W' := (H.prodCongr (Homeomorph.refl unitInterval)).trans W
    exact ⟨D,sD,W',hcompact,c4s,hdis,aBz,hOf,arA,hclosure,
      fun z => hWO (H z.1,z.2),fun z => hWS (H z.1,z.2),hSC⟩
end PoincareMT.aY
end
section
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem ank.aavC
    {E E' X ι κ ν : Type*} [Qc E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qo E]
    [Qc E'] [Qi ℝ E'] [FiniteDimensional ℝ E']
    [Qb X] [T2Space X] [Finite κ] [Finite ν]
    {e : ι → Qa X V3} {Q F : Set X} {f : X → E'}
    (hno : ank e f Q)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hQ : Qe Q) (akn : j3 e Q)
    (B : ν → Set X) (sB : ∀ i, oG e (B i))
    (avM : Pairwise fun i j => Disjoint (B i) (B j))
    (cW : frontier Q = F ∪ ⋃ i, B i)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f (g '' K.space)) (hSQ : Disjoint (⋃ i, S i) Q)
    {V : κ → Type*} [∀ i, Qb (V i)]
    (A : ∀ i, Set (V i)) (HB : ∀ i, A i ≃ₜ S i)
    (c : ∀ i, V i × ℝ → X) (ε : κ → ℝ)
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1)
    (hc : ∀ i, Qj (c i) (A i ×ˢ Icc (-1 : ℝ) 1))
    (hci : ∀ i, Topology.IsEmbedding
      (fun z : (A i ×ˢ Icc (-1 : ℝ) 1 : Set (V i × ℝ)) => c i z))
    (hc0 : ∀ i (z : A i), c i ((z : V i),0) = (HB i z : X))
    (hopen : ∀ i, IsOpen (c i '' (A i ×ˢ Ioo (-ε i) (ε i))))
    (j6 : ∀ i (b : Bool),
      c i '' (A i ×ˢ ({if b then ε i else -ε i} : Set ℝ)) ⊆ Q)
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (hTF : Disjoint (interior (g '' convexHull ℝ (t : Set E))) F)
    {x : X} (hx : x ∈ (g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i)) :
    ¬ Disjoint
      (connectedComponentIn ((g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i)) x)
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) := by
  intro aso
  obtain ⟨i,D,hDt,⟨ball⟩,_⟩ := aavD
    he K hK g hg hgi S sS hS hdis ht ht4 x hx aso
  have hDg : D ⊆ g '' K.space :=
    hDt.trans (interior_subset.trans (image_mono (K.convexHull_subset_space ht)))
  have hcenter : c i '' (A i ×ˢ ({0} : Set ℝ)) = S i := by
    ext y
    constructor
    · rintro ⟨⟨z,u⟩,⟨hz,hu⟩,rfl⟩
      have hu0 : u = 0 := hu
      subst u
      rw [hc0 i ⟨z,hz⟩]
      exact (HB i ⟨z,hz⟩).property
    · intro hy
      let z := (HB i).symm ⟨y,hy⟩
      refine ⟨((z : V i),0),⟨z.property,rfl⟩,?_⟩
      exact (hc0 i z).trans (congrArg Subtype.val ((HB i).apply_symm_apply ⟨y,hy⟩))
  have hSne : (S i).Nonempty := (isConnected_iff_connectedSpace.mpr
    ((sS i).parametrization.connectedSpace_iff.mp (isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by simp) (0 : V3) zero_le_one)))).nonempty
  have hinj : InjOn (c i) (A i ×ˢ Icc (-1 : ℝ) 1) := by
    intro z hz w hw hzw
    exact congrArg Subtype.val ((hci i).injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) hzw)
  exact hno.aatg ball hQ akn B sB avM
    cW (hTF.mono (interior_subset.trans hDt) Subset.rfl) hf
    (hfi.mono hDg) (hSQ.mono (subset_iUnion S i) Subset.rfl)
    (hε i).1 (hε i).2 (hc i) hinj (hopen i) hcenter hSne (j6 i)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem ank.aar9
    {X E ι κ : Type*} [MetricSpace X] [Finite κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → OpenPartialHomeomorph X V3} {f : X → E}
    {R Q₀ : Set X} (O₀ S : κ → Set X)
    (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : IsCompact Q₀) (aVX : j3 e Q₀)
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : κ × Bool → Set X) (sB₀ : ∀ i, oG e (B₀ i))
    (a3r : Pairwise fun i j => Disjoint (B₀ i) (B₀ j))
    (a7b : ∀ i, B₀ i ⊆ closure (O₀ i.1))
    (aJg : frontier Q₀ = frontier R ∪ ⋃ i, B₀ i)
    (hno : ank e f Q₀)
    (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : IsCompact R) (he : j3 e R) (hSR : ∀ i, S i ⊆ interior R)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x)
    (i : κ) {D : Set X} (hD : IsCompact D) (hDc : IsConnected D)
    (hDR : D ⊆ interior R) (fsR : ∀ k, k ≠ i → Disjoint D (S k))
    (nZ : (S i ∩ D).Nonempty) :
    ∃ (Q : Set X) (B : κ × Bool → Set X) (sB : ∀ b, oG e (B b))
      (O : κ → Set X) (W : ∀ k, (S k × unitInterval) ≃ₜ closure (O k)) (a : X),
      let A := R \ ⋃ k : {k : κ // k ≠ i}, O k.val
      let C := connectedComponentIn A a
      Q = R \ ⋃ k, O k ∧ IsCompact Q ∧ j3 e Q ∧
      ank e f Q ∧
      (∀ k, IsOpen (O k) ∧ IsCompact (closure (O k)) ∧
        IsConnected (closure (O k)) ∧ closure (O k) ⊆ interior R) ∧
      Pairwise (fun k l => Disjoint (closure (O k)) (closure (O l))) ∧
      (∀ k z, (W k z : X) ∈ O k ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ k z, (W k z : X) ∈ S k ↔ (z.2 : ℝ) = 1/2) ∧
      (∀ k, S k ⊆ closure (O k)) ∧
      frontier Q = frontier R ∪ ⋃ b, B b ∧
      Pairwise (fun b c => Disjoint (B b) (B c)) ∧
      (∀ b, B b ⊆ closure (O b.1)) ∧
      a ∈ S i ∪ D ∧ IsCompact C ∧ IsConnected C ∧ j3 e C ∧
      S i ∪ D ⊆ interior C ∧ closure (O i) ⊆ interior C ∧
      IsCompact (C \ O i) ∧ j3 e (C \ O i) ∧
      ank e f (C \ O i) ∧
      frontier (C \ O i) = frontier C ∪ (B (i,false) ∪ B (i,true)) ∧
      frontier (O i) = B (i,false) ∪ B (i,true) ∧
      ∀ x ∈ C \ O i, connectedComponentIn (C \ O i) x = connectedComponentIn Q x := by
  classical
  obtain ⟨Q,B,H,sB,O,W,hQQ,cVd,aoW,hQ,akn,hO,blM,hinc,avM,hBsub,cW,
      hW,hcenter,hopen,hS,hSC,ake,kO⟩ :=
    hno.qO7 O₀ S W₀ a7a hQ₀ aVX hO₀ aYm a2c
      aEU aKi aQz B₀ sB₀ a3r a7b aJg sS hdis hR he hSR
      L g hg hgi hreal i hD fsR
  have hsconn := (sS i).isConnected
  have eyj : IsConnected (S i ∪ D) :=
    IsConnected.union nZ hsconn hDc
  have iL0 (k) (hki : k ≠ i) : Disjoint (S i ∪ D) (closure (O k)) := by
    apply disjoint_union_left.mpr
    exact ⟨(blM (Ne.symm hki)).mono_left (hSC i),kO k hki⟩
  obtain ⟨a,ha,hCc,bgj,aXy,hZC,bhY,bjI,bbm,mFO,mFP⟩ :=
    (aoW ▸ cVd).qLx O hR (fun k => (hO k).1)
      (fun k => (hO k).2.2.2) blM (aoW ▸ akn) i eyj
      (union_subset (hSR i) hDR) iL0
  let A := R \ ⋃ k : {k : κ // k ≠ i}, O k.val
  let C := connectedComponentIn A a
  have hAa : a ∈ A := connectedComponentIn_subset A a (interior_subset (hZC ha))
  have iNt : closure (O i) ⊆ interior A := by
    rw [(cU4 hR (fun k : {k : κ // k ≠ i} => (hO k.val).1)
      (fun k : {k : κ // k ≠ i} => (hO k.val).2.2.2)
      (fun k l hkl => blM (Subtype.val_injective.ne hkl))).2.1]
    intro x hx
    refine ⟨(hO i).2.2.2 hx,?_⟩
    intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (blM (Ne.symm k.property)) hx hk
  obtain ⟨x,hx⟩ := hsconn.nonempty
  have hxC : x ∈ C := interior_subset (hZC (Or.inl hx))
  have mFQ : closure (O i) ⊆ C := by
    have hh := (hO i).2.2.1.isPreconnected.subset_connectedComponentIn (hSC i hx)
      (iNt.trans interior_subset)
    rwa [←connectedComponentIn_eq hxC] at hh
  have b23 := (aoW ▸ akn).kbO O hR
    (fun k => (hO k).1) (fun k => (hO k).2.2.2) blM i
  let : LocallyPathConnectedSpace A := b23.locallyPathConnectedSpace
  obtain ⟨U,hU,hCU⟩ := b2Z (connectedComponentIn_subset A a)
    (bNc hAa)
  have iNu : closure (O i) ⊆ interior C := by
    rw [iL1 hU hCU]
    exact fun x hx => ⟨mFQ hx,iNt hx⟩
  have hOf : frontier (O i) = B (i,false) ∪ B (i,true) := by
    have hh := (cU4 hR (fun k => (hO k).1)
      (fun k => (hO k).2.2.2) blM).2.2.2.1 i
    rw [←aoW] at hh
    exact hh.symm.trans (hinc i)
  have hDf : frontier (C \ O i) = frontier C ∪ (B (i,false) ∪ B (i,true)) := by
    rw [(eBq hCc (hO i).1 iNu).2.2.1,hOf]
  refine ⟨Q,B,sB,O,W,a,aoW,hQ,akn,cVd,hO,blM,hopen,hS,hSC,cW,avM,hBsub,
    ha,hCc,bgj,aXy,hZC,iNu,bhY,bjI,mFO,hDf,hOf,?_⟩
  intro x hx
  rw [aoW]
  exact mFP x hx
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem aaTG
    {E : Type*} [Qo E] {s u t : Finset E}
    (hst : s ⊆ t) (hut : u ⊆ t) (hs : s.card = 3) (hu : u.card = 3)
    (ht : t.card = 4) (hne : s ≠ u) : (s ∩ u).card = 2 := by
  have kZ : s ∩ u ⊂ s := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left,fun he => hne
      (Finset.eq_of_subset_of_card_le (he ▸ Finset.inter_subset_right) (by omega))⟩
  have hlt := Finset.card_lt_card kZ
  have hle := Finset.card_le_card (Finset.union_subset hst hut)
  have hcount := Finset.card_union_add_card_inter s u
  omega
theorem mMM
    {E X ι : Type*} [Qc E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qo E] [Finite ι] [Qo ι]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    (cut rim : ι → Set E) (j8 : ∀ i, c8 (ℝ × ℝ) (cut i) (rim i))
    (hsub : ∀ i, cut i ⊆ convexHull ℝ (t : Set E))
    (lW : ∀ i, cut i ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = rim i)
    (hdis : Pairwise fun i j => Disjoint (cut i) (cut j))
    (aar : g '' (⋃ i, cut i) = S ∩ (g '' convexHull ℝ (t : Set E)))
    {B R : Set E} (hB : c8 (Fin 3 → ℝ) B R)
    (hR : R = B ∩ (intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ∪ ⋃ i, cut i))
    (oL : ∀ i, (B ∩ cut i).Nonempty → cut i ⊆ R)
    (hcomp : ∀ x ∈ B \ g ⁻¹' S,
      connectedComponentIn (convexHull ℝ (t : Set E) \ g ⁻¹' S) x = B \ g ⁻¹' S)
    (l7 : ∀ (f : ax2 K t)
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f).arc i : Set E)),
      (x : E) ∈ B → ConnectedComponents.mk x ∉ (D f).exceptional)
    (f u : ax2 K t) (hfu : f ≠ u)
    (k : (D f).aP7) (l : (D u).aP7)
    (hk : (D f).carrier k ⊆ B) (hl : (D u).carrier l ⊆ B)
    (nZ : ((D f).carrier k ∩ (D u).carrier l).Nonempty) :
    ∃ b c : Bool, (D f).aq4 k b = (D u).aq4 l c ∧
      (D f).carrier k ∩ (D u).carrier l = (D f).side k b ∧
      (D f).side k b = (D u).side l c := by
  classical
  let a := f.1.1 ∩ u.1.1
  have ha2 : a.card = 2 := aaTG f.2 u.2 f.1.2.2 u.1.2.2 ht4
    (fun he => hfu (Subtype.ext (Subtype.ext he)))
  have haK : a ∈ K.faces := K.down_closed f.1.2.1 Finset.inter_subset_left
    (Finset.card_pos.mp (by omega))
  have haf : convexHull ℝ (a : Set E) ⊆ intrinsicFrontier ℝ (convexHull ℝ (f.1.1 : Set E)) := by
    apply (K.indep f.1.2.1).bGV
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,fun he => by
      have hc := congrArg Finset.card he
      rw [ha2,f.1.2.2] at hc
      omega⟩
  have a8f {x : E} (hx : x ∈ (D f).carrier k ∩ (D u).carrier l) :
      x ∈ convexHull ℝ (a : Set E) := by
    change x ∈ convexHull ℝ ((f.1.1 ∩ u.1.1 : Finset E) : Set E)
    rw [Finset.coe_inter,←K.convexHull_inter_convexHull f.1.2.1 u.1.2.1]
    exact ⟨(D f).fuk k hx.1,(D u).fuk l hx.2⟩
  obtain ⟨x,hxk,hxl⟩ := nZ
  obtain ⟨b,⟨hxb,hba⟩,_⟩ := (D f).qXJ k haK ha2 hxk
    (haf (a8f ⟨hxk,hxl⟩)) (a8f ⟨hxk,hxl⟩)
  obtain ⟨v,m,c,hvf,hm,u6,kH,_⟩ := qXK K g hgi ht ht4
    D hB.isCompact.isClosed hcomp l7 f k b hk
  have hev : (D f).aq4 k b ⊆ v.1.1 := by
    change ({(D f).edge k b 0,(D f).edge k b 1} : Finset E) ⊆ v.1.1
    rw [u6]
    exact ((D v).cc3 m c).2.2.1
  have heu : (D f).aq4 k b ⊆ u.1.1 := hba ▸ Finset.inter_subset_right
  obtain ⟨o,_,ho⟩ := mMN ((D f).cc3 k b).2.2.1
    f.2 ((D f).cc3 k b).2.2.2.1 f.1.2.2 ht4
  have hvu : v = u := Subtype.ext (Subtype.ext
    ((ho v.1.1 ⟨v.2,v.1.2.2,hev,fun he => hvf (Subtype.ext (Subtype.ext he))⟩).trans
      (ho u.1.1 ⟨u.2,u.1.2.2,heu,fun he => hfu (Subtype.ext (Subtype.ext he.symm))⟩).symm))
  subst v
  have hxm : x ∈ (D u).carrier m := (D u).cVD m c (kH.subset hxb)
  have hml : m = l := by
    by_contra hne
    exact disjoint_left.mp (kgh K g hgi ht ht4 D
      cut rim j8 hsub lW hdis aar hB hR oL u hm hl hne) hxm hxl
  subst m
  refine ⟨b,c,u6,Subset.antisymm ?_ ?_,kH⟩
  · intro y hy
    obtain ⟨d,⟨hyd,hda⟩,_⟩ := (D f).qXJ k haK ha2 hy.1
      (haf (a8f hy)) (a8f hy)
    have hdb : d = b := (D f).qXL k (hda.trans hba.symm)
    exact hdb ▸ hyd
  · intro y hy
    exact ⟨(D f).cVD k b hy,(D u).cVD l c (kH.subset hy)⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem axw.mMV
    {E X ι : Type*} [Qc E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qo E] [Qo ι]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {s : Finset E}
    (D : axw K g S s) (cut : ι → Set E) (owner : D.Arc → ι)
    (ayR : ∀ a, D.arc a ⊆ cut (owner a))
    (kS : ∀ k i, D.carrier k ∩ cut i =
      (if owner (D.cap k false) = i then D.arc (D.cap k false) else ∅) ∪
      (if owner (D.cap k true) = i then D.arc (D.cap k true) else ∅))
    (k : D.aP7) (b : Bool) (i : ι) :
    (D.side k b ∩ cut i).Nonempty ↔
      owner (D.cap k false) = i ∨ owner (D.cap k true) = i := by
  constructor
  · rintro ⟨x,hxs,hxc⟩
    have hx := (kS k i).subset ⟨D.cVD k b hxs,hxc⟩
    by_cases h0 : owner (D.cap k false) = i
    · exact Or.inl h0
    by_cases h1 : owner (D.cap k true) = i
    · exact Or.inr h1
    simp [h0,h1] at hx
  · rintro (h | h)
    · obtain ⟨x,hxa,hxs⟩ := D.qX3 k false b
      exact ⟨x,hxs,h ▸ ayR _ hxa⟩
    · obtain ⟨x,hxa,hxs⟩ := D.qX3 k true b
      exact ⟨x,hxs,h ▸ ayR _ hxa⟩
theorem axw.mMU
    {E X ι : Type*} [Qc E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qo E] [Qo ι]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {s : Finset E}
    (D : axw K g S s) (cut : ι → Set E) (owner : D.Arc → ι)
    (ayR : ∀ a, D.arc a ⊆ cut (owner a))
    (kS : ∀ k i, D.carrier k ∩ cut i =
      (if owner (D.cap k false) = i then D.arc (D.cap k false) else ∅) ∪
      (if owner (D.cap k true) = i then D.arc (D.cap k true) else ∅))
    (k : D.aP7) (i : ι) :
    (D.carrier k ∩ cut i).Nonempty ↔
      owner (D.cap k false) = i ∨ owner (D.cap k true) = i := by
  constructor
  · intro hne
    by_cases h0 : owner (D.cap k false) = i
    · exact Or.inl h0
    by_cases h1 : owner (D.cap k true) = i
    · exact Or.inr h1
    rw [kS] at hne
    simp [h0,h1] at hne
  · intro hi
    obtain ⟨x,hxs,hxc⟩ := (D.mMV cut owner ayR kS k false i).mpr hi
    exact ⟨x,D.cVD k false hxs,hxc⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem qX4
    {E : Type*} [Qc E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {M C : Set E} (G : Square ≃ₜ M) (hG : G.f8) (hCM : C ⊆ M)
    (vertical : Bool) (u : I)
    (hC : ∀ x, (G x : E) ∈ C ↔
      (if vertical then (x : ℝ × ℝ).1 else (x : ℝ × ℝ).2) = u) :
    c8 ℝ C
      {(G ⟨(if vertical then ((u : ℝ),0) else (0,(u : ℝ))),by
        cases vertical <;> exact ⟨by first | exact u.2 | norm_num,
          by first | exact u.2 | norm_num⟩⟩ : E),
       (G ⟨(if vertical then ((u : ℝ),1) else (1,(u : ℝ))),by
        cases vertical <;> exact ⟨by first | exact u.2 | norm_num,
          by first | exact u.2 | norm_num⟩⟩ : E)} := by
  let F : ℝ →ᴬ[ℝ] (ℝ × ℝ) := if vertical then
    (ContinuousAffineMap.const ℝ ℝ (u : ℝ)).prod (ContinuousAffineMap.id ℝ ℝ)
    else (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ (u : ℝ))
  have hFi : Function.Injective F := by
    cases vertical
    · exact fun x y h => congrArg Prod.fst h
    · exact fun x y h => congrArg Prod.snd h
  have hFS : F '' I ⊆ Square := by
    rintro _ ⟨x,hx,rfl⟩
    cases vertical
    · exact ⟨hx,u.2⟩
    · exact ⟨u.2,hx⟩
  obtain ⟨f,hf,hfG⟩ := hG
  have hfi : InjOn f Square := by
    intro x hx y hy he
    exact congrArg Subtype.val (G.injective (Subtype.ext
      ((hfG ⟨x,hx⟩).trans (he.trans (hfG ⟨y,hy⟩).symm))))
  have hball := (bNe zero_lt_one F hFi.injOn).aqT hf hFS hfi
  have himage : f '' (F '' I) = C := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have he : (G ⟨x,hFS hx⟩ : E) ∈ C := by
        apply (hC _).mpr
        obtain ⟨z,hz,rfl⟩ := hx
        cases vertical <;> rfl
      exact (hfG ⟨x,hFS hx⟩) ▸ he
    · intro hy
      have hyM : y ∈ M := hCM hy
      let x := G.symm ⟨y,hyM⟩
      have hxC : (G x : E) ∈ C := by simpa [x] using hy
      have hx := (hC x).mp hxC
      have hxF : (x : ℝ × ℝ) ∈ F '' I := by
        cases vertical
        · exact ⟨(x : ℝ × ℝ).1,x.2.1,Prod.ext rfl hx.symm⟩
        · exact ⟨(x : ℝ × ℝ).2,x.2.2,Prod.ext hx.symm rfl⟩
      exact ⟨x,hxF,(hfG x).symm.trans (congrArg Subtype.val (G.apply_symm_apply _))⟩
  rw [himage,image_pair] at hball
  convert hball using 1 <;> congr 1
  · cases vertical <;> exact hfG ⟨F 0,hFS (mem_image_of_mem F ⟨le_rfl,zero_le_one⟩)⟩
  · congr 1
    cases vertical <;> exact hfG ⟨F 1,hFS (mem_image_of_mem F ⟨zero_le_one,le_rfl⟩)⟩
theorem axw.mMX
    {E X : Type*} [Qc E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qo E]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {s : Finset E}
    (D : axw K g S s) (k : D.aP7) :
    ∃ p : Bool → Bool → E,
      (∀ b, p b false ≠ p b true) ∧
      (∀ b, c8 ℝ (D.side k b) {p b false,p b true}) ∧
      (∀ a, c8 ℝ (D.arc (D.cap k a)) {p false a,p true a}) ∧
      ∀ a b, D.arc (D.cap k a) ∩ D.side k b = {p b a} := by
  obtain ⟨G,hG,hW,hZ,hL,hR⟩ := D.rectangle k
  let v (b : Bool) : I := ⟨if b then 1 else 0,by cases b <;> norm_num⟩
  let p (b a : Bool) : E := G ⟨((v b : ℝ),(v a : ℝ)),(v b).2,(v a).2⟩
  have hcap (a : Bool) (x : Square) : (G x : E) ∈ D.arc (D.cap k a) ↔
      (x : ℝ × ℝ).2 = v a := by cases a <;> first | exact hW x | exact hZ x
  have kH (b : Bool) (x : Square) : (G x : E) ∈ D.side k b ↔
      (x : ℝ × ℝ).1 = v b := by cases b <;> first | exact hL x | exact hR x
  have b2Q (a : Bool) : D.arc (D.cap k a) ⊆ D.carrier k := by
    intro x hx
    apply (D.e1Q k).1
    cases a
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
  refine ⟨p,?_,?_,?_,?_⟩
  · intro b he
    have hp := G.injective (Subtype.ext he)
    have hx := congrArg (fun x : Square => (x : ℝ × ℝ).2) hp
    change (0 : ℝ) = 1 at hx
    exact zero_ne_one hx
  · intro b
    exact qX4 G hG (D.cVD k b) true (v b) (kH b)
  · intro a
    exact qX4 G hG (b2Q a) false (v a) (hcap a)
  · intro a b
    ext x
    constructor
    · rintro ⟨hxc,hxs⟩
      let y := G.symm ⟨x,b2Q a hxc⟩
      have hGy : (G y : E) = x := congrArg Subtype.val (G.apply_symm_apply _)
      have hyc := (hcap a y).mp (hGy.symm ▸ hxc)
      have hys := (kH b y).mp (hGy.symm ▸ hxs)
      have he : y = ⟨((v b : ℝ),(v a : ℝ)),(v b).2,(v a).2⟩ :=
        Subtype.ext (Prod.ext hys hyc)
      exact hGy.symm.trans (congrArg (fun z : Square => (G z : E)) he)
    · rintro rfl
      exact ⟨(hcap a _).mpr rfl,(kH b _).mpr rfl⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "B" => agD (Fin 2) (Fin 1) L
theorem ab1e
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hI : alo e R) (hd : aex (Fin 2) (Fin 1) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 2) (Fin 1) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ g : H ≃ₜ H,
      bbz e d (bjS (Fin 2) (Fin 1) L g) ∧
      Nonempty (phi.HomotopyRel ⟨g, g.continuous⟩ B) ∧
      Nonempty ((ContinuousMap.id H).HomotopyRel ⟨g, g.continuous⟩ B) := by
  obtain ⟨j, hj, hi, hjR, kZ, lW⟩ :=
    ab1f hI.1 hd phi jw F
  exact ab0o hI hd phi jw F j hj hi hjR kZ lW
theorem ab0I
    {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    (Λ : Submodule ℤ (κ → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (e : α → Qa (lY ι κ Λ) V3)
    (d : β → Qa (lY ι κ Λ) V3)
    (hι : Fintype.card ι = 2) (hκ : Fintype.card κ = 1)
    (hd : aex ι κ Λ d)
    (hI : alo e (p7 ι κ Λ))
    (hJ : alo d (p7 ι κ Λ))
    (phi : C(abh ι κ Λ, abh ι κ Λ))
    (jw : aa8 e d (acD ι κ Λ phi))
    (kZ : phi ⁻¹' agD ι κ Λ = agD ι κ Λ)
    (F : (ContinuousMap.id (abh ι κ Λ)).HomotopyRel phi
      (agD ι κ Λ)) :
    ∃ g : abh ι κ Λ ≃ₜ abh ι κ Λ,
      bbz e d (bjS ι κ Λ g) ∧
      Nonempty (phi.HomotopyRel ⟨g, g.continuous⟩ (agD ι κ Λ)) ∧
      Nonempty ((ContinuousMap.id (abh ι κ Λ)).HomotopyRel
        ⟨g, g.continuous⟩ (agD ι κ Λ)) := by
  classical
  let τ : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  let σ : Fin 1 ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  obtain ⟨h, g, psi, hR, hg, hB, hconj, hd', hI', _, aad, _, ⟨F'⟩⟩ :=
    m7M τ σ L Λ e d hd hI hJ phi jw kZ F
  obtain ⟨f, hf, ⟨Hf⟩, _⟩ := ab1e hI' hd' psi aad F'
  exact m7N h g hR hg hB phi psi hconj F f hf Hf
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
set_option maxHeartbeats 800000 in
theorem ab65
    {E ι κ : Type*} [TopologicalSpace E] [Zero E]
    (e : ι → OpenPartialHomeomorph X0 V3) (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (heR : j3 e R) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < p)
    (he : j3 e (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (heC : j3 e (R ∩ wM phi ⁻¹' AddCircle.nV p b (a + p)))
    (cW : frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM phi ⁻¹' {(a : C0)}) ∪
          (R ∩ wM phi ⁻¹' {(b : C0)})))
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bEk e R phi (theta : C0))
    (hne : ∀ theta ∈ ({a, b} : Set ℝ),
      (frontier R ∩ wM phi ⁻¹' {(theta : C0)}).Nonempty)
    {K : Set E} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X0)
    (hc : ContinuousOn c (K ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ioo (-r) r)))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2)
    (zW : ∀ z ∈ K ×ˢ Icc (-r) r,
      wM phi (c z) = wM phi (c (z.1, 0))) :
    ∃ (psi : C(H0, H0)) (A : Set X0), IsCompact A ∧ A ⊆ interior R ∧
      (∀ x ∉ A, q5 psi x = q5 phi x) ∧
      rG psi = rG phi ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      Nonempty ((q5 phi).HomotopyRel (q5 psi) (interior R)ᶜ) ∧
      (∀ side : Bool,
        let N := R ∩ wM psi ⁻¹'
          AddCircle.nV p (if side then b else a) (if side then a + p else b)
        j3 e N ∧ frontier N = (N ∩ frontier R) ∪
          ((R ∩ wM psi ⁻¹' {(a : C0)}) ∪
            (R ∩ wM psi ⁻¹' {(b : C0)})) ∧
        ∀ theta ∈ ({a, b} : Set ℝ),
          let S := R ∩ wM psi ⁻¹' {(theta : C0)}
          ∃ hSN : S ⊆ N, ∀ x : S,
            Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x)) ∧
      ∀ theta ∈ ({a, b} : Set ℝ),
        let S := R ∩ wM psi ⁻¹' {(theta : C0)}
        S.Nonempty ∧ ∀ x : S,
          Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x) := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : TopologicalSpace.MetrizableSpace X0 :=
    (afz.trans ahg).isEmbedding.metrizableSpace
  let : MetricSpace X0 := TopologicalSpace.metrizableSpaceMetric X0
  obtain ⟨psi, A, hA, hAR, nT, hnormal, aad, aXE, auY, b3G, aJO⟩ :=
    ab8z e d hd phi jw F0 heR ha hab
      (by simpa using hb) he heC cW hreg (fun theta ht =>
        (hne theta ht).mono (inter_subset_inter_left _ heR.closed.frontier_subset))
  let q := wM psi
  let face (theta : ℝ) := R ∩ q ⁻¹' {(theta : C0)}
  let lo (side : Bool) : ℝ := if side then b else a
  let up (side : Bool) : ℝ := if side then a + p else b
  let cut (side : Bool) : ℝ := if side then (a + b) / 2 else 0
  let slab (side : Bool) := R ∩ q ⁻¹' AddCircle.nV p (lo side) (up side)
  have bvl (x : X0) (hx : x ∉ A) : q x = wM phi x := by
    rw [bnI, bnI, nT x hx]
  obtain ⟨delta, qAS, _, hcd, hid, hod, hsd, hpd⟩ :=
    Poincare.Topology.ab76 hK hr c hc hi ho
      hzero kH (wM phi) q zW hA hAR bvl
  have e43 (theta : ℝ) (ht : theta ∈ ({a, b} : Set ℝ)) : (face theta).Nonempty := by
    obtain ⟨x, hxB, hxq⟩ := hne theta ht
    exact ⟨x, heR.closed.frontier_subset hxB,
      (bvl x (fun h => hxB.2 (hAR h))).trans hxq⟩
  have hinj (side : Bool) (theta : ℝ) (ht : theta ∈ ({a, b} : Set ℝ)) :
      ∃ hSN : face theta ⊆ slab side, ∀ x : face theta,
        Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x) := by
    obtain ⟨heN, hfN, hkN⟩ := aJO side
    have hSN : face theta ⊆ slab side := by
      intro x hx
      apply heN.closed.frontier_subset
      rw [hfN]
      apply Or.inr
      rcases ht with ht | ht
      · exact Or.inl (show x ∈ face a from (show theta = a from ht) ▸ hx)
      · exact Or.inr (show x ∈ face b from (show theta = b from ht) ▸ hx)
    obtain ⟨_, hk⟩ := hkN theta ht
    exact ⟨hSN, Poincare.Topology.ab8e
      hK qAS c hcd hid hod hzero hsd q hpd theta hSN hk⟩
  have aCa (side : Bool) (theta : ℝ) (ht : theta ∈ ({a, b} : Set ℝ))
      (x : X0) (hx : x ∈ face theta ∩ frontier R) :
      ∃ (normal tangent : V3 →ᴬ[ℝ] ℝ) (w v : V3) (G : OpenPartialHomeomorph X0 V3),
        normal.contLinear w = 1 ∧ normal.contLinear v = 0 ∧ tangent.contLinear v = 1 ∧
        x ∈ G.source ∧ (∀ y ∈ G.source, y ∈ slab side ↔ 0 ≤ normal (G y)) ∧
        ∀ y ∈ G.source, y ∈ face theta ↔ normal (G y) = 0 ∧ tangent (G y) ≤ 0 := by
    obtain ⟨theta', ht', heq⟩ : ∃ theta' ∈ ({lo side, up side} : Set ℝ),
        (theta' : C0) = (theta : C0) := by
      cases side with
      | false => exact ⟨theta, ht, rfl⟩
      | true =>
        rcases ht with ht | ht
        · exact ⟨a + p, Or.inr rfl, by rw [AddCircle.coe_add_period, show theta = a from ht]⟩
        · exact ⟨b, Or.inl rfl, by rw [show theta = b from ht]⟩
    have hl : cut side < lo side := by cases side <;> dsimp [cut, lo] <;> linarith
    have hlu : lo side < up side := by cases side <;> dsimp [lo, up] <;> linarith
    have hu : up side < cut side + p := by cases side <;> dsimp [cut, up] <;> linarith
    have a2v : bEk e R phi (theta' : C0) := heq.symm ▸ hreg theta ht
    have hx' : x ∈ (R ∩ wM psi ⁻¹' {(theta' : C0)}) ∩ frontier R :=
      heq.symm ▸ hx
    obtain ⟨normal, tangent, w, v, G, hw, hv, htv, hxG, _, _, hN, _, hS⟩ :=
      rs8 e phi psi hA.isClosed hAR
        nT hl hlu hu ht' a2v hx'
    refine ⟨normal, tangent, w, v, G, hw, hv, htv, hxG, hN, ?_⟩
    simpa only [heq] using hS
  have hclosed (theta : ℝ) : IsClosed (face theta) :=
    heR.closed.inter (isClosed_singleton.preimage q.continuous)
  have hdis : Disjoint (face a) (face b) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)
      (show b ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)).mp (hx.2.symm.trans hy.2))
  have afn := acr.gX0 p ha hab (by simpa using hb)
  have gdi := (AddCircle.br5 p a b).isClosed
  have gdj : AddCircle.nV p a b ∩ AddCircle.nV p b (a + p) =
      {(a : C0), (b : C0)} := by
    calc
      _ = frontier (AddCircle.nV p a b) := by
        rw [frontier, gdi.closure_eq]
        change _ = AddCircle.nV p a b ∩ (interior (AddCircle.nV p a b))ᶜ
        rw [afn]
      _ = _ := AddCircle.dJZ p ha hab.le hb
  have hcover : slab false ∪ slab true = R := by
    apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
    intro x hx
    by_cases h : q x ∈ interior (AddCircle.nV p a b)
    · exact Or.inl ⟨hx, show q x ∈ AddCircle.nV p a b from interior_subset h⟩
    · exact Or.inr ⟨hx, show q x ∈ AddCircle.nV p b (a + p) from afn ▸ h⟩
  have nZ : slab false ∩ slab true = face a ∪ face b := by
    ext x
    change (x ∈ R ∧ q x ∈ AddCircle.nV p a b) ∧
      (x ∈ R ∧ q x ∈ AddCircle.nV p b (a + p)) ↔ _
    rw [and_and_and_comm, and_self, ← mem_inter_iff, gdj]
    simp only [mem_insert_iff, mem_singleton_iff, mem_union, face, mem_inter_iff, mem_preimage]
    tauto
  have a2j := acr.m74 e
    (inter_subset_left : slab false ⊆ R) (inter_subset_left : slab true ⊆ R) hcover nZ
    ((e43 a (Or.inl rfl)).mono subset_union_left) isClosed_frontier (hclosed a) (hclosed b) hdis (by
      intro T hT
      obtain ⟨side, rfl⟩ : ∃ side : Bool, T = slab side := by
        rcases hT with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      obtain ⟨heN, hfN, _⟩ := aJO side
      refine ⟨a09.of_isClosed_subset heN.closed (subset_univ _),
        heN, hfN, ?_⟩
      intro P hP
      obtain ⟨theta, ht, rfl⟩ : ∃ theta ∈ ({a, b} : Set ℝ), P = face theta := by
        rcases hP with h | h
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨b, Or.inr rfl, h⟩
      exact ⟨hinj side theta ht, aCa side theta ht⟩)
  refine ⟨psi, A, hA, hAR, nT, hnormal, aad, aXE, auY, b3G,
    fun side => ⟨(aJO side).1, (aJO side).2.1, hinj side⟩, ?_⟩
  intro theta ht
  have hP : face theta ∈ ({face a, face b} : Set (Set X0)) := by
    rcases ht with ht | ht
    · exact Or.inl (congrArg face ht)
    · exact Or.inr (congrArg face ht)
  exact ⟨e43 theta ht, (a2j _ hP).choose_spec⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
set_option maxHeartbeats 800000 in
theorem ab38
    {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3) (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (heR : j3 e R) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < p)
    (he : j3 e (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
    (heC : j3 e (R ∩ aau phi ⁻¹' AddCircle.nV p b (a + p)))
    (cW : frontier (R ∩ aau phi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ aau phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ aau phi ⁻¹' {(a : C0)}) ∪
          (R ∩ aau phi ⁻¹' {(b : C0)})))
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bVg e R phi (theta : C0))
    (hne : ∀ theta ∈ ({a, b} : Set ℝ),
      (frontier R ∩ aau phi ⁻¹' {(theta : C0)}).Nonempty) :
    ∃ (psi : C(H0, H0)) (A : Set X0), IsCompact A ∧ A ⊆ interior R ∧
      (∀ x ∉ A, q5 psi x = q5 phi x) ∧
      rG psi = rG phi ∧
      wM psi = wM phi ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      Nonempty ((q5 phi).HomotopyRel (q5 psi) (interior R)ᶜ) ∧
      (∀ side : Bool,
        let N := R ∩ aau psi ⁻¹'
          AddCircle.nV p (if side then b else a) (if side then a + p else b)
        j3 e N ∧ frontier N = (N ∩ frontier R) ∪
          ((R ∩ aau psi ⁻¹' {(a : C0)}) ∪
            (R ∩ aau psi ⁻¹' {(b : C0)})) ∧
        ∀ theta ∈ ({a, b} : Set ℝ),
          let S := R ∩ aau psi ⁻¹' {(theta : C0)}
          ∃ hSN : S ⊆ N, ∀ x : S,
            Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x)) ∧
      ∀ theta ∈ ({a, b} : Set ℝ),
        let S := R ∩ aau psi ⁻¹' {(theta : C0)}
        S.Nonempty ∧ ∀ x : S,
          Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x) := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : TopologicalSpace.MetrizableSpace X0 :=
    (afz.trans ahg).isEmbedding.metrizableSpace
  let : MetricSpace X0 := TopologicalSpace.metrizableSpaceMetric X0
  obtain ⟨psi, A, hA, hAR, nT, hnormal, kJ, aad, aXE, auY, b3G, aJO⟩ :=
    ab5s e d hd phi jw F0 heR ha hab
      (by simpa using hb) he heC cW hreg (fun theta ht =>
        (hne theta ht).mono (inter_subset_inter_left _ heR.closed.frontier_subset))
  let q := aau psi
  let face (theta : ℝ) := R ∩ q ⁻¹' {(theta : C0)}
  let lo (side : Bool) : ℝ := if side then b else a
  let up (side : Bool) : ℝ := if side then a + p else b
  let cut (side : Bool) : ℝ := if side then (a + b) / 2 else 0
  let slab (side : Bool) := R ∩ q ⁻¹' AddCircle.nV p (lo side) (up side)
  have bvl (x : X0) (hx : x ∉ A) : q x = aau phi x := by
    rw [bBy, bBy, nT x hx]
  have e43 (theta : ℝ) (ht : theta ∈ ({a, b} : Set ℝ)) : (face theta).Nonempty := by
    obtain ⟨x, hxB, hxq⟩ := hne theta ht
    exact ⟨x, heR.closed.frontier_subset hxB,
      (bvl x (fun h => hxB.2 (hAR h))).trans hxq⟩
  have aCa (side : Bool) (theta : ℝ) (ht : theta ∈ ({a, b} : Set ℝ))
      (x : X0) (hx : x ∈ face theta ∩ frontier R) :
      ∃ (normal tangent : V3 →ᴬ[ℝ] ℝ) (w v : V3) (G : OpenPartialHomeomorph X0 V3),
        normal.contLinear w = 1 ∧ normal.contLinear v = 0 ∧ tangent.contLinear v = 1 ∧
        x ∈ G.source ∧ (∀ y ∈ G.source, y ∈ slab side ↔ 0 ≤ normal (G y)) ∧
        (∀ y ∈ G.source, y ∈ slab side ∩ frontier R ↔
          normal (G y) = 0 ∧ 0 ≤ tangent (G y)) ∧
        ∀ y ∈ G.source, y ∈ face theta ↔ normal (G y) = 0 ∧ tangent (G y) ≤ 0 := by
    obtain ⟨theta', ht', heq⟩ : ∃ theta' ∈ ({lo side, up side} : Set ℝ),
        (theta' : C0) = (theta : C0) := by
      cases side with
      | false => exact ⟨theta, ht, rfl⟩
      | true =>
        rcases ht with ht | ht
        · exact ⟨a + p, Or.inr rfl, by rw [AddCircle.coe_add_period, show theta = a from ht]⟩
        · exact ⟨b, Or.inl rfl, by rw [show theta = b from ht]⟩
    have hl : cut side < lo side := by cases side <;> dsimp [cut, lo] <;> linarith
    have hlu : lo side < up side := by cases side <;> dsimp [lo, up] <;> linarith
    have hu : up side < cut side + p := by cases side <;> dsimp [cut, up] <;> linarith
    have a2v : bVg e R phi (theta' : C0) := heq.symm ▸ hreg theta ht
    have hx' : x ∈ (R ∩ aau psi ⁻¹' {(theta' : C0)}) ∩ frontier R :=
      heq.symm ▸ hx
    obtain ⟨normal, tangent, w, v, G, hw, hv, htv, hxG, _, _, hN, hO, hS⟩ :=
      rri e phi psi hA.isClosed hAR
        nT hl hlu hu ht' a2v hx'
    refine ⟨normal, tangent, w, v, G, hw, hv, htv, hxG, hN, hO, ?_⟩
    simpa only [heq] using hS
  have hinj (side : Bool) (theta : ℝ) (ht : theta ∈ ({a, b} : Set ℝ)) :
      ∃ hSN : face theta ⊆ slab side, ∀ x : face theta,
        Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x) := by
    obtain ⟨heN, hfN, hkN⟩ := aJO side
    obtain ⟨other, abZ, rsb⟩ : ∃ other ∈ ({a, b} : Set ℝ),
        theta ≠ other ∧ ({theta, other} : Set ℝ) = {a, b} := by
      rcases ht with rfl | rfl
      · exact ⟨b, Or.inr rfl, hab.ne, rfl⟩
      · exact ⟨a, Or.inl rfl, hab.ne.symm, pair_comm _ _⟩
    have hf : frontier (slab side) =
        (slab side ∩ frontier R) ∪ (face theta ∪ face other) := by
      rw [hfN]
      congr 1
      have hs := congrArg (fun V : Set ℝ => ⋃ t ∈ V, face t) rsb.2
      simpa only [biUnion_pair] using hs.symm
    have hd : Disjoint (face theta) (face other) := by
      apply disjoint_left.mpr
      intro x hx hy
      have hI (t : ℝ) (ht : t ∈ ({a, b} : Set ℝ)) : t ∈ Ico (0 : ℝ) (0 + p) := by
        rcases ht with rfl | rfl <;> constructor <;> linarith
      exact rsb.1 ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hI theta ht)
        (hI other abZ)).mp (hx.2.symm.trans hy.2))
    obtain ⟨hMN, hk⟩ := hkN theta ht
    exact ab5f e
      (a09.of_isClosed_subset heN.closed (subset_univ _)) heN
      (heR.closed.inter (isClosed_singleton.preimage q.continuous))
      (heR.closed.inter (isClosed_singleton.preimage q.continuous)) hf hd
      (aCa side theta ht) hMN hk
  have hclosed (theta : ℝ) : IsClosed (face theta) :=
    heR.closed.inter (isClosed_singleton.preimage q.continuous)
  have hdis : Disjoint (face a) (face b) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)
      (show b ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)).mp (hx.2.symm.trans hy.2))
  have afn := acr.gX0 p ha hab (by simpa using hb)
  have gdi := (AddCircle.br5 p a b).isClosed
  have gdj : AddCircle.nV p a b ∩ AddCircle.nV p b (a + p) =
      {(a : C0), (b : C0)} := by
    calc
      _ = frontier (AddCircle.nV p a b) := by
        rw [frontier, gdi.closure_eq]
        change _ = AddCircle.nV p a b ∩ (interior (AddCircle.nV p a b))ᶜ
        rw [afn]
      _ = _ := AddCircle.dJZ p ha hab.le hb
  have hcover : slab false ∪ slab true = R := by
    apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
    intro x hx
    by_cases h : q x ∈ interior (AddCircle.nV p a b)
    · exact Or.inl ⟨hx, show q x ∈ AddCircle.nV p a b from interior_subset h⟩
    · exact Or.inr ⟨hx, show q x ∈ AddCircle.nV p b (a + p) from afn ▸ h⟩
  have nZ : slab false ∩ slab true = face a ∪ face b := by
    ext x
    change (x ∈ R ∧ q x ∈ AddCircle.nV p a b) ∧
      (x ∈ R ∧ q x ∈ AddCircle.nV p b (a + p)) ↔ _
    rw [and_and_and_comm, and_self, ← mem_inter_iff, gdj]
    simp only [mem_insert_iff, mem_singleton_iff, mem_union, face, mem_inter_iff, mem_preimage]
    tauto
  have a2j := acr.m74 e
    (inter_subset_left : slab false ⊆ R) (inter_subset_left : slab true ⊆ R) hcover nZ
    ((e43 a (Or.inl rfl)).mono subset_union_left) isClosed_frontier (hclosed a) (hclosed b) hdis (by
      intro T hT
      obtain ⟨side, rfl⟩ : ∃ side : Bool, T = slab side := by
        rcases hT with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      obtain ⟨heN, hfN, _⟩ := aJO side
      refine ⟨a09.of_isClosed_subset heN.closed (subset_univ _),
        heN, hfN, ?_⟩
      intro P hP
      obtain ⟨theta, ht, rfl⟩ : ∃ theta ∈ ({a, b} : Set ℝ), P = face theta := by
        rcases hP with h | h
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨b, Or.inr rfl, h⟩
      refine ⟨hinj side theta ht, ?_⟩
      intro x hx
      obtain ⟨normal, tangent, w, v, G, hw, hv, htv, hxG, hN, _, hS⟩ :=
        aCa side theta ht x hx
      exact ⟨normal, tangent, w, v, G, hw, hv, htv, hxG, hN, hS⟩)
  refine ⟨psi, A, hA, hAR, nT, hnormal, kJ, aad, aXE, auY, b3G,
    fun side => ⟨(aJO side).1, (aJO side).2.1, hinj side⟩, ?_⟩
  intro theta ht
  have hP : face theta ∈ ({face a, face b} : Set (Set X0)) := by
    rcases ht with ht | ht
    · exact Or.inl (congrArg face ht)
    · exact Or.inr (congrArg face ht)
  exact ⟨e43 theta ht, (a2j _ hP).choose_spec⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
def dKf {ι κ : Type*}
    (e : ι → Qa X0 V3)
    (d : κ → Qa X0 V3)
    (phi : C(H0, H0)) (n : ℕ) : Prop :=
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ psi : C(H0, H0),
        aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
        Nonempty (phi.HomotopyRel psi B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
        let q := rG psi
        let R := q ⁻¹' AddCircle.nV p a b
        j3 e R ∧ frontier R = q ⁻¹' {(a : C0), (b : C0)} ∧
        alo e R ∧ alo e (interior R)ᶜ ∧
        (∀ x : frontier R, Function.Injective
          (FundamentalGroup.map (VanKampen.inclusion (frontier R)) x)) ∧
        (∀ T ∈ ({R, (interior R)ᶜ} : Set (Set X0)), ∀ x : T,
          Function.Injective (FundamentalGroup.map (VanKampen.inclusion T) x)) ∧
        ∃ (a7o a7p : Set X0)
          (lower : arQ e a7o (q ⁻¹' {(a : C0)}))
          (upper : arQ e a7p (q ⁻¹' {(b : C0)})),
          lower.count + upper.count = n ∧
          (∀ i, ¬ Nonempty (oG e (lower.components i))) ∧
          (∀ i, ¬ Nonempty (oG e (upper.components i))) ∧
          (∀ i (x : lower.components i), Nontrivial (FundamentalGroup (lower.components i) x)) ∧
          (∀ i (x : upper.components i), Nontrivial (FundamentalGroup (upper.components i) x))
theorem ab2q {ι κ : Type*}
    (e : ι → Qa X0 V3)
    (d : κ → Qa X0 V3)
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0) :
    ∃ n, dKf e d phi n ∧
      ∀ m, dKf e d phi m → n ≤ m := by
  classical
  have hex : ∃ n, dKf e d phi n := by
    obtain ⟨a, ha, b, hb, psi, aad, H, auY, he, cW, hIR, hIT,
        ab2r, ab2s, a7o, a7p, lower, upper, fyn, fyo,
        b8c, b8d⟩ :=
      ab2t e d hI hd phi jw F
    exact ⟨lower.count + upper.count, a, ha, b, hb, psi, aad, H, auY,
      he, cW, hIR, hIT, ab2r, ab2s, a7o, a7p, lower, upper, rfl,
      fyn, fyo, b8c, b8d⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hm => Nat.find_min' hex hm⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab2J
    (psi : C(H0, H0)) (auY : (ContinuousMap.id H0).HomotopyRel psi B0)
    {R : Set X0} {a b : ℝ}
    (ha : a ∈ Ioo (p / 4) (p / 3)) (hb : b ∈ Ioo (2 * p / 3) (3 * p / 4))
    (cW : frontier R = rG psi ⁻¹' {(a : C0), (b : C0)})
    (fyp : ∀ x : frontier R, Function.Injective
      (FundamentalGroup.map (VanKampen.inclusion (frontier R)) x)) :
    ∀ theta ∈ ({(a : C0), (b : C0)} : Set C0),
      ∀ x : rG psi ⁻¹' {theta},
        Function.Injective (FundamentalGroup.map
          (VanKampen.inclusion (rG psi ⁻¹' {theta})) x) ∧
        Function.Injective (FundamentalGroup.map (i0a psi theta) x) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let q := rG psi
  let A := q ⁻¹' {(a : C0)}
  let B := q ⁻¹' {(b : C0)}
  have hA : IsClosed A := isClosed_singleton.preimage q.continuous
  have hB : IsClosed B := isClosed_singleton.preimage q.continuous
  have hab : (a : C0) ≠ (b : C0) := by
    intro h
    have haP : a ∈ Ico (0 : ℝ) (0 + p) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hbP : b ∈ Ico (0 : ℝ) (0 + p) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico haP hbP).mp h
    linarith [ha.2, hb.1]
  have hAB : Disjoint A B := Set.disjoint_left.mpr (fun _ hx hy => hab (hx.symm.trans hy))
  have hsplit : frontier R = A ∪ B := by
    rw [cW]
    ext x
    simp [A, B, q]
  have rqH {S T : Set X0} (hS : IsClosed S) (hT : IsClosed T)
      (hST : Disjoint S T) (hsplit : frontier R = S ∪ T) (x : S) :
      Function.Injective (FundamentalGroup.map (VanKampen.inclusion S) x) := by
    have hSF : S ⊆ frontier R := hsplit.symm ▸ subset_union_left
    have hinj := FundamentalGroup.rqI
      hS hT hST hsplit hSF x
    have xg : VanKampen.inclusion S =
        (VanKampen.inclusion (frontier R)).comp (ContinuousMap.inclusion hSF) := rfl
    rw [xg, FundamentalGroup.map_comp]
    exact (fyp (ContinuousMap.inclusion hSF x)).comp hinj
  intro theta lX x
  have hi : Function.Injective
      (FundamentalGroup.map (VanKampen.inclusion (q ⁻¹' {theta})) x) := by
    rcases lX with rfl | rfl
    · exact rqH hA hB hAB hsplit x
    · exact rqH hB hA hAB.symm (hsplit.trans (union_comm A B)) x
  exact ⟨hi, m9g psi auY theta x hi⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
private structure iZ5 {α β : Type*}
    (e : α → Qa X V3) (d : β → Qa X V3)
    (phi : C(H, H)) (a b : ℝ) where
  map : C(H, H)
  support : Set X
  cDk : Qe support
  dhT : support ⊆ interior R
  fixed : ∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ support →
    map x = phi x
  pl : aa8 e d (acD (Fin 1) (Fin 2) L map)
  cFb : phi.HomotopyRel map B
  cdr : (ContinuousMap.id H).HomotopyRel map B
  domain : j3 e (wQ map a b)
  iZ6 : j3 e (wQ map b (a + p))
  frontier_eq : frontier (wQ map a b) = (wQ map a b ∩ frontier R) ∪
    (v7 map (a : C) ∪ v7 map (b : C))
  m89 : frontier (wQ map b (a + p)) =
    (wQ map b (a + p) ∩ frontier R) ∪
      (v7 map (a : C) ∪ v7 map (b : C))
  aBy : map ⁻¹' B = phi ⁻¹' B
  model : arQ e (wQ map a b) (frontier (wQ map a b))
private theorem m9a
    {α : Type*} {e : α → Qa X V3}
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B) {a b : ℝ}
    (he : j3 e (wQ phi a b)) {theta theta' : C}
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi theta ∪ v7 phi theta')) :
    Nonempty (arQ e (wQ phi a b) (frontier (wQ phi a b))) := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  have hne : (frontier (wQ phi a b)).Nonempty :=
    (ko5 phi theta F).mono (fun _ hx => cW.symm.subset (Or.inr (Or.inl hx)))
  exact he.gXZ (bRh phi a b)
    (hne.mono he.closed.frontier_subset) isClosed_empty isClosed_frontier (by simp)
    (empty_union _).symm hne
theorem abY4
    {α β : Type*} (e : α → OpenPartialHomeomorph X V3)
    (d : β → OpenPartialHomeomorph X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (he : j3 e (wQ phi a b))
    (he' : j3 e (wQ phi b (a + p)))
    (hf : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    (hf' : frontier (wQ phi b (a + p)) = (wQ phi b (a + p) ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C))) :
    ∃ (psi : C(H, H)) (K : Set X), IsCompact K ∧ K ⊆ interior R ∧
        (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ K →
          psi x = phi x) ∧
        aa8 e d (acD (Fin 1) (Fin 2) L psi) ∧
        Nonempty (phi.HomotopyRel psi B) ∧ Nonempty ((ContinuousMap.id H).HomotopyRel psi B) ∧
        psi ⁻¹' B = phi ⁻¹' B ∧
        ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
          let N := wQ psi uv.1 uv.2
          IsCompact N ∧ ∃ he : j3 e N,
            frontier N = (N ∩ frontier R) ∪
              (v7 psi (uv.1 : C) ∪ v7 psi (uv.2 : C)) ∧
            ∀ theta ∈ ({uv.1, uv.2} : Set ℝ),
              let M := v7 psi (theta : C) \ frontier R
              ∃ hMF : M ⊆ frontier N, ∀ x : M, ∀ c : FundamentalGroup M x,
                FundamentalGroup.map
                  (ContinuousMap.inclusion (hMF.trans he.closed.frontier_subset)) x c = 1 →
                FundamentalGroup.map (ContinuousMap.inclusion hMF) x c = 1 := by
  classical
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  have habq : (a : C) ≠ (b : C) := by
    intro h
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)
      (show b ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)).mp h)
  have hdis (psi : C(H, H)) :
      Disjoint (v7 psi (a : C)) (v7 psi (b : C)) := by
    rw [bpG, bpG]
    exact disjoint_left.mpr (fun _ hx hy => habq (hx.2.symm.trans hy.2))
  obtain ⟨model⟩ := m9a phi F0 he hf
  let initial : iZ5 e d phi a b :=
    ⟨phi, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl, jw,
      ContinuousMap.HomotopyRel.refl phi B, F0, he, he', hf, hf', rfl, model⟩
  have hex : ∃ n : ℕ, ∃ s : iZ5 e d phi a b, s.model.complexity = n :=
    ⟨initial.model.complexity, initial, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  have aFM (t : iZ5 e d phi a b) :
      s.model.complexity ≤ t.model.complexity := by
    rw [hs]
    exact Nat.find_min' hex ⟨t, rfl⟩
  have hsupport (psi : C(H, H)) (A : Set X)
      (hfix : ∀ x : H,
        ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ interior A → psi x = s.map x) :
      ∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ s.support ∪ A →
        psi x = phi x := by
    intro x hx
    exact (hfix x (fun h => hx (Or.inr (interior_subset h)))).trans
      (s.fixed x (fun h => hx (Or.inl h)))
  refine ⟨s.map, s.support, s.cDk, s.dhT, s.fixed,
    s.pl, ⟨s.cFb⟩, ⟨s.cdr⟩, s.aBy, ?_⟩
  intro uv huv
  rcases huv with huv | huv
  · change uv = (a, b) at huv
    subst uv
    refine ⟨bRh s.map a b, s.domain, s.frontier_eq, ?_⟩
    intro theta lX
    obtain ⟨hMF, halt⟩ := rph e s.map lX
      s.domain s.frontier_eq (hdis s.map)
    refine ⟨hMF, ?_⟩
    intro x
    obtain hker | ⟨j, rim, hj, hi, hjN, blP, kZ, kO, anv⟩ := halt x
    · exact hker
    · let e2q := (ContinuousMap.inclusion hMF).comp rim
      have gc7 (z : Metric.sphere (0 : Fin 2 → ℝ) 1) : (e2q z : X) = j z := (blP z).symm
      have bNk (z : Metric.sphere (0 : Fin 2 → ℝ) 1) :
          j z ∈ v7 s.map (theta : C) := by
        rw [blP z]
        exact (rim z).property.1
      obtain ⟨psi, A, hA, hAR, hfix, aad, ⟨m9b⟩, ⟨auY⟩, _, cJ8, iZ7,
          m9c, _, ddS, hfcomp, aLy, hdec⟩ :=
        rpi hd s.pl s.cdr ha hab
          (by simpa only [zero_add] using hb) lX s.iZ6
          (bRh s.map a b) s.domain s.frontier_eq (hdis s.map) s.model
          hj hi hjN kZ kO e2q gc7 bNk anv
      let t : iZ5 e d phi a b :=
        ⟨psi, s.support ∪ A, s.cDk.union hA, union_subset s.dhT hAR,
          hsupport psi A hfix, aad, s.cFb.trans m9b, auY,
          cJ8, ddS, iZ7, hfcomp, m9c.trans s.aBy, aLy⟩
      exact (Nat.not_lt_of_ge (aFM t) hdec).elim
  · change uv = (b, a + p) at huv
    subst uv
    have hfm : frontier (wQ s.map b (a + p)) =
        (wQ s.map b (a + p) ∩ frontier R) ∪
          (v7 s.map (b : C) ∪ v7 s.map ((a + p : ℝ) : C)) := by
      simpa only [AddCircle.coe_add_period, union_comm] using s.m89
    have hdm : Disjoint (v7 s.map (b : C))
        (v7 s.map ((a + p : ℝ) : C)) := by
      simpa only [AddCircle.coe_add_period] using (hdis s.map).symm
    obtain ⟨a8r⟩ := m9a s.map s.cdr
      s.iZ6 s.m89
    have aUe := rnF hd s.map s.pl s.cdr ha hab hb
      s.frontier_eq s.m89 s.model a8r
    refine ⟨bRh s.map b (a + p), s.iZ6, hfm, ?_⟩
    intro theta lX
    obtain ⟨hMF, halt⟩ := rph e s.map lX
      s.iZ6 hfm hdm
    refine ⟨hMF, ?_⟩
    intro x
    obtain hker | ⟨j, rim, hj, hi, hjN, blP, kZ, kO, anv⟩ := halt x
    · exact hker
    · let e2q := (ContinuousMap.inclusion hMF).comp rim
      have gc7 (z : Metric.sphere (0 : Fin 2 → ℝ) 1) : (e2q z : X) = j z := (blP z).symm
      have bNk (z : Metric.sphere (0 : Fin 2 → ℝ) 1) :
          j z ∈ v7 s.map (theta : C) := by
        rw [blP z]
        exact (rim z).property.1
      have mCu : j3 e (wQ s.map (a + p) (b + p)) := by
        simpa only [kph] using s.domain
      obtain ⟨psi, A, hA, hAR, hfix, aad, ⟨m9b⟩, ⟨auY⟩, _, ddS, hfcomp,
          m9c, _, abY5, laM, aLy, hdec⟩ :=
        rpi hd s.pl s.cdr
          (show (a + b) / 2 < b by linarith)
          (show b < a + p by linarith)
          (show a + p < (a + b) / 2 + p by linarith)
          lX mCu (bRh s.map b (a + p)) s.iZ6
          hfm hdm a8r hj hi hjN kZ kO e2q gc7 bNk anv
      have cJ8 : j3 e (wQ psi a b) := by
        simpa only [kph] using abY5
      have iZ7 : frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
          (v7 psi (a : C) ∪ v7 psi (b : C)) := by
        simpa only [kph, AddCircle.coe_add_period, union_comm] using laM
      have rpj : frontier (wQ psi b (a + p)) =
          (wQ psi b (a + p) ∩ frontier R) ∪
            (v7 psi (a : C) ∪ v7 psi (b : C)) := by
        simpa only [AddCircle.coe_add_period, union_comm] using hfcomp
      obtain ⟨m9d⟩ := m9a psi auY cJ8 iZ7
      have abY6 := rnF hd psi aad auY ha hab hb
        iZ7 rpj m9d aLy
      let t : iZ5 e d phi a b :=
        ⟨psi, s.support ∪ A, s.cDk.union hA, union_subset s.dhT hAR,
          hsupport psi A hfix, aad, s.cFb.trans m9b, auY,
          cJ8, ddS, iZ7, rpj, m9c.trans s.aBy, m9d⟩
      have ht : t.model.complexity < s.model.complexity := by
        change m9d.complexity < s.model.complexity
        rw [abY6, aUe]
        exact hdec
      exact (Nat.not_lt_of_ge (aFM t) ht).elim
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "W" => (V2 × ℝ)
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
noncomputable def cWS (z : W) : D × C := by
  classical
  exact (if hz : z.1 ∈ D then ⟨z.1, hz⟩ else ⟨0, mem_closedBall_self zero_le_one⟩, (z.2 : C))
theorem m8C (z : V2) (hz : z ∈ D) (t : ℝ) :
    cWS (z, t) = (⟨z, hz⟩, (t : C)) := by
  simp [cWS, hz]
theorem abWU : Qj cWS (D ×ˢ univ) := by
  have hf : Qj (fun z : W => (cWS z).1) (D ×ˢ univ) :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (continuous_fst.continuousOn.congr (fun z hz => by
        simp only [Function.comp_apply, cWS, dif_pos hz.1]))
  exact hf.prodMk ((AddCircle.continuous_mk' p).comp_continuousOn continuous_snd.continuousOn)
theorem abWV (z : W) :
    cWS (z.1, z.2 + p) = cWS z := by
  simp [cWS]
theorem abWW
    {β : Type*} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d) (a b : ℝ)
    {l u : ℝ} (hlu : l < u) :
    e5 d (cdo a b) (D ×ˢ Icc l u) := by
  obtain ⟨K, hK, hKS⟩ := dhU hlu
  have hv : fF (eEo a b) (D ×ˢ Icc l u) :=
    ⟨K, hK, hKS, K.wY (eEo a b)⟩
  exact (hd.cxg hv).congr
    (fun z _ => m8k a b z)
theorem abWX (a b : ℝ) (hab : a < b)
    (tO : b < a + p) {l u : ℝ} (oT : u < l + p) :
    InjOn (cdo a b) (D ×ˢ Icc l u) := by
  intro z hz w hw heq
  have u7 (v : W) (hv : v.1 ∈ D) : cdo a b v =
      (dvk a b hab tO (⟨v.1, hv⟩, (v.2 : C)) : X) :=
    (kpb a b hab tO ⟨v.1, hv⟩ v.2).symm
  rw [u7 z hz.1, u7 w hw.1] at heq
  have hh := (dvk a b hab tO).injective (Subtype.ext heq)
  have fO := congrArg (fun x : D × C => (x.1 : V2)) hh
  have htime := congrArg Prod.snd hh
  exact Prod.ext fO ((AddCircle.coe_eq_coe_iff_of_mem_Ico
    ⟨hz.2.1, hz.2.2.trans_lt oT⟩ ⟨hw.2.1, hw.2.2.trans_lt oT⟩).mp htime)
theorem abWY
    {Y α : Type*} [Qb Y] {e : α → Qa Y V3}
    {N : Set Y} (he : j3 e N) (G : C(D × C, Y))
    (p8 : e5 e (G ∘ cWS) (D ×ˢ Icc 0 p)) :
    e5 e (G ∘ cWS) (D ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨K, hK, hKS⟩ := dhU (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨J0, hJ0, dvi⟩ := dhU (by norm_num : (-1 : ℝ) < 0)
  obtain ⟨J1, hJ1, ejo⟩ := dhU (by norm_num : (0 : ℝ) < 1)
  let f := G ∘ cWS
  have aeB : e5 e f J1.space := p8.restrict_finite J1 hJ1 (by
    intro z hz
    obtain ⟨hzD, hz0, hz1⟩ := ejo.subset hz
    exact ⟨hzD, hz0, by linarith⟩)
  let A : W →ᴬ[ℝ] W :=
    (ContinuousAffineEquiv.constVAdd ℝ W (0, p)).toContinuousAffineMap
  have a53 (z : W) : A z = (z.1, z.2 + p) := by
    change ((0 : V2) + z.1, p + z.2) = _
    rw [zero_add, add_comm p z.2]
  have hA : fF A J0.space := ⟨J0, hJ0, rfl, J0.wY A⟩
  have hmap : MapsTo A J0.space (D ×ˢ Icc 0 p) := by
    intro z hz
    rw [a53]
    obtain ⟨hzD, hzm, hz0⟩ := dvi.subset hz
    exact ⟨hzD, by linarith, by linarith⟩
  have aec : e5 e f J0.space :=
    (p8.afH J0 hJ0 hA hmap).congr (by
      intro z _
      change G (cWS (A z)) = G (cWS z)
      rw [a53, abWV])
  let J : Bool → SimplicialComplex ℝ W := fun i => cond i J1 J0
  have hJ (i : Bool) : (J i).faces.Finite := by cases i <;> assumption
  have hPL (i : Bool) : e5 e f (J i).space := by cases i <;> assumption
  have hc : Qj f K.space := G.continuous.comp_continuousOn
    (abWU.mono (fun z hz => ⟨(hKS.subset hz).1, mem_univ _⟩))
  have hcover : K.space ⊆ ⋃ i, (J i).space := by
    intro z hz
    obtain ⟨hzD, hzm, hz1⟩ := hKS.subset hz
    by_cases ht : 0 ≤ z.2
    · exact mem_iUnion.mpr ⟨true, ejo.symm.subset ⟨hzD, ht, hz1⟩⟩
    · exact mem_iUnion.mpr ⟨false, dvi.symm.subset ⟨hzD, hzm, (not_le.mp ht).le⟩⟩
  exact hKS ▸ dJD he.cover he.compatible K hK J hJ hc hPL hcover
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open PoincareMT.aY PoincareMT.aY.dO PoincareMT.aY.dO.Annuli
open aef
namespace Geometry.aaU.a8u
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "T" => br9
local notation "D" => bw7
variable {U M ι : Type*} [Qc U] [Qi ℝ U]
  [Qb M] {e : ι → Qa M (Fin 3 → ℝ)}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s : Stage e S f r C} {R : Set M} {F : Bool → Set M}
theorem aczU
    (A : a8u s R F) (he : j3 e R)
    (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true))
    (K : aH5 s.charts A.map (T \ interior D)
      (frontier T ∪ frontier D) (s.projection ⁻¹' R))
    (i : K.Index) (nZ : (K.pieces i ∩ frontier T).Nonempty)
    (kO : Disjoint (K.pieces i) (frontier D)) :
    ∃ (c : Bool → P2 → P2) (τ : (P2 × ℝ) → s.Carrier),
      (∀ j, fF (c j) source ∧ InjOn (c j) source ∧
        MapsTo (c j) source (T \ interior D)) ∧
      Disjoint (c false '' source) (c true '' source) ∧
      Disjoint (c false '' source ∪ c true '' source) D ∧
      (∀ j p, p ∈ source → (c j p ∈ frontier T ↔ p.1 = 0 ∨ p.1 = 1)) ∧
      e5 s.charts τ iG ∧ InjOn τ iG ∧ MapsTo τ iG (s.projection ⁻¹' R) ∧
      (∀ j p, p ∈ source → A.map (c j p) = τ (aIu j p)) ∧
      (T \ interior D) ∩ A.map ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source ∧
      (∀ j, c j '' arm 0 = K.pieces (if j then K.mate i else i)) ∧
      (∀ z ∈ iG, τ z ∈ frontier (s.projection ⁻¹' R) ↔ z.2 = 0 ∨ z.2 = 1) ∧
      (∀ z ∈ iG, z.2 = 0 ∨ z.2 = 1 → s.projection (τ z) ∈ F false) := by
  have hsource : T \ interior D = Ann := dvD
  have j2F : frontier D ⊆ Ann := by
    intro x hx
    rw [arO, mem_Icc, (bY9 x).mp hx]
    norm_num
  have bhY : Qe (frontier D) :=
    dic.isCompact.of_isClosed_subset isClosed_frontier
      dic.isCompact.isClosed.frontier_subset
  have auI : IsClosed (A.map '' frontier D) :=
    (bhY.image_of_continuousOn (A.afd.continuousOn.mono j2F)).isClosed
  have cW : ∀ x ∈ T \ interior D,
      A.map x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ frontier T ∪ frontier D := by
    simpa only [hsource, gev] using A.proper
  have cpc (x : P2) (hx : x ∈ T \ interior D) (hq : x ∈ frontier T) :
      s.projection (A.map x) ∈ F false :=
    A.gew false ⟨x, hsource ▸ hx⟩ ((b8g x).mp hq)
  have acAb : Disjoint (A.map '' K.pieces i) (A.map '' frontier D) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hxi, rfl⟩ ⟨y, hyD, hxy⟩
    have hx : x ∈ T \ interior D := (K.space ▸ K.c6a i hxi).1
    have rCb := A.gew true ⟨y, j2F hyD⟩ ((bY9 y).mp hyD)
    have ag8 : A.map x ∈ frontier (s.projection ⁻¹' R) := by
      rw [s.bNu]
      exact hxy ▸ hF true rCb
    have esc : x ∈ frontier T := ((cW x hx).mp ag8).resolve_right
      (fun hh ↦ disjoint_left.mp kO hxi hh)
    exact disjoint_left.mp hdis (cpc x hx esc) (hxy ▸ rCb)
  obtain ⟨W, hW, hAW, htrace⟩ := A.rBW hF hopen
  let V := (s.projection ⁻¹' W) ∩ (A.map '' frontier D)ᶜ
  have hV : IsOpen V := (hW.preimage s.projection.continuous).inter auI.isOpen_compl
  have hKV : A.map '' K.pieces i ⊆ V := by
    rintro _ ⟨x, hxi, rfl⟩
    have hx : x ∈ T \ interior D := (K.space ▸ K.c6a i hxi).1
    exact ⟨hAW (hsource ▸ hx), fun hh ↦ disjoint_left.mp acAb ⟨x, hxi, rfl⟩ hh⟩
  have hball := (K.fwn i).mpr
    (nZ.mono (inter_subset_inter_right _ subset_union_left))
  obtain ⟨c, τ, hcs, hcd, hτ, nge, hτR, hτV, hval, kL, hcenter, a4U, lW⟩ :=
    K.neD (hsource.symm ▸ A.afd)
      (s.f9U he) i hball (hsource.symm ▸ A.region) cW hV hKV
  have rCc (j : Bool) (p : P2) (hp : p ∈ source) : c j p ∉ frontier D := by
    intro hD
    have hh := (hτV (brU j hp)).2
    exact hh ⟨c j p, hD, hval j p hp⟩
  have hcD (j : Bool) (p : P2) (hp : p ∈ source) : c j p ∉ D := by
    intro hh
    apply rCc j p hp
    exact ⟨subset_closure hh, (hcs j).2.2 hp |>.2⟩
  have geA (j : Bool) (p : P2) (hp : p ∈ source) :
      c j p ∈ frontier T ↔ p.1 = 0 ∨ p.1 = 1 := by
    have hh := lW j p hp
    simpa only [mem_union, or_iff_left (rCc j p hp)] using hh
  have ksM : ∀ z ∈ iG, s.projection (τ z) ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1 := by
    simpa only [s.bNu, mem_preimage] using a4U
  have rP (t : unitInterval) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
      ∀ z ∈ iG, z.2 = t → s.projection (τ z) ∈ F false := by
    have hz : ((t : ℝ), 0) ∈ source := ⟨t.property, by norm_num⟩
    have hstart := cpc _ ((hcs false).2.2 hz) ((geA false _ hz).mpr ht)
    have bdS : s.projection (τ ((0, 0), t)) ∈ F false := by
      simpa [hval false _ hz, aIu] using hstart
    exact ngd F hopen hdis (s.projection ∘ τ)
      (s.projection.continuous.comp_continuousOn hτ.continuousOn)
      (fun z hz ↦ (hτV hz).1) htrace.subset ksM false t ht bdS
  refine ⟨c, τ, ?_, hcd, ?_, geA, hτ, ?_, hτR, hval, kL, hcenter, a4U, ?_⟩
  · intro j
    refine ⟨(hcs j).1, ?_, (hcs j).2.2⟩
    intro x hx y hy hh
    exact congrArg Subtype.val ((hcs j).2.1.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hh)
  · apply disjoint_left.mpr
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) hh
    · exact hcD false p hp hh
    · exact hcD true p hp hh
  · intro x hx y hy hh
    exact congrArg Subtype.val (nge.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hh)
  · intro z hz ht
    rcases ht with ht | ht
    · exact rP 0 (Or.inl rfl) z hz ht
    · exact rP 1 (Or.inr rfl) z hz ht
end Geometry.aaU.a8u
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open PoincareMT.aY PoincareMT.aY.dO PoincareMT.aY.dO.Annuli
open aef
namespace Geometry.aaU.a8u
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "T" => br9
local notation "D" => bw7
variable {U M ι : Type*} [Qc U] [Qi ℝ U]
  [Qb M] {e : ι → Qa M (Fin 3 → ℝ)}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s : Stage e S f r C} {R : Set M} {F : Bool → Set M}
theorem acyT
    (A : a8u s R F) (he : j3 e R)
    (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true))
    (K : aH5 s.charts A.map (T \ interior D)
      (frontier T ∪ frontier D) (s.projection ⁻¹' R))
    (i : K.Index) (fxJ : (K.pieces i ∩ frontier T).Nonempty)
    (iY3 : (K.pieces i ∩ frontier D).Nonempty) :
    ∃ B : a8u s R F, B.bVm < A.bVm := by
  let Q (b : Bool) := if b then frontier D else frontier T
  let mark (b : Bool) := s.projection ⁻¹' F b
  have hsource : T \ interior D = Ann := dvD
  have hf : e5 s.charts A.map (T \ interior D) := hsource.symm ▸ A.afd
  have hin : MapsTo A.map (T \ interior D) (s.projection ⁻¹' R) := hsource.symm ▸ A.region
  have cW : ∀ x ∈ T \ interior D,
      A.map x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ frontier T ∪ frontier D := by
    simpa only [hsource, gev] using A.proper
  have hmark (b : Bool) : MapsTo A.map ((T \ interior D) ∩ Q b) (mark b) := by
    intro x hx
    apply A.gew b ⟨x, hsource ▸ hx.1⟩
    cases b
    · exact (b8g x).mp hx.2
    · exact (bY9 x).mp hx.2
  have gZq : Disjoint (mark false) (mark true) := hdis.preimage s.projection
  obtain ⟨W, hW, hAW, htrace⟩ := A.rBW hF hopen
  have hKW : A.map '' K.pieces i ⊆ s.projection ⁻¹' W := by
    rintro x ⟨z, hz, rfl⟩
    have hz' : z ∈ aac A.map (T \ interior D) := K.space ▸ K.c6a i hz
    exact hAW (hsource ▸ hz'.1)
  obtain ⟨c, τ, hcs, hcd, hτ, hτi, hτR, hτW, hval, kL, hcenter,
    a4U, o9, hinner⟩ := K.aczd Q mark hf
      (s.f9U he) i (fun b ↦ by cases b <;> exact isClosed_frontier)
        nd1 gZq hmark hin cW fxJ iY3
          (hW.preimage s.projection.continuous) hKW
  have ksM : ∀ z ∈ iG, s.projection (τ z) ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1 := by
    simpa only [s.bNu, mem_preimage] using a4U
  have gwJ : Qj (s.projection ∘ τ) iG :=
    s.projection.continuous.comp_continuousOn hτ.continuousOn
  have aczg : s.projection (τ ((0, 0), 0)) ∈ F false := by
    have hz : ((0, 0) : P2) ∈ source := by norm_num [source]
    have hh := hmark false ⟨(hcs false).2.2 hz, (o9 false _ hz).mpr rfl⟩
    simpa [mark, hval false _ hz, aIu] using hh
  have aczh : s.projection (τ ((0, 0), 1)) ∈ F true := by
    have hz : ((1, 0) : P2) ∈ source := by norm_num [source]
    have hh := hmark true ⟨(hcs false).2.2 hz, (hinner false _ hz).mpr rfl⟩
    simpa [mark, hval false _ hz, aIu] using hh
  have acR : ∀ z ∈ iG, z.2 = 0 → τ z ∈ mark false :=
    ngd F hopen hdis (s.projection ∘ τ) gwJ hτW
      htrace.subset ksM false 0 (Or.inl rfl) aczg
  have htop : ∀ z ∈ iG, z.2 = 1 → τ z ∈ mark true :=
    ngd F hopen hdis (s.projection ∘ τ) gwJ hτW
      htrace.subset ksM true 1 (Or.inr rfl) aczh
  obtain ⟨rim, lW, hnon⟩ := A.aczf
  obtain ⟨g, original, hg, hv, _, kZ, hg0, hg1, aze, _, hc, z8, hu, _, hcount, _⟩ :=
    acy2 s.compatible dic
      gd1 gY3 c (fun b ↦ (hcs b).1)
      (fun b ↦ (hcs b).2.1) (fun b ↦ (hcs b).2.2) o9 hinner hcd hf hτ hτi
      (fun p hp ↦ hval false p hp) (fun p hp ↦ hval true p hp) kL mark hin hτR
      cW a4U (fun x hx hq ↦ hmark false ⟨hx, hq⟩)
      (fun x hx hq ↦ hmark true ⟨hx, hq⟩) acR htop K
      (fun b ↦ if b then K.mate i else i) hcenter s.projection (fun _ hx ↦ hx) rim lW hnon
  have a5U (b : Bool) (z : AddCircle (4 * (8 : ℝ))) :
      s.projection (g (ab3 b z)) ∈ F b := by
    cases b
    · exact hg0 _ (ab3 false z).property (by simpa using bcZ false z)
    · exact hg1 _ (ab3 true z).property (by simpa using bcZ true z)
  let B : a8u s R F :=
    ⟨g, original, hv, hg, kZ, a5U, aze, hc, z8, hu⟩
  refine ⟨B, ?_⟩
  simpa only [bVm, B, hsource, gev] using hcount
end Geometry.aaU.a8u
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem cW4.acqy
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f₀ f₁ : P2 → X}
    {S₀ S₁ C₀ C₁ : Set P2} {R : Set X}
    (D : cW4 e f₀ f₁ S₀ S₁ C₀ C₁ R)
    {i : D.decomposition.Index} {L d : ℝ}
    (T : cWa (e := e) (R := R) D.decomposition i L d)
    (hi : D.decomposition.pieces i = C₀)
    (hmi : D.decomposition.pieces (D.decomposition.mate i) = D.shift '' C₁)
    (gea : ∀ z ∈ T.iG '' _root_.dO.aeU L d,
      z ∈ f₀ '' S₀ ↔ z ∈ f₀ '' D.first.space)
    (geb : ∀ z ∈ T.iG '' _root_.dO.aeU L d,
      z ∈ f₁ '' S₁ ↔ z ∈ f₁ '' D.second.space)
    (j : Fin 2) (z : P2 × ℝ) (hz : z ∈ _root_.dO.aeU L d) :
    T.iG z ∈ (if T.label j = 0 then f₀ '' S₀ else f₁ '' S₁) ↔
      z.1.2 = if j = 0 then z.1.1 else -z.1.1 := by
  rw [← acql T j z hz]
  have bIw : T.iG z ∈ T.iG '' _root_.dO.aeU L d := ⟨z,hz,rfl⟩
  have ajQ := D.rzV T hi hmi
  have hloc (x : P2) (hx : x ∈ D.source.space) (hxz : D.map x = T.iG z) :
      ∃ k, x ∈ T.source k := mem_iUnion.mp (T.b3s.subset
        ⟨hx,show D.map x ∈ T.iG '' _root_.dO.aeU L d from hxz.symm ▸ bIw⟩)
  by_cases hj : T.label j = 0
  · simp only [hj,if_true]
    rw [gea _ bIw]
    constructor
    · rintro ⟨x,hx,hxz⟩
      have hxS := D.ayU.symm.subset (Or.inl hx)
      have hv : D.map x = T.iG z := (D.e2i hx).trans hxz
      obtain ⟨k,hk⟩ := hloc x hxS hv
      have hk0 : T.label k = 0 := by
        by_contra hn
        have hkb := ajQ k hk
        simp only [hn,if_false] at hkb
        exact disjoint_left.mp D.disjoint hx hkb
      have hkj : k = j := T.label.injective (hk0.trans hj.symm)
      exact ⟨x,hkj ▸ hk,hv⟩
    · rintro ⟨x,hx,hxz⟩
      have hxf := ajQ j hx
      simp only [hj,if_true] at hxf
      exact ⟨x,hxf,(D.e2i hxf).symm.trans hxz⟩
  · simp only [hj,if_false]
    rw [geb _ bIw]
    constructor
    · rintro ⟨x,hx,hxz⟩
      have hxS := D.ayU.symm.subset (Or.inr ⟨x,hx,rfl⟩)
      have hv : D.map (D.shift x) = T.iG z := (D.i2A x hx).trans hxz
      obtain ⟨k,hk⟩ := hloc (D.shift x) hxS hv
      have hk0 : T.label k ≠ 0 := by
        intro hh
        have hkb := ajQ k hk
        simp only [hh,if_true] at hkb
        exact disjoint_left.mp D.disjoint hkb ⟨x,hx,rfl⟩
      have hkj : k = j := T.label.injective (by
        have hk1 : T.label k = 1 := by omega
        have hj1 : T.label j = 1 := by omega
        exact hk1.trans hj1.symm)
      exact ⟨D.shift x,hkj ▸ hk,hv⟩
    · rintro ⟨x,hx,hxz⟩
      have hxf := ajQ j hx
      simp only [hj,if_false] at hxf
      obtain ⟨y,hy,rfl⟩ := hxf
      exact ⟨y,hy,(D.i2A y hy).symm.trans hxz⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
theorem acpi
    {X : Type*} {S C : Set P2} {U : Set X} {f g : P2 → X}
    (a : P2 ≃ᴬ[ℝ] P2) (d : P2 → P2)
    (hd : fF d source)
    (hdi : IsEmbedding (fun p : source => d p))
    (hmap : MapsTo d source (a '' S))
    (aas : ∀ x ∈ S, f (a x) = g x)
    (hpre : (a '' S) ∩ f ⁻¹' U = d '' source)
    (hcenter : d '' arm 0 = a '' C) :
    ∃ c : P2 → P2, fF c source ∧
      IsEmbedding (fun p : source => c p) ∧ MapsTo c source S ∧
      (∀ p, a (c p) = d p) ∧
      (∀ p ∈ source, g (c p) = f (d p)) ∧
      S ∩ g ⁻¹' U = c '' source ∧ c '' arm 0 = C := by
  let c := a.symm ∘ d
  have hval (p : P2) : a (c p) = d p := a.apply_symm_apply _
  have gwy : MapsTo c source S := by
    intro p hp
    obtain ⟨x,hx,heq⟩ := hmap hp
    have hc : c p = x := by
      change a.symm (d p) = x
      rw [←heq,a.symm_apply_apply]
    exact hc.symm ▸ hx
  have heq (p : P2) (hp : p ∈ source) : g (c p) = f (d p) := by
    rw [←aas (c p) (gwy hp),hval]
  refine ⟨c,hd.postcomp a.symm.toContinuousAffineMap,
    a.symm.toHomeomorph.isEmbedding.comp hdi,gwy,hval,heq,?_,?_⟩
  · apply Subset.antisymm
    · rintro x ⟨hx,hxU⟩
      have hax : a x ∈ (a '' S) ∩ f ⁻¹' U :=
        ⟨⟨x,hx,rfl⟩,show f (a x) ∈ U from (aas x hx).symm ▸ hxU⟩
      obtain ⟨p,hp,hpx⟩ := hpre.subset hax
      exact ⟨p,hp,a.injective ((hval p).trans hpx)⟩
    · rintro x ⟨p,hp,rfl⟩
      have hdU := (hpre.symm.subset ⟨p,hp,rfl⟩).2
      exact ⟨gwy hp,show g (c p) ∈ U from (heq p hp).symm ▸ hdU⟩
  · apply a.injective.image_injective
    rw [image_image]
    change (a ∘ c) '' arm 0 = a '' C
    have ha : a ∘ c = d := funext hval
    rw [ha,hcenter]
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Q₀" => frontier br9
local notation "Q₁" => frontier bw7
theorem acmc
    {E : Set P2} {c : P2 → P2}
    (hc : fF c source) (hci : InjOn c source)
    (kZ : ∀ p ∈ source, c p ∈ frontier Ann ↔ p.1 = 0 ∨ p.1 = 1)
    (o9 : (c '' arm 0 ∩ {p : P2 | depth 8 p = -1}).Nonempty)
    (hinner : (c '' arm 0 ∩ {p : P2 | depth 8 p = 1}).Nonempty)
    (hcover : E ∪ c '' source = Ann)
    (kS : E ∩ (c '' source) = c '' (arm (-1) ∪ arm 1)) :
    ∃ t₀ t₁ : ℝ, ((t₀ = 0 ∧ t₁ = 1) ∨ (t₀ = 1 ∧ t₁ = 0)) ∧
      (∀ p ∈ source, c p ∈ Q₀ ↔ p.1 = t₀) ∧
      (∀ p ∈ source, c p ∈ Q₁ ↔ p.1 = t₁) ∧
      c8 ℝ (E ∩ Q₀) {c (t₀,-1),c (t₀,1)} ∧
      c8 ℝ (E ∩ Q₁) {c (t₁,-1),c (t₁,1)} := by
  have hQA₀ : Q₀ ⊆ Ann := by
    intro x hx
    rw [← dvD]
    exact ⟨gd1.1 hx,
      fun h => hx.2 (gY3 (interior_subset h))⟩
  have hQA₁ : Q₁ ⊆ Ann := by
    intro x hx
    rw [← dvD]
    exact ⟨interior_subset (gY3 (dic.1 hx)),hx.2⟩
  have lW : Q₀ ∪ Q₁ = frontier Ann := by
    ext p
    simp only [mem_union,b8g,bY9,
      bzm]
  have gFv : (c '' arm 0 ∩ Q₀).Nonempty := by
    obtain ⟨x,hx,ahb⟩ := o9
    exact ⟨x,hx,(b8g x).mpr ahb⟩
  have c8L : (c '' arm 0 ∩ Q₁).Nonempty := by
    obtain ⟨x,hx,ahb⟩ := hinner
    exact ⟨x,hx,(bY9 x).mpr ahb⟩
  exact acl5 gd1 dic
    hQA₀ hQA₁ nd1 hc hci (lW.symm ▸ kZ)
    gFv c8L hcover kS
theorem ryj
    (c : P2 → P2) (hc : fF c source) (hci : InjOn c source)
    (hin : MapsTo c source Ann)
    (kZ : ∀ p ∈ source, c p ∈ frontier Ann ↔ p.1 = 0 ∨ p.1 = 1)
    (o9 : (c '' arm 0 ∩ {p : P2 | depth 8 p = -1}).Nonempty)
    (hinner : (c '' arm 0 ∩ {p : P2 | depth 8 p = 1}).Nonempty) :
    ∃ (E : Set P2) (t₀ t₁ : ℝ), c8 P2 E (frontier E) ∧
      E ∪ c '' source = Ann ∧ E ∩ (c '' source) = c '' (arm (-1) ∪ arm 1) ∧
      E ⊆ Ann ∧ ((t₀ = 0 ∧ t₁ = 1) ∨ (t₀ = 1 ∧ t₁ = 0)) ∧
      (∀ p ∈ source, c p ∈ Q₀ ↔ p.1 = t₀) ∧
      (∀ p ∈ source, c p ∈ Q₁ ↔ p.1 = t₁) ∧
      frontier E = ((E ∩ Q₀) ∪ (E ∩ Q₁)) ∪ ((c '' arm (-1)) ∪ (c '' arm 1)) ∧
      c8 ℝ (E ∩ Q₀) {c (t₀,-1),c (t₀,1)} ∧
      c8 ℝ (E ∩ Q₁) {c (t₁,-1),c (t₁,1)} ∧
      c8 ℝ (c '' arm (-1)) {c (t₀,-1),c (t₁,-1)} ∧
      c8 ℝ (c '' arm 1) {c (t₀,1),c (t₁,1)} ∧
      Disjoint (E ∩ Q₀) (E ∩ Q₁) ∧ Disjoint (c '' arm (-1)) (c '' arm 1) ∧
      (∀ v, v = -1 ∨ v = 1 → (E ∩ Q₀) ∩ (c '' arm v) = {c (t₀,v)}) ∧
      (∀ v, v = -1 ∨ v = 1 → (E ∩ Q₁) ∩ (c '' arm v) = {c (t₁,v)}) := by
  obtain ⟨E,hE,hcover,kS,hEA,cW⟩ :=
    acme c hc hci hin kZ o9 hinner
  obtain ⟨t₀,t₁,horder,h0,h1,hB₀,hB₁⟩ :=
    acmc hc hci kZ o9 hinner hcover kS
  have h0I : t₀ ∈ Icc (0 : ℝ) 1 := by
    rcases horder with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  have h1I : t₁ ∈ Icc (0 : ℝ) 1 := by
    rcases horder with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have harm (v : ℝ) (hv : v = -1 ∨ v = 1) :
      c8 ℝ (c '' arm v) {c (t₀,v),c (t₁,v)} := by
    have hh := acl9 hc hci hv
    rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    · simpa only [pair_comm] using hh
  have lW : Q₀ ∪ Q₁ = frontier Ann := by
    ext p
    simp only [mem_union,b8g,bY9,
      bzm]
  refine ⟨E,t₀,t₁,hE,hcover,kS,hEA,horder,h0,h1,?_,hB₀,hB₁,
    harm (-1) (Or.inl rfl),harm 1 (Or.inr rfl),
    nd1.mono inter_subset_right inter_subset_right,
    acma hci,?_,?_⟩
  · rw [cW,← lW,inter_union_distrib_left,image_union]
  · intro v hv
    exact ryh h0I hv h0 kS
  · intro v hv
    exact ryh h1I hv h1 kS
end PoincareMT.aY.dO.Annuli
end
