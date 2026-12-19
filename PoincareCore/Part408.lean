/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.ClearExcept
import PoincareCore.Part403
import PoincareCore.Part400
import PoincareCore.Part402
import PoincareCore.Part398
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => IsManifold
local notation:max "Qi" => NormedSpace
local notation:max "Qj" => MeasurableSpace
local notation:max "Qk" => BorelSpace
local notation:max "Ql" => MetricSpace
local notation:max "Qm" => ConnectedSpace
local notation:max "Qn" => ContinuousOn
local notation:max "Qo" => Continuous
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
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qg E₃ G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : Qh (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQM
    (P : alX.{u}) (N : d9 (G.limit.flow.metric 0))
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹)
    {aYd : Set ℝ} (bMF : Qc aYd) (hKJ : aYd ⊆ J)
    {K : Set G.limit.rS.carrier} (hK : Qc K) (hNK : N.carrier ⊆ K)
    {rho : ℝ} (jD : 0 < rho) :
    ∀ᶠ k in atTop, aYd ⊆ Icc (-G.exhaustion.time k) 0 ∧
      K ⊆ G.exhaustion.space k ∧
      ∀ s ∈ aYd, ∀ (q : aZ) (z : ℝ),
        z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        ∀ j ≤ m, ∀ i l : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh
                (avJ (G.embedding k) N.cO s)
                (chartAt E₂ q) y i l -
              vh
                (oP (G.limit.flow.metric s) N.cO)
                (chartAt E₂ q) y i l) (0, z)‖ < rho := by
  classical
  let B (k : ℕ) (s : ℝ) (q : aZ) (z : ℝ) : Prop :=
    ∀ j ≤ m, ∀ i l : Fin 3,
      ‖iteratedFDeriv ℝ j (fun y =>
        vh
            (avJ (G.embedding k) N.cO s)
            (chartAt E₂ q) y i l -
          vh
            (oP (G.limit.flow.metric s) N.cO)
            (chartAt E₂ q) y i l) (0, z)‖ < rho
  have hlocal (a : G.limit.rS.carrier) :
      ∃ U : Set G.limit.rS.carrier, U ∈ 𝓝 a ∧
        ∀ᶠ k in atTop, ∀ s ∈ aYd, ∀ (q : aZ) (z : ℝ),
          z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
          N.cO (q, z) ∈ U → B k s q z := by
    let c := extChartAt (𝓡 3) a
    obtain ⟨H, hH, haH, hHt⟩ := exists_compact_subset
      (isOpen_extChartAt_target (I := 𝓡 3) a) (mem_extChartAt_target (I := 𝓡 3) a)
    let U := c.source ∩ c ⁻¹' H
    have hU : U ∈ 𝓝 a := inter_mem (extChartAt_source_mem_nhds (I := 𝓡 3) a)
      ((continuousAt_extChartAt (I := 𝓡 3) a).preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp haH))
    refine ⟨U, hU, ?_⟩
    filter_upwards [xQN G P N m hm
      bMF hKJ a hH hHt jD] with k hk s hs q z hz hx
    exact hk.2 s hs q z hz hx.1 hx.2
  choose U hU hbound using hlocal
  obtain ⟨S, _hS, hcover⟩ := hK.elim_nhds_subcover U (fun a _ => hU a)
  obtain ⟨j0, hj0⟩ := G.aoZ hK
  filter_upwards [S.eventually_all.mpr (fun a _ => hbound a),
    G.exhaustion.bJr aYd bMF hKJ, eventually_ge_atTop j0]
    with k hk htime hjk
  refine ⟨htime, hj0.trans (G.exhaustion.avu hjk), ?_⟩
  intro s hs q z hz
  obtain ⟨a, haS, hxa⟩ : ∃ a ∈ S, N.cO (q, z) ∈ U a := by
    simpa only [mem_iUnion, exists_prop] using hcover (hNK (N.a4z hz))
  exact hk a haS s hs q z hz hxa
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
theorem xRk
    (g0 : k5) {D K c : ℝ} (hD : 0 ≤ D) (hK : 0 < K) (hc : 0 < c) :
    ∃ aI8 : ℝ, g0.s9.radius + 5 < aI8 ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ (C : l5.{u}) {base Q a : ℝ} {U : Set C.carrier}
        (ha : a < 0) (E : rJ F C base Q (Icc a 0) U),
      let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.le⟩
      let birth := base + a / Q
      ∀ (hT : birth ∈ F.lG), ∀ [Nonempty (F.slice birth).carrier],
      ∀ (i : Fin (F.event birth hT).w6) (contact : C.carrier),
        E.forward a bottom contact ∈ ((F.event birth hT).caps i).carrier →
        c / (2 * (F.parameters.h birth) ^ 2) ≤
          (F.connection birth).aF (E.forward a bottom contact) →
        (F.connection birth).aF (E.forward a bottom contact) ≤ K * Q →
        (∀ x ∈ U, (F.metric birth).edist (E.forward a bottom contact)
            (E.forward a bottom x) ≤ ENNReal.ofReal (D / Real.sqrt Q)) →
        ∀ x ∈ U, E.forward a bottom x ∈
          (F.metric birth).ball ((F.event birth hT).caps i).tip
            (aI8 * F.parameters.h birth) := by
  let L := 1 + 2 * K / c
  let aNg := g0.s9.radius + 5
  let aI8 := aNg + D * L + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  have aZD : 0 < aNg := by
    dsimp only [aNg]
    linarith [g0.s9.radius_pos]
  refine ⟨aI8, by dsimp only [aI8, aNg]; nlinarith only [mul_nonneg hD hL.le], ?_⟩
  intro F aPF C base Q a U ha E
  dsimp only
  intro hT hn i contact hcap hfloor aR9 azo x hx
  let birth := base + a / Q
  let h := F.parameters.h birth
  let g := F.metric birth
  let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.le⟩
  let z := E.forward a bottom contact
  let w := E.forward a bottom x
  let tip := ((F.event birth hT).caps i).tip
  have hQ := E.iO
  have hh : 0 < h :=
    F.parameters.h_pos birth (F.ao7 (F.aiI hT))
  have hl : 0 < (Real.sqrt Q)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hQ)
  have jg : (((Real.sqrt Q)⁻¹)⁻¹) ^ 2 = Q := by
    rw [inv_inv, Real.sq_sqrt hQ.le]
  have hratio : (Real.sqrt Q)⁻¹ ≤ L * h :=
    Proofs.je.jTN hc hK hl hh hfloor
      (by simpa only [jg] using aR9)
  have htip : g.edist tip z ≤ ENNReal.ofReal (aNg * h) := by
    have o9 := ((F.event birth hT).caps i).bTI hcap
    have iv5 : F.n5.s9.radius + 5 = aNg :=
      congrArg (fun g0 : k5 => g0.s9.radius + 5) aPF
    change g.edist tip z ≤
      ENNReal.ofReal (h * (F.n5.s9.radius + 5)) at o9
    rw [iv5] at o9
    simpa only [mul_comm] using o9
  have abK : D / Real.sqrt Q ≤ (D * L) * h := by
    have hr := mul_le_mul_of_nonneg_left hratio hD
    simpa only [div_eq_mul_inv, mul_assoc] using hr
  have hstrict : aNg * h + D / Real.sqrt Q < aI8 * h := by
    dsimp only [aI8]
    nlinarith only [abK, hh]
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : (F.slice birth).carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change g.edist tip w < ENNReal.ofReal (aI8 * h)
  calc
    _ ≤ g.edist tip z + g.edist z w := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal (aNg * h) + ENNReal.ofReal (D / Real.sqrt Q) :=
      add_le_add htip (azo x hx)
    _ = ENNReal.ofReal (aNg * h + D / Real.sqrt Q) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < aI8 * h)).mpr hstrict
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
private noncomputable local instance afjA : Qe (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afjB : Qi ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance afjC :
    Qe V := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afjD :
    Qi ℝ V := ContinuousLinearMap.toNormedSpace
theorem pN3
    {J : Set ℝ} {L : akC.{u} J} {H : uO.{u}}
    {origin scale : ℝ} {I : Set ℝ} {A : Set L.rS.carrier}
    (e : abI H L.rS origin scale I A) (hA : IsOpen A)
    (U : TopologicalSpace.Opens L.rS.carrier) (q : U) (hUA : (U : Set _) ⊆ A)
    (t : ℝ) (ht : t ∈ I) (g : RiemannianMetric 3 U)
    (d7 : ∀ (x : U) (v w : Qf (𝓡 3) x),
      g.inner x v w = e.abL t ht x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → L.rS.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → L.rS.carrier) x w))
    {R : ℝ} (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E U ∞)
    (hsource : Φ.source = Metric.ball 0 R)
    (hmap : ∀ z ∈ Metric.ball 0 R,
      (Φ z).val = (extChartAt (𝓡 3) q.val).symm
        ((extChartAt (𝓡 3) q.val) q.val + z))
    {z : E} (hz : z ∈ Metric.ball 0 R)
    (htarget : (extChartAt (𝓡 3) q.val) q.val + z ∈ (extChartAt (𝓡 3) q.val).target) :
    g.c7 Φ z =
      ContinuousLinearMap.a77 (p := 2) (q := 2) (𝕜 := ℝ)
        (fun a b : Fin 3 => azQ e q.val a b
          (t, (extChartAt (𝓡 3) q.val) q.val + z)) := by
  have hmem : (extChartAt (𝓡 3) q.val).symm
      ((extChartAt (𝓡 3) q.val) q.val + z) ∈ A := by
    rw [← hmap z hz]
    exact hUA (Φ z).property
  rw [l2g e hA q.val t ht _ htarget hmem]
  have hd := xPX U q Φ hsource hmap hz htarget
  have aFt (v : E) :
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → L.rS.carrier) (Φ z)
          (mfderiv (𝓡 3) (𝓡 3) Φ z v) =
        mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q.val).symm
          ((extChartAt (𝓡 3) q.val) q.val + z) v := congrArg (fun B => B v) hd
  ext v w
  rw [l1Y e hA q.val t ht _ htarget hmem]
  change g.inner (Φ z) (mfderiv (𝓡 3) (𝓡 3) Φ z v)
    (mfderiv (𝓡 3) (𝓡 3) Φ z w) = _
  rw [d7, aFt v, aFt w, hmap z hz]
theorem xNY
    {J : Set ℝ} {L : akC.{u} J} {H : uO.{u}}
    {origin scale : ℝ} {I : Set ℝ} {A : Set L.rS.carrier}
    (e : abI H L.rS origin scale I A) (hA : IsOpen A)
    (U : TopologicalSpace.Opens L.rS.carrier) (q : U) (hUA : (U : Set _) ⊆ A)
    (t : ℝ) (ht : t ∈ I) (g : RiemannianMetric 3 U)
    (d7 : ∀ (x : U) (v w : Qf (𝓡 3) x),
      g.inner x v w = e.abL t ht x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → L.rS.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → L.rS.carrier) x w))
    {R : ℝ} (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E U ∞)
    (hsource : Φ.source = Metric.ball 0 R)
    (hmap : ∀ z ∈ Metric.ball 0 R,
      (Φ z).val = (extChartAt (𝓡 3) q.val).symm
        ((extChartAt (𝓡 3) q.val) q.val + z))
    (htarget : ∀ z ∈ Metric.ball 0 R,
      (extChartAt (𝓡 3) q.val) q.val + z ∈ (extChartAt (𝓡 3) q.val).target)
    (m : ℕ) {z : E} (hz : z ∈ Metric.ball 0 R) :
    iteratedFDeriv ℝ m (g.c7 Φ) z =
      iteratedFDeriv ℝ m (fun y =>
        ContinuousLinearMap.a77 (p := 2) (q := 2) (𝕜 := ℝ)
          (fun a b : Fin 3 => azQ e q.val a b (t, y)))
        ((extChartAt (𝓡 3) q.val) q.val + z) := by
  have heq : g.c7 Φ =ᶠ[𝓝 z] (fun y =>
      ContinuousLinearMap.a77 (p := 2) (q := 2) (𝕜 := ℝ)
        (fun a b : Fin 3 => azQ e q.val a b
          (t, (extChartAt (𝓡 3) q.val) q.val + y))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact pN3 e hA U q hUA t ht g d7 Φ hsource hmap
      hy (htarget y hy)
  rw [(heq.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
  exact iteratedFDeriv_comp_add_left (𝕜 := ℝ)
    (f := fun y => ContinuousLinearMap.a77
      (p := 2) (q := 2) (𝕜 := ℝ)
      (fun a b : Fin 3 => azQ e q.val a b (t, y)))
    m ((extChartAt (𝓡 3) q.val) q.val) z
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
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
local notation "seq" => aDa F W history zG ajo
  ajD al4 alf
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H)) (sigma eta : ℕ → ℕ)
private local instance afio : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afip : Qg E G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance afiq : Qh (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
private local instance afir : T3Space G.limit.carrier.carrier :=
  G.limit.carrier.t3Space
local notation "X" => G.limit.rS.carrier
local notation "n" => (fun k : ℕ => G.subsequence (sigma (eta k)))
local notation "q" => (fun k : ℕ => aew.scale seq (n k))
local notation "t" => (fun k : ℕ => zG (n k) + -H.toReal / q k)
local notation "gSource" => (fun k : ℕ =>
  ac3 (kW.metric (F (n k)) (t k)) (q k)
    (aew.aez seq (n k)))
theorem xN6
    {ι : Type v} (gE : RiemannianMetric 3 X) (DE : aO gE)
    {l2l : ℝ} (hnorm : ∀ x, DE.iQ x ≤ l2l)
    (psi : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) X ((F (n k)).slice (t k)).carrier ∞)
    (hsource : ∀ k, (psi k).source = G.exhaustion.space k)
    (c : ι → PartialDiffeomorph (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (qO : ∀ i m, m ≤ 2 → ∀ C, IsCompact C → C ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m ((gSource k).c7 (psi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (gE.c7 (c i).symm)) atTop C) :
    let K := max 1 (3 * l2l)
    1 ≤ K ∧ ∀ V : Set X, IsCompact V → ∀ᶠ k in atTop,
      V ⊆ (psi k).source ∧ ∀ x ∈ V,
        ((F (n k)).connection (t k)).aF (psi k x) ≤ (2 * K) * q k := by
  classical
  let K0 := max 1 (3 * l2l)
  have hK0 : 0 < K0 := zero_lt_one.trans_le (le_max_left _ _)
  have hscalar (x : X) : DE.aF x ≤ K0 :=
    (le_abs_self _).trans ((DE.glG x).trans
      ((mul_le_mul_of_nonneg_left (hnorm x) (by norm_num : (0 : ℝ) ≤ 3)).trans
        (le_max_right _ _)))
  refine ⟨le_max_left _ _, ?_⟩
  intro V hV
  by_cases hVne : V.Nonempty
  · obtain ⟨s, _hsne, index, C, hC, bXX, hcover⟩ :=
      iu8 c hV hVne
        (fun x _ => aJM x)
    let D : ∀ k, aO (gSource k) := fun k =>
      asA ((F (n k)).metric (t k))
        ((F (n k)).connection (t k)) (q k) ((seq).aez (n k))
    have cF3 : ∀ᶠ k in atTop, ∀ i : s, ∀ z ∈ C i,
        |(D k).aF (psi k ((c (index i)).symm z)) -
          DE.aF ((c (index i)).symm z)| < K0 := by
      apply Filter.eventually_all.mpr
      intro i
      have abp := gHk
        G.exhaustion.space G.exhaustion.ak0 G.exhaustion.avu
        G.exhaustion.bDj psi hsource (c (index i)) (hC i) (bXX i)
      have zL := jS7 D DE
        (fun k => ((psi k).symm.trans (c (index i))).symm) (c (index i)).symm
        (hC i) (bXX i) abp.2 (fun m hm => ?_) hK0
      · simpa only [abp.1, Function.comp_apply] using zL
      · simpa only [abp.1] using qO (index i) m hm (C i) (hC i) (bXX i)
    obtain ⟨j, hj⟩ := hV.elim_directed_cover G.exhaustion.space
      G.exhaustion.ak0
      (by rw [G.exhaustion.bDj]; exact subset_univ _)
      G.exhaustion.avu.directed_le
    filter_upwards [cF3, eventually_ge_atTop j] with k hk hjk
    refine ⟨?_, ?_⟩
    · rw [hsource k]
      exact hj.trans (G.exhaustion.avu hjk)
    · intro x hx
      obtain ⟨i, hxi, hCx⟩ := hcover x hx
      have zL := hk i (c (index i) x) hCx
      have yQ : (c (index i)).symm (c (index i) x) = x := (c (index i)).left_inv hxi
      rw [yQ] at zL
      change |(asA _ _ _ _).aF (psi k x) -
        DE.aF x| < K0 at zL
      rw [bnW] at zL
      have aiA : ((F (n k)).connection (t k)).aF (psi k x) / q k ≤
          2 * K0 := by
        rw [div_eq_mul_inv, mul_comm]
        linarith [(abs_lt.mp zL).2, hscalar x]
      exact (div_le_iff₀ ((seq).aez (n k))).mp aiA
  · have lWp : V = ∅ := Set.not_nonempty_iff_eq_empty.mp hVne
    subst V
    exact Eventually.of_forall (fun _ => ⟨empty_subset _, fun _ hx => False.elim hx⟩)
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
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance afh8 : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afh9 :
    Qg (Qd ℝ (Fin 3)) G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance afia : Qh (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
theorem xOX
    (P : alX.{u}) (hfinite : H ≠ ⊤) {epsilon C : ℝ}
    (bli : ∀ k, (F k).parameters.epsilon = epsilon ∧ (F k).parameters.C = C)
    (nO : ℕ → ℝ) (aCi : ∀ k, (nO k)⁻¹ ^ 2 ≤ (V).scale k)
    (auz : ∀ k, apl (F k) (Ico 0 (zG k)) (nO k))
    (t : ℝ) (ht : t ∈ acV H) (aOw : t < 0)
    (x : G.limit.rS.carrier) (hx : 1 < (G.limit.flow.connection t).aF x) :
    ∀ᶠ k : ℕ in atTop,
      ajR (F (G.subsequence k)) (cTw G t k)
        (exD G F (fun i => (history i).history) t k x) epsilon C := by
  have hscalar := l1X G P t ht x
    (show 0 < ((G.limit.flow.connection t).aF x - 1) / 2 by linarith)
  have htime := pNS hfinite G
    (fun k => jSO (history k)) t ht
  filter_upwards [hscalar, htime, pOj G t ht]
    with k b2h iyf hkeq
  let q := (V).scale (G.subsequence k)
  have hq : 0 < q := (V).aez (G.subsequence k)
  have yA :
      ((F (G.subsequence k)).connection (cTw G t k)).aF
        (exD G F (fun i => (history i).history) t k x) =
      ((V).flow (G.subsequence k)).scalar ((G.embedding k).aaF
        (dFl G t k) (fnK G t k) x) :=
    (history (G.subsequence k)).aBH _
      (iyd G t k) _
  have zL :
      |((V).flow (G.subsequence k)).scalar ((G.embedding k).aaF
        (dFl G t k) (fnK G t k) x) / q -
          (G.limit.flow.connection t).aF x| <
            ((G.limit.flow.connection t).aF x - 1) / 2 := by
    simpa only [hkeq] using b2h.2.2 b2h.1
  rw [← yA] at zL
  have aiA : 1 ≤
      ((F (G.subsequence k)).connection (cTw G t k)).aF
        (exD G F (fun i => (history i).history) t k x) / q := by
    linarith [(abs_lt.mp zL).1]
  have hfloor : (nO (G.subsequence k))⁻¹ ^ 2 ≤
      ((F (G.subsequence k)).connection (cTw G t k)).aF
        (exD G F (fun i => (history i).history) t k x) :=
    (aCi (G.subsequence k)).trans (by
      simpa only [one_mul] using (le_div_iff₀ hq).mp aiA)
  have hpos : 0 < cTw G t k := by
    simpa only [cTw, hkeq] using iyf.2.2
  have aya : cTw G t k < zG (G.subsequence k) := by
    change zG (G.subsequence k) + dFl G t k / q < _
    rw [hkeq]
    linarith [div_neg_of_neg_of_pos aOw hq]
  simpa only [(bli (G.subsequence k)).1, (bli (G.subsequence k)).2] using
    auz (G.subsequence k) (cTw G t k) ⟨hpos.le, aya⟩
      ((history (G.subsequence k)).history.afN (iyd G t k))
      (exD G F (fun i => (history i).history) t k x) hfloor
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.je
private theorem xMZ
    {Q R c d B A : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hc : 0 < c) (hd : 0 ≤ d)
    (hscalar : R / Q < 2 * c) (hdist : Real.sqrt Q * d < B)
    (hA : B * Real.sqrt (2 * c) < A) : d < A * R ^ (-1 / 2 : ℝ) := by
  have hroot : Real.sqrt R ≤ Real.sqrt (2 * c) * Real.sqrt Q := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * c)]
    exact Real.sqrt_le_sqrt ((div_lt_iff₀ hQ).mp hscalar).le
  have ad7 : d * Real.sqrt R < A := by
    calc
      _ ≤ d * (Real.sqrt (2 * c) * Real.sqrt Q) :=
        mul_le_mul_of_nonneg_left hroot hd
      _ = Real.sqrt (2 * c) * (Real.sqrt Q * d) := by ring
      _ < Real.sqrt (2 * c) * B := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = B * Real.sqrt (2 * c) := mul_comm _ _
      _ < A := hA
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg hR.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  exact (lt_div_iff₀ (Real.sqrt_pos.mpr hR)).mpr ad7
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
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qg (Qd ℝ (Fin 3)) G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance : Qh (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem pNQ
    (P : alX.{u}) (eaT : afB.{u})
    (hH : 0 < H) (hfinite : H ≠ ⊤) {epsilon C : ℝ}
    (hepsilon : 0 < epsilon) (aIk : epsilon ≤ eaT.aiz.bwf)
    (hC : 0 < C)
    (bli : ∀ k, (F k).parameters.epsilon = epsilon ∧ (F k).parameters.C = C)
    (awX : ∀ k, ∀ s ∈ (W k).interval, aUJ ((F k).connection s) s)
    (nO : ℕ → ℝ) (aCi : ∀ k, (nO k)⁻¹ ^ 2 ≤ (V).scale k)
    (auz : ∀ k, apl (F k) (Ico 0 (zG k)) (nO k))
    {B0 : ℝ} (yP : ∀ x : G.limit.carrier.carrier,
      (G.limit.flow.connection 0).iQ x ≤ B0)
    {X : Set G.limit.carrier.carrier} (hX : Qc X) (dbt : IsPreconnected X)
    {c : ℝ} (nW : ∀ t ∈ acV H,
      ∃ y ∈ X, (G.limit.flow.connection t).aF y ≤ c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ acV H, ∀ z ∈ X,
      (G.limit.flow.connection t).aF z ≤ K := by
  classical
  let c0 := max c 2 + 1
  have hc : c < c0 := by dsimp only [c0]; linarith [le_max_left c 2]
  have hc2 : 2 < c0 := by dsimp only [c0]; linarith [le_max_right c 2]
  have hc0 : 0 < c0 := by linarith
  obtain ⟨DX, hDX, hdiam⟩ :=
    xM0 P.m04 hH hfinite G.limit yP hX
  let A := 2 * (DX + 1) * Real.sqrt (2 * c0) + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  obtain ⟨D0, D, hD0, hD, iwA⟩ :=
    lVv eaT epsilon hepsilon aIk C hC A hA.le
  let K := max 1 (max c0 (4 * c0 * D))
  refine ⟨K, le_max_left _ _, ?_⟩
  intro t ht z hz
  by_contra hnot
  have tW : K < (G.limit.flow.connection t).aF z := lt_of_not_ge hnot
  have pNR : c0 < (G.limit.flow.connection t).aF z :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt tW
  have hDz : 4 * c0 * D < (G.limit.flow.connection t).aF z :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt tW
  have hRz : 0 < (G.limit.flow.connection t).aF z := hc0.trans pNR
  obtain ⟨y0, hy0, xM1⟩ := nW t ht
  have hcont := (P.m04.acO 3 G.limit.carrier.carrier
    (G.limit.flow.metric t) (G.limit.flow.connection t)).atH.continuous
  obtain ⟨y, hy, hRy⟩ := dbt.intermediate_value hy0 hz hcont.continuousOn
    ⟨xM1.trans hc.le, pNR.le⟩
  have lZ2 := l1X G P t ht y (half_pos hc0)
  have leE := l1X G P t ht z (half_pos hRz)
  have xM2 := xM3 G t ht y z zero_lt_one
  have xM4 := pNS hfinite G
    (fun k => jSO (history k)) t ht
  have xM5 : ∀ᶠ k : ℕ in atTop, 2 * D0 / c0 ≤ (V).scale (G.subsequence k) :=
    ((V).bts.comp G.ahP.tendsto_atTop).eventually
      (eventually_ge_atTop (2 * D0 / c0))
  obtain ⟨k, hky, hkz, hkd, hkt, hkq⟩ :=
    (lZ2.and (leE.and (xM2.and (xM4.and xM5)))).exists
  let hs := hky.1
  let q := (V).scale (G.subsequence k)
  let tau := ((V).base (G.subsequence k)).1 + t / q
  let yk := (G.embedding k).forward t hs y
  let zk := (G.embedding k).forward t hs z
  let Ry := ((V).flow (G.subsequence k)).scalar ⟨tau, yk⟩
  let Rz := ((V).flow (G.subsequence k)).scalar ⟨tau, zk⟩
  have hq : 0 < q := (G.embedding k).iO
  have pNT : |Ry / q - c0| < c0 / 2 := by
    have zL := hky.2.2 hs
    change |Ry / q - (G.limit.flow.connection t).aF y| < c0 / 2 at zL
    rwa [hRy] at zL
  have xM6 : |Rz / q - (G.limit.flow.connection t).aF z| <
      (G.limit.flow.connection t).aF z / 2 := hkz.2.2 hs
  have xM7 : c0 / 2 < Ry / q := by linarith [(abs_lt.mp pNT).1]
  have jVc : Ry / q < 2 * c0 := by linarith [(abs_lt.mp pNT).2]
  have jxu : (G.limit.flow.connection t).aF z / 2 < Rz / q := by
    linarith [(abs_lt.mp xM6).1]
  have xM8 : (c0 / 2) * q < Ry := (lt_div_iff₀ hq).mp xM7
  have xM9 : 0 < Ry := lt_trans (by positivity) xM8
  have xNa : D0 ≤ Ry := by
    have hq' : 2 * D0 ≤ q * c0 := (div_le_iff₀ hc0).mp hkq
    nlinarith
  have aix : (nO (G.subsequence k))⁻¹ ^ 2 ≤ 4 * Ry := by
    apply (aCi (G.subsequence k)).trans
    have eox := mul_pos (show 0 < c0 - 2 by linarith) hq
    change q ≤ 4 * Ry
    nlinarith
  have xNb : tau ≤ zG (G.subsequence k) := by
    have hdiv := div_nonpos_of_nonpos_of_nonneg ht.1 hq.le
    change zG (G.subsequence k) + t / q ≤ zG (G.subsequence k)
    linarith
  have xNc : ∀ s ∈ (W (G.subsequence k)).interval, s < tau →
      s ∉ (F (G.subsequence k)).lG →
      ∀ w : ((F (G.subsequence k)).slice s).carrier,
        4 * Ry ≤ ((F (G.subsequence k)).connection s).aF w →
          ajR (F (G.subsequence k)) s w epsilon C := by
    intro s hsw hst _hregular w hw
    have hsh : s ∈ (history (G.subsequence k)).generalized.interval :=
      (history (G.subsequence k)).aPg.symm ▸ hsw
    have hsF := (history (G.subsequence k)).history.afN hsh
    have ae8 := auz (G.subsequence k) s
      ⟨jSO (history (G.subsequence k)) hsh,
        hst.trans_le xNb⟩ hsF w (aix.trans hw)
    simpa only [(bli (G.subsequence k)).1, (bli (G.subsequence k)).2]
      using ae8
  have xNd := iwA (F (G.subsequence k)) (W (G.subsequence k))
    (history (G.subsequence k)) (awX (G.subsequence k)) tau hkt.2.1 hkt.2.2 yk
      xNa xNc
  have hsource := hkd.2.2.2 hs
  let gk := ((V).flow (G.subsequence k)).metric tau
  have hd : Real.sqrt q * (gk.edist yk zk).toReal < 2 * (DX + 1) := by
    have bs4 := hdiam t ht y hy z hz
    exact hsource.2.trans_le (by linarith)
  have aao : (gk.edist yk zk).toReal < A * Ry ^ (-1 / 2 : ℝ) :=
    xMZ hq xM9 hc0 ENNReal.toReal_nonneg
      jVc hd (by dsimp only [A]; linarith)
  have xNe : zk ∈ gk.ball yk (A * Ry ^ (-1 / 2 : ℝ)) := by
    change gk.edist yk zk < ENNReal.ofReal _
    rw [← ENNReal.ofReal_toReal hsource.1]
    exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg aao)
      |>.mpr aao
  have hratio : Rz ≤ D * Ry := xNd zk xNe
  have fnI : Rz / q ≤ D * (Ry / q) := by
    simpa only [mul_div_assoc] using (div_le_div_of_nonneg_right hratio hq.le)
  have j4 : Rz / q < D * (2 * c0) :=
    fnI.trans_lt (mul_lt_mul_of_pos_left jVc hD)
  nlinarith
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je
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
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qj G.limit.carrier.carrier :=
  G.limit.carrier.measurableSpace
private local instance : Qk G.limit.carrier.carrier := G.limit.carrier.borelSpace
private local instance : Qg (Qd ℝ (Fin 3)) G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance : Qh (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
private local instance : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
private local instance : SecondCountableTopology G.limit.carrier.carrier :=
  G.limit.carrier.abd
private local instance : Qm G.limit.carrier.carrier := G.limit.connectedSpace
theorem xLV
    (P : alX.{u}) {a w epsilon kappa : ℝ}
    (hw : 0 < w) (hepsilon : 0 < epsilon)
    (hbase : ∀ k, a ≤ zG k)
    (aix : ∀ k, epsilon ≤ (F k).parameters.epsilon)
    (z9 : ∀ᶠ k in atTop,
      cu2 (F k) (Icc (a - w) (zG k)) kappa (fun _ _ => True))
    (t : ℝ) (ht : t ∈ acV H) (p : G.limit.carrier.carrier)
    {r rho R lambda : ℝ} (hr : 0 < r) (jD : 0 < rho) (cQ : rho < r)
    (hR : 0 < R) (hRr : R < r) (aaY : 0 < lambda) (gIu : lambda < 1)
    (adr : rho / lambda < R)
    (htime : Ioc (t - r ^ 2) t ⊆ acV H)
    (kq : ∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (G.limit.flow.metric t).ball p r,
      |(G.limit.flow.connection s).iQ x| ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (kappa * lambda ^ 3 * rho ^ 3) ≤
      m7 (G.limit.flow.metric t) ((G.limit.flow.metric t).ball p r) := by
  classical
  let g := G.limit.flow.metric t
  let aYd := Icc (t - rho ^ 2) t
  let dUW := closure (g.ball p R)
  have bMF : Qc aYd := isCompact_Icc
  have hsub : aYd ⊆ Ioc (t - r ^ 2) t :=
    xLW jD cQ
  have hKJ : aYd ⊆ acV H := hsub.trans htime
  have htop : t ∈ aYd := ⟨sub_le_self _ (sq_nonneg rho), le_rfl⟩
  have acR : t - rho ^ 2 ∈ aYd := ⟨le_rfl, sub_le_self _ (sq_nonneg rho)⟩
  have btX : Qc dUW :=
    PoincareMT.Proofs.M09.bri g (G.limit.complete t ht) p R
  have oD : dUW ⊆ g.ball p r := xLX g p hr hRr
  have a1K : g.ball p (rho / lambda) ⊆ g.ball p R := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal adr.le)
  obtain ⟨T, hT, _hTH, hKT⟩ :=
    xLY ht.1 jD (hKJ acR)
  have lB := G.ahP.tendsto_atTop.eventually
    (xLL zG (V).scale hw hT.le hbase
      (V).bts)
  have hv := G.ahP.tendsto_atTop.eventually z9
  have d7 := l1L G F
    (fun k => (history k).history) btX t ht aaY gIu
  have ap3 : r⁻¹ ^ 2 < rho⁻¹ ^ 2 := by
    have hinv : r⁻¹ < rho⁻¹ := by
      simpa only [one_div] using (one_div_lt_one_div_of_lt jD cQ)
    nlinarith [inv_pos.mpr hr, inv_pos.mpr jD]
  have acn := pNt G P bMF hKJ
    btX (B := rho⁻¹ ^ 2) (fun s hs x hx =>
      ((le_abs_self _).trans (kq s (hsub hs) x (oD hx))).trans_lt ap3)
  obtain ⟨k, hm, hK, j8, lB, hv⟩ :=
    (d7.and (acn.and ((xLZ G rho
      hepsilon).and (lB.and hv)))).exists
  let e := G.embedding k
  let Q := (V).scale (G.subsequence k)
  let hs : t ∈ Icc (-G.exhaustion.time k) 0 := hm.2.1
  let ht' := bei G k t hs
  let f := cCx e (G.exhaustion.ak0 k)
    (history (G.subsequence k)).history t hs ht'
  have hQ : 0 < Q := e.iO
  obtain ⟨w7, j4⟩ := xLR g
    (C := G.limit.rS)
    (D := (F (G.subsequence k)).slice (zG (G.subsequence k) + t / Q))
    ((F (G.subsequence k)).metric (zG (G.subsequence k) + t / Q)) f p
    hQ hR aaY adr btX (by
      rw [ddH]
      exact hm.1)
    (fun x hx v => (hm.2.2 hs ht' x hx v).1)
    (fun x hx v => (hm.2.2 hs ht' x hx v).2)
  have fHv : IsOpen (g.ball p R) := by
    let : PseudoEMetricSpace G.limit.carrier.carrier := g.btQ
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have xL0 : g.ball p R ⊆ G.exhaustion.space k :=
    subset_closure.trans hm.1
  let small := e.restrict hK.1 xL0
  have hball : ((F (G.subsequence k)).metric
      (zG (G.subsequence k) + t / Q)).ball (f p) (rho / Real.sqrt Q) ⊆
      gIv small (history (G.subsequence k)).history t htop ht' ''
        g.ball p R := w7.trans (image_mono a1K)
  have aar : ∀ s (hsk : s ∈ aYd), ∀ x ∈ g.ball p R,
      ((history (G.subsequence k)).generalized.connection
        (zG (G.subsequence k) + s / Q)).iQ
          (small.forward s hsk x) ≤ (rho / Real.sqrt Q)⁻¹ ^ 2 := by
    intro s hsk x hx
    have hn := (hK.2.2 s hsk (hK.1 hsk) x (subset_closure hx)).le
    have hnonneg : 0 ≤ ((V).flow (G.subsequence k)).aPX
        (e.aaF s (hK.1 hsk) x) := Real.sqrt_nonneg _
    have hc := xL1 (rho := rho)
      (K := ((V).flow (G.subsequence k)).aPX (e.aaF s (hK.1 hsk) x)) hQ
      (by simpa only [abs_of_nonneg hnonneg] using hn)
    have hc' := (le_abs_self _).trans hc
    simpa only [uO.aPX, abI.aaF,
      small, abI.restrict, e, aDa, Q,
      aew.scale] using hc'
  have xL2 : zG (G.subsequence k) + t / Q ∈
      Icc (a - w) (zG (G.subsequence k)) :=
    lB.2 t ⟨(hKT htop).1.le, (hKT htop).2⟩
  have jG := xLQ (history (G.subsequence k)) small
    ordConnected_Icc fHv p t htop ht' (div_pos jD (Real.sqrt_pos.mpr hQ))
    (j8.trans (aix (G.subsequence k))) hv xL2
    (fun s hs => pNm hQ t rho hs) (f p) hball aar
  have aiA := xL3 hQ aaY jG j4
  exact aiA.trans (measure_mono
    (fun x hx => hx.trans_le (ENNReal.ofReal_le_ofReal hRr.le)))
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
open wI
theorem l02
    (S : afB.{u}) (p : afC S.constants) :
    ∃ B sigma lambda : ℝ, bcJ S ≤ B ∧ 1 ≤ B ∧
      0 < sigma ∧ 0 < lambda ∧ lambda ≤ 1 / 8 ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∀ H : ℝ, 0 < H → nO⁻¹ ^ 2 ≤ H →
        let d := sigma / H
        let r := lambda / Real.sqrt H
        0 < d ∧ 0 < r ∧ (Real.sqrt H)⁻¹ ≤ 1 / 200 ∧
          64 * B * H * d ≤ 1 ∧ 312 * H * d ≤ 1 / 2 ∧
          r ≤ p.setup.epsilon ∧ H * r ^ 2 ≤ 1 ∧ r ^ 2 ≤ d ∧
          52 * H ≤ (r / 2)⁻¹ ^ 2 ∧ r ≤ nO ∧ d ≤ nO ^ 2 / 624 := by
  let B := max 1 (bcJ S)
  have hB : 1 ≤ B := le_max_left _ _
  have am1 : 0 < B := zero_lt_one.trans_le hB
  let sigma := min (1 / (128 * B)) (1 / 624)
  have oO : 0 < sigma := by dsimp only [sigma]; positivity
  have irt : sigma * (128 * B) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 128 * B)).mp (min_le_left _ _)
  have jEf : sigma ≤ 1 / 624 := min_le_right _ _
  let lambda := min (Real.sqrt sigma) (1 / 8)
  have aaY : 0 < lambda := by dsimp only [lambda]; positivity
  have l03 : lambda ≤ 1 / 8 := min_le_right _ _
  have xJU : lambda ^ 2 ≤ sigma := by
    have h := (sq_le_sq₀ aaY.le (Real.sqrt_nonneg sigma)).mpr
      (show lambda ≤ Real.sqrt sigma from min_le_left _ _)
    simpa only [Real.sq_sqrt oO.le] using h
  have pMH : lambda ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
    (sq_le_sq₀ aaY.le (by norm_num)).mpr l03
  refine ⟨B, sigma, lambda, le_max_right _ _, hB, oO, aaY, l03, ?_⟩
  intro nO aqL akr H hH oW
  dsimp only
  let d := sigma / H
  let r := lambda / Real.sqrt H
  have hroot : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH
  have hd : 0 < d := div_pos oO hH
  have hr : 0 < r := div_pos aaY hroot
  have jg : 1 ≤ H * nO ^ 2 := by
    have h := mul_le_mul_of_nonneg_right oW (sq_nonneg nO)
    have hcancel : nO⁻¹ ^ 2 * nO ^ 2 = 1 := by field_simp
    rwa [hcancel] at h
  have xJV : 1 / H ≤ nO ^ 2 := by
    apply (div_le_iff₀ hH).mpr
    nlinarith only [jg]
  have pMI : (Real.sqrt H)⁻¹ ≤ nO := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hroot).mpr
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (mul_pos aqL hroot).le).mp
    rw [mul_pow, Real.sq_sqrt hH.le]
    nlinarith only [jg]
  have xJW : nO ≤ 1 / 200 := akr.trans
    ((p.bd5 _).trans (p.setup.a3g.trans (min_le_left _ _)))
  have aqL : r ≤ nO := by
    calc
      r = lambda * (Real.sqrt H)⁻¹ := div_eq_mul_inv _ _
      _ ≤ 1 * nO := mul_le_mul (by linarith only [l03]) pMI
        (inv_pos.mpr hroot).le (by norm_num)
      _ = nO := one_mul _
  have pMJ : r ^ 2 = lambda ^ 2 / H := by
    dsimp only [r]
    rw [div_pow, Real.sq_sqrt hH.le]
  have hHr : H * r ^ 2 = lambda ^ 2 := by rw [pMJ]; field_simp
  have bau : 64 * B * H * d ≤ 1 := by
    have heq : 64 * B * H * d = 64 * B * sigma := by dsimp only [d]; field_simp
    rw [heq]
    nlinarith only [irt]
  have bvI : 312 * H * d ≤ 1 / 2 := by
    have heq : 312 * H * d = 312 * sigma := by dsimp only [d]; field_simp
    rw [heq]
    linarith only [jEf]
  have hrd : r ^ 2 ≤ d := by
    rw [pMJ]
    exact div_le_div_of_nonneg_right xJU hH.le
  have af3 : 52 * H ≤ (r / 2)⁻¹ ^ 2 := by
    rw [inv_pow, inv_eq_one_div]
    apply (le_div_iff₀ (sq_pos_of_pos (half_pos hr))).mpr
    nlinarith only [hHr, pMH]
  have ixA : d ≤ nO ^ 2 / 624 := by
    calc
      d = sigma * (1 / H) := by dsimp only [d]; ring
      _ ≤ (1 / 624) * (nO ^ 2) :=
        mul_le_mul jEf xJV (by positivity) (by norm_num)
      _ = _ := by ring
  exact ⟨hd, hr, pMI.trans xJW, bau, bvI,
    aqL.trans (akr.trans (p.bd5 _)), by nlinarith only [hHr, pMH],
    hrd, af3, aqL, ixA⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
open wI
theorem xJR
    (P : alX.{u}) (S : afB.{u})
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ H B d r : ℝ, 0 < H → bcJ S ≤ B → 0 < d → 0 < r →
          nO⁻¹ ^ 2 ≤ H → (Real.sqrt H)⁻¹ ≤ 1 / 200 →
          64 * B * H * d ≤ 1 → 312 * H * d ≤ 1 / 2 →
          r ≤ p.setup.epsilon → H * r ^ 2 ≤ 1 → r ^ 2 ≤ d →
          52 * H ≤ (r / 2)⁻¹ ^ 2 →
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
                    (connectedComponent q ∩ ((F.event origin hT).caps i).carrier).Nonempty) →
            ENNReal.ofReal (k * (r / 2) ^ 3) ≤
              m7 (F.metric origin) ((F.metric origin).ball q (r / 2)) := by
  classical
  let Q := Classical.choice (N.induction p hp)
  obtain ⟨eVn, b5e, l0X⟩ := xJQ S p hp
  let k := min (Q.bv7 / 512) (eVn / 64)
  have hk : 0 < k := lt_min (div_pos Q.aqS (by norm_num))
    (div_pos b5e (by norm_num))
  refine ⟨k, hk, ?_⟩
  intro nO aqL akr
  obtain ⟨cTp, eco, hlast, l0Y⟩ := l0X nO aqL akr
  let cutoff := min cTp (Q.cutoff nO)
  have pMG : cutoff ≤ cTp := min_le_left _ _
  have gCE : cutoff ≤ Q.cutoff nO := min_le_right _ _
  refine ⟨cutoff, lt_min eco (Q.dcJ nO aqL akr).1,
    pMG.trans hlast, ?_⟩
  intro H B d r hH hB hd hr oW cQ ecG dEY b61
    aed hrd af3 F O inputs origin ko q hscalar ahL
  let cTu := inputs.cb3 gCE
  have ark := Q.asd nO aqL akr F O cTu.b62
    cTu.old cTu.admissible cTu.amQ cTu.a6U
    cTu.scales cTu.canonical cTu.overlap
  have horigin := (ko (show origin ∈ Icc (origin - d) origin from
    ⟨by linarith only [hd], le_rfl⟩)).1
  let U := (F.metric origin).ball q r
  have hU : IsOpen U := isOpen_Iio.preimage
    ((M36.cnk (F.metric origin)).comp
      (continuous_const.prodMk continuous_id))
  have hqU : q ∈ U := by
    change (F.metric origin).edist q q < ENNReal.ofReal r
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hr
  have hJ : Icc (origin + -d) origin ⊆ F.vO := by
    intro t ht
    exact O.adn (ko (by simpa only [sub_eq_add_neg] using ht)).1
  obtain ⟨c, hc, e, agZ, hstop⟩ := jTV F
    (neg_nonpos.mpr hd.le) hJ U hU ⟨q, hqU⟩
  have avE (s : ℝ) (hs : s ∈ Icc c 0) : origin + s / 1 ∈
      abg O ∩ Ici (wO (p.i - 1)) := by
    apply ko
    simp only [div_one]
    constructor <;> linarith only [hc.1, hs.1, hs.2]
  have am1 : 0 < B := (exy S).trans_le hB
  have tO : 64 * B * H * (-c) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hc.1]) (by positivity)).trans ecG
  have eVo : 6 * (52 * H) * (-c) ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left
      (by linarith only [hc.1] : -c ≤ d) (by positivity : 0 ≤ 312 * H)
    nlinarith only [h, dEY]
  have xO : U ⊆ connectedComponent q :=
    ecu (F.metric origin) q r
  have hbounds := xJS P S p hp inputs e hc.2
    (by simpa only [div_one] using (avE c ⟨le_rfl, hc.2⟩).1.1)
    horigin hH oW hB cQ agZ q xO ahL hscalar tO
  have hRm : ∀ s (hs : s ∈ Icc c 0), ∀ x ∈ U,
      (F.connection (origin + s / 1)).iQ (e.forward s hs x) ≤ 52 * H :=
    fun s hs x hx => (hbounds s hs x hx).2
  have cTt : 0 < r / 2 := half_pos hr
  have fYt : 0 < r / 4 := by positivity
  have hmono (k' : ℝ) (hle : k ≤ k')
      (hv : ENNReal.ofReal (k' * (r / 2) ^ 3) ≤
        m7 (F.metric origin) ((F.metric origin).ball q (r / 2))) :
      ENNReal.ofReal (k * (r / 2) ^ 3) ≤
        m7 (F.metric origin) ((F.metric origin).ball q (r / 2)) :=
    (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hle (pow_nonneg cTt.le 3))).trans hv
  rcases hstop with pMD | ⟨hT, hcap⟩
  · subst c
    have ddG : Icc (-(r / 2) ^ 2) 0 ⊆ Icc (-d) 0 := by
      intro s hs
      constructor <;> nlinarith only [hs.1, hs.2, hrd, sq_nonneg r]
    have ecH : (F.metric origin).ball q (r / 2) ⊆ U := by
      intro y hy
      exact hy.trans_le (ENNReal.ofReal_le_ofReal (half_le_self hr.le))
    let test := e.restrict ddG ordConnected_Icc ecH
    let a := -(r / 2) ^ 2 / 8
    have ha : a ∈ Icc (-(r / 2) ^ 2) 0 := by
      dsimp only [a]
      constructor <;> nlinarith only [sq_nonneg (r / 2)]
    have cJU : a < 0 := div_neg_of_neg_of_pos
      (neg_neg_of_pos (sq_pos_of_pos cTt)) (by norm_num)
    have fYu := fYs P inputs.a6U e hc.2
      horigin agZ q xO ahL a (ddG ha) cJU q hqU
    have hre : r / 2 ≤ F.parameters.epsilon := by
      rw [inputs.old.aaX]
      exact (half_le_self hr.le).trans b61
    apply hmono (Q.bv7 / 512) (min_le_left _ _)
    exact ixx P ark q cTt hre test
      (fun hs y hy => agZ (ddG hs) y (ecH hy))
      (fun s hs y hy => (hRm s (ddG hs) y (ecH hy)).trans af3)
      ha le_rfl (avE a (ddG ha)).1 fYu
  · let : Nonempty (F.slice (origin + c / 1)).carrier := ⟨e.forward c ⟨le_rfl, hc.2⟩ q⟩
    obtain ⟨i, z, ⟨x, hx, hxz⟩, hz⟩ := hcap
    have hs : c ∈ Icc c 0 := ⟨le_rfl, hc.2⟩
    let chart := rH.aWD e hU c hs
    have mK := ixz P inputs.amQ e hU
      (by positivity : 0 ≤ 52 * H) agZ hRm eVo c hs
    have j4 : ∀ y ∈ chart.source, ∀ v : Qf (𝓡 3) y,
        (F.metric (origin + c / 1)).inner (chart y)
          (mfderiv (𝓡 3) (𝓡 3) chart y v) (mfderiv (𝓡 3) (𝓡 3) chart y v) ≤
            4 * (F.metric origin).inner y v v := by
      intro y hy v
      have hn : 0 ≤ (F.metric origin).inner y v v := by
        by_cases hv : v = 0
        · simp [hv]
        · exact ((F.metric origin).pos y v hv).le
      have h := (mK y hy v).2
      change (F.metric (origin + c / 1)).inner (e.forward c hs y)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward c hs) y v)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward c hs) y v) ≤
          4 * (F.metric origin).inner y v v
      nlinarith only [h, hn]
    have hDe := iwG (F.metric origin) (F.metric (origin + c / 1))
      chart j4 q (Subset.refl U) ⟨x, hx, hxz⟩
    have hdist : (F.metric (origin + c / 1)).edist z (e.forward c hs q) ≤
        ENNReal.ofReal (2 * r) := by
      let : Bundle.RiemannianBundle
          (Qf (𝓡 3) : (F.slice (origin + c / 1)).carrier → Type _) :=
        ⟨(F.metric (origin + c / 1)).toRiemannianMetric⟩
      have hsymm : (F.metric (origin + c / 1)).edist z (e.forward c hs q) =
          (F.metric (origin + c / 1)).edist (e.forward c hs q) z :=
        Manifold.riemannianEDist_comm
      rw [hsymm]
      exact hDe.le
    have l0Z : (F.connection (origin + c / 1)).aF z ≤ 4 * H := by
      rw [← hxz]
      exact (hbounds c hs x hx).1
    have hv := l0Y F O (inputs.cb3 pMG) (origin + c / 1) hT
      inferInstance (avE c hs).1 (avE c hs).2 i H r hr aed z hz l0Z
      (e.forward c hs q) hdist (r / 4) fYt (by linarith only [hr])
    have hcompact : Qc (closure ((F.metric origin).ball q (r / 2))) :=
      (F.aLV origin (O.adn horigin)).of_isClosed_subset
        isClosed_closure (subset_univ _)
    have adr : closure ((F.metric origin).ball q (r / 2)) ⊆ U :=
      M04.dA9 (F.metric origin) q hr
    apply hmono (eVn / 64) (min_le_right _ _)
    apply l00 P inputs.amQ e hU
      (by positivity : 0 ≤ 52 * H) agZ hRm eVo q cTt hcompact adr c hs
    simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hv
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
open wI
theorem pMB
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ H B d r : ℝ, 0 < H → bcJ S ≤ B → 0 < d → 0 < r →
          (p.r (Fin.last p.i))⁻¹ ^ 2 ≤ H → (Real.sqrt H)⁻¹ ≤ 1 / 200 →
          64 * B * H * d ≤ 1 → 312 * H * d ≤ 1 / 2 →
          r ≤ p.setup.epsilon → H * r ^ 2 ≤ 1 → r ^ 2 ≤ d →
          52 * H ≤ (r / 2)⁻¹ ^ 2 →
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
          apF p F O → ayj F → ai7 F →
          aIo F (abg O) →
          aJk p F O nO cutoff →
          apl F (abg O) nO →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
          ∀ origin : ℝ, origin < wO p.i →
            Icc (origin - d) origin ⊆
              abg O ∩ Ici (wO (p.i - 1)) →
          ∀ q : (F.slice origin).carrier,
            (∀ y ∈ (F.metric origin).ball q r,
              (F.connection origin).aF y ≤ 2 * H) →
            (¬ auT F origin q ∨
              ∃ hT : origin ∈ F.lG,
                ∀ [Nonempty (F.slice origin).carrier],
                  ∃ i : Fin (F.event origin hT).w6,
                    (connectedComponent q ∩ ((F.event origin hT).caps i).carrier).Nonempty) →
            ENNReal.ofReal (k * (r / 2) ^ 3) ≤
              m7 (F.metric origin) ((F.metric origin).ball q (r / 2)) := by
  classical
  obtain ⟨eVn, b5e, l0X⟩ := xJM S p hp
  let k := min (p.kappa (Fin.last p.i) / 512) (eVn / 64)
  have hk : 0 < k := lt_min (div_pos (p.aqS _) (by norm_num))
    (div_pos b5e (by norm_num))
  refine ⟨k, hk, ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, hlast, l0Y⟩ := l0X nO aqL akr
  refine ⟨cutoff, aix, hlast, ?_⟩
  intro H B d r hH hB hd hr oW cQ ecG dEY b61
    aed hrd af3 F O dFh old admissible amQ policy scales canonical overlap
    origin xJN ko q hscalar ahL
  have ark := ixv old (le_refl (p.kappa (Fin.last p.i)))
  have horigin := (ko (show origin ∈ Icc (origin - d) origin from
    ⟨by linarith only [hd], le_rfl⟩)).1
  let U := (F.metric origin).ball q r
  have hU : IsOpen U := isOpen_Iio.preimage
    ((M36.cnk (F.metric origin)).comp
      (continuous_const.prodMk continuous_id))
  have hqU : q ∈ U := by
    change (F.metric origin).edist q q < ENNReal.ofReal r
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hr
  have hJ : Icc (origin + -d) origin ⊆ F.vO := by
    intro t ht
    exact O.adn (ko (by simpa only [sub_eq_add_neg] using ht)).1
  obtain ⟨c, hc, e, agZ, hstop⟩ := jTV F
    (neg_nonpos.mpr hd.le) hJ U hU ⟨q, hqU⟩
  have avE (s : ℝ) (hs : s ∈ Icc c 0) : origin + s / 1 ∈
      abg O ∩ Ici (wO (p.i - 1)) := by
    apply ko
    simp only [div_one]
    constructor <;> linarith only [hc.1, hs.1, hs.2]
  have hold (s : ℝ) (hs : s ∈ Icc c 0) : origin + s / 1 ∈
      abg O ∩ cu7 p := by
    refine ⟨(avE s hs).1, (avE s hs).1.1, ?_⟩
    simp only [div_one]
    linarith only [hs.2, xJN]
  have tO : 64 * B * H * (-c) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hc.1]) (by
      have am1 := (exy S).trans_le hB
      positivity)).trans ecG
  have eVo : 6 * (52 * H) * (-c) ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left
      (by linarith only [hc.1] : -c ≤ d) (by positivity : 0 ≤ 312 * H)
    nlinarith only [h, dEY]
  have xO : U ⊆ connectedComponent q :=
    ecu (F.metric origin) q r
  have hbounds := pMC P S p hp old amQ e hc.2
    hH oW hB agZ hscalar (fun s hs => hold s (Ioo_subset_Icc_self hs))
    (fun s hs x hx => fYs P policy e hc.2
      horigin agZ q xO ahL s (Ioo_subset_Icc_self hs) hs.2 x hx) tO
  have hRm : ∀ s (hs : s ∈ Icc c 0), ∀ x ∈ U,
      (F.connection (origin + s / 1)).iQ (e.forward s hs x) ≤ 52 * H := by
    intro s hs x hx
    have jg : (((Real.sqrt H)⁻¹)⁻¹) ^ 2 = H := by
      rw [inv_inv, Real.sq_sqrt hH.le]
    simpa only [jg] using ixw P.towI
      (amQ _ (e.afN (mem_image_of_mem _ hs)))
      (inv_pos.mpr (Real.sqrt_pos.mpr hH)) cQ (e.forward s hs x)
      (by simpa only [jg] using (hbounds s hs x hx).1)
  have cTt : 0 < r / 2 := half_pos hr
  have fYt : 0 < r / 4 := by positivity
  have hmono (k' : ℝ) (hle : k ≤ k')
      (hv : ENNReal.ofReal (k' * (r / 2) ^ 3) ≤
        m7 (F.metric origin) ((F.metric origin).ball q (r / 2))) :
      ENNReal.ofReal (k * (r / 2) ^ 3) ≤
        m7 (F.metric origin) ((F.metric origin).ball q (r / 2)) :=
    (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hle (pow_nonneg cTt.le 3))).trans hv
  rcases hstop with pMD | ⟨hT, hcap⟩
  · subst c
    have ddG : Icc (-(r / 2) ^ 2) 0 ⊆ Icc (-d) 0 := by
      intro s hs
      constructor <;> nlinarith only [hs.1, hs.2, hrd, sq_nonneg r]
    have ecH : (F.metric origin).ball q (r / 2) ⊆ U := by
      intro y hy
      exact hy.trans_le (ENNReal.ofReal_le_ofReal (half_le_self hr.le))
    let test := e.restrict ddG ordConnected_Icc ecH
    let a := -(r / 2) ^ 2 / 8
    have ha : a ∈ Icc (-(r / 2) ^ 2) 0 := by
      dsimp only [a]
      constructor <;> nlinarith only [sq_nonneg (r / 2)]
    have cJU : a < 0 := div_neg_of_neg_of_pos
      (neg_neg_of_pos (sq_pos_of_pos cTt)) (by norm_num)
    have fYu := fYs P policy e hc.2
      horigin agZ q xO ahL a (ddG ha) cJU q hqU
    have hre : r / 2 ≤ F.parameters.epsilon := by
      rw [old.aaX]
      exact (half_le_self hr.le).trans b61
    apply hmono (p.kappa (Fin.last p.i) / 512) (min_le_left _ _)
    exact ixx P ark q cTt hre test
      (fun hs y hy => agZ (ddG hs) y (ecH hy))
      (fun s hs y hy => (hRm s (ddG hs) y (ecH hy)).trans af3)
      ha le_rfl (hold a (ddG ha)) fYu
  · let : Nonempty (F.slice (origin + c / 1)).carrier := ⟨e.forward c ⟨le_rfl, hc.2⟩ q⟩
    obtain ⟨i, z, ⟨x, hx, hxz⟩, hz⟩ := hcap
    have hs : c ∈ Icc c 0 := ⟨le_rfl, hc.2⟩
    let chart := rH.aWD e hU c hs
    have mK := ixz P amQ e hU
      (by positivity : 0 ≤ 52 * H) agZ hRm eVo c hs
    have j4 : ∀ y ∈ chart.source, ∀ v : Qf (𝓡 3) y,
        (F.metric (origin + c / 1)).inner (chart y)
          (mfderiv (𝓡 3) (𝓡 3) chart y v) (mfderiv (𝓡 3) (𝓡 3) chart y v) ≤
            4 * (F.metric origin).inner y v v := by
      intro y hy v
      have hn : 0 ≤ (F.metric origin).inner y v v := by
        by_cases hv : v = 0
        · simp [hv]
        · exact ((F.metric origin).pos y v hv).le
      have h := (mK y hy v).2
      change (F.metric (origin + c / 1)).inner (e.forward c hs y)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward c hs) y v)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward c hs) y v) ≤
          4 * (F.metric origin).inner y v v
      linarith only [h, hn]
    have hDe := iwG (F.metric origin) (F.metric (origin + c / 1))
      chart j4 q (Subset.refl U) ⟨x, hx, hxz⟩
    have hdist : (F.metric (origin + c / 1)).edist z (e.forward c hs q) ≤
        ENNReal.ofReal (2 * r) := by
      let : Bundle.RiemannianBundle
          (Qf (𝓡 3) : (F.slice (origin + c / 1)).carrier → Type _) :=
        ⟨(F.metric (origin + c / 1)).toRiemannianMetric⟩
      have hsymm : (F.metric (origin + c / 1)).edist z (e.forward c hs q) =
          (F.metric (origin + c / 1)).edist (e.forward c hs q) z :=
        Manifold.riemannianEDist_comm
      rw [hsymm]
      exact hDe.le
    have l0Z : (F.connection (origin + c / 1)).aF z ≤ 4 * H := by
      rw [← hxz]
      exact (hbounds c hs x hx).1
    have hv := l0Y F O dFh old admissible amQ scales canonical overlap
      (origin + c / 1) hT inferInstance (avE c hs).1 (avE c hs).2
      i H r hr aed z hz l0Z (e.forward c hs q) hdist (r / 4) fYt
      (by linarith only [hr])
    have hcompact : Qc (closure ((F.metric origin).ball q (r / 2))) :=
      (F.aLV origin (O.adn horigin)).of_isClosed_subset
        isClosed_closure (subset_univ _)
    have adr : closure ((F.metric origin).ball q (r / 2)) ⊆ U :=
      M04.dA9 (F.metric origin) q hr
    apply hmono (eVn / 64) (min_le_right _ _)
    apply l00 P amQ e hU
      (by positivity : 0 ≤ 52 * H) agZ hRm eVo q cTt hcompact adr c hs
    simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hv
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xKo
    (S : afB.{u}) (p : afC S.constants)
    {H B R : ℝ} (hH : 0 < H) (hB : wI.bcJ S ≤ B) (hR : 0 < R) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ r ≤ R ∧
      64 * B * H * d ≤ 1 ∧
      6 * (13 * max (4 * H) (Real.exp 4)) * d ≤ 1 / 2 ∧
      r ≤ 1 ∧ r ≤ p.setup.epsilon ∧ (r / 4) ^ 2 ≤ d / 2 ∧
      13 * max (4 * H) (Real.exp 4) ≤ (r / 4)⁻¹ ^ 2 ∧
      2 * H * r ^ 2 ≤ 1 ∧ 3 * r ≤ (Real.sqrt (4 * H))⁻¹ / (8 * B) := by
  have am1 : 0 < B := (wI.exy S).trans_le hB
  let K := 13 * max (4 * H) (Real.exp 4)
  have hK : 0 < K := by dsimp only [K]; positivity
  let d := min (1 / (64 * B * H)) (1 / (12 * K))
  have hd : 0 < d := by dsimp only [d]; positivity
  have lhP := (le_div_iff₀ (by positivity : 0 < 64 * B * H)).mp
    (min_le_left (1 / (64 * B * H)) (1 / (12 * K)))
  have xKp := (le_div_iff₀ (by positivity : 0 < 12 * K)).mp
    (min_le_right (1 / (64 * B * H)) (1 / (12 * K)))
  change d * (64 * B * H) ≤ 1 at lhP
  change d * (12 * K) ≤ 1 at xKp
  let r := min R (min 1 (min p.setup.epsilon (min (Real.sqrt d)
    (min (Real.sqrt K)⁻¹ (min (Real.sqrt (2 * H))⁻¹
      ((Real.sqrt (4 * H))⁻¹ / (24 * B)))))))
  have hepsilon := p.setup.epsilon_pos
  have hr : 0 < r := by dsimp only [r]; positivity
  have xKq : r ≤ R ∧ r ≤ 1 ∧ r ≤ p.setup.epsilon ∧ r ≤ Real.sqrt d ∧
      r ≤ (Real.sqrt K)⁻¹ ∧ r ≤ (Real.sqrt (2 * H))⁻¹ ∧
        r ≤ (Real.sqrt (4 * H))⁻¹ / (24 * B) := by
    simpa only [r, le_min_iff] using (le_refl r)
  rcases xKq with ⟨hrR, hr1, byH, hrd, hrK, hrH, l08⟩
  have affD : r ^ 2 ≤ d := by
    simpa only [Real.sq_sqrt hd.le] using (sq_le_sq₀ hr.le (Real.sqrt_nonneg d)).mpr hrd
  have hKr : K * r ^ 2 ≤ 1 := by
    have aek := (sq_le_sq₀ hr.le (inv_nonneg.mpr (Real.sqrt_nonneg K))).mpr hrK
    rw [inv_pow, Real.sq_sqrt hK.le] at aek
    exact (mul_le_mul_of_nonneg_left aek hK.le).trans_eq (mul_inv_cancel₀ hK.ne')
  have hHr : 2 * H * r ^ 2 ≤ 1 := by
    have h2H : 0 < 2 * H := by positivity
    have aek := (sq_le_sq₀ hr.le
      (inv_nonneg.mpr (Real.sqrt_nonneg (2 * H)))).mpr hrH
    rw [inv_pow, Real.sq_sqrt h2H.le] at aek
    exact (mul_le_mul_of_nonneg_left aek h2H.le).trans_eq (mul_inv_cancel₀ h2H.ne')
  refine ⟨d, r, hd, hr, hrR, by nlinarith, by nlinarith, hr1, byH,
    by nlinarith, ?_, hHr, ?_⟩
  · change K ≤ (r / 4)⁻¹ ^ 2
    rw [inv_pow, inv_eq_one_div]
    apply (le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < r / 4))).mpr
    nlinarith
  · calc
      3 * r ≤ 3 * ((Real.sqrt (4 * H))⁻¹ / (24 * B)) :=
        mul_le_mul_of_nonneg_left l08 (by norm_num)
      _ = (Real.sqrt (4 * H))⁻¹ / (8 * B) := by ring
theorem xKr
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p)
    {H R : ℝ} (hH : 0 < H)
    (oW : (p.r (Fin.last p.i))⁻¹ ^ 2 ≤ H) (hR : 0 < R) :
    ∃ V : ℝ, 0 < V ∧ ∀ (F : kW.{u}) (O : adG F),
      apF p F O → ai7 F →
      aIo F (abg O) →
      ∀ origin ∈ abg O ∩ cu7 p,
        ∀ q : (F.slice origin).carrier,
          (∀ y ∈ (F.metric origin).ball q (2 * R),
            (F.connection origin).aF y ≤ 2 * H) →
          (∀ y ∈ connectedComponent q, ∀ v : Qf (𝓡 3) y,
            0 ≤ (F.connection origin).e4 y v v) →
          (¬ auT F origin q ∨
            ∃ hT : origin ∈ F.lG,
              ∀ [Nonempty (F.slice origin).carrier],
                ∃ i : Fin (F.event origin hT).w6,
                  (connectedComponent q ∩ ((F.event origin hT).caps i).carrier).Nonempty) →
          ENNReal.ofReal V ≤
            m7 (F.metric origin) ((F.metric origin).ball q (R / 2)) := by
  obtain ⟨d, r, hd, hr, hrR, htime, d7, hr1, byH, hrtime, dDL, lDH, xKs⟩ :=
    xKo S p hH (le_refl (wI.bcJ S)) hR
  obtain ⟨k, hk, z9⟩ := xKe P S p compatible hH oW
    (le_refl (wI.bcJ S)) hd hr htime d7 hr1 byH
    hrtime dDL lDH xKs
  refine ⟨k * (r / 2) ^ 3, by positivity, ?_⟩
  intro F O old ab5 a5O origin horigin q hscalar m5 ahL
  have cQ := z9 F O old ab5 a5O origin horigin q
    (fun y hy => hscalar y (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))) m5 ahL
  apply cQ.trans (measure_mono ?_)
  intro y hy
  exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
private theorem xtF
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {s t : ℝ}
    (hs : s ∈ H.generalized.interval) (ht : t ∈ H.generalized.interval)
    {x : (H.generalized.slice s).carrier} {y : (H.generalized.slice t).carrier}
    (hst : s = t) (hxy : HEq (H.history.forward s hs x) (H.history.forward t ht y)) :
    HEq x y := by
  cases hst
  exact heq_of_eq ((H.history.az5 s hs).injective (eq_of_heq hxy))
theorem xtz
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {base Q a tau B eta : ℝ}
    (hbase : base ∈ H.generalized.interval) (kB : 0 < tau) (ha : a < -tau)
    (U : TopologicalSpace.Opens (F.slice base).carrier) (p0 : U)
    (e : rJ F (F.slice base) base Q (Icc a 0) U)
    (agZ : ∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x)
    (kq : ∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U,
      |(F.connection (base + s / Q)).iQ (e.forward s hs x)| ≤ B * Q)
    (hneg : ∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U,
      (F.connection (base + s / Q)).agn (e.forward s hs x) ≤ eta * Q) :
    ∃ htime : ∀ s ∈ Icc (-tau) 0, base + s / Q ∈ H.generalized.interval,
      ∃ d : abI H.generalized (H.generalized.slice base) base Q
          (Icc (-tau) 0) (H.history.forward base hbase ⁻¹' U),
        (∀ hs x, x ∈ H.history.forward base hbase ⁻¹' U →
          d.aaF 0 hs x = (⟨base, x⟩ : H.generalized.point)) ∧
        (∀ s hs x, x ∈ H.history.forward base hbase ⁻¹' U →
          H.history.forward (base + s / Q) (htime s hs) (d.forward s hs x) =
            e.forward s ⟨ha.le.trans hs.1, hs.2⟩ (H.history.forward base hbase x)) ∧
        (∀ s hs x, x ∈ H.history.forward base hbase ⁻¹' U →
          ∀ v w : Qf (𝓡 3) x,
            d.abL s hs x v w =
              e.abL s ⟨ha.le.trans hs.1, hs.2⟩ (H.history.forward base hbase x)
                (mfderiv (𝓡 3) (𝓡 3) (H.history.forward base hbase) x v)
                (mfderiv (𝓡 3) (𝓡 3) (H.history.forward base hbase) x w)) ∧
        (∀ s hs x, x ∈ H.history.forward base hbase ⁻¹' U →
          |H.generalized.aPX (d.aaF s hs x)| ≤ B * Q ∧
          (H.generalized.connection (base + s / Q)).agn
            (d.forward s hs x) ≤ eta * Q) := by
  obtain ⟨htime, d, hmap, d7, _hidentity⟩ :=
    lWA H hbase kB ha U p0 e agZ
  let d' := lVt H hbase U d
  have yA (s : ℝ) (hs : s ∈ Icc (-tau) 0)
      (x : (H.generalized.slice base).carrier) (hx : x ∈ H.history.forward base hbase ⁻¹' U) :
      H.history.forward (base + s / Q) (htime s hs) (d'.forward s hs x) =
        e.forward s ⟨ha.le.trans hs.1, hs.2⟩ (H.history.forward base hbase x) :=
    hmap s hs _ hx
  refine ⟨htime, d', ?_, yA, ?_, ?_⟩
  · intro hs x hx
    apply Sigma.ext (by simp : base + 0 / Q = base)
    apply xtF H (htime 0 hs) hbase (by simp)
    exact (heq_of_eq (yA 0 hs x hx)).trans (agZ _ _ hx)
  · intro s hs x hx v w
    exact (pEg H hbase U d U.isOpen s hs x hx v w).trans
      (d7 s hs _ hx _ _)
  · intro s hs x hx
    have hn := H.dqx (base + s / Q) (htime s hs) (d'.forward s hs x)
    have abH := H.ewU (base + s / Q) (htime s hs) (d'.forward s hs x)
    rw [yA s hs x hx] at hn abH
    change |(H.generalized.connection (base + s / Q)).iQ
        (d'.forward s hs x)| ≤ B * Q ∧ _
    rw [← hn, ← abH]
    exact ⟨kq _ _ _ hx, hneg _ _ _ hx⟩
theorem xtA
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {base Q a radius : ℝ}
    (hbase : base ∈ H.generalized.interval) (ha : a < 0)
    (x : (H.generalized.slice base).carrier)
    (e : rJ F (F.slice base) base Q (Icc a 0)
      ((F.metric base).ball (H.history.forward base hbase x) radius))
    (agZ : ∀ hs y, y ∈ (F.metric base).ball (H.history.forward base hbase x) radius →
      HEq (e.forward 0 hs y) y) :
    H.history.forward base hbase ⁻¹'
        (F.metric base).ball (H.history.forward base hbase x) radius =
      (H.generalized.metric base).ball x radius := by
  let h0 : (0 : ℝ) ∈ Icc a 0 := ⟨ha.le, le_rfl⟩
  have l7 := e.dds h0 ⟨a, ⟨le_rfl, ha.le⟩, ha⟩
  have hball : (F.metric base).ball (H.history.forward base hbase x) radius ⊆
      range (H.history.forward base hbase) := by
    rw [H.b2n base hbase]
    intro y hy
    have he : (⟨base + 0 / Q, e.forward 0 h0 y⟩ : Σ t, (F.slice t).carrier) =
        ⟨base, y⟩ := Sigma.ext (by simp) (agZ h0 y hy)
    exact (congrArg (fun p : Σ t, (F.slice t).carrier =>
      p.2 ∈ aUP F p.1) he).mp (l7 ⟨y, hy, rfl⟩)
  have himage := H.history.jTw base hbase x radius hball
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, hzy⟩ := himage.symm ▸ hy
    exact (H.history.az5 base hbase).injective hzy ▸ hz
  · intro hy
    exact himage ▸ mem_image_of_mem _ hy
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
theorem pFM
    {cQE epsilon A H : ℝ} (ive : fW9.{u} cQE)
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ cQE)
    (eHM : epsilon ≤ 1 / 200) (hA : 0 < A)
    {M : Type u} [Qb M]
    [Qg (Qd ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
    [Qj M] [Qk M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qm M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hC : kD.{u}) (hcomplete : mC g)
    (yZ : ∀ x, D.aaO x)
    (p : M) (hscalar : D.aF p ≠ 0)
    {ι : Type*} (U : ι → Opens M) [∀ i, Qm (U i)]
    (tau : ι → ℝ) (kB : ∀ i, 0 < tau i)
    (F : ∀ i, bY 3 (U i) (Icc (-tau i) 0))
    (d7 : ∀ i (y : U i) (v w : Qf (𝓡 3) y),
      ((F i).metric 0).inner y v w = g.inner y.val v w)
    (dUH : ∀ i t, t ∈ Icc (-tau i) 0 → ∀ y,
      ((F i).connection t).aaO y)
    (a4A : ∀ x y z : M, ∃ i, x ∈ U i ∧ y ∈ U i ∧ z ∈ U i)
    (a0E : ∀ x, H ≤ D.aF x →
      (∃ N : d9 g, N.connection = D ∧ N.epsilon = epsilon ∧
        D.aF x ≤ A * D.aF N.center) ∨ Qc (univ : Set M)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, D.iQ x ≤ B := by
  classical
  by_cases mo : ∀ x (v w : Qf (𝓡 3) x),
      aO.afl g x v w → 0 < D.oH x v w
  · exact xpT ive hepsilon cQ hA
      D (hC.acO 3 M g D) hcomplete yZ mo a0E
  push Not at mo
  obtain ⟨x, v, w, hframe, hbad⟩ := mo
  have hzero : D.jW x v w v w = 0 := by
    have xpU : D.jW x v w v w ≤ 0 := by
      simpa only [aO.oH, hframe.1, hframe.2.1,
        hframe.2.2, one_mul, zero_pow (by omega : 2 ≠ 0), sub_zero, div_one] using hbad
    exact le_antisymm xpU
      (D.aLF x (yZ x) v w)
  obtain ⟨hrank, _, ⟨cover⟩⟩ := xoK D hC
    U tau kB F d7 dUH p hscalar x v w
      hframe.1 hframe.2.1 hframe.2.2 hzero (fun y => a4A p x y)
  have hsec : ∀ i t, t ∈ Icc (-tau i) 0 →
      ((F i).connection t).ahW := fun i t ht y =>
    ((F i).connection t).aLF
      y (dUH i t ht y)
  have hcover : ∀ y : M, ∃ i, y ∈ U i := by
    intro y
    obtain ⟨i, _, _, hy⟩ := a4A p p y
    exact ⟨i, hy⟩
  exact xoF eHM D hC hcomplete
    yZ cover hrank
    (xpQ D hC hrank U tau kB F d7 hsec hcover)
    a0E
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
private noncomputable local instance afdT : Qe (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afdU : Qi ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance afdV :
    Qe (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afdW :
    Qi ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem xsc
    {M : Type*} [Qb M] [Qg E M] [Qh (𝓡 3) ∞ M]
    {a : ℝ} (ha : a < 0) (F : bY 3 M (Icc a 0))
    (hinterior : ∀ t ∈ Ioo a 0, ∀ x, (F.connection t).aaO x) :
    ∀ t ∈ Icc a 0, ∀ x, (F.connection t).aaO x := by
  intro t ht x
  apply (F.connection t).jQW
    (F.connection t).bRZ x
  intro v w
  have hclosure : t ∈ closure (Ioo a 0) := by
    rw [closure_Ioo ha.ne]
    exact ht
  have := mem_closure_iff_nhdsWithin_neBot.mp hclosure
  apply ge_of_tendsto
    (((M04.gwt F x v w v w).continuousOn t ht).mono
      Ioo_subset_Icc_self)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (F.connection s).aLF
    x (hinterior s hs x) v w
theorem xse
    {M : Type*} [Qb M] [Qg E M] [Qh (𝓡 3) ∞ M]
    {a : ℝ} (ha : a < 0)
    (aeN : ℕ → bY 3 M (Icc a 0)) (F : bY 3 M (Icc a 0))
    (nQ : ∀ (x : M) (r : ℕ) (K : Set (ℝ × E)), Qc K →
      K ⊆ Ioo a 0 ×ˢ (extChartAt (𝓡 3) x).target → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ r (fun p : ℝ × E =>
          ((aeN k).metric p.1).c7 (extChartAt (𝓡 3) x).symm p.2))
        (iteratedFDeriv ℝ r (fun p : ℝ × E =>
          (F.metric p.1).c7 (extChartAt (𝓡 3) x).symm p.2)) atTop K)
    (jG : ∀ eta : ℝ, 0 < eta → ∀ᶠ k in atTop, ∀ t ∈ Icc a 0,
      ∀ (x : M) (v w : Qf (𝓡 3) x),
        -eta ≤ ((aeN k).connection t).oH x v w) :
    ∀ t ∈ Icc a 0, ∀ x, (F.connection t).aaO x := by
  have hscalar (x : M) (r : ℕ) (j b : Fin 3) (K : Set (ℝ × E))
      (hK : Qc K) (hKU : K ⊆ Ioo a 0 ×ˢ (extChartAt (𝓡 3) x).target) :
      TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ r (fun p : ℝ × E =>
          ((aeN k).metric p.1).c7 (extChartAt (𝓡 3) x).symm p.2
            (EuclideanSpace.basisFun (Fin 3) ℝ j) (EuclideanSpace.basisFun (Fin 3) ℝ b)))
        (iteratedFDeriv ℝ r (fun p : ℝ × E =>
          (F.metric p.1).c7 (extChartAt (𝓡 3) x).symm p.2
            (EuclideanSpace.basisFun (Fin 3) ℝ j) (EuclideanSpace.basisFun (Fin 3) ℝ b)))
        atTop K := by
    let V := Ioo a 0 ×ˢ (extChartAt (𝓡 3) x).target
    have hV : IsOpen V := isOpen_Ioo.prod (isOpen_extChartAt_target x)
    have hsmooth (G : bY 3 M (Icc a 0)) :
        ContDiffOn ℝ ∞ (fun p : ℝ × E =>
          (G.metric p.1).c7 (extChartAt (𝓡 3) x).symm p.2) V := by
      intro p hp
      have hg : RiemannianMetric.ahF G.metric (Ioo a 0) :=
        G.smooth.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
      exact (hg.cbK isOpen_Ioo
        ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hp.2).contMDiffAt
          (extChartAt_target_mem_nhds' hp.2)) hp.1).contDiffWithinAt
    let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b)).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ j))
    have h := Poincare.Analysis.Calculus.eSh
      L hV (hsmooth F) (fun p hp => ⟨V, hV, hp,
        Eventually.of_forall fun k => hsmooth (aeN k)⟩) (nQ x)
    exact h.2 r K hK hKU
  apply xsc ha F
  intro t ht x
  have hj := RiemannianMetric.lWH
    (fun k => (aeN k).metric) F.metric
    (fun k => (aeN k).smooth.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
    (F.smooth.mono (prod_mono Ioo_subset_Icc_self subset_rfl)) isOpen_Ioo ht x
    (fun r _ a b => RiemannianMetric.lWI r
      (hscalar x r a b) ⟨ht, mem_extChartAt_target x⟩)
  apply pFt
    (fun k => (aeN k).connection t) (F.connection t) x hj.1
  intro eta jh
  exact (jG eta jh).mono fun k hk => hk t (Ioo_subset_Icc_self ht)
theorem xsf
    {ι : Type*} (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace E (M k)] [∀ k, IsManifold (𝓡 3) ∞ (M k)]
    {a : ℝ} (ha : a < 0) (aeN : ∀ k, bY 3 (M k) (Icc a 0))
    (i : ι) (e : ∀ k, Piece U i → M k)
    (he : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e k))
    (F : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
      bY 3 (Piece U i) (Icc a 0))
    (B : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (hcoeff : letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
      ∀ t ∈ Icc a 0, ∀ (x : Piece U i) v w, (F.metric t).inner x v w = B (t, x) v w)
    (nQ : ∀ m K, IsCompact K → K ⊆ Ioo a 0 ×ˢ U i → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (fun p : ℝ × E =>
        ((aeN k).metric p.1).c7
          (adN.aeT U hU (e k)) p.2))
      (iteratedFDeriv ℝ m B) atTop K)
    (jG : ∀ eta : ℝ, 0 < eta → ∀ᶠ k in atTop, ∀ t ∈ Icc a 0,
      ∀ (x : M k) (v w : TangentSpace (𝓡 3) x),
        -eta ≤ ((aeN k).connection t).oH x v w) :
    letI := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ t ∈ Icc a 0, ∀ x, (F.connection t).aaO x := by
  let := (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  let aGh := fun k => (aeN k).cQ6 (U i) (hU i) (e k) (he k)
  apply xse ha aGh F
  · intro x m K hK hKU
    rw [adN.fNQ U hU] at hKU
    have hseq (k : ℕ) : EqOn
        (fun p : ℝ × E => ((aeN k).metric p.1).c7
          (adN.aeT U hU (e k)) p.2)
        (fun p : ℝ × E => ((aGh k).metric p.1).c7
          (extChartAt (𝓡 3) x).symm p.2) (Ioo a 0 ×ˢ U i) := by
      intro p hp
      exact (adN.jBg U hU
        ((aeN k).metric p.1) (e k) (he k) x ⟨p.2, hp.2⟩).symm
    have hlim : EqOn B (fun p : ℝ × E => (F.metric p.1).c7
        (extChartAt (𝓡 3) x).symm p.2) (Ioo a 0 ×ˢ U i) := by
      intro p hp
      have zF : B p = (F.metric p.1).inner ⟨p.2, hp.2⟩ := by
        ext v w
        exact (hcoeff p.1 (Ioo_subset_Icc_self hp.1) ⟨p.2, hp.2⟩ v w).symm
      exact zF.trans (RiemannianMetric.dx3
        (U i) (hU i) (F.metric p.1) x ⟨p.2, hp.2⟩).symm
    exact ((nQ m K hK hKU).congr (Eventually.of_forall fun k =>
      (Poincare.Analysis.Calculus.baA
        (isOpen_Ioo.prod (hU i)) (hseq k) m).mono hKU)).congr_right
      ((Poincare.Analysis.Calculus.baA
        (isOpen_Ioo.prod (hU i)) hlim m).mono hKU)
  · intro eta jh
    filter_upwards [jG eta jh] with k hk t ht x v w
    rw [M36.cyk ((aGh k).connection t)
      ((aeN k).connection t) (f := e k) isOpen_univ (he k).contMDiff.contMDiffOn
      (fun _ _ _ _ => rfl) (mem_univ x) v w]
    exact hk t ht _ _ _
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
theorem xq9
    {F : kW.{u}} {base Q tau : ℝ}
    (U : TopologicalSpace.Opens (F.slice base).carrier) (p0 : U)
    (e : rJ F (F.slice base) base Q (Icc (-tau) 0) U)
    (h0 : (0 : ℝ) ∈ Icc (-tau) 0) (g : RiemannianMetric 3 U)
    (center : (F.slice base).carrier) (hp0 : p0.val = center) :
    let j := bXS U p0 e h0
    (∀ z : U, j z = z.val) →
    (∀ z (v w : TangentSpace (𝓡 3) z), g.inner z v w = Q * (F.metric base).inner (j z)
      (mfderiv (𝓡 3) (𝓡 3) j z v) (mfderiv (𝓡 3) (𝓡 3) j z w)) →
    ∀ {a byS R rho : ℝ} {m : ℕ}
      (cover : ewZ g p0 a R rho m),
    0 < a → a ≤ byS → R ≤ byS → ∀ jD : 0 < rho, 2 * rho < R →
    (F.metric base).ball (j p0) (6 * byS / Real.sqrt Q) ⊆ j.target →
    (∀ i, ∀ z ∈ Metric.closedBall (0 : E) (2 * rho), ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ g.c7 (cover.chart i).chart z v v ∧
        g.c7 (cover.chart i).chart z v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) →
    let h : RiemannianMetric 3 (F.slice base).carrier :=
      M13.ado (F.metric base) Q e.iO
    let D := aYc rho
    let C := Poincare.atD E center
    let p : C := ⟨center, mem_connectedComponent⟩
    letI := bT2 h center
    ∃ maps : Fin (m + 1) → D → C,
      (∀ i z, (maps i z).val = j ((cover.chart i).chart z.val)) ∧
      maps 0 (bDq jD) = p ∧
      (∀ i, Topology.IsOpenEmbedding (maps i) ∧
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (maps i)) ∧
      (∀ i z z', (1 / 2 : ℝ) * dist z z' ≤ dist (maps i z) (maps i z') ∧
        dist (maps i z) (maps i z') ≤ (3 / 2 : ℝ) * dist z z') ∧
      (∀ i z, dist p (maps i z) ≤ a + R) ∧
      (∀ i (z : D) (v w : TangentSpace (𝓡 3) z),
        (h.aFF center).inner (maps i z)
          (mfderiv (𝓡 3) (𝓡 3) (maps i) z v) (mfderiv (𝓡 3) (𝓡 3) (maps i) z w) =
        g.inner ((cover.chart i).chart z.val)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : D => (cover.chart i).chart y.val) z v)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : D => (cover.chart i).chart y.val) z w)) ∧
      ∃ core : Set D, IsCompact core ∧
        (∀ z : D, z ∈ core ↔ z.val ∈ Metric.closedBall (0 : E) (rho / 4)) ∧
        Metric.ball p a ⊆ ⋃ i, maps i '' core := by
  let j := bXS U p0 e h0
  dsimp only
  intro hmap d7 a byS R rho m cover ha haR hRR jD atx hcover baf
  let h : RiemannianMetric 3 (F.slice base).carrier :=
    M13.ado (F.metric base) Q e.iO
  have hsource := (fmT U p0 e h0).1
  have hm (z : U) (v w : TangentSpace (𝓡 3) z) :
      g.inner z v w = h.inner (j z)
        (mfderiv (𝓡 3) (𝓡 3) j z v) (mfderiv (𝓡 3) (𝓡 3) j z w) := d7 z v w
  have hc : h.ball (j p0) (6 * byS) ⊆ j.target := by
    rw [eUQ]
    exact hcover
  have akj := xra g h j hsource hm p0 cover
    ha haR hRR jD atx hc baf
  have hcenter : j.toPartialEquiv p0 = center := (hmap p0).trans hp0
  cases hcenter
  exact akj
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) {base A K aGF tau : ℝ}
  (hbase : base ∈ H.generalized.interval)
  (x : (H.generalized.slice base).carrier)
local notation "Q" => H.generalized.scalar (Sigma.mk base x)
local notation "U" => (TopologicalSpace.Opens.mk
  (RiemannianMetric.ball (F.metric base) (H.history.forward base hbase x) (A / Real.sqrt Q))
  (M04.bcl _ _ _))
theorem xrr
    (P : alX.{u}) (hA : 0 < A) (kB : 0 < tau) (htt : tau < aGF)
    (e : rJ F (F.slice base) base Q (Icc (-aGF) 0) U)
    (agZ : ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y)
    (hbound : ∀ s hs y, y ∈ U →
      (F.connection (base + s / Q)).iQ (e.forward s hs y) ≤ K * Q) :
    ∃ p0 : U, p0.val = H.history.forward base hbase x ∧
      ∃ htime : ∀ s ∈ Icc (-tau) 0, base + s / Q ∈ H.generalized.interval,
      ∃ d : abI H.generalized (F.slice base) base Q
          (Icc (-tau) 0) U,
      ∃ G : bY 3 U (Icc (-tau) 0),
        (∀ s hs y, y ∈ U → H.history.forward (base + s / Q) (htime s hs)
          (d.forward s hs y) = e.forward s ⟨(neg_lt_neg htt).le.trans hs.1, hs.2⟩ y) ∧
        (∀ s hs y, y ∈ U → ∀ v w : TangentSpace (𝓡 3) y,
          d.abL s hs y v w =
            e.abL s ⟨(neg_lt_neg htt).le.trans hs.1, hs.2⟩ y v w) ∧
        (∀ (s : ℝ) (hs : s ∈ Icc (-tau) 0) (z : U),
          (∀ v w : TangentSpace (𝓡 3) z,
            (G.metric s).inner z v w = d.abL s hs z.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice base).carrier) z v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice base).carrier) z w)) ∧
          (G.connection s).aF z =
            (H.generalized.connection (base + s / Q)).aF
              (d.forward s hs z.val) / Q ∧
          (G.connection s).iQ z =
            (H.generalized.connection (base + s / Q)).iQ
              (d.forward s hs z.val) / Q) ∧
        (∀ (s : ℝ) (hs : s ∈ Icc (-tau) 0) (z : U),
          (G.connection s).aF z =
            (F.connection (base + s / Q)).aF
              (e.forward s ⟨(neg_lt_neg htt).le.trans hs.1, hs.2⟩ z.val) / Q ∧
          (G.connection s).iQ z =
            (F.connection (base + s / Q)).iQ
              (e.forward s ⟨(neg_lt_neg htt).le.trans hs.1, hs.2⟩ z.val) / Q) ∧
        (∀ s ∈ Icc (-tau) 0, ∀ z : U, (G.connection s).iQ z ≤ K) ∧
        (∀ z : U, (G.connection 0).aF z =
          (F.connection base).aF z.val / Q) ∧
        (G.connection 0).aF p0 = 1 ∧
        (∀ y, y ∈ U → bee d y 0 ≤ 9 * K) ∧
        let h0 : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨neg_nonpos.mpr kB.le, le_rfl⟩
        let j := bXS U p0
          (cu4 H U htime d) h0
        j.source = univ ∧ j.target = U ∧ (∀ z : U, j z = z.val) := by
  have hcenter : H.history.forward base hbase x ∈ U := by
    change (F.metric base).edist _ _ < ENNReal.ofReal (A / Real.sqrt Q)
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr (div_pos hA (Real.sqrt_pos.mpr e.iO))
  let p0 : U := ⟨H.history.forward base hbase x, hcenter⟩
  obtain ⟨htime, d, hmaps, d7, yP⟩ :=
    lWA H hbase kB (neg_lt_neg htt) U p0 e agZ
  obtain ⟨G, hG⟩ := lWB P kB U ⟨p0, p0.property⟩ d
  have aar (s : ℝ) (hs : s ∈ Icc (-tau) 0) (z : U) :
      (G.connection s).aF z =
          (F.connection (base + s / Q)).aF
            (e.forward s ⟨(neg_lt_neg htt).le.trans hs.1, hs.2⟩ z.val) / Q ∧
        (G.connection s).iQ z =
          (F.connection (base + s / Q)).iQ
            (e.forward s ⟨(neg_lt_neg htt).le.trans hs.1, hs.2⟩ z.val) / Q := by
    constructor
    · rw [(hG s hs z).2.1, ← H.aBH _ (htime s hs), hmaps s hs z.val z.property]
    · rw [(hG s hs z).2.2, ← H.dqx _ (htime s hs),
        hmaps s hs z.val z.property]
  have hnorm (s : ℝ) (hs : s ∈ Icc (-tau) 0) (z : U) :
      (G.connection s).iQ z ≤ K := by
    rw [(aar s hs z).2]
    exact (div_le_iff₀ e.iO).mpr (hbound s _ z.val z.property)
  let h0 : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨neg_nonpos.mpr kB.le, le_rfl⟩
  have hscalar (z : U) : (G.connection 0).aF z =
      (F.connection base).aF z.val / Q := by
    have he : (⟨base + 0 / Q,
        e.forward 0 ⟨(neg_lt_neg htt).le.trans h0.1, h0.2⟩ z.val⟩ :
          Σ t, (F.slice t).carrier) = ⟨base, z.val⟩ :=
      Sigma.ext (by simp) (agZ _ z.val z.property)
    have hr := congrArg (fun p : Σ t, (F.slice t).carrier =>
      (F.connection p.1).aF p.2) he
    have hrQ := congrArg (fun a : ℝ => a / Q) hr
    exact (aar 0 h0 z).1.trans hrQ
  refine ⟨p0, rfl, htime, d, G, hmaps, d7, hG, aar, hnorm, hscalar, ?_, ?_, ?_⟩
  · rw [hscalar p0]
    change (F.connection base).aF (H.history.forward base hbase x) / Q = 1
    rw [H.aBH base hbase x]
    exact div_self e.iO.ne'
  · intro y hy
    have yA := (hG 0 h0 ⟨y, hy⟩).2.1
    have xrD : bee d y 0 =
        (G.connection 0).aF ⟨y, hy⟩ := by
      rw [bee, dif_pos h0]
      exact yA.symm
    rw [xrD]
    have hs := (G.connection 0).bkD (⟨y, hy⟩ : U)
    norm_num only [Nat.cast_ofNat, OfNat.ofNat, pow_two] at hs
    exact (le_abs_self _).trans (hs.trans (mul_le_mul_of_nonneg_left (hnorm 0 h0 _) (by norm_num)))
  · have hj := fmT U p0
      (cu4 H U htime d) h0
    exact ⟨hj.1, hj.2.1.trans yP.2, yP.1⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable (U : ℕ → Opens E) [∀ i, Nonempty (U i)]
  {M : Type u} [Qb M] [Qg E M]
theorem xtl {i : ℕ}
    {e : U i → M} (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞
      (adN.aeT (fun j => (U j : Set E))
        (fun j => (U j).isOpen) e) (U i) := by
  apply adN.caY
  rw [fbg]
  exact he
theorem xtm {i : ℕ}
    {e : U i → M} (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e) (x : U i) :
    mfderiv (𝓡 3) (𝓡 3)
      (adN.aeT (fun j => (U j : Set E))
        (fun j => (U j).isOpen) e) x.val =
      mfderiv (𝓡 3) (𝓡 3) e x := by
  have hs : letI := (U i).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ e x := by
    rw [fbg]
    exact he.contMDiffAt
  have hd := adN.cRn
    (fun j => (U j : Set E)) (fun j => (U j).isOpen) x hs
  rw [fbg] at hd
  exact hd
variable [Qh (𝓡 3) ∞ M]
theorem xtn (g : RiemannianMetric 3 M)
    {i : ℕ} {e : U i → M} (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e) :
    ContDiffOn ℝ ∞
      (g.c7
        (adN.aeT (fun j => (U j : Set E))
          (fun j => (U j).isOpen) e)) (U i) := by
  intro x hx
  exact (g.aii
    ((xtl U he).contMDiffAt
      ((U i).isOpen.mem_nhds hx))).contDiffWithinAt
variable {N : Type v} [Qb N] [Qg E N]
  [Qh (𝓡 3) ∞ N]
theorem gHu
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    {i : ℕ} {e : U i → M} (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (dQ : E → N) (aaV : ContMDiffOn (𝓡 3) (𝓡 3) ∞ dQ (U i))
    (yA : ∀ (x : U i) (v w : Qf (𝓡 3) x),
      g.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
        (mfderiv (𝓡 3) (𝓡 3) e x w) =
      h.inner (dQ x.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : U i => dQ y.val) x v)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : U i => dQ y.val) x w)) :
    EqOn (g.c7
      (adN.aeT (fun j => (U j : Set E))
        (fun j => (U j).isOpen) e)) (h.c7 dQ) (U i) := by
  intro x hx
  let y : U i := ⟨x, hx⟩
  have hd := xtm U he y
  have arT := Poincare.Geometry.Manifold.ahV.djr
    (I := 𝓡 3) (I' := 𝓡 3) (U i) dQ
    ((aaV.contMDiffAt ((U i).isOpen.mem_nhds hx)).mdifferentiableAt (by simp))
    (x := y)
  ext v w
  change g.inner
    (adN.aeT (fun j => (U j : Set E))
      (fun j => (U j).isOpen) e x)
    (mfderiv (𝓡 3) (𝓡 3)
      (adN.aeT (fun j => (U j : Set E))
        (fun j => (U j).isOpen) e) x v)
    (mfderiv (𝓡 3) (𝓡 3)
      (adN.aeT (fun j => (U j : Set E))
        (fun j => (U j).isOpen) e) x w) =
    h.inner (dQ x) (mfderiv (𝓡 3) (𝓡 3) dQ x v) (mfderiv (𝓡 3) (𝓡 3) dQ x w)
  rw [hd]
  have hpoint := adN.a6H
    (fun j => (U j : Set E)) (fun j => (U j).isOpen) e y
  rw [hpoint]
  have hr := yA y v w
  rw [arT] at hr
  convert! hr using 1
omit [∀ i, Nonempty (U i)] in
theorem pGv {i : ℕ}
    {f g : E → E →L[ℝ] E →L[ℝ] ℝ} (heq : EqOn f g (U i))
    (m : ℕ) {x : E} (hx : x ∈ U i) :
    iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x := by
  have acP : f =ᶠ[𝓝 x] g := by
    filter_upwards [(U i).isOpen.mem_nhds hx] with y hy
    exact heq hy
  exact (acP.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds
end PoincareMT.je
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.amn
open aho.byV
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
theorem yeH (hepsilon : epsilon ≤ 1 / 200)
    (p : N.model.carrier) :
    ∃ (e : Qa (Qd ℝ (Fin 3)) N.model.carrier)
      (g₀ h : RiemannianMetric 3 (Qd ℝ (Fin 3)))
      (D₀ : aO g₀) (_Dh : aO h)
      (U : Set (Qd ℝ (Fin 3))),
      IsOpen U ∧ (0 : Qd ℝ (Fin 3)) ∈ U ∧ U ⊆ e.source ∧ e 0 = p ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      (∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible) ∧
      (∀ y ∈ U, ∀ v w : Qf (𝓡 3) y,
        g₀.inner y v w = N.afY.inner (e y)
          (mfderiv (𝓡 3) (𝓡 3) e y v) (mfderiv (𝓡 3) (𝓡 3) e y w)) ∧
      (∀ y ∈ U, ∀ v w : Qf (𝓡 3) y,
        h.inner y v w = N.aOH.inner (e y)
          (mfderiv (𝓡 3) (𝓡 3) e y v) (mfderiv (𝓡 3) (𝓡 3) e y w)) ∧
      g₀.jd 0 = innerSL ℝ ∧
      abq.aaZ g₀.jd 0 = 0 ∧
      (∀ j : ℕ, j ≤ 2 → ∀ v : Fin (2 + j) → Qd ℝ (Fin 3),
        |D₀.aaC (chY g₀ h) j 0 v| ≤
          epsilon * ∏ i, ‖v i‖) ∧
      (∀ u v : Qf (𝓡 3) (0 : Qd ℝ (Fin 3)),
        aO.afl g₀ 0 u v → D₀.oH 0 u v = 1) := by
  obtain ⟨e, g₀, h, D₀, Dh, U, hU, h0, iAK, hep, he, hei, hinv, hg₀, hh, hzero, hΓ⟩ :=
    N.yeE p
  have hg₀' : ∀ y ∈ U, ∀ v w : Qf (𝓡 3) y,
      g₀.inner y v w = N.afY.inner (e y)
        (mfderiv (𝓡 3) (𝓡 3) e y v) (mfderiv (𝓡 3) (𝓡 3) e y w) := by
    intro y hy v w
    exact congrArg (fun A => A v w) (hg₀ y hy)
  have hh' : ∀ y ∈ U, ∀ v w : Qf (𝓡 3) y,
      h.inner y v w = N.aOH.inner (e y)
        (mfderiv (𝓡 3) (𝓡 3) e y v) (mfderiv (𝓡 3) (𝓡 3) e y w) := by
    intro y hy v w
    exact congrArg (fun A => A v w) (hh y hy)
  refine ⟨e, g₀, h, D₀, Dh, U, hU, h0, iAK, hep, he, hei, hinv, hg₀', hh', hzero, hΓ, ?_, ?_⟩
  · have hnorm (v : Qd ℝ (Fin 3)) :
        N.afY.cV (e 0) (mfderiv (𝓡 3) (𝓡 3) e 0 v) = ‖v‖ := by
      unfold RiemannianMetric.cV
      rw [← hg₀' 0 h0]
      change Real.sqrt (g₀.jd 0 v v) = ‖v‖
      rw [hzero]
      exact (norm_eq_sqrt_re_inner (𝕜 := ℝ) v).symm
    intro j hj v
    have hpull := D₀.fFg N.aCP hU
      (he.mono iAK) hinv hg₀' (izA g₀ h) N.gEP
      (fun y hy w => by
        change h.inner y (w 0) (w 1) - g₀.inner y (w 0) (w 1) =
          N.aOH.inner (e y) (mfderiv (𝓡 3) (𝓡 3) e y (w 0))
            (mfderiv (𝓡 3) (𝓡 3) e y (w 1)) -
          N.afY.inner (e y) (mfderiv (𝓡 3) (𝓡 3) e y (w 0))
            (mfderiv (𝓡 3) (𝓡 3) e y (w 1))
        rw [hh' y hy, hg₀' y hy]) j h0 v
    rw [hpull]
    have hbound := N.yeI hepsilon j hj (e 0)
      (fun i => mfderiv (𝓡 3) (𝓡 3) e 0 (v i))
    simpa only [hnorm] using hbound
  · intro u v hpair
    rw [D₀.cyk N.aCP hU
      (he.mono iAK) hg₀' h0]
    apply N.bPl
    simpa only [aO.afl, hg₀' 0 h0] using hpair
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
noncomputable def c2s : kW.{u} where
  n5 := F0.n5
  aj5 := F0.aj5
  parameters := F0.parameters
  vO := Ici 0
  aJc := ordConnected_Ici
  ao7 := fun _ ht => ht
  zero_mem := show (0 : Real) ≤ 0 from le_rfl
  slice := Q.aMG
  metric := Q.cSQ
  connection := Q.ipS
  aLV := Q.wC3
  cJs := Q.wC4
  daV := Q.wC5
  cJt := Q.wC6
  lG := Q.a1U
  aiI := Q.lKb
  cAv := Q.wC7
  eTc := Q.wC8
  am3 := Q.fk3
  clT := Q.wC9
  event := Q.brc
  aPe := Q.dTM m13
  cH5 := Q.wDa
  eTd := Q.wDb m13
  cSO := Q.wDc m13
  bMs := Q.wDd
theorem wDe : (Q.c2s m13).vO = Ici 0 := rfl
theorem wDf : ai7 (Q.c2s m13) := Q.wDg
theorem wDh :
    aIo (Q.c2s m13) (Q.c2s m13).vO where
  nonempty := by
    intro T _ hT hne
    let : Nonempty (Q.aMG T).carrier := hne
    exact Q.wCZ T hT
  vanishing := by
    intro T _ hT he
    let : IsEmpty (Q.aMG T).carrier := he
    exact Q.wDi m13 T hT
end PoincareMT.M51.a0S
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
theorem iA6 (j5 : aaM.{u} 3)
    {T start tau : ℝ} {x y : G.Point} (C : blj G T start x)
    (kB : 0 < tau) (exq : tau ≤ T - start)
    (p0 : zH G T 0 tau x y) (hp0 : ag5 G p0 < C.barrier) :
    ltG G T 0 tau x y := by
  classical
  let : Bundle.RiemannianBundle (Qf (gI 3) : G.Point → Type _) :=
    ⟨(k6.bCY G.e9).toRiemannianMetric⟩
  let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
  obtain ⟨hfinite, p, D, hD, hp, _, afT, zQ⟩ :=
    yis j5 C kB exq p0 hp0
  obtain ⟨alpha, phi, jw, hlim, _, lB, hx, hy⟩ :=
    yok p hD zQ C.fny (fun k => (hp k).2)
  let gamma (s : ℝ) := alpha (projIcc 0 (Real.sqrt tau) (Real.sqrt_nonneg tau) s)
  have h7H (s : ℝ) (hs : s ∈ Icc 0 (Real.sqrt tau)) : gamma s = alpha ⟨s, hs⟩ := by
    simp only [gamma, projIcc_of_mem _ hs]
  have yoF (s : ℝ) (hs : s ∈ Icc 0 (Real.sqrt tau)) :
      G.e9.rW (gamma s) = T - s ^ 2 := by
    rw [h7H s hs]
    exact lB ⟨s, hs⟩
  have yoG : gamma 0 = x :=
    (h7H 0 ⟨le_rfl, Real.sqrt_nonneg tau⟩).trans hx
  have yoH : gamma (Real.sqrt tau) = y :=
    (h7H _ ⟨Real.sqrt_nonneg tau, le_rfl⟩).trans hy
  obtain ⟨kN, yoI⟩ := ynI (Real.sqrt_nonneg tau) alpha
    (fun k s => (p (phi k)).curve (s ^ 2)) hlim
  have aeF : ∀ x' y' : G.Point, gamma 0 = x' → gamma (Real.sqrt tau) = y' →
      btD G T 0 tau x' y' →
      (∀ q : ℕ → zH G T 0 tau x' y',
        TendstoUniformlyOn (fun k s => (q k).curve (s ^ 2)) gamma atTop (Icc 0 (Real.sqrt tau)) →
        (∀ k, IntervalIntegrable (k6.aFz (q k)) volume 0 (Real.sqrt tau) ∧
          (∫ s in 0..Real.sqrt tau, k6.aFz (q k) s) ≤ D) →
        Tendsto (fun k => ag5 G (q k)) atTop (𝓝 (aMx G T 0 tau x' y')) →
        ltG G T 0 tau x' y') := by
    intro x' y' hx' hy' hf q hq yoJ yoK
    subst x'
    subst y'
    exact yoD j5 kB gamma kN yoF q hf hq yoJ yoK
  exact aeF x y yoG yoH hfinite (fun k => p (phi k)) yoI
    (fun k => zQ (phi k)) (afT.comp jw.tendsto_atTop)
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qj M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
def aWF (H : zX F T M)
    (g9 : kD.{u}) (t : ℝ) (ht : t ∈ Ico H.reference.kQ T)
    (S : Set (F.slice t).carrier) : Set (H.aej g9) :=
  (fun x : H.aej g9 => H.reference.forward t ht x) ⁻¹' S
theorem l5m (H : zX F T M)
    (g9 : kD.{u}) (t : ℝ) (ht : t ∈ Ico H.reference.kQ T)
    (S : Set (F.slice t).carrier)
    (l7 : H.reference.inverse t ht '' S ⊆ H.reference.anV) :
    sSup (range (fun x : H.aWF g9 t ht S =>
      H.reference.scalar t (x : H.aej g9))) =
      aem (F.metric t) (F.connection t) S := by
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨H.reference.forward t ht (x : H.aej g9), x.property⟩,
      H.reference.aBH t ht (x : H.aej g9)⟩
  · rintro ⟨y, rfl⟩
    let x : H.aej g9 :=
      ⟨H.reference.inverse t ht y, l7 ⟨y, y.property, rfl⟩⟩
    have hx : x ∈ H.aWF g9 t ht S := by
      change H.reference.forward t ht (H.reference.inverse t ht y) ∈ S
      exact (H.reference.z7 t ht y).symm ▸ y.property
    refine ⟨⟨x, hx⟩, ?_⟩
    exact (H.reference.aBH t ht (H.reference.inverse t ht y)).symm.trans
      (congrArg (F.connection t).aF (H.reference.z7 t ht y))
theorem dq0 (H : zX F T M)
    (g9 : kD.{u}) (t : ℝ) (ht : t ∈ Ico H.reference.kQ T)
    (S : Set (F.slice t).carrier) {A : Set (H.aej g9)}
    (w7 : H.reference.inverse t ht '' S ⊆ Subtype.val '' A) :
    H.aWF g9 t ht S ⊆ A := by
  intro x hx
  obtain ⟨a, ha, hax⟩ := w7
    ⟨H.reference.forward t ht x, hx, H.reference.tA t ht x⟩
  have heq : a = x := Subtype.ext hax
  exact heq ▸ ha
theorem x2L
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qc A) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
      ∀ N : nJ (F.metric t), N.connection = F.connection t →
      H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
      ∀ y ∈ N.core,
        |(N.ajj y)⁻¹ ^ 2 -
          aem (H.awp g9) (H.agV g9)
            (H.aWF g9 t ht ((F.metric t).ball y (N.ajj y)))| < δ := by
  filter_upwards [H.l5k g9 hA hδ] with t hsup
  intro ht N aeS w7 y hy
  let B := (F.metric t).ball y (N.ajj y)
  have hyB : y ∈ B := by
    change (F.metric t).edist y y < ENNReal.ofReal (N.ajj y)
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr (N.aOC y hy)
  have hBN : B ⊆ N.carrier := fun z hz => N.aZP y hy (subset_closure hz)
  have foa : H.reference.inverse t ht '' B ⊆ Subtype.val '' A :=
    (image_mono hBN).trans w7
  have exZ : H.reference.inverse t ht '' B ⊆ H.reference.anV := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := foa hz
    exact a.property
  let x : H.aej g9 :=
    ⟨H.reference.inverse t ht y, exZ ⟨y, hyB, rfl⟩⟩
  have hx : x ∈ H.aWF g9 t ht B := by
    change H.reference.forward t ht (H.reference.inverse t ht y) ∈ B
    exact (H.reference.z7 t ht y).symm ▸ hyB
  have h := hsup (H.aWF g9 t ht B) ⟨x, hx⟩
    (H.dq0 g9 t ht B foa)
  rw [H.l5m g9 t ht B exZ, ← aeS,
    N.a28 y hy] at h
  exact h
end PoincareMT.zX
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
theorem x3p
    {M : Type u} {N : Type v} [Qb M] [Qb N]
    [Qg (Qd ℝ (Fin 3)) M]
    [Qg (Qd ℝ (Fin 3)) N]
    [Qh (𝓡 3) ∞ M] [Qh (𝓡 3) ∞ N]
    {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ a b : Qf (𝓡 3) y,
      g.inner y a b = h.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y a)
        (mfderiv (𝓡 3) (𝓡 3) f y b))
    {x : M} (hx : x ∈ U) :
    aje g D x = aje h D' (f x) := by
  let : FiniteDimensional ℝ (Qf (𝓡 3) x) := by
    unfold TangentSpace
    infer_instance
  let : FiniteDimensional ℝ (Qf (𝓡 3) (f x)) := by
    unfold TangentSpace
    infer_instance
  let L := (LinearEquiv.ofBijective (mfderiv (𝓡 3) (𝓡 3) f x).toLinearMap
    (g.aXJ h x
      (fun a b => (d7 x hx a b).symm))).toContinuousLinearEquiv
  have hL (a : Qf (𝓡 3) x) : L a = mfderiv (𝓡 3) (𝓡 3) f x a := rfl
  have hscalar : D.aF =ᶠ[𝓝 x] D'.aF ∘ f :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx)
      (fun y hy => D.av9 D' hU hf d7 hy)
  have hd (a : Qf (𝓡 3) x) :
      mvfderiv (𝓡 3) D'.aF (f x) (L a) =
        mvfderiv (𝓡 3) D.aF x a := by
    rw [hL, ← mvfderiv_comp_apply x
      (D'.atH.mdifferentiable (by simp) _)
      (((hf x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)),
      Poincare.aMc hscalar.symm]
  unfold aje
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨⟨L a, ?_⟩, congrArg abs (hd a)⟩
    rw [hL, ← d7 x hx]
    exact a.property
  · rintro ⟨a, rfl⟩
    have ha : g.inner x (L.symm a.1) (L.symm a.1) = 1 := by
      have hi := d7 x hx (L.symm a.1) (L.symm a.1)
      change g.inner x (L.symm a.1) (L.symm a.1) =
        h.inner (f x) (L (L.symm a.1)) (L (L.symm a.1)) at hi
      simpa only [L.apply_symm_apply, a.property] using hi
    refine ⟨⟨L.symm a.1, ha⟩, ?_⟩
    simpa only [L.apply_symm_apply] using congrArg abs (hd (L.symm a.1)).symm
namespace zX
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qj M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x3q
    (H : zX F T M) (g9 : kD.{u})
    (t : ℝ) (ht : t ∈ Ico H.reference.kQ T) (x : H.aej g9) :
    aje ((H.am8 g9).metric t) ((H.am8 g9).connection t) x =
      aje (F.metric t) (F.connection t) (H.reference.forward t ht x) := by
  let f : H.aej g9 → (F.slice t).carrier :=
    fun x => H.reference.forward t ht x
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    (H.reference.aa6 t ht).comp contMDiff_subtype_val
  apply x3p
    ((H.am8 g9).connection t) (F.connection t)
    isOpen_univ hf.contMDiffOn (hx := mem_univ x)
  intro y _ a b
  have hd := mfderiv_comp y
    ((H.reference.aa6 t ht).mdifferentiable (by simp) y)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) y)
  change mfderiv (𝓡 3) (𝓡 3) f y = _ at hd
  rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Poincare.Geometry.Manifold.ahV.a6g]
  change ((H.am8 g9).metric t).inner y a b =
    (F.metric t).inner (H.reference.forward t ht y)
      (mfderiv (𝓡 3) (𝓡 3) (H.reference.forward t ht) y a)
      (mfderiv (𝓡 3) (𝓡 3) (H.reference.forward t ht) y b)
  rw [H.reference.amg]
  exact H.dqZ g9 ht.2.ne y a b
theorem x3r
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9) :
    aje ((H.am8 g9).metric T) ((H.am8 g9).connection T) x =
      aje (H.awp g9) (H.agV g9) x :=
  congrArg (fun g : RiemannianMetric 3 (H.aej g9) =>
    aje g g.abj x) (H.fZh g9)
end zX
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aho
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
theorem x2k
    (g h : RiemannianMetric 3 M) {U : Set M} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ U, ∀ v : Qf (𝓡 3) x,
      h.cV x v ≤ C * g.cV x v) (x y : M) :
    adk h U x y ≤ ENNReal.ofReal C * adk g U x y := by
  change adk h U x y ≤ ENNReal.ofReal C * sInf _
  rw [sInf_eq_iInf, ENNReal.mul_iInf_of_ne
    (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top]
  apply le_iInf
  intro L
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top]
  apply le_iInf
  rintro ⟨γ, hγ, h0, h1, hU, rfl⟩
  have hl : adk h U x y ≤ h.pathELength γ 0 1 :=
    sInf_le ⟨γ, hγ, h0, h1, hU, rfl⟩
  exact hl.trans
    (g.dxh h γ 0 1 C hC.le
      (fun t ht => hbound (γ t) (hU ⟨t, ht, rfl⟩)))
theorem pSW
    (g h : RiemannianMetric 3 M) {U : Set M} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ U, ∀ v : Qf (𝓡 3) x,
      h.cV x v ≤ C * g.cV x v) :
    aog h U ≤ ENNReal.ofReal C * aog g U := by
  apply sSup_le
  rintro _ ⟨p, rfl⟩
  exact (x2k g h hC hbound p.1 p.2).trans
    (mul_le_mul_right (show adk g U p.1 p.2 ≤ aog g U from
      le_sSup ⟨p, rfl⟩) _)
end PoincareMT.aho
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qj M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem l5c
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qc A) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ t in 𝓝[<] T, ∀ U ⊆ A,
      aog (H.awp g9) U ≤
        ENNReal.ofReal c * aog ((H.am8 g9).metric t) U ∧
      aog ((H.am8 g9).metric t) U ≤
        ENNReal.ofReal c * aog (H.awp g9) U := by
  filter_upwards [H.izr g9 hA hc] with t ht U hU
  exact ⟨aho.pSW _ _ (zero_lt_one.trans hc)
      (fun x hx v => (ht x (hU hx) v).1),
    aho.pSW _ _ (zero_lt_one.trans hc)
      (fun x hx v => (ht x (hU hx) v).2)⟩
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aho
theorem x2c {X : Type*} [Nonempty X] (f g : X → ℝ)
    (hg : BddBelow (range g)) (ε : ℝ) (hfg : ∀ x, |f x - g x| ≤ ε) :
    |sInf (range f) - sInf (range g)| ≤ ε := by
  have hfg' (x : X) : f x ≤ g x + ε := by
    have := (abs_sub_le_iff.mp (hfg x)).1
    linarith
  have hgf' (x : X) : g x ≤ f x + ε := by
    have := (abs_sub_le_iff.mp (hfg x)).2
    linarith
  have hf : BddBelow (range f) := by
    refine ⟨sInf (range g) - ε, ?_⟩
    rintro _ ⟨x, rfl⟩
    linarith [hgf' x, csInf_le hg (mem_range_self x)]
  have afkF : sInf (range f) - ε ≤ sInf (range g) := by
    apply le_csInf (range_nonempty g)
    rintro _ ⟨x, rfl⟩
    linarith [hfg' x, csInf_le hf (mem_range_self x)]
  have afkG : sInf (range g) - ε ≤ sInf (range f) := by
    apply le_csInf (range_nonempty f)
    rintro _ ⟨x, rfl⟩
    linarith [hgf' x, csInf_le hg (mem_range_self x)]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
end PoincareMT.aho
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qj M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x2d
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qc A) (hne : A.Nonempty)
    (hpos : ∀ x ∈ A, 0 < (H.agV g9).aF x) :
    Tendsto (fun t => sSup (range (fun x : A =>
      H.reference.scalar t (x : H.aej g9) ^ (-1 / 2 : ℝ)))) (𝓝[<] T)
      (𝓝 (sSup (range (fun x : A =>
        (H.agV g9).aF x ^ (-1 / 2 : ℝ))))) := by
  let _ : Nonempty A := nonempty_subtype.mpr hne
  have afe := (H.agV g9).ayr.continuousOn.rpow_const
    (p := (-1 / 2 : ℝ)) (fun x hx => Or.inl (hpos x hx).ne')
  have hbounded : BddAbove (range (fun x : A =>
      (H.agV g9).aF x ^ (-1 / 2 : ℝ))) := by
    apply (hA.bddAbove_image afe).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨x, x.property, rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (H.pSw g9 hA hpos (-1 / 2))
      (ε / 2) (by positivity)] with t ht
  have h := aho.pSR
    (fun x : A => H.reference.scalar t (x : H.aej g9) ^ (-1 / 2 : ℝ))
    (fun x : A => (H.agV g9).aF x ^ (-1 / 2 : ℝ))
    hbounded (ε / 2) (fun x => by
      simpa only [Real.dist_eq, abs_sub_comm] using (ht x x.property).le)
  exact (by simpa only [Real.dist_eq] using h.trans_lt (by linarith))
theorem x2e
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qc A) (hne : A.Nonempty)
    (hpos : ∀ x ∈ A, 0 < (H.agV g9).aF x) :
    Tendsto (fun t => sInf (range (fun x : A =>
      H.reference.scalar t (x : H.aej g9) ^ (-1 / 2 : ℝ)))) (𝓝[<] T)
      (𝓝 (sInf (range (fun x : A =>
        (H.agV g9).aF x ^ (-1 / 2 : ℝ))))) := by
  let _ : Nonempty A := nonempty_subtype.mpr hne
  have afe := (H.agV g9).ayr.continuousOn.rpow_const
    (p := (-1 / 2 : ℝ)) (fun x hx => Or.inl (hpos x hx).ne')
  have hbounded : BddBelow (range (fun x : A =>
      (H.agV g9).aF x ^ (-1 / 2 : ℝ))) := by
    apply (hA.bddBelow_image afe).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨x, x.property, rfl⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (H.pSw g9 hA hpos (-1 / 2))
      (ε / 2) (by positivity)] with t ht
  have h := aho.x2c
    (fun x : A => H.reference.scalar t (x : H.aej g9) ^ (-1 / 2 : ℝ))
    (fun x : A => (H.agV g9).aF x ^ (-1 / 2 : ℝ))
    hbounded (ε / 2) (fun x => by
      simpa only [Real.dist_eq, abs_sub_comm] using (ht x x.property).le)
  exact (by simpa only [Real.dist_eq] using h.trans_lt (by linarith))
theorem x2f
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qc A) (hne : A.Nonempty)
    (hpos : ∀ x ∈ A, 0 < (H.agV g9).aF x) :
    0 < sSup (range (fun x : A =>
      (H.agV g9).aF x ^ (-1 / 2 : ℝ))) ∧
    0 < sInf (range (fun x : A =>
      (H.agV g9).aF x ^ (-1 / 2 : ℝ))) := by
  let _ : Nonempty A := nonempty_subtype.mpr hne
  have afe := (H.agV g9).ayr.continuousOn.rpow_const
    (p := (-1 / 2 : ℝ)) (fun x hx => Or.inl (hpos x hx).ne')
  have hbounded : BddAbove (range (fun x : A =>
      (H.agV g9).aF x ^ (-1 / 2 : ℝ))) := by
    apply (hA.bddAbove_image afe).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨x, x.property, rfl⟩
  obtain ⟨a, ha, hbound⟩ := hA.exists_forall_le' afe
    (fun x hx => Real.rpow_pos_of_pos (hpos x hx) (-1 / 2))
  obtain ⟨x, hx⟩ := hne
  constructor
  · exact (Real.rpow_pos_of_pos (hpos x hx) (-1 / 2)).trans_le
      (le_csSup hbounded ⟨⟨x, hx⟩, rfl⟩)
  · apply ha.trans_le
    apply le_csInf (range_nonempty _)
    rintro _ ⟨z, rfl⟩
    exact hbound z z.property
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qj M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x1r
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9)
    (hR : H.r₀⁻¹ ^ 2 < (H.agV g9).aF x) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t (ht : t ∈ Ico H.reference.kQ T), s < t →
        t ∉ H.chU ∧ H.r₀⁻¹ ^ 2 < H.reference.scalar t x ∧
          aRg (F := F) t (H.reference.forward t ht x)
            H.epsilon H.constant := by
  obtain ⟨a, haT, hscalar⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((H.cTE g9 x).eventually_const_lt hR)
  obtain ⟨b, x1s, hbT, l7⟩ := H.pRO
  refine ⟨max a b, x1s.trans_le (le_max_right _ _), max_lt haT hbT, ?_⟩
  intro t ht hst
  have pSF := l7 t ⟨((le_max_right a b).trans_lt hst).le, ht.2⟩
  have pSG := hscalar ⟨(le_max_left a b).trans_lt hst, ht.2⟩
  refine ⟨pSF, pSG, H.dpF t (H.reference.bwm ht)
    (Or.inr pSF) (H.reference.forward t ht x) ?_⟩
  change H.r₀⁻¹ ^ 2 ≤ (F.connection t).aF (H.reference.forward t ht x)
  rw [H.reference.aBH t ht x]
  exact pSG.le
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qj M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
def cnV {t : ℝ} (ht : t ∈ Ico H.reference.kQ T) :
    H.aej g9 → (F.slice t).carrier := H.reference.forward t ht ∘ Subtype.val
def pTE {t : ℝ} (ht : t ∈ Ico H.reference.kQ T)
    (N : zS F t H.epsilon) (x₀ : H.aej g9) :
    abI F (H.gJm g9) t (N.scale⁻¹ ^ 2)
      (Ioc (-1) 0) (H.cnV g9 ht ⁻¹' N.carrier) := by
  let f := H.cnV g9 ht
  let g := aho.chX (H.aej g9) x₀ ∘ H.reference.inverse t ht
  have hf : Topology.IsEmbedding f := (H.reference.az5 t ht).isEmbedding.comp
    (H.aej g9).isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  have hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    (H.reference.aa6 t ht).comp contMDiff_subtype_val
  have hgs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g (range f) := by
    apply aho.fZl _ x₀
      (H.reference.yF t ht).contMDiffOn
    rintro y ⟨x, rfl⟩
    change H.reference.inverse t ht (H.reference.forward t ht x) ∈ H.aej g9
    rw [H.reference.tA]
    exact x.property
  have hleft : Function.LeftInverse g f := by
    intro x
    change aho.chX (H.aej g9) x₀
      (H.reference.inverse t ht (H.reference.forward t ht x)) = x
    rw [H.reference.tA, aho.gJj]
  exact N.alC.x5r (C' := H.gJm g9) f g hf hfs hgs hleft
def gJn (hΩ : H.reference.anV.Nonempty)
    {t : ℝ} (ht : t ∈ Ico H.reference.kQ T)
    (N : zS F t H.epsilon) (x₀ : H.aej g9) :
    abI (H.bA6 g9 hΩ).extended (H.gJm g9)
      t (N.scale⁻¹ ^ 2) (Ioc (-1) 0) (H.cnV g9 ht ⁻¹' N.carrier) :=
  (H.bA6 g9 hΩ).c2r (H.pTE g9 ht N x₀) ⟨x₀⟩
theorem pTF (hΩ : H.reference.anV.Nonempty)
    {t : ℝ} (ht : t ∈ Ico H.reference.kQ T)
    (N : zS F t H.epsilon) (x₀ : H.aej g9)
    (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) (x : H.aej g9) :
    (H.gJn g9 hΩ ht N x₀).aaF s hs x =
      H.bQd g9 (N.alC.aaF s hs (H.reference.forward t ht x)) := by
  exact (H.bA6 g9 hΩ).l4r
    (H.pTE g9 ht N x₀) ⟨x₀⟩ s hs x
theorem pTG
    (hΩ : H.reference.anV.Nonempty) {t : ℝ}
    (ht : t ∈ Ico H.reference.kQ T) (N : zS F t H.epsilon)
    (x₀ : H.aej g9) {τ : ℝ}
    (hτ : τ ∈ Ioo H.reference.kQ T)
    (aAA : (τ - t) * (N.scale⁻¹ ^ 2) ∈ Ioc (-1 : ℝ) 0)
    (x : H.aej g9) (hx : H.reference.forward t ht x ∈ N.carrier) :
    (H.gJn g9 hΩ ht N x₀).cTF τ aAA x =
      (H.cnX g9 hΩ).forward τ ⟨hτ.1, hτ.2.le⟩ x := by
  let q := N.scale⁻¹ ^ 2
  have hk6 (v w : ℝ) (hv : v ∈ Ico H.reference.kQ T)
      (hw : w ∈ Ico H.reference.kQ T) (hvw : v = w) :
      (⟨v, H.reference.forward v hv x⟩ : F.point) = ⟨w, H.reference.forward w hw x⟩ := by
    subst w
    rfl
  have hz : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by norm_num
  have hrz : t + 0 / q ∈ Ico H.reference.kQ T := by simpa using ht
  have hstart : H.reference.forward (t + 0 / q) hrz x =
      N.alC.forward 0 hz (H.reference.forward t ht x) := by
    have h := N.bWY hz _ hx
    have heq : (⟨t + 0 / q, H.reference.forward (t + 0 / q) hrz x⟩ : F.point) =
        ⟨t, H.reference.forward t ht x⟩ := hk6 _ t hrz ht (by simp)
    exact eq_of_heq (Sigma.mk.inj_iff.mp (heq.trans h.symm)).2
  have lB : t + ((τ - t) * q) / q = τ := N.alC.eVY τ
  have hrt : t + ((τ - t) * q) / q ∈ Ico H.reference.kQ T := lB.symm ▸ ⟨hτ.1.le, hτ.2⟩
  have bMD := H.reference.pTH N.alC ordConnected_Ioc
    (H.reference.forward t ht x) hx (x : M) hz hrz hstart aAA hrt
  have aFd : N.alC.aaF ((τ - t) * q) aAA (H.reference.forward t ht x) =
      (⟨τ, H.reference.forward τ ⟨hτ.1.le, hτ.2⟩ x⟩ : F.point) := by
    exact (congrArg (Sigma.mk (t + ((τ - t) * q) / q)) bMD.symm).trans
      (hk6 _ τ hrt ⟨hτ.1.le, hτ.2⟩ lB)
  have b0Y : (⟨τ, (H.gJn g9 hΩ ht N x₀).cTF τ aAA x⟩ :
        H.bQe g9) = ⟨τ, (H.cnX g9 hΩ).forward τ ⟨hτ.1, hτ.2.le⟩ x⟩ := by
    rw [(H.gJn g9 hΩ ht N x₀).jWQ,
      H.pTF g9 hΩ ht N x₀, aFd,
      H.gJo g9 hτ.2.ne, H.pTI g9 hΩ τ _ hτ.2]
  exact eq_of_heq (Sigma.mk.inj_iff.mp b0Y).2
end PoincareMT.zX
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qj M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem l46
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qc A) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ r ∈ Ico s T, ∀ x ∈ A, ∀ v : Qf (𝓡 3) x,
        ((H.am8 g9).metric t).inner x v v ≤
          4 * ((H.am8 g9).metric r).inner x v v := by
  obtain ⟨s, K, bcL, hsT, hK, d7⟩ :=
    H.pSt g9 hA
  have hexp : Tendsto (fun t : ℝ => Real.exp (6 * K * (T - t))) (𝓝[<] T) (𝓝 1) := by
    have hd : Tendsto (fun t : ℝ => T - t) (𝓝[<] T) (𝓝 (T - T)) :=
      tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa only [Function.comp_def, sub_self, mul_zero, Real.exp_zero] using
      (Real.continuous_exp.tendsto (6 * K * (T - T))).comp (hd.const_mul (6 * K))
  obtain ⟨a, haT, cQ⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hexp.eventually_lt_const (show (1 : ℝ) < 2 by norm_num))
  obtain ⟨b, hb, hbT⟩ := exists_between (max_lt hsT haT)
  have hbs : s < b := (le_max_left _ _).trans_lt hb
  have hba : a < b := (le_max_right _ _).trans_lt hb
  refine ⟨b, bcL.trans hbs, hbT, ?_⟩
  intro t ht r hr x hx v
  have ht' : t ∈ Ico s T := ⟨hbs.le.trans ht.1, ht.2⟩
  have hr' : r ∈ Ico s T := ⟨hbs.le.trans hr.1, hr.2⟩
  have hEt : Real.exp (6 * K * (T - t)) ≤ 2 :=
    le_of_lt (cQ ⟨hba.trans_le ht.1, ht.2⟩)
  have hEr : Real.exp (6 * K * (T - r)) ≤ 2 :=
    le_of_lt (cQ ⟨hba.trans_le hr.1, hr.2⟩)
  have hn (g : RiemannianMetric 3 (H.aej g9)) : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have hl := (d7 t ht' x hx v).2.trans
    (mul_le_mul_of_nonneg_right hEt (hn (H.awp g9)))
  have hu := (d7 r hr' x hx v).1.trans
    (mul_le_mul_of_nonneg_right hEr (hn ((H.am8 g9).metric r)))
  linarith
end PoincareMT.zX
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.amn
open aho.byV
variable {M : Type*} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon : ℝ}
theorem x1w (N : amn g epsilon) :
    ⌊(2 * epsilon)⁻¹⌋₊ ≤ ⌊epsilon⁻¹⌋₊ :=
  Nat.floor_mono ((inv_le_inv₀ (mul_pos (by norm_num) N.epsilon_pos) N.epsilon_pos).2
    (by linarith [N.epsilon_pos]))
def pSK (N : amn g epsilon) (h : RiemannianMetric 3 M)
    (yJ : ∀ x : N.model.carrier,
      (∑ j ∈ Finset.range (⌊(2 * epsilon)⁻¹⌋₊ + 1),
        (N.afY.acp (N.aCP.aaC (k := 2)
          (fun y v => (N.c27 h).inner y (v 0) (v 1) -
            N.aOH.inner y (v 0) (v 1)) j) x) ^ 2) ≤ epsilon ^ 2 / 2) :
    amn h (2 * epsilon) where
  epsilon_pos := mul_pos (by norm_num) N.epsilon_pos
  basepoint := N.basepoint
  carrier := N.carrier
  arX := N.arX
  compact := N.compact
  model := N.model
  bSX := N.bSX
  ctt := N.ctt
  afY := N.afY
  aCP := N.aCP
  bPl := N.bPl
  forward := N.forward
  inverse := N.inverse
  bPm := N.bPm
  az5 := N.az5
  aa6 := N.aa6
  yF := N.yF
  tA := N.tA
  z7 := N.z7
  scale := N.scale
  iO := N.iO
  aj0 := by
    obtain ⟨b, hb, hbound⟩ := N.aj0
    refine ⟨2 * b + epsilon ^ 2, by nlinarith [sq_pos_of_pos N.epsilon_pos], ?_⟩
    intro x
    let S : r6 3 N.model.carrier 2 := fun y v =>
      N.aOH.inner y (v 0) (v 1) - N.afY.inner y (v 0) (v 1)
    let Q : r6 3 N.model.carrier 2 := fun y v =>
      (N.c27 h).inner y (v 0) (v 1) - N.aOH.inner y (v 0) (v 1)
    have hS : vX S :=
      (Poincare.bY.ad8.bES N.aOH).sub
        (Poincare.bY.ad8.bES N.afY)
    have hQ : vX Q :=
      (Poincare.bY.ad8.bES (N.c27 h)).sub
        (Poincare.bY.ad8.bES N.aOH)
    have hold : (∑ j ∈ Finset.range (⌊(2 * epsilon)⁻¹⌋₊ + 1),
        (N.afY.acp (N.aCP.aaC S j) x) ^ 2) ≤ b := by
      apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right N.x1w 1))
        (fun _ _ _ => sq_nonneg _))
      exact hbound x
    have hadd := x1x N.aCP hS hQ
      ⌊(2 * epsilon)⁻¹⌋₊ x
    have heq : (fun y v => S y v + Q y v) =
        (fun y v => N.scale * bax h N.forward y v -
          N.afY.inner y (v 0) (v 1)) := by
      funext y v
      change (N.aOH.inner y (v 0) (v 1) - N.afY.inner y (v 0) (v 1)) +
        (N.scale * bax h N.forward y v -
          N.aOH.inner y (v 0) (v 1)) = _
      ring
    rw [heq] at hadd
    exact hadd.trans (by nlinarith [yJ x])
@[simp] theorem afkD (N : amn g epsilon)
    (h : RiemannianMetric 3 M) (yJ) : (N.pSK h yJ).carrier = N.carrier := rfl
end PoincareMT.amn
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aRs
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T}
theorem gIT (K : aRs E)
    (jG : ∃ L : ℝ, ∀ x, L ≤ (E.extended.connection T).aF x)
    (kZ : ∀ C : Set ℝ, Qc C →
      Qc ((E.extended.connection T).aF ⁻¹' C)) (B : ℝ) :
    Qc {x : K.component | (E.extended.connection T).aF x ≤ B} := by
  obtain ⟨L, hL⟩ := jG
  have hclosed : IsClosed K.component := by
    rw [K.arX]
    exact isClosed_connectedComponent
  have heq : {x : K.component | (E.extended.connection T).aF x ≤ B} =
      Subtype.val ⁻¹' ((E.extended.connection T).aF ⁻¹' Icc L B) := by
    ext x
    exact ⟨fun hx => ⟨hL x, hx⟩, fun hx => hx.2⟩
  rw [heq]
  exact hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (kZ (Icc L B) isCompact_Icc)
end PoincareMT.aRs
namespace PoincareMT.av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E}
theorem pR1 (e : av6 K) (n : ℕ) :
    e.tail n ⊆ (e.exhaustion n)ᶜ := by
  obtain ⟨x, _, hx⟩ := e.gIO n
  rw [hx]
  exact connectedComponentIn_subset _ x
theorem izd (e : av6 K)
    (jG : ∃ L : ℝ, ∀ x, L ≤ (E.extended.connection T).aF x)
    (kZ : ∀ C : Set ℝ, Qc C →
      Qc ((E.extended.connection T).aF ⁻¹' C)) (B : ℝ) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∀ x ∈ e.tail m,
      B < (E.extended.connection T).aF x := by
  obtain ⟨n, hn⟩ := e.exhaustion.exists_superset_of_isCompact
    (K.gIT jG kZ B)
  refine ⟨n, fun m hnm x hx => ?_⟩
  apply lt_of_not_ge
  intro hscalar
  exact e.pR1 m hx
    (e.exhaustion.subset hnm (hn hscalar))
end PoincareMT.av6
namespace PoincareMT.zX
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.aho
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qd ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qj M] [Qk M] [T3Space M] [SecondCountableTopology M]
theorem pSx (g h : RiemannianMetric n M)
    {V S : Set M} (hV : IsOpen V) (hS : MeasurableSet S) (hSV : S ⊆ V)
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x ∈ V, ∀ v : Qf (𝓡 n) x,
      h.cV x v ≤ c * g.cV x v) :
    m7 h S ≤ ENNReal.ofReal c ^ n * m7 g S := by
  have hb : ∀ x ∈ V, ∀ v : Qf (𝓡 n) x,
      h.cV ((OpenPartialHomeomorph.refl M) x)
        (mfderiv (𝓡 n) (𝓡 n) (OpenPartialHomeomorph.refl M) x v) ≤
          c * g.cV x v := by
    intro x hx v
    change h.cV x (mfderiv (𝓡 n) (𝓡 n) id x v) ≤ _
    rw [mfderiv_id]
    exact hbound x hx v
  have hvol := g.ckW h (OpenPartialHomeomorph.refl M)
      hV (subset_univ V) contMDiff_id.contMDiffOn hc hb hS hSV
  change h.e6 (id '' S) ≤ ENNReal.ofReal c ^ n * g.e6 S at hvol
  simpa only [image_id, Generalized.asS.auP]
    using hvol
end PoincareMT.aho
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qj M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pSy
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qc A) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ t in 𝓝[<] T, ∀ S : Set (H.aej g9), MeasurableSet S → S ⊆ A →
      m7 (H.awp g9) S ≤
        ENNReal.ofReal c ^ 3 * m7 ((H.am8 g9).metric t) S ∧
      m7 ((H.am8 g9).metric t) S ≤
        ENNReal.ofReal c ^ 3 * m7 (H.awp g9) S := by
  let _ : LocallyCompactSpace (H.aej g9) :=
    ChartedSpace.locallyCompactSpace (Qd ℝ (Fin 3)) _
  obtain ⟨B, hB, hAB⟩ := exists_compact_superset hA
  filter_upwards [H.izr g9 hB hc] with t ht S hS hSA
  have hcpos := zero_lt_one.trans hc
  exact ⟨aho.pSx
      ((H.am8 g9).metric t) (H.awp g9)
      isOpen_interior hS (hSA.trans hAB) hcpos
      (fun x hx v => (ht x (interior_subset hx) v).1),
    aho.pSx
      (H.awp g9) ((H.am8 g9).metric t)
      isOpen_interior hS (hSA.trans hAB) hcpos
      (fun x hx v => (ht x (interior_subset hx) v).2)⟩
theorem pSz
    (H : zX F T M) (g9 : kD.{u})
    {t : ℝ} (ht : t ∈ Ico H.reference.kQ T)
    {S : Set (H.aej g9)} (hS : MeasurableSet S) :
    m7 (F.metric t)
        ((fun x : H.aej g9 => H.reference.forward t ht x) '' S) =
      m7 ((H.am8 g9).metric t) S := by
  let f : H.aej g9 → (F.slice t).carrier :=
    fun x => H.reference.forward t ht x
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    (H.reference.aa6 t ht).comp contMDiff_subtype_val
  have hinj : Function.Injective f :=
    (H.reference.tA t ht).injective.comp Subtype.val_injective
  have hinner (x : H.aej g9) (v w : Qf (𝓡 3) x) :
      ((H.am8 g9).metric t).inner x v w =
        (F.metric t).inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
          (mfderiv (𝓡 3) (𝓡 3) f x w) := by
    have hd := mfderiv_comp x
      ((H.reference.aa6 t ht).mdifferentiable (by simp) (x : M))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x)
    change mfderiv (𝓡 3) (𝓡 3) f x = _ at hd
    rw [hd]
    simp only [ContinuousLinearMap.comp_apply,
      Poincare.Geometry.Manifold.ahV.a6g,
      ContinuousLinearMap.id_apply]
    change (H.cTD g9 t).inner x v w = _
    rw [H.dqZ g9 ht.2.ne]
    exact (H.reference.amg t ht x v w).symm
  simpa only [Generalized.asS.auP] using
    ((H.am8 g9).metric t).kVj
      (F.metric t) hf hinner isOpen_univ hinj.injOn hS (subset_univ S)
end PoincareMT.zX
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qj M] [Qk M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x7j
    (H : zX F T M) (g9 : kD.{u})
    (hΩ : H.reference.anV.Nonempty)
    (t : ℝ) (_ht : t ∈ Ioc H.reference.kQ T)
    (x : ((H.bA6 g9 hΩ).extended.slice T).carrier) :
    ∃ b, ∃ y : ((H.bA6 g9 hΩ).extended.box b).carrier.carrier,
      ∃ δ : ℝ, 0 < δ ∧
        ∀ s hs, |s - t| < δ →
          ∃ hb : s ∈ ((H.bA6 g9 hΩ).extended.box b).interval,
            H.fol g9 (⟨s, hs⟩, x) =
              (⟨s, ((H.bA6 g9 hΩ).extended.box b).forward s hb y⟩ :
                (H.bA6 g9 hΩ).extended.point) := by
  refine ⟨.inr PUnit.unit, H.aQH g9 x, 1, by norm_num, ?_⟩
  intro s hs _
  exact ⟨hs, (H.jWW g9 hΩ
    (⟨s, hs⟩, H.aQH g9 x)).symm⟩
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.i5A
    {M : Type u} [Qb M]
    [Qg (Qd ℝ (Fin 3)) M]
    [Qh (𝓡 3) ∞ M] [Qj M] [Qk M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : nJ g) :
    ∃ R : d9 g,
      (R = C.tZ ∨ R = C.tZ.reverse) ∧
      R.epsilon = C.epsilon ∧ R.carrier = C.tZ.carrier ∧
      R.lK = C.aa4 ∧
      R.carrier ∩ C.core = R.region (-C.epsilon⁻¹) 0 ∧
      R.carrier ∩ C.j9.carrier = R.region 0 C.epsilon⁻¹ := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Qm aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let B := C.tZ
  let N := C.j9
  let L := C.epsilon⁻¹
  let Bm := B.region (-L) 0
  let Bp := B.region 0 L
  have hL : 0 < L := inv_pos.mpr C.epsilon_pos
  have hB : B.epsilon = C.epsilon := C.aA0
  have aB9 : IsClosed C.vQ := C.aCB.isClosed
  have hSK : C.aa4 ⊆ C.vQ := by
    rw [← C.aFw]
    exact aB9.frontier_subset
  have hKN : Disjoint C.vQ N.carrier := by
    apply disjoint_left.mpr
    intro x hx hxN
    rw [C.al8] at hx
    exact hx.2 hxN
  have cg1 : C.core ⊆ C.vQ := by
    rw [C.ar6]
    exact interior_subset
  have exj : IsOpen C.core := by
    rw [C.ar6]
    exact isOpen_interior
  have cIz : Disjoint C.core N.carrier := hKN.mono_left cg1
  have hSN : Disjoint C.aa4 N.carrier := hKN.mono_left hSK
  have frB : Disjoint C.aa4 C.core := by
    apply disjoint_left.mpr
    intro x hxS hxc
    have hxi : x ∈ interior C.vQ := by
      rwa [C.ar6] at hxc
    rw [← C.aFw] at hxS
    exact hxS.2 hxi
  have hconnected (D : d9 g) {a b : ℝ}
      (ha : -D.epsilon⁻¹ ≤ a) (hb : b ≤ D.epsilon⁻¹) (hab : a < b) :
      IsConnected (D.region a b) := by
    have heq : D.region a b = D.cO '' (univ ×ˢ Ioo a b) := by
      apply Subset.antisymm
      · intro x hx
        exact ⟨D.dD x, ⟨mem_univ _, hx.2⟩,
          D.an7 hx.1⟩
      · rintro x ⟨z, hz, rfl⟩
        have hzs : z.2 ∈ Ioo (-D.epsilon⁻¹) D.epsilon⁻¹ :=
          ⟨ha.trans_lt hz.2.1, hz.2.2.trans_le hb⟩
        refine ⟨D.acj ⟨mem_univ _, hzs⟩, ?_⟩
        rw [D.aon z hzs]
        exact hz.2
    rw [heq]
    apply (isConnected_univ.prod (isConnected_Ioo hab)).image
    exact D.acz.continuousOn.mono
      (fun _ hz => ⟨mem_univ _, ha.trans_lt hz.2.1, hz.2.2.trans_le hb⟩)
  have hBm : IsConnected Bm := by
    apply hconnected B ?_ ?_ (neg_lt_zero.mpr hL)
    · simpa only [hB] using (le_rfl : -L ≤ -L)
    · simpa only [hB] using hL.le
  have hBp : IsConnected Bp := by
    apply hconnected B ?_ ?_ hL
    · simpa only [hB] using (neg_nonpos.mpr hL.le : -L ≤ 0)
    · simpa only [hB] using (le_rfl : L ≤ L)
  have nn9 : Disjoint Bm C.aa4 := by
    rw [C.ar5]
    exact (B.ca3 (-L) 0 (Or.inl le_rfl)).symm
  have noa : Disjoint Bp C.aa4 := by
    rw [C.ar5]
    exact (B.ca3 0 L (Or.inr le_rfl)).symm
  have dfV : B.carrier ⊆ Bm ∪ C.aa4 ∪ Bp := by
    simpa only [Bm, Bp, L, hB, C.ar5] using
      B.c01
  have kH {T : Set M} (hT : IsPreconnected T) (hTB : T ⊆ B.carrier)
      (hTS : Disjoint T C.aa4) : T ⊆ C.core ∨ T ⊆ N.carrier := by
    apply hT.subset_or_subset exj N.rO cIz
    intro x hx
    by_cases hxN : x ∈ N.carrier
    · exact Or.inr hxN
    · have hxK : x ∈ C.vQ := by
        rw [C.al8]
        exact ⟨C.aEz (hTB hx), hxN⟩
      apply Or.inl
      rw [C.ar6]
      by_contra hxi
      apply disjoint_left.mp hTS hx
      rw [← C.aFw]
      exact ⟨subset_closure hxK, hxi⟩
  have hpS : B.center ∈ C.aa4 := by
    rw [C.ar5]
    exact B.aay
  have hpB : B.center ∈ B.carrier :=
    B.abQ B.aay
  have nob : (B.carrier ∩ C.core).Nonempty := by
    have hp : B.center ∈ closure C.core := by
      rw [C.g0T]
      exact hSK hpS
    exact mem_closure_iff.mp hp B.carrier B.rO hpB
  have ac9E : (B.carrier ∩ N.carrier).Nonempty := by
    obtain ⟨x, hxB, hxR⟩ := mem_closure_iff.mp
      (C.aUy hpS) B.carrier B.rO hpB
    exact ⟨x, hxB, hxR.1⟩
  have dmx : (Bm ⊆ C.core ∧ Bp ⊆ N.carrier) ∨
      (Bm ⊆ N.carrier ∧ Bp ⊆ C.core) := by
    rcases kH hBm.isPreconnected (fun _ hx => hx.1) nn9 with hm | hm <;>
      rcases kH hBp.isPreconnected (fun _ hx => hx.1) noa with hp | hp
    · obtain ⟨x, hxB, hxN⟩ := ac9E
      rcases dfV hxB with (hxm | hxS) | hxp
      · exact False.elim (disjoint_left.mp cIz (hm hxm) hxN)
      · exact False.elim (disjoint_left.mp hSN hxS hxN)
      · exact False.elim (disjoint_left.mp cIz (hp hxp) hxN)
    · exact Or.inl ⟨hm, hp⟩
    · exact Or.inr ⟨hm, hp⟩
    · obtain ⟨x, hxB, hxc⟩ := nob
      rcases dfV hxB with (hxm | hxS) | hxp
      · exact False.elim (disjoint_left.mp cIz hxc (hm hxm))
      · exact False.elim (disjoint_left.mp frB hxS hxc)
      · exact False.elim (disjoint_left.mp cIz hxc (hp hxp))
  obtain ⟨R, hR, ekH, gfZ, ddB, hneg, hpos⟩ :
      ∃ R : d9 g,
        (R = B ∨ R = B.reverse) ∧ R.epsilon = C.epsilon ∧
        R.carrier = B.carrier ∧ R.lK = C.aa4 ∧
        R.region (-L) 0 ⊆ C.core ∧ R.region 0 L ⊆ N.carrier := by
    rcases dmx with ⟨hm, hp⟩ | ⟨hm, hp⟩
    · exact ⟨B, Or.inl rfl, hB, rfl, C.ar5.symm, hm, hp⟩
    · refine ⟨B.reverse, Or.inr rfl, hB, rfl,
        C.ar5.symm, ?_, ?_⟩
      · simpa only [d9.bFP, neg_zero, neg_neg] using
          (hp : B.region 0 L ⊆ C.core)
      · simpa only [d9.bFP, neg_zero] using
          (hm : B.region (-L) 0 ⊆ N.carrier)
  have fug : R.carrier ⊆
      R.region (-L) 0 ∪ C.aa4 ∪ R.region 0 L := by
    simpa only [ekH, ddB] using
      R.c01
  refine ⟨R, hR, ekH, gfZ, ddB, ?_, ?_⟩
  · apply Subset.antisymm
    · intro x hx
      rcases fug hx.1 with (hxm | hxS) | hxp
      · exact hxm
      · exact False.elim (disjoint_left.mp frB hxS hx.2)
      · exact False.elim (disjoint_left.mp cIz hx.2 (hpos hxp))
    · intro x hx
      exact ⟨hx.1, hneg hx⟩
  · apply Subset.antisymm
    · intro x hx
      rcases fug hx.1 with (hxm | hxS) | hxp
      · exact False.elim (disjoint_left.mp cIz (hneg hxm) hx.2)
      · exact False.elim (disjoint_left.mp hSN hxS hx.2)
      · exact hxp
    · intro x hx
      exact ⟨hx.1, hpos hx⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qg (Qd ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qj M] [Qk M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem nJ.i5t
    (C : nJ g) {t : ℝ}
    (ht : t ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹) :
    C.aa4 ⊆ closure (C.j9.region (-C.epsilon⁻¹) t) := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  have hK : IsClosed C.vQ := C.aCB.isClosed
  have hSK : C.aa4 ⊆ C.vQ := by
    rw [← C.aFw]
    exact hK.frontier_subset
  have kO : Disjoint C.aa4 C.j9.carrier := by
    apply disjoint_left.mpr
    intro x hx hxN
    have hxK := hSK hx
    rw [C.al8] at hxK
    exact hxK.2 hxN
  by_cases j8 : -C.epsilon⁻¹ / 2 ≤ t
  · apply C.aUy.trans (closure_mono ?_)
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans_le j8⟩
  · let D := C.j9.cO '' (univ ×ˢ Icc t (-C.epsilon⁻¹ / 2))
    have j4 : -C.epsilon⁻¹ / 2 < C.j9.epsilon⁻¹ := by
      rw [C.afa]
      have hpos := inv_pos.mpr C.epsilon_pos
      linarith
    have jG : -C.j9.epsilon⁻¹ < t := by
      rw [C.afa]
      exact ht.1
    have hD : Qc D := C.j9.aOz jG j4
    have hDN : D ⊆ C.j9.carrier := by
      rintro x ⟨z, hz, rfl⟩
      exact C.j9.acj
        ⟨mem_univ _, jG.trans_le hz.2.1, hz.2.2.trans_lt j4⟩
    have hcover : C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2) ⊆
        C.j9.region (-C.epsilon⁻¹) t ∪ D := by
      intro x hx
      by_cases hxt : (C.j9.dD x).2 < t
      · exact Or.inl ⟨hx.1, hx.2.1, hxt⟩
      · exact Or.inr ⟨C.j9.dD x,
          ⟨mem_univ _, le_of_not_gt hxt, hx.2.2.le⟩,
          C.j9.an7 hx.1⟩
    intro x hx
    have hcl := closure_mono hcover (C.aUy hx)
    rw [closure_union, hD.isClosed.closure_eq] at hcl
    exact hcl.resolve_right (fun hxD => disjoint_left.mp kO hx (hDN hxD))
theorem nJ.cFu
    (C : nJ g) {t : ℝ}
    (ht : t ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹) :
    Qc (C.carrier \ C.j9.region t C.epsilon⁻¹) := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qd ℝ (Fin 3)) M
  let : Qm aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let N := C.j9
  let L := C.epsilon⁻¹
  change t ∈ Ioo (-L) L at ht
  have hN : N.epsilon = C.epsilon := C.afa
  have aB9 : IsClosed C.vQ := C.aCB.isClosed
  have hKsub : C.vQ ⊆ C.carrier := by
    rw [C.al8]
    exact sdiff_subset
  have hSK : C.aa4 ⊆ C.vQ := by
    rw [← C.aFw]
    exact aB9.frontier_subset
  obtain ⟨V, hV, hKV, hVU⟩ :=
    exists_compact_between C.aCB C.rO hKsub
  have hVc : IsClosed V := hV.isClosed
  have cW : Qc (frontier V) :=
    hV.of_isClosed_subset isClosed_frontier hVc.frontier_subset
  have aXc : frontier V ⊆ N.carrier := by
    intro x hx
    by_contra hxN
    have hxK : x ∈ C.vQ := by
      rw [C.al8]
      exact ⟨hVU (hVc.frontier_subset hx), hxN⟩
    exact hx.2 (hKV hxK)
  obtain ⟨d, hd, hdh⟩ := cW.exists_forall_le'
    (N.afX.continuousOn.snd.mono aXc)
    (a := -L) (fun x hx => by
      have hh := (N.aa3 x (aXc hx)).2.1
      simpa only [hN] using hh)
  obtain ⟨a, ha, rP1⟩ := exists_between (lt_min ht.1 hd)
  have hat : a < t := rP1.trans_le (min_le_left _ _)
  have had : a < d := rP1.trans_le (min_le_right _ _)
  have haL : a < L := hat.trans ht.2
  have adaj : N.region (-L) a = N.cO '' (univ ×ˢ Ioo (-L) a) := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨N.dD x, ⟨mem_univ _, hx.2⟩, N.an7 hx.1⟩
    · rintro x ⟨z, hz, rfl⟩
      have hzs : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
        rw [hN]
        exact ⟨hz.2.1, hz.2.2.trans haL⟩
      refine ⟨N.acj ⟨mem_univ _, hzs⟩, ?_⟩
      rw [N.aon z hzs]
      exact hz.2
  have hTa : IsConnected (N.region (-L) a) := by
    rw [adaj]
    apply (isConnected_univ.prod (isConnected_Ioo ha)).image
    apply N.acz.continuousOn.mono
    intro z hz
    rw [hN]
    exact ⟨mem_univ _, hz.2.1, hz.2.2.trans haL⟩
  have kO : Disjoint (N.region (-L) a) (frontier V) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge (hdh x hy)) (hx.2.2.trans had)
  have hcover : N.region (-L) a ⊆ interior V ∪ Vᶜ := by
    intro x hx
    by_cases hxi : x ∈ interior V
    · exact Or.inl hxi
    · exact Or.inr fun hxV => disjoint_left.mp kO hx ⟨subset_closure hxV, hxi⟩
  have nZ : (N.region (-L) a ∩ interior V).Nonempty := by
    have hxS : C.tZ.center ∈ C.aa4 := by
      rw [C.ar5]
      exact C.tZ.aay
    have an3 := C.i5t ⟨ha, haL⟩ hxS
    obtain ⟨y, hyV, hyT⟩ := mem_closure_iff.mp an3
      (interior V) isOpen_interior (hKV (hSK hxS))
    exact ⟨y, hyT, hyV⟩
  have bt2 : N.region (-L) a ⊆ interior V := by
    rcases hTa.isPreconnected.subset_or_subset isOpen_interior hVc.isOpen_compl
        (disjoint_left.mpr (fun _ hx hy => hy (interior_subset hx))) hcover with h | h
    · exact h
    · obtain ⟨x, hxT, hxV⟩ := nZ
      exact False.elim ((h hxT) (interior_subset hxV))
  let D := N.cO '' (univ ×ˢ Icc a t)
  have hD : Qc D := N.aOz
    (by simpa only [hN] using ha) (by simpa only [hN] using ht.2)
  have hDN : D ⊆ N.carrier := by
    rintro x ⟨z, hz, rfl⟩
    apply N.acj
    rw [d9.acG, hN]
    exact ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt ht.2⟩
  have heq : C.carrier \ N.region t L = (V ∪ D) \ N.region t L := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨?_, hx.2⟩
      by_cases hxN : x ∈ N.carrier
      · have hxL : (N.dD x).2 < L := by
          simpa only [hN] using (N.aa3 x hxN).2.2
        have hxt : (N.dD x).2 ≤ t :=
          le_of_not_gt fun h => hx.2 ⟨hxN, h, hxL⟩
        by_cases hxa : (N.dD x).2 < a
        · apply Or.inl
          apply interior_subset (bt2 ?_)
          refine ⟨hxN, ?_, hxa⟩
          simpa only [hN] using (N.aa3 x hxN).2.1
        · exact Or.inr ⟨N.dD x,
            ⟨mem_univ _, le_of_not_gt hxa, hxt⟩, N.an7 hxN⟩
      · apply Or.inl
        apply interior_subset (hKV ?_)
        rw [C.al8]
        exact ⟨hx.1, hxN⟩
    · intro x hx
      exact ⟨hx.1.elim (fun hxV => hVU hxV)
        (fun hxD => C.aoh (hDN hxD)), hx.2⟩
  change IsCompact (C.carrier \ N.region t L)
  rw [heq]
  exact (hV.union hD).diff (N.a5F t L)
theorem nJ.bNQ
    (C : nJ g) {t : ℝ}
    (ht : t ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹) :
    let L := C.epsilon⁻¹
    let Kt := C.carrier \ C.j9.region t L
    let Ut := C.vQ ∪ C.j9.region (-L) t
    let St := C.j9.cO '' (univ ×ˢ ({t} : Set ℝ))
    Kt ⊆ C.carrier ∧ IsOpen Ut ∧ closure Ut = Kt ∧ interior Kt = Ut ∧
      frontier Ut = St ∧ frontier Kt = St ∧
      frontier C.carrier ⊆ closure (C.j9.region t L) := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let N := C.j9
  let B := C.tZ
  let L := C.epsilon⁻¹
  let Kt := C.carrier \ N.region t L
  let Ut := C.vQ ∪ N.region (-L) t
  let St := N.cO '' (univ ×ˢ ({t} : Set ℝ))
  change Kt ⊆ C.carrier ∧ IsOpen Ut ∧ closure Ut = Kt ∧ interior Kt = Ut ∧
    frontier Ut = St ∧ frontier Kt = St ∧ frontier C.carrier ⊆ closure (N.region t L)
  change t ∈ Ioo (-L) L at ht
  have hL : 0 < L := inv_pos.mpr C.epsilon_pos
  have hN : N.epsilon = C.epsilon := C.afa
  have hB : B.epsilon = C.epsilon := C.aA0
  have htN : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    simpa only [hN] using ht
  have aB9 : IsClosed C.vQ := C.aCB.isClosed
  have noo : IsClosed Kt := (C.cFu ht).isClosed
  have hKsub : C.vQ ⊆ C.carrier := by
    rw [C.al8]
    exact sdiff_subset
  have hSK : C.aa4 ⊆ C.vQ := by
    rw [← C.aFw]
    exact aB9.frontier_subset
  have hKN : Disjoint C.vQ N.carrier := by
    apply disjoint_left.mpr
    intro x hx hxN
    rw [C.al8] at hx
    exact hx.2 hxN
  have cg1 : C.core ⊆ C.vQ := by
    rw [C.ar6]
    exact interior_subset
  have exj : IsOpen C.core := by
    rw [C.ar6]
    exact isOpen_interior
  have cIz : Disjoint C.core N.carrier := hKN.mono_left cg1
  have hSt (x : M) : x ∈ St ↔ x ∈ N.carrier ∧ (N.dD x).2 = t := by
    constructor
    · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
      have hs' : s = t := hs
      subst s
      refine ⟨N.acj ⟨mem_univ _, htN⟩, ?_⟩
      rw [N.aon (q, t) htN]
    · rintro ⟨hxN, hxt⟩
      exact ⟨N.dD x, ⟨mem_univ _, hxt⟩, N.an7 hxN⟩
  have adak : IsClosed St := by
    have hc : IsCompact St := by
      simpa only [St, Icc_self] using N.aOz htN.1 htN.2
    exact hc.isClosed
  have hSSt : Disjoint C.aa4 St := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp hKN (hSK hx) ((hSt x).mp hy).1
  have hconnected (D : d9 g) {a b : ℝ}
      (ha : -D.epsilon⁻¹ ≤ a) (hb : b ≤ D.epsilon⁻¹) (hab : a < b) :
      IsConnected (D.region a b) := by
    have heq : D.region a b = D.cO '' (univ ×ˢ Ioo a b) := by
      apply Subset.antisymm
      · intro x hx
        exact ⟨D.dD x, ⟨mem_univ _, hx.2⟩, D.an7 hx.1⟩
      · rintro x ⟨z, hz, rfl⟩
        have hzs : z.2 ∈ Ioo (-D.epsilon⁻¹) D.epsilon⁻¹ :=
          ⟨ha.trans_lt hz.2.1, hz.2.2.trans_le hb⟩
        refine ⟨D.acj ⟨mem_univ _, hzs⟩, ?_⟩
        rw [D.aon z hzs]
        exact hz.2
    rw [heq]
    apply (isConnected_univ.prod (isConnected_Ioo hab)).image
    exact D.acz.continuousOn.mono
      (fun _ hz => ⟨mem_univ _, ha.trans_lt hz.2.1, hz.2.2.trans_le hb⟩)
  let O := (univ ×ˢ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹) ∩ B.cO ⁻¹' Stᶜ
  have hO : IsOpen O := B.acz.continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod isOpen_Ioo) adak.isOpen_compl
  have hzero : univ ×ˢ ({0} : Set ℝ) ⊆ O := by
    rintro ⟨q, s⟩ ⟨_, hs⟩
    have hs' : s = 0 := hs
    subst s
    refine ⟨⟨mem_univ _, B.dRj⟩, ?_⟩
    apply fun hx => disjoint_left.mp hSSt ?_ hx
    rw [C.ar5, B.amF]
    exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨V, J, _, hJ, hV, hJ0, hprod⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hO hzero
  obtain ⟨ρ, hρ, hρJ⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (hJ0 rfl))
  obtain ⟨r, hr, bhb⟩ := exists_between (lt_min hρ hL)
  have hrρ : r < ρ := bhb.trans_le (min_le_left _ _)
  have hrL : r < L := bhb.trans_le (min_le_right _ _)
  let Br := B.region (-r) r
  let Bm := B.region (-r) 0
  let Bp := B.region 0 r
  have noq : IsOpen Br := B.a5F (-r) r
  have nos : C.aa4 ⊆ Br := by
    intro x hx
    rw [C.ar5] at hx
    obtain ⟨hxB, hx0⟩ := (B.aDr x).mp hx
    refine ⟨hxB, ?_⟩
    rw [hx0]
    exact ⟨neg_lt_zero.mpr hr, hr⟩
  have adam : Disjoint Br St := by
    apply disjoint_left.mpr
    intro x hx hxSt
    have hj : (B.dD x).2 ∈ J := by
      apply hρJ
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact abs_lt.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have xQ := hprod ⟨hV (mem_univ (B.dD x).1), hj⟩
    have hxnot := xQ.2
    change B.cO (B.dD x) ∉ St at hxnot
    rw [B.an7 hx.1] at hxnot
    exact hxnot hxSt
  have aQp : 0 < B.epsilon⁻¹ := inv_pos.mpr B.epsilon_pos
  have gut : -B.epsilon⁻¹ ≤ -r := by
    rw [hB]
    exact neg_le_neg hrL.le
  have jvg : r ≤ B.epsilon⁻¹ := by
    simpa only [hB] using hrL.le
  have hBm : IsConnected Bm := hconnected B gut aQp.le (neg_lt_zero.mpr hr)
  have hBp : IsConnected Bp := hconnected B (neg_nonpos.mpr aQp.le) jvg hr
  have rP2 : Bm ⊆ Br := fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans hr⟩
  have rP3 : Bp ⊆ Br := fun _ hx =>
    ⟨hx.1, (neg_lt_zero.mpr hr).trans hx.2.1, hx.2.2⟩
  have nn9 : Disjoint Bm C.aa4 := by
    rw [C.ar5]
    exact (B.ca3 (-r) 0 (Or.inl le_rfl)).symm
  have noa : Disjoint Bp C.aa4 := by
    rw [C.ar5]
    exact (B.ca3 0 r (Or.inr le_rfl)).symm
  have kwK : Br ⊆ Bm ∪ C.aa4 ∪ Bp := by
    intro x hx
    rcases lt_trichotomy (B.dD x).2 0 with hneg | hzero | hpos
    · exact Or.inl (Or.inl ⟨hx.1, hx.2.1, hneg⟩)
    · apply Or.inl (Or.inr ?_)
      rw [C.ar5]
      exact (B.aDr x).mpr ⟨hx.1, hzero⟩
    · exact Or.inr ⟨hx.1, hpos, hx.2.2⟩
  have kH {T : Set M} (hT : IsPreconnected T) (nou : T ⊆ Br)
      (hTS : Disjoint T C.aa4) : T ⊆ C.core ∨ T ⊆ N.carrier := by
    apply hT.subset_or_subset exj N.rO cIz
    intro x hx
    by_cases hxN : x ∈ N.carrier
    · exact Or.inr hxN
    · have hxK : x ∈ C.vQ := by
        rw [C.al8]
        exact ⟨C.aEz (nou hx).1, hxN⟩
      apply Or.inl
      rw [C.ar6]
      by_contra hxi
      apply disjoint_left.mp hTS hx
      rw [← C.aFw]
      exact ⟨subset_closure hxK, hxi⟩
  have hpS : B.center ∈ C.aa4 := by
    rw [C.ar5]
    exact B.aay
  have nob : (Br ∩ C.core).Nonempty := by
    have hp : B.center ∈ closure C.core := by
      rw [C.g0T]
      exact hSK hpS
    exact mem_closure_iff.mp hp Br noq (nos hpS)
  have rP4 : (Br ∩ N.region (-L) t).Nonempty :=
    mem_closure_iff.mp (C.i5t ht hpS)
      Br noq (nos hpS)
  have hbelow {T : Set M} (hT : IsPreconnected T) (hTN : T ⊆ N.carrier)
      (nou : T ⊆ Br) (nZ : (T ∩ N.region (-L) t).Nonempty) :
      T ⊆ N.region (-L) t := by
    have hcover : T ⊆ N.region (-L) t ∪ N.region t L := by
      intro x hx
      have hxN := hTN hx
      have aga : (N.dD x).2 ∈ Ioo (-L) L := by
        simpa only [hN] using (N.aa3 x hxN).2
      have aF3 : (N.dD x).2 ≠ t := by
        intro heq
        exact disjoint_left.mp adam (nou hx) ((hSt x).mpr ⟨hxN, heq⟩)
      rcases lt_or_gt_of_ne aF3 with hlo | hhi
      · exact Or.inl ⟨hxN, aga.1, hlo⟩
      · exact Or.inr ⟨hxN, hhi, aga.2⟩
    rcases hT.subset_or_subset (N.a5F (-L) t) (N.a5F t L)
        (N.wgE le_rfl) hcover with h | h
    · exact h
    · obtain ⟨x, hxT, a1i⟩ := nZ
      exact False.elim (lt_asymm a1i.2.2 (h hxT).2.1)
  have i5C : C.core ⊆ Ut := fun _ hx => Or.inl (cg1 hx)
  have kwL : N.region (-L) t ⊆ Ut := fun _ hx => Or.inr hx
  have ax8 (hm : Bm ⊆ Ut) (hp : Bp ⊆ Ut) : Br ⊆ Ut := by
    intro x hx
    rcases kwK hx with (hxm | hxS) | hxp
    · exact hm hxm
    · exact Or.inl (hSK hxS)
    · exact hp hxp
  have adao : Br ⊆ Ut := by
    rcases kH hBm.isPreconnected rP2 nn9 with hm | hm <;>
      rcases kH hBp.isPreconnected rP3 noa with hp | hp
    · exact ax8 (hm.trans i5C) (hp.trans i5C)
    · have nZ : (Bp ∩ N.region (-L) t).Nonempty := by
        obtain ⟨x, i5D, hxT⟩ := rP4
        rcases kwK i5D with (hxm | hxS) | hxp
        · exact False.elim (disjoint_left.mp cIz (hm hxm) hxT.1)
        · exact False.elim (disjoint_left.mp hKN (hSK hxS) hxT.1)
        · exact ⟨x, hxp, hxT⟩
      exact ax8 (hm.trans i5C)
        ((hbelow hBp.isPreconnected hp rP3 nZ).trans kwL)
    · have nZ : (Bm ∩ N.region (-L) t).Nonempty := by
        obtain ⟨x, i5D, hxT⟩ := rP4
        rcases kwK i5D with (hxm | hxS) | hxp
        · exact ⟨x, hxm, hxT⟩
        · exact False.elim (disjoint_left.mp hKN (hSK hxS) hxT.1)
        · exact False.elim (disjoint_left.mp cIz (hp hxp) hxT.1)
      exact ax8 ((hbelow hBm.isPreconnected hm rP2 nZ).trans kwL)
        (hp.trans i5C)
    · obtain ⟨x, i5D, aj8⟩ := nob
      rcases kwK i5D with (hxm | hxS) | hxp
      · exact False.elim (disjoint_left.mp cIz aj8 (hm hxm))
      · have hxi : x ∈ interior C.vQ := by
          rwa [C.ar6] at aj8
        rw [← C.aFw] at hxS
        exact False.elim (hxS.2 hxi)
      · exact False.elim (disjoint_left.mp cIz aj8 (hp hxp))
  have nov : IsOpen Ut := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    rcases hx with hxK | hxT
    · by_cases hxc : x ∈ C.core
      · exact ⟨C.core, i5C, exj, hxc⟩
      · have hxS : x ∈ C.aa4 := by
          rw [← C.aFw]
          refine ⟨subset_closure hxK, ?_⟩
          simpa only [C.ar6] using hxc
        exact ⟨Br, adao, noq, nos hxS⟩
    · exact ⟨N.region (-L) t, kwL, N.a5F (-L) t, hxT⟩
  have nox : Ut ⊆ Kt := by
    intro x hx
    rcases hx with hxK | hxT
    · exact ⟨hKsub hxK, fun hxP => disjoint_left.mp hKN hxK hxP.1⟩
    · exact ⟨C.aoh hxT.1, fun hxP => lt_asymm hxT.2.2 hxP.2.1⟩
  have adap : St ⊆ Kt := by
    intro x hx
    obtain ⟨hxN, hxt⟩ := (hSt x).mp hx
    exact ⟨C.aoh hxN, fun hxP => (ne_of_gt hxP.2.1) hxt⟩
  have hdecomp : Kt = Ut ∪ St := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxN : x ∈ N.carrier
      · have aga : (N.dD x).2 ∈ Ioo (-L) L := by
          simpa only [hN] using (N.aa3 x hxN).2
        have hxt : (N.dD x).2 ≤ t :=
          le_of_not_gt fun h => hx.2 ⟨hxN, h, aga.2⟩
        rcases hxt.lt_or_eq with hlt | heq
        · exact Or.inl (Or.inr ⟨hxN, aga.1, hlt⟩)
        · exact Or.inr ((hSt x).mpr ⟨hxN, heq⟩)
      · apply Or.inl (Or.inl ?_)
        rw [C.al8]
        exact ⟨hx.1, hxN⟩
    · exact union_subset nox adap
  have adaq : Disjoint Ut St := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hyN, hyt⟩ := (hSt x).mp hy
    rcases hx with hxK | hxT
    · exact disjoint_left.mp hKN hxK hyN
    · exact hxT.2.2.ne hyt
  have hdiff : Kt \ Ut = St := by
    rw [hdecomp]
    ext x
    constructor
    · rintro ⟨hxU | hxS, hxnot⟩
      · exact False.elim (hxnot hxU)
      · exact hxS
    · intro hxS
      exact ⟨Or.inr hxS, fun hxU => disjoint_left.mp adaq hxU hxS⟩
  have i5E {a b : ℝ} (ha : -L ≤ a) (hb : b ≤ L)
      (hab : a < b) (htab : t ∈ Icc a b) : St ⊆ closure (N.region a b) := by
    rintro x ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
    have hs' : s = t := hs
    subst s
    have hf : ContinuousAt (fun s : ℝ => N.cO (q, s)) t :=
      (N.acz.continuousOn.continuousAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, htN⟩)).comp
        (continuous_const.prodMk continuous_id).continuousAt
    have himage : (fun s : ℝ => N.cO (q, s)) '' Ioo a b ⊆
        N.region a b := by
      rintro x ⟨s, hs, rfl⟩
      have hsN : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
        rw [hN]
        exact ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩
      refine ⟨N.acj ⟨mem_univ _, hsN⟩, ?_⟩
      rw [N.aon (q, s) hsN]
      exact hs
    apply closure_mono himage (mem_closure_image hf ?_)
    rw [closure_Ioo hab.ne]
    exact htab
  have adar : St ⊆ closure Ut :=
    (i5E le_rfl ht.2.le ht.1 ⟨ht.1.le, le_rfl⟩).trans
      (closure_mono kwL)
  have adas : St ⊆ closure (N.region t L) :=
    i5E ht.1.le le_rfl ht.2 ⟨le_rfl, ht.2.le⟩
  have hclosure : closure Ut = Kt := by
    apply Subset.antisymm (closure_minimal nox noo)
    rw [hdecomp]
    exact union_subset subset_closure adar
  have kfh : Disjoint (interior Kt) St := by
    apply disjoint_left.mpr
    intro x hxI hxS
    obtain ⟨y, hyI, hyP⟩ := mem_closure_iff.mp (adas hxS)
      (interior Kt) isOpen_interior hxI
    exact (interior_subset hyI).2 hyP
  have hinterior : interior Kt = Ut := by
    apply Subset.antisymm ?_ (interior_maximal nox nov)
    intro x hx
    have kwM := interior_subset hx
    rw [hdecomp] at kwM
    exact kwM.resolve_right (fun hxS => disjoint_left.mp kfh hx hxS)
  have adat : frontier Ut = St := by
    rw [nov.frontier_eq, hclosure, hdiff]
  have adau : frontier Kt = St := by
    rw [noo.frontier_eq, hinterior, hdiff]
  refine ⟨sdiff_subset, nov, hclosure, hinterior, adat, adau, ?_⟩
  have hcover : C.carrier = Kt ∪ N.region t L := by
    ext x
    constructor
    · intro hx
      by_cases hxP : x ∈ N.region t L
      · exact Or.inr hxP
      · exact Or.inl ⟨hx, hxP⟩
    · rintro (hx | hx)
      · exact hx.1
      · exact C.aoh hx.1
  intro x hx
  have an3 := hx.1
  rw [hcover, closure_union, noo.closure_eq] at an3
  apply an3.resolve_left
  intro kwM
  apply hx.2
  rw [C.rO.interior_eq]
  exact kwM.1
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.fzF
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : nJ g) (R : d9 g)
    (hR : R = C.tZ ∨ R = C.tZ.reverse)
    (lP : R.carrier ∩ C.core = R.region (-C.epsilon⁻¹) 0)
    (f : aZ → ℝ) (hf : Continuous f)
    (avs : ∀ q, f q ∈ Ico (0 : ℝ) C.epsilon⁻¹) :
    let L := C.epsilon⁻¹
    let q := (R.dD R.center).1
    let S := range (fun v : aZ => R.cO (v, f v))
    let a := R.cO (q, -L / 2)
    let b := R.cO (q, (f q + L) / 2)
    let A := connectedComponentIn Sᶜ a
    let B := connectedComponentIn Sᶜ b
    let U := C.core ∪ R.cO ''
      {z : e8 | -L < z.2 ∧ z.2 < f z.1}
    let K := C.vQ ∪ R.cO ''
      {z : e8 | 0 ≤ z.2 ∧ z.2 ≤ f z.1}
    U = A ∧ closure A = K ∧ IsCompact (closure A) ∧
      closure A ⊆ C.carrier ∧ C.vQ ⊆ closure A ∧
      a ∉ S ∧ b ∉ S ∧ A ≠ B ∧ frontier A = S ∧ frontier B = S := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let L := C.epsilon⁻¹
  let q := (R.dD R.center).1
  let S := range (fun v : aZ => R.cO (v, f v))
  let a := R.cO (q, -L / 2)
  let b := R.cO (q, (f q + L) / 2)
  let A := connectedComponentIn Sᶜ a
  let B := connectedComponentIn Sᶜ b
  let Dm : Set e8 := {z | -L < z.2 ∧ z.2 < f z.1}
  let Dp : Set e8 := {z | f z.1 < z.2 ∧ z.2 < L}
  let Dc : Set e8 := {z | 0 ≤ z.2 ∧ z.2 ≤ f z.1}
  let Em := R.cO '' Dm
  let Ep := R.cO '' Dp
  let U := C.core ∪ Em
  let K := C.vQ ∪ R.cO '' Dc
  change U = A ∧ closure A = K ∧ IsCompact (closure A) ∧
    closure A ⊆ C.carrier ∧ C.vQ ⊆ closure A ∧
    a ∉ S ∧ b ∉ S ∧ A ≠ B ∧ frontier A = S ∧ frontier B = S
  have hL : 0 < L := inv_pos.mpr C.epsilon_pos
  have hepsilon : R.epsilon = C.epsilon := by
    rcases hR with h | h <;> rw [h] <;> exact C.aA0
  have aJ4 : R.carrier ⊆ C.carrier := by
    rcases hR with h | h <;> rw [h] <;> exact C.aEz
  have ddB : R.lK = C.aa4 := by
    rcases hR with h | h <;> rw [h] <;> exact C.ar5.symm
  have cg1 : C.core ⊆ C.vQ := by
    rw [C.ar6]
    exact interior_subset
  have hKC : C.vQ ⊆ C.carrier := by
    rw [C.al8]
    exact sdiff_subset
  have exj : IsOpen C.core := by
    rw [C.ar6]
    exact isOpen_interior
  have adaC : Disjoint C.core C.j9.carrier := by
    apply disjoint_left.mpr
    intro x hx cXp
    have hxK := cg1 hx
    rw [C.al8] at hxK
    exact hxK.2 cXp
  have fq (x : M) (hxK : x ∈ C.vQ) (hxc : x ∉ C.core) :
      x ∈ R.lK := by
    rw [ddB, ← C.aFw]
    refine ⟨subset_closure hxK, ?_⟩
    simpa only [← C.ar6] using hxc
  have hfd (v : aZ) : f v ∈ Ioo (-L) L :=
    ⟨(neg_lt_zero.mpr hL).trans_le (avs v).1, (avs v).2⟩
  have hDm : Dm ⊆ R.acG := by
    intro z hz
    rw [d9.acG, hepsilon]
    exact ⟨mem_univ _, hz.1, hz.2.trans (avs z.1).2⟩
  have hDp : Dp ⊆ R.acG := by
    intro z hz
    rw [d9.acG, hepsilon]
    exact ⟨mem_univ _, (hfd z.1).1.trans hz.1, hz.2⟩
  have hDc : Dc ⊆ R.acG := by
    intro z hz
    rw [d9.acG, hepsilon]
    exact ⟨mem_univ _, (neg_lt_zero.mpr hL).trans_le hz.1,
      hz.2.trans_lt (avs z.1).2⟩
  have rP7 (v : aZ) : (v, f v) ∈ R.acG := by
    rw [d9.acG, hepsilon]
    exact ⟨mem_univ _, hfd v⟩
  have adaD : IsOpen Dm :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (hf.comp continuous_fst))
  have adaE : IsOpen Em :=
    R.aMz.isOpen_image_of_subset_source adaD hDm
  have adaF : IsConnected Dm :=
    bW2
      (f := fun _ : aZ => -L) (g := f) continuous_const hf
      (fun v => (hfd v).1)
  have adaG : IsConnected Dp :=
    bW2
      (f := f) (g := fun _ : aZ => L) hf continuous_const
      (fun v => (hfd v).2)
  have adaH : IsConnected Em := adaF.image R.cO
    (R.acz.continuousOn.mono hDm)
  have adaI : IsConnected Ep := adaG.image R.cO
    (R.acz.continuousOn.mono hDp)
  have i5F (x : M) : x ∈ Em ↔ x ∈ R.carrier ∧
      -L < (R.dD x).2 ∧
        (R.dD x).2 < f (R.dD x).1 := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨R.acj (hDm hz), ?_⟩
      rw [R.aib (hDm hz)]
      exact hz
    · rintro ⟨hx, hlo, hhi⟩
      exact ⟨R.dD x, ⟨hlo, hhi⟩, R.aif hx⟩
  have rP8 (x : M) : x ∈ Ep ↔ x ∈ R.carrier ∧
      f (R.dD x).1 < (R.dD x).2 ∧
        (R.dD x).2 < L := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨R.acj (hDp hz), ?_⟩
      rw [R.aib (hDp hz)]
      exact hz
    · rintro ⟨hx, hlo, hhi⟩
      exact ⟨R.dD x, ⟨hlo, hhi⟩, R.aif hx⟩
  have bRJ (x : M) : x ∈ S ↔ x ∈ R.carrier ∧
      (R.dD x).2 = f (R.dD x).1 := by
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨R.acj (rP7 v), ?_⟩
      rw [R.aib (rP7 v)]
    · rintro ⟨hx, ht⟩
      refine ⟨(R.dD x).1, ?_⟩
      change R.cO
        ((R.dD x).1, f (R.dD x).1) = x
      rw [← ht]
      exact R.aif hx
  have g0X : a ∈ Em := by
    refine ⟨(q, -L / 2), ?_, rfl⟩
    change -L < -L / 2 ∧ -L / 2 < f q
    constructor <;> linarith only [hL, (avs q).1]
  have kwN : b ∈ Ep := by
    refine ⟨(q, (f q + L) / 2), ?_, rfl⟩
    change f q < (f q + L) / 2 ∧ (f q + L) / 2 < L
    constructor <;> linarith only [(avs q).2]
  have hSU : S ⊆ Uᶜ := by
    intro x hxS hxU
    obtain ⟨hxR, ht⟩ := (bRJ x).mp hxS
    rcases hxU with hxc | hxm
    · have hneg : x ∈ R.region (-L) 0 := lP ▸ ⟨hxR, hxc⟩
      linarith only [hneg.2.2, ht, (avs (R.dD x).1).1]
    · exact (ne_of_lt ((i5F x).mp hxm).2.2) ht
  have nnJ : Ep ⊆ Uᶜ := by
    intro x hxp hxU
    obtain ⟨hxR, hlo, _⟩ := (rP8 x).mp hxp
    rcases hxU with hxc | hxm
    · have hneg : x ∈ R.region (-L) 0 := lP ▸ ⟨hxR, hxc⟩
      linarith only [hneg.2.2, hlo, (avs (R.dD x).1).1]
    · exact (not_lt_of_ge hlo.le) ((i5F x).mp hxm).2.2
  have g0R : Em ⊆ Sᶜ := fun _ hx hxS => hSU hxS (Or.inr hx)
  have g0S : Ep ⊆ Sᶜ := by
    intro x hx hxS
    exact (ne_of_lt ((rP8 x).mp hx).2.1) ((bRJ x).mp hxS).2.symm
  have haS : a ∉ S := g0R g0X
  have hbS : b ∉ S := g0S kwN
  have adaJ : IsClosed Dc :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (hf.comp continuous_fst))
  have jEy : IsCompact (univ : Set aZ) := isCompact_univ
  obtain ⟨dml, _, hmax⟩ := jEy.exists_isMaxOn
    ⟨q, mem_univ _⟩ hf.continuousOn
  have adaK : IsCompact Dc := by
    have hprod := jEy.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) (f dml)))
    apply hprod.of_isClosed_subset adaJ
    intro z hz
    exact ⟨mem_univ _, hz.1, hz.2.trans (hmax (mem_univ z.1))⟩
  have hKcompact : IsCompact K := C.aCB.union
    (adaK.image_of_continuousOn (R.acz.continuousOn.mono hDc))
  have hKsub : K ⊆ C.carrier := by
    rintro x (hx | ⟨z, hz, rfl⟩)
    · exact hKC hx
    · exact aJ4 (R.acj (hDc hz))
  have hUK : U ⊆ K := by
    rintro x (hx | ⟨z, hz, rfl⟩)
    · exact Or.inl (cg1 hx)
    · by_cases hneg : z.2 < 0
      · apply Or.inl
        apply cg1
        have hxneg : R.cO z ∈ R.region (-L) 0 := by
          refine ⟨R.acj (hDm hz), ?_⟩
          rw [R.aib (hDm hz)]
          exact ⟨hz.1, hneg⟩
        exact (show R.cO z ∈ R.carrier ∩ C.core from
          lP.symm ▸ hxneg).2
      · exact Or.inr ⟨z, ⟨le_of_not_gt hneg, hz.2.le⟩, rfl⟩
  have hUopen : IsOpen U := exj.union adaE
  have w8 (v : aZ) {t : ℝ} (ht : t ∈ Ioo (-L) L) :
      ContinuousAt (fun s : ℝ => R.cO (v, s)) t := by
    have hdom : (v, t) ∈ R.acG := by
      rw [d9.acG, hepsilon]
      exact ⟨mem_univ _, ht⟩
    have hc : ContinuousAt R.cO (v, t) :=
      R.acz.continuousOn.continuousAt
        (R.aJf.mem_nhds hdom)
    exact hc.comp (continuous_const.prodMk continuous_id).continuousAt
  have rP9 : S ⊆ closure Em := by
    rintro x ⟨v, rfl⟩
    let l := (f v - L) / 2
    have hl : -L < l := by dsimp only [l]; linarith only [hL, (avs v).1]
    have hlf : l < f v := by dsimp only [l]; linarith only [hL, (avs v).1]
    have hc : ContinuousWithinAt (fun t : ℝ => R.cO (v, t))
        (Ioo l (f v)) (f v) := (w8 v (hfd v)).continuousWithinAt
    apply hc.mem_closure
    · rw [closure_Ioo (ne_of_lt hlf)]
      exact ⟨hlf.le, le_rfl⟩
    · intro t ht
      exact ⟨(v, t), ⟨hl.trans ht.1, ht.2⟩, rfl⟩
  have adaL : S ⊆ closure Ep := by
    rintro x ⟨v, rfl⟩
    let r := (f v + L) / 2
    have hfr : f v < r := by dsimp only [r]; linarith only [(avs v).2]
    have hr : r < L := by dsimp only [r]; linarith only [(avs v).2]
    have hc : ContinuousWithinAt (fun t : ℝ => R.cO (v, t))
        (Ioo (f v) r) (f v) := (w8 v (hfd v)).continuousWithinAt
    apply hc.mem_closure
    · rw [closure_Ioo (ne_of_lt hfr)]
      exact ⟨le_rfl, hfr.le⟩
    · intro t ht
      exact ⟨(v, t), ⟨ht.1, ht.2.trans hr⟩, rfl⟩
  have adaM : K ⊆ closure U := by
    rintro x (hx | ⟨z, hz, rfl⟩)
    · rw [← C.g0T] at hx
      exact closure_mono (fun _ hy => Or.inl hy) hx
    · by_cases hlt : z.2 < f z.1
      · apply subset_closure
        exact Or.inr ⟨z, ⟨(neg_lt_zero.mpr hL).trans_le hz.1, hlt⟩, rfl⟩
      · have heq : z.2 = f z.1 := le_antisymm hz.2 (le_of_not_gt hlt)
        have hxS : R.cO z ∈ S := by
          refine ⟨z.1, congrArg R.cO ?_⟩
          exact Prod.ext rfl heq.symm
        exact closure_mono (fun _ hy => Or.inr hy) (rP9 hxS)
  have drn : closure U = K :=
    Subset.antisymm (closure_minimal hUK hKcompact.isClosed) adaM
  have hSK : S ⊆ K := by
    intro x hx
    rw [← drn]
    exact closure_mono (fun _ hy => Or.inr hy) (rP9 hx)
  have cLr : frontier U = S := by
    rw [hUopen.frontier_eq, drn]
    apply Subset.antisymm
    · rintro x ⟨hxK, hxU⟩
      rcases hxK with hxc | aYU
      · have gf3 := (R.aDr x).mp
          (fq x hxc (fun hx => hxU (Or.inl hx)))
        apply (bRJ x).mpr
        refine ⟨gf3.1, ?_⟩
        have eUx : ¬ 0 < f (R.dD x).1 := by
          intro hpos
          apply hxU
          apply Or.inr
          apply (i5F x).mpr
          refine ⟨gf3.1, ?_, ?_⟩
          · rw [gf3.2]
            exact neg_lt_zero.mpr hL
          · rw [gf3.2]
            exact hpos
        have hfzero : f (R.dD x).1 = 0 :=
          le_antisymm (le_of_not_gt eUx) (avs _).1
        exact gf3.2.trans hfzero.symm
      · obtain ⟨z, hz, rfl⟩ := aYU
        have heq : z.2 = f z.1 := by
          apply le_antisymm hz.2
          apply le_of_not_gt
          intro hlt
          exact hxU (Or.inr ⟨z,
            ⟨(neg_lt_zero.mpr hL).trans_le hz.1, hlt⟩, rfl⟩)
        exact ⟨z.1, congrArg R.cO (Prod.ext rfl heq.symm)⟩
    · intro x hx
      exact ⟨hSK hx, hSU hx⟩
  have aNE : IsClosed S := by rw [← cLr]; exact isClosed_frontier
  have eFc : Em ⊆ A := adaH.isPreconnected.subset_connectedComponentIn g0X g0R
  have gfW : Ep ⊆ B := adaI.isPreconnected.subset_connectedComponentIn kwN g0S
  have hAopen : IsOpen A := aNE.isOpen_compl.connectedComponentIn
  have hBopen : IsOpen B := aNE.isOpen_compl.connectedComponentIn
  have bj6 : A ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hBsub : B ⊆ Sᶜ := connectedComponentIn_subset _ _
  have i5G : IsPreconnected A := isPreconnected_connectedComponentIn
  have hAU : A ⊆ U := by
    apply i5G.subset_of_closure_inter_subset hUopen ⟨a, eFc g0X, Or.inr g0X⟩
    intro x hx
    by_contra hxU
    have ag8 : x ∈ frontier U := by
      rw [hUopen.frontier_eq]
      exact ⟨hx.1, hxU⟩
    exact bj6 hx.2 (cLr ▸ ag8)
  have hUR : U ∩ R.carrier ⊆ Em := by
    rintro x ⟨hxc | hxm, hxR⟩
    · have hneg : x ∈ R.region (-L) 0 := lP ▸ ⟨hxR, hxc⟩
      exact (i5F x).mpr ⟨hxR, hneg.2.1,
        hneg.2.2.trans_le (avs (R.dD x).1).1⟩
    · exact hxm
  have rQa : U ∩ C.j9.carrier ⊆ Em := by
    rintro x ⟨hxc | hxm, cXp⟩
    · exact (disjoint_left.mp adaC hxc cXp).elim
    · exact hxm
  have hcover : C.carrier ⊆ U ∪ R.carrier ∪ C.j9.carrier := by
    intro x hx
    by_cases cXp : x ∈ C.j9.carrier
    · exact Or.inr cXp
    · have hxK : x ∈ C.vQ := by
        rw [C.al8]
        exact ⟨hx, cXp⟩
      by_cases hxc : x ∈ C.core
      · exact Or.inl (Or.inl (Or.inl hxc))
      · exact Or.inl (Or.inr (R.abQ (fq x hxK hxc)))
  let P := A ∪ R.carrier ∪ C.j9.carrier
  let Q := U ∩ (closure A)ᶜ
  have b0D : IsOpen P := (hAopen.union R.rO).union C.j9.rO
  have dWd : IsOpen Q := hUopen.inter isClosed_closure.isOpen_compl
  have ctP : closure A ⊆ A ∪ S :=
    Poincare.Topology.ieY aNE a
  have noy : C.carrier ⊆ P ∪ Q := by
    intro x hx
    rcases hcover hx with (hxU | hxR) | cXp
    · by_cases hxA : x ∈ A
      · exact Or.inl (Or.inl (Or.inl hxA))
      · refine Or.inr ⟨hxU, ?_⟩
        intro cEr
        rcases ctP cEr with ekq | hxS
        · exact hxA ekq
        · exact hSU hxS hxU
    · exact Or.inl (Or.inl (Or.inr hxR))
    · exact Or.inl (Or.inr cXp)
  have i5H : Disjoint P Q := by
    apply disjoint_left.mpr
    intro x hxP hxQ
    rcases hxP with (hxA | hxR) | cXp
    · exact hxQ.2 (subset_closure hxA)
    · exact hxQ.2 (subset_closure (eFc (hUR ⟨hxQ.1, hxR⟩)))
    · exact hxQ.2 (subset_closure (eFc (rQa ⟨hxQ.1, cXp⟩)))
  have hCP : C.carrier ⊆ P := by
    rcases C.ekD.isPreconnected.subset_or_subset
        b0D dWd i5H noy with hCP | hCQ
    · exact hCP
    · have haC : a ∈ C.carrier := aJ4 ((i5F a).mp g0X).1
      exact (disjoint_left.mp i5H (Or.inl (Or.inl (eFc g0X)))
        (hCQ haC)).elim
  have hUA : U ⊆ A := by
    intro x hxU
    rcases hCP (hKsub (hUK hxU)) with (hxA | hxR) | cXp
    · exact hxA
    · exact eFc (hUR ⟨hxU, hxR⟩)
    · exact eFc (rQa ⟨hxU, cXp⟩)
  have iYu : U = A := Subset.antisymm hUA hAU
  have d7n : closure A = K := by rw [← iYu]; exact drn
  have bej : frontier A = S := by rw [← iYu]; exact cLr
  have hne : A ≠ B := by
    intro hAB
    have hbA : b ∈ A := hAB.symm ▸ gfW kwN
    exact nnJ kwN (hAU hbA)
  have aCk : frontier B = S := by
    rw [hBopen.frontier_eq]
    apply Subset.antisymm
    · intro x hx
      rcases Poincare.Topology.ieY
          aNE b hx.1 with hxB | hxS
      · exact (hx.2 hxB).elim
      · exact hxS
    · intro x hxS
      exact ⟨closure_mono gfW (adaL hxS), fun hxB => hBsub hxB hxS⟩
  refine ⟨iYu, d7n, ?_, ?_, ?_, haS, hbS, hne, bej, aCk⟩
  · rw [d7n]
    exact hKcompact
  · rw [d7n]
    exact hKsub
  · rw [d7n]
    exact fun _ hx => Or.inl hx
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.d9
theorem adi2 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qg (Qd ℝ (Fin 3)) M]
      [Qh (𝓡 3) ∞ M] [Qj M] [Qk M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon = N.epsilon →
      ∀ y : M, y ∈ N'.lK →
      y ∈ closure (N.region 0 N.epsilon⁻¹) →
      y ∉ N.carrier →
      N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ N'.carrier := by
  obtain ⟨avU, hS, cIk, jg⟩ :=
    b1i.{u} (α := 1 / 100) (by norm_num)
  let C := Real.sqrt 2 * (Real.pi + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hden : 0 < 1000 * (C + 1) := by positivity
  refine ⟨min avU (1 / (1000 * (C + 1))),
    lt_min hS (div_pos zero_lt_one hden), (min_le_left _ _).trans cIk, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hepsilon y dRO hy aoF
  have bSY : 0 < N.scale := N.iO
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := N.epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr N.epsilon_pos
  have hNs : N.epsilon ≤ avU := hN.trans (min_le_left _ _)
  have lnv : N'.epsilon ≤ avU := by rw [hepsilon]; exact hNs
  have hcap : N.epsilon ≤ 1 / 200 := hNs.trans cIk
  have cQ : N.epsilon ≤ 1 / (1000 * (C + 1)) := hN.trans (min_le_right _ _)
  have hCe : (C + 1) * N.epsilon ≤ 1 / 1000 := by
    have h := (le_div_iff₀ hden).mp cQ
    nlinarith
  have lnw : C * N.epsilon ≤ 1 / 1000 := by nlinarith [N.epsilon_pos]
  have hCL : C ≤ L / 1000 := by
    calc
      C ≤ (1 / 1000) / N.epsilon := (le_div_iff₀ N.epsilon_pos).mpr lnw
      _ = L / 1000 := by dsimp only [L]; ring
  have hb : (99 : ℝ) / 100 ≤ Real.sqrt (1 - N.epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hp : Real.sqrt (1 + N.epsilon) ≤ (101 : ℝ) / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hc' := (N'.aDr y).mp dRO
  have hinter : (N.carrier ∩ N'.carrier).Nonempty := by
    obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp hy N'.carrier N'.rO hc'.1
    exact ⟨z, hz.1, hz'⟩
  have hratio := (jg N N' hNs lnv hinter).2
  have lnx : (99 : ℝ) / 100 < N'.scale / N.scale := by
    linarith [(abs_lt.mp hratio).1]
  have b5Z : (99 : ℝ) / 100 * N.scale ≤ N'.scale :=
    ((lt_div_iff₀ N.iO).mp lnx).le
  intro x hx
  by_contra atQ
  have j4 := N.dRq hx.1 hy aoF
  have lny : N.scale * Real.sqrt (1 + N.epsilon) *
      (L - (N.dD x).2 + C) ≤
      (50601 : ℝ) / 100000 * N.scale * L := by
    calc
      _ ≤ N.scale * Real.sqrt (1 + N.epsilon) * (L / 2 + C) :=
        mul_le_mul_of_nonneg_left (by linarith [hx.2.1])
          (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
      _ ≤ N.scale * (101 / 100) * (L / 2 + C) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp N.iO.le) (by positivity)
      _ ≤ N.scale * (101 / 100) * (L / 2 + L / 1000) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hCL) (by positivity)
      _ = _ := by ring
  have hu : g.edist x y ≤
      ENNReal.ofReal ((50601 : ℝ) / 100000 * N.scale * L) :=
    j4.trans (ENNReal.ofReal_le_ofReal lny)
  have hd : ENNReal.ofReal (N'.scale * Real.sqrt (1 - N.epsilon) * L) ≤
      g.edist x y := by
    simpa only [aDE, if_neg atQ, if_pos hc'.1, hc'.2, abs_zero,
      sub_zero, zero_sub, abs_neg, hepsilon,
      abs_of_pos (inv_pos.mpr N.epsilon_pos)] using N'.ctK x y
  have lnz : (9801 : ℝ) / 10000 * N.scale * L ≤
      N'.scale * Real.sqrt (1 - N.epsilon) * L := by
    calc
      _ = ((99 / 100) * N.scale) * (99 / 100) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul b5Z hb (by norm_num) N'.iO.le) hL.le
  have hbad := ((ENNReal.ofReal_le_ofReal lnz).trans hd).trans hu
  have hstrict : ENNReal.ofReal ((50601 : ℝ) / 100000 * N.scale * L) <
      ENNReal.ofReal ((9801 : ℝ) / 10000 * N.scale * L) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    nlinarith [mul_pos N.iO hL]
  exact (not_le_of_gt hstrict) hbad
end PoincareMT.d9
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d.af4
open Poincare.Geometry.Euclidean akl.Terminal.Reflection
private abbrev E2 := Qd Real (Fin 2)
private abbrev E3 := Qd Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} (M : ama f) {g : S2 → E3}
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    (p : S2) (e : Qa E2 S2)
    (d : a8d.alJ M P p e)
    (R : ama M.bjG) (hv : R.v = M.v)
    (Q : amr (R.v : E3) (fun q => R.D (M.bjG q))
      (arS (mem_sphere_zero_iff_norm.mp M.v.property) ∘ g))
    (A : adw.axt (R.v : E3)
      (arS (mem_sphere_zero_iff_norm.mp M.v.property) ∘ g)
      ((fun q => inner Real (R.v : E3) (R.D (M.bjG q))) ''
        {q | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (R.v : E3) (R.D (M.bjG y))) q = 0}) Q.core)
    (hl : A.adT = -d.ends.adM) (hu : A.adM = -d.ends.adT)
    (L : d.ends.a67 ≃ A.a67)
local notation "G" => j7R M P p e d R hv Q A hl hu L
local notation "J" => arS (mem_sphere_zero_iff_norm.mp M.v.property)
theorem qwK (y : E3) : (G).flatten y = Rz (d.flatten (J y)) := by
  simp only [alJ.flatten, j7R, Diffeomorph.coe_trans,
    comp_apply, cF9]
theorem muZ (q : S2) :
    (G).flatten ((J ∘ g) q) = Rz (d.flatten (g q)) := by
  rw [qwK]
  simp only [comp_apply, cF9]
theorem qwL (y : E3) : (G).aa7 y = J (d.aa7 y) := by
  simp only [alJ.aa7, j7R, Diffeomorph.coe_trans,
    comp_apply, cvY]
theorem mu0 (y : E3) :
    (G).flatten ((G).aa7 y) = Rz (d.flatten (d.aa7 y)) := by
  rw [qwK, qwL,
    cF9]
theorem j7S (z : Real) : z ∈ (G).I ↔ -z ∈ d.I := by
  change (A.adT ≤ z ∧ z ≤ A.adM) ↔
    (d.ends.adT ≤ -z ∧ -z ≤ d.ends.adM)
  rw [hl, hu]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
theorem qwF :
    (G).flatten '' range (J ∘ g) = Rz '' (d.flatten '' range g) := by
  rw [← image_univ, ← image_univ, image_image, image_image, image_image]
  apply image_congr
  intro q _
  exact muZ M P p e d R hv Q A hl hu L q
theorem qwG :
    (G).flatten '' ((G).aa7 '' sphere (0 : E3) 1) =
      Rz '' (d.flatten '' (d.aa7 '' sphere (0 : E3) 1)) := by
  simp only [image_image]
  apply image_congr
  intro y _
  exact mu0 M P p e d R hv Q A hl hu L y
theorem qwH (z : Real) : (G).A z = d.A (-z) := by
  ext x
  change Saddle.toE3 x z ∈ (G).flatten '' range (J ∘ g) ↔ _
  rw [qwF]
  constructor
  · rintro ⟨y, hy, heq⟩
    change Saddle.toE3 x (-z) ∈ d.flatten '' range g
    rw [← j7O, ← heq, cvY]
    exact hy
  · intro hx
    exact ⟨Saddle.toE3 x (-z), hx, by simp⟩
theorem qwI (z : Real) : (G).B z = d.B (-z) := by
  ext x
  change Saddle.toE3 x z ∈ (G).flatten '' ((G).aa7 '' sphere (0 : E3) 1) ↔ _
  rw [qwG]
  constructor
  · rintro ⟨y, hy, heq⟩
    change Saddle.toE3 x (-z) ∈ d.flatten '' (d.aa7 '' sphere (0 : E3) 1)
    rw [← j7O, ← heq, cvY]
    exact hy
  · intro hx
    exact ⟨Saddle.toE3 x (-z), hx, by simp⟩
theorem zNf
    (adJ : ∀ i, aQL A (L i) = aQL d.ends i)
    (i : Fin 3) : (G).C i = Rz '' d.C i := by
  change ((G).flatten ∘ (J ∘ g)) '' aQL A (L (d.labels i)) = _
  rw [adJ]
  change _ = Rz '' ((d.flatten ∘ g) '' aQL d.ends (d.labels i))
  rw [image_image]
  apply image_congr
  intro q _
  exact muZ M P p e d R hv Q A hl hu L q
theorem qwE (i : Fin 3) : (G).a8e i = d.a8e i := by
  have hset : {q : S2 | inner Real (R.v : E3) ((G).aa7 q) ∉ (G).I} =
      {q : S2 | inner Real (M.v : E3) (d.aa7 q) ∉ d.I} := by
    ext q
    simp only [mem_ofPred_eq, j7S, qwL,
      hv, aWU, neg_neg]
  change closure (connectedComponentIn _ (d.aZa i)) =
    closure (connectedComponentIn _ (d.aZa i))
  rw [hset]
theorem zNg (i : Fin 3) : (G).awq i = Rz '' d.awq i := by
  change (fun q : S2 => (G).flatten ((G).aa7 q)) '' (G).a8e i = _
  rw [qwE]
  change _ = Rz '' ((fun q : S2 => d.flatten (d.aa7 q)) '' d.a8e i)
  rw [image_image]
  apply image_congr
  intro q _
  exact mu0 M P p e d R hv Q A hl hu L q
private theorem iI0 (I K : Set Real) (F H : Real → Set E2)
    (hI : ∀ z, z ∈ I ↔ -z ∈ K) (hF : ∀ z, F z = H (-z)) :
    (⋃ z ∈ I, Saddle.slice (F z) z) = Rz '' (⋃ z ∈ K, Saddle.slice (H z) z) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, hy⟩ := mem_iUnion₂.mp hy
    refine ⟨Rz y, mem_iUnion₂.mpr ⟨-z, (hI z).mp hz, ?_⟩, cvY y⟩
    change Saddle.toE2 (Rz y) ∈ H (-z) ∧ Rz y 2 = -z
    change Saddle.toE2 y ∈ F z ∧ y 2 = z at hy
    exact ⟨by simpa only [← hF z, toE2_Rz] using hy.1, by simp [hy.2]⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨-z, (hI (-z)).mpr (by simpa using hz), ?_⟩
    change Saddle.toE2 (Rz x) ∈ F (-z) ∧ Rz x 2 = -z
    change Saddle.toE2 x ∈ H z ∧ x 2 = z at hx
    exact ⟨by simpa only [hF, neg_neg, toE2_Rz] using hx.1, by simp [hx.2]⟩
theorem zNh : (G).aKX = Rz '' d.aKX := by
  exact iI0 _ _ _ _ (j7S M P p e d R hv Q A hl hu L)
    (qwH M P p e d R hv Q A hl hu L)
theorem zNi : (G).aqh = Rz '' d.aqh := by
  exact iI0 _ _ _ _ (j7S M P p e d R hv Q A hl hu L)
    (qwI M P p e d R hv Q A hl hu L)
end Poincare.Manifold.kG.ahp.a8d.af4
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem q1A
    {X : Type*} [Qb X]
    (a : Qa X V3) (U : TopologicalSpace.Opens V3)
    (hU : Nonempty U) (hUT : (U : Set V3) ⊆ a.target) (R : Set X) (y : U) :
    a.symm (y : V3) ∈ frontier R ↔
      (y : V3) ∈ frontier ((Subtype.val : U → V3) '' {z : U | a.symm (z : V3) ∈ R}) := by
  have hopen : IsOpenMap (Subtype.val : U → V3) := U.isOpen.isOpenMap_subtype_val
  have hpre := hopen.preimage_frontier_eq_frontier_preimage
    (continuous_subtype_val : Qo (Subtype.val : U → V3))
    ((Subtype.val : U → V3) '' {z : U | a.symm (z : V3) ∈ R})
  have heq : (Subtype.val : U → V3) ⁻¹'
      ((Subtype.val : U → V3) '' {z : U | a.symm (z : V3) ∈ R}) =
      {z : U | a.symm (z : V3) ∈ R} :=
    preimage_image_eq _ Subtype.val_injective
  rw [heq, kha a U hU hUT R] at hpre
  exact (Set.ext_iff.mp hpre y).symm
theorem aaZ3
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X} (he : j3 e R)
    (i : ι) (U : TopologicalSpace.Opens V3) (hU : Nonempty U)
    (hUT : (U : Set V3) ⊆ (e i).target)
    {S : Set V3} (gamma : Q2 ≃ₜ S) (kN : gamma.f8)
    (f : C(D2, {y : U | (e i).symm (y : V3) ∈ R}))
    (fq : ∀ x : Q2,
      ((f ⟨x, sphere_subset_closedBall x.property⟩ : U) : V3) = (gamma x : V3))
    (cW : ∀ x : Q2, (e i).symm (gamma x) ∈ frontier R) :
    ∃ (D : Set X) (b : D2 ≃ₜ D) (j : V2 → X),
      Qc D ∧ D ⊆ R ∩ ((e i).symm '' (U : Set V3)) ∧
      e5 e j D2 ∧ (∀ x : D2, j x = (b x : X)) ∧
      (∀ x : Q2, (b ⟨x, sphere_subset_closedBall x.property⟩ : X) =
        (e i).symm (gamma x)) ∧
      ∀ x : D2, (b x : X) ∈ frontier R ↔ (x : V2) ∈ Q2 := by
  let C : Set U := {y | (e i).symm (y : V3) ∈ R}
  have hS : S ⊆ frontier ((Subtype.val : U → V3) '' C) := by
    intro z hz
    let q := gamma.symm ⟨z, hz⟩
    let y : U := f ⟨q, sphere_subset_closedBall q.property⟩
    have hy : (y : V3) = z := (fq q).trans
      (congrArg Subtype.val (gamma.apply_symm_apply ⟨z, hz⟩))
    rw [← hy]
    apply (q1A (e i) U hU hUT R y).mp
    change (e i).symm ((f ⟨q, sphere_subset_closedBall q.property⟩ : U) : V3) ∈ frontier R
    rw [fq]
    exact cW q
  obtain ⟨D0, b0, _, hD0, hb0, gTT, f8J⟩ :=
    aa3I U hU (he.ie7 i U hU hUT)
      hS gamma kN f fq
  have mQD : D0 ⊆ (U : Set V3) := by
    rintro z hz
    obtain ⟨y, _, rfl⟩ := hD0 hz
    exact y.property
  obtain ⟨b, j, hj, hjb, jCX, _, hcompact, _⟩ :=
    aa3q e i b0 hb0 (mQD.trans hUT)
  refine ⟨(e i).symm '' D0, b, j, hcompact, ?_, hj, hjb, ?_, ?_⟩
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hwv⟩ := hD0 hy
    exact ⟨hwv ▸ hw, ⟨y, mQD hy, rfl⟩⟩
  · intro x
    rw [jCX, gTT]
  · intro x
    rw [jCX]
    exact (q1A (e i) U hU hUT R
      ⟨b0 x, mQD (b0 x).property⟩).trans (f8J x)
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
variable {X E F ι η : Type*} [Qb X] [T2Space X]
  [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
  [Qe F] [Qi ℝ F] [FiniteDimensional ℝ F] [Finite η]
  {e : ι → Qa X V3} {f : X → E} {R : Set X}
theorem aE2.aaLp
    (hm : aE2 e f R) (hR : IsClosed R)
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (P : η → Set X) (sP : ∀ j, oG e (P j))
    (aLv : Pairwise fun j k => Disjoint (P j) (P k))
    (cW : frontier R = ⋃ j, P j)
    (phi : X → F) (jw : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (bfy : InjOn phi R) :
    ∃ (A r : η → Set V4)
      (C : (phi '' R) ≃ₜ (Sphere \ ⋃ j, A j \ r j : Set V4)),
      (∀ j, c8 V3 (A j) (r j) ∧ A j ⊆ Sphere ∧
        IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (A j \ r j))) ∧
      Pairwise (fun j k => Disjoint (A j) (A k)) ∧ C.f8 ∧
      (∀ j, phi '' P j ⊆ phi '' R) ∧
      ∀ j (x : phi '' R), (x : F) ∈ phi '' P j ↔ (C x : V4) ∈ r j := by
  obtain ⟨A, r, M, G, C, hA, aSX, hG, hC, hPR, hmark, _⟩ :=
    hm.aamT hR K g hg hgi hreal P sP aLv cW
  have hgG (x : R) : g (G x) = (x : X) := by
    rw [hG]
    exact (hreal x x.property).2
  have hgM (y : M) : g y = (G.symm y : X) := by
    simpa only [G.apply_symm_apply] using hgG (G.symm y)
  have hMK : M ⊆ K.space := by
    intro y hy
    have h := (hreal (G.symm ⟨y, hy⟩) (G.symm ⟨y, hy⟩).property).1
    rwa [← hG, G.apply_symm_apply] at h
  have e0U : MapsTo g M R := by
    intro y hy
    rw [hgM ⟨y, hy⟩]
    exact (G.symm ⟨y, hy⟩).property
  have cVf := hC
  obtain ⟨_, ⟨L, hL, hLM, _⟩, _⟩ := cVf
  have hcomp : fF (phi ∘ g) M := by
    rw [← hLM]
    exact (hg.restrict_finite L hL (hLM.subset.trans hMK)).aQN
      L hL jw
  have e0V : InjOn (phi ∘ g) M := by
    intro x hx y hy hxy
    exact hgi (hMK hx) (hMK hy) (bfy (e0U hx) (e0U hy) hxy)
  obtain ⟨T, hT, bmv⟩ := hcomp.akI e0V
  have himage : (phi ∘ g) '' M = phi '' R := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨g y, e0U hy, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨G ⟨x, hx⟩, (G ⟨x, hx⟩).property, ?_⟩
      exact congrArg phi (hgG ⟨x, hx⟩)
  let J := (Homeomorph.setCongr (rfl : M = M)).trans
    (T.trans (Homeomorph.setCongr himage))
  have hJ : J.f8 := hT.setCongr rfl himage
  have aPL (y : M) : (J y : F) = phi (g y) := bmv y
  refine ⟨A, r, J.symm.trans C, hA, aSX, hJ.symm.trans hC,
    (fun j => image_mono (hPR j)), ?_⟩
  intro j y
  obtain ⟨x, hx, hxy⟩ := y.property
  have hJy : J (G ⟨x, hx⟩) = y := by
    apply Subtype.ext
    rw [aPL, hgG]
    exact hxy
  rw [← hJy]
  change (J (G ⟨x, hx⟩) : F) ∈ phi '' P j ↔
    (C (J.symm (J (G ⟨x, hx⟩))) : V4) ∈ r j
  rw [J.symm_apply_apply, aPL, hgG]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have heq : z = x := bfy (hPR j hz) hx hzx
    exact (hmark j ⟨x, hx⟩).mp (heq ▸ hz)
  · intro hr
    exact ⟨x, (hmark j ⟨x, hx⟩).mpr hr, rfl⟩
theorem aE2.aaKR
    (hm : aE2 e f R) (hR : IsClosed R)
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (P : η → Set X) (sP : ∀ j, oG e (P j))
    (aLv : Pairwise fun j k => Disjoint (P j) (P k))
    (cW : frontier R = ⋃ j, P j)
    (phi : X → F) (jw : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (bfy : InjOn phi R) (i : η) (D : {j : η // j ≠ i} → Set F)
    (hD : ∀ j, c8 V3 (D j) (phi '' P j))
    (kS : ∀ j, D j ∩ phi '' R = phi '' P j)
    (bbj : Pairwise fun j k => Disjoint (D j) (D k)) :
    c8 V3 (phi '' R ∪ ⋃ j, D j) (phi '' P i) := by
  obtain ⟨A, r, C, hA, aSX, hC, hPR, hmark⟩ :=
    hm.aaLp hR K g hg hgi hreal P sP aLv cW phi jw bfy
  obtain ⟨_, _, _, _, hball⟩ := Set.aaLq
    (phi '' R) A r (fun j => (hA j).1) (fun j => (hA j).2.1)
    (fun j => (hA j).2.2) aSX i C hC (fun j => phi '' P j) hPR hmark D hD kS bbj
  exact hball
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aal6
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E} {Q H Z N : Set X}
    (hQ : Qc Q) (akn : j3 e Q) (hH : Qc H) (eZ7 : IsConnected H)
    (b23 : j3 e (Q ∪ H))
    (cap : Bool → Set X) (f5E : ∀ b, IsConnected (cap b))
    (kS : Q ∩ H = cap false ∪ cap true)
    (a : Bool → X) (ha : ∀ b, a b ∈ cap b)
    (p : Bool → Set X) (sp : ∀ b, oG e (p b))
    (cLx : Disjoint (p false) (p true)) (cLb : ∀ b, cap b ⊆ p b)
    (hZ : IsClosed Z) (hHZ : Disjoint H Z)
    (hpZ : ∀ b, Disjoint (p b) Z) (hN : IsConnected N) (hNc : IsClosed N)
    (hNZ : Disjoint N Z) (hNH : (N ∩ H).Nonempty)
    (bd0 : frontier Q = Z ∪ (p false ∪ p true))
    (bej : frontier (Q ∪ H) = Z ∪ N)
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ connectedComponentIn (Q ∪ H) (a false), f x ∈ K.space ∧ g (f x) = x)
    (hm : aE2 e f (connectedComponentIn (Q ∪ H) (a false))) :
    ∀ b, aE2 e f (connectedComponentIn Q (a b)) := by
  classical
  let D := fun b => connectedComponentIn Q (a b)
  let C := connectedComponentIn (Q ∪ H) (a false)
  let Q' := D false ∪ D true
  let T := Q' ∩ Z
  have byT (b : Bool) : cap b ⊆ Q := by
    intro x hx
    apply (kS.symm.subset ?_).1
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have haQ (b : Bool) := byT b (ha b)
  let : LocallyPathConnectedSpace Q := akn.locallyPathConnectedSpace
  have hrec : C = Q' ∪ H :=
    (Topology.gQC hQ.isClosed hH.isClosed
      eZ7 (f5E false) (f5E true) kS (ha false) (ha true)).1
  have a1D : Qc C := bnk
    (hQ.union hH) (Or.inl (haQ false))
  have hHC : H ⊆ C := subset_union_right.trans hrec.symm.subset
  have hNA : N ⊆ Q ∪ H :=
    (subset_union_right.trans bej.symm.subset).trans (hQ.union hH).isClosed.frontier_subset
  have hNC : N ⊆ C := by
    obtain ⟨x, hxN, hxH⟩ := hNH
    have hxC := hHC hxH
    change N ⊆ connectedComponentIn (Q ∪ H) (a false)
    rw [connectedComponentIn_eq hxC]
    exact hN.isPreconnected.subset_connectedComponentIn hxN hNA
  have hDc (b : Bool) : Qc (D b) := bnk hQ (haQ b)
  have gsf : Qc Q' := (hDc false).union (hDc true)
  have hQ'Q : Q' ⊆ Q := union_subset (connectedComponentIn_subset _ _)
    (connectedComponentIn_subset _ _)
  have qMk : IsOpen ((Subtype.val : Q → X) ⁻¹' Q') := by
    rw [preimage_union]
    exact (bNc (haQ false)).union
      (bNc (haQ true))
  have mDD := akn.gQF hQ'Q gsf.isClosed qMk
  have hQ'C : Q' ⊆ C := subset_union_left.trans hrec.symm.subset
  have hQ'f : frontier Q' = Q' ∩ frontier Q := by
    obtain ⟨O, hO, hQ'O⟩ := b2Z hQ'Q qMk
    exact b20 hQ.isClosed gsf.isClosed hO hQ'O
  have hpQ (b : Bool) : p b ⊆ Q := by
    apply subset_trans _ hQ.isClosed.frontier_subset
    rw [bd0]
    cases b
    · exact subset_union_of_subset_right subset_union_left _
    · exact subset_union_of_subset_right subset_union_right _
  have hpD (b : Bool) : p b ⊆ D b :=
    (sp b).isConnected.isPreconnected.subset_connectedComponentIn (cLb b (ha b)) (hpQ b)
  have qMl (b : Bool) : p b ⊆ Q' := by
    cases b
    · exact (hpD false).trans subset_union_left
    · exact (hpD true).trans subset_union_right
  have bjJ : frontier Q' = T ∪ ⋃ b, p b := by
    rw [hQ'f, bd0]
    apply Subset.antisymm
    · rintro x ⟨hx, hz | hp0 | hp1⟩
      · exact Or.inl ⟨hx, hz⟩
      · exact Or.inr (mem_iUnion.mpr ⟨false, hp0⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨true, hp1⟩)
    · rintro x (⟨hx, hz⟩ | hx)
      · exact ⟨hx, Or.inl hz⟩
      · obtain ⟨b, hb⟩ := mem_iUnion.mp hx
        refine ⟨qMl b hb, Or.inr ?_⟩
        cases b
        · exact Or.inl hb
        · exact Or.inr hb
  have hCf : frontier C = C ∩ frontier (Q ∪ H) := by
    let : LocallyPathConnectedSpace (Q ∪ H : Set X) := b23.locallyPathConnectedSpace
    obtain ⟨O, hO, hCO⟩ := b2Z
      (connectedComponentIn_subset (Q ∪ H) (a false))
      (bNc (Or.inl (haQ false)))
    exact b20 (hQ.union hH).isClosed a1D.isClosed hO hCO
  have hCZ : C ∩ Z = T := by
    rw [hrec, union_inter_distrib_right, hHZ.inter_eq, union_empty]
  have aanJ : frontier C = N ∪ T := by
    rw [hCf, bej, inter_union_distrib_left, hCZ, inter_eq_right.mpr hNC, union_comm]
  have aanK : Pairwise fun b c => Disjoint (p b) (p c) := by
    intro b c hbc
    cases b <;> cases c
    · exact False.elim (hbc rfl)
    · exact cLx
    · exact cLx.symm
    · exact False.elim (hbc rfl)
  have ayf := hm.aalj a1D.isClosed
    gsf mDD hQ'C K g hg hgi hreal hN hNc (gsf.isClosed.inter hZ)
    (hNZ.mono_right inter_subset_right) aanJ p sp aanK
    (fun b => (hpZ b).mono_right inter_subset_right) bjJ
  intro b
  have haQ' : a b ∈ Q' := qMl b (cLb b (ha b))
  have xO : connectedComponentIn Q' (a b) = D b := by
    apply Subset.antisymm
    · exact connectedComponentIn_mono _ hQ'Q
    · have aBz : D b ⊆ Q' := by
        cases b
        · exact subset_union_left
        · exact subset_union_right
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (haQ b)) aBz
  change aE2 e f (D b)
  exact xO ▸ ayf (a b) haQ'
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aalG
    {X E ι κ : Type*} [Ql X] [Finite κ]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E} {R Q₀ : Set X}
    (O₀ S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : Qc Q₀) (aVX : j3 e Q₀)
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
    (hR : Qc R) (he : j3 e R) (hSR : ∀ i, S i ⊆ interior R)
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    {U : Set X} (hU : IsOpen U) (hSU : ∀ i, S i ⊆ U) :
    ∃ d : aA6 e R κ, d.spheres = S ∧
      (∀ i, closure (d.collar i) ⊆ U) ∧ Q₀ ⊆ d.carrier ∧
      ank e f d.carrier := by
  classical
  have hSO (i : κ) : S i ⊆ O₀ i := by
    intro x hx
    obtain ⟨z,hz⟩ := (W₀ i).surjective ⟨x,aQz i hx⟩
    have hval : (W₀ i z : X) = x := congrArg Subtype.val hz
    have ht : (z.2 : ℝ) = 1/2 := (aKi i z).mp (hval.symm ▸ hx)
    have ho := (aEU i z).mpr (by rw [ht]; norm_num)
    exact hval ▸ ho
  obtain ⟨d,hs,cQ⟩ := qLA S sS hdis hR he hSR
    (hU.inter (isOpen_iUnion hO₀))
    (fun i x hx => ⟨hSU i hx,mem_iUnion.mpr ⟨i,hSO i hx⟩⟩)
  have ake : Q₀ ⊆ d.carrier := by
    intro x hx
    have hh := a7a.subset hx
    refine ⟨hh.1,?_⟩
    intro hd
    obtain ⟨i,hi⟩ := mem_iUnion.mp hd
    exact hh.2 (cQ i (subset_closure hi)).2
  let cuts : Bool → Set X := fun b => if b then d.carrier else Q₀
  let ccP : Bool → κ → Set X := fun b => if b then d.collar else O₀
  let ports : Bool → κ × Bool → Set X := fun b => if b then d.ports else B₀
  let A (i : κ) : S i ≃ₜ d.spheres i := Homeomorph.setCongr (congrFun hs i).symm
  let W : ∀ b i, (S i × unitInterval) ≃ₜ closure (ccP b i) := fun b i => by
    cases b
    · exact W₀ i
    · exact ((A i).prodCongr (Homeomorph.refl unitInterval)).trans (d.product i)
  have j8 (b : Bool) : cuts b = R \ ⋃ i,ccP b i := by
    cases b
    · exact a7a
    · rfl
  have hc (b : Bool) : Qc (cuts b) := by
    cases b
    · exact hQ₀
    · exact d.dfT
  have hpl (b : Bool) : j3 e (cuts b) := by
    cases b
    · exact aVX
    · exact d.b2Y
  have lU (b : Bool) (i : κ) : closure (ccP b i) ⊆ interior R := by
    cases b
    · exact aYm i
    · exact d.cwh i
  have hdisjoint (b : Bool) : Pairwise fun i j =>
      Disjoint (closure (ccP b i)) (closure (ccP b j)) := by
    cases b
    · exact a2c
    · exact d.dXn
  have hopen (b : Bool) (i : κ) (z) :
      (W b i z : X) ∈ ccP b i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1 := by
    cases b
    · exact aEU i z
    · exact d.dfU i (A i z.1,z.2)
  have hcenter (b : Bool) (i : κ) (z) :
      (W b i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2 := by
    cases b
    · exact aKi i z
    · exact (Set.ext_iff.mp (congrFun hs i) _).symm.trans
        (d.dXp i (A i z.1,z.2))
  have hclosure (b : Bool) (i : κ) : S i ⊆ closure (ccP b i) := by
    cases b
    · exact aQz i
    · exact (congrFun hs i).symm.subset.trans (d.dsZ i)
  have spl (b : Bool) (j) : oG e (ports b j) := by
    cases b
    · exact sB₀ j
    · exact d.bDP j
  have cLx (b : Bool) : Pairwise fun i j => Disjoint (ports b i) (ports b j) := by
    cases b
    · exact a3r
    · exact d.cU3
  have aalH (b : Bool) (j) : ports b j ⊆ closure (ccP b j.1) := by
    cases b
    · exact a7b j
    · exact d.ciG j
  have cW (b : Bool) : frontier (cuts b) = frontier R ∪ ⋃ i, ports b i := by
    cases b
    · exact aJg
    · exact d.cLv
  exact ⟨d,hs,(fun i => (cQ i).trans inter_subset_left),ake,
    hno.mC9 R hR.isClosed cuts ccP S W j8
      hc hpl lU hdisjoint hopen hcenter hclosure ports spl cLx aalH cW
      ake K g hg hgi hreal⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem aamQ
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R K : Set X} {j : V2 → X}
    (P : uY e (R ∩ (interior K)ᶜ) j)
    (hR : Qc R) (he : j3 e R) (hK : j3 e K)
    (hKR : K ⊆ interior R) (B : Bool → Set X)
    (sB : ∀ b, oG e (B b))
    (avM : Disjoint (B false) (B true)) (aHS : frontier K = B false ∪ B true)
    (owner : Bool) (sW : P.map '' (Rim ×ˢ J) ⊆ B owner)
    (ret : Bool → Set X) (hret : B owner \ P.acw = ret false ∪ ret true)
    (sN : ∀ b, oG e (ret b ∪ P.adB b))
    (coO : Disjoint (ret false ∪ P.adB false) (ret true ∪ P.adB true))
    (hopen : IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY) (a : Bool → X) (ha : ∀ b, a b ∈ P.adB b)
    (f : X → E) (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ connectedComponentIn (R ∩ (interior K)ᶜ) (a false),
      f x ∈ L.space ∧ g (f x) = x)
    (oq : aE2 e f
      (connectedComponentIn (R ∩ (interior K)ᶜ) (a false))) :
    Disjoint (connectedComponentIn P.vY (a false))
      (connectedComponentIn P.vY (a true)) ∧
      ∀ b, aE2 e f (connectedComponentIn P.vY (a b)) := by
  classical
  let C := connectedComponentIn (R ∩ (interior K)ᶜ) (a false)
  obtain ⟨hL, ccQ, _, _, _⟩ := he.ds0 hR hK hKR
  have haL : a false ∈ R ∩ (interior K)ᶜ := by
    obtain ⟨z, hz, hzx⟩ := ha false
    exact hzx ▸ P.inside (b7z false hz)
  have hCc : Qc C := bnk hL haL
  obtain ⟨n, S, sS, _, aP4, b24⟩ :=
    oq.iL2 hCc.isClosed L g hg hgi hreal
  have hBL : B owner ⊆ R ∩ (interior K)ᶜ := by
    intro x hx
    have hxf : x ∈ frontier K := by
      rw [aHS]
      cases owner
      · exact Or.inl hx
      · exact Or.inr hx
    exact ⟨interior_subset (hKR (hK.closed.frontier_subset hxf)), hxf.2⟩
  have hBC : B owner ⊆ C := P.aanM
    (sB owner).isConnected hBL sW (ha false)
  obtain ⟨i, hi, _, _⟩ := he.aam0
    hR hK hKR B sB avM aHS owner hBC S sS aP4 b24
  obtain ⟨G, a6r, _, qMo, _, b0u, hGc, anu, hGo, _, aan1, _⟩ :=
    P.aaml hL ccQ hopen hPL (ha false) (ha true)
  have iMa : G.vY = C ∩ P.vY := by
    change C \ G.acw = C ∩ P.vY
    rw [qMo]
    ext x
    exact ⟨fun hx => ⟨hx.1, ⟨connectedComponentIn_subset _ _ hx.1, hx.2⟩⟩,
      fun hx => ⟨hx.1, hx.2.2⟩⟩
  have hGb : G.map '' (Rim ×ˢ J) ⊆ S i := by
    rw [a6r, hi]
    exact sW
  have hGr : S i \ G.acw = ret false ∪ ret true := by
    rw [hi, qMo]
    exact hret
  have e0d : Disjoint (ret false ∪ G.adB false) (ret true ∪ G.adB true) := by
    simpa only [b0u] using coO
  obtain ⟨_, e0e, hTf⟩ := G.aanO S aP4 b24 i
    hGb ret hGr e0d (G.a9y hGc hGo).2.2.1
  let T : {j : Fin n // j ≠ i} ⊕ Bool → Set X :=
    Sum.elim (fun j => S j) (fun b => ret b ∪ G.adB b)
  let sT : ∀ j, oG e (T j) := fun j => by
    cases j with
    | inl j => exact sS j
    | inr b =>
      change oG e (ret b ∪ G.adB b)
      rw [b0u]
      exact sN b
  have hCC : connectedComponentIn C (a false) = C :=
    isPreconnected_connectedComponentIn.connectedComponentIn (mem_connectedComponentIn haL)
  have hmG : aE2 e f (connectedComponentIn C (a false)) := by
    rw [hCC]
    exact oq
  have hGa (b : Bool) : a b ∈ G.adB b := (b0u b).symm ▸ ha b
  have ayf := hmG.aanw G hGc hGo aan1 a hGa T sT e0e hTf
  have hcomp := (P.aanS hL ccQ hopen hPL a ha).2.2.2
  change ∀ b, connectedComponentIn (C ∩ P.vY) (a b) =
    connectedComponentIn P.vY (a b) at hcomp
  simpa only [iMa, hcomp] using ayf
end PoincareMT.aY.uY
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
theorem aaln
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R K : Set X} {j : V2 → X}
    (P : uY e (R ∩ (interior K)ᶜ) j)
    (hR : IsCompact R) (he : j3 e R) (hK : j3 e K)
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
    (hdis : Disjoint (connectedComponentIn P.vY (a false))
      (connectedComponentIn P.vY (a true))) :
    let D := fun b => connectedComponentIn P.vY (a b)
    let ret := fun b => (sB owner).map '' k b
    let T := fun b => D b ∩ (B (!owner) ∪ frontier R)
    (∀ b, IsCompact (ret b)) ∧ (∀ b, IsConnected (ret b)) ∧
      (∀ b, ret b ∩ P.wR = P.aw0 b) ∧
      (∀ b, (ret b \ P.adB b).Nonempty) ∧
      (∀ b, IsClosed (T b)) ∧
      (∀ b, Disjoint (ret b ∪ P.adB b) (T b)) ∧
      ∀ b, frontier (D b) = (ret b ∪ P.adB b) ∪ T b := by
  let D := fun b => connectedComponentIn P.vY (a b)
  let ret := fun b => (sB owner).map '' k b
  let N := fun b => ret b ∪ P.adB b
  let T := fun b => D b ∩ (B (!owner) ∪ frontier R)
  obtain ⟨hL, _, _, _, hLf⟩ := he.ds0 hR hK hKR
  obtain ⟨hQ, _, hQf, aph, _, _⟩ := P.a9y hL hopen
  obtain ⟨hmarks, _, _, _, cb2, _, aalo, b64⟩ :=
    P.kbJ hR he hK hKR B sB avM aHS
      cQ a0V owner k q ayR hk hcomp hkdis hcover
  have qLq (b : Bool) : ret b ∩ P.wR = P.aw0 b :=
    ((hmarks b).2.2.2.2.1).trans ((hmarks b).2.2.2.1)
  have gQD (b : Bool) : IsCompact (ret b) :=
    (hk b).1.isCompact.image_of_continuousOn
      ((sB owner).afd.continuousOn.mono (hk b).2.1)
  have fsD (b : Bool) : IsConnected (ret b) :=
    (hk b).1.isConnected.image _ ((sB owner).afd.continuousOn.mono (hk b).2.1)
  have hsi : InjOn (sB owner).map Sphere := by
    intro x hx y hy hxy
    rw [(sB owner).map_eq ⟨x, hx⟩, (sB owner).map_eq ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val ((sB owner).parametrization.injective (Subtype.ext hxy))
  have coM (b : Bool) : P.adB b ⊆ P.wR := by
    apply subset_trans _ P.b7y
    rw [P.aZb]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have cLw (b : Bool) : (ret b \ P.adB b).Nonempty := by
    obtain ⟨z, hzk, hzq⟩ := (hk b).1.sdiff_nonempty
    refine ⟨(sB owner).map z, mem_image_of_mem _ hzk, ?_⟩
    intro hcap
    have lW := (qLq b).subset ⟨mem_image_of_mem _ hzk, coM b hcap⟩
    obtain ⟨y, hyq, hyz⟩ := (hk b).2.2.1.symm.subset lW
    exact hzq (hsi ((hk b).2.1 ((hk b).1.1 hyq)) ((hk b).2.1 hzk) hyz ▸ hyq)
  have aalp : P.acw ⊆ interior R := by
    rintro _ ⟨z, hz, rfl⟩
    exact cQ ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hRf : frontier R \ P.acw = frontier R :=
    sdiff_eq_left.mpr (disjoint_left.mpr (fun _ hf ho => hf.2 (aalp ho)))
  have bd0 : frontier P.vY = ((B (!owner) ∪ N false) ∪ N true) ∪ frontier R := by
    rw [hQf, hLf, union_sdiff_distrib, hRf]
    calc
      ((frontier K \ P.acw) ∪ frontier R) ∪ P.agy =
          ((frontier K \ P.acw) ∪ P.agy) ∪ frontier R := by
        ext x
        simp only [mem_union]
        tauto
      _ = _ := congrArg (· ∪ frontier R) b64
  have byT (b : Bool) : P.adB b ⊆ P.vY := by
    intro x hx
    apply (aph.symm.subset ?_).2
    rw [P.aZb]
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have hNQ (b : Bool) : N b ⊆ P.vY := by
    apply subset_trans _ hQ.isClosed.frontier_subset
    rw [bd0]
    cases b
    · exact subset_union_of_subset_left (subset_union_of_subset_left subset_union_right _) _
    · exact subset_union_of_subset_left subset_union_right _
  have hND (b : Bool) : N b ⊆ D b :=
    (cb2 b).isPreconnected.subset_connectedComponentIn (Or.inr (ha b)) (hNQ b)
  have mre (b : Bool) : N b ⊆ interior R := by
    rintro x (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · apply hKR
      apply hK.closed.frontier_subset
      have hxB : (sB owner).map z ∈ B owner := by
        rw [(sB owner).map_eq ⟨z, (hk b).2.1 hz⟩]
        exact ((sB owner).parametrization ⟨z, (hk b).2.1 hz⟩).property
      rw [aHS]
      cases owner
      · exact Or.inl hxB
      · exact Or.inr hxB
    · exact cQ (b7z b hz)
  have hDc (b : Bool) : IsCompact (D b) :=
    bnk hQ (byT b (ha b))
  have hTc (b : Bool) : IsClosed (T b) :=
    (hDc b).isClosed.inter ((sB (!owner)).isCompact.isClosed.union isClosed_frontier)
  have hNT (b : Bool) : Disjoint (N b) (T b) := by
    apply disjoint_left.mpr
    rintro x hxN ⟨_, hxB | hxR⟩
    · exact disjoint_left.mp (aalo b) hxB hxN
    · exact hxR.2 (mre b hxN)
  refine ⟨gQD, fsD, qLq, cLw, hTc, hNT, ?_⟩
  intro b
  let : LocallyPathConnectedSpace P.vY := hPL.locallyPathConnectedSpace
  obtain ⟨O, hO, hDO⟩ := b2Z
    (connectedComponentIn_subset P.vY (a b))
    (bNc (byT b (ha b)))
  have hf : frontier (D b) = D b ∩ frontier P.vY :=
    b20 hQ.isClosed (hDc b).isClosed hO hDO
  change frontier (D b) = N b ∪ T b
  rw [hf, bd0]
  ext x
  have bO9 : x ∈ N b → x ∈ D b := fun hx => hND b hx
  have abZ : x ∈ D b → x ∉ N (!b) := by
    intro hx hy
    cases b
    · exact disjoint_left.mp hdis hx (hND true hy)
    · exact disjoint_left.mp hdis (hND false hy) hx
  cases b <;>
    simp only [T, Bool.not_false, Bool.not_true, mem_union, mem_inter_iff] at bO9 abZ ⊢ <;> tauto
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
set_option maxHeartbeats 1200000 in
theorem aamz
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (hR : Qc R) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY) (a : Bool → X) (ha : ∀ b, a b ∈ P.adB b)
    (hdis : Disjoint (connectedComponentIn P.vY (a false))
      (connectedComponentIn P.vY (a true)))
    (ret T : Bool → Set X)
    (gQD : ∀ b, Qc (ret b)) (fsD : ∀ b, IsConnected (ret b))
    (coN : ∀ b, ret b ∩ P.wR = P.aw0 b)
    (cLw : ∀ b, (ret b \ P.adB b).Nonempty)
    (hTc : ∀ b, IsClosed (T b))
    (hNT : ∀ b, Disjoint (ret b ∪ P.adB b) (T b))
    (hDf : ∀ b, frontier (connectedComponentIn P.vY (a b)) =
      (ret b ∪ P.adB b) ∪ T b)
    (f : X → E) (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ connectedComponentIn R (a false), f x ∈ K.space ∧ g (f x) = x)
    (hm : ∀ b, aE2 e f (connectedComponentIn P.vY (a b))) :
    aE2 e f (connectedComponentIn R (a false)) := by
  classical
  let D := fun b => connectedComponentIn P.vY (a b)
  let C := connectedComponentIn R (a false)
  let N := fun b => ret b ∪ P.adB b
  let rE := P.map '' (Rim ×ˢ J)
  let U := D false ∪ P.wR
  obtain ⟨hQ, _, _, aph, _, _⟩ := P.a9y hR hopen
  have byT (b : Bool) : P.adB b ⊆ P.vY := by
    intro x hx
    apply (aph.symm.subset ?_).2
    rw [P.aZb]
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have hDc (b : Bool) : Qc (D b) :=
    bnk hQ (byT b (ha b))
  have hSc : IsCompact P.wR := P.brI (by norm_num : (1/2 : ℝ) ≤ 1)
  have hrec : C = (D false ∪ D true) ∪ P.wR :=
    (P.fsF hR hopen hPL (ha false) (ha true)).1
  have hUC : U ⊆ C := by
    rw [hrec]
    exact union_subset (subset_union_of_subset_left subset_union_left _) subset_union_right
  have hDC (b : Bool) : D b ⊆ C := by
    rw [hrec]
    cases b
    · exact subset_union_of_subset_left subset_union_left _
    · exact subset_union_of_subset_left subset_union_right _
  have hSC : P.wR ⊆ C := subset_union_right.trans hUC
  have hfi : InjOn f C := by
    intro x hx y hy hxy
    exact (hreal x hx).2.symm.trans ((congrArg g hxy).trans (hreal y hy).2)
  have hf := (hm false).1
  have hpair (b : Bool) := P.aamA f hf (hfi.mono hSC) b
  have kH (b : Bool) := P.aamB hR he hopen hPL a ha hdis b
  have bqY (b : Bool) : P.adB b ⊆ P.wR := by
    apply subset_trans _ P.b7y
    rw [P.aZb]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have lW (b : Bool) : (P.aw0 b).Nonempty := by
    obtain ⟨z, hz⟩ := (isConnected_sphere (by simp) (0 : V2) zero_le_one).nonempty
    exact ⟨P.map (z, if b then (1/2 : ℝ) else -(1/2)),
      (z, if b then (1/2 : ℝ) else -(1/2)), ⟨hz, rfl⟩, rfl⟩
  have gQK (b : Bool) : P.aw0 b ⊆ ret b :=
    fun _ hx => ((coN b).symm.subset hx).1
  have mDr (b : Bool) : P.aw0 b ⊆ rE := by
    intro x hx
    have hc := (P.f5I b).symm.subset hx
    exact P.f5J.subset ⟨bqY b hc.1, hc.2⟩
  have frD : Rim ×ˢ J ⊆ closedBall (0 : V2) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro z ⟨hz, ht⟩
    exact ⟨sphere_subset_closedBall hz, by constructor <;> linarith [ht.1, ht.2]⟩
  have aamC : Qc rE :=
    ((isCompact_sphere (0 : V2) 1).prod isCompact_Icc).image_of_continuousOn
      (P.polyhedral.continuousOn.mono frD)
  have mwo : IsConnected rE :=
    ((isConnected_sphere (by simp) (0 : V2) zero_le_one).prod
      (isConnected_Icc (by norm_num : -(1/2 : ℝ) ≤ 1/2))).image _
      (P.polyhedral.continuousOn.mono frD)
  have hNc (b : Bool) : IsClosed (N b) :=
    ((gQD b).union (P.qL0 b)).isClosed
  have cb2 (b : Bool) : IsConnected (N b) := by
    apply (fsD b).union _ (P.bYy b)
    obtain ⟨x, hx⟩ := lW b
    exact ⟨x, gQK b hx, P.cwi b hx⟩
  have bfc (b : Bool) : T b ⊆ D b :=
    (subset_union_right.trans (hDf b).symm.subset).trans (hDc b).isClosed.frontier_subset
  have bLs (b : Bool) : Disjoint (T b) (P.adB b) :=
    (hNT b).symm.mono_right subset_union_right
  have bpp (b : Bool) : Disjoint (T b) P.wR := by
    apply disjoint_left.mpr
    intro x hxT hxS
    exact disjoint_left.mp (bLs b) hxT ((kH b).1.subset ⟨bfc b hxT, hxS⟩)
  have b6w : IsConnected (frontier P.wR) := by
    obtain ⟨ball⟩ := P.gQL
    rw [ball.frontier_eq, ← ball.image_sphere]
    exact (isConnected_sphere (by simp) (0 : V3) zero_le_one).image _
      (ball.afd.continuousOn.mono sphere_subset_closedBall)
  have qL1 (b : Bool) : P.adB b ⊆ frontier P.wR := by
    rw [P.kbV, P.aZb]
    cases b
    · exact subset_union_of_subset_right subset_union_left _
    · exact subset_union_of_subset_right subset_union_right _
  have hmS := P.aamD f hf (hfi.mono hSC)
  have kbW : frontier U =
      ((N false \ (P.adB false \ P.aw0 false)) ∪
        (frontier P.wR \ (P.adB false \ P.aw0 false))) ∪ T false := by
    rw [(kH false).2, hDf false, union_sdiff_distrib,
      sdiff_eq_left.mpr ((bLs false).mono_right sdiff_subset)]
    ext x
    simp only [mem_union]
    tauto
  have fO : aE2 e f U := by
    let Rs := fun b : Bool => if b then P.wR else D false
    let Bs := fun b : Bool => if b then frontier P.wR else N false
    let Ts := fun b : Bool => if b then ∅ else T false
    apply aE2.qLC Rs
      (by intro b; cases b; exact hDc false; exact hSc)
      (by intro b; cases b; exact hm false; exact hmS) K g hg hgi
      (by simpa only [Rs, Bool.false_eq_true, if_false, if_true] using
        fun x (hx : x ∈ U) => hreal x (hUC hx))
      Bs Ts
      (by intro b; cases b; exact cb2 false; exact b6w)
      (by intro b; cases b; exact hNc false; exact isClosed_frontier)
      (by intro b; cases b; exact hTc false; exact isClosed_empty)
      (by intro b; cases b; exact hNT false; exact disjoint_empty _)
      (by intro b; cases b; exact hDf false; simp [Rs, Bs, Ts])
      (P.cwi false) (hpair false) (kH false).1
      (by intro b; cases b; exact subset_union_right; exact qL1 false)
      (by
        intro b
        cases b
        · obtain ⟨x, hx, hxc⟩ := cLw false
          exact ⟨x, Or.inl hx, hxc⟩
        · obtain ⟨x, hx⟩ := (P.bYy true).nonempty
          exact ⟨x, qL1 true hx, fun hc => disjoint_left.mp (P.dXq false) hc hx⟩)
    simpa [Rs, Bs, Ts] using kbW
  let bpq := (ret false ∪ rE) ∪ P.adB true
  have qL2 : bpq =
      (N false \ (P.adB false \ P.aw0 false)) ∪
        (frontier P.wR \ (P.adB false \ P.aw0 false)) := by
    rw [P.kbV, P.aZb]
    ext x
    have hr : x ∈ ret false → x ∈ P.adB false → x ∈ P.aw0 false :=
      fun hr hc => (coN false).subset ⟨hr, bqY false hc⟩
    have hb : x ∈ rE → x ∈ P.adB false → x ∈ P.aw0 false :=
      fun hb hc => (P.f5I false).subset
        ⟨hc, (P.f5J.symm.subset hb).2⟩
    have hqr : x ∈ P.aw0 false → x ∈ ret false := fun hx => gQK false hx
    have hd : x ∈ P.adB true → x ∉ P.adB false :=
      fun ht hf => disjoint_left.mp (P.dXq false) hf ht
    change (x ∈ ret false ∪ rE ∪ P.adB true) ↔ _
    simp only [N, mem_union, mem_sdiff] at hr hb hqr hd ⊢
    clear * - hr hb hqr hd
    tauto
  have aamE : IsClosed bpq :=
    (((gQD false).union aamC).union (P.qL0 true)).isClosed
  have aamF : IsConnected bpq := by
    have aamG : IsConnected (ret false ∪ rE) := by
      apply (fsD false).union _ mwo
      obtain ⟨x, hx⟩ := lW false
      exact ⟨x, gQK false hx, mDr false hx⟩
    apply aamG.union _ (P.bYy true)
    obtain ⟨x, hx⟩ := lW true
    exact ⟨x, Or.inr (mDr true hx), P.cwi true hx⟩
  have aamH : Disjoint bpq (T false) := by
    rw [qL2]
    exact ((hNT false).mono_left sdiff_subset).union_left
      ((bpp false).symm.mono_left (sdiff_subset.trans hSc.isClosed.frontier_subset))
  have hUf : frontier U = bpq ∪ T false := kbW.trans (congrArg (· ∪ T false) qL2.symm)
  have iMd : U ∪ D true = C := by
    rw [hrec]
    dsimp only [U]
    ext x
    simp only [mem_union]
    tauto
  have mDs : frontier (U ∪ D true) =
      ((bpq \ (P.adB true \ P.aw0 true)) ∪
        (N true \ (P.adB true \ P.aw0 true))) ∪ (T false ∪ T true) := by
    rw [iMd, P.aamI hR he hopen hPL a ha hdis false]
    change (frontier U \ _) ∪ (frontier (D true) \ _) = _
    rw [hUf, hDf true]
    ext x
    have ht0 : x ∈ T false → x ∉ P.adB true :=
      fun ht hc => disjoint_left.mp (bpp false) ht (bqY true hc)
    have ht1 : x ∈ T true → x ∉ P.adB true :=
      fun ht hc => disjoint_left.mp (bLs true) ht hc
    simp only [Bool.not_false, N, mem_union, mem_sdiff]
    clear * - ht0 ht1
    tauto
  have kJ : aE2 e f (U ∪ D true) := by
    let Rs := fun b : Bool => if b then D true else U
    let Bs := fun b : Bool => if b then N true else bpq
    let Ts := fun b : Bool => if b then T true else T false
    apply aE2.qLC Rs
      (by intro b; cases b; exact (hDc false).union hSc; exact hDc true)
      (by intro b; cases b; exact fO; exact hm true) K g hg hgi
      (by simpa only [Rs, Bool.false_eq_true, if_false, if_true, iMd] using hreal)
      Bs Ts
      (by intro b; cases b; exact aamF; exact cb2 true)
      (by intro b; cases b; exact aamE; exact hNc true)
      (by intro b; cases b; exact hTc false; exact hTc true)
      (by intro b; cases b; exact aamH; exact hNT true)
      (by intro b; cases b; exact hUf; exact hDf true)
      (P.cwi true) (hpair true)
      (P.kbX hR hopen hPL a ha hdis false).1
      (by intro b; cases b; exact subset_union_right; exact subset_union_right)
      (by
        intro b
        cases b
        · obtain ⟨x, hx, hxc⟩ := cLw false
          refine ⟨x, Or.inl (Or.inl hx), ?_⟩
          intro hct
          exact hxc (P.cwi false
            ((coN false).subset ⟨hx, bqY true hct⟩))
        · obtain ⟨x, hx, hxc⟩ := cLw true
          exact ⟨x, Or.inl hx, hxc⟩)
    simpa only [Rs, Bs, Ts, Bool.false_eq_true, if_false, if_true] using mDs
  change aE2 e f C
  exact iMd ▸ kJ
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem eBo.qNI
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
    {e : α → Qa (lY ι κ L) V3}
    {R S O : Set (lY ι κ L)}
    {B : Bool → Set (lY ι κ L)}
    (C : eBo e R S O B)
    (s : oG e S)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (hSR : S ⊆ p7 ι κ L)
    {A : Set (lY ι κ L)}
    (hA : IsPreconnected A) (hAO : A ⊆ Oᶜ) :
    ¬ (B false ⊆ A ∧ B true ⊆ A) := by
  classical
  obtain ⟨D, hD, _, _, cW, f54, _⟩ :=
    s.aarl L he hdim hSR
  have l7 : interior (closure D) = D := by
    rw [← closure_sdiff_frontier, closure_closure, f54, ← cW,
      hD.frontier_eq, sdiff_sdiff_right_self, inter_eq_right.mpr subset_closure]
  have aaro : closure (interior (closure D)) = closure D := by rw [l7]
  have aarp : closure (interior Dᶜ) = Dᶜ := by
    rw [interior_compl, closure_compl, l7]
  have hcenter : C.map '' (C.complex.space ×ˢ ({0} : Set ℝ)) = S := by
    ext x
    constructor
    · rintro ⟨⟨z,t⟩, ⟨hz,ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      rw [C.center ⟨z,hz⟩]
      exact (C.parametrization ⟨z,hz⟩).property
    · intro hx
      refine ⟨((C.parametrization.symm ⟨x,hx⟩ : C.complex.space),0),
        ⟨(C.parametrization.symm ⟨x,hx⟩).property,rfl⟩, ?_⟩
      rw [C.center]
      exact congrArg Subtype.val (C.parametrization.apply_symm_apply ⟨x,hx⟩)
  have hSO : S ⊆ O := by
    apply hcenter.symm.subset.trans
    apply Subset.trans _ C.mDj.symm.subset
    apply image_mono
    exact prod_mono subset_rfl (by
      intro t ht
      have ht0 : t = 0 := ht
      rw [ht0]
      exact ⟨neg_lt_zero.mpr C.anr, C.anr⟩)
  have hc : Qn C.map (C.complex.space ×ˢ Icc (-1 : ℝ) 1) :=
    C.pl.continuousOn
  have hi : InjOn C.map (C.complex.space ×ˢ Icc (-1 : ℝ) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (C.embedding.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  have hopen : IsOpen (C.map '' (C.complex.space ×ˢ Ioo (-C.width) C.width)) :=
    C.mDj ▸ C.isOpen
  have hne : S.Nonempty := by
    obtain ⟨x,hx⟩ := (isConnected_sphere (by simp) (0 : V3) zero_le_one).nonempty
    exact ⟨s.parametrization ⟨x,hx⟩, (s.parametrization ⟨x,hx⟩).property⟩
  obtain ⟨b,x,hxb,aJB⟩ := mEw C.anr
    (by linarith [C.dXv]) hc hi hopen (hcenter.trans f54.symm)
    (f54.symm ▸ hne) aaro
  obtain ⟨b',y,hyb,aoF⟩ := mEw C.anr
    (by linarith [C.dXv]) hc hi hopen
    (hcenter.trans ((frontier_compl (s := D)).trans cW).symm)
    (((frontier_compl (s := D)).trans cW).symm ▸ hne) aarp
  rw [l7] at aJB
  intro hboth
  have hBA (j : Bool) : B j ⊆ A := by cases j <;> simp_all
  have hxA := hBA b ((C.iL7 b).symm.subset hxb)
  have hyA := hBA b' ((C.iL7 b').symm.subset hyb)
  have hdis : Disjoint A (frontier D) := by
    rw [cW]
    exact disjoint_left.mpr fun z hzA hzS => hAO hzA (hSO hzS)
  have hAD : A ⊆ interior D :=
    hA.eBI hdis ⟨x,hxA,hD.interior_eq.symm ▸ aJB⟩
  exact (interior_subset aoF) (interior_subset (hAD hyA))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
namespace uY
variable {X α : Type*} [Qb X]
  {e : α → Qa X V3} {R : Set X} {j : V2 → X}
def c4P (P : uY e R j) (t : I) : C(Q2, frontier R) :=
  ⟨fun x => ⟨P.map ((x : V2),(t : ℝ)),
    (P.proper _ ⟨sphere_subset_closedBall x.property,t.property⟩).mpr x.property⟩,
    (P.polyhedral.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const)
      (fun x => ⟨sphere_subset_closedBall x.property,t.property⟩)).subtype_mk _⟩
def aaJ0 (P : uY e R j) (t : I) :
    (P.c4P ⟨0,by norm_num⟩).Homotopy (P.c4P t) where
  toFun z := ⟨P.map ((z.2 : V2),(z.1 : ℝ)*(t : ℝ)),
    (P.proper _ ⟨sphere_subset_closedBall z.2.property,by
      constructor
      · nlinarith [z.1.property.1,z.1.property.2,t.property.1,t.property.2]
      · nlinarith [z.1.property.1,z.1.property.2,t.property.1,t.property.2]⟩).mpr z.2.property⟩
  continuous_toFun := (P.polyhedral.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
    (fun z => ⟨sphere_subset_closedBall z.2.property,by
      change -1 ≤ (z.1 : ℝ)*(t : ℝ) ∧ (z.1 : ℝ)*(t : ℝ) ≤ 1
      constructor
      · nlinarith [z.1.property.1,z.1.property.2,t.property.1,t.property.2]
      · nlinarith [z.1.property.1,z.1.property.2,t.property.1,t.property.2]⟩)).subtype_mk _
  map_zero_left x := by apply Subtype.ext; change P.map ((x : V2),0*(t : ℝ)) = _; rw [zero_mul]; rfl
  map_one_left x := by apply Subtype.ext; change P.map ((x : V2),1*(t : ℝ)) = _; rw [one_mul]; rfl
theorem qUs (P : uY e R j)
    (hzero : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (dO.acZ.map (P.c4P ⟨0,by norm_num⟩).continuous)) ≠ 1)
    (t : I) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (dO.acZ.map (P.c4P t).continuous)) ≠ 1 ∧
    ¬ ∃ F : C(D2,frontier R), ∀x:Q2,
      F ⟨x,sphere_subset_closedBall x.property⟩ = P.c4P t x := by
  have hnot : ¬ (P.c4P t).Nullhomotopic := by
    rintro ⟨y,hy⟩
    have hh : (P.c4P ⟨0,by norm_num⟩).Nullhomotopic :=
      ⟨y,(show (P.c4P ⟨0,by norm_num⟩).Homotopic (P.c4P t) from
        ⟨P.aaJ0 t⟩).trans hy⟩
    exact hzero (Path.Homotopic.Quotient.eq.mpr
      (Path.Homotopic.gR3 hh dO.acZ))
  have aze : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (dO.acZ.map (P.c4P t).continuous)) ≠ 1 := by
    intro hh
    exact hnot (dO.dYg (P.c4P t)
      (Path.Homotopic.Quotient.exact hh))
  refine ⟨aze,?_⟩
  rintro ⟨F,hF⟩
  exact aze (dO.qUt (P.c4P t) F hF)
end uY
theorem aiV.aaEE
    {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (e' : β → OpenPartialHomeomorph (lY ι κ L) V3)
    (he' : j3 e' (closure (p7 ι κ L \ D))) :
    let E := closure (p7 ι κ L \ D)
    ∃ (j : V2 → lY ι κ L) (P : uY e' E j),
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        IsOpen ((Subtype.val : E → lY ι κ L) ⁻¹'
          (P.map '' (D2 ×ˢ Ioo (-ε) ε))) ∧
        IsOpen ((Subtype.val : frontier E → lY ι κ L) ⁻¹'
          (P.map '' (Q2 ×ˢ Ioo (-ε) ε)))) ∧
      ∀ t : I, e5 e' (P.slice t) D2 ∧
        Topology.IsEmbedding (fun x : D2 => P.slice t x) ∧
        MapsTo (P.slice t) D2 E ∧
        (∀ x : D2, P.slice t x ∈ frontier E ↔ x.val ∈ Q2) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (dO.acZ.map (P.c4P t).continuous)) ≠ 1 ∧
        ¬ ∃ F : C(D2,frontier E), ∀x:Q2,
          F ⟨x,sphere_subset_closedBall x.property⟩ = P.c4P t x := by
  dsimp only
  let E := closure (p7 ι κ L \ D)
  obtain ⟨j,rim,hj,hji,hjE,lW,kZ,anv,_⟩ :=
    b.aaJ1 he hdim hi e' he'
  have hE : IsCompact E := (b.bQQ he hdim hi).1
  obtain ⟨P,_,hopen⟩ := f7m hE he' hj hji hjE kZ
    isOpen_univ (subset_univ _)
  have hzero : P.c4P ⟨0,by norm_num⟩ = rim := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact (P.central x (sphere_subset_closedBall x.property)).trans (lW x)
  have qUu : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (dO.acZ.map (P.c4P ⟨0,by norm_num⟩).continuous)) ≠ 1 := by
    rw [hzero]
    exact anv
  refine ⟨j,P,hopen,?_⟩
  intro t
  exact ⟨P.gSy t.property,P.ke2 t.property,
    P.ke4 t.property,P.ke3 t.property,(P.qUs qUu t).1,
    (P.qUs qUu t).2⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "CY" => sphere (0 : Fin 2 → ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem aiV.aaFL
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) (Fin 3 → ℝ)}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (p : P2 → lY ι κ L)
    (hp : Qn p Ann) (hpi : InjOn p Ann)
    (cW : p '' Ann ⊆ frontier D)
    (kL : frontier D ∩ interior (p7 ι κ L) ⊆ p '' Ann)
    (hint : p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
      interior (p7 ι κ L))
    (rP : ∀ z : Ann, p z ∈ frontier (p7 ι κ L) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1) :
    ∃ a : Bool → sphere (0 : ι → ℝ) 1, Function.Bijective a ∧
      ∀ side (z : Ann), depth 8 (z : P2) = (if side then 1 else -1) →
        (p z).1 = a side := by
  classical
  let X := lY ι κ L
  let R := p7 ι κ L
  let E := closure (R \ D)
  have hT : p '' Ann = E ∩ D :=
    (f67 p hp cW kL hint rP).trans
      (he.e1l b.ball.isCompact.isClosed b.a0c
        b.ball.aJn).symm
  let f : Ann → ↥(p '' Ann) := fun z => ⟨p z,z,z.property,rfl⟩
  have hf : Qo f := hp.domRestrict.subtype_mk _
  have hfi : Function.Injective f := fun x y h =>
    Subtype.ext (hpi x.property y.property (congrArg Subtype.val h))
  have hfs : Function.Surjective f := by
    rintro ⟨x,z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  have e1i : Qc Ann :=
    (isCompact_Icc.prod isCompact_Icc).diff (isOpen_Ioo.prod isOpen_Ioo)
  let : CompactSpace Ann := isCompact_iff_compactSpace.mp e1i
  let H := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorphOfSurjective hfs
  obtain ⟨C,_,hCv⟩ := dO.Annuli.egG
  let W : (CY × J) ≃ₜ ↥(E ∩ D) :=
    (Homeomorph.Set.prod CY J).symm.trans (C.symm.trans
      (H.trans (Homeomorph.setCongr hT)))
  have eZ6 : ∀ z, (W z : X) ∈ frontier R ↔
      (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1 := by
    intro z
    change p (C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩) ∈ frontier R ↔ _
    rw [rP]
    have hh := hCv (C.symm ⟨(z.1,z.2),z.1.property,z.2.property⟩)
    rw [C.apply_symm_apply] at hh
    rw [←hh]
  let : CompactSpace CY := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Fin 2 → ℝ) 1)
  let : Qm CY := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [←Module.finrank_eq_rank];simp) (0 : Fin 2 → ℝ) zero_le_one)
  obtain ⟨a,ha,agN⟩ := b.qSv he hdim hi W eZ6
  refine ⟨a,ha,?_⟩
  intro side z hz
  let y : CY := ⟨(C z).val.1,(C z).property.1⟩
  let t : J := ⟨if side then 1 else -1,by cases side <;> norm_num⟩
  have hCz : C z = ⟨((y : Fin 2 → ℝ),(t : ℝ)),y.property,t.property⟩ := by
    apply Subtype.ext
    exact Prod.ext rfl ((hCv z).trans hz)
  have hval : (W (y,t) : X) = p z := by
    change p (C.symm ⟨((y : Fin 2 → ℝ),(t : ℝ)),y.property,t.property⟩) = p z
    rw [←hCz,C.symm_apply_apply]
  exact (congrArg Prod.fst hval).symm.trans (agN side y)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
theorem aiV.aaHe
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
      (_hends : ∀ z, (W z : X) ∈ frontier R ↔ (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1),
    let core := (fun z => (W z : X)) '' {z | (z.2 : ℝ) = 0}
    ∃ a : Bool → sphere (0 : ι → ℝ) 1, Function.Bijective a ∧
      (∀ side y, (W (y,⟨if side then 1 else -1,by cases side <;> norm_num⟩) : X).1 = a side) ∧
      let B := fun side : Bool => (fun z => (W z : X)) ''
        {z : Y × J | if side then 0 ≤ (z.2 : ℝ) else (z.2 : ℝ) ≤ 0}
      let End := fun side : Bool =>
        {x : X | x ∈ E ∩ frontier R ∧ x.1 = a side} ∪ B side
      (∀ side, IsClosed (End side)) ∧ End false ∪ End true = frontier E ∧
        End false ∩ End true = core ∧
        ∀ (U q : Set (ℝ × ℝ)), c8 ℝ U q →
          ∀ f : (ℝ × ℝ) → X, ContinuousOn f U → MapsTo f U (frontier E) →
            Disjoint (f '' (U \ q)) core → ∃ side, f '' U ⊆ End side := by
  classical
  intro X R E W rP core
  obtain ⟨a,ha,qTc⟩ := b.qSv he hdim hi W rP
  refine ⟨a,ha,qTc,?_⟩
  intro B End
  let A := E ∩ frontier R
  have hA : IsClosed A := isClosed_closure.inter isClosed_frontier
  have eZ6 : ∀ z, (W z : X) ∈ A ↔ (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1 :=
    fun z => (and_iff_right (W z).property.1).trans (rP z)
  have hcover : A ∪ (E ∩ D) = frontier E := by
    obtain ⟨_,_,_,kS,_,_,cW⟩ := b.bQQ he hdim hi
    rw [cW,←kS]
    exact union_comm _ _
  let p : C(X,ι → ℝ) := ⟨Prod.fst,continuous_fst⟩
  let av : Bool → (ι → ℝ) := fun side => a side
  have hav : Function.Injective av := fun i j h => ha.1 (Subtype.ext h)
  have hpa : ∀ x ∈ A, p x = av false ∨ p x = av true := by
    intro x hx
    have hxS : x.1 ∈ sphere (0 : ι → ℝ) 1 := by
      have hh := hx.2
      change x ∈ frontier (closedBall (0 : ι → ℝ) 1 ×ˢ
        (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup))) at hh
      rw [frontier_prod_univ_eq,frontier_closedBall _ one_ne_zero] at hh
      exact hh.1
    obtain ⟨side,kH⟩ := ha.2 ⟨x.1,hxS⟩
    have hv := (congrArg Subtype.val kH).symm
    cases side
    · exact Or.inl hv
    · exact Or.inr hv
  obtain ⟨hclosed,hunion,hinter⟩ := qRZ hA W hcover eZ6 p av hav hpa qTc
  change (∀ side, IsClosed (End side)) at hclosed
  change End false ∪ End true = frontier E at hunion
  change End false ∩ End true = core at hinter
  refine ⟨hclosed,hunion,hinter,?_⟩
  intro U q hU f hf hfF hfree
  have hh := mJg (hclosed false) (hclosed true)
    hinter hU hf (fun x hx => hunion.symm.subset (hfF hx)) hfree
  exact hh.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem oG.aaEa
    {X ι : Type*} [Ql X]
    {e : ι → Qa X V3} {R S : Set X}
    (s : oG e S) (hR : Qc R) (he : j3 e R)
    (hSR : S ⊆ interior R)
    (hn : ¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B S))
    (rho : V2 × ℝ → X)
    (hPL : e5 e rho (Disk ×ˢ Icc (-1 : ℝ) 1))
    (hinj : InjOn rho (Disk ×ˢ Icc (-1 : ℝ) 1))
    (az2 : MapsTo rho (Disk ×ˢ Icc (-1 : ℝ) 1) (interior R))
    (kZ : ∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, rho z ∈ S ↔ z.1 ∈ Rim) :
    ∃ (K : Set X)
      (P : uY e (R ∩ (interior K)ᶜ) (fun z => rho (z,0)))
      (a r : Bool → Set V3),
      P.map = rho ∧
      (∀ b, c8 P2 (a b) (r b) ∧ a b ⊆ Sphere ∧
        c8 P2 (Sphere \ (a b \ r b)) (r b) ∧
        s.map '' r b = P.aw0 b ∧ (s.map '' a b) ∩ P.wR = s.map '' r b) ∧
      Disjoint (s.map '' a true) (s.map '' a false) ∧
      ((s.map '' a true) ∪ (s.map '' a false)) ∪ P.map '' (Rim ×ˢ J) = S ∧
      ∃ _t : ∀ b, oG e ((s.map '' a b) ∪ P.adB b),
        Disjoint ((s.map '' a true) ∪ P.adB true)
          ((s.map '' a false) ∪ P.adB false) ∧
        (((s.map '' a true) ∪ P.adB true) ∪
          ((s.map '' a false) ∪ P.adB false)) \ P.wR = S \ P.wR ∧
        (∀ b, (s.map '' a b) ∪ P.adB b ⊆ interior R) ∧
        ∃ b, ¬ ∃ B, B ⊆ R ∧
          Nonempty (adW e B ((s.map '' a b) ∪ P.adB b)) := by
  classical
  let T := Icc (-1 : ℝ) 1
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let j : V2 × T → X := fun z => rho (z.1,z.2)
  have hj : Qo (fun z : Disk × T => j (z.1,z.2)) :=
    hPL.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun z => ⟨z.1.property,z.2.property⟩)
  have hjS (z : V2) (hz : z ∈ Disk) (t : T) : j (z,t) ∈ S ↔ z ∈ Rim :=
    kZ _ ⟨hz,t.property⟩
  have himage (A : Set V2) : j '' (A ×ˢ (univ : Set T)) = rho '' (A ×ˢ T) := by
    ext x
    constructor
    · rintro ⟨⟨z,t⟩,⟨hz,_⟩,rfl⟩
      exact ⟨(z,t),⟨hz,t.property⟩,rfl⟩
    · rintro ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      exact ⟨(z,⟨t,ht⟩),⟨hz,mem_univ _⟩,rfl⟩
  obtain ⟨_,_,_,K,B,_,_,_,_,_,_,hK,aRw,hKO,_,hBS,cW,kS,_⟩ :=
    s.qMn hR he hSR isOpen_univ
      (subset_univ S) j hj hjS
  have bcj : K ∩ (rho '' (Disk ×ˢ T)) = rho '' (Rim ×ˢ T) := by
    simpa only [himage] using kS
  obtain ⟨P,hP,_,_,_,_,_,_,_,_,_⟩ := qLR
    hR he hK aRw (fun x hx => (hKO hx).2) hBS cW rho hPL hinj az2 kZ bcj
  have hPS : ∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, P.map z ∈ S ↔ z.1 ∈ Rim := by
    simpa only [hP] using kZ
  obtain ⟨a,r,har,had,hcover,t,_,hdis,abY⟩ :=
    P.qSd s he.compatible hPS
  have cv1 (b : Bool) : P.adB b ⊆ P.wR := by
    apply subset_trans _ P.b7y
    rw [P.aZb]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have hUR : P.wR ⊆ interior R := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hP]
    exact az2 ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
  have bDT (b : Bool) : s.map '' a b ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    rw [s.map_eq ⟨z,(har b).2.1 hz⟩]
    exact (s.parametrization ⟨z,(har b).2.1 hz⟩).property
  have hNR (b : Bool) : (s.map '' a b) ∪ P.adB b ⊆ interior R :=
    union_subset ((bDT b).trans hSR) ((cv1 b).trans hUR)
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
    have hr : s.map z ∈ s.map '' r b :=
      (har b).2.2.2.2.subset ⟨⟨z,hza,rfl⟩,cv1 b hc⟩
    obtain ⟨w,hwr,hwz⟩ := hr
    exact hzr (hsi ((har b).2.1 ((har b).1.1 hwr)) ((har b).2.1 hza) hwz ▸ hwr)
  refine ⟨K,P,a,r,hP,har,had,hcover,t,hdis,abY,hNR,?_⟩
  by_contra h
  push Not at h
  apply hn
  apply P.qRY he hR s hSR hUR
    (fun b => s.map '' a b) bDT coN cLw _ t hdis.symm h
  simpa only [union_comm (s.map '' a true) (s.map '' a false)] using hcover
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
theorem oG.aaDn
    {X F ι : Type*} [Ql X]
    [Qe F] [Qi ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3} {R S S' U T : Set X}
    (s : oG e S) (he : j3 e R) (hR : Qc R)
    (u : adW e U T) (hUR : U ⊆ R) (mIP : S' ⊆ interior R)
    {d q : Set F} (hd : c8 P2 d q)
    (p : F → X) (hp : e5 e p d) (hpi : InjOn p d)
    (kS : U ∩ S' = p '' d) (hdT : p '' d ⊆ T)
    (mIQ : (S' \ p '' d).Nonempty) (bpp : (T \ p '' d).Nonempty)
    (fq : S = (S' \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q)))
    (aAc : ∃ B, B ⊆ R ∧ Nonempty (adW e B S')) :
    ∃ B, B ⊆ R ∧ Nonempty (adW e B S) := by
  obtain ⟨B, hBR, ⟨b⟩⟩ := aAc
  have hBint : B ⊆ interior R := by
    intro x hx
    by_cases hi : x ∈ interior B
    · exact interior_mono hBR hi
    · apply mIP
      rw [←b.frontier_eq]
      exact ⟨subset_closure hx, hi⟩
  have kO : Disjoint (interior U) (frontier B) := by
    rw [b.frontier_eq]
    intro Z hZU hZS x hx
    have hxt : x ∈ T := hdT (kS.subset ⟨interior_subset (hZU hx), hZS hx⟩)
    have hxf : x ∈ frontier U := u.frontier_eq.symm ▸ hxt
    exact hxf.2 (hZU hx)
  rcases e1f b.isCompact.isClosed
      u.cDZ.isPreconnected kO with hin | hout
  · have hUB : U ⊆ B := by
      rw [←u.aJn]
      exact closure_minimal (hin.trans interior_subset) b.isCompact.isClosed
    have hSB : S ⊆ B := by
      rw [fq]
      exact union_subset (sdiff_subset.trans b.aoY)
        (sdiff_subset.trans (u.aoY.trans hUB))
    exact s.qRS he hR b hBint hSB
  · have dHR : U ⊆ (interior B)ᶜ := by
      rw [←u.aJn]
      exact closure_minimal (fun x hx hi => hout hx (interior_subset hi))
        isOpen_interior.isClosed_compl
    have hUB : U ∩ B = p '' d := by
      apply Subset.antisymm
      · intro x hx
        apply kS.subset
        refine ⟨hx.1, ?_⟩
        rw [←b.frontier_eq]
        exact ⟨subset_closure hx.2, dHR hx.1⟩
      · intro x hx
        obtain ⟨hxU, ftE⟩ := kS.symm.subset hx
        exact ⟨hxU, b.aoY ftE⟩
    have hBU : B ∩ U = p '' d := inter_comm B U ▸ hUB
    obtain ⟨joined⟩ := b.kej he hR u hBR hUR hd p hp hpi
      (kS.symm.subset.trans inter_subset_right) hdT mIQ bpp hBU
    rw [←fq] at joined
    exact ⟨B ∪ U, union_subset hBR hUR, ⟨joined⟩⟩
theorem oG.aaDo
    {X F ι : Type*} [Ql X]
    [Qe F] [Qi ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3} {R S S' U T : Set X}
    (s : oG e S) (he : j3 e R) (hR : Qc R)
    (u : adW e U T) (hUR : U ⊆ R) (mIP : S' ⊆ interior R)
    {d q : Set F} (hd : c8 P2 d q)
    (p : F → X) (hp : e5 e p d) (hpi : InjOn p d)
    (kS : U ∩ S' = p '' d) (hdT : p '' d ⊆ T)
    (mIQ : (S' \ p '' d).Nonempty) (bpp : (T \ p '' d).Nonempty)
    (fq : S = (S' \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q)))
    (gR2 : ¬∃ B, B ⊆ R ∧ Nonempty (adW e B S)) :
    ¬∃ B, B ⊆ R ∧ Nonempty (adW e B S') := by
  intro aAc
  exact gR2 (s.aaDn he hR u hUR mIP hd
    p hp hpi kS hdT mIQ bpp fq aAc)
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
local notation "Rect" => Set.prod (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1)
theorem uY.aaJD
    {X α F : Type*} [Qb X] [T2Space X]
    [Qe F] [Qi ℝ F] [FiniteDimensional ℝ F]
    {e : α → Qa X V3} {R E W S : Set X} {j : V2 → X}
    (P : uY e (E ∩ W) j)
    (bDX : frontier (E ∩ W) = (E ∩ W) ∩ (frontier E ∪ S))
    (hPO : MapsTo P.map (Disk ×ˢ I) (interior R))
    {d U C : Set F} {a b : F} (hd : c8 P2 d (U ∪ C))
    (hU : c8 ℝ U {a,b}) (hab : a ≠ b) (hUC : U ∩ C = {a,b})
    (H : Disk ≃ₜ d) (hH : H.f8)
    (aRy : ∀ z : Disk, (z : V2) ∈ Rim ↔ (H z : F) ∈ U ∪ C)
    {f : F → X} (hj : ∀ z : Disk, j z = f (H z))
    (hjU : ∀ z : Disk, j z ∈ frontier E ↔ (H z : F) ∈ U)
    (hjC : ∀ z : Disk, j z ∈ S ↔ (H z : F) ∈ C)
    (hmark : ∀ z ∈ Rim, ∀ t ∈ I,
      (P.map (z,t) ∈ frontier E ↔ j z ∈ frontier E) ∧
      (P.map (z,t) ∈ S ↔ j z ∈ S)) :
    ∃ (k : F × ℝ → X) (B T : Set X) (r : P2 → X),
      e5 e k (d ×ˢ I) ∧ InjOn k (d ×ˢ I) ∧
      (∀ x ∈ d,k (x,0) = f x) ∧
      B = k '' (d ×ˢ I) ∧ T = k '' (((U ∪ C) ×ˢ I) ∪ (d ×ˢ ({-1,1} : Set ℝ))) ∧
      Nonempty (adW e B T) ∧ B ⊆ E ∩ W ∧ B ⊆ interior R ∧
      (∀ z ∈ d ×ˢ I,k z ∈ frontier E ↔ z.1 ∈ U) ∧
      (∀ z ∈ d ×ˢ I,k z ∈ S ↔ z.1 ∈ C) ∧
      B ∩ S = k '' (C ×ˢ I) ∧
      e5 e r Rect ∧ InjOn r Rect ∧ r '' Rect = k '' (U ×ˢ I) ∧
      r '' (Icc (0 : ℝ) 1 ×ˢ ({-1,1} : Set ℝ)) = k '' (U ×ˢ ({-1,1} : Set ℝ)) ∧
      B ∩ frontier E = r '' Rect ∧ T ∩ frontier E = r '' Rect ∧
      (T \ r '' Rect).Nonempty ∧ MapsTo r Rect ((frontier E ∩ W) ∩ interior R) ∧
      (∀ t ∈ I,r (0,t) = k (a,t)) ∧ (∀ t ∈ I,r (1,t) = k (b,t)) ∧
      (∀ z ∈ Rect,r z ∈ S ↔ z.1 = 0 ∨ z.1 = 1) ∧
      (∀ z (hz : z ∈ d ×ˢ I),k z = P.map (H.symm ⟨z.1,hz.1⟩,z.2 / 2)) := by
  obtain ⟨Q,hQ⟩ := P.mKK
    (show (0 : ℝ) < 1/2 by norm_num) (by norm_num)
  have kF {t : ℝ} (ht : t ∈ I) : (1/2 : ℝ)*t ∈ I := by
    constructor <;> linarith [ht.1,ht.2]
  have hQO : MapsTo Q.map (Disk ×ˢ I) (interior R) := by
    intro z hz
    rw [hQ]
    exact hPO ⟨hz.1,kF hz.2⟩
  have dWo : ∀ z ∈ Rim,∀ t ∈ I,
      (Q.map (z,t) ∈ frontier E ↔ j z ∈ frontier E) ∧
      (Q.map (z,t) ∈ S ↔ j z ∈ S) := by
    intro z hz t ht
    rw [hQ]
    exact hmark z hz _ (kF ht)
  obtain ⟨k,B,T,r,hk,hki,hk0,hB,hT,hball,hBE,hBR,hkE,hkS,hBS,
    hr,hri,hrB,dIa,hBF,hTF,bpp,dX9,hr0,hr1,hrS,hkQ⟩ :=
    Q.aaKc bDX hQO hd hU hab hUC H hH aRy hj hjU hjC dWo
  refine ⟨k,B,T,r,hk,hki,hk0,hB,hT,hball,hBE,hBR,hkE,hkS,hBS,
    hr,hri,hrB,dIa,hBF,hTF,bpp,dX9,hr0,hr1,hrS,?_⟩
  intro z hz
  rw [hkQ z hz,hQ]
  congr 1
  ext <;> simp [div_eq_mul_inv,mul_comm]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 1200000
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aaDv
    {X α : Type*} [Ql X]
    {e : α → Qa X V3} {R S F U : Set X}
    (Q : Qa X V3) (G : SimplicialComplex ℝ V3)
    (N : Bool → Set X) (spheres : ∀ i, oG e (N i))
    (hU : IsClosed U) (hUF : Disjoint U F)
    (hdis : Disjoint (N false) (N true))
    (abY : (N false ∪ N true) \ U = S \ U)
    (hCQ : S ∩ F ⊆ Q.source)
    (hG : G.faces.Finite) (hGs : G.space = Q '' (S ∩ F))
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
        ∀ x ∈ C.source, Q.symm x ∈ F ↔ (C x).1.1 = 0)
    (hne : ∀ i, (N i ∩ F).Nonempty) :
    ∃ H : Bool → SimplicialComplex ℝ V3, ∀ i,
      H i ≤ G ∧ (H i).faces.Finite ∧
      (H i).space = Q '' (N i ∩ F) ∧ N i ∩ F ⊆ Q.source ∧
      asa (H i).space ∧
      (∀ a ∈ (H i).faces, a.card ≤ 2) ∧
      (∀ v : (H i).vertices,
        ((H i).lJ.pZ.neighborSet v).ncard = 2) ∧
      Nat.card (ConnectedComponents (H i).space) < Nat.card (ConnectedComponents G.space) ∧
      ∀ w ∈ (H i).space, ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ C : Qa V3 C3,
          w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧
          (∀ z ∈ C.source, Q.symm z ∈ interior R) ∧ C w = 0 ∧
          k7 C C.source ∧
          k7 C.symm C.target ∧
          (∀ x ∈ C.source, Q.symm x ∈ N i ↔ (C x).2 = 0) ∧
          ∀ x ∈ C.source, Q.symm x ∈ F ↔ (C x).1.1 = 0 := by
  classical
  have aKY (i : Bool) : Disjoint (N i) (N (!i)) := by
    cases i
    · exact hdis
    · exact hdis.symm
  have eB8 {x : X} (hx : x ∈ F) : x ∉ U := fun h => disjoint_left.mp hUF h hx
  have hcov : (N false ∩ F) ∪ (N true ∩ F) = S ∩ F := by
    ext x
    constructor
    · rintro (⟨hx,hf⟩ | ⟨hx,hf⟩)
      · exact ⟨(abY.subset ⟨Or.inl hx,eB8 hf⟩).1,hf⟩
      · exact ⟨(abY.subset ⟨Or.inr hx,eB8 hf⟩).1,hf⟩
    · rintro ⟨hx,hf⟩
      rcases (abY.symm.subset ⟨hx,eB8 hf⟩).1 with h | h
      · exact Or.inl ⟨h,hf⟩
      · exact Or.inr ⟨h,hf⟩
  have hsub (i : Bool) : N i ∩ F ⊆ S ∩ F := by
    cases i
    · exact subset_union_left.trans hcov.subset
    · exact subset_union_right.trans hcov.subset
  have hNQ (i : Bool) : N i ∩ F ⊆ Q.source := (hsub i).trans hCQ
  have hGT : G.space ⊆ Q.target := by
    rw [hGs]
    rintro _ ⟨x,hx,rfl⟩
    exact Q.map_source (hCQ hx)
  have a5u : Q.symm '' G.space = S ∩ F := by
    rw [hGs]
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      simpa only [Q.left_inv (hCQ hy)] using hy
    · intro hx
      exact ⟨Q x,⟨x,hx,rfl⟩,Q.left_inv (hCQ hx)⟩
  have hcover (i : Bool) : Q.symm '' G.space ⊆ N i ∪ N (!i) := by
    rw [a5u,←hcov]
    cases i <;> rintro x (hx | hx)
    · exact Or.inl hx.1
    · exact Or.inr hx.1
    · exact Or.inr hx.1
    · exact Or.inl hx.1
  choose H hHG hH hHs afyo mIS using fun i =>
    G.mIT hG Q.symm
      (Q.symm.continuousOn.mono hGT) (spheres i).isCompact.isClosed
      (spheres (!i)).isCompact.isClosed (aKY i) (hcover i)
  have kek (i : Bool) : (H i).space = Q '' (N i ∩ F) := by
    rw [hHs i]
    ext z
    constructor
    · rintro ⟨hz,hzi⟩
      obtain ⟨x,hx,hxz⟩ := hGs.subset hz
      subst z
      simp only [mem_preimage,Q.left_inv (hCQ hx)] at hzi
      exact ⟨x,⟨hzi,hx.2⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hGs.symm.subset ⟨x,hsub i hx,rfl⟩,by
        simpa only [mem_preimage,Q.left_inv (hNQ i hx)] using hx.1⟩
  have hHC (i : Bool) : Qc (H i).space := (H i).adC (hH i)
  have qRW : Disjoint (H false).space (H true).space := by
    rw [hHs false,hHs true]
    exact disjoint_left.mpr (fun z hz hz' => disjoint_left.mp hdis hz.2 hz'.2)
  have qRX : (H false).space ∪ (H true).space = G.space := by
    rw [kek false,kek true,← image_union,hcov,hGs]
  have hHp := (qRX.symm ▸ hpres).iOm (hHC false).isClosed (hHC true).isClosed qRW
  have hHP (i : Bool) : asa (H i).space := by
    cases i
    · exact hHp.1
    · exact hHp.2
  have hpos (i : Bool) : 0 < Nat.card (ConnectedComponents (H i).space) := by
    have hn' : (H i).space.Nonempty := by
      rw [kek i]
      exact (hne i).image Q
    have hh := qRF (hHP i)
    have hz : Nat.card (ConnectedComponents (H i).space) ≠ 0 :=
      fun h => hn'.ne_empty (hh.mp h)
    omega
  have hcount := qRG hpres
    (hHC false).isClosed (hHC true).isClosed qRW qRX
  refine ⟨H,fun i => ⟨hHG i,hH i,kek i,hNQ i,hHP i,
    fun a ha => hGc a (hHG i ha),fun v => (mIS i v).trans (hdegree _),?_,?_⟩⟩
  · cases i <;> have := hpos false <;> have := hpos true <;> omega
  · intro w hw O hO hwO
    have hwG := SimplicialComplex.zV (hHG i) hw
    have hwi : Q.symm w ∈ N i := by
      rw [hHs i] at hw
      exact hw.2
    have hwF : Q.symm w ∈ F := (a5u.subset ⟨w,hwG,rfl⟩).2
    let V := (U ∪ N (!i))ᶜ
    have hV : IsOpen V := (hU.union (spheres (!i)).isCompact.isClosed).isOpen_compl
    have hwV : Q.symm w ∈ V := by
      rintro (hu | hn)
      · exact eB8 hwF hu
      · exact disjoint_left.mp (aKY i) hwi hn
    obtain ⟨C,hwC,hCO,hCR,hC0,hC,hCi,hCS,hCF⟩ := mD w hwG
      (O ∩ (Q.target ∩ Q.symm ⁻¹' V)) (hO.inter (Q.symm.isOpen_inter_preimage hV))
      ⟨hwO,hGT hwG,hwV⟩
    refine ⟨C,hwC,fun z hz => ⟨(hCO hz).1.1,(hCO hz).2⟩,hCR,hC0,hC,hCi,?_,hCF⟩
    intro z hz
    have hzV := (hCO hz).1.2.2
    have hzU : Q.symm z ∉ U := fun h => hzV (Or.inl h)
    have hzN : Q.symm z ∉ N (!i) := fun h => hzV (Or.inr h)
    have hm : Q.symm z ∈ N i ↔ Q.symm z ∈ S := by
      have hh : Q.symm z ∈ N false ∪ N true ↔ Q.symm z ∈ S := by
        constructor
        · intro hn
          exact (abY.subset ⟨hn,hzU⟩).1
        · intro hs
          exact (abY.symm.subset ⟨hs,hzU⟩).1
      cases i <;> simp only [Bool.not_false,Bool.not_true] at hzN ⊢ <;>
        simp only [mem_union] at hh <;> tauto
    exact hm.trans (hCS z hz)
theorem uY.aaDw
    {X α : Type*} [MetricSpace X]
    {e : α → OpenPartialHomeomorph X V3} {R W S F : Set X} {j : (Fin 2 → ℝ) → X}
    (P : uY e W j) (he : j3 e R) (hR : IsCompact R)
    (s : oG e S) (hSR : S ⊆ interior R)
    (hn : ¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B S))
    (hUR : P.wR ⊆ interior R) (hUF : Disjoint P.wR F)
    (ret : Bool → Set X) (bDT : ∀ i, ret i ⊆ S)
    (coN : ∀ i, ret i ∩ P.wR = P.aw0 i)
    (cLw : ∀ i, (ret i \ P.adB i).Nonempty)
    (hcover : (ret false ∪ ret true) ∪
      P.map '' (sphere (0 : Fin 2 → ℝ) 1 ×ˢ Icc (-(1/2 : ℝ)) (1/2)) = S)
    (spheres : ∀ i, oG e (ret i ∪ P.adB i))
    (hdis : Disjoint (ret false ∪ P.adB false) (ret true ∪ P.adB true))
    (abY : ((ret false ∪ P.adB false) ∪ (ret true ∪ P.adB true)) \
      P.wR = S \ P.wR)
    (Q : OpenPartialHomeomorph X V3) (G : SimplicialComplex ℝ V3)
    (hCQ : S ∩ F ⊆ Q.source)
    (hG : G.faces.Finite) (hGs : G.space = Q '' (S ∩ F))
    (hpres : asa G.space)
    (hGc : ∀ a ∈ G.faces, a.card ≤ 2)
    (hdegree : ∀ v : G.vertices,
      (G.lJ.pZ.neighborSet v).ncard = 2)
    (mD : ∀ w ∈ G.space, ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ C : OpenPartialHomeomorph V3 C3,
        w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧
        (∀ z ∈ C.source, Q.symm z ∈ interior R) ∧ C w = 0 ∧
        k7 C C.source ∧
        k7 C.symm C.target ∧
        (∀ x ∈ C.source, Q.symm x ∈ S ↔ (C x).2 = 0) ∧
        ∀ x ∈ C.source, Q.symm x ∈ F ↔ (C x).1.1 = 0)
    (hne : ∀ i, ((ret i ∪ P.adB i) ∩ F).Nonempty) :
    ∃ (i : Bool) (H : SimplicialComplex ℝ V3),
      let N := ret i ∪ P.adB i
      Nonempty (oG e N) ∧ N ⊆ interior R ∧
      (¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B N)) ∧
      N ∩ F ⊆ Q.source ∧ H.faces.Finite ∧ H.space = Q '' (N ∩ F) ∧
      asa H.space ∧
      (∀ a ∈ H.faces, a.card ≤ 2) ∧
      (∀ v : H.vertices, (H.lJ.pZ.neighborSet v).ncard = 2) ∧
      Nat.card (ConnectedComponents H.space) < Nat.card (ConnectedComponents G.space) ∧
      ∀ w ∈ H.space, ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ C : OpenPartialHomeomorph V3 C3,
          w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧
          (∀ z ∈ C.source, Q.symm z ∈ interior R) ∧ C w = 0 ∧
          k7 C C.source ∧
          k7 C.symm C.target ∧
          (∀ x ∈ C.source, Q.symm x ∈ N ↔ (C x).2 = 0) ∧
          ∀ x ∈ C.source, Q.symm x ∈ F ↔ (C x).1.1 = 0 := by
  classical
  have ajQ : ∃ i, ¬ ∃ B, B ⊆ R ∧
      Nonempty (adW e B (ret i ∪ P.adB i)) := by
    by_contra h
    push Not at h
    exact hn (P.qRY he hR s hSR hUR
      ret bDT coN cLw hcover spheres hdis h)
  obtain ⟨H,hH⟩ := aaDv Q G
    (fun i => ret i ∪ P.adB i) spheres
    (P.brI (by norm_num : (1/2 : ℝ) ≤ 1)).isClosed
    hUF hdis abY hCQ hG hGs hpres hGc hdegree mD hne
  obtain ⟨i,hni⟩ := ajQ
  obtain ⟨_,hHi,hHs,hNQ,hHp,hHc,hHd,hlt,hHC⟩ := hH i
  have cv1 : P.adB i ⊆ P.wR := by
    apply subset_trans _ P.b7y
    rw [P.aZb]
    cases i
    · exact subset_union_left
    · exact subset_union_right
  exact ⟨i,H i,⟨spheres i⟩,union_subset ((bDT i).trans hSR) (cv1.trans hUR),
    hni,hNQ,hHi,hHs,hHp,hHc,hHd,hlt,hHC⟩
theorem uY.aaDx
    {X α : Type*} [Ql X]
    {e : α → Qa X V3} {R W S F D : Set X} {j : (Fin 2 → ℝ) → X}
    (P : uY e W j) (he : j3 e R) (hR : Qc R)
    (s : oG e S) (hSR : S ⊆ interior R)
    (hn : ¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B S))
    (hUR : P.wR ⊆ interior R) (hUF : Disjoint P.wR F)
    (ret : Bool → Set X) (bDT : ∀ i, ret i ⊆ S)
    (coN : ∀ i, ret i ∩ P.wR = P.aw0 i)
    (cLw : ∀ i, (ret i \ P.adB i).Nonempty)
    (hcover : (ret false ∪ ret true) ∪
      P.map '' (sphere (0 : Fin 2 → ℝ) 1 ×ˢ Icc (-(1/2 : ℝ)) (1/2)) = S)
    (spheres : ∀ i, oG e (ret i ∪ P.adB i))
    (hdis : Disjoint (ret false ∪ P.adB false) (ret true ∪ P.adB true))
    (abY : ((ret false ∪ P.adB false) ∪ (ret true ∪ P.adB true)) \
      P.wR = S \ P.wR)
    (Q : Qa X V3) (G : SimplicialComplex ℝ V3)
    (hCQ : S ∩ F ⊆ Q.source)
    (hG : G.faces.Finite) (hGs : G.space = Q '' (S ∩ F))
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
        ∀ x ∈ C.source, Q.symm x ∈ F ↔ (C x).1.1 = 0)
    (hDQ : D ⊆ Q.source)
    (hQ : ∀ a, (e a).symm.trans Q ∈ jz V3)
    (hmin : ∀ d : Set X × Qa X V3 × SimplicialComplex ℝ V3,
      (Nonempty (oG e d.1) ∧ d.1 ⊆ interior R ∧
        (¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B d.1)) ∧
        D ⊆ d.2.1.source ∧
        (∀ a, (e a).symm.trans d.2.1 ∈ jz V3) ∧
        d.1 ∩ F ⊆ d.2.1.source ∧
        d.2.2.faces.Finite ∧ d.2.2.space = d.2.1 '' (d.1 ∩ F) ∧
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
            ∀ x ∈ C.source, d.2.1.symm x ∈ F ↔ (C x).1.1 = 0) →
      Nat.card (ConnectedComponents G.space) ≤
        Nat.card (ConnectedComponents d.2.2.space)) :
    ¬ ∀ i, ((ret i ∪ P.adB i) ∩ F).Nonempty := by
  intro hne
  obtain ⟨i,H,hs,hNR,hnN,hNQ,hH,hHs,hHp,hHc,hHd,hlt,hHC⟩ :=
    P.aaDw he hR s hSR hn hUR hUF
      ret bDT coN cLw hcover spheres hdis abY
      Q G hCQ hG hGs hpres hGc hdegree mD hne
  exact (Nat.not_le_of_gt hlt) (hmin (ret i ∪ P.adB i,Q,H)
    ⟨hs,hNR,hnN,hDQ,hQ,hNQ,hH,hHs,hHp,hHc,hHd,hHC⟩)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 800000
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem uY.aaGp
    {X α : Type*} [Ql X]
    {e : α → Qa X V3} {R S E : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e S)
    (hE : IsClosed E) {d q : Set V3} (hd : c8 P2 d q)
    (hdS : d ⊆ Sphere) (b : Bool) (hqr : s.map '' q = P.aw0 b)
    (kO : Disjoint (s.map '' d) (frontier E))
    (sW : P.map '' (Rim ×ˢ J) ⊆ S ∩ interior E) :
    ∃ gamma : C(Rim, ↥(S ∩ interior E)),
      (∀ z : Rim, (gamma z : X) = P.map (z,0)) ∧ gamma.Nullhomotopic := by
  classical
  let t : ℝ := if b then 1/2 else -(1/2)
  have htJ : t ∈ J := by cases b <;> norm_num [t]
  have bDT : s.map '' d ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    rw [s.map_eq ⟨z,hdS hz⟩]
    exact (s.parametrization ⟨z,hdS hz⟩).property
  have hc : Qn s.map d := s.afd.continuousOn.mono hdS
  have hret : s.map '' d ⊆ interior E := by
    rcases e1f hE
      (hd.isConnected.isPreconnected.image s.map hc) kO with hin | hout
    · exact hin
    · have hone : (1 : V2) ∈ Rim := by simp
      have hr : P.map ((1 : V2),t) ∈ s.map '' d := by
        apply image_mono hd.1
        exact hqr.symm.subset ⟨((1 : V2),t),⟨hone,rfl⟩,rfl⟩
      exact (hout hr (interior_subset (sW ⟨((1 : V2),t),⟨hone,htJ⟩,rfl⟩).2)).elim
  have aaGq : s.map '' d ⊆ S ∩ interior E := fun x hx => ⟨bDT hx,hret hx⟩
  let f : C(d,↥(S ∩ interior E)) := ⟨fun z => ⟨s.map z,aaGq ⟨z,z.property,rfl⟩⟩,
    hc.domRestrict.subtype_mk _⟩
  have hsi : InjOn s.map d := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hdS hx⟩,s.map_eq ⟨y,hdS hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  let : CompactSpace d := isCompact_iff_compactSpace.mp hd.isCompact
  let H : d ≃ₜ (s.map '' d) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn s.map d hsi) (hc.domRestrict.subtype_mk _)
  have hH (z : d) : (H z : X) = s.map z := rfl
  have hPL : Qn P.map (Disk ×ˢ Icc (-1 : ℝ) 1) := P.polyhedral.continuousOn
  have cQ : Rim ×ˢ J ⊆ Disk ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨z,u⟩ ⟨hz,hu⟩
    exact ⟨sphere_subset_closedBall hz,by constructor <;> linarith [hu.1,hu.2]⟩
  have ao4 : Qo (fun z : Rim => P.map (z,t)) :=
    hPL.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun z => cQ ⟨z.property,htJ⟩)
  have aaGr (z : Rim) : P.map (z,t) ∈ s.map '' d :=
    image_mono hd.1 (hqr.symm.subset ⟨((z : V2),t),⟨z.property,rfl⟩,rfl⟩)
  let mJw : C(Rim,s.map '' d) :=
    ⟨fun z => ⟨P.map (z,t),aaGr z⟩,ao4.subtype_mk _⟩
  let lift : C(Rim,d) := (⟨H.symm,H.symm.continuous⟩ : C(_,d)).comp mJw
  let endpoint : C(Rim,↥(S ∩ interior E)) :=
    ⟨fun z => ⟨P.map (z,t),sW ⟨((z : V2),t),⟨z.property,htJ⟩,rfl⟩⟩,
      ao4.subtype_mk _⟩
  have heq : f.comp lift = endpoint := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact (hH (H.symm (mJw z))).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply (mJw z)))
  have aaGs : ContractibleSpace d := by
    obtain ⟨_,C,_,hcv,hne,HC,_,_⟩ := hd
    let : Nonempty C := ⟨⟨hne.some,interior_subset hne.some_mem⟩⟩
    let : ContractibleSpace C := hcv.contractibleSpace (hne.mono interior_subset)
    exact HC.contractibleSpace
  let := aaGs
  have aaGt : endpoint.Nullhomotopic := by
    rw [←heq]
    exact ((id_nullhomotopic d).comp_right f).comp_left lift
  have hzero : (0 : ℝ) ∈ J := by norm_num
  let gamma : C(Rim,↥(S ∩ interior E)) :=
    ⟨fun z => ⟨P.map (z,0),sW ⟨((z : V2),0),⟨z.property,hzero⟩,rfl⟩⟩,
      (hPL.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        (fun z => cQ ⟨z.property,hzero⟩)).subtype_mk _⟩
  have htime (u : unitInterval) : (u : ℝ) * t ∈ J := by
    cases b <;> dsimp [t] <;> constructor <;> nlinarith [u.property.1,u.property.2]
  let hom : gamma.Homotopy endpoint := {
    toFun := fun z => ⟨P.map ((z.2 : V2),(z.1 : ℝ)*t),
      sW ⟨((z.2 : V2),(z.1 : ℝ)*t),⟨z.2.property,htime z.1⟩,rfl⟩⟩
    continuous_toFun := (hPL.comp_continuous
      ((continuous_subtype_val.comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_fst).mul_const t))
      (fun z => cQ ⟨z.2.property,htime z.1⟩)).subtype_mk _
    map_zero_left := fun z => by apply Subtype.ext; simp [gamma]
    map_one_left := fun z => by apply Subtype.ext; simp [endpoint] }
  obtain ⟨x,hx⟩ := aaGt
  exact ⟨gamma,fun _ => rfl,x,(show gamma.Homotopic endpoint from ⟨hom⟩).trans hx⟩
theorem qSA
    {A : Set P2} {n : ℕ} (P : Polygon P2 (n+3))
    (hP : P.vH) (hPi : Function.Injective P)
    (gamma : C(Rim,A)) (kN : Function.Injective gamma)
    (himage : range (fun z => (gamma z : P2)) = P.boundary ℝ)
    (aag : gamma.Nullhomotopic) : closure P.inside ⊆ A := by
  classical
  let Plane := Qd ℝ (Fin 2)
  let a : P2 ≃L[ℝ] Plane := ContinuousLinearEquiv.ofFinrankEq (by simp [Plane])
  let c : V2 ≃L[ℝ] Plane := ContinuousLinearEquiv.ofFinrankEq (by simp [Plane])
  let H := Poincare.Topology.b8J c
  obtain ⟨g,hg⟩ := aag.egF gamma
  let G : C(Disk,Plane) :=
    ⟨fun z => a (g z : P2),a.continuous.comp (continuous_subtype_val.comp g.continuous)⟩
  let inc : C(sphere (0 : Plane) 1,Disk) :=
    ⟨fun z => ⟨H.symm z,sphere_subset_closedBall (H.symm z).property⟩,
      (continuous_subtype_val.comp H.symm.continuous).subtype_mk _⟩
  let r : C(sphere (0 : Plane) 1,Plane) :=
    ⟨fun z => a (gamma (H.symm z) : P2),
      a.continuous.comp (continuous_subtype_val.comp (gamma.continuous.comp H.symm.continuous))⟩
  have hr : Function.Injective r := by
    intro x y hxy
    exact H.symm.injective (kN (Subtype.ext (a.injective hxy)))
  have hrange : range r = a '' P.boundary ℝ := by
    rw [←himage]
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨gamma (H.symm z),⟨H.symm z,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      exact ⟨H z,by simp [r]⟩
  have hUb : Bornology.IsBounded (a '' P.inside) :=
    ((P.iNp hP hPi).image a.continuous).isBounded.subset
      (image_mono subset_closure)
  have cW : frontier (a '' P.inside) = range r := by
    rw [hrange]
    exact (a.toHomeomorph.image_frontier P.inside).symm.trans
      (congrArg (fun Z : Set P2 => a '' Z) (P.aDc hP hPi))
  have aAc := aaGu G r hr inc
    (fun z => congrArg (fun x : A => a (x : P2)) (hg (H.symm z))) hUb cW
  have hin : P.inside ⊆ A := by
    intro x hx
    obtain ⟨z,hz⟩ := aAc ⟨x,hx,rfl⟩
    have hv : (g z : P2) = x := a.injective hz
    exact hv ▸ (g z).property
  rw [closure_eq_self_union_frontier,P.aDc hP hPi]
  apply union_subset hin
  intro x hx
  obtain ⟨z,rfl⟩ := himage.symm.subset hx
  exact (gamma z).property
theorem uY.aaGv
    {X α : Type*} [Ql X]
    {e : α → Qa X V3} {R S E : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e S)
    (hE : IsClosed E) {d q : Set V3} (hd : c8 P2 d q)
    (hdS : d ⊆ Sphere) (b : Bool) (hqr : s.map '' q = P.aw0 b)
    (sW : P.map '' (Rim ×ˢ J) ⊆ S ∩ interior E)
    {A B : Set P2} (hA : Qc A) (p : P2 → X)
    (hp : Qn p A) (hpi : InjOn p A) (hps : p '' A = S ∩ E)
    (kZ : ∀ z ∈ A, p z ∈ frontier E ↔ z ∈ B)
    {n : ℕ} (L : Polygon P2 (n+3)) (hL : L.vH)
    (hLi : Function.Injective L) (hLA : L.boundary ℝ ⊆ interior A)
    (hcenter : p '' L.boundary ℝ = P.map '' (Rim ×ˢ {(0 : ℝ)}))
    (mJx : ¬ closure L.inside ⊆ interior A \ B) :
    ((s.map '' d) ∩ frontier E).Nonempty := by
  classical
  by_contra hn
  have kO : Disjoint (s.map '' d) (frontier E) :=
    disjoint_left.mpr (fun x hx hf => hn ⟨x,hx,hf⟩)
  obtain ⟨gamma,kN,aag⟩ :=
    P.aaGp s hE hd hdS b hqr kO sW
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let H : A ≃ₜ ↥(S ∩ E) :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn p A hpi)
      (hp.domRestrict.subtype_mk _)).trans (Homeomorph.setCongr hps)
  have hH (z : A) : (H z : X) = p z := rfl
  let inc : C(↥(S ∩ interior E),↥(S ∩ E)) :=
    ContinuousMap.inclusion (inter_subset_inter_right S interior_subset)
  have hv (y : ↥(S ∩ interior E)) : p (H.symm (inc y)) = (y : X) :=
    (hH (H.symm (inc y))).symm.trans (congrArg Subtype.val (H.apply_symm_apply (inc y)))
  have aaGw (y : ↥(S ∩ interior E)) : (H.symm (inc y) : P2) ∉ B := by
    intro hb
    have hf := (kZ _ (H.symm (inc y)).property).mpr hb
    rw [hv y] at hf
    exact hf.2 y.property.2
  let back : C(↥(S ∩ interior E),↥(A \ B)) :=
    ⟨fun y => ⟨H.symm (inc y), (H.symm (inc y)).property,aaGw y⟩,
      (continuous_subtype_val.comp (H.symm.continuous.comp inc.continuous)).subtype_mk _⟩
  have wL (y : ↥(S ∩ interior E)) : p (back y) = (y : X) := hv y
  let delta : C(Rim,↥(A \ B)) := back.comp gamma
  have hval (z : Rim) : p (delta z) = P.map (z,0) :=
    (wL (gamma z)).trans (kN z)
  have hdi : Function.Injective delta := by
    intro x y hxy
    have heq : P.map ((x : V2),0) = P.map ((y : V2),0) :=
      (hval x).symm.trans ((congrArg (fun z : ↥(A \ B) => p z) hxy).trans (hval y))
    have hh := P.injective ⟨sphere_subset_closedBall x.property,by norm_num⟩
      ⟨sphere_subset_closedBall y.property,by norm_num⟩ heq
    exact Subtype.ext (congrArg Prod.fst hh)
  have hds : range (fun z => (delta z : P2)) = L.boundary ℝ := by
    apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      obtain ⟨w,hw,heq⟩ := hcenter.symm.subset
        (show P.map ((z : V2),0) ∈ P.map '' (Rim ×ˢ {(0 : ℝ)}) from
          ⟨((z : V2),0),⟨z.property,rfl⟩,rfl⟩)
      have hh := hpi (interior_subset (hLA hw)) (delta z).property.1 (heq.trans (hval z).symm)
      change (delta z : P2) ∈ L.boundary ℝ
      rw [←hh]
      exact hw
    · intro x hx
      obtain ⟨⟨z,t⟩,⟨hz,ht⟩,heq⟩ := hcenter.subset ⟨x,hx,rfl⟩
      have ht0 : t = 0 := ht
      subst t
      refine ⟨⟨z,hz⟩,?_⟩
      exact hpi (delta ⟨z,hz⟩).property.1 (interior_subset (hLA hx))
        ((hval ⟨z,hz⟩).trans heq)
  have aAc : closure L.inside ⊆ A \ B :=
    qSA L hL hLi delta hdi hds
      (aag.comp_right back)
  apply mJx
  intro x hx
  refine ⟨?_,(aAc hx).2⟩
  rw [closure_eq_self_union_frontier,L.aDc hL hLi] at hx
  rcases hx with hi | hb
  · exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset ((L.aP6 hL hLi).mem_nhds hi)
        (fun y hy => (aAc (subset_closure hy)).1))
  · exact hLA hb
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY
theorem aiV.aaF6
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) (Fin 3 → ℝ)}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ {B : Set X} (a : sphere (0 : ι → ℝ) 1),
    let A := {x : X | x ∈ E ∩ frontier R ∧ x.1 = a.val}
    ∀ (H : (sphere (0 : Fin 2 → ℝ) 1 × unitInterval) ≃ₜ B)
      (F : C(↥(A ∪ B),(κ → ℝ) ⧸ L.toAddSubgroup))
      (v : C(sphere (0 : Fin 2 → ℝ) 1,κ → ℝ)),
      Function.Injective v → (∀ y, ‖v y‖ = (3/2 : ℝ)) →
      (∀ x : A, F ⟨x,Or.inl x.property⟩ = x.val.2) →
      (∀ z, F ⟨H z,Or.inr (H z).property⟩ =
        QuotientAddGroup.mk ((1 - (z.2 : ℝ) / 2) • v z.1)) →
      range F = ((QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
        Metric.ball 0 (3/4))ᶜ := by
  intro X R E B a A H F v hvi hvn hFA hFB
  have hv := qRT (by omega : Fintype.card κ = 2)
    (by norm_num : (0 : ℝ) < 3/2) v hvi hvn
  have hrad := aaDp (by norm_num : (0 : ℝ) < 3/2) v hv
  have hqi := b.dIf (by omega)
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rcases x.property with hx | hx
    · have hval := hFA ⟨x,hx⟩
      change F x = x.val.2 at hval
      rw [hval]
      exact fun hh => b.keC he hdim hi hx.1
        ((image_mono (Metric.ball_subset_ball (by norm_num : (3/4 : ℝ) ≤ 3/2))) hh)
    · let z := H.symm ⟨x,hx⟩
      have hval : F x = QuotientAddGroup.mk ((1 - (z.2 : ℝ) / 2) • v z.1) := by
        have hh := hFB z
        simpa [z] using hh
      rw [hval]
      have hz := hrad.subset (mem_range_self z)
      rintro ⟨w,hw,hwq⟩
      have aap := hqi (mem_closedBall_zero_iff.mpr (by
        have hh := mem_ball_zero_iff.mp hw; linarith)) (mem_closedBall_zero_iff.mpr hz.2) hwq
      have hh := mem_ball_zero_iff.mp hw
      rw [aap] at hh
      norm_num at hz
      linarith [hz.1]
  · intro hy
    by_cases aPA : y ∈ (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
        Metric.ball 0 (3/2)
    · obtain ⟨w,hw,rfl⟩ := aPA
      have ftM : (3/4 : ℝ) ≤ ‖w‖ := by
        by_contra hn
        exact hy ⟨w,mem_ball_zero_iff.mpr (lt_of_not_ge hn),rfl⟩
      obtain ⟨z,hz⟩ := hrad.symm.subset
        (show (3/2 : ℝ) / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 3/2 by
          constructor <;> linarith [mem_ball_zero_iff.mp hw])
      exact ⟨⟨H z,Or.inr (H z).property⟩,(hFB z).trans (congrArg QuotientAddGroup.mk hz)⟩
    · have hf : (a.val,y) ∈ frontier R := by
        change (a.val,y) ∈ frontier (closedBall (0 : ι → ℝ) 1 ×ˢ
          (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup)))
        rw [frontier_prod_univ_eq,frontier_closedBall _ one_ne_zero]
        exact ⟨a.property,mem_univ _⟩
      have hE := b.keD he hdim hi hf aPA
      let x : A := ⟨(a.val,y),⟨⟨hE,hf⟩,rfl⟩⟩
      exact ⟨⟨x,Or.inl x.property⟩,hFA x⟩
theorem aiV.aaF7
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) (Fin 3 → ℝ)}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ {B : Set X}, IsClosed B → B ⊆ E ∩ D →
    ∀ H : ((sphere (0 : Fin 2 → ℝ) 1) × unitInterval) ≃ₜ B,
    (∀ z, (H z : X) ∈ frontier R ↔ (z.2 : ℝ) = 0) →
    ∃ a : sphere (0 : ι → ℝ) 1,
      let A := {x : X | x ∈ E ∩ frontier R ∧ x.1 = a.val}
      ∃ F : C(↥(A ∪ B),(κ → ℝ) ⧸ L.toAddSubgroup), Function.Injective F ∧
        (∀ x : A, F ⟨x,Or.inl x.property⟩ = x.val.2) ∧
        (∀ z, F ⟨H z,Or.inr (H z).property⟩ ∈
          (QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
            Metric.ball 0 (3/2) ↔ (z.2 : ℝ) ≠ 0) ∧
        F.Homotopic ⟨fun x => x.val.2,continuous_snd.comp continuous_subtype_val⟩ ∧
        (∀ y, (H (y,0) : X).1 = a.val) ∧
        ∃ v : C((sphere (0 : Fin 2 → ℝ) 1),κ → ℝ), Function.Injective v ∧ (∀ y, ‖v y‖ = (3/2 : ℝ)) ∧
          (∀ y, (QuotientAddGroup.mk (v y) : (κ → ℝ) ⧸ L.toAddSubgroup) =
            (H (y,0) : X).2) ∧
          (∀ z, F ⟨H z,Or.inr (H z).property⟩ =
            QuotientAddGroup.mk ((1 - (z.2 : ℝ)/2) • v z.1)) ∧
          range F = ((QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
            Metric.ball 0 (3/4))ᶜ := by
  intro X R E B hB hBE H hHr
  let CY := sphere (0 : Fin 2 → ℝ) 1
  let : ConnectedSpace CY := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [←Module.finrank_eq_rank];simp) (0 : Fin 2 → ℝ) zero_le_one)
  let : Nonempty CY := (NormedSpace.sphere_nonempty.mpr zero_le_one :
    (sphere (0 : Fin 2 → ℝ) 1).Nonempty).to_subtype
  obtain ⟨a,F,hFi,hFA,bpQ,dgv,ha,v,hvi,hvn,hv,hFB⟩ :=
    b.aaF8 he hdim hi hB hBE H hHr
  exact ⟨a,F,hFi,hFA,bpQ,dgv,ha,v,hvi,hvn,hv,hFB,
    b.aaF6 he hdim hi a H F v hvi hvn hFA hFB⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY
local notation "I" => Icc (0 : ℝ) 1
theorem aaDX
    {Y V : Type*} [Qb Y] [CompactSpace Y]
    [Qe V] [Qi ℝ V]
    (v : C(Y,V)) (hvi : Function.Injective v)
    (hvn : ∀ y,‖v y‖ = 3/2) (hvr : range v = sphere (0 : V) (3/2)) :
    ∃ r : C({z : V // 3/4 ≤ ‖z‖},Y × I),
      ∀ (y : Y) (t : I) (hz : 3/4 ≤ ‖(1-(t : ℝ)/2) • v y‖),
        r ⟨(1-(t : ℝ)/2) • v y,hz⟩ = (y,t) := by
  let f : Y → sphere (0 : V) (3/2) := fun y => ⟨v y,mem_sphere_zero_iff_norm.mpr (hvn y)⟩
  have hfc : Qo f := v.continuous.subtype_mk _
  have hfi : Function.Injective f := fun y z hh => hvi (congrArg Subtype.val hh)
  have hfs : Function.Surjective f := by
    intro z
    obtain ⟨y,hy⟩ := hvr.symm.subset z.property
    exact ⟨y,Subtype.ext hy⟩
  let H := hfc.isClosedEmbedding hfi |>.isEmbedding.toHomeomorphOfSurjective hfs
  let A := {z : V // 3/4 ≤ ‖z‖}
  have hne (z : A) : ‖(z : V)‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) z.property)
  let normalize : A → sphere (0 : V) (3/2) := fun z =>
    ⟨((3/2 : ℝ)/‖(z : V)‖) • z,by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by positivity),div_mul_cancel₀ _ (hne z)]⟩
  have aaDY : Qo normalize := by
    apply Continuous.subtype_mk
    exact (continuous_const.div (continuous_norm.comp continuous_subtype_val) hne).smul
      continuous_subtype_val
  let height : A → I := fun z => ⟨max 0 (min 1 (2-(4/3 : ℝ)*‖(z : V)‖)),
    le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have aaDZ : Qo height := by
    apply Continuous.subtype_mk
    fun_prop
  let r : C(A,Y × I) := ⟨fun z => (H.symm (normalize z),height z),
    (H.symm.continuous.comp aaDY).prodMk aaDZ⟩
  refine ⟨r,?_⟩
  intro y t hz
  let z : A := ⟨(1-(t : ℝ)/2) • v y,hz⟩
  have hcoef : 0 < 1-(t : ℝ)/2 := by linarith [t.property.2]
  have hn : ‖(z : V)‖ = (1-(t : ℝ)/2)*(3/2) := by
    change ‖(1-(t : ℝ)/2) • v y‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hcoef,hvn]
  apply Prod.ext
  · change H.symm (normalize z) = y
    apply H.injective
    rw [H.apply_symm_apply]
    apply Subtype.ext
    change ((3/2 : ℝ)/‖(z : V)‖) • ((1-(t : ℝ)/2) • v y) = v y
    rw [smul_smul,hn]
    have hscalar : (3/2 : ℝ)/((1-(t : ℝ)/2)*(3/2))*(1-(t : ℝ)/2) = 1 := by
      field_simp [show (2 : ℝ)-(t : ℝ) ≠ 0 by linarith [t.property.2]]
    rw [hscalar,one_smul]
  · apply Subtype.ext
    change max 0 (min 1 (2-(4/3 : ℝ)*‖(z : V)‖)) = (t : ℝ)
    rw [hn]
    have heq : 2-(4/3 : ℝ)*((1-(t : ℝ)/2)*(3/2)) = (t : ℝ) := by ring
    rw [heq,min_eq_right t.property.2,max_eq_right t.property.1]
theorem aaD0
    {X κ : Type*} [Qb X] [T2Space X] [Fintype κ]
    (hκ : Fintype.card κ = 2) (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
    {End B : Set X} (hBE : B ⊆ End)
    (F : C(End,(κ → ℝ) ⧸ L.toAddSubgroup)) (hFi : Function.Injective F)
    (kO : ∀ x : End,F x ∉ QuotientAddGroup.mk '' ball (0 : κ → ℝ) (3/4))
    (H : (sphere (0 : Fin 2 → ℝ) 1) × I ≃ₜ B)
    (v : C(sphere (0 : Fin 2 → ℝ) 1,κ → ℝ))
    (hvi : Function.Injective v) (hvn : ∀ y,‖v y‖ = 3/2)
    (hFB : ∀ z,F ⟨H z,hBE (H z).property⟩ =
      QuotientAddGroup.mk ((1-(z.2 : ℝ)/2) • v z.1))
    (j : C(closedBall (0 : Fin 2 → ℝ) 1,End)) (hji : Function.Injective j)
    (gamma : C(sphere (0 : Fin 2 → ℝ) 1,B))
    (kN : ∀ y, (⟨gamma y,hBE (gamma y).property⟩ : End) ∈ range j) :
    gamma.Nullhomotopic := by
  classical
  let Disk := closedBall (0 : Fin 2 → ℝ) 1
  let Circle := sphere (0 : Fin 2 → ℝ) 1
  let : ContractibleSpace Disk := contractibleSpace_closedBall zero_le_one
  let : LocallyPathConnectedSpace Disk := (convex_closedBall (0 : Fin 2 → ℝ) 1).locallyPathConnectedSpace
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : Qm Circle := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [←Module.finrank_eq_rank]; simp) (0 : Fin 2 → ℝ) zero_le_one)
  let J := (j.continuous.isClosedEmbedding hji).isEmbedding.toHomeomorph
  let mark : C(Circle,range j) := ⟨fun y => ⟨⟨gamma y,hBE (gamma y).property⟩,kN y⟩,
    ((continuous_subtype_val.comp gamma.continuous).subtype_mk _).subtype_mk _⟩
  let c : C(Circle,Disk) := (⟨J.symm,J.symm.continuous⟩ : C(range j,Disk)).comp mark
  have hc (y : Circle) : j (c y) = ⟨gamma y,hBE (gamma y).property⟩ :=
    congrArg Subtype.val (J.apply_symm_apply (mark y))
  let coord : C(Circle,Circle × I) := (⟨H.symm,H.symm.continuous⟩ : C(B,Circle × I)).comp gamma
  let radial : C(Circle,κ → ℝ) := ⟨fun y => (1-(coord y).2.val/2) • v (coord y).1,
    (continuous_const.sub ((continuous_subtype_val.comp (continuous_snd.comp coord.continuous)).div_const 2)).smul
      (v.continuous.comp (continuous_fst.comp coord.continuous))⟩
  have ads (y : Circle) : QuotientAddGroup.mk (radial y) = F (j (c y)) := by
    rw [hc]
    have hh := hFB (H.symm (gamma y))
    change QuotientAddGroup.mk ((1-((H.symm (gamma y)).2 : ℝ)/2) •
      v (H.symm (gamma y)).1) = _
    simpa only [H.apply_symm_apply] using hh.symm
  have hp := (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
    DiscreteTopology.isDiscrete).isCoveringMap
  let z0 : Disk := ⟨0,mem_closedBall_self zero_le_one⟩
  obtain ⟨w0,hw0⟩ := QuotientAddGroup.mk_surjective (F (j z0))
  obtain ⟨G,⟨_,hG⟩,_⟩ := hp.existsUnique_continuousMap_lifts (F.comp j) z0 w0 hw0
  have hGi : Function.Injective G := by
    intro x y hh
    apply hji
    apply hFi
    exact (congrFun hG x).symm.trans ((congrArg QuotientAddGroup.mk hh).trans (congrFun hG y))
  obtain ⟨K,_,hK,hmark⟩ := qR8
    L (F.comp j) G hGi (fun x => congrFun hG x) c radial ads
  have hKn (x : Disk) : 3/4 ≤ ‖K x‖ := by
    by_contra hn
    exact kO (j x) ⟨K x,mem_ball_zero_iff.mpr (lt_of_not_ge hn),hK x⟩
  obtain ⟨r,hr⟩ := aaDX v hvi hvn
    (qRT hκ (by norm_num) v hvi hvn)
  let k : C(Disk,{z : κ → ℝ // 3/4 ≤ ‖z‖}) := ⟨fun x => ⟨K x,hKn x⟩,K.continuous.subtype_mk _⟩
  let fill : C(Disk,B) := (⟨H,H.continuous⟩ : C(Circle × I,B)).comp (r.comp k)
  have aAc (y : Circle) : fill (c y) = gamma y := by
    change H (r (k (c y))) = gamma y
    have hval : k (c y) = ⟨radial y,by rw [←hmark y]; exact hKn (c y)⟩ :=
      Subtype.ext                       (hmark y)
    rw [hval]
    change H (r ⟨(1-(coord y).2.val/2) • v (coord y).1,_⟩) = gamma y
    rw [hr]
    exact H.apply_symm_apply _
  have heq : fill.comp c = gamma := ContinuousMap.ext aAc
  rw [←heq]
  exact ((id_nullhomotopic Disk).comp_right fill).comp_left c
theorem aaD1
    {X κ : Type*} [Qb X] [T2Space X] [Fintype κ]
    (hκ : Fintype.card κ = 2) (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
    {End B : Set X} (hBE : B ⊆ End)
    (F : C(End,(κ → ℝ) ⧸ L.toAddSubgroup)) (hFi : Function.Injective F)
    (kO : ∀ x : End,F x ∉ QuotientAddGroup.mk '' ball (0 : κ → ℝ) (3/4))
    (H : (sphere (0 : Fin 2 → ℝ) 1) × I ≃ₜ B)
    (v : C(sphere (0 : Fin 2 → ℝ) 1,κ → ℝ))
    (hvi : Function.Injective v) (hvn : ∀ y,‖v y‖ = 3/2)
    (hFB : ∀ z,F ⟨H z,hBE (H z).property⟩ =
      QuotientAddGroup.mk ((1-(z.2 : ℝ)/2) • v z.1))
    (j : C(closedBall (0 : Fin 2 → ℝ) 1,End)) (hji : Function.Injective j)
    (p : (ℝ × ℝ) → X)
    (hp : Qn p (wZ.m9 8 1))
    (hpi : InjOn p (wZ.m9 8 1))
    (mIV : B ⊆ p '' wZ.m9 8 1)
    {n : ℕ} (P : Polygon (ℝ × ℝ) (n+3))
    (hP : P.vH) (hPi : Function.Injective P)
    (ahb : ∀ x ∈ P.boundary ℝ,-1 < wZ.depth 8 x ∧ wZ.depth 8 x < 1)
    (beB : dO.aeD 8 1 ⊆ P.inside)
    (hPB : p '' P.boundary ℝ ⊆ B)
    (hPD : p '' P.boundary ℝ ⊆ (Subtype.val : End → X) '' range j) : False := by
  classical
  let Ann := wZ.m9 8 1
  let Circle := sphere (0 : Fin 2 → ℝ) 1
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let : CompactSpace Ann := dO.axd.compactSpace
  let f : Ann → X := fun z => p z
  have hfc : Qo f := hp.domRestrict
  have hfi : Function.Injective f := fun x y hh => Subtype.ext (hpi x.property y.property hh)
  let Q := (hfc.isClosedEmbedding hfi).isEmbedding.toHomeomorph
  have h6s (x : B) : (x : X) ∈ range f := by
    obtain ⟨z,hz,hzx⟩ := mIV x.property
    exact ⟨⟨z,hz⟩,hzx⟩
  let back : C(B,Ann) := (⟨Q.symm,Q.symm.continuous⟩ : C(range f,Ann)).comp
    ⟨fun x => ⟨x,h6s x⟩,continuous_subtype_val.subtype_mk _⟩
  have wL (x : B) : p (back x) = x := congrArg Subtype.val (Q.apply_symm_apply _)
  obtain ⟨gamma,a,hgi,ha,axv,hgd,hgr,hgm,anv⟩ :=
    mIW P hP hPi ahb beB
  have hgp (y : Circle) : p (gamma y) ∈ p '' P.boundary ℝ :=
    ⟨gamma y,(hgm _).mp (mem_range_self y),rfl⟩
  let g : C(Circle,B) := ⟨fun y => ⟨p (gamma y),hPB (hgp y)⟩,
    (hp.comp_continuous (continuous_subtype_val.comp gamma.continuous)
      (fun y => (gamma y).property)).subtype_mk _⟩
  have aEK (y : Circle) : (⟨g y,hBE (g y).property⟩ : End) ∈ range j := by
    obtain ⟨z,⟨w,hw⟩,hz⟩ := hPD (hgp y)
    exact ⟨w,Subtype.ext ((congrArg Subtype.val hw).trans hz)⟩
  have aag := aaD0 hκ L hBE
    F hFi kO H v hvi hvn hFB j hji g aEK
  have heq : back.comp g = gamma := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    exact hpi (back (g y)).property (gamma y).property (wL (g y))
  have aaD2 : gamma.Nullhomotopic := heq ▸ aag.comp_right back
  exact anv (Path.Homotopic.Quotient.eq.mpr
    (Path.Homotopic.gR3 aaD2 dO.acZ))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem ank.qO7
    {X E ι κ : Type*} [Ql X] [Finite κ]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E}
    {R Q₀ D : Set X} (O₀ S : κ → Set X)
    (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : Qc Q₀) (aVX : j3 e Q₀)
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
    (hR : Qc R) (he : j3 e R) (hSR : ∀ i, S i ⊆ interior R)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x)
    (i : κ) (hD : Qc D) (fsR : ∀ j, j ≠ i → Disjoint D (S j)) :
    ∃ (Q : Set X) (B : κ × Bool → Set X) (H : ∀ b, S b.1 ≃ₜ B b)
      (_sB : ∀ b, oG e (B b)) (O : κ → Set X)
      (W : ∀ j, (S j × unitInterval) ≃ₜ closure (O j)),
      Q₀ ⊆ Q ∧ ank e f Q ∧
      Q = R \ ⋃ j, O j ∧ Qc Q ∧ j3 e Q ∧
      (∀ j, IsOpen (O j) ∧ Qc (closure (O j)) ∧
        IsConnected (closure (O j)) ∧ closure (O j) ⊆ interior R) ∧
      Pairwise (fun j k => Disjoint (closure (O j)) (closure (O k))) ∧
      (∀ j, closure (O j) ∩ Q = B (j,false) ∪ B (j,true)) ∧
      Pairwise (fun b d => Disjoint (B b) (B d)) ∧
      (∀ b, B b ⊆ closure (O b.1)) ∧
      frontier Q = frontier R ∪ ⋃ b, B b ∧
      (∀ j x, (W j (x,0) : X) = H (j,false) x ∧
        (W j (x,1) : X) = H (j,true) x) ∧
      (∀ j x, (W j (x,⟨(1/2 : ℝ),by norm_num⟩) : X) = x) ∧
      (∀ j z, (W j z : X) ∈ O j ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ j z, (W j z : X) ∈ S j ↔ (z.2 : ℝ) = 1/2) ∧
      (∀ j, S j ⊆ closure (O j)) ∧
      (∀ j, closure (O j) ⊆ closure (O₀ j)) ∧
      ∀ j, j ≠ i → Disjoint D (closure (O j)) := by
  classical
  have dXG (j : κ) : S j ⊆ O₀ j := by
    intro x hx
    let z := (W₀ j).symm ⟨x,aQz j hx⟩
    have hz : (W₀ j z : X) = x := congrArg Subtype.val ((W₀ j).apply_symm_apply _)
    have ht := (aKi j z).mp (hz.symm ▸ hx)
    exact hz ▸ (aEU j z).mpr (by rw [ht]; norm_num)
  let U := (O₀ i ∪ Dᶜ) ∩ ⋃ j, O₀ j
  have hU : IsOpen U := ((hO₀ i).union hD.isClosed.isOpen_compl).inter (isOpen_iUnion hO₀)
  have hSU (j : κ) : S j ⊆ U := by
    intro x hx
    refine ⟨?_,mem_iUnion.mpr ⟨j,dXG j hx⟩⟩
    by_cases hji : j = i
    · exact Or.inl (hji ▸ dXG j hx)
    · exact Or.inr (fun h => disjoint_left.mp (fsR j hji) h hx)
  obtain ⟨Q,B,H,sB,O,W,hQQ,cVd,aoW,hQ,akn,hO,blM,hinc,avM,hBsub,cW,
      hW,hcenter,hopen,hS,hSC,_,_⟩ :=
    hno.aasf O₀ S W₀ a7a hQ₀ aVX hO₀ aYm a2c
      aEU aKi aQz B₀ sB₀ a3r a7b aJg sS hdis hR he hSR hU hSU
      L g hg hgi hreal
  have ake (j : κ) : closure (O j) ⊆ closure (O₀ j) := by
    have hcover : closure (O j) ⊆ ⋃ k, closure (O₀ k) := by
      intro x hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp ((hO j).2.2.2 hx).1.2
      exact mem_iUnion.mpr ⟨k,subset_closure hk⟩
    obtain ⟨k,hk,_⟩ := (hO j).2.2.1.cDW
      (fun k => closure (O₀ k)) (fun _ => isClosed_closure) a2c hcover
    obtain ⟨z,hz⟩ := (show (Metric.sphere (0 : V3) 1).Nonempty from
      NormedSpace.sphere_nonempty.mpr zero_le_one)
    let x : S j := (sS j).parametrization ⟨z,hz⟩
    have hkj : k = j := by
      by_contra hne
      exact disjoint_left.mp (a2c hne) (hk (hSC j x.property)) (aQz j x.property)
    exact hkj ▸ hk
  refine ⟨Q,B,H,sB,O,W,hQQ,cVd,aoW,hQ,akn,
    fun j => ⟨(hO j).1,(hO j).2.1,(hO j).2.2.1,
      (hO j).2.2.2.trans inter_subset_right⟩,
    blM,hinc,avM,hBsub,cW,hW,hcenter,hopen,hS,hSC,ake,?_⟩
  intro j hji
  apply disjoint_left.mpr
  intro x hxD xQ
  rcases ((hO j).2.2.2 xQ).1.1 with ajL | bYz
  · exact disjoint_left.mp (a2c hji) (ake j xQ) (subset_closure ajL)
  · exact bYz hxD
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem ank.aatK
    {X E ι ν μ : Type*} [Qb X] [T2Space X] [Finite ν] [Finite μ]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E} {R U : Set X}
    (hno : ank e f (R \ interior U))
    (hQ : Qc (R \ interior U)) (hPL : j3 e (R \ interior U))
    (B : ν → Set X) (sB : ∀ i, oG e (B i))
    (avM : Pairwise fun i j => Disjoint (B i) (B j))
    (cW : frontier (R \ interior U) = frontier R ∪ ⋃ i, B i)
    (hBR : ∀ i, B i ⊆ interior R)
    (hUc : IsConnected U) (hUR : U ⊆ R)
    (c : V3 × ℝ → X)
    (hc : e5 e c (Sphere ×ˢ Icc (-1 : ℝ) 1))
    (hci : InjOn c (Sphere ×ˢ Icc (-1 : ℝ) 1))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (c4q : MapsTo c (Sphere ×ˢ Icc (-δ) δ) (interior R))
    (hin : MapsTo c (Sphere ×ˢ Icc (-δ) 0) U)
    (mFb : MapsTo c (Sphere ×ˢ Ico (-δ) 0) (interior U))
    (hout : Disjoint (c '' (Sphere ×ˢ Ioc 0 δ)) U)
    (hopen : IsOpen (c '' (Sphere ×ˢ Ioo (-δ/12) (δ/12))))
    (hp : ∃ p ∈ U, p ∉ interior U ∧ p ∉ c '' (Sphere ×ˢ Icc (-δ) δ))
    (hQ' : Qc (R \ c '' (Sphere ×ˢ Ioo (-δ/12) (δ/12))))
    (c4s : j3 e (R \ c '' (Sphere ×ˢ Ioo (-δ/12) (δ/12))))
    (B' : μ → Set X) (sB' : ∀ i, oG e (B' i))
    (iNC : ∀ i, B' i ⊆ interior R)
    (arA : frontier (R \ c '' (Sphere ×ˢ Ioo (-δ/12) (δ/12))) =
      frontier R ∪ ⋃ i, B' i)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x) :
    ank e f
      (R \ c '' (Sphere ×ˢ Ioo (-δ/12) (δ/12))) := by
  obtain ⟨F,hfix,_,kcV,_,yI,_⟩ :=
    aar5 c hc hci hPL.compatible hδ hδ1
  have hi : Topology.IsEmbedding
      (fun z : (Sphere ×ˢ Icc (-1 : ℝ) 1 : Set (V3 × ℝ)) => c z) := by
    let : CompactSpace (Sphere ×ˢ Icc (-1 : ℝ) 1 : Set (V3 × ℝ)) :=
      isCompact_iff_compactSpace.mp ((isCompact_sphere (0 : V3) 1).prod isCompact_Icc)
    exact hc.continuousOn.domRestrict.isClosedEmbedding
      (fun z w h => Subtype.ext (hci z.property w.property h)) |>.isEmbedding
  obtain ⟨hsub,nZ⟩ := aasS
    hUc hUR (isCompact_sphere (0 : V3) 1) c hc.continuousOn hi hδ hδ1
    (fun _ hz => interior_subset (c4q hz)) hin mFb hout hopen hp F hfix kcV
  have fq (M : μ → Set X) (hM : ∀ i, M i ⊆ interior R) :
      Disjoint (frontier R) (⋃ i, M i) := by
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact hx.2 (hM i hi)
  have aauD : Disjoint (frontier R) (⋃ i, B i) := by
    apply disjoint_left.mpr
    intro x hx hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact hx.2 (hBR i hi)
  have hsupport : c '' (Sphere ×ˢ Icc (-δ/2) (δ/2)) ⊆ interior R := by
    rintro _ ⟨z,hz,rfl⟩
    exact c4q ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  apply hno.aauE hQ hPL hQ' c4s isClosed_frontier
    B sB avM aauD cW B' sB' (fq B' iNC) arA
    F yI hfix (hsupport.trans interior_subset) ?_ sdiff_subset sdiff_subset
    hsub nZ L g hf hg hgi hreal
  intro x hx
  exact hfix (fun h => hx.2 (hsupport h))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem ank.aatg
    {X V E ι κ : Type*} [Qb X] [T2Space X] [Qb V]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E] [Finite κ]
    {e : ι → Qa X (Fin 3 → ℝ)}
    {Q D S F : Set X} {f : X → E} {A : Set V} {c : V × ℝ → X} {ε : ℝ}
    (hno : ank e f Q)
    (ball : adW e D S)
    (hQ : Qc Q) (hPL : j3 e Q)
    (B : κ → Set X) (sB : ∀ i, oG e (B i))
    (avM : Pairwise fun i j => Disjoint (B i) (B j))
    (cW : frontier Q = F ∪ ⋃ i, B i) (hDF : Disjoint (interior D) F)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f D) (hSQ : Disjoint S Q)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc : Qn c (A ×ˢ Icc (-1 : ℝ) 1))
    (hci : InjOn c (A ×ˢ Icc (-1 : ℝ) 1))
    (hopen : IsOpen (c '' (A ×ˢ Ioo (-ε) ε)))
    (hcenter : c '' (A ×ˢ ({0} : Set ℝ)) = S)
    (hne : S.Nonempty)
    (j6 : ∀ b : Bool, c '' (A ×ˢ ({if b then ε else -ε} : Set ℝ)) ⊆ Q) : False := by
  obtain ⟨b,x,hxb,hxD⟩ := mEw hε hε1 hc hci hopen
    (hcenter.trans ball.frontier_eq.symm) (ball.frontier_eq.symm ▸ hne) ball.aJn
  have hxQ := j6 b hxb
  have hcc : connectedComponentIn Q x ⊆ interior D :=
    isPreconnected_connectedComponentIn.eBI
      (by rw [ball.frontier_eq]; exact hSQ.symm.mono (connectedComponentIn_subset _ _) Subset.rfl)
      ⟨x,mem_connectedComponentIn hxQ,hxD⟩
  obtain ⟨hC,aXy,_,bao⟩ := hPL.mC7 hQ B sB
    cW hxQ (hDF.mono hcc Subset.rfl)
  exact hno.aar4 ball hxQ hC aXy
    (fun i : {i : κ // B i ⊆ connectedComponentIn Q x} => B i)
    (fun i => sB i) (fun i j hij => avM (Subtype.val_injective.ne hij)) bao
    hf hfi (hcc.trans interior_subset)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem ank.qOS
    {X E A A₀ ι : Type*} [Qb X] [T2Space X]
    [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    [Qe A] [Qi ℝ A] [FiniteDimensional ℝ A]
    [Qb A₀]
    {e : ι → Qa X V3} {f : X → E}
    {R S K O₀ : Set X} (s : oG e S)
    (hR : Qc R) (he : j3 e R)
    (W₀ : (A₀ × unitInterval) ≃ₜ closure O₀) (aYm : closure O₀ ⊆ interior R)
    (hO₀ : ∀ z, (W₀ z : X) ∈ O₀ ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hS₀ : ∀ z, (W₀ z : X) ∈ S ↔ (z.2 : ℝ) = 1/2) (aQz : S ⊆ closure O₀)
    (hQ₀ : Qc (R \ O₀)) (aVX : j3 e (R \ O₀))
    (B₀ : Bool → Set X) (sB₀ : ∀ i, oG e (B₀ i))
    (a3r : Pairwise fun i j => Disjoint (B₀ i) (B₀ j))
    (a7b : ∀ i, B₀ i ⊆ closure O₀)
    (aJg : frontier (R \ O₀) = frontier R ∪ ⋃ i, B₀ i)
    (hno : ank e f (R \ O₀))
    (F : X → A) (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F S) {N : Set A} (hN : N = F '' S)
    (hNc : Qc N) (cb2 : IsConnected N)
    (c : A × ℝ → X) (hc : e5 e c (N ×ˢ Icc (-1 : ℝ) 1))
    (hi : InjOn c (N ×ˢ Icc (-1 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) (au7 : ε < 1)
    (lU : MapsTo c (N ×ˢ Icc (-ε) ε) (O₀ ∩ interior R))
    (hopen : IsOpen (c '' (N ×ˢ Ioo (-ε) ε)))
    (hzero : S = c '' (N ×ˢ ({0} : Set ℝ))) (positive : Bool)
    (hKi : interior K = c '' (N ×ˢ (if positive then Ioo (-ε) 0 else Ioo 0 ε)))
    (aRw : j3 e K) (hKR : K ⊆ interior R)
    (BK : Bool → Set X) (sBK : ∀ i, oG e (BK i))
    (aUt : frontier K = BK false ∪ BK true)
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x) :
    ank e f (R ∩ (interior K)ᶜ) := by
  let O := c '' (N ×ˢ Ioo (-ε) ε)
  obtain ⟨B,sB,W,hQ,akn,avM,hBsub,hOf,aCk,hCR,hWO,hWS,hSC⟩ :=
    s.qOQ hR he F hF hFi hN hNc c hc hi hε au7
      (fun z hz => (lU hz).2) hopen hzero
  have hnew : ank e f (R \ O) := by
    apply hno.aati R S O₀ O W₀ W hQ₀ aVX hQ akn aYm hCR
      hO₀ hWO hS₀ hWS aQz hSC ?_ B₀ B sB₀ sB a3r a7b hBsub
      aJg aCk L g hg hgi hreal
    rintro x ⟨z,hz,rfl⟩
    exact (lU ⟨hz.1,hz.2.1.le,hz.2.2.le⟩).1
  let D := c '' (N ×ˢ (if positive then Icc 0 ε else Icc (-ε) 0))
  obtain ⟨heq,hD,_,kS⟩ := aaod cb2 R c hc.continuousOn hi
    hε au7.le (fun z hz => interior_subset (lU hz).2) positive
  have hEq : R \ interior K = (R \ O) ∪ D := by
    rw [hKi]
    exact heq
  obtain ⟨hQh,mFE,_,_,qOT⟩ := he.ds0 hR aRw hKR
  change frontier (R \ interior K) = frontier K ∪ frontier R at qOT
  have qOU : frontier (R \ interior K) = frontier R ∪ ⋃ b, BK b := by
    rw [qOT,aUt]
    ext x
    simp only [mem_union,mem_iUnion,Bool.exists_bool]
    tauto
  have hFB : Disjoint (frontier R) (⋃ b, B b) := by
    apply disjoint_left.mpr
    intro x hx hb
    obtain ⟨b,hb⟩ := mem_iUnion.mp hb
    exact hx.2 (hCR (hBsub b hb))
  have hFBK : Disjoint (frontier R) (⋃ b, BK b) := by
    apply disjoint_left.mpr
    intro x hx hb
    obtain ⟨b,hb⟩ := mem_iUnion.mp hb
    have hxK : x ∈ frontier K := by
      apply aUt.symm.subset
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
    exact hx.2 (hKR (aRw.closed.frontier_subset hxK))
  change IsCompact (R \ interior K) at hQh
  change j3 e (R \ interior K) at mFE
  rw [hEq] at hQh mFE qOU
  have hh := hnew.aatN hQ akn hQh mFE isClosed_frontier
    B sB avM hFB aCk BK sBK hFBK qOU hD.isPreconnected kS L g hg hgi
    (fun x hx => hreal x (hEq.symm.subset hx).1)
  change ank e f (R \ interior K)
  rwa [hEq]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem axw.qX3
    {E X : Type*} [Qe E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {s : Finset E}
    (D : axw K g S s) (k : D.aP7) (a b : Bool) :
    (D.arc (D.cap k a) ∩ D.side k b).Nonempty := by
  obtain ⟨G,_,hW,hZ,hL,hR⟩ := D.rectangle k
  let x : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    ⟨(if b then 1 else 0,if a then 1 else 0),by cases a <;> cases b <;> norm_num⟩
  refine ⟨G x,?_,?_⟩
  · cases a
    · exact (hW x).mpr rfl
    · exact (hZ x).mpr rfl
  · cases b
    · exact (hL x).mpr rfl
    · exact (hR x).mpr rfl
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem kgh
    {E X ι : Type*} [Qe E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Finite ι] [DecidableEq ι]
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
    (f : ax2 K t) {k l : (D f).aP7}
    (hk : (D f).carrier k ⊆ B) (hl : (D f).carrier l ⊆ B) (hkl : k ≠ l) :
    Disjoint ((D f).carrier k) ((D f).carrier l) := by
  classical
  obtain ⟨owner,ayR,_,_,_⟩ := mMK K g hgi ht ht4
    D cut rim j8 hsub lW hdis aar
  have c4U : convexHull ℝ (f.1.1 : Set E) ⊆
      intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) := by
    apply (K.indep ht).bGV
    exact Finset.ssubset_iff_subset_ne.mpr ⟨f.2,fun he => by
      have hc := congrArg Finset.card he
      rw [f.1.2.2,ht4] at hc
      omega⟩
  have hMF (m : (D f).aP7) : (D f).carrier m ⊆
      intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) :=
    ((D f).fuk m).trans c4U
  have hMR (m : (D f).aP7) (hm : (D f).carrier m ⊆ B) : (D f).carrier m ⊆ R :=
    fun x hx => hR.symm.subset ⟨hm hx,Or.inl (hMF m hx)⟩
  have hinter : (D f).carrier k ∩ (D f).carrier l ⊆ ⋃ i, (D f).arc i := by
    intro x hx
    by_contra hxc
    have he := ((D f).eCt k x ⟨hx.1,hxc⟩).2.symm.trans
      ((D f).eCt l x ⟨hx.2,hxc⟩).2
    exact hkl ((D f).mMI he)
  refine disjoint_left.mpr ?_
  intro x hxk hxl
  have bIB := hinter ⟨hxk,hxl⟩
  have b5e : ∃ b : Bool, x ∈ (D f).arc ((D f).cap k b) := by
    rcases ((D f).gS4 k).subset ⟨hxk,bIB⟩ with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have aaTE : ∃ b : Bool, x ∈ (D f).arc ((D f).cap l b) := by
    rcases ((D f).gS4 l).subset ⟨hxl,bIB⟩ with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨b,hxb⟩ := b5e
  obtain ⟨c,hxc⟩ := aaTE
  have aap : (D f).cap k b = (D f).cap l c := by
    by_contra hne
    exact disjoint_left.mp ((D f).mMH hne) hxb hxc
  let j := (D f).cap k b
  obtain ⟨N,n,hN,hNM,hWn,mML⟩ := (D f).qXI k b
  obtain ⟨P,p,hP,hPM,hWp,gS5⟩ := (D f).qXI l c
  have hNP : N ∩ P = (D f).arc j := by
    apply Subset.antisymm
    · intro y hy
      exact mML.subset ⟨hy.1,hinter ⟨hNM hy.1,hPM hy.2⟩⟩
    · intro y hy
      exact ⟨hN.1 (hWn hy),hP.1 (hWp (aap ▸ hy))⟩
  have aBf : (D f).arc j ⊆ cut (owner f j) := (ayR f j).trans (j8 _).1
  have hCR : cut (owner f j) ⊆ R := oL _ ⟨x,hk hxk,aBf hxb⟩
  obtain ⟨a,z,haz,hr⟩ := ((D f).iPU j).brT
  have hW : c8 ℝ ((D f).arc j) {a,z} := hr ▸ (D f).iPU j
  apply aaTF hB (by simp) hN hP (j8 (owner f j)) hW haz
    hWn (fun y hy => hWp (aap ▸ hy)) hNP
    (hNM.trans (hMR k hk)) (hPM.trans (hMR l hl)) hCR ?_ aBf
  rintro y ⟨hyN | hyP,hyC⟩
  · exact (lW _).subset ⟨hyC,hMF k (hNM hyN)⟩
  · exact (lW _).subset ⟨hyC,hMF l (hPM hyP)⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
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
theorem ab1f
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (he : j3 e R) (hd : aex (Fin 2) (Fin 1) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 2) (Fin 1) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ j : V2 → X, e5 e j D ∧
      Topology.IsEmbedding (fun x : D => j x) ∧ MapsTo j D R ∧
      (∀ x : D, j x ∈ frontier R ↔ (x : V2) ∈ Q) ∧
      ∀ x ∈ Q, j x = dKc L x := by
  let T := (Fin 1 → ℝ) ⧸ (afI (Fin 1)).toAddSubgroup
  let : CompactSpace T := a4X.symm.compactSpace
  let : T2Space T := a4X.isEmbedding.t2Space
  have hR : Qc R := (isCompact_closedBall (0 : V2) 1).prod isCompact_univ
  have dg8 : Set.Nonempty R := ⟨(0, 0), mem_closedBall_self zero_le_one, mem_univ _⟩
  obtain ⟨M⟩ := he.keu hR dg8
  obtain ⟨A, c, j, rim, hAB, hc, azf, hj, hi, hjK, blP, _, anv, ju⟩ :=
    ab1p he M hd phi jw F
  obtain ⟨D', S, gamma, hD, hDK, cW, kN, m8u⟩ :=
    M.rn8
      c hc hAB j hj hi hjK rim blP anv ju
  apply M.rn9 hD hDK cW gamma kN
    (dKc L)
  · intro x hx
    exact ⟨sphere_subset_closedBall hx, mem_univ _⟩
  · intro x
    rw [m8u, azf]
    rfl
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
private theorem gdz (a b : ℝ) :
    AddCircle.nV p (a + p) (b + p) = AddCircle.nV p a b := by
  ext z
  constructor
  · rintro ⟨t, ht, htz⟩
    refine ⟨t - p, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have h := AddCircle.coe_add_period p (t - p)
    rw [sub_add_cancel] at h
    exact h.symm.trans htz
  · rintro ⟨t, ht, htz⟩
    exact ⟨t + p, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      (AddCircle.coe_add_period p t).trans htz⟩
private structure i1k {ι κ : Type*}
    (e : ι → Qa X0 V3) (d : κ → Qa X0 V3)
    (phi : C(H0, H0)) (R : Set X0) (a b : ℝ) where
  map : C(H0, H0)
  support : Set X0
  cDk : Qc support
  dhT : support ⊆ interior R
  fixed : ∀ x ∉ support, q5 map x = q5 phi x
  normal : rG map = rG phi
  pl : aa8 e d (acD (Fin 0) (Fin 3) L0 map)
  cFb : phi.HomotopyRel map B0
  cdr : (ContinuousMap.id H0).HomotopyRel map B0
  relative : (q5 phi).HomotopyRel (q5 map) (interior R)ᶜ
  domain : ∀ side : Bool, j3 e (R ∩ wM map ⁻¹' AddCircle.nV p (if side then b else a) (if side then a + p else b))
  frontier_eq : ∀ side : Bool, frontier (R ∩ wM map ⁻¹' AddCircle.nV p (if side then b else a) (if side then a + p else b)) =
    ((R ∩ wM map ⁻¹' AddCircle.nV p (if side then b else a) (if side then a + p else b)) ∩ frontier R) ∪
      ((R ∩ wM map ⁻¹' {(a : C0)}) ∪
        (R ∩ wM map ⁻¹' {(b : C0)}))
  model : ∀ k : Bool, arQ e univ
    (R ∩ wM map ⁻¹' {((if k then b else a : ℝ) : C0)})
private theorem naL
    {ι : Type*} {e : ι → Qa X0 V3} {F F' : Set X0}
    (h : F = F') (M : arQ e univ F) (M' : arQ e univ F')
    [T2Space X0] : M.complexity = M'.complexity := by
  subst F'
  exact M.rsd M' (subset_univ _)
set_option maxHeartbeats 800000 in
theorem ab8z
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (heR : j3 e R) {c a b : ℝ}
    (ha : c < a) (hab : a < b) (hb : b < c + p)
    (he : j3 e (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (heC : j3 e (R ∩ wM phi ⁻¹'
      AddCircle.nV p b (a + p)))
    (cW : frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM phi ⁻¹' {(a : C0)}) ∪
          (R ∩ wM phi ⁻¹' {(b : C0)})))
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bEk e R phi (theta : C0))
    (hne : ∀ theta ∈ ({a, b} : Set ℝ),
      (R ∩ wM phi ⁻¹' {(theta : C0)}).Nonempty) :
    ∃ (psi : C(H0, H0)) (A : Set X0), IsCompact A ∧ A ⊆ interior R ∧
      (∀ x ∉ A, q5 psi x = q5 phi x) ∧
      rG psi = rG phi ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      Nonempty ((q5 phi).HomotopyRel (q5 psi) (interior R)ᶜ) ∧
      ∀ side : Bool,
      let N := R ∩ wM psi ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      j3 e N ∧ frontier N = (N ∩ frontier R) ∪
        ((R ∩ wM psi ⁻¹' {(a : C0)}) ∪
          (R ∩ wM psi ⁻¹' {(b : C0)})) ∧
      ∀ theta ∈ ({a, b} : Set ℝ),
      let S := R ∩ wM psi ⁻¹' {(theta : C0)}
      let M := S \ frontier R
      ∃ hMN : M ⊆ N, ∀ x : M, ∀ gamma : FundamentalGroup M x,
        FundamentalGroup.map (ContinuousMap.inclusion hMN) x gamma = 1 →
          FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset : M ⊆ S)) x gamma = 1 := by
  classical
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let : Fact (0 < p) := ⟨by norm_num⟩
  let lo (side : Bool) : ℝ := if side then b else a
  let up (side : Bool) : ℝ := if side then a + p else b
  let cut (side : Bool) : ℝ := if side then (a + b) / 2 else c
  have hlo (side : Bool) : cut side < lo side := by
    cases side <;> dsimp [cut, lo] <;> linarith
  have hlu (side : Bool) : lo side < up side := by
    cases side <;> dsimp [lo, up] <;> linarith
  have hup (side : Bool) : up side < cut side + p := by
    cases side <;> dsimp [up, cut] <;> linarith
  let theta (k : Bool) : ℝ := if k then b else a
  have lX (k : Bool) : theta k ∈ ({a, b} : Set ℝ) := by cases k <;> simp [theta]
  have hcompact (f : C(H0, H0)) (t : C0) :
      IsCompact (R ∩ wM f ⁻¹' {t}) :=
    a09.of_isClosed_subset
      (heR.closed.inter (isClosed_singleton.preimage (wM f).continuous))
      (subset_univ _)
  have z5 (k : Bool) : Nonempty (arQ e univ
      (R ∩ wM phi ⁻¹' {(theta k : C0)})) :=
    kqa e
      a09 heR (hcompact phi (theta k)) (hne _ (lX k))
      (hreg _ (lX k)).gdl
  let initial : i1k e d phi R a b := {
    map := phi
    support := ∅
    cDk := isCompact_empty
    dhT := empty_subset _
    fixed := fun _ _ => rfl
    normal := rfl
    pl := jw
    cFb := ContinuousMap.HomotopyRel.refl phi B0
    cdr := F0
    relative := ContinuousMap.HomotopyRel.refl (q5 phi) (interior R)ᶜ
    domain := fun side => by cases side; exact he; exact heC
    frontier_eq := fun side => by
      cases side
      · exact cW
      · exact kqb (wM phi)
          heR.closed ha hab hb he cW
    model := fun k => Classical.choice (z5 k) }
  let measure (s : i1k e d phi R a b) :=
    (s.model false).complexity + (s.model true).complexity
  have hex : ∃ n : ℕ, ∃ s : i1k e d phi R a b, measure s = n :=
    ⟨measure initial, initial, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  have aFM (t : i1k e d phi R a b) : measure s ≤ measure t := by
    rw [hs]
    exact Nat.find_min' hex ⟨t, rfl⟩
  let face (f : C(H0, H0)) (k : Bool) := R ∩ wM f ⁻¹' {(theta k : C0)}
  have habq : (a : C0) ≠ (b : C0) := by
    intro h
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico c (c + p) by constructor <;> linarith)
      (show b ∈ Ico c (c + p) by constructor <;> linarith)).mp h)
  have e49 (f : C(H0, H0)) : Disjoint (face f false) (face f true) :=
    disjoint_left.mpr (fun _ hx hy => habq (hx.2.symm.trans hy.2))
  have hdis (f : C(H0, H0)) (k : Bool) : Disjoint (face f k) (face f (!k)) := by
    cases k with
    | false => exact e49 f
    | true => exact (e49 f).symm
  refine ⟨s.map, s.support, s.cDk, s.dhT, s.fixed, s.normal, s.pl,
    ⟨s.cFb⟩, ⟨s.cdr⟩, ⟨s.relative⟩, ?_⟩
  intro side
  let N := R ∩ wM s.map ⁻¹' AddCircle.nV p (lo side) (up side)
  have hNc : IsCompact N :=
    a09.of_isClosed_subset (s.domain side).closed (subset_univ _)
  have i0X (k : Bool) : frontier N = (N ∩ frontier R) ∪ (face s.map k ∪ face s.map (!k)) := by
    cases k with
    | false => exact s.frontier_eq side
    | true => simpa only [face, theta, Bool.false_eq_true, Bool.not_true, if_false, if_true,
        union_comm] using s.frontier_eq side
  have i0Y : frontier N = (N ∩ frontier R) ∪
      ((R ∩ wM s.map ⁻¹' {(lo side : C0)}) ∪
        (R ∩ wM s.map ⁻¹' {(up side : C0)})) := by
    cases side with
    | false => exact s.frontier_eq false
    | true => simpa only [N, lo, up, if_true, AddCircle.coe_add_period, union_comm] using
        s.frontier_eq true
  have naM : Disjoint
      (R ∩ wM s.map ⁻¹' {(lo side : C0)})
      (R ∩ wM s.map ⁻¹' {(up side : C0)}) := by
    cases side with
    | false => exact e49 s.map
    | true => simpa only [lo, up, face, theta, if_true, Bool.false_eq_true, if_false,
        AddCircle.coe_add_period] using (e49 s.map).symm
  refine ⟨s.domain side, s.frontier_eq side, ?_⟩
  intro value hvalue
  obtain ⟨k, rfl⟩ : ∃ k : Bool, value = theta k := by
    rcases hvalue with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  let endpoint : Bool := if side then !k else k
  let selected : ℝ := if endpoint then up side else lo side
  have aeG : selected ∈ ({lo side, up side} : Set ℝ) := by
    cases he : endpoint <;> simp [selected, he]
  have e5a : (selected : C0) = (theta k : C0) := by
    cases side <;> cases k <;> simp [selected, endpoint, lo, up, theta]
  have naN : ((if !endpoint then up side else lo side : ℝ) : C0) =
      (theta (!k) : C0) := by
    cases side <;> cases k <;> simp [endpoint, lo, up, theta]
  let S := face s.map k
  have csR := ab8B e s.map heR.closed
    (s.domain side) i0Y naM selected aeG
  rw [e5a] at csR
  obtain ⟨hMN, halt⟩ := csR
  refine ⟨hMN, ?_⟩
  intro x
  obtain hker | ⟨j, rim, hj, hi, hjN, blP, kZ, kO, anv⟩ := halt x
  · exact hker
  · have lW (z : V2) (hz : z ∈ Q) :
        j z ∈ R ∩ wM s.map ⁻¹' {(selected : C0)} := by
      rw [e5a]
      exact (blP ⟨z, hz⟩) ▸ (rim ⟨z, hz⟩).property.1
    obtain ⟨P, psi, A, G, hPB, j8, j1B, hA, heA, hSA, hAR,
      hstart, j6, nT, hnormal, aad, ⟨H⟩, ⟨auY⟩, fO,
      hGa, hGb, abC, hopen, kH⟩ :=
      ab8C hd s.pl s.cdr endpoint
        (hlo side) (hlu side) (hup side) hNc (s.domain side) i0Y
        hj hi hjN kZ lW kO
    change R ∩ wM psi ⁻¹' {(selected : C0)} =
      (R ∩ wM s.map ⁻¹' {(selected : C0)}) \ P.acw ∪ P.agy at hGa
    rw [e5a] at hGa
    rw [naN] at hGb
    change face psi k = (face s.map k \ P.acw) ∪ P.agy at hGa
    change face psi (!k) = face s.map (!k) at hGb
    change ∀ z ∈ D ×ˢ Icc (-1 : ℝ) 1, P.map z ∈ frontier N →
      P.map z ∈ R ∩ wM s.map ⁻¹' {(selected : C0)} at kH
    rw [e5a] at kH
    have ajC (y : X0) (hy : y ∉ s.support ∪ A) :
        q5 psi y = q5 phi y := by
      rw [← j6, nT 1 y (fun h => hy (Or.inr (interior_subset h)))]
      exact s.fixed y (fun h => hy (Or.inl h))
    have i0Z : s.support ∪ A ⊆ interior R := union_subset s.dhT hAR
    have bjJ := P.rse hNc (i0X k) (hdis s.map k) hopen hPB kH
    have i00 : frontier (R ∩ wM psi ⁻¹' AddCircle.nV p (lo side) (up side)) =
        ((R ∩ wM psi ⁻¹' AddCircle.nV p (lo side) (up side)) ∩ frontier R) ∪
          (face psi k ∪ face psi (!k)) := by
      rw [abC, hGa, hGb, ← union_assoc]
      exact bjJ.1
    have dKm : frontier (R ∩ wM psi ⁻¹' AddCircle.nV p (lo side) (up side)) =
        ((R ∩ wM psi ⁻¹' AddCircle.nV p (lo side) (up side)) ∩ frontier R) ∪
          ((R ∩ wM psi ⁻¹' {(a : C0)}) ∪
            (R ∩ wM psi ⁻¹' {(b : C0)})) := by
      cases k with
      | false => exact i00
      | true => simpa only [face, theta, Bool.false_eq_true, Bool.not_true, if_false, if_true,
          union_comm] using i00
    have bwL : j3 e
        (R ∩ wM psi ⁻¹' AddCircle.nV p (lo side) (up side)) := abC ▸ j8
    have i01 : frontier
        (R ∩ wM psi ⁻¹' AddCircle.nV p (lo side) (up side)) =
        ((R ∩ wM psi ⁻¹' AddCircle.nV p (lo side) (up side)) ∩ frontier R) ∪
          ((R ∩ wM psi ⁻¹' {(lo side : C0)}) ∪
            (R ∩ wM psi ⁻¹' {(up side : C0)})) := by
      cases side with
      | false => exact dKm
      | true => simpa only [lo, up, if_true, AddCircle.coe_add_period, union_comm] using dKm
    have naO : j3 e (R ∩ wM s.map ⁻¹'
        AddCircle.nV p (up side) (lo side + p)) := by
      cases side with
      | false => exact s.domain true
      | true => simpa only [lo, up, if_true, Bool.false_eq_true, if_false, gdz]
          using s.domain false
    have i02 := rsg
      (wM s.map) (wM psi) heR.closed
      (hlo side) (hlu side) (hup side) naO bwL i01 hA.isClosed hAR
      (by
        intro y hy
        have heq : q5 psi y = q5 s.map y := by
          rw [← j6]
          exact nT 1 y (fun h => hy (interior_subset h))
        simp only [bnI, heq])
    have i03 := kqb
      (wM psi) heR.closed (hlo side) (hlu side) (hup side)
      bwL i01
    have naP (v : Bool) : j3 e (R ∩ wM psi ⁻¹'
        AddCircle.nV p (lo v) (up v)) := by
      cases side <;> cases v
      · exact bwL
      · exact i02
      · simpa only [lo, up, if_true, Bool.false_eq_true, if_false, gdz] using i02
      · exact bwL
    have naQ (v : Bool) : frontier
        (R ∩ wM psi ⁻¹' AddCircle.nV p (lo v) (up v)) =
        ((R ∩ wM psi ⁻¹' AddCircle.nV p (lo v) (up v)) ∩ frontier R) ∪
          ((R ∩ wM psi ⁻¹' {(a : C0)}) ∪
            (R ∩ wM psi ⁻¹' {(b : C0)})) := by
      cases side <;> cases v
      · exact dKm
      · exact i03
      · simpa only [lo, up, if_true, Bool.false_eq_true, if_false, gdz, AddCircle.coe_add_period,
          union_comm] using i03
      · exact dKm
    have naR (u : Bool) : frontier
        (R ∩ wM psi ⁻¹' AddCircle.nV p (lo side) (up side)) =
        ((R ∩ wM psi ⁻¹' AddCircle.nV p (lo side) (up side)) ∩ frontier R) ∪
          (face psi u ∪ face psi (!u)) := by
      cases u with
      | false => exact dKm
      | true => simpa only [face, theta, Bool.false_eq_true, Bool.not_true, if_false, if_true,
          union_comm] using dKm
    have ejK (u : Bool) : (face psi u).Nonempty := by
      by_cases hu : u = k
      · subst u
        rw [hGa]
        exact ⟨P.map (0, (1 / 2 : ℝ)), Or.inr
          ⟨(0, 1 / 2), ⟨mem_closedBall_self zero_le_one, Or.inr rfl⟩, rfl⟩⟩
      · have hueq : u = !k := by
          cases u <;> cases k <;> first | rfl | exact (hu rfl).elim
        rw [hueq, hGb]
        let i : Fin (s.model (!k)).count := ⟨0, (s.model (!k)).positive⟩
        exact ((s.model (!k)).component i).2.1.nonempty.mono
          ((s.model (!k)).component i).2.2.1
    have ayf (u : Bool) : Nonempty (arQ e univ (face psi u)) := by
      have hlocal := kp3 bwL isClosed_frontier
        (hcompact psi (theta (!u))).isClosed (naR u) (hdis psi u)
        (s.cDk.union hA).isClosed
        (disjoint_interior_frontier.mono_left i0Z)
        (S := face phi u)
        (by
          intro y hy
          have hq : wM psi y = wM phi y := by
            simp only [bnI, ajC y hy]
          simp only [face, mem_inter_iff, mem_preimage, mem_singleton_iff, hq])
        (by
          intro y hy
          obtain ⟨T, hyT, lV, ayi⟩ := (hreg _ (lX u)).gdl y hy.1
          rcases ayi with ⟨_, _, _, _, hdis⟩ | ⟨ell, psi, u, v, hu, hv, huv, hS, hB⟩
          · exact (disjoint_left.mp hdis hyT hy.2).elim
          · exact ⟨T, ell, psi, u, v, hyT, lV, hu, hv, huv, hS, hB⟩)
      exact kqa e
        a09 heR (hcompact psi (theta u)) (ejK u) hlocal
    let dh5 (u : Bool) := Classical.choice (ayf u)
    let naS : (q5 s.map).HomotopyRel
        (q5 psi) (interior R)ᶜ := {
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := hstart
      map_one_left := j6
      prop' := fun t y hy => nT t y (fun h => hy (hAR (interior_subset h))) }
    let t : i1k e d phi R a b := {
      map := psi
      support := s.support ∪ A
      cDk := s.cDk.union hA
      dhT := i0Z
      fixed := ajC
      normal := fO.trans s.normal
      pl := aad
      cFb := s.cFb.trans H
      cdr := auY
      relative := s.relative.trans naS
      domain := naP
      frontier_eq := naQ
      model := dh5 }
    let c5p : C(Q, S) := (ContinuousMap.inclusion (sdiff_subset : S \ frontier R ⊆ S)).comp rim
    have bNk (z : Q) : (c5p z : X0) = j z := blP z |>.symm
    have aRe := P.rsh hNc (s.domain side)
      (fun _ hx => (i0X k).symm.subset (Or.inr (Or.inl hx))) hopen kH hGa
      (subset_univ _) c5p bNk anv (s.model k) (dh5 k)
    have aap := naL hGb (dh5 (!k)) (s.model (!k))
    have hmin := aFM t
    change (s.model false).complexity + (s.model true).complexity ≤
      (dh5 false).complexity + (dh5 true).complexity at hmin
    cases k with
    | false =>
      change (dh5 true).complexity = (s.model true).complexity at aap
      omega
    | true =>
      change (dh5 false).complexity = (s.model false).complexity at aap
      omega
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
theorem ab2t {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0) :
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
          (∀ i, ¬ Nonempty (oG e (lower.components i))) ∧
          (∀ i, ¬ Nonempty (oG e (upper.components i))) ∧
          (∀ i (x : lower.components i), Nontrivial (FundamentalGroup (lower.components i) x)) ∧
          (∀ i (x : upper.components i), Nontrivial (FundamentalGroup (upper.components i) x)) := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  obtain ⟨a, ha, b, hb, psi, aad, H, ⟨auY⟩, he, cW,
    a7o, a7p, lower, upper, fyn, fyo, b8c, b8d, hpi⟩ :=
    ab2w e d hI hd phi jw F
  let q := rG psi
  let A := q ⁻¹' {(a : C0)}
  let B := q ⁻¹' {(b : C0)}
  let R := q ⁻¹' AddCircle.nV p a b
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have gYe : b < p := by linarith [hb.2]
  obtain ⟨hA, _, hB, _, hAB, hR, _, _, aec, bNG, bTn, hne, bzw⟩ :=
    cdw.m9Z
      e d hd psi aad auY a b ha0 hab gYe he cW
  have kH := he.rqR hR aec hne bzw hpi
  obtain ⟨hFR, hFRi⟩ := hpi R (Or.inl rfl)
  have fyp (x : frontier R) : Function.Injective
      (FundamentalGroup.map (VanKampen.inclusion (frontier R)) x) := by
    have heq : VanKampen.inclusion (frontier R) =
        (VanKampen.inclusion R).comp (ContinuousMap.inclusion hFR) := rfl
    rw [heq, FundamentalGroup.map_comp]
    exact (kH R (Or.inl rfl) (ContinuousMap.inclusion hFR x)).comp (hFRi x)
  have hsplit : frontier R = A ∪ B := by
    rw [cW]
    ext x
    simp [A, B, q]
  have m90 : R ⊆ p7 (Fin 0) (Fin 3) L0 := by
    rw [br7]
    exact subset_univ _
  have gR0 : (interior R)ᶜ ⊆ p7 (Fin 0) (Fin 3) L0 := by
    rw [br7]
    exact subset_univ _
  have i0x := hI.kpQ he m90 hA.isClosed hB.isClosed
    hAB hsplit lower upper b8c b8d fyp
  have c4Y : frontier (interior R)ᶜ = frontier R := he.cLC
  have ab2Z : ∀ x : frontier (interior R)ᶜ, Function.Injective
      (FundamentalGroup.map (VanKampen.inclusion (frontier (interior R)ᶜ)) x) := by
    rw [c4Y]
    exact fyp
  have m91 := hI.kpQ bNG gR0 hA.isClosed hB.isClosed
    hAB (c4Y.trans hsplit) lower upper b8c b8d ab2Z
  exact ⟨a, ha, b, hb, psi, aad, H, ⟨auY⟩, he, cW,
    i0x, m91, fyp, kH, a7o, a7p, lower, upper,
    fyn, fyo, b8c, b8d⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
theorem rph
    {α : Type*} (e : α → OpenPartialHomeomorph X V3)
    (phi : C(H, H)) {a b theta : ℝ} (lX : theta ∈ ({a, b} : Set ℝ))
    (he : j3 e (wQ phi a b))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    (hAB : Disjoint (v7 phi (a : C)) (v7 phi (b : C))) :
    let N := wQ phi a b
    let M := v7 phi (theta : C) \ frontier R
    ∃ hMF : M ⊆ frontier N, ∀ x : M,
      (∀ c : FundamentalGroup M x,
        FundamentalGroup.map (ContinuousMap.inclusion (hMF.trans he.closed.frontier_subset)) x c = 1 →
          FundamentalGroup.map (ContinuousMap.inclusion hMF) x c = 1) ∨
      ∃ (j : V2 → X) (rim : C(Q, M)),
        e5 e j D ∧
        Topology.IsEmbedding (fun z : D => j z) ∧ MapsTo j D N ∧
        (∀ z : Q, j z = (rim z : X)) ∧
        (∀ z : D, j z ∈ frontier N ↔ (z : V2) ∈ Q) ∧
        (∀ z : D, j z ∉ frontier R) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((dO.acZ.map rim.continuous).map
            (ContinuousMap.inclusion hMF).continuous)) ≠ 1 := by
  rcases lX with lX | lX
  · change theta = a at lX
    subst theta
    exact rpk e phi he cW hAB
  · change theta = b at lX
    subst theta
    exact rpk e phi he
      (by simpa only [union_comm] using cW) hAB.symm
theorem rpi
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b theta : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (lX : theta ∈ ({a, b} : Set ℝ))
    (hcomp : j3 e (wQ phi b (a + p)))
    (hN : Qc (wQ phi a b)) (he : j3 e (wQ phi a b))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    (hAB : Disjoint (v7 phi (a : C)) (v7 phi (b : C)))
    (a8r : arQ e (wQ phi a b) (frontier (wQ phi a b)))
    {j : V2 → X} (hj : e5 e j D)
    (hi : Topology.IsEmbedding (fun z : D => j z)) (hjN : MapsTo j D (wQ phi a b))
    (kZ : ∀ z : D, j z ∈ frontier (wQ phi a b) ↔ (z : V2) ∈ Q)
    (kO : ∀ z : D, j z ∉ frontier R)
    (rim : C(Q, frontier (wQ phi a b)))
    (lW : ∀ z : Q, (rim z : X) = j z)
    (bNk : ∀ z : Q, j z ∈ v7 phi (theta : C))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1) :
    ∃ (psi : C(H, H)) (A : Set X), Qc A ∧ A ⊆ interior R ∧
      (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ interior A →
        psi x = phi x) ∧
      aa8 e d (acD (Fin 1) (Fin 2) L psi) ∧
      Nonempty (phi.HomotopyRel psi B) ∧ Nonempty ((ContinuousMap.id H).HomotopyRel psi B) ∧
      Qc (wQ psi a b) ∧ j3 e (wQ psi a b) ∧
      frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
        (v7 psi (a : C) ∪ v7 psi (b : C)) ∧
      psi ⁻¹' B = phi ⁻¹' B ∧
      Qc (wQ psi b (a + p)) ∧ j3 e (wQ psi b (a + p)) ∧
      frontier (wQ psi b (a + p)) = (wQ psi b (a + p) ∩ frontier R) ∪
        (v7 psi (a : C) ∪ v7 psi (b : C)) ∧
      ∃ aLy : arQ e (wQ psi a b) (frontier (wQ psi a b)),
        aLy.complexity < a8r.complexity := by
  rcases lX with lX | lX
  · change theta = a at lX
    subst theta
    obtain ⟨psi, A, hA, hAR, hfix, aad, hF, hF0, hc, cJ8, hf, _, hB, hc', he', hf', hm⟩ :=
      abZa hd jw F0 ha hab hb hcomp hN he
        cW hAB a8r hj hi hjN kZ kO rim lW bNk anv
    exact ⟨psi, A, hA, hAR, hfix, aad, hF, hF0, hc, cJ8, hf, hB, hc', he', hf', hm⟩
  · change theta = b at lX
    subst theta
    obtain ⟨psi, A, hA, hAR, hfix, aad, hF, hF0, hc, cJ8, hf, _, hB, hc', he', hf', hm⟩ :=
      abZb hd jw F0 ha hab hb hcomp hN he
        cW hAB a8r hj hi hjN kZ kO rim lW bNk anv
    exact ⟨psi, A, hA, hAR, hfix, aad, hF, hF0, hc, cJ8, hf, hB, hc', he', hf', hm⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem abV1
    {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qa X V3} {N B : Set X}
    (he : j3 e N) (hN : Qc N)
    (c : (Q ×ˢ I) ≃ₜ B) (hB : B ⊆ frontier N)
    (q : V2 × ℝ → X) (hq : e5 e q (Q ×ˢ I))
    (hcq : ∀ z : Q ×ˢ I, (c z : X) = q z)
    (j : V2 → X) (hj : e5 e j D)
    (hji : Topology.IsEmbedding (fun z : D => j z)) (hjN : MapsTo j D N)
    (rim : C(Q, dvj c)) (hjr : ∀ z : Q, j z = (rim z : X))
    (anv : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((dO.acZ.map rim.continuous).map
        (ContinuousMap.inclusion (gXJ c)).continuous)) ≠ 1) :
    ∃ j' : V2 → X, e5 e j' D ∧
      Topology.IsEmbedding (fun z : D => j' z) ∧ MapsTo j' D N ∧
      (∀ z : D, j' z ∈ frontier N ↔ (z : V2) ∈ Q) ∧
      ∀ z : Q, j' z = (c ⟨((z : V2), 0), z.property, by norm_num⟩ : X) := by
  classical
  have bg0 : N.Nonempty := ⟨j 0, hjN (mem_closedBall_self (by norm_num))⟩
  obtain ⟨M⟩ := he.keu hN bg0
  let V := M.vertices → ℝ × V3
  let fb : V2 × ℝ → V := M.coordinates ∘ q
  have hqN : MapsTo q (Q ×ˢ I) N := by
    intro z hz
    rw [← hcq ⟨z, hz⟩]
    exact he.closed.frontier_subset (hB (c ⟨z, hz⟩).property)
  obtain ⟨K, hK, hKs⟩ := dvh
    (a := (-1 : ℝ)) (b := 1) (by norm_num)
  have hfb : fF fb (Q ×ˢ I) := by
    have h := (hKs.symm ▸ hq).aQN K hK M.c4K
    exact hKs ▸ h
  have m8q : InjOn fb (Q ×ˢ I) := by
    intro x hx y hy hxy
    have evw := M.cwB (hqN hx) (hqN hy) hxy
    have m8r : c ⟨x, hx⟩ = c ⟨y, hy⟩ :=
      Subtype.ext ((hcq ⟨x, hx⟩).trans (evw.trans (hcq ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (c.injective m8r)
  obtain ⟨cM, hcM, rn7⟩ := hfb.akI m8q
  let T : Set V := fb '' (Q ×ˢ I)
  have hTB : T ⊆ M.boundary.space := by
    rintro _ ⟨z, hz, rfl⟩
    apply (M.m8s _ (hqN hz)).mpr
    rw [← hcq ⟨z, hz⟩]
    exact hB (c ⟨z, hz⟩).property
  let b : B ≃ₜ T := c.symm.trans cM
  let fx4 : C(Q, B) := (ContinuousMap.inclusion (gXJ c)).comp rim
  let b3L : C(Q, T) := (⟨b, b.continuous⟩ : C(B, T)).comp fx4
  have fx5 (z : Q) : (b3L z : V) = M.coordinates (rim z : X) := by
    change (cM (c.symm (fx4 z)) : V) = _
    rw [rn7]
    change M.coordinates (q (c.symm (fx4 z))) = _
    rw [← hcq (c.symm (fx4 z)), c.apply_symm_apply]
    rfl
  have ju (z : Q) : (cM.symm (b3L z) : V2 × ℝ).2 ∈ Ioo (-1 : ℝ) 1 := by
    change (cM.symm (cM (c.symm (fx4 z))) : V2 × ℝ).2 ∈ _
    rw [cM.symm_apply_apply]
    obtain ⟨w, hw, hweq⟩ := (rim z).property
    have hcw : c w = fx4 z := Subtype.ext hweq
    rw [← hcw, c.symm_apply_apply]
    exact hw
  have m8t : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (dO.acZ.map b3L.continuous)) ≠ 1 := by
    intro aag
    let back : C(T, B) := ⟨b.symm, b.symm.continuous⟩
    have wL (z : Q) : back (b3L z) = fx4 z := b.symm_apply_apply _
    have hhom := (Path.Homotopic.Quotient.eq.mp aag).map back
    have abf : ((dO.acZ.map b3L.continuous).map back.continuous).toContinuousMap =
        ((dO.acZ.map rim.continuous).map
          (ContinuousMap.inclusion (gXJ c)).continuous).toContinuousMap :=
      ContinuousMap.ext (fun t => wL (dO.acZ t))
    have hconst : ((Path.refl (b3L dO.ajf)).map back.continuous).toContinuousMap =
        (Path.refl (fx4 dO.ajf)).toContinuousMap :=
      ContinuousMap.ext (fun _ => wL dO.ajf)
    change ((dO.acZ.map b3L.continuous).map back.continuous).toContinuousMap.HomotopicRel
      ((Path.refl (b3L dO.ajf)).map back.continuous).toContinuousMap {0, 1} at hhom
    rw [abf, hconst] at hhom
    exact anv (Path.Homotopic.Quotient.eq.mpr hhom)
  have hjM : fF (M.coordinates ∘ j) D := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJD, _⟩, _⟩, _⟩ :=
      arl (ι := Fin 2)
    have h := (hJD.symm ▸ hj).aQN J hJ M.c4K
    exact hJD ▸ h
  have hjiM : InjOn (M.coordinates ∘ j) D := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hji.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      (M.cwB (hjN hx) (hjN hy) hxy))
  obtain ⟨D', S, gamma, hD, hDK, cW, kN, m8u⟩ :=
    M.rn8 cM hcM hTB
      (M.coordinates ∘ j) hjM hjiM (fun _ hz => M.gSb (hjN hz))
      b3L (fun z => (congrArg M.coordinates (hjr z)).trans (fx5 z).symm)
      m8t ju
  obtain ⟨j', hj', hji', m8v, a3J, b3k⟩ := M.rn9
    hD hDK cW gamma kN (fun z => q (z, 0))
    (fun z hz => hqN ⟨hz, by norm_num⟩)
    (fun z => (m8u z).trans (rn7 ⟨((z : V2), 0), z.property, by norm_num⟩))
  refine ⟨j', hj', hji', m8v, a3J, ?_⟩
  intro z
  exact (b3k z z.property).trans (hcq ⟨((z : V2), 0), z.property, by norm_num⟩).symm
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
noncomputable def eEo (a b : ℝ) :
    (V2 × ℝ) →ᴬ[ℝ] ((Fin 1 ⊕ Fin 2) → ℝ) :=
  (ContinuousLinearMap.pi fun i : Fin 1 ⊕ Fin 2 => (match i with
    | Sum.inl _ => (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ V2 ℝ)
    | Sum.inr j => if j = 0 then ContinuousLinearMap.snd ℝ V2 ℝ else
        ((b - a) / 2) •
          ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ V2 ℝ)) :
      (V2 × ℝ) →L[ℝ] ℝ)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (V2 × ℝ)
      (Sum.elim (fun _ => 0) ![0, (b - a) / 2 + a])
theorem m8k (a b : ℝ) (z : V2 × ℝ) :
    aU8 (Fin 1) (Fin 2) L
      (eEo a b z) = cdo a b z := by
  apply Prod.ext
  · funext i
    simp [aU8, eEo,
      cdo]
  · apply congrArg QuotientAddGroup.mk
    funext i
    fin_cases i
    · simp [eEo]
    · simp [eEo]
      ring
theorem abV0
    {β : Type*} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d) (a b : ℝ) :
    e5 d (cdo a b)
      (Q ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨K, hK, hKS⟩ := dvh
    (a := (-1 : ℝ)) (b := 1) (by norm_num)
  have hv : fF (eEo a b)
      (Q ×ˢ Icc (-1 : ℝ) 1) :=
    ⟨K, hK, hKS, K.wY (eEo a b)⟩
  exact (hd.cxg hv).congr
    (fun z _ => m8k a b z)
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open PoincareMT.aY PoincareMT.aY.dO PoincareMT.aY.dO.Annuli
namespace Geometry.aaU.a8u
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "T" => br9
local notation "D" => bw7
variable {U M ι : Type*} [Qe U] [Qi ℝ U]
  [Qb M] {e : ι → Qa M (Fin 3 → ℝ)}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s : Stage e S f r C} {R : Set M} {F : Bool → Set M}
theorem acyP (A : a8u s R F)
    (K : aH5 s.charts A.map (T \ interior D)
      (frontier T ∪ frontier D) (s.projection ⁻¹' R))
    (i : K.Index) (nZ : (K.pieces i ∩ frontier D).Nonempty) :
    ∃ B : a8u s R (fun b ↦ F (!b)),
      B.bVm = A.bVm ∧
      ∃ L : aH5 s.charts B.map (T \ interior D)
          (frontier T ∪ frontier D) (s.projection ⁻¹' R),
        ∃ j : L.Index, (L.pieces j ∩ frontier T).Nonempty := by
  obtain ⟨H, B, _, hinv, ahb, hval, _, hcount, _⟩ := A.rBR
  obtain ⟨x, hxi, aLw⟩ := nZ
  have duD : x ∈ aac A.map (T \ interior D) :=
    K.space ▸ K.c6a i hxi
  obtain ⟨hx, y, hy, hxy, hne⟩ := duD
  let x' : Ann := ⟨x, dvD ▸ hx⟩
  let y' : Ann := ⟨y, dvD ▸ hy⟩
  have hBx : B.map (H x') = A.map x := by
    rw [hval, hinv]
  have hBy : B.map (H y') = A.map y := by
    rw [hval, hinv]
  have frP : (H x' : P2) ≠ H y' := by
    intro hh
    exact hne (congrArg Subtype.val (H.injective (Subtype.ext hh)))
  have acyQ : (H x' : P2) ∈ aac B.map (T \ interior D) :=
    ⟨dvD.symm ▸ (H x').property, H y',
      dvD.symm ▸ (H y').property, hBx.trans (hxy.trans hBy.symm), frP⟩
  have acyR : (H x' : P2) ∈ frontier T := by
    apply (b8g _).mpr
    rw [ahb]
    have fDt : depth 8 (x' : P2) = 1 := (bY9 x).mp aLw
    rw [fDt]
  obtain ⟨L⟩ := B.rBS
  obtain ⟨j, hj⟩ := mem_iUnion.mp (L.gZp.symm ▸ acyQ)
  exact ⟨B, hcount, L, j, H x', hj, acyR⟩
theorem acyS (A : a8u s R F)
    (hpos : 0 < A.bVm) :
    (∃ K : aH5 s.charts A.map (T \ interior D)
        (frontier T ∪ frontier D) (s.projection ⁻¹' R),
      ∃ i : K.Index, (K.pieces i ∩ frontier T).Nonempty) ∨
    (∃ B : a8u s R (fun b ↦ F (!b)),
      B.bVm = A.bVm ∧
      ∃ K : aH5 s.charts B.map (T \ interior D)
          (frontier T ∪ frontier D) (s.projection ⁻¹' R),
        ∃ i : K.Index, (K.pieces i ∩ frontier T).Nonempty) := by
  obtain ⟨K⟩ := A.rBS
  have hp : 0 < aQS A.map (T \ interior D)
      (frontier T ∪ frontier D) := by
    simpa only [dvD, gev, bVm] using hpos
  obtain ⟨i, hi⟩ := K.mSg hp
  obtain ⟨x, hxi, hxT | hxD⟩ := (K.fwn i).mp hi
  · exact Or.inl ⟨K, i, x, hxi, hxT⟩
  · exact Or.inr (A.acyP K i ⟨x, hxi, hxD⟩)
end Geometry.aaU.a8u
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.bRr
open aef bVn
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem acz0
    {c : Bool → P2 → P2} {T : Set P2}
    (E : bRr c bw7 T)
    (N : cqc E.hole)
    {X Y : Type*} [Qb Y] {R : Set Y}
    {f g : P2 → X} {τ : (P2 × ℝ) → X} (projection : X → Y)
    (old original : C(Ann, R))
    (hold : ∀ x : Ann, (old x : Y) = projection (f x))
    (hnew : ∀ x : Ann, (original x : Y) = projection (g x))
    (aas : ∀ i (x : E.hole.aqs i), g (N.copy i x) =
      bgv f (τ ∘ aBL E.s0 E.s1) i x)
    (hnon : ¬ (a2h old true).Nullhomotopic) :
    ∀ b, ¬ (a2h original b).Nullhomotopic := by
  let k := E.hole.piece
  have cW (z : Circle) : (ab3 true z : P2) ∈ frontier bw7 :=
    (bY9 _).mpr (by simpa using bcZ true z)
  have hsource (z : Circle) : (ab3 true z : P2) ∈ E.hole.aqs (.inl k) :=
    ⟨interior_subset (E.hole.ngo
      (dic.isCompact.isClosed.frontier_subset (cW z))), (cW z).2⟩
  let p : C(Circle, E.hole.aqs (.inl k)) :=
    ⟨fun z ↦ ⟨ab3 true z, hsource z⟩,
      (continuous_subtype_val.comp (b3t true)).subtype_mk _⟩
  let q : C(Circle, Ann) :=
    ⟨fun z ↦ N.copy (.inl k) (p z), (N.rCd (.inl k)).continuous.comp p.continuous⟩
  have ahb (z : Circle) : depth 8 (q z : P2) = 1 :=
    (N.ngp dic k (p z)).mpr (cW z)
  obtain ⟨H, anh⟩ := mTn true
  let r : C(Circle, Circle) :=
    ⟨fun z ↦ H.symm ⟨q z, ahb z⟩, H.symm.continuous.comp (q.continuous.subtype_mk _)⟩
  have jU (z : Circle) : ab3 true (r z) = q z :=
    (anh (r z)).symm.trans (congrArg Subtype.val (H.apply_symm_apply _))
  have hvalue : (a2h original true).comp r = a2h old true := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change (original (ab3 true (r z)) : Y) = old (ab3 true z)
    rw [jU, hnew, hold]
    exact congrArg projection (aas (.inl k) (p z))
  have hinner : ¬ (a2h original true).Nullhomotopic := by
    intro hn
    exact hnon (hvalue ▸ hn.comp_left r)
  have hom : (a2h original false).Homotopy (a2h original true) :=
    { toFun z := original (bYZ z)
      continuous_toFun := original.continuous.comp bYZ.continuous
      map_zero_left z := by rw [gUA]; rfl
      map_one_left z := by rw [gUB]; rfl }
  intro b
  cases b
  · rintro ⟨x, hx⟩
    exact hinner ⟨x, (show (a2h original true).Homotopic
      (a2h original false) from ⟨hom.symm⟩).trans hx⟩
  · exact hinner
end PoincareMT.aY.dO.bRr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
open PoincareMT.aY PoincareMT.aY.dO PoincareMT.aY.dO.Annuli
namespace Geometry.aaU.a8u
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Rim" => Set.ofPred (fun x : P2 ↦ depth 8 x = -1 ∨ depth 8 x = 1)
variable {U M ι : Type*} [Qe U] [Qi ℝ U]
  [Qb M] {e : ι → Qa M (Fin 3 → ℝ)}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s : Stage e S f r C} {R : Set M} {F : Bool → Set M}
  (A : a8u s R F)
theorem gew (b : Bool) (x : Ann)
    (hx : depth 8 (x : P2) = if b then 1 else -1) :
    s.projection (A.map x) ∈ F b := by
  have hr : x ∈ Set.range (ab3 b) := by
    rw [beC]
    exact hx
  obtain ⟨z, rfl⟩ := hr
  exact A.mark b z
theorem aczf :
    ∃ rim : C(frontier br9, R),
      (∀ z : frontier br9, (rim z : M) = s.projection (A.map z)) ∧
      ¬ rim.Nullhomotopic := by
  have hmem (z : frontier br9) : (z : P2) ∈ Ann := by
    rw [arO, mem_Icc, (b8g z).mp z.property]
    norm_num
  let inclusion : C(frontier br9, Ann) :=
    ⟨fun z ↦ ⟨z, hmem z⟩, continuous_subtype_val.subtype_mk _⟩
  let rim := A.original.comp inclusion
  refine ⟨rim, fun z ↦ A.bKi (inclusion z), ?_⟩
  intro hn
  let q : C(AddCircle (4 * (8 : ℝ)), frontier br9) :=
    ⟨fun z ↦ ⟨ab3 false z, (b8g _).mpr
      (by simpa using bcZ false z)⟩,
      (continuous_subtype_val.comp (b3t false)).subtype_mk _⟩
  have hv : rim.comp q = a2h A.original false := by
    ext z
    rfl
  exact A.essential false (hv ▸ hn.comp_left q)
theorem rBW
    (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b)) :
    ∃ W : Set M, IsOpen W ∧ MapsTo (s.projection ∘ A.map) Ann W ∧
      W ∩ frontier R = F false ∪ F true := by
  refine q0L (B := Rim)
    (f := s.projection ∘ A.map)
    (union_subset (hF false) (hF true)) ((hopen false).union (hopen true)) A.region ?_ ?_
  · intro x hx
    simpa only [s.bNu, mem_preimage, Function.comp_apply] using A.proper x hx
  · intro x hx
    have hmem : x ∈ Ann := by
      rw [arO, mem_Icc]
      rcases hx with hx | hx <;> rw [hx] <;> norm_num
    rcases hx with hx | hx
    · exact Or.inl (A.gew false ⟨x, hmem⟩ hx)
    · exact Or.inr (A.gew true ⟨x, hmem⟩ hx)
end Geometry.aaU.a8u
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
theorem acvx :
    ∃ (H : Ann ≃ₜ Ann) (r : P2 → P2),
      fF r Ann ∧ MapsTo r Ann Ann ∧ InjOn r Ann ∧
      (∀ x : Ann, r x = (H x : P2)) ∧
      (∀ x ∈ Ann, r (r x) = x) ∧
      (∀ x ∈ Ann, depth 8 (r x) = -depth 8 x) ∧
      (∀ x ∈ Ann, r x ∈ frontier Ann ↔ x ∈ frontier Ann) := by
  obtain ⟨H, hH, hinv, ahb, _⟩ := rBu
  obtain ⟨r, hr, hrv⟩ := hH
  have hmap : MapsTo r Ann Ann := fun x hx ↦ (hrv ⟨x, hx⟩) ▸ (H ⟨x, hx⟩).property
  have hri : InjOn r Ann := by
    intro x hx y hy hxy
    apply congrArg Subtype.val (H.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) ?_)
    exact Subtype.ext ((hrv ⟨x, hx⟩).trans (hxy.trans (hrv ⟨y, hy⟩).symm))
  have hd (x : P2) (hx : x ∈ Ann) : depth 8 (r x) = -depth 8 x := by
    rw [← hrv ⟨x, hx⟩]
    exact ahb ⟨x, hx⟩
  refine ⟨H, r, hr, hmap, hri, fun x ↦ (hrv x).symm, ?_, hd, ?_⟩
  · intro x hx
    have h := hrv (H ⟨x, hx⟩)
    rw [hinv] at h
    exact ((congrArg r (hrv ⟨x, hx⟩)).symm.trans h.symm)
  · intro x hx
    rw [bzm, bzm, hd x hx]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
theorem nfH
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : P2 → X} {r : P2 → P2}
    (hf : e5 e f Ann) (hr : fF r Ann)
    (hmap : MapsTo r Ann Ann) : e5 e (f ∘ r) Ann := by
  have hr' := hr
  obtain ⟨K, hK, hKs, _⟩ := hr'
  have hh := hf.afH K hK
    (hKs.symm ▸ hr) (fun x hx ↦ hmap (hKs.subset hx))
  exact hKs ▸ hh
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem cW4.acqw
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f₀ f₁ : P2 → X}
    {S₀ S₁ C₀ C₁ : Set P2} {R : Set X}
    (D : cW4 e f₀ f₁ S₀ S₁ C₀ C₁ R)
    {i : D.decomposition.Index} {L d : ℝ}
    (T : cWa (e := e) (R := R) D.decomposition i L d)
    (hi : D.decomposition.pieces i = C₀)
    (hmi : D.decomposition.pieces (D.decomposition.mate i) = D.shift '' C₁)
    (j : Fin 2) :
    ∃ (A : Set P2) (c : m9 L d ≃ₜ A), c.f8 ∧
      A ⊆ (if T.label j = 0 then interior S₀ else interior S₁) ∧
      (∀ p, (if T.label j = 0 then f₀ else f₁) (c p) = D.map (T.chart j p)) ∧
      (fun p : m9 L d => (c p : P2)) '' {p | depth L p = 0} =
        (if T.label j = 0 then C₀ else C₁) := by
  have hsub := D.rzV T hi hmi j
  have hmid := T.fvJ j
  rw [hi,hmi] at hmid
  by_cases hj : T.label j = 0
  · simp only [hj,if_true] at hsub hmid ⊢
    exact ⟨T.source j,T.chart j,T.bwT j,hsub.trans D.neX,
      fun p => (D.e2i (hsub (T.chart j p).property)).symm,hmid⟩
  · simp only [hj,if_false] at hsub hmid ⊢
    let A := D.shift.symm '' T.source j
    let c : m9 L d ≃ₜ A :=
      (T.chart j).trans (D.shift.symm.toHomeomorph.image (T.source j))
    have hc : c.f8 := by
      obtain ⟨u,hu,huv⟩ := T.bwT j
      refine ⟨D.shift.symm ∘ u,hu.postcomp D.shift.symm.toContinuousAffineMap,?_⟩
      intro p
      exact congrArg D.shift.symm (huv p)
    have hval (p : m9 L d) : f₁ (c p) = D.map (T.chart j p) := by
      obtain ⟨x,hx,hxp⟩ := hsub (T.chart j p).property
      change f₁ (D.shift.symm (T.chart j p)) = _
      rw [← hxp,D.shift.symm_apply_apply]
      exact (D.i2A x hx).symm
    refine ⟨A,c,hc,?_,hval,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,rfl⟩ := hsub hx
      simpa only [D.shift.symm_apply_apply] using D.neY hy
    · change (D.shift.symm ∘ (fun p : m9 L d => (T.chart j p : P2))) ''
        {p | depth L p = 0} = C₁
      rw [image_comp,hmid]
      ext x
      constructor
      · rintro ⟨_,⟨y,hy,rfl⟩,h⟩
        rw [D.shift.symm_apply_apply] at h
        exact h ▸ hy
      · intro hx
        exact ⟨D.shift x,⟨x,hx,rfl⟩,D.shift.symm_apply_apply x⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acql
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : P2 → X} {S : Set P2} {R : Set X}
    {old : asJ f S} {i : old.Index} {L d : ℝ}
    (T : cWa (e := e) (R := R) old i L d)
    (j : Fin 2) (z : P2 × ℝ) (hz : z ∈ _root_.dO.aeU L d) :
    T.iG z ∈ f '' T.source j ↔ z.1.2 = if j = 0 then z.1.1 else -z.1.1 := by
  have hd := T.depth_pos
  have hw := T.a7g
  have hdiag (u : Icc (-d) d) (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) :
      (a05 j u,s) ∈ _root_.dO.aeU L d := by
    refine ⟨⟨u.property,?_⟩,hs⟩
    change (if j = 0 then (u : ℝ) else -(u : ℝ)) ∈ Icc (-d) d
    split_ifs <;> constructor <;> linarith [u.property.1,u.property.2]
  constructor
  · rintro ⟨x,hx,hxz⟩
    let p := (T.chart j).symm ⟨x,hx⟩
    have hpx : (T.chart j p : P2) = x := congrArg Subtype.val ((T.chart j).apply_symm_apply _)
    obtain ⟨s,hs,hsp⟩ := a4R hd hw p
    let u : Icc (-d) d := ⟨depth L p,(arO.mp p.property)⟩
    have hvalue := T.cWb j s hs u
    have a5m : (⟨aen L (by linarith) ((s : AddCircle (4 * L)),u),
        _root_.dO.ax1 hd hw _ u⟩ : m9 L d) = p :=
      Subtype.ext hsp.symm
    rw [a5m,hpx,hxz] at hvalue
    have heq := ((T.iG_fibers z hz _ (hdiag u s hs)).mp hvalue).1
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    change z.1.1 = (u : ℝ) at hfst
    change z.1.2 = if j = 0 then (u : ℝ) else -(u : ℝ) at hsnd
    rwa [← hfst] at hsnd
  · intro acqm
    let u : Icc (-d) d := ⟨z.1.1,hz.1.1⟩
    let p : m9 L d := ⟨aen L (by linarith)
      ((z.2 : AddCircle (4 * L)),u),_root_.dO.ax1 hd hw _ u⟩
    refine ⟨T.chart j p,(T.chart j p).property,?_⟩
    have hvalue := T.cWb j z.2 hz.2 u
    have jU : (a05 j u,z.2) = z := by
      refine Prod.ext ?_ rfl
      exact Prod.ext rfl acqm.symm
    exact hvalue.trans (congrArg T.iG jU)
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem acpg
    {E X : Type*} {S : Bool → Set E} {f : E → X}
    (c : Bool → P2 → E) (τ : C3 → X)
    (hdis : Disjoint (S false) (S true))
    (hsub : ∀ j, MapsTo (c j) source (S j))
    (aer : ∀ j p, p ∈ source → f (c j p) = τ (aIu j p))
    (kL : (S false ∪ S true) ∩ f ⁻¹' (τ '' iG) =
      c false '' source ∪ c true '' source) :
    ∀ j, S j ∩ f ⁻¹' (τ '' iG) = c j '' source := by
  intro j
  apply Subset.antisymm
  · rintro x ⟨hx,hxT⟩
    have hxS : x ∈ S false ∪ S true := by cases j; exact Or.inl hx; exact Or.inr hx
    have edH := kL.subset ⟨hxS,hxT⟩
    cases j
    · exact edH.resolve_right (by
        rintro ⟨p,hp,hpx⟩
        exact disjoint_left.mp hdis hx (hpx ▸ hsub true hp))
    · exact edH.resolve_left (by
        rintro ⟨p,hp,hpx⟩
        exact disjoint_left.mp hdis (hpx ▸ hsub false hp) hx)
  · rintro x ⟨p,hp,rfl⟩
    exact ⟨hsub j hp,⟨aIu j p,brU j hp,
      (aer j p hp).symm⟩⟩
theorem acph
    {E X : Type*} {S : Bool → Set E} {f : E → X}
    (c : Bool → P2 → E) (τ : C3 → X)
    (hdis : Disjoint (S false) (S true))
    (hsub : ∀ j, MapsTo (c j) source (S j)) (hτ : InjOn τ iG)
    (aer : ∀ j p, p ∈ source → f (c j p) = τ (aIu j p))
    (kL : (S false ∪ S true) ∩ f ⁻¹' (τ '' iG) =
      c false '' source ∪ c true '' source) :
    ∀ (j : Bool) z, z ∈ iG →
      (τ z ∈ f '' S j ↔ z.1.2 = if j then -z.1.1 else z.1.1) := by
  intro j z hz
  constructor
  · rintro ⟨x,hx,hxz⟩
    have hxS : x ∈ S false ∪ S true := by cases j; exact Or.inl hx; exact Or.inr hx
    have edH := kL.subset ⟨hxS,⟨z,hz,hxz.symm⟩⟩
    have hxp : ∃ p ∈ source, c j p = x := by
      cases j
      · rcases edH with h | ⟨p,hp,hpx⟩
        · exact h
        · exact (disjoint_left.mp hdis hx (hpx ▸ hsub true hp)).elim
      · rcases edH with ⟨p,hp,hpx⟩ | h
        · exact (disjoint_left.mp hdis (hpx ▸ hsub false hp) hx).elim
        · exact h
    obtain ⟨p,hp,rfl⟩ := hxp
    have heq := hτ (brU j hp) hz ((aer j p hp).symm.trans hxz)
    rw [←heq]
    rfl
  · intro hdiag
    let p : P2 := (z.2,z.1.1)
    have hp : p ∈ source := ⟨hz.2,hz.1.1⟩
    have heq : aIu j p = z := by
      exact Prod.ext (Prod.ext rfl hdiag.symm) rfl
    refine ⟨c j p,hsub j hp,?_⟩
    rw [aer j p hp,heq]
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem acme
    (c : P2 → P2) (hc : fF c source) (hci : InjOn c source)
    (hin : MapsTo c source Ann)
    (kZ : ∀ p ∈ source, c p ∈ frontier Ann ↔ p.1 = 0 ∨ p.1 = 1)
    (o9 : (c '' arm 0 ∩ {p : P2 | depth 8 p = -1}).Nonempty)
    (hinner : (c '' arm 0 ∩ {p : P2 | depth 8 p = 1}).Nonempty) :
    ∃ E : Set P2, c8 P2 E (frontier E) ∧
      E ∪ c '' source = Ann ∧ E ∩ (c '' source) = c '' (arm (-1) ∪ arm 1) ∧
      E ⊆ Ann ∧ frontier E = (E ∩ frontier Ann) ∪ c '' (arm (-1) ∪ arm 1) := by
  have lW : frontier br9 ∪ frontier bw7 = frontier Ann := by
    ext p
    simp only [mem_union,b8g,bY9,
      bzm]
  have gFv : (c '' arm 0 ∩ frontier br9).Nonempty := by
    rcases o9 with ⟨x,⟨p,hp,rfl⟩,hx⟩
    exact ⟨c p,⟨⟨p,hp,rfl⟩,(b8g _).mpr hx⟩⟩
  have c8L : (c '' arm 0 ∩ frontier bw7).Nonempty := by
    rcases hinner with ⟨x,⟨p,hp,rfl⟩,hx⟩
    exact ⟨c p,⟨⟨p,hp,rfl⟩,(bY9 _).mpr hx⟩⟩
  simpa only [dvD,lW] using acmg
    dic gd1 gY3 c hc hci
      (dvD.symm ▸ hin) (lW.symm ▸ kZ) gFv c8L
theorem ryk
    {E : Set P2} {c : P2 → P2} (hci : InjOn c source)
    (kS : E ∩ (c '' source) = c '' (arm (-1) ∪ arm 1)) :
    Disjoint E (c '' arm 0) := by
  apply disjoint_left.mpr
  rintro x hx ⟨p,hp,rfl⟩
  have hpS : p ∈ source := ⟨hp.1,by rw [show p.2 = 0 from hp.2]; norm_num⟩
  obtain ⟨q,hq,hqp⟩ := kS.subset ⟨hx,⟨p,hpS,rfl⟩⟩
  have hqS : q ∈ source := by
    rcases hq with h|h <;> exact ⟨h.1,by rw [show q.2 = _ from h.2]; norm_num⟩
  have heq : q = p := hci hqS hpS hqp
  subst q
  rcases hq with h|h
  all_goals
    have h0 : p.2 = 0 := hp.2
    have h1 : p.2 = _ := h.2
    linarith
end PoincareMT.aY.dO.Annuli
end
